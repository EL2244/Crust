import Refine.LargeEngine.Statement.Checked
import Refine.LargeEngine.Proof.Rows.Kit
import Refine.LargeEngine.Proof.Calls
/-! # The premises of the check can be met -/
noncomputable section
namespace Refine.LargeEngine.Sides
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program
open Calls Proof

/-- The step has a value on each stream. -/
def Total {α : Type} (x : Coins α) : Prop := ∀ s, (x s).isSome
variable {α β : Type} {ρ : Ring}
theorem Total.pure (a : α) : Total (pure a : Coins α) := fun _ => rfl
theorem Total.bind {x : Coins α} {f : α → Coins β} (h : Total x) (k : ∀ a, Total (f a)) : Total (x >>= f) := fun s => by
  obtain ⟨⟨a, s'⟩, e⟩ := Option.isSome_iff_exists.1 (h s)
  change ((x s).bind _).isSome
  rw [e]; exact k a s'
theorem Total.map {x : Coins α} (f : α → β) (h : Total x) : Total (f <$> x) := by
  rw [← bind_pure_comp]; exact h.bind fun _ => .pure _
theorem Total.mapM {f : α → Coins β} (h : ∀ a, Total (f a)) (l : List α) : Total (l.mapM f) := by
  induction l with
  | nil => exact .pure _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => .pure _
theorem total_draw (h : ρ ≠ .Q) : Total (drawChk ρ) := fun _ => by cases ρ <;> first | rfl | exact absurd rfl h
theorem total_family (h : ρ ≠ .Q) (a b : ℕ) : Total (family ρ a b) := .mapM (fun _ => total_draw h) _
theorem total_rows (h : ρ ≠ .Q) (P : Plan) (pts : List Vector) : Total (rowsOf ρ P pts) := by
  refine Total.bind (.mapM (fun _ => total_draw h) _) fun val => Total.bind (.mapM (fun s => ?_) _) fun _ =>
    Total.bind (.mapM (fun i => ?_) _) fun _ => .pure _
  · have f := total_family h
    unfold placeRows
    dsimp only
    split <;> split
    · exact (f _ _).bind fun _ => (f _ _).bind fun _ => .pure _
    · split
      · exact (f _ _).bind fun _ => .pure _
      · exact .pure _
    all_goals first | exact .pure _ | exact (f _ _).bind fun _ => .pure _
  · unfold domainRows
    split
    · exact (total_family h _ _).map _
    · exact .pure _
theorem total_terms (h : ρ ≠ .Q) (P : Plan) (pts : List Vector) (i : ℕ) : Total (formTerms P pts ρ i) :=
  .mapM (fun _ => (total_draw h).bind fun _ => by
    split
    · exact (total_draw h).map _
    · exact .pure _) _
theorem all_some {f : α → Option β} {l : List α} (h : ∀ a ∈ l, (f a).isSome) : (l.mapM f).isSome := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 (h a (by simp))
    obtain ⟨r, e'⟩ := Option.isSome_iff_exists.1 (ih fun x hx => h x (by simp [hx]))
    simp [List.mapM_cons, e, e']

theorem zeros_stand [Fact Words64] (ρ : Ring) (n : Usize) (h : n.val < 2 ^ 44) : ∃ d, IsData d (some (ρ, .zero (coords ρ) n.val)) := by
  have : ∀ {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) [L : HeldLaws H ρ], ∃ d, IsData d (some (ρ, .zero (coords ρ) n.val)) :=
    fun H L => by
      have := coords_le ρ
      obtain ⟨w, -, ew⟩ := spec_imp_exists (Ring.planes_spec ρ)
      obtain ⟨x, -, hx⟩ := spec_imp_exists (Calls.Planes.new_spec H.BaseInst w n (by omega) h)
      obtain ⟨d, -, hd⟩ := spec_imp_exists (L.hold x)
      exact ⟨d, (hd.2 _).2 (ew ▸ hx)⟩
  cases ρ
  exacts [this onBit, this onSmall, this onWide, this onQ, this onHuge]

theorem canCheck_holds : CanCheck := fun W P h => by
  have : Fact Words64 := ⟨W⟩
  have ring : (∀ T ∈ P.tests.val, T.ring ≠ .Q) → ∀ i < P.tests.val.length, (testAt P i).ring ≠ .Q := fun q i hi =>
    q _ (by rw [testAt, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _)
  refine ⟨?_, fun pts me g => ⟨fun q => ⟨all_some fun i hi => ?_, all_some fun i hi => ?_⟩, fun c l => ?_⟩⟩
  · have small : ∀ n ∈ P.nodes.val, n.count.val < 2 ^ 44 := fun n hn => by
      have := List.single_le_sum (l := P.nodes.val.map fun n => n.count.val + named n.op + 1) (by simp) _ (List.mem_map_of_mem hn)
      have := h.mass
      unfold mass at this
      omega
    choose f hf using fun n : {n // n ∈ P.nodes.val} => zeros_stand n.1.ring n.1.count (small _ n.2)
    refine ⟨(alloc.vec.Vec.from (P.nodes.val.attach.map f) (by simp)).deref, P.nodes.val.map fun n => some (n.ring, .zero (coords n.ring) n.count.val),
      List.forall₂_iff_get.2 ⟨by simp, fun i _ _ => by simpa using hf _⟩, by simp, fun i hi => ?_⟩
    rw [List.getD_eq_getElem _ _ hi, List.getElem_map, node_at (by simpa using hi)]
    exact ⟨_, rfl, rfl, rfl⟩
  · have := total_rows (ring q i (by simp [withRows] at hi; exact hi.1)) P pts (coinsOf (testAt P i).ring "large-engine/weights" g)
    simpa [Sided.start] using this
  · have := Total.mapM (total_terms (ring q i (by simpa using hi)) P pts) ((List.range P.nodes.val.length).filter
      (Tested P (testAt P i).ring (testAt P i).form)) (coinsOf (testAt P i).ring "large-engine/form" g)
    dsimp only
    split
    · simpa [formOf] using this
    · rfl
  · induction c with
    | nil => exact fun _ _ => rfl
    | cons r c ih =>
      intro v q
      unfold Proving.takeLevel
      split
      · obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (show (r.state.takeLevel P pts me l (v.headD none).grid g).isSome by
          simpa [Sided.takeLevel] using total_draw (q r (by simp)) (coinsOf _ "large-engine/coin" g))
        obtain ⟨y, e'⟩ := Option.isSome_iff_exists.1 (ih v.tail fun r hr => q r (by simp [hr]))
        rw [e, e']; rfl
      · simpa using ih v fun r hr => q r (by simp [hr])

end Refine.LargeEngine.Sides
