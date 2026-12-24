import Ml87.Glaze.Common.Tools.Calls
import Ml87.Glaze.Centred.Proof.Plants.Safe
-- A copy of `Glaze.Centred.Proof.Plants.LocksTools` at the constants of ML-DSA-87.
/-! # The table of the safe grows by the cost of a call -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Locking
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {R₀ : ℕ} {α β : Type} {C : Finset (Party Γ.ρ)} {k : ℕ} {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32}

abbrev Table (π : Primitives) (Γ : Setting) (R₀ : ℕ) := Tab (Low.Ans (π := π) (Γ := Γ) (R₀ := R₀))
/-- At most `n` reads. -/
abbrev Reads (p : OnLow π Γ R₀ α) (n : ℕ) : Prop := p.Calls (fun _ => true) n
theorem reads_closed (p : Prog Empty Nil α) (n : ℕ) : Reads (closed p : OnLow π Γ R₀ α) n := by
  induction p with
  | ret a => trivial
  | draw l f ih => exact ih
  | ask x => exact x.elim
theorem reads_low (y : Low π Γ R₀) : Reads (low y) 1 := Prog.Calls.call_one y
theorem reads_beside {i : Party Γ.ρ} {d : β} {f : Party Γ.ρ → OnLow π Γ R₀ β} {a : ℕ} (h : ∀ j, Reads (f j) a) : Reads (beside i d f) (Γ.ρ.N * a) :=
  Prog.Calls.each fun j => Prog.Calls.ite (h j) trivial
theorem reads_pad {i j cm e} : Reads (padAt C k z u i j cm e) 1 := by
  unfold padAt; cases linkOf C z j e.1 <;> [exact reads_low _; exact Prog.Calls.ite (reads_low _) (reads_low _)]
theorem reads_tag {i j cm e box} : Reads (tagAt C k z u i j cm e box) 1 := by
  unfold tagAt; cases linkOf C z j e.1 <;> [exact reads_low _; exact Prog.Calls.ite (reads_low _) (reads_low _)]
theorem reads_same {sid i j e root} : Reads (sameAt C k z u sid i j e root) 1 := by
  unfold sameAt; cases linkOf C z i e.1 <;> [exact reads_low _; exact Prog.Calls.ite (reads_low _) (reads_low _)]
theorem reads_root {s : Sec π Γ.ρ} {sid G} : Reads (rootAt (R₀ := R₀) k s sid G) 1 :=
  Prog.Calls.ite (Prog.Calls.ite (reads_low _) (Prog.Calls.pure _ _)) (reads_low _)
theorem reads_one {p : OnLow π Γ R₀ α} {f : α → OnLow π Γ R₀ β} {n} (h : Reads p 1) (hf : ∀ a, Reads (f a) n) : Reads (p >>= f) (n + 1) :=
  Prog.Calls.bind_le h hf (by omega)
theorem reads_last {p : OnLow π Γ R₀ α} {f : α → β} {n} (h : Reads p n) : Reads (p >>= fun a => pure (f a)) n :=
  Prog.Calls.bind_le (b := 0) h (fun _ => Prog.Calls.pure _ _) le_rfl
theorem reads_code (y : Chan π Γ) (b : Notes π Γ.ρ) : Reads (code C k z u y b) y.cost := by
  have two : Γ.ρ.N * 2 ≤ 2 * Γ.ρ.N := by omega
  cases y with
  | pub y => exact (reads_low _).map
  | peek | put => trivial
  | deal i cm count keys =>
    refine Prog.Calls.sample_bind fun s => reads_last ((reads_beside fun j => ?_).mono two)
    have rest (e : Capsule π) (pad) : Reads (if 2 ≤ k ∧ j ∉ C then sample (Common.unif B32) >>= fun t => pure (some (e, (⟨e.1, pad, t⟩ : Parcel π Γ.ρ)))
        else tagAt C k z u i j cm e pad >>= fun t => pure (some (e, ⟨e.1, pad, t⟩))) 1 :=
      Prog.Calls.ite (Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _) (reads_last reads_tag)
    dsimp only; split
    · exact Prog.Calls.ite (Prog.Calls.sample_bind fun _ => (rest ..).mono one_le_two) (reads_one reads_pad fun _ => rest ..)
    · exact Prog.Calls.bind_le (reads_closed _ 0) (fun _ => Prog.Calls.ite (Prog.Calls.sample_bind fun _ => (rest ..).mono one_le_two) (reads_one reads_pad fun _ => rest ..)) le_rfl
  | take i cm cms parcels =>
    exact reads_last ((reads_beside fun j => Prog.Calls.ite (Prog.Calls.pure _ _) (reads_one reads_tag fun _ => Prog.Calls.ite reads_pad.map (Prog.Calls.pure _ _))).mono two)
  | greet i cm sid =>
    refine Prog.Calls.bind_le (Prog.Calls.each fun _ => reads_root) (fun _ => reads_last (reads_beside (a := 1) fun j => ?_)) (by simp [Chan.cost, two_mul])
    cases (b.sec (i, cm)).got j <;> [exact Prog.Calls.pure _ _; exact Prog.Calls.ite (Prog.Calls.sample _ _) reads_same]
  | meet i cm same =>
    refine reads_last ((reads_beside fun l => Prog.Calls.ite ?_ ?_).mono two)
    · cases b.owner ((b.sec (i, cm)).sid.getD 0, l) with
      | none => exact Prog.Calls.pure _ _
      | some cm' => exact Prog.Calls.ite (reads_one reads_root fun _ => reads_last reads_root) (Prog.Calls.pure _ _)
    · cases (b.sec (i, cm)).sent l with
      | none => exact Prog.Calls.pure _ _
      | some e => exact reads_one reads_root fun _ => reads_last reads_same
  | root i cm G => exact (reads_low _).map
  | use i cm y => exact (Prog.Calls.ite ((reads_low _).mono one_le_two) (reads_one reads_root fun x => by cases y <;> exact reads_low _)).map
/-- The calls that run code on the table. -/
def Coded : Chan π Γ → Prop | .peek | .put .. => False | _ => True
theorem step_code {y : Chan π Γ} (h : Coded y) (b : Safe π Γ R₀) :
    step C k z u y b = (lawWith (ro Low.law) (code C k z u y b.1) b.2).map fun r => (r.1.1, r.1.2, r.2) := by
  cases y <;> first | rfl | exact h.elim
theorem size_written (w) (T : Table π Γ R₀) : (written w T).size ≤ T.size + w.size := by
  refine le_trans (Set.encard_le_encard (t := T.dom ∪ Low.pub '' w.dom) fun y hy => ?_) ((Set.encard_union_le ..).trans (add_le_add_right (Set.encard_image_le ..) _))
  cases y with
  | pub y => by_cases e : w y = none <;> [exact .inl (by simpa [Tab.dom, written, e] using hy); exact .inr ⟨y, e, rfl⟩]
  | _ => exact .inl hy
theorem size_step {y : Chan π Γ} {b : Safe π Γ R₀} (o : b.1.Open C R₀ y) : ∀ r ∈ (step C k z u y b).support, r.2.2.size ≤ b.2.size + y.cost := fun r hr => by
  by_cases h : Coded y
  · rw [step_code h, PMF.mem_support_map_iff] at hr
    obtain ⟨r, hr, rfl⟩ := hr
    exact ro_table_grows _ (reads_code y b.1).law (fun _ => rfl) _ r hr
  · cases y with
    | peek => cases (PMF.mem_support_pure_iff ..).1 hr; exact le_self_add
    | put n w => cases (PMF.mem_support_pure_iff ..).1 hr; exact (size_written ..).trans (add_le_add_right o.1 _)
    | _ => exact (h trivial).elim
/-- The budget that is left after a call. -/
theorem room {a a' : ℕ∞} {c n Q : ℕ} (h : a + n ≤ Q) (le : c ≤ n) (h' : a' ≤ a + c) : a' + (n - c : ℕ) ≤ Q :=
  (add_le_add_left h' _).trans (by rwa [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' le])
theorem mean_outcome {E σ : Type} {RE : E → Type} (H : (x : E) → σ → PMF (RE x × σ)) (s : σ) (p : Prog (Sub π Γ E) (Sub.Ans RE) α) (F : Bool ⊕ α → ℝ≥0∞) :
    mean (outcomeAt C k z H s p) F = mean (Common.unif _) fun u => val (world C k z u H) (F ∘ .inl) p (fun r => F (.inr r.1)) (({}, fun _ => none), s) := by
  rw [outcomeAt, mean_bind]
  exact congrArg _ (funext fun u => (mean_map ..).trans (congrArg _ (funext fun r => by cases r <;> rfl)))

end Glaze.Game.Generated.Plants.Locking
