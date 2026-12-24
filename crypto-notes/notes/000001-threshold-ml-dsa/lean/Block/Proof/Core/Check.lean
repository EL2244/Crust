import Block.Proof.Core.Local
import Block.Proof.Core.AlgebraKeying
import Moulin.Proof.Uniform
/-! # A check on false values, and a change of the stage of a key generation or resharing -/
noncomputable section
namespace Block.Core
open Common Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open scoped ENNReal
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {O : Table} {Q : Caps}

/-- The check value `f χ Δ` is linear in the one-time keys `Δ`, and it is not 0 unless `B χ` holds. Then it is uniform, and
a run that ends when the check fails is near the run on a uniform value. -/
theorem false_check {K R : Type} [Fintype K] [AddCommGroup K] [Module F K] [Fintype R] [Nonempty R] (τ : Finset F) (f : F → K → F)
    (add : ∀ χ a b, f χ (a + b) = f χ a + f χ b) (smul : ∀ χ (c : F) a, f χ (c • a) = c * f χ a)
    (B : F → Prop) (hB : ∀ χ, ¬ B χ → ∃ a, f χ a ≠ 0) (L : F × K × R → ℝ≥0∞) (hL : ∀ e, L e ≤ 1) (H : F → F → R → ℝ≥0∞)
    (hH : ∀ δ χ ρ, H δ χ ρ ≤ 1) (e : ∀ χ a ρ, ¬ Cancels Q τ (f χ a) → L (χ, a, ρ) = H (f χ a) χ ρ) {ε : ℝ≥0∞}
    (hε : ∀ G G' : F → ℝ≥0∞, (∀ χ, G χ ≤ 1) → (∀ χ, ¬ B χ → G χ ≤ G' χ) → mean (unif F) G ≤ mean (unif F) G' + ε) :
    mean (unif (F × K × R)) L ≤ mean (unif F) (fun δ => mean (unif (F × K × R)) fun x => H δ x.1 x.2.2) + (Q.names * unit + ε) := by
  simp only [mean_unif_prod (α := F), mean_unif_prod (α := K), mean_const]
  rw [mean_comm (unif F) (unif F) fun δ χ => mean (unif R) fun ρ => H δ χ ρ, ← add_assoc, ← mean_add_const]
  refine hε _ _ (fun χ => mean_le_one _ fun _ => mean_le_one _ fun _ => hL _) fun χ n => ?_
  obtain ⟨a, ha⟩ := hB χ n
  have onto : Surjective (AddMonoidHom.mk' (f χ) (add χ)) := fun y =>
    ⟨(y / f χ a) • a, (smul χ _ a).trans (div_mul_cancel₀ y ha)⟩
  refine le_trans ?_ (mean_cancels Q τ (fun δ => mean (unif R) fun ρ => H δ χ ρ) (fun _ => 1) (fun _ => le_rfl)
    fun δ => mean_le_one _ fun _ => hH ..)
  rw [← Moulin.Proof.mean_unif_onto _ onto]
  refine mean_mono _ fun b _ => ?_
  show _ ≤ if Cancels Q τ (f χ b) then 1 else _
  split_ifs with c
  · exact mean_le_one _ fun _ => hL _
  · exact (mean_congr _ fun ρ _ => e χ b ρ c).le
theorem no_key (G G' : F → ℝ≥0∞) (_ : ∀ χ, G χ ≤ 1) (h : ∀ χ, ¬ False → G χ ≤ G' χ) : mean (unif F) G ≤ mean (unif F) G' + 0 :=
  (mean_mono _ fun χ _ => h χ id).trans le_self_add

/-- At a session that has ended or kept its shares, the keys of its rows are dead. -/
theorem agree_done (J : Joint) (p : Public) (χ : F) (ν : ℕ → Noise) {sid : ℕ} {g : Bool} {st : KeyingStage}
    (h : p.keying sid = some (g, st)) (hst : st = .kept ∨ st = .ended) (a a' : KeyingKeys) (ρ) :
    Agree p (J.plus O χ (update ν sid (a, ρ))) (J.plus O χ (update ν sid (a', ρ))) := by
  have two (j) : (update ν sid (a, ρ) j).2 = (update ν sid (a', ρ) j).2 := by
    by_cases e : j = sid
    · subst e; simp only [update_self]
    · simp only [update_of_ne e]
  refine ⟨rfl, fun j x hx => ?_, fun j x _ => ?_, fun _ _ _ => rfl⟩
  · by_cases e : j = sid
    · subst e; cases h.symm.trans hx
      refine ⟨rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩
      rcases hst with rfl | rfl <;> trivial
    · simp only [Joint.plus, update_of_ne e]; exact .rfl' ..
  · simp only [Joint.plus, two]; exact ⟨trivial, fun _ => trivial, trivial, fun _ => .rfl' ..⟩
/-- Agreement lasts when a session moves on. -/
theorem Agree.stage {p : Public} {u u' : Secrets} (h : Agree p u u') {sid : ℕ} {g : Bool} {st st' : KeyingStage}
    (e : p.keying sid = some (g, st)) (later : st = .started ∨ st' = .kept ∨ st' = .ended) (k : Option Key) :
    Agree { p.stage sid g st' with key := k } u u' := by
  refine ⟨h.s, fun j x hx => ?_, h.batch, h.wide⟩
  by_cases c : j = sid
  · subst c
    cases (update_self j _ p.keying).symm.trans hx
    obtain ⟨a, b, c, d, f, l⟩ := h.keying j _ e
    refine ⟨a, b, c, d, f, ?_⟩
    rcases later with rfl | rfl | rfl
    · cases st' <;> simp_all
    all_goals trivial
  · exact h.keying j x ((update_of_ne c _ p.keying).symm.trans hx)

/-- The invariant lasts when a session that has not kept its shares moves on, and the key may be set. -/
theorem Joint.Facts.stage {J : Joint} (F : J.Facts O Q) {sid : ℕ} {g : Bool} {st st' : KeyingStage}
    (e : J.p.keying sid = some (g, st)) (live : st ≠ .kept) (k : Option Key) (l : List Pair)
    (seeded : ∀ sd, st' = .seeded sd → sd = (J.n.keying sid).sd)
    (key : k = J.p.key ∧ (g = true → st' ≠ .kept) ∨ g = true ∧ st' = .kept ∧ ∃ y ∈ k,
      J.box.key = some (⟨y.1, O (.expandA y.1), y.2⟩, Common.image (O (.expandA y.1)) J.s)) :
    Joint.Facts O Q ⟨{ J.p.stage sid g st' with key := k }, { J.n with guesses := l }, J.s, J.box⟩ := by
  have one (hg : g = true) (j s) (h : J.p.keying j = some (true, s)) : j = sid := F.single _ _ _ _ h (hg ▸ e)
  have made : J.p.made = true := by
    by_contra n
    rw [(F.blank (by simpa using n)).2.2.2.2.2 sid] at e; cases e
  have split {j x} (h : update J.p.keying sid (some (g, st')) j = some x) : j = sid ∧ x = (g, st') ∨ j ≠ sid ∧ J.p.keying j = some x := by
    by_cases c : j = sid
    · subst c; rw [update_self] at h; exact .inl ⟨rfl, (Option.some.inj h).symm⟩
    · exact .inr ⟨c, (update_of_ne c _ _).symm.trans h⟩
  have nob (hg : g = true) (j) : J.p.batch j = none := by
    rcases hb : J.p.batch j with _ | ⟨old, k, pub, s⟩
    · rfl
    · obtain ⟨g', ho⟩ := (F.batch j old k pub s hb).1
      have := F.kept old g' _ ho (.inr rfl)
      rw [(F.gen sid st (hg ▸ e)).2.2.2.2 live] at this; cases this
  have some' (j) (b : (J.p.keying j).isSome) : (update J.p.keying sid (some (g, st')) j).isSome := by
    by_cases c : j = sid
    · subst c; rw [update_self]; rfl
    · rwa [update_of_ne c]
  refine { F with
    blank := fun h => absurd (made.symm.trans h) (by simp)
    runs := ⟨F.runs.1, fun x hx => (F.runs.2 x hx).imp_right fun ⟨j, a, b⟩ => ⟨j, a, some' j b⟩⟩
    gen := fun j s h => ?_, single := fun j s j' s' h h' => ?_, seeded := fun j g' sd h => ?_, kept := fun j g' s h c => ?_
    key := fun y hy => ?_, batch := fun j old k' pub s h => ?_ }
  · rcases split h with ⟨rfl, c⟩ | ⟨n, c⟩
    · cases c
      obtain ⟨a, b, c, d, f⟩ := F.gen j st e
      refine ⟨a, b, c, d, fun n => ?_⟩
      rcases key with ⟨rfl, -⟩ | ⟨-, c, -⟩; exacts [f live, absurd c n]
    · obtain ⟨a, b, c', d, f⟩ := F.gen j s c
      refine ⟨a, b, c', d, fun n' => ?_⟩
      rcases key with ⟨rfl, -⟩ | ⟨hg, -⟩; exacts [f n', absurd (one hg j s c) n]
  · rcases split h with ⟨a, c⟩ | ⟨-, c⟩ <;> rcases split h' with ⟨a', c'⟩ | ⟨-, c'⟩
    · exact a.trans a'.symm
    · cases c; exact a.trans (one rfl _ _ c').symm
    · cases c'; exact (one rfl _ _ c).trans a'.symm
    · exact F.single _ _ _ _ c c'
  · rcases split h with ⟨rfl, c⟩ | ⟨-, c⟩
    · cases c; exact seeded sd rfl
    · exact F.seeded j g' sd c
  · rcases key with ⟨rfl, w⟩ | ⟨-, -, y, rfl, -⟩
    · rcases split h with ⟨rfl, c'⟩ | ⟨-, c'⟩
      · cases c'
        cases g
        · exact F.kept j _ _ e (.inl rfl)
        · exact absurd (c.resolve_left (by simp)) (w rfl)
      · exact F.kept j g' s c' c
    · rfl
  · rcases key with ⟨rfl, -⟩ | ⟨-, -, y', rfl, w⟩
    · exact F.key y hy
    · cases hy; exact w
  · rcases key with ⟨rfl, -⟩ | ⟨hg, -⟩
    · obtain ⟨⟨g', ho⟩, w⟩ := F.batch j old k' pub s h
      refine ⟨⟨g', ?_⟩, w⟩
      have : old ≠ sid := by rintro rfl; cases e.symm.trans ho; exact live rfl
      exact (update_of_ne this _ _).trans ho
    · cases (nob hg j).symm.trans h
/-- The budget pays for the move. -/
theorem budget_stage (p : Public) {sid : ℕ} (g : Bool) (st' : KeyingStage) (k : Option Key) {c : ℝ≥0∞}
    (h : keyingCredit Q (some (g, st')) + c ≤ keyingCredit Q (p.keying sid)) :
    budget Q { p.stage sid g st' with key := k } + c ≤ budget Q p := by
  have := tsum_le_of_at sid (f := fun j => keyingCredit Q (p.keying j)) (f' := fun j => keyingCredit Q (update p.keying sid (some (g, st')) j))
    (fun j n => by rw [update_of_ne n]) (c := c) (d := 0) (by rwa [update_self, add_zero])
  rw [add_zero] at this
  unfold budget
  rw [add_right_comm, add_assoc _ _ c]
  exact add_le_add (add_le_add le_rfl this) le_rfl
end Block.Core
