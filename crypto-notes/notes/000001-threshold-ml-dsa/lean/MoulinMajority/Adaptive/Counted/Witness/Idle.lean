import MoulinMajority.Adaptive.Counted.Witness.Met
/-! # A solver that makes no call does not follow the reduction -/
noncomputable section
namespace MoulinMajority.Adaptive.Counted.Witness
open Shared.Games Moulin.Proof Common Cost
open scoped ENNReal
variable {α β : Type}

/-- The host that records whether a call has come. -/
def seen : (z : Bytes) → Bool → PMF (Hash z × Bool) := fun _ _ => .pure (0, true)
theorem stays : ∀ p : Prog Bytes Hash β, ∀ r ∈ (lawWith seen p true).support, r.2 = true
  | .ret a, r, h => by simp [lawWith] at h; simp [h]
  | .draw l k, r, h => let ⟨b, _, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; stays (k b) r h
  | .ask x k, r, h => by simp only [lawWith, seen, PMF.pure_bind] at h; exact stays _ r h
theorem ends_asking {f : α → Prog Bytes Hash β} (hf : ∀ a, ∃ x k, f a = .ask x k) :
    ∀ (p : Prog Bytes Hash α) s, ∀ r ∈ (lawWith seen (p.bind f) s).support, r.2 = true
  | .ret a, s, r, h => by
    obtain ⟨x, k, e⟩ := hf a
    change r ∈ (lawWith seen (f a) s).support at h
    simp only [e, lawWith, seen, PMF.pure_bind] at h; exact stays _ r h
  | .draw l k, s, r, h => let ⟨b, _, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; ends_asking hf (k b) s r h
  | .ask x k, s, r, h => let ⟨_, _, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; ends_asking hf _ _ r h
theorem unseen : ∀ p : Prog Bytes Hash β, Law.Calls (fun _ => true) p 0 → ∀ r ∈ (lawWith seen p false).support, r.2 = false
  | .ret a, _, r, h => by simp [lawWith] at h; simp [h]
  | .draw l k, c, r, h => let ⟨b, m, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; unseen (k b) (c b m) r h
  | .ask .., c, _, _ => absurd c.1 (Nat.not_succ_le_zero 0)
theorem idle_fails : IdleFails := ⟨fun G x y E c F A pre S κ hκ i idle lt h => by
  have w := (h κ hκ i).2.2.2.1 Bool seen false (fun _ _ r _ => (sizes.2.1 r.1).trans_le (by norm_num)) {r | r.2 = true}
  rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun r hr => by exact ends_asking (fun _ => ⟨_, _, rfl⟩) _ _ r hr,
    (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun r hr e => by simpa [unseen _ idle r hr] using e), zero_add] at w
  exact lt.not_ge w,
  ⟨.pair (.num 0) (.num 0), .num 0, .pair (.num 0) (.num 0), .num 0⟩, by simp [Reduction.size, Code.size], fun _ _ _ _ => trivial⟩
theorem all_follow : AllFollow := fun G x y E c F A pre S he => by
  have w {Q' β : Type} {R' : Q' → Type} [∀ z, Data (R' z)] (ρ j) (p p' : Prog Q' R' β) (hj : j < 4 := by decide) :
      Within ρ ((x.ε : ℝ≥0∞) * spent x y (c j) G) p p' := fun _ h s _ U =>
    ((MeasureTheory.OuterMeasure.mono _ U.subset_univ).trans_eq ((PMF.toOuterMeasure_apply_eq_one_iff (lawWith h p s) _).2 (Set.subset_univ _))).trans
      ((he j hj).trans le_add_self)
  exact fun _ _ _ => ⟨fun _ => w _ 0 _ _, w _ 1 _ _, w _ 2 _ _, w _ 3 _ _, w _ 3 _ _⟩
end MoulinMajority.Adaptive.Counted.Witness
