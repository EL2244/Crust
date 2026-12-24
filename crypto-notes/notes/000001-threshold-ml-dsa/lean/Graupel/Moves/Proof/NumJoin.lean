import Graupel.Adaptive.Keys.Proof.Ranged
import Graupel.Adaptive.Whole.Proof.Natural
import Graupel.Adaptive.Whole.Proof.SignCount
import Graupel.Moves.Proof.NumOrder
import Graupel.Moves.Proof.NumSum
/-! # Across resharing under adaptive corruption: the hops add up to the bound -/
noncomputable section
namespace Graupel.Reshare.Moves
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Proof Real
open Graupel.Adaptive.After (Drift Right Chain rate)
variable {S : Source} {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {A : Adversary F S} {q M : ℕ} {n : L.Place → ℕ}
attribute [local irreducible] Law.Calls Proof.Whole.Costs in
/-- The weight of the calls that reach the ideal signer. -/
theorem central_costs (h1 : Fronted) (h2 : Imitated) (h3 : Sums.Paid) (z : Sized L) (b : Bounded F A q M n) (d s g i) :
    Proof.Whole.Costs (rate (Signer.Call.rate d s g) g) (central F A i)
      (3 * d + (max d s * (q + 2 ^ 16 * M + 3) + (40 * d + 260 * s + 3 * (35 * d + g)) * (2 ^ 22 * M) + 3 * d + 0)) := by
  obtain ⟨a, c⟩ := h1 S E L kem F A q M n z b
  have u := h2 S E L F.base _ _ _ d s (35 * d + g) a c
  unfold central
  exact Signer.costs_run (h3 S E L d s g) u i
theorem chance_le_one (test new) : chance F S test new A ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one ▸ PMF.coe_le_one ..)
theorem advKem_nonneg {δ γ : ℝ} (f : kem.Fails δ) (s : kem.Spread γ) : 0 ≤ advKem F A δ γ n := by
  have d : 0 ≤ δ := ENNReal.toReal_nonneg.trans f
  obtain ⟨k, m⟩ := kem.keygen.support_nonempty
  have g : 0 ≤ γ := ENNReal.toReal_nonneg.trans (s k m (Classical.arbitrary _))
  unfold advKem; positivity
set_option exponentiation.threshold 600 in
attribute [local irreducible] Law.Calls Proof.Whole.Costs Leaves Adaptive.After.Rare advKem kemTerms in
theorem limited (h : Hops) {D : Drift S} {table} (pos : ∀ rel B, 0 ≤ table rel B) (chain : Chain D table) (rel : Bool) {ε δ γ : ℝ}
    (z : Sized L) (e0 : 0 ≤ ε) (right : Right S E ε) (f : kem.Fails δ) (s : kem.Spread γ) (b : Bounded F A q M n) :
    forging F S rel A ≤ limit F A D table rel ε δ γ q M n := by
  obtain ⟨c1, c2⟩ := h.fronted S E L kem F A q M n z b
  obtain ⟨p1, p2, p3⟩ := h.played S E L kem F A q M n z b rel
  have all (i) : Law.Calls (fun _ => true) ((front F S).run A i) (1 * (q + 2 ^ 16 * M + 3) + 1 * (2 ^ 22 * M)) :=
    (costs_of_two (c1 i) (c2 i)).calls fun x => by split_ifs <;> rfl
  have low (i) := (central_costs h.fronted h.imitated h.paid z b 1 1 1 i).calls (c := fun _ => true)
    (by rintro ((x | _) | _); exacts [Signer.le_rate x, le_rfl, le_rfl])
  have o0 := h.outer S E L kem F A q M n z b rel
  have o1 := h.until E L kem F _ p1
  have o2 := h.rarely E L kem F _ δ γ _ _ _ p1 f s p2
  have o3 := h.sound S E L kem F A q M n z b rel
  have m0 := h.mirrors S E L kem F A q M n z b rel
  have m2 := h.gated L S E F.base rel _ z _ _ c1 c2
  have m3 := h.seals L S E F.base rel _ z _ _ c1 c2
  have m4 := h.waits L S E F.base rel ((front F S).run A) z
  have m5 := h.tosses L S E F.base rel _ z _ all
  have m6 := h.pads L S E F.base rel ((front F S).run A) z
  have m7 := h.joins L S E F.base rel ((front F S).run A) z
  have m8 := h.smudged S E L (ε + 1 / 2 ^ 193) rel ((Wide.imitate L S F.base).run ((front F S).run A)) z (by positivity)
    (Adaptive.After.ranged S E 1 ε le_rfl (by norm_num) e0 right)
  have m9 := chain rel (central F A) _ low (h.hinted S E L kem F A)
  have one : forging F S rel A ≤ 1 := by
    cases rel
    exacts [chance_le_one (fun _ _ _ _ _ => True) fun _ w m => ∀ y, New w (w.Released y) m,
      chance_le_one Tamper.Release.Opens fun l w m => ∀ y z, New w (Released w l y z) m]
  have core : 0 ≤ (if rel then 2 ^ (1.21 : ℝ) else 1) * Adaptive.After.advForgery rel D (central F A) :=
    mul_nonneg (by split_ifs <;> positivity) ENNReal.toReal_nonneg
  refine numbers (out := advCollision F A + advKem F A δ γ n) one (add_nonneg ENNReal.toReal_nonneg (advKem_nonneg f s)) e0
    (add_nonneg (add_nonneg (pos ..) (abs_nonneg _)) (sum_nonneg fun _ _ => abs_nonneg _)) core
    (Hop.chance_nonneg (Adaptive.After.sign S rel) (central F A)) (Nat.cast_nonneg q) (Nat.cast_nonneg M)
    (by norm_num) rfl rfl rfl rfl rfl rfl rfl rfl (fun top => (m9 ?_).trans_eq ?_) ?_
  · have : ((3 * 1 + (max 1 1 * (q + 2 ^ 16 * M + 3) + (40 * 1 + 260 * 1 + 3 * (35 * 1 + 1)) * (2 ^ 22 * M) + 3 * 1 + 0) : ℕ) : ℝ) ≤ 2 ^ 256 := by
      push_cast; rw [max_self]; linarith
    exact_mod_cast this
  · push_cast; rw [max_self]; congr 5; ring
  · beta_reduce at m4 m6 m7
    dsimp only at o0 m3
    rw [p3] at o2
    push_cast at o2 m2 m3 m5
    unfold central
    linarith
set_option exponentiation.threshold 600 in
theorem joined : Joined := fun h S D table pos chain E L kem F A ε δ γ q M n z e r f s b => by
  have a : forge F S .opened A ≤ _ := limited h pos chain false z e r f s b
  have c : forgeBy F S Tamper.Release.Opens A ≤ _ := limited h pos chain true z e r f s b
  refine ⟨a, (h.later S E L kem F A _).trans c, (Order.answered_by F _ A).trans c, c, (h.cleared S E L kem F A ε e r).trans ?_⟩
  unfold limit bound at *
  linarith
end Graupel.Reshare.Moves
