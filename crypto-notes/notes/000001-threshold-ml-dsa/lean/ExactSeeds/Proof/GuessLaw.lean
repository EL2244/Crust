import ExactSeeds.Proof.GuessMiddle
import ExactSeeds.Proof.ValuesExact
import ExactSeeds.Proof.MiddlePass
import ExactSeeds.Statement.Online
import LowerBounds.Exact.Proof.View
import Common.Tools.Given
/-! # The distribution of a release

With no lie an attempt releases the stock signature on its nonce unless a part overflows. So the two distributions, given a
signature, differ by at most the chance of an overflow on a stock pass over the chance of a stock pass. -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Common ExactSeeds.Online
open Finset hiding image
open LowerBounds.Exact (law fixedHash Plain ctAt cAt)
open scoped BigOperators ENNReal

/-- Dropping the values on a bad event moves the distribution given a value by at most the dropped mass over the whole. -/
theorem given_drop {α β : Type} (p : PMF α) (f : α → Option β) (bad : α → Prop) :
    ((p.map f).toOuterMeasure {x | x ≠ none}).toReal *
      statDist (given (p.map fun y => if bad y then none else f y) (· ≠ none)) (given (p.map f) (· ≠ none)) ≤
      (mean p fun y => ind (bad y ∧ f y ≠ none)).toReal := by
  set r := p.map f with hr
  set r' := p.map fun y => if bad y then none else f y with hr'
  set o := mean p fun y => ind (bad y ∧ f y ≠ none)
  have fin : o ≠ ⊤ := mean_ind_ne_top _ _
  have ex : excess r r' ≤ o := excess_le_of_means fun φ h => by
    rw [hr, hr', mean_map, mean_map]
    refine mean_le_add_bad p (fun _ => h _) fun y _ n => le_of_eq ?_
    split_ifs with b
    · rw [not_not.1 fun c => n ⟨b, c⟩]
    · rfl
  have le : r'.toOuterMeasure {x | x ≠ none} ≤ r.toOuterMeasure {x | x ≠ none} := by
    rw [← mean_ind, ← mean_ind, hr, hr', mean_map, mean_map]
    refine mean_ind_mono _ fun y _ c e => c ?_
    rw [e, ite_self]
  by_cases z : r'.toOuterMeasure {x | x ≠ none} = 0
  · have h := (event_le_add_excess r r' {x | x ≠ none}).trans (add_le_add z.le ex)
    rw [zero_add] at h
    exact (mul_le_of_le_one_right ENNReal.toReal_nonneg (statDist_le_one _ _)).trans (ENNReal.toReal_mono fin h)
  · have z' : r.toOuterMeasure {x | x ≠ none} ≠ 0 := fun e => z (nonpos_iff_eq_zero.1 (e ▸ le))
    have h := (excess_given_given (test := (· ≠ none)) le z).trans (mul_le_mul_left ex _)
    rw [statDist_comm, statDist_eq_excess, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono fin ((mul_le_mul_right h _).trans_eq ?_)
    rw [mul_left_comm, ENNReal.mul_inv_cancel z' (event_ne_top _ _), mul_one]

/-- The sorting with a slot for each place, which never overflows. -/
def never (n : ℕ) : Sorting n :=
  ⟨n * 256 + 1, Nat.succ_pos _, fun _ => False, fun S h => by have := card_le_univ S; rw [Fintype.card_fin] at this; omega⟩
def roomy : Slots := ⟨never 6, never 3, never 2⟩

variable (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes)
theorem pass_pure (y : Vec 5 ℤ) : ∃ o, pass (fixedHash H) A s mu y = pure o := ⟨_, rfl⟩
/-- The signature or refusal of the stock pass on the nonce `y`. -/
def passValue (y : Vec 5 ℤ) : Option Sig := (pass_pure H A s mu y).choose
theorem pass_value (y : Vec 5 ℤ) : pass (fixedHash H) A s mu y = pure (passValue H A s mu y) :=
  (pass_pure H A s mu y).choose_spec
theorem honest_clear {σ : Slots} {B : ℤ} {y : Vec 5 ℤ} {m : Vec 6 ℤ} {o : Option Sig}
    (h : honest (fixedHash H) σ B A s mu y m = pure o) (ho : o ≠ none) :
    σ.low.Clear (leakW (A.app (modq y)) (scale (cAt H mu (tops (A.app (modq y)))) s.2)) ∧
      σ.ClearY (leakY y (scale (cAt H mu (tops (A.app (modq y)))) s.1)) := by
  by_contra c
  exact ho ((Prog.ret.inj h).symm.trans (if_neg fun d => c ⟨d.1, d.2.1⟩))
/-- On a nonce on which the stock pass signs, no place is refused. -/
theorem pass_clear (hE : Exact) (k1 : size s.1 ≤ 4) (k2 : size s.2 ≤ 4) {y : Vec 5 ℤ} (hy : ∀ i, -524287 ≤ y i ∧ y i ≤ 524288)
    (ho : passValue H A s mu y ≠ none) :
    (∀ k, ¬ Refused (leakW (A.app (modq y)) (scale (cAt H mu (tops (A.app (modq y)))) s.2) k)) ∧
      ∀ i, ¬ Refused (leakY y (scale (cAt H mu (tops (A.app (modq y)))) s.1) i) := by
  have h := hE H roomy 0 A s mu y 0 k1 k2 hy fun _ => ⟨le_rfl, le_rfl⟩
  rw [if_neg fun c => c.elim id fun c => c.elim id id, pass_value] at h
  obtain ⟨a, b, c⟩ := honest_clear H A s mu h ho
  exact ⟨a.2, (forall_parts _ fun x => ¬ Refused x).2 ⟨b.2, c.2⟩⟩
theorem law_stock (hS : Split) : law (Stock.attempt (fixedHash H) 55 A s mu) = (nonce 5).map (passValue H A s mu) := by
  rw [hS, LowerBounds.Exact.law_sample_bind]
  simp only [pass_value, LowerBounds.Exact.law_pure]
  exact LowerBounds.Exact.bind_pure' _ _
theorem law_ours (hE : Exact) (k1 : size s.1 ≤ 4) (k2 : size s.2 ≤ 4) (S : Setting) {named : Vec 6 ℤ}
    (hn : ∀ k, 0 ≤ named k ∧ named k ≤ S.f * 1023) :
    law (do
      let y ← sample (nonce 5); let m ← sample (unif Gate)
      honest (fixedHash H) S.σ S.B A s mu y fun k => (m k).val + named k) =
      (nonce 5).map fun y => if S.σ.Over (leakW (A.app (modq y)) 0) (leakY y 0) then none else passValue H A s mu y := by
  rw [LowerBounds.Exact.law_sample_bind, ← LowerBounds.Exact.bind_pure']
  refine bind_congr_support _ fun y hy => ?_
  rw [LowerBounds.Exact.law_sample_bind, ← PMF.bind_const (unif Gate) (PMF.pure _)]
  refine congrArg _ (funext fun m => ?_)
  rw [hE H S.σ S.B A s mu y _ k1 k2 (nonce_range hy) fun k => by
    have := hn k; have := (m k).2; simp only [Setting.B]; push_cast; omega, pass_value]
  split_ifs <;> exact LowerBounds.Exact.law_pure _

theorem distribution_of (hE : Exact) (hS : Split) (hL : MiddleLow) (hN : MiddleNonce) : Distribution := by
  intro H S A s mu named k1 k2 hn
  dsimp only
  rw [law_stock H A s mu hS, law_ours H A s mu hE k1 k2 S hn]
  refine (given_drop _ _ _).trans (ENNReal.toReal_le_of_le_ofReal
    (add_nonneg (mul_nonneg (by norm_num) (overDelta_nonneg _)) (wide_nonneg _ _)) (le_trans ?_
      (real_over hL hN (eW := fun a => scale (cAt H mu a) s.2) (eY := fun a => scale (cAt H mu a) s.1)
        (fun a => Regularity.abs_scale_key _ k2) (fun a => Regularity.abs_scale_key _ k1) S.σ S.B A)))
  rw [mean_realDraw]
  refine mean_ind_mono _ fun y hy ⟨b, c⟩ => ?_
  obtain ⟨pw, py⟩ := pass_clear H A s mu hE k1 k2 (nonce_range hy) c
  refine ⟨pw, py, ?_⟩
  unfold Slots.Over at b ⊢
  rw [near_leakW _ _ 0, keptOf_leakY, freshOf_leakY, near_leakY _ _ (keptOf 0), near_leakY _ _ (freshOf 0)]
  exact b
theorem distribution : Distribution := distribution_of exact split middleLow middleNonce
end ExactSeeds.Proof
