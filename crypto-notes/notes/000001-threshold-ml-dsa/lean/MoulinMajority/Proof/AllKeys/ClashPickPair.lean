import Moulin.Proof.Signer.Whole.TopClash
import MoulinMajority.Proof.AllKeys.ClashDefs
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Shared.Games Common Moulin.Proof
open Moulin.Proof.Box (Ora X)
open scoped ENNReal

def RhoMass : Prop := ∀ r : Shared.Gauss.Key, (unif Omega).toOuterMeasure {ω | rhoOf ω = r} ≤ .ofReal (1 / 2 ^ 251)

theorem bind_le_const {α β : Type} (p : PMF α) (f : α → PMF β) (b : β) (B : ℝ≥0∞) (h : ∀ a, f a b ≤ B) :
    (p.bind f) b ≤ B := by
  rw [PMF.bind_apply]
  calc ∑' a, p a * f a b ≤ ∑' a, p a * B := ENNReal.tsum_le_tsum fun a => by gcongr; exact h a
    _ = B := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem last_le (c d : Bytes) (E : Prop) [Decidable E] (b : Out → Bool) (hb : ∀ o, b o = true → E ∨ d = take 64 o) :
    ((Ora.law (.h c)).bind fun o => PMF.pure (b o)) true ≤ (if E then 1 else 0) + .ofReal (1 / 2 ^ 512) := by
  rw [PMF.bind_apply]
  calc ∑' o, (Ora.law (.h c)) o * (PMF.pure (b o)) true
      ≤ ∑' o, ((Ora.law (.h c)) o * (if E then 1 else 0) + {o | take 64 o = d}.indicator (Ora.law (.h c)) o) := by
        refine ENNReal.tsum_le_tsum fun o => ?_
        rcases e : b o
        · simp
        · rcases hb o e with hE | hd
          · simp [hE]
          · simp [hd, Set.indicator]
    _ = (if E then 1 else 0) + (unif Out).toOuterMeasure {o | take 64 o = d} := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, PMF.toOuterMeasure_apply]; rfl
    _ ≤ _ := add_le_add le_rfl (Up.take_mass d)

theorem pair_at (same : Bool) (x y : Late) : lazy Ora.law (pairTest same x y) (fun _ => none) true ≤
    (if same = false ∧ rhoOf x.2.1 = rhoOf y.2.1 then 1 else 0) + .ofReal (1 / 2 ^ 512) := by
  have e : pairTest same x y = .ask (Ora.a (rhoOf x.2.1)) fun A => .ask (Ora.a (rhoOf y.2.1)) fun A' =>
      .ask (Ora.h (pkWith A' y).encode) fun o =>
        .ret (decide ((same = false ∧ rhoOf x.2.1 = rhoOf y.2.1) ∨ List.take 64 (pkWith A x).encode = take 64 o)) := rfl
  rw [e, lazy_ask_none _ rfl]
  refine bind_le_const _ _ _ _ fun A => ?_
  by_cases hr : rhoOf y.2.1 = rhoOf x.2.1
  · rw [lazy_ask_some _ (by rw [hr]; exact Function.update_self ..)]
    rw [lazy_ask_none _ (by simp)]
    simp only [lazy_ret]
    exact last_le _ (List.take 64 (pkWith A x).encode) (same = false ∧ rhoOf x.2.1 = rhoOf y.2.1) _
      fun o h => of_decide_eq_true h
  · rw [lazy_ask_none _ (by simp [hr])]
    refine bind_le_const _ _ _ _ fun A' => ?_
    rw [lazy_ask_none _ (by simp)]
    simp only [lazy_ret]
    exact last_le _ (List.take 64 (pkWith A x).encode) (same = false ∧ rhoOf x.2.1 = rhoOf y.2.1) _
      fun o h => of_decide_eq_true h
theorem late_omega : lateLaw.map (·.2.1) = unif Omega := by
  simp only [lateLaw, bind, pure, PMF.map_bind, PMF.pure_map, PMF.bind_const]
  exact PMF.bind_pure _

theorem pair_rare (hm : RhoMass) : PairRare := by
  intro same
  rw [pairDraw, lazy_draw]
  refine bind_le_const _ _ _ _ fun x => ?_
  rw [lazy_draw]
  have n : ENNReal.ofReal (1 / 2 ^ 251) + .ofReal (1 / 2 ^ 512) ≤ .ofReal (1 / 2 ^ 250) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h : (1 : ℝ) / 2 ^ 512 ≤ 1 / 2 ^ 251 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    calc (1 : ℝ) / 2 ^ 251 + 1 / 2 ^ 512 ≤ 1 / 2 ^ 251 + 1 / 2 ^ 251 := add_le_add le_rfl h
      _ = 1 / 2 ^ 250 := by norm_num
  cases same with
  | true =>
    refine bind_le_const _ _ _ _ fun y => (pair_at _ _ _).trans ?_
    simp only [Bool.true_eq_false, false_and, if_false, zero_add]
    exact le_trans le_add_self n
  | false =>
    rw [PMF.bind_apply]
    calc ∑' y, lateLaw y * lazy Ora.law (pairTest false x (if false = true then x else y)) (fun _ => none) true
        ≤ ∑' y, ({y | rhoOf y.2.1 = rhoOf x.2.1}.indicator lateLaw y + lateLaw y * .ofReal (1 / 2 ^ 512)) := by
          refine ENNReal.tsum_le_tsum fun y => ?_
          refine le_trans (b := lateLaw y * ((if false = false ∧ rhoOf x.2.1 = rhoOf y.2.1 then 1 else 0) + .ofReal (1 / 2 ^ 512)))
            (by gcongr; exact pair_at _ _ _) (le_of_eq ?_)
          by_cases e : rhoOf x.2.1 = rhoOf y.2.1
          · simp [e, Set.indicator, mul_add]
          · simp [e, Set.indicator, Ne.symm e]
      _ = lateLaw.toOuterMeasure {y | rhoOf y.2.1 = rhoOf x.2.1} + .ofReal (1 / 2 ^ 512) := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, PMF.toOuterMeasure_apply]
      _ ≤ _ := by
          refine le_trans (add_le_add ?_ le_rfl) n
          have := PMF.toOuterMeasure_map_apply (fun y : Late => y.2.1) lateLaw {ω | rhoOf ω = rhoOf x.2.1}
          rw [late_omega] at this
          rw [show {y : Late | rhoOf y.2.1 = rhoOf x.2.1} = (fun y : Late => y.2.1) ⁻¹' {ω | rhoOf ω = rhoOf x.2.1} from rfl,
            ← this]
          exact hm _
end MoulinMajority.AllKeys
