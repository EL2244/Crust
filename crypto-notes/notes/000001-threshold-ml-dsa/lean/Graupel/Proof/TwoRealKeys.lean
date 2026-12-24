import Graupel.LockHides.Proof.Support
import Graupel.Proof.BindGap
import Graupel.Proof.Games.Wit.A
import Graupel.Proof.KeepAlg
import Graupel.Proof.Layer.Prim.Law
import Graupel.Proof.RangeUnion
import Graupel.Proof.RealKeys
import Graupel.Proof.RealRing
import Graupel.Proof.TwoRealSpec
import Graupel.Proof.TwoRowsLock
import Graupel.Proof.TwoUpFit
import Graupel.Proof.UpElseExact
import Graupel.Proof.WeightsNum
open Common.Hop Graupel.Lock Graupel.Proof.Hops Graupel.Proof.Sign Graupel.Reshare Graupel.Reshare.Range
noncomputable section
namespace Graupel.Proof.Two.Actual
open Classical Finset Function Common Graupel.Proof.Hops.Tool Mldsa.LawG.VG Graupel.Proof.Actual
open Graupel.Proof.Games
open Graupel.Reshare.Range (chance)
open Graupel.Proof.Sign (Top)
open Graupel.Proof.Up (Keys)
open Graupel.Proof.Two.Up (start)
open Graupel.Proof.Up.Held (added)
open Graupel.Proof.Two.Up.Held (error)
open Graupel.Proof.Up.Sums.Wit (of_draw of_each trit_small)
open Graupel (RQ)
open Graupel.Proof.Keep (centre red_centre)
open scoped ENNReal
variable {K : ℕ} {Z : Rejection.Band K} {dS : Fin K → ℂ} {H : Host (engine Z dS)} {t n : ℕ} {bad : Finset Party} {κ : Up.Keys (engine Z dS)}

section
variable {E : Sign.Engine}
def Drawn (κ : Up.Keys E) : Prop := κ.k.s ∈ testedKey.support ∧ κ.k.D ∈ secrets.support ∧ κ.x' ∈ E.sub.secret.support
theorem drawn_of {κ : Up.Keys E} {g} (h : κ ∈ (fixed g (start E)).support) : Drawn κ := by
  obtain ⟨rho, -, h⟩ := of_draw h; obtain ⟨seed, -, h⟩ := of_draw h
  obtain ⟨k, hk, h⟩ := of_draw (g := g) h; obtain ⟨x, -, h⟩ := of_draw h; obtain ⟨x', hx, h⟩ := of_draw h
  obtain ⟨b, -, h⟩ := of_draw h; obtain ⟨b', -, h⟩ := of_draw h
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h
  obtain ⟨s, hs, hk⟩ := (PMF.mem_support_bind_iff ..).1 hk; obtain ⟨γ, -, hk⟩ := (PMF.mem_support_bind_iff ..).1 hk
  obtain ⟨D, hD, rfl⟩ := (PMF.mem_support_map_iff ..).1 hk
  exact ⟨hs, hD, hx⟩
theorem avg_start (g) (F : (Fin 5 → LockSecret) → ℝ≥0∞) (G : E.sub.R → ℝ≥0∞) :
    avg (fixed g (start E)) (fun κ => F κ.k.D + G (error κ κ.table)) = avg secrets F + avg E.sub.noise G := by
  have draw {α β : Type} (p : PMF α) (f : α → Prog Sign.Top (Top.Ans E) β) (φ) :
      avg (fixed g (sample p >>= f)) φ = avg p fun a => avg (fixed g (f a)) φ := Hyb.avg_bind' ..
  have ask {β : Type} (z) (f : _ → Prog Sign.Top (Top.Ans E) β) : fixed g (call z >>= f) = fixed g (f (g z)) := rfl
  have last (a : E.sub.R) (x m) (c : ℝ≥0∞) : avg (E.sub.body a x m) (fun b => c + G (b + a * E.sub.into x - m)) = c + avg E.sub.noise G := by
    rw [Rows.body, Hyb.avg_map, Core.avg_add, avg_const]
    exact congrArg _ (congrArg _ (funext fun e => congrArg G (by ring)))
  simp only [start, draw, ask, fixed_pure, avg_pure, error]
  refine Eq.trans (congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun k => congrArg _ (funext fun _ =>
    congrArg _ (funext fun _ => congrArg _ (funext fun _ => last _ _ _ (F k.D)))))))) ?_
  simp only [avg_const, Sign.holder, Hyb.avg_bind', Hyb.avg_map, Core.avg_add]
theorem keys_le {B B' : Up.Keys E → Prop} {F : (Fin 5 → LockSecret) → Prop} {G : E.sub.R → Prop}
    (h : ∀ κ, Drawn κ → B κ → B' κ ∨ F κ.k.D ∨ G (error κ κ.table)) :
    Range.chance (keys E) B ≤ Range.chance (keys E) B' + (Range.chance secrets F + Range.chance E.sub.noise G) := by
  have : ∀ z : Sign.Top, Countable (z.Ans E) := by rintro ((z | _ | _ | _) | _ | _ | _) <;> infer_instance
  have e (B : Up.Keys E → Prop) :
      Range.chance (keys E) B = lazy (Top.dist _) ((fun κ => decide (B κ)) <$> start _) (fun _ => none) true := by
    rw [lazy_map, Range.chance, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    congr 1; ext κ; simp
  have := lazy_le (Top.dist E) ((fun κ => decide (B κ)) <$> start _) ((fun κ => decide (B' κ)) <$> start _) (pure false) 1
    (Range.chance secrets F + Range.chance E.sub.noise G) fun g => by
      rw [← avg_true, ← avg_true, fixed_map, fixed_map, avg_map, avg_map, Range.chance_eq, Range.chance_eq, one_mul, add_right_comm]
      refine le_add_right (le_trans (avg_le_avg fun κ m => ?_) ((Core.avg_add ..).trans_le (add_le_add_right (avg_start g _ _).le _)))
      by_cases b : B κ
      · refine le_trans (b := 1) (by simp [b, indB]) ?_
        rcases h κ (drawn_of m) b with k | k | k <;> simp [k, indB, ind, le_add_left]
      · simp [b, indB]
  simp only [lazy_pure, PMF.pure_apply, Bool.true_eq_false, if_false, add_zero, one_mul] at this
  rwa [e, e]
theorem Drawn.small {κ : Up.Keys E} (h : Drawn κ) (k i) : |κ.k.D k i| ≤ 1 := by
  have := of_each (of_each h.2.1 k) i
  split_ifs at this
  exacts [trit_small this, by rw [(PMF.mem_support_pure_iff ..).1 this]; decide]
end
theorem Drawn.ternary (h : Drawn κ) (i) : |κ.x' i| ≤ 1 := trit_small (of_each h.2.2 i)

theorem phase_zero (T) (r) : (setup H t n bad).phase κ (zeroRow T r) = zeroRows (error κ T) r := by
  have := congrFun (Rows.payloads_held (engine Z dS) κ.x κ.k κ.x').2.2.2 r
  exact (sub_zero _).symm.trans (congrArg (zeroRows T.sub r + zeroRows T.a' r * ringElement κ.x' - ·) this.symm)
theorem row_met (h : Drawn κ) (short : ¬ 700 < Bind.norm (centre (error κ κ.table).2.1)) {d} (hd : d.2.1 = 0) (c) (hc : GoodChallenge c) :
    (setup H t n bad).Row { κ with table := added κ.table d } c := by
  refine Up.rowMet.2.1 _ (setup H t n bad) { κ with table := added κ.table d } challengeElement (keyRow κ.table)
    (fun i => centre (error κ κ.table).2.1 (i.castLE (by decide))) ⟨turns, fun i => ?_, ?_, Up.rowMet.2.2 _ h.1, fun c => ?_⟩ c hc
  · have e : (setup H t n bad).phase { κ with table := added κ.table d } (keyRow κ.table) =
        ringElement ((roundedQuotient q : ℤ) • padded κ.k.s.1 + centre (error κ κ.table).2.1) := by
      rw [Bind.red_add, Bind.red_smul, red_centre, Int.cast_natCast, mul_comm,
        ← (Rows.payloads_held (engine Z dS) κ.x κ.k κ.x').2.2.1]
      exact (add_sub_cancel ..).symm
    refine (congrFun ((congrArg coefficients e).trans (coef_red _)) _).trans (congrArg _ ?_)
    rw [rounded_eq]
    exact congrArg (fun z : ℤ => roundedQuotient q * z + centre (error κ κ.table).2.1 (i.castLE (by decide))) (dif_pos i.2)
  · have := Bind.norm_sq _ ▸ pow_le_pow_left₀ (Bind.norm_nonneg' _) (not_lt.1 short) 2
    have part := sum_le_sum_of_subset_of_nonneg (f := fun k => (centre (error κ κ.table).2.1 k : ℝ) ^ 2)
      (subset_univ (univ.map (Fin.castLEEmb (show 5 * 256 ≤ 15360 by decide)))) fun _ _ _ => sq_nonneg _
    rw [sum_map] at part
    exact_mod_cast part.trans (this.trans (show _ ≤ (42200 : ℝ) ^ 2 by norm_num))
  · show (challengeElement c * (κ.table.sub.2.1 + d.2.1), _) = _
    rw [hd, add_zero]; rfl

def heavy (x : ℤ) : ℝ≥0∞ := (13 / 4) ^ (x ^ 2).toNat
theorem mean_heavy : mean ternary heavy = 17 / 8 := by
  rw [← avg_eq_mean, ternary, avg_map, avg, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.sum_prod_type, Fintype.sum_bool, comp, heavy, Fintype.card_prod, Fintype.card_bool]
  norm_num
  refine (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).1 ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num
theorem heavy_le {D : LockSecret} (h : 729 < ∑ i, D i ^ 2) : (13 / 4) ^ 730 ≤ ∏ i, heavy (D i) := by
  simp only [heavy, prod_pow_eq_pow_sum]
  refine pow_le_pow_right₀ ((ENNReal.le_div_iff_mul_le (.inl four_ne_zero) (.inl ENNReal.ofNat_ne_top)).2 (by norm_num)) ?_
  have : ((∑ i, (D i ^ 2).toNat : ℕ) : ℤ) = ∑ i, D i ^ 2 := by
    rw [Nat.cast_sum]; exact sum_congr rfl fun i _ => Int.toNat_of_nonneg (sq_nonneg _)
  omega
theorem lanes_long : Range.chance secrets (fun D => ¬ ∀ k, ∑ i, D k i ^ 2 ≤ 729) ≤ .ofReal (2 ^ (-195 : ℝ)) := by
  let c : ℝ≥0∞ := ((13 / 4) ^ 730)⁻¹
  have lane : mean lockSecret (fun D => ∏ i, heavy (D i)) = (17 / 8) ^ 960 := by
    have zero : mean (pure 0) heavy = 1 := (mean_pure' ..).trans (pow_zero _)
    simp only [lockSecret, Wit.each_prod, apply_ite (mean · heavy), mean_heavy, zero, prod_ite, prod_const_one,
      prod_const, mul_one, Lock.support.1]
  simp only [not_forall]
  refine (Range.chance_exists_le _ _ (c * (17 / 8) ^ 960) fun k => ?_).trans ?_
  · rw [← Weights.chance_map secrets (· k) fun D => ¬ ∑ i, D i ^ 2 ≤ 729, secrets, each_coordinate, Range.chance_eq, ← lane,
      ← mean_mul]
    refine mean_mono _ fun D _ => ?_
    by_cases h : ∑ i, D i ^ 2 ≤ 729
    · exact (if_neg (not_not.2 h)).trans_le zero_le
    · exact (ind_le_one _).trans ((ENNReal.inv_mul_cancel (by simp) (by finiteness)).ge.trans
        (mul_le_mul_right (heavy_le (not_le.1 h)) _))
  · rw [← ENNReal.ofReal_toReal (a := _ * _) (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.2 (pow_ne_zero _ (by simp))) (ENNReal.pow_ne_top (ENNReal.div_ne_top (by simp) (by simp)))))]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (Up.Sums.Wit.small_le 195 (by norm_num)))
    simp only [Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_div,
      ENNReal.toReal_ofNat, ENNReal.toReal_natCast]
    have : 5 * (4 ^ 730 * 17 ^ 960) * 2 ^ 195 ≤ 13 ^ 730 * 8 ^ 960 := by decide +kernel
    rw [div_pow, div_pow, inv_div, div_mul_div_comm, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast this
end Graupel.Proof.Two.Actual
