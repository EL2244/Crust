import Graupel.Proof.RealRing
import Graupel.Proof.TwoBindSizes
import Graupel.Proof.TwoRealSpec
import Graupel.Proof.TwoRowsSwitch
import Graupel.Proof.TwoUpFit
open Common Graupel.Reshare Graupel.Reshare.ZeroRows
noncomputable section
namespace Graupel.Proof.Two.Actual
open Classical Finset Function Real Mldsa.LawG.VG Graupel.Proof.Actual
open Graupel.Proof.Games
open Graupel.Proof.Up (Keys)
open Graupel (Within)
open Graupel (RQ)
open Graupel.Proof.Two.Rows (wide le_wide wide_mul wide_sq)
variable {K : ℕ} {Z : Rejection.Band K} {dS : Fin K → ℂ} {H : Host (engine Z dS)} {t n : ℕ} {bad : Finset Party}

theorem fits : Fits := fun _ _ _ H _ _ _ a b few => ⟨⟨a, b⟩, few, coef_one, H.aims⟩
theorem q6_eq : realQ = (Graupel.Q : ℕ) := Up.q6.trans (congrArg _ same_modulus)
theorem within_red {u : Coefficients} {b : ℝ} (h : Bind.norm u ≤ b * realQ) : Within (coefficients (ringElement u)) 0 b := by
  have Q : 0 < realQ := by norm_num [realQ]
  refine ⟨fun i => u i / realQ, ?_, fun i => by rw [coef_red, Pi.zero_apply, zero_add, EqModOne, ZMod.toAddCircle_intCast, Up.q6]⟩
  simp only [div_pow, ← sum_div]
  rw [div_le_iff₀ (by positivity), ← mul_pow]
  exact (Bind.norm_sq u).ge.trans (pow_le_pow_left₀ (Bind.norm_nonneg' u) h 2)
theorem within_first {x : Vec 60 ZQ} {b : ℝ} (h : Within x 0 b) : Within (fun _ : Fin 1 => x 0) 0 b := let ⟨e, he, a⟩ := h
  ⟨fun _ => e 0, (Fin.sum_univ_one _).trans_le ((single_le_sum (f := fun i => e i ^ 2) (fun _ _ => sq_nonneg _)
    (mem_univ 0)).trans he), fun _ => a 0⟩
theorem symm_eq (c : Vec 60 ZQ) : coefficients.symm c = Rows.ring c :=
  (LinearEquiv.symm_apply_eq coefficients).2 ((coef_red _).trans (funext fun i => by rw [Int.cast_natCast, ZMod.natCast_zmod_val])).symm
theorem inRows_eq (D : LockSecret) : (setup H t n bad).inRows D = ringElement (lockInRows D) := by
  refine (LinearEquiv.symm_apply_eq coefficients).2 ((coef_red _).trans (funext fun i => ?_)).symm
  unfold lockInRows
  dsimp only
  split_ifs
  exacts [rfl, Int.cast_zero]
theorem norm_le {v : Coefficients} {b : ℕ} (h : ∑ i, v i ^ 2 ≤ (b : ℤ) ^ 2) : Bind.norm v ≤ b :=
  sqrt_le_iff.2 ⟨Nat.cast_nonneg _, by exact_mod_cast h⟩

theorem join_up {A : Type} [AddCommGroup A] {a b g c : A} (h : a = g) (h' : c = b - a) : b = g + c := by
  rw [h', ← h, add_sub_cancel]
theorem phase_any (E : Sign.Engine) (S : Up.Setup E) (κ : Keys E) (k) (ct : S.Ct) : S.phase κ (S.switch κ.table k ct) =
    S.coef.symm (E.switch κ.table.sub κ.table.a' k (S.coef ct.1, S.coef ct.2)).1 +
      S.coef.symm (E.switch κ.table.sub κ.table.a' k (S.coef ct.1, S.coef ct.2)).2 * S.secret κ.x' := rfl
theorem phase_here (κ : Keys (engine Z dS)) (y : CiphertextCoefficients) :
    (setup H t n bad).coef.symm y.1 + (setup H t n bad).coef.symm y.2 * (setup H t n bad).secret κ.x' =
      coefficients.symm y.1 + coefficients.symm y.2 * ringElement κ.x' := rfl
theorem phase_of (κ : Keys (engine Z dS)) (k : Fin 5) (ct : RQ × RQ) {y}
    (h : (engine Z dS).switch κ.table.sub κ.table.a' k ((setup H t n bad).coef ct.1, (setup H t n bad).coef ct.2) = y) :
    (setup H t n bad).phase κ ((setup H t n bad).switch κ.table k ct) =
      coefficients.symm y.1 + coefficients.symm y.2 * ringElement κ.x' := by
  subst h
  exact (phase_any _ (setup H t n bad) κ k ct).trans (phase_here κ _)
theorem phase_switch (κ : Keys (engine Z dS)) (k : Fin 5) (ct : RQ × RQ) :
    let y := gswProduct κ.table.sub κ.table.a' k (coefficients ct.1, coefficients ct.2)
    (setup H t n bad).phase κ ((setup H t n bad).switch κ.table k ct) = Rows.ring y.1 + Rows.ring y.2 * ringElement κ.x' := by
  intro y
  rw [← symm_eq, ← symm_eq]
  exact phase_of κ k ct rfl
theorem switched : Switched := by
  intro K Z dS H t n bad κ S ternary short k (ct : RQ × RQ)
  have pay := (Rows.payloads_held (engine Z dS) κ.x κ.k κ.x').1 k
  have holds : Rows.Holds κ.x' (fun _ => lockInRows (κ.k.D k)) κ.table.sub κ.table.a' k
      fun j => Rows.locks (Up.Held.error κ κ.table) ⟨4 * k + j, by omega⟩ := fun j => by
    have := pay ⟨j / 2, by omega⟩ ⟨j % 2, by omega⟩
    rw [show (⟨4 * k + 2 * (j / 2) + j % 2, by omega⟩ : Fin 20) = ⟨4 * k + j, by omega⟩ from Fin.ext (by dsimp only; omega)] at this
    exact join_up this (Rows.cut8_centred ((Up.Held.error κ κ.table).2.2.2 ⟨4 * k + j, by omega⟩))
  obtain ⟨u, small, law⟩ := Rows.switched_held _ _ _ _ k _ ternary (fun j => norm_le (b := 42200) (short _)) holds
    (coefficients ct.1, coefficients ct.2)
  have back (x : RQ) : Rows.ring (coefficients x) = x := (symm_eq _).symm.trans (coefficients.symm_apply_apply x)
  have := within_red (small.trans_eq (congrArg _ q6_eq.symm))
  rw [← sub_eq_iff_eq_add'.2 law, back, back, ← phase_switch (H := H) (t := t) (n := n) (bad := bad),
    ← inRows_eq (H := H) (t := t) (n := n) (bad := bad)] at this
  exact this

theorem junk_misses {D : Coefficients} (low : Low D) (J) (i : Fin 15360) (hi : i.val % 256 < 16) : coefficients (ringElement D * junk J) i = 0 := by
  choose u hu using fun n : Fin 15 => RingOk.element_bijective.2 (RingOk.element D * RingOk.X ^ (16 * (n.val + 1)))
  have e : ringElement D * junk J = ringElement (∑ n, J n • u n) := by
    rw [ringElement, ringElement, junk, ← map_mul, ← RingOk.elementL_apply (∑ n, _), map_sum, mul_sum]
    simp only [map_smul, RingOk.elementL_apply, hu, mul_smul_comm]
  rw [e, coef_red]
  beta_reduce
  rw [Finset.sum_apply, sum_eq_zero fun n _ => ?_, Int.cast_zero]
  rw [Pi.smul_apply, misses D (u n) (n + 1) low (by omega) (by omega) (hu n) i hi, smul_zero]
theorem junk_met (J) : (setup H t n bad).Junk (junk J) := by
  refine ⟨?_, fun D => funext fun i => ?_⟩
  · have := junk_misses (D := Bind.ones) (fun k h => if_neg (by omega)) J 0 (by decide)
    rwa [ringElement, Bind.elt_ones, map_one, one_mul] at this
  · rw [inRows_eq, lockColumns]
    split_ifs with h
    exacts [junk_misses (Rows.placed_held D).1 J _ (by simp only [lockPosition]; omega), rfl]
theorem lane_le (D : LockSecret) (light : ∑ i, D i ^ 2 ≤ 729) (σ : RingOk →+* ℂ) : ‖σ (RingOk.element (lockInRows D))‖ ≤ 729 := by
  let g (k : Fin 15360) : Fin (4 * 256) := let n := 16 * (k.val / 256) + k.val % 16; ⟨256 * (n / 240) + n % 240, by omega⟩
  have each (k) : |(lockInRows D k : ℝ)| ≤ if k.val % 256 < 16 then (D (g k) : ℝ) ^ 2 else 0 := by
    unfold lockInRows
    dsimp only
    split_ifs with h
    · rw [show (⟨_, _⟩ : Fin (4 * 256)) = g k from Fin.ext (by simp only [g, show k.val % 16 = k.val % 256 by omega])]
      exact_mod_cast (Int.le_self_sq _).trans_eq (sq_abs (D (g k)))
    · simp
  refine (Rows.hom_le σ _).trans ((sum_le_sum fun k _ => each k).trans ?_)
  rw [← sum_filter, ← sum_image (f := fun i => (D i : ℝ) ^ 2) fun i hi j hj e => ?_]
  · exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _).trans (by exact_mod_cast light)
  · have := (mem_filter.1 (mem_coe.1 hi)).2; have := (mem_filter.1 (mem_coe.1 hj)).2
    simp only [g, Fin.ext_iff] at e; exact Fin.ext (by omega)
theorem junked : Junked := by
  intro K Z dS H t n bad S
  refine ⟨junk_met, fun κ ct r cap B pos lanes ⟨v, J, e, sum, near, size⟩ => ?_⟩
  have Q : 0 ≤ B * realQ := mul_nonneg pos (by norm_num [realQ])
  rw [finsum_eq_sum_of_fintype, ← wide_sq] at size
  have size := le_of_pow_le_pow_left₀ two_ne_zero Q size
  refine ⟨v, junk J, ringElement e, sum, junk_met J, near, within_first (within_red (by linarith [le_wide e])), fun k => ?_⟩
  obtain ⟨u, hu⟩ := RingOk.element_bijective.2 (RingOk.element e * RingOk.element (lockInRows (κ.k.D k)))
  have := (le_wide u).trans ((congrArg (‖wide ·‖) hu).trans_le (wide_mul _ (by norm_num) (lane_le _ (lanes k))))
  have := within_red (u := u) (b := 729 * (B / 16)) (by linarith)
  rw [show ringElement u = ringElement (lockInRows (κ.k.D k)) * ringElement e by rw [ringElement, ringElement, ringElement, hu, ← map_mul, mul_comm],
    ← inRows_eq (H := H) (t := t) (n := n) (bad := bad)] at this
  exact Up.Sums.within_columns this
theorem caps : Caps := by
  have up (a : ℝ) (p b : ℕ) (e : a * (100 : ℕ) = p) (h : b ^ 100 ≤ 2 ^ p) (hb : 0 < b) : (2 : ℝ) ^ (-a) ≤ 1 / b := by
    rw [rpow_neg zero_le_two, one_div]
    exact inv_anti₀ (by exact_mod_cast hb) (le_of_pow_le_pow_left₀ (n := 100) (by norm_num) (by positivity)
      (by rw [Range.real_rpow_pow e]; exact_mod_cast h))
  have down (a : ℝ) (p b : ℕ) (e : a * (100 : ℕ) = p) (h : 2 ^ p < b ^ 100) : 1 / b ≤ (2 : ℝ) ^ (-a) := by
    rw [rpow_neg zero_le_two, one_div]
    exact inv_anti₀ (by positivity) (Range.rpow_lt_nat b p 100 (by norm_num) e h).le
  have a := up 120.5 12050 (2 ^ 120) (by norm_num) (by decide +kernel) (by norm_num)
  have b := up 104.3 10430 (20170 * 2 ^ 90) (by norm_num) (by decide +kernel) (by norm_num)
  have c := up 142 14200 (2 ^ 142) (by norm_num) (by decide +kernel) (by norm_num)
  have d := down 101.49 10149 (2877 * 2 ^ 90) (by norm_num) (by decide +kernel)
  have e := up 123 12300 (2 ^ 123) (by norm_num) (by decide +kernel) (by norm_num)
  have f := down 118.4 11840 (338 * 2 ^ 110) (by norm_num) (by decide +kernel)
  norm_num [Caps, realQ] at a b c d e f ⊢
  constructor <;> linarith
end Graupel.Proof.Two.Actual
