import MoulinTracked.Proof.Game.Game
import MoulinTracked.Proof.Game.Tie
import MoulinTracked.Statement.Table
import Moulin.Proof.Rejection.InterD
import Moulin.Proof.Renyi.Flat
import Moulin.Proof.Renyi.HClose2
import Moulin.Proof.Renyi.HNormH
import Moulin.Proof.Renyi.HRem
import Moulin.Proof.Renyi.HTab
import Moulin.Proof.Renyi.MoulinTracked
import Moulin.Proof.Renyi.MoulinTrackedLife
open MoulinTracked.Proof.Closing
open MeasureTheory Matrix Finset
open scoped ENNReal
noncomputable section
namespace MoulinTracked.Proof.Game.Tab
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs Moulin.Proof.Renyi.FlatM Moulin.Proof.Outcomes Moulin.Proof.Outcomes.Blocks MoulinTracked.Table Moulin

theorem bit109 : ∀ d < 109, (qrMask 109).testBit d = (List.range 109).any fun k => k * k % 109 == d := by decide +kernel
theorem bit5 : ∀ d < 5, (qrMask 5).testBit d = (List.range 5).any fun k => k * k % 5 == d := by decide +kernel
theorem conf_eq {p a b : ℕ} (hp : 0 < p) (h : ∀ d < p, (qrMask p).testBit d = (List.range p).any fun k => k * k % p == d)
    (ha : a ≤ p) (hb : b ≤ p) : conference p a b = conf p a b := by
  unfold conference conf chi
  by_cases h1 : a = b
  · simp only [if_pos h1]
  by_cases h2 : a = 0 ∨ b = 0
  · simp only [if_neg h1, if_pos h2]
  have h3 : (a + p - b) % p ≠ 0 := fun e => by
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero e
    have : c = 1 := by
      have l1 : p * 0 < p * c := by omega
      have l2 : p * c < p * 2 := by omega
      have := Nat.lt_of_mul_lt_mul_left l1
      have := Nat.lt_of_mul_lt_mul_left l2
      omega
    subst this; omega
  rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, if_neg h3, h _ (Nat.mod_lt _ hp)]
theorem ones_eq : ∀ k x, ones x k = pc x k
  | 0, _ => rfl
  | k + 1, x => by rw [ones, pc, ones_eq k, Nat.and_one_is_mod, Nat.shiftRight_one]
def split3 : Fin 84480 ≃ I84480 :=
  (finProdFinEquiv (m := 220) (n := 12 * 32)).symm.trans ((Equiv.refl _).prodCongr finProdFinEquiv.symm)
theorem mixer_eq (r c : Fin 84480) : Table.mixer r c = builtM (split3 r) (split3 c) := by
  have e : builtM (split3 r) (split3 c) = p2 109 (r / 384) (c / 384) *
      (p2 5 (r % 384 / 32) (c % 384 / 32) * syl 5 (r % 384 % 32) (c % 384 % 32)) := rfl
  have := r.2; have := c.2
  rw [e, Table.mixer, Table.paley, Table.paley, p2, p2, syl, conf_eq (by norm_num) bit109 (by omega) (by omega),
    conf_eq (by norm_num) bit5 (by omega) (by omega), ones_eq, show r.val % 384 % 32 = r % 32 by omega,
    show c.val % 384 % 32 = c % 32 by omega, mul_assoc]
def U : Matrix (Fin 84480) (Fin 84480) ℝ := Ubuilt.submatrix split3 split3
theorem flat_sub {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) {V : Matrix ι ι ℝ}
    (h : Flat V) : Flat (V.submatrix e e) where
  orth := by rw [transpose_submatrix, submatrix_mul_equiv, h.orth, submatrix_one_equiv]
  flat a i := by rw [submatrix_apply, h.flat, Fintype.card_congr e]
theorem rows_eq : ∀ i k, Table.rows i k = H.row i k := by decide
theorem value_eq (ω : Table.Source) : ω.value = H.tv ω := by
  rw [H.tv_eq, Table.Source.value, H.dotR, H.sel]
  simp only [rows_eq, Bool.not_eq_true']
  rfl
def W : PSrc Unit Table.Block (Fin 84480) := ⟨fun _ => 1, fun _ => zero_le_one, by simp, fun _ => srcG H.law H.rho U⟩
theorem x_gen {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] (L : Law Ω) (ρ a b : ℝ) (V : Matrix ι ι ℝ)
    (M : ι → ι → ℤ) (f : Ω → ℤ) (hV : ∀ g h, V g h = a⁻¹ * M g h) (hf : ∀ ω, L.val ω = f ω / b)
    (s : (ι → Bool) × (ι → Ω)) (g : ι) :
    (srcG L ρ V).x s g = ρ / (a * b) * ((sign (s.1 g) * ∑ h, M g h * f (s.2 h) : ℤ) : ℝ) := by
  show ρ * (sgn s.1 g * ∑ h, V g h * L.val (s.2 h)) = _
  rw [Int.cast_mul, Int.cast_sum, sign_cast, sgn]
  simp only [hV, hf, mul_sum, Int.cast_mul]
  exact sum_congr rfl fun h _ => by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
theorem tie : Tie (H := 84480) Table.source W H.rho fun _ => Table.Block.mixed where
  fits := by norm_num
  var_pos := by norm_num [Table.source]
  split_pos := by norm_num [Table.source]
  rho_pos := Real.sqrt_pos.2 (by norm_num)
  rho_sq := by rw [H.rho_sq]; norm_num [Table.source]
  u _ _ := rfl
  w _ _ _ := rfl
  x _ s g := by
    have e : √Table.source.variance = √84480 * H.σ := by
      rw [H.σ, ← Real.sqrt_mul (by norm_num)]; congr 1; norm_num [Table.source, H.V, H.Htab.V]
    rw [e]
    exact x_gen H.law H.rho _ _ U Table.mixer Table.Source.value (fun g h => by rw [mixer_eq]; exact Ubuilt_eq _ _)
      (fun ω => by rw [value_eq]; rfl) s g
  nonce _ _ _ := rfl

theorem blocks {ι J Act D β : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [Countable Act] [Fintype D]
    [Nonempty D] [Fintype β] [DecidableEq β] {Y : Layout ι J} {V : Matrix ι ι ℝ} {A : β → ActsD Y Act D}
    {bb Smax cap : β → ℝ} (hH : Fintype.card ι = 84480) (hU : Flat V) (hJ : Fintype.card J ≤ 30)
    (hb0 : ∀ B, 0 < bb B) (hb : ∀ B, 30 * bb B ^ 2 * (161 / 160) ≤ 297 / 2500)
    (h9 : ∀ B, 8999995 / 1000000 * bb B ≤ Smax B) (hcap : ∀ B, 167996 / 10000 * bb B ≤ cap B)
    (hG : ∀ B, GateD H.rho (bb B) (Smax B) (cap B) (369 / 500) (989 / 1000) (1 / 2 ^ 41) (A B)) :
    ConclB (srcG H.law H.rho V) H.rho A 512 H2.Cl.s0q H2.Cl.sigq H2.Cl.epsq := by
  have hρ : 0 < H.rho := Real.sqrt_pos.2 (by norm_num)
  have hcb : (989 / 1000 : ℝ) * (1 + 1 / 2 ^ 41) ≤ 1 := by norm_num
  refine interB (Smax := Smax) (cap := cap) _ (by rw [H.rho_sq]; norm_num) (fun B => (hG B).g_nonneg)
    (fun B => (hG B).g_pos) (fun B j a => ((hG B).g_le j a).trans_lt (by norm_num)) (fun B => (hG B).nonneg)
    (fun B => (hG B).le_one) (fun B => (hG B).shut) (fun B => beL_nonneg (hG B) (by positivity) hcb) (by norm_num)
    (by exact_mod_cast (by decide +kernel : (1 : ℚ) ≤ H2.Cl.s0q))
    (by exact_mod_cast (by decide +kernel : (1 : ℚ) ≤ H2.Cl.sigq))
    (by exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ H2.Cl.epsq)) fun B => ?_
  have hS := StepP.stepMoulinTracked' hρ H.rho_sq (hb0 B) (hb B) (h9 B) (hcap B) (by positivity) (by norm_num) (gate_one (hG B))
  have hC := H2.close2 (gb := 369 / 500) (cb := 989 / 1000) (ρ0 := 1 / 2 ^ 41) (c := StepP.cH) (by norm_num)
    (by norm_num [H2.Cl.gbq]) (by norm_num) (by norm_num [H2.Cl.cbq]) (by positivity) (by norm_num [H2.Cl.r0q]) stepB_H
  rw [← hH] at hC
  exact blockPot (a2 := 510) hρ H.rho_lt hU (by positivity) hJ hcb (hG B) hS
    (H.normOK_src H.law hρ.le H.rho_lt ⟨hH, hU, H.dbh⟩ H.specRem) hC

theorem procP_unit {ι J V D β A₀ Ξ : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [Countable V] [Fintype D]
    [Fintype β] [DecidableEq β] [MeasurableSpace A₀] [Fintype Ξ] {Y : Layout ι J} (W : PSrc Unit Ξ ι) (hu : W.u () = 1)
    (ρ : ℝ) (A : β → ActsD Y V D) (μ : Measure A₀) (ch : ∀ t, HsD (A₀ × (β → Unit)) D ι t → Ad.Move β J V)
    (hch : ∀ t, Measurable (ch t)) (T : ℕ) :
    procP W ρ A μ ch hch T = procB (W.S ()) ρ A (μ.map fun a => (a, fun _ => ())) ch hch T := by
  unfold procP
  rw [Fintype.sum_unique]
  simp only [hu, prod_const_one, ENNReal.ofReal_one, one_smul]
  rfl

theorem exact : Rejection.Bounded Table.source 0.06273 ∞ (fun n Q ε =>
    ENNReal.ofReal ((H2.Cl.s0q : ℝ) ^ min n Q * (H2.Cl.sigq : ℝ) ^ Q) ^ (1 / ((512 : ℕ) : ℝ)) * ε ^ (511 / 512 : ℝ) +
      (min n Q : ℕ) * ENNReal.ofReal H2.Cl.epsq) fun _ _ => True := by
  refine bounded_of tie fun k hk A _ n O B hB A₀ _ μ _ ch hch hL T M _ hM E hE => ?_
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : IsProbabilityMeasure (μ.map fun a => (a, fun _ : Fin n => ())) :=
    (Measure.isProbabilityMeasure_map_iff (meas_pair _).aemeasurable).2 inferInstance
  have h := blocks (β := Fin n) (Fintype.card_fin _) (flat_sub split3 flat_Ubuilt) (Fintype.card_fin 30).le
    (fun i => by have := (hB i).1; positivity) (fun i => by have := (hB i).1; have := (hB i).2.1; nlinarith)
    (fun i => by have := (hB i).1; linarith) (fun i => by have := (hB i).1; linarith) (fun i => (hB i).2.2.1)
    _ (μ.map fun a => (a, fun _ => ())) ch hch hL T M hM E hE
  rw [procP_unit W rfl, procP_unit W rfl]
  rw [Fintype.card_fin, show (((512 : ℕ) : ℝ) - 1) / (512 : ℕ) = 511 / 512 by norm_num] at h
  exact h

theorem claim : Table.Claim := by
  have two (m : ℕ) : ENNReal.ofReal (1 / 2 ^ m) = 1 / 2 ^ m := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two]; simp
  have a1 : (1 : ℝ) ≤ H2.Cl.s0q := by exact_mod_cast (by decide +kernel : (1 : ℚ) ≤ H2.Cl.s0q)
  have a2 : (1 : ℝ) ≤ H2.Cl.sigq := by exact_mod_cast (by decide +kernel : (1 : ℚ) ≤ H2.Cl.sigq)
  have cast {x y : ℚ} (h : x ≤ y) : (x : ℝ) ≤ y := (Rat.cast_le (K := ℝ)).2 h
  refine ⟨Bounded.mono exact (fun _ _ _ => trivial) fun n M ε _ => ?_,
    Bounded.mono exact (fun _ _ _ => trivial) fun n M ε q => ?_,
    Bounded.mono exact (fun _ _ _ => trivial) fun n M ε q => ?_,
    Bounded.mono exact (fun _ _ _ => trivial) fun n M ε q => ?_⟩
  · have up {x : ℚ} {p m : ℕ} (h : x ≤ 1 + p / 2 ^ m) : ENNReal.ofReal x ≤ 1 + p / 2 ^ m := by
      have h' := cast h
      push_cast at h'
      refine (ENNReal.ofReal_le_ofReal h').trans ?_
      rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
      exact add_le_add le_rfl (ofReal_le_two le_rfl)
    refine add_le_add (mul_le_mul_left ?_ _) ?_
    · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
        Nat.cast_ofNat]
      have := up (x := H2.Cl.s0q) (p := 227) (m := 70) (by decide +kernel)
      have := up (x := H2.Cl.sigq) (p := 495) (m := 69) (by decide +kernel)
      simp only [Nat.cast_ofNat] at *
      gcongr
    · have := ofReal_le_two (x := H2.Cl.epsq) (p := 101) (r := 205) (by
        have := cast (by decide +kernel : H2.Cl.epsq ≤ 101 / 2 ^ 205); push_cast at this ⊢; exact this)
      exact mul_le_mul_right (by simpa only [Nat.cast_ofNat] using this) _
  · have a3 : (H2.Cl.s0q : ℝ) * H2.Cl.sigq ≤ 1 + 96 / 5 / 2 ^ 64 := by
      have := cast (by decide +kernel : H2.Cl.s0q * H2.Cl.sigq ≤ 1 + 96 / 5 / 2 ^ 64)
      push_cast at this; exact this
    obtain ⟨b1, b2⟩ := factor_le (eps := (H2.Cl.epsq : ℝ)) (k := 10024 / 10000) (a := 512) (nb := n) (by norm_num) a1 a2
      (by norm_num) q (pow_le_of_small (y := 3 / 1280) (by positivity) a3 (by push_cast; norm_num) (by norm_num)
        (by norm_num) (by norm_num))
    refine add_le_add (mul_le_mul_left (b1.trans (ofReal_le_div (p := 10024) (q := 10000) (by norm_num) (by norm_num))) _)
      (b2.trans ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← two]
    refine ENNReal.ofReal_le_ofReal ?_
    have := cast (by decide +kernel : 2 ^ 60 * H2.Cl.epsq ≤ 1 / 2 ^ 138)
    push_cast at this
    rw [Nat.cast_pow, Nat.cast_ofNat]; exact this
  · obtain ⟨b1, b2⟩ := moulin_tracked_numbers (nb := n) q
    exact add_le_add (mul_le_mul_left (b1.trans (ofReal_le_div (p := 1039) (q := 1000) (by norm_num) (by norm_num))) _)
      (b2.trans_eq (two _))
  · obtain ⟨b1, b2⟩ := moulin_tracked_life_uses (nb := n) q
    exact add_le_add (mul_le_mul_left (b1.trans (ofReal_le_div (p := 1058) (q := 1000) (by norm_num) (by norm_num))) _)
      (b2.trans ((ENNReal.ofReal_le_ofReal (by norm_num)).trans_eq (two _)))
end MoulinTracked.Proof.Game.Tab
