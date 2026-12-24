import Sylvanite.Proof.Math.Live.LiftVar
import Sylvanite.Proof.Math.Nizk.Prob
/-! Cantelli's inequality for sums of squared norms of lifts. -/
open Finset ENNReal PMF
namespace Sylvanite.Live
open Lift Privacy Consts

section
variable {α ι : Type} [Fintype α] [Nonempty α] [Fintype ι] [DecidableEq ι]

theorem av_coord (i : ι) (f : α → ℝ) (g : (ι → α) → ℝ)
    (hg : ∀ x a, g (Function.update x i a) = g x) :
    (av fun x : ι → α => f (x i) * g x) = av f * av g := by
  let e := Equiv.funSplitAt i α
  have k (F : (ι → α) → ℝ) : av F = av fun a => av fun r => F (e.symm (a, r)) := by
    simp only [av, ← Finset.sum_div, ← Fintype.sum_prod_type', e.symm.sum_comp F,
      Fintype.card_congr e, Fintype.card_prod]
    push_cast; rw [div_div, mul_comm]
  have a₀ : α := Classical.arbitrary α
  have u (a r) : g (e.symm (a, r)) = g (e.symm (a₀, r)) := by
    rw [← hg _ a₀]; congr 1; funext j
    by_cases h : j = i
    · subst h; simp [e]
    · simp [e, h]
  rw [k, k g]
  simp only [u, show ∀ a r, e.symm (a, r) i = a from fun a r => by simp [e], av_const_mul, av_const]
  simp only [mul_comm (f _), av_const_mul]; ring

theorem Pr_le_av {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) {E : α → Prop} (h : ∀ x, E x → 1 ≤ f x) :
    Pr (uniformOfFintype α) E ≤ ENNReal.ofReal (av f) := by
  classical
  rw [Pr_eq_tsum, tsum_fintype, av, Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun x _ => by
    have := hf x; positivity]
  refine sum_le_sum fun x _ => ?_
  split_ifs with hx
  · rw [uniformOfFintype_apply, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ← one_div]
    gcongr; exact ENNReal.one_le_ofReal.2 (h x hx)
  · exact zero_le

/-- For independent copies with mean within `e` of zero and second moment at most `V`. -/
theorem cantelli {Y : α → ℝ} {e V b T : ℝ} (hm : |av Y| ≤ e) (hV : (av fun x => Y x ^ 2) ≤ V)
    (hb : 0 ≤ b) (hT : 0 < T) :
    Pr (uniformOfFintype (ι → α)) (fun x => T ≤ ∑ i, Y (x i)) ≤ ENNReal.ofReal
      ((Fintype.card ι * V + (Fintype.card ι * e) ^ 2 + 2 * b * (Fintype.card ι * e) + b ^ 2)
        / (T + b) ^ 2) := by
  have hTb : 0 < T + b := by linarith
  refine (Pr_le_av (f := fun x => 1 / (T + b) ^ 2 * (∑ i, Y (x i) + b) ^ 2)
    (fun _ => by positivity) fun x hx => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · rw [one_div, ← div_eq_inv_mul, one_le_div (by positivity)]; gcongr
  rw [av_const_mul, one_div, ← div_eq_inv_mul]
  gcongr
  have h1 (i : ι) (f : α → ℝ) : (av fun x : ι → α => f (x i)) = av f := by
    simpa [av_const] using av_coord i f (fun _ => 1) fun _ _ => rfl
  have he : av Y * av Y ≤ e ^ 2 := by rw [← pow_two, ← sq_abs]; gcongr
  have h2 (i j : ι) : (av fun x : ι → α => Y (x i) * Y (x j)) ≤ (if j = i then V else 0) + e ^ 2 := by
    split_ifs with h
    · subst h; simp only [← pow_two]; rw [h1 j fun a => Y a ^ 2]; nlinarith [sq_nonneg e]
    · rw [av_coord i Y (fun x => Y (x j)) fun x a => by rw [Function.update_of_ne h], h1, zero_add]
      exact he
  have e1 (x : ι → α) : (∑ i, Y (x i) + b) ^ 2 =
      ∑ i, ∑ j, Y (x i) * Y (x j) + (2 * b * ∑ i, Y (x i) + b ^ 2) := by
    rw [← sum_mul_sum]; ring
  simp only [e1, av_add, av_const_mul, av_sum, av_const, h1]
  have h3 := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun j (_ : j ∈ univ) => h2 i j
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul] at h3 ⊢
  have h4 : Fintype.card ι * av Y ≤ Fintype.card ι * e := by gcongr; exact (le_abs_self _).trans hm
  nlinarith [mul_le_mul_of_nonneg_left h4 hb]
end

/-- The squared norm of a uniform lift has mean `64 t256Sq / 3 ± 1/1000` and variance at most `liftVar`. -/
def LiftMoments (P : Params) : Prop :=
  |av fun μ : P.F => (Neg.nsq (P.short μ) : ℝ) - num(64 * t256Sq) / 3| ≤ 1 / 1000 ∧
    (av fun μ : P.F => ((Neg.nsq (P.short μ) : ℝ) - num(64 * t256Sq) / 3) ^ 2) ≤ num(liftVar)

/-- A bound on the chance that `τ` lifts have squared norm above `F`: Cantelli's, with `b` free, plus the
distance of `τ` wide samples from uniform. -/
def liftTail (τ F b : ℕ) : ℚ :=
  (τ * num(liftVar) + (τ / 1000) ^ 2 + 2 * b * (τ / 1000) + b ^ 2) / (F + 1 - τ * (num(64 * t256Sq) / 3) + b) ^ 2
    + τ / 2 ^ num(64 * wideWords - fpBits - 4)

theorem div_pow_le {p a b : ℕ} (h : p < 2 ^ b) : (p : ℝ≥0∞) / 2 ^ (a + b) ≤ (2 ^ a)⁻¹ := by
  rw [ENNReal.div_le_iff (by simp) (by simp), pow_add, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  exact_mod_cast h.le

theorem Pr_lifts_long {P : Params} (h : LiftMoments P) (hp : P.p < 2 ^ num(fpBits + 4)) {ι : Type} [Fintype ι]
    {F : ℕ} (b : ℕ) (hF : Fintype.card ι * num(64 * t256Sq) < 3 * (F + 1)) :
    Pr (piPMF fun _ : ι => (uniformOfFintype _).map (wideP P))
      (fun k => (F : ℤ) < ∑ i, Neg.nsq (P.short (k i)))
      ≤ ENNReal.ofReal (liftTail (Fintype.card ι) F b) := by
  classical
  have he : (P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords) ≤ (2 ^ num(64 * wideWords - fpBits - 4))⁻¹ :=
    div_pow_le (a := num(64 * wideWords - fpBits - 4)) (b := num(fpBits + 4)) hp
  clear hp
  have c := Close.piPMF fun _ : ι => (wideP_dom P).close
  rw [piPMF_uniform] at c
  have hF : (Fintype.card ι * num(64 * t256Sq) : ℝ) < 3 * (F + 1) := by exact_mod_cast hF
  have k := cantelli (ι := ι) h.1 h.2 (b := b) (T := F + 1 - Fintype.card ι * (num(64 * t256Sq) / 3))
    (by positivity) (by linarith)
  generalize (P.p : ℝ≥0∞) / 2 ^ num(64 * wideWords) = ε at c he
  refine (c _).1.trans ?_
  rw [liftTail]; push_cast
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ((Pr_mono _ fun x _ hx => ?_).trans (k.trans_eq (by congr 2; ring))) ?_
  · have : ((F + 1 : ℤ) : ℝ) ≤ (∑ i, Neg.nsq (P.short (x i)) : ℤ) := by exact_mod_cast hx
    simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    push_cast at this; linarith
  · rw [add_zero, sum_const, card_univ, nsmul_eq_mul, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_natCast, div_eq_mul_inv (Fintype.card ι : ℝ≥0∞),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    gcongr

theorem Pr_lift_long {P : Params} (h : LiftMoments P) (hp : P.p < 2 ^ num(fpBits + 4)) (b : ℕ)
    (hF : num(64 * t256Sq) < 3 * (P.Fh2 + 1)) :
    Pr (uniformOfFintype _) (fun r => (P.Fh2 : ℤ) < Neg.nsq (P.short (wideP P r)))
      ≤ ENNReal.ofReal (liftTail 1 P.Fh2 b) := by
  have := Pr_lifts_long h hp (ι := Fin 1) (F := P.Fh2) b (by simpa using hF)
  rw [← piPMF_map (f := fun _ => wideP P), piPMF_uniform, Pr_map] at this
  refine le_of_eq_of_le ?_ this
  rw [← Nizk.Pr_U_coord (0 : Fin 1)]
  simp

open PrimeCert in
theorem liftMoments {P : Params} (hp : P.p = Cat3.p) (hd : P.d = 256)
    (ht : ∀ i, Neg.coeff P.t i = Cat3.t256.getD i 0)
    (ht' : ∀ i, Neg.coeff P.t' i = Cat3.tPrime256.getD i 0) : LiftMoments P := by
  have gen {p : ℕ} [Fact p.Prime] (hp : p = Cat3.p) : (y256 : ZMod p) ^ 256 = -1 ∧
      |av (normSq (y256 : ZMod p) T256 256) - num(64 * t256Sq) / 3| ≤ 1 / 1000 ∧
      (av fun x => (normSq (y256 : ZMod p) T256 256 x - num(64 * t256Sq) / 3) ^ 2) ≤ num(liftVar) := by
    subst hp; exact ⟨y256_pow, moments256⟩
  obtain ⟨hy, m⟩ := gen hp
  set g : P.F := ((Cat3.tPrime256.getD 0 0 : ℤ) : P.F) with hgd
  have hg : g ≠ 0 := by
    rw [hgd, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, hp]; decide +kernel
  have e := nsq_short_eq P (by rw [hp]; decide +kernel) (y := y256) (g := g) (T := T256)
    (by rw [hd]; exact hy) (by rw [hd]; decide +kernel) ?_ fun i => ?_
  · have hy0 := mul_ne_zero hg (y_ne hy (by norm_num))
    simp only [LiftMoments, e, mul_assoc, hd]
    have a := fun f => av_affine hy0 0 f
    simp only [add_zero] at a
    rw [a fun x => normSq _ T256 256 x - num(64 * t256Sq) / 3, a fun x => (normSq _ T256 256 x - num(64 * t256Sq) / 3) ^ 2,
      av_sub, av_const]
    exact m
  · have k (T : List (ℤ × ℕ)) (hT : ∀ t ∈ T, t.2 < P.d) (i : Fin P.d) :
        Neg.coeff (T.map fun t => (t.1 : P.Rd) * Neg.x ℤ P.d ^ t.2).sum i =
          (T.map fun t => if t.2 = i.val then t.1 else 0).sum := by
      induction T with
      | nil => simp
      | cons t T ih =>
        have := congrFun (Privacy.coeff_x_pow (⟨t.2, hT t (by simp)⟩ : Fin P.d)) i
        simp only [List.map_cons, List.sum_cons, map_add, Pi.add_apply, Neg.coeff_intCast_mul,
          ih fun t ht => hT t (by simp [ht]), this, Pi.single_apply, Fin.ext_iff, eq_comm]
        simp
    ext i
    rw [k _ (by rw [hd]; decide +kernel), ht]
    exact (by decide +kernel : ∀ i < 256, Cat3.t256.getD i 0 =
      (T256.map fun t => if t.2 = i then t.1 else 0).sum) i (hd ▸ i.2)
  · have := (by decide +kernel : ∀ i < 256, (Cat3.p : ℤ) ∣
      Cat3.tPrime256.getD 0 0 * (y256 ^ (512 - i) : ℕ) - Cat3.tPrime256.getD i 0) i (hd ▸ i.2)
    rw [← hp, ← ZMod.intCast_eq_intCast_iff_dvd_sub] at this
    rw [ht', this, show 2 * P.d = 512 by omega]; push_cast; rfl

theorem never_long {P : Params} {B F : ℕ} (h : ∀ μ, Neg.nsq (P.short μ) ≤ B)
    (hF : (P.e + 1) * B ≤ F) (D : PMF (P.Blk → P.F)) :
    Pr D (fun k => (F : ℤ) < Neg.nsqV fun b => P.short (k b)) = 0 :=
  Nizk.Pr_eq_zero _ fun k => not_lt.2 <| (sum_le_card_nsmul _ _ _ fun b _ => h (k b)).trans (by
    simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]; exact_mod_cast hF)

theorem ofReal_rat_le {f r : ℚ} {x : ℝ} (h : f ≤ r) (e : (r : ℝ) = x) :
    ENNReal.ofReal f ≤ ENNReal.ofReal x := ENNReal.ofReal_le_ofReal (e ▸ Rat.cast_le.2 h)

theorem tries_le {f : ℚ} {e n : ℕ} (h0 : 0 ≤ f) (h : f ^ 64 * 2 ^ e ≤ 1) (hn : n = 1) :
    (n : ℝ≥0∞) * ENNReal.ofReal f ^ 64 ≤ (2 ^ e)⁻¹ := by
  have h : (f : ℝ) ^ 64 * 2 ^ e ≤ 1 := by exact_mod_cast h
  rw [hn, Nat.cast_one, one_mul, ENNReal.le_inv_iff_mul_le, ← ENNReal.ofReal_pow (by exact_mod_cast h0),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_one.2 h

end Sylvanite.Live
