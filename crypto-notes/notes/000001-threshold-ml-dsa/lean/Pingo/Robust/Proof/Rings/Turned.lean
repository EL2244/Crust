import Pingo.Robust.Statement.Image
import Glaze.Proof.Spectrum
import Common.Tools.RingConj
import Common.Tools.RingRot

/-! # The two moments of a turned sum

The squared norm is the sum of the squared norms and of the cross terms. Adding 256 to one exponent changes the sign of each cross term that reads it, so the
cross terms have mean zero and are uncorrelated. The mean square of one term follows from Parseval's identity. -/
noncomputable section
namespace Pingo.Robust.Proof.Rings
open Finset Function Common Common.Negacyclic Glaze.Proof
open scoped ComplexConjugate

/-- The inner product. -/
def dot (u v : Vec 6 ℝ) : ℝ := ∑ t, u t * v t

lemma dot_comm (u v : Vec 6 ℝ) : dot u v = dot v u := sum_congr rfl fun _ _ => mul_comm ..

lemma dot_rot (g : ZMod 512) (u v : Vec 6 ℝ) : dot (rot g u) (rot g v) = dot u v := by
  rw [dot, dot, ← Equiv.sum_comp (shiftE g 6) fun t => u t * v t]
  refine sum_congr rfl fun t _ => ?_
  rw [rot_apply, rot_apply]
  split_ifs <;> simp

lemma dot_rot_rot (g h : ZMod 512) (u v : Vec 6 ℝ) : dot (rot g u) (rot h v) = dot (rot (g - h) u) v := by
  rw [← dot_rot h (rot (g - h) u), rot_rot, add_sub_cancel]

lemma rot_half (v : Vec 6 ℝ) : rot 256 v = -v := by
  funext t
  rw [rot_apply, show shiftE 256 6 t = t from by
    rw [shiftE_apply, show (⟨(256 : ZMod 512).val % 256, _⟩ : Fin 256) = 0 from rfl, sub_zero]; exact finProdFinEquiv.apply_symm_apply t]
  exact if_pos (by simp [Negacyclic.flip, show (256 : ZMod 512).val = 256 from rfl])

/-! ## One cross term -/

lemma value_conj (a : Fin 256 → ℝ) (r : Fin 256) : Glaze.value (Negacyclic.conj a) r = conj (Glaze.value a r) := by
  unfold Glaze.value
  rw [map_sum, ← Equiv.sum_comp (Equiv.neg (Fin 256))]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, Complex.conj_ofReal, Equiv.neg_apply]
  by_cases hk : k = 0
  · simp [hk, Negacyclic.conj]
  have h1 : (-k).val + k.val = 256 := by
    have := k.2
    have : k.val ≠ 0 := fun e => hk (Fin.ext e)
    rw [Fin.val_neg, if_neg hk]; omega
  have h2 : Glaze.root r ^ (-k).val * Glaze.root r ^ k.val = -1 := by rw [← pow_add, h1, root_pow]
  have h3 := conj_root_pow r k
  rw [Negacyclic.conj, if_neg (neg_ne_zero.2 hk), neg_neg]
  push_cast
  linear_combination (-(a k : ℂ) * conj (Glaze.root r ^ k.val)) * h2 + ((a k : ℂ) * Glaze.root r ^ (-k).val) * h3

/-- The element `Σ v_l u_l*`, whose coefficients are the inner products of `v` with the turns of `u`. -/
def paired (u v : Vec 6 ℝ) (k : Fin 256) : ℝ := ∑ l, mul (elt v l) (Negacyclic.conj (elt u l)) k

lemma value_paired (u v : Vec 6 ℝ) (r : Fin 256) :
    Glaze.value (paired u v) r = ∑ l, Glaze.value (elt v l) r * conj (Glaze.value (elt u l) r) := by
  have one (l) : Glaze.value (mul (elt v l) (Negacyclic.conj (elt u l))) r = Glaze.value (elt v l) r * conj (Glaze.value (elt u l) r) := by
    rw [← value_conj]
    exact value_times _ _ r
  simp only [← one]
  simp only [Glaze.value, paired, Complex.ofReal_sum, sum_mul]
  exact sum_comm

/-- Over all turns, the squared inner products sum to twice the squared norm of this element. -/
lemma sum_dot_sq (u v : Vec 6 ℝ) : ∑ g, dot (rot g u) v ^ 2 = 2 * ∑ k, paired u v k ^ 2 := by
  have e (g : ZMod 512) : dot (rot g u) v = ∑ k, (mono g k : ℝ) * paired u v k := (dot_comm ..).trans (dot_scale (mono g) v u)
  simp only [e]
  refine (Fin.sum_univ_add (a := 256) (b := 256) fun g => (∑ k, (mono g k : ℝ) * paired u v k) ^ 2).trans ?_
  rw [two_mul]
  refine congrArg₂ _ (sum_congr rfl fun g _ => ?_) (sum_congr rfl fun g _ => ?_)
  · have (k : Fin 256) : mono (Fin.castAdd 256 g) k = if k = g then 1 else 0 :=
      show (if g.val = k.val then 1 else if g.val = k.val + 256 then -1 else 0 : ℤ) = _ by simp only [Fin.ext_iff]; split_ifs <;> omega
    simp [this]
  · have (k : Fin 256) : mono (Fin.natAdd 256 g) k = if k = g then -1 else 0 :=
      show (if 256 + g.val = k.val then 1 else if 256 + g.val = k.val + 256 then -1 else 0 : ℤ) = _ by
        simp only [Fin.ext_iff]; split_ifs <;> omega
    simp only [this]
    simp

/-- The spectrum is the same at conjugate roots. -/
lemma spectrum_rev (e : Vec 6 ℝ) (r : Fin 256) : spectrum e r.rev = spectrum e r := by
  simp only [spectrum, value_eq]
  rw [show Spectral.zz r.rev = conj (Spectral.zz r) by rw [Spectral.conj_zz r r.2, Fin.val_rev]; congr 1; omega]
  simp only [Spectral.ev_conj, Complex.norm_conj]

lemma sum_roots {f : Fin 256 → ℝ} (h : ∀ r, f r.rev = f r) : ∑ r, f r = 2 * ∑ r with r.val < 128, f r := by
  rw [← sum_filter_add_sum_filter_not univ fun r : Fin 256 => r.val < 128, two_mul]
  congr 1
  refine sum_equiv Fin.revPerm (fun r => ?_) fun r _ => (h r).symm
  simp only [mem_filter, mem_univ, true_and, Fin.revPerm_apply, Fin.val_rev]
  omega

/-- **The mean square of a cross term** is at most `2 Σ G G'` over one root of each conjugate pair. -/
lemma mean_dot_sq (u v : Vec 6 ℝ) : (∑ g, dot (rot g u) v ^ 2) / 512 ≤ 2 * ∑ r with r.val < 128, spectrum u r * spectrum v r := by
  rw [← sum_roots fun r => by rw [spectrum_rev, spectrum_rev], sum_dot_sq, ← avg_value_sq, Glaze.avg]
  have (r : Fin 256) : ‖Glaze.value (paired u v) r‖ ^ 2 ≤ 256 ^ 2 * (spectrum u r * spectrum v r) := by
    rw [value_paired]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simp only [norm_mul, Complex.norm_conj]
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
    unfold spectrum elt
    ring
  have := sum_le_sum (s := univ) fun r _ => this r
  rw [← mul_sum] at this
  linarith

/-! ## The sum -/
variable {j : ℕ} (e : Fin j → Vec 6 ℝ)

/-- The cross term of a pair. -/
def cross (a : Fin j → ZMod 512) (p : Fin j × Fin j) : ℝ := dot (rot (a p.1) (e p.1)) (rot (a p.2) (e p.2))
/-- The squared norm of the turned sum. -/
def turned (a : Fin j → ZMod 512) : ℝ := ∑ t, (∑ i, rot (a i) (e i)) t ^ 2

lemma turned_eq (a : Fin j → ZMod 512) : turned e a = ∑ i, ∑ t, e i t ^ 2 + ∑ p ∈ univ.offDiag, cross e a p := by
  have : turned e a = ∑ p ∈ univ ×ˢ univ, cross e a p := by
    simp only [turned, cross, dot, Finset.sum_apply, sq, sum_mul_sum, sum_product]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [this, ← diag_union_offDiag, sum_union (disjoint_diag_offDiag _), sum_diag]
  simp only [cross, dot_rot]
  simp only [dot, sq]

lemma cross_flip (a : Fin j → ZMod 512) (k : Fin j) (p : Fin j × Fin j) :
    cross e (a + Pi.single k 256) p = (if p.1 = k then -1 else 1) * (if p.2 = k then -1 else 1) * cross e a p := by
  have (i : Fin j) (t) : rot ((a + Pi.single k 256 : Fin j → ZMod 512) i) (e i) t = (if i = k then -1 else 1) * rot (a i) (e i) t := by
    split_ifs with h
    · rw [h, Pi.add_apply, Pi.single_eq_same, add_comm, ← rot_rot, rot_half, Pi.neg_apply, neg_one_mul]
    · rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero, one_mul]
  simp only [cross, dot, this, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma sum_flip {f : (Fin j → ZMod 512) → ℝ} (k : Fin j) (h : ∀ a, f (a + Pi.single k 256) = -f a) : ∑ a, f a = 0 := by
  have := Equiv.sum_comp (Equiv.addRight (Pi.single k 256)) f
  simp only [Equiv.coe_addRight, h, sum_neg_distrib] at this
  linarith

lemma sum_one (c : ℝ) : ∑ _ : Fin j → ZMod 512, c = 512 ^ j * c := by simp

/-- **The mean** is the sum of the squared norms. -/
lemma mean_turned : (∑ a, turned e a) / 512 ^ j = ∑ i, ∑ t, e i t ^ 2 := by
  simp only [turned_eq, sum_add_distrib, sum_one]
  rw [sum_comm (s := univ) (t := univ.offDiag), sum_eq_zero (s := univ.offDiag) fun p hp => sum_flip p.1 fun a => by
    rw [cross_flip, if_pos rfl, if_neg (mem_offDiag.1 hp).2.2.symm]; ring]
  field_simp
  simp

lemma sum_cross_sq {p : Fin j × Fin j} (h : p.1 ≠ p.2) :
    (∑ a, cross e a p ^ 2) / 512 ^ j = (∑ g, dot (rot g (e p.1)) (e p.2) ^ 2) / 512 := by
  have one (g : ZMod 512) : ∑ a, cross e a p ^ 2 = ∑ a : Fin j → ZMod 512, dot (rot (a p.1 - a p.2 + g) (e p.1)) (e p.2) ^ 2 := by
    rw [← Equiv.sum_comp (Equiv.addRight (Pi.single p.1 g))]
    refine sum_congr rfl fun a _ => ?_
    simp only [cross, dot_rot_rot, Equiv.coe_addRight, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h.symm, add_zero, add_sub_right_comm]
  have := sum_congr (s₁ := univ) rfl fun g _ => one g
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, sum_comm, sum_congr rfl fun (a : Fin j → ZMod 512) _ =>
    show ∑ g, dot (rot (a p.1 - a p.2 + g) (e p.1)) (e p.2) ^ 2 = _ from
      Equiv.sum_comp (Equiv.addLeft (a p.1 - a p.2)) fun g => dot (rot g (e p.1)) (e p.2) ^ 2, sum_one] at this
  field_simp
  push_cast at this
  linarith

/-- **The variance** is twice the sum of the mean squares of the cross terms, over ordered pairs. -/
lemma variance_turned : (∑ a, (turned e a - ∑ i, ∑ t, e i t ^ 2) ^ 2) / 512 ^ j =
    2 * ∑ p ∈ univ.offDiag, (∑ g, dot (rot g (e p.1)) (e p.2) ^ 2) / 512 := by
  simp only [turned_eq, add_sub_cancel_left, sq (∑ p ∈ _, _), sum_mul_sum]
  rw [sum_comm, sum_div, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have ne := (mem_offDiag.1 hp).2.2
  rw [← sum_cross_sq e ne, sum_comm, sum_eq_add_of_mem p p.swap hp (by simpa using ne.symm) (fun q => ne (congrArg Prod.fst q)) fun p' hp' q => ?_]
  · simp only [show ∀ a, cross e a p.swap = cross e a p from fun a => dot_comm .., ← sq]
    ring
  have ne' := (mem_offDiag.1 hp').2.2
  by_cases c : p'.1 = p.1 ∨ p'.2 = p.1
  · have c₁ : p'.1 ≠ p.2 := fun z => c.elim (fun y => ne (y.symm.trans z)) fun y => q.2 (Prod.ext z y)
    have c₂ : p'.2 ≠ p.2 := fun z => c.elim (fun y => q.1 (Prod.ext y z)) fun y => ne (y.symm.trans z)
    exact sum_flip p.2 fun a => by rw [cross_flip, cross_flip, if_neg ne, if_pos rfl, if_neg c₁, if_neg c₂]; ring
  · exact sum_flip p.1 fun a => by
      rw [cross_flip, cross_flip, if_pos rfl, if_neg ne.symm, if_neg (not_or.1 c).1, if_neg (not_or.1 c).2]; ring

lemma sum_pairs (f : Fin j → Fin j → ℝ) : ∑ p ∈ univ.offDiag, f p.1 p.2 = ∑ i, ∑ l ∈ univ.erase i, f i l :=
  sum_finset_product' _ _ _ fun p => by simp [eq_comm]

theorem turnedSum : TurnedSum := by
  intro j e ν₂ ν₄ h₂ h₄ X m
  have hm : m = ∑ i, ∑ t, e i t ^ 2 := mean_turned e
  refine ⟨hm.trans_le (sum_le_sum fun i _ => h₂ i), ?_⟩
  rw [hm, ← sum_pairs fun i l => √(ν₄ i * ν₄ l)]
  refine (variance_turned e).trans_le ?_
  have one (p : Fin j × Fin j) : (∑ g, dot (rot g (e p.1)) (e p.2) ^ 2) / 512 ≤ 2 * √(ν₄ p.1 * ν₄ p.2) :=
    (mean_dot_sq ..).trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ((sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul (h₄ _) (h₄ _) (by positivity) (le_trans (by positivity) (h₄ _))))) zero_le_two)
  have := sum_le_sum (s := univ.offDiag) fun p _ => one p
  rw [← mul_sum] at this
  linarith

end Pingo.Robust.Proof.Rings
