import MoulinTracked.Proof.Signs.DegA
import MoulinTracked.Proof.Signs.R1BL

open MeasureTheory Matrix Finset MvPolynomial
open scoped BigOperators Classical Nat

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad

structure Prof.Good (p : Prof) : Prop where
  prime : p.f.Prime
  big : 97 ≤ p.f
  dirs : p.dirs ≤ p.f
  t2 : p.type2 ≤ p.dirs
  drop : p.dropped ≤ p.type2 * p.plane
  H : p.H = p.dirs * p.plane - p.dropped

lemma BIG_good : BIG.Good := ⟨by norm_num [BIG], by decide, by decide, by decide, by decide, BIG_H⟩
lemma P26_good : P26.Good := ⟨by norm_num [P26], by decide, by decide, by decide, by decide, P26_H⟩
lemma SMALL_good : SMALL.Good := ⟨by norm_num [SMALL], by decide, by decide, by decide, by decide, SMALL_H⟩

variable {p : Prof} [NeZero p.f]

lemma dirOf_bd (hp : p.Good) (n : Fin p.H) : (p.dirOf n).1 < p.f ∧ (p.dirOf n).2 < p.f * p.f := by
  have h0 : 0 < p.plane := Nat.mul_pos (Nat.pos_of_neZero _) (Nat.pos_of_neZero _)
  have hn := n.2
  have hH := hp.H
  have ht : p.type2 * p.plane ≤ p.dirs * p.plane := Nat.mul_le_mul_right _ hp.t2
  have hd := hp.drop
  unfold Prof.dirOf
  split_ifs with h
  · exact ⟨lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul h0).2 (by omega)) hp.dirs, Nat.mod_lt _ h0⟩
  · exact ⟨lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul h0).2 (by omega)) hp.dirs, Nat.mod_lt _ h0⟩

lemma dirOf_inj (hp : p.Good) {n m : ℕ} (h : p.dirOf n = p.dirOf m) : n = m := by
  have h0 : 0 < p.plane := Nat.mul_pos (Nat.pos_of_neZero _) (Nat.pos_of_neZero _)
  have hd := hp.drop
  have key : ∀ u v : ℕ, (u / p.plane, u % p.plane) = (v / p.plane, v % p.plane) → u = v := fun u v e => by
    rw [← Nat.div_add_mod u p.plane, ← Nat.div_add_mod v p.plane, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
  unfold Prof.dirOf at h
  split_ifs at h with h1 h2 h2 <;> have := key _ _ h <;> omega

lemma pt_inj (n : Fin p.H) : Function.Injective (p.pt n) := fun _ _ h => (Prod.mk.inj h).1

lemma meet_arith {f a a' i i' x y : ℕ} (hf : f.Prime) (hx : x < f) (hy : y < f) (hxy : x ≠ y) (ha : a < f)
    (ha' : a' < f) (hi : i < f * f) (hi' : i' < f * f) (e1 : (i / f + a * x) % f = (i' / f + a' * x) % f)
    (e2 : (i / f + a * y) % f = (i' / f + a' * y) % f)
    (e3 : (i % f + a * a * x) % f = (i' % f + a' * a' * x) % f) : a = a' ∧ i = i' := by
  have : Fact f.Prime := ⟨hf⟩
  have f0 := hf.pos
  have c1 := (ZMod.natCast_eq_natCast_iff' _ _ f).2 e1
  have c2 := (ZMod.natCast_eq_natCast_iff' _ _ f).2 e2
  simp only [Nat.cast_add, Nat.cast_mul] at c1 c2
  have hz : ((a : ZMod f) - a') * ((x : ZMod f) - y) = 0 := by linear_combination c1 - c2
  have haa : a = a' := by
    rcases mul_eq_zero.1 hz with h | h
    · have := (ZMod.natCast_eq_natCast_iff' _ _ f).1 (sub_eq_zero.1 h)
      rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at this
    · have := (ZMod.natCast_eq_natCast_iff' _ _ f).1 (sub_eq_zero.1 h)
      rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
      exact absurd this hxy
  subst haa
  have d1 : i / f % f = i' / f % f := Nat.ModEq.add_right_cancel' _ e1
  have d2 : i % f % f = i' % f % f := Nat.ModEq.add_right_cancel' _ e3
  rw [Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul f0).2 hi), Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul f0).2 hi')] at d1
  rw [Nat.mod_mod, Nat.mod_mod] at d2
  exact ⟨rfl, by rw [← Nat.div_add_mod i f, ← Nat.div_add_mod i' f, d1, d2]⟩

lemma meet_once (hp : p.Good) {n m : Fin p.H} {x y : Fin 97} (hxy : x ≠ y) (hx : p.pt n x = p.pt m x)
    (hy : p.pt n y = p.pt m y) : n = m := by
  obtain ⟨an, bn⟩ := dirOf_bd hp n
  obtain ⟨am, bm⟩ := dirOf_bd hp m
  obtain ⟨h1, h2⟩ := meet_arith hp.prime (x.2.trans_le hp.big) (y.2.trans_le hp.big)
    (fun e => hxy (Fin.ext e)) an am bn bm (congrArg Fin.val (Prod.mk.inj (Prod.mk.inj hx).2).1)
    (congrArg Fin.val (Prod.mk.inj (Prod.mk.inj hy).2).1) (congrArg Fin.val (Prod.mk.inj (Prod.mk.inj hx).2).2)
  exact Fin.ext (dirOf_inj hp (Prod.ext h1 h2))

theorem cross_zero (hp : p.Good) (A : Fin p.H → Fin 97 → Bool) {a b : Fin p.H} (hab : a ≠ b) :
    ∑ ξ : Sec (Fin p.H) (PtOf p), p.lines.t A ξ a * p.lines.t A ξ b = 0 := by
  by_cases h : ∃ x : Fin 97, x.val < 4 ∧ p.pt a x = p.pt b x
  · obtain ⟨x, hx, e⟩ := h
    refine cross_high p.lines A hab (pt_inj a) fun y z hy e' => hab ?_
    obtain rfl : y = z := (Prod.mk.inj e').1
    exact meet_once hp (x := x) (y := y) (fun q => hy (by subst q; exact hx)) e e'
  · refine cross_low p.lines A hab (pt_inj a) fun y z hy e' => h ?_
    obtain rfl : y = z := (Prod.mk.inj e').1
    exact ⟨y, hy, e'⟩

lemma eHeq_two : ∀ τ ≤ 2, R1.eHeq τ 2 = 0 := by decide +kernel

lemma var_of_lineC (A : Fin p.H → Fin 97 → Bool) (a : Fin p.H) (hc : R1.lineC p.lines 1 a 2 = 0) :
    ∑ ξ : Sec (Fin p.H) (PtOf p), (p.lines.t A ξ a / p.lines.σt) ^ 2 =
      Fintype.card (Sec (Fin p.H) (PtOf p)) := by
  have he : ∀ y : ℝ, h 2 y = (y ^ 2 - 1) / √(2 ! : ℝ) := fun y => by
    unfold h; congr 1; simp [He, Polynomial.hermite_succ]; ring
  have h1 := sum_t_line p.lines A a (pt_inj a) fun y => h 2 (y / p.lines.σt)
  have h2 : ∑ ω : LCoin 97, h 2 (p.lines.tl a ω / p.lines.σt) = 0 := by
    unfold R1.lineC at hc
    simpa using hc
  have hL : (Fintype.card (LCoin 97) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [h2, mul_zero, mul_eq_zero, or_iff_right hL] at h1
  simp only [he] at h1
  rw [← sum_div, div_eq_zero_iff, or_iff_left (by positivity), sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, mul_one, sub_eq_zero] at h1
  exact h1

theorem low_deg_of (hp : p.Good) (hc : ∀ a, R1.lineC p.lines 1 a 2 = 0)
    {U : Matrix (Fin p.H) (Fin p.H) ℝ} (hU : Uᵀ * U = 1) {ρ : ℝ} (hρ : ρ ≠ 0)
    (A : Fin p.H → Fin 97 → Bool) {K : ℕ} (hK : K = 2 ∨ Odd K) : projK (p.lines.src U ρ A) ρ K = 0 := by
  rcases hK with rfl | hK
  · exact projK_two (src_sym _ _ _ _) ρ (he2_zero p.lines hU hρ A (fun a => var_of_lineC A a (hc a))
      fun a b hab => cross_zero hp A hab)
  · exact projK_odd (src_sym _ _ _ _) ρ hK

lemma lineC_two_BIG (a : Fin BIG.H) : R1.lineC BIG.lines 1 a 2 = 0 := by
  rw [R1.lineC_eq BIG.lines 1 a rfl (by simp [Prof.lines, BIG]) (by simp [Prof.lines, BIG]) (BIG_kind a)
    (fun _ => rfl) 2 (by norm_num), eHeq_two _ (BIG_kind a)]; simp
lemma lineC_two_P26 (a : Fin P26.H) : R1.lineC P26.lines 1 a 2 = 0 := by
  rw [R1.lineC_eq P26.lines 1 a rfl (by simp [Prof.lines, P26]) (by simp [Prof.lines, P26]) (P26_kind a)
    (fun _ => rfl) 2 (by norm_num), eHeq_two _ (P26_kind a)]; simp
lemma lineC_two_SMALL (a : Fin SMALL.H) : R1.lineC SMALL.lines 1 a 2 = 0 := by
  rw [R1.lineC_eq_one SMALL.lines 1 a rfl (by simp [Prof.lines, SMALL]) (by simp [Prof.lines, SMALL])
    (SMALL_kind a) (fun _ => rfl) 2 (by norm_num), eHeq_two _ (SMALL_kind a)]; simp

theorem low_deg_zero {ρ : ℝ} (hρ : ρ ≠ 0) {K : ℕ} (hK : K = 2 ∨ Odd K) :
    (∀ U A, Uᵀ * U = 1 → projK (BIG.lines.src U ρ A) ρ K = 0) ∧
    (∀ U A, Uᵀ * U = 1 → projK (P26.lines.src U ρ A) ρ K = 0) ∧
    (∀ U A, Uᵀ * U = 1 → projK (SMALL.lines.src U ρ A) ρ K = 0) :=
  ⟨fun _ A hU => low_deg_of BIG_good lineC_two_BIG hU hρ A hK,
    fun _ A hU => low_deg_of P26_good lineC_two_P26 hU hρ A hK,
    fun _ A hU => low_deg_of SMALL_good lineC_two_SMALL hU hρ A hK⟩

end MoulinTracked.Proof.Signs
