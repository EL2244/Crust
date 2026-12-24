import Common.Tools.Ring
import Common.Tools.Norm
import PackedResponses.Statement.Game
/-! # Points, residues, masks and the decoding -/
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 2048
noncomputable section
namespace PackedResponses.Proof
open Classical Finset Function Polynomial Common
variable {P : Type} [Fintype P] {ρ : Row P} {n : ℕ}

theorem entry_add {S : Type} [AddCommGroup S] (u v : Fin n → S) (i : ℕ) : entry (u + v) i = entry u i + entry v i := by
  unfold entry; split_ifs <;> simp
theorem entry_sub {S : Type} [AddCommGroup S] (u v : Fin n → S) (i : ℕ) : entry (u - v) i = entry u i - entry v i := by
  unfold entry; split_ifs <;> simp
theorem entry_val {S : Type} [Zero S] (v : Fin n → S) (i : Fin n) : entry v i = v i := dif_pos i.2
theorem point_add (a b : ρ.Sets → ρ.Low) (l : P) : ρ.point (a + b) l = ρ.point a l + ρ.point b l := by
  funext t; simp only [Row.point, Pi.add_apply, entry_add, mul_add, sum_add_distrib]
theorem point_sub (a b : ρ.Sets → ρ.Low) (l : P) : ρ.point (a - b) l = ρ.point a l - ρ.point b l := by
  funext t; simp only [Row.point, Pi.sub_apply, entry_sub, mul_sub, sum_sub_distrib]

theorem num_inj (h : ρ.Fits) : Injective ρ.num := fun _ _ e => Sum.inl_injective (h.apart (a₁ := .inl _) (a₂ := .inl _) e)
theorem lane_inj (h : ρ.Fits) : Injective ρ.lane := fun _ _ e => Sum.inr_injective (h.apart (a₁ := .inr _) (a₂ := .inr _) e)
theorem lane_ne (h : ρ.Fits) (s : Fin ρ.k) (u : P) : ρ.lane s ≠ ρ.num u := fun e =>
  Sum.inr_ne_inl (h.apart (a₁ := .inr s) (a₂ := .inl u) e)
theorem three_le (h : ρ.Fits) : 3 ≤ ρ.p₁ := by
  have := Fintype.card_le_of_injective _ h.apart
  have a := h.lanes; have b := h.members
  rw [Fintype.card_sum, Fintype.card_fin, ZMod.card] at this
  omega
/-- A product of linear factors that is 1 at x and 0 on U. -/
theorem divisors {F : Type} [Field F] (num : P → F) (x : F) (U : Finset P) (hx : ∀ u, x ≠ num u) :
    (∏ u ∈ U, Lagrange.basisDivisor x (num u)).natDegree ≤ #U ∧ (∏ u ∈ U, Lagrange.basisDivisor x (num u)).eval x = 1 ∧
      ∀ l ∈ U, (∏ u ∈ U, Lagrange.basisDivisor x (num u)).eval (num l) = 0 := by
  refine ⟨(natDegree_prod_le _ _).trans ?_, ?_, fun l hl => ?_⟩
  · exact (sum_le_sum fun u _ => (Lagrange.natDegree_basisDivisor_of_ne (hx u)).le).trans (by simp)
  · rw [eval_prod]; exact prod_eq_one fun u _ => Lagrange.eval_basisDivisor_left_of_ne (hx u)
  · rw [eval_prod]; exact prod_eq_zero hl Lagrange.eval_basisDivisor_right

theorem poly_of (h : ρ.Fits) (a : ρ.Sets → ρ.Low) (t : ℕ) : ∃ Z : (ZMod ρ.p₁)[X], Z.degree < (ρ.f + ρ.k : ℕ) ∧
    (∀ l, Z.eval (ρ.num l) = ∑ s, (ρ.ell s).eval (ρ.num l) * ∑ U with l ∉ U.1, (ρ.phi s U).eval (ρ.num l) * entry (a U) (t * ρ.k + s)) ∧
    ∀ s, Z.eval (ρ.lane s) = ∑ U, entry (a U) (t * ρ.k + s) := by
  have d s (U : ρ.Sets) := divisors ρ.num (ρ.lane s) U.1 (lane_ne h s)
  refine ⟨∑ s, ρ.ell s * ∑ U, ρ.phi s U * C (entry (a U) (t * ρ.k + s)), ?_, fun l => ?_, fun s => ?_⟩
  · have k0 := h.lanes
    refine degree_le_natDegree.trans_lt (Nat.cast_lt.2 (lt_of_le_of_lt (b := ρ.f + ρ.k - 1) ?_ (by omega)))
    refine natDegree_sum_le_of_forall_le _ _ fun s _ => natDegree_mul_le.trans ?_
    have e : (ρ.ell s).natDegree = ρ.k - 1 := by
      rw [Row.ell, Lagrange.natDegree_basis (lane_inj h).injOn (mem_univ s), card_univ, Fintype.card_fin]
    have : (∑ U, ρ.phi s U * C (entry (a U) (t * ρ.k + s))).natDegree ≤ ρ.f :=
      natDegree_sum_le_of_forall_le _ _ fun U _ => (natDegree_mul_C_le _ _).trans (U.2 ▸ (d s U).1)
    omega
  · simp only [eval_finset_sum, eval_mul, eval_C]
    refine sum_congr rfl fun s _ => congrArg _ ?_
    rw [sum_filter]
    refine sum_congr rfl fun U _ => ?_
    split_ifs with c
    · rw [Row.phi, (d s U).2.2 l c, zero_mul]
    · rfl
  · simp only [eval_finset_sum, eval_mul, eval_C]
    rw [sum_eq_single s (fun s' _ e => by
      rw [Row.ell, Lagrange.eval_basis_of_ne e (mem_univ _), zero_mul]) (by simp),
      Row.ell, Lagrange.eval_basis_self (lane_inj h).injOn (mem_univ s), one_mul]
    exact sum_congr rfl fun U _ => by rw [Row.phi, (d s U).2.1, one_mul]

theorem lanes_of (h : ρ.Fits) (a : ρ.Sets → ρ.Low) {O : Finset P} (hO : #O = ρ.f + ρ.k) {Z : P → ρ.Point}
    (hZ : ∀ l ∈ O, Z l = ρ.point a l) : ρ.lanes O Z = ∑ U, a U := by
  funext ι
  have k0 := h.lanes
  obtain ⟨Y, hd, hp, hl⟩ := poly_of h a (ι / ρ.k)
  have lt : ι / ρ.k < (1279 + ρ.k) / ρ.k := by
    have : (ι : ℕ) ≤ 1279 := by have := ι.2; omega
    rw [Nat.add_div_right _ k0]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right this)
  have e : Lagrange.interpolate O ρ.num (fun l => entry (Z l) (ι / ρ.k)) = Y :=
    (Lagrange.eq_interpolate_of_eval_eq _ (num_inj h).injOn (hO ▸ hd) fun l hl => by
      rw [hp, hZ l hl]; exact (entry_val (ρ.point a l) ⟨_, lt⟩).symm).symm
  have := hl ⟨ι % ρ.k, Nat.mod_lt _ k0⟩
  rw [Row.lanes, e, show entry ρ.lane (ι % ρ.k) = ρ.lane ⟨_, Nat.mod_lt _ k0⟩ from entry_val ρ.lane ⟨_, _⟩, this,
    Finset.sum_apply]
  exact sum_congr rfl fun U _ => by simp only [Nat.div_add_mod', entry_val]

theorem packs : Packs := fun _ _ _ h a => ⟨fun t => poly_of h a t, fun _ hO => lanes_of h a hO fun _ _ => rfl⟩
theorem moduli : Moduli := by
  simp only [Moduli, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  norm_num

/-! ## Residues -/
theorem res_add (p : ℕ) (u v : Vec n ℤ) : res p (u + v) = res p u + res p v := by funext i; simp [res]
theorem res_sum {ι : Type} (p : ℕ) (s : Finset ι) (v : ι → Vec n ℤ) : res p (∑ i ∈ s, v i) = ∑ i ∈ s, res p (v i) := by
  funext j; simp [res, Finset.sum_apply]
theorem res_scale (p : ℕ) (c : Fin 256 → ℤ) (v : Vec n ℤ) : res p (scale c v) = scale c (res p v) :=
  funext fun i => cast_scale c v i
theorem frac_eq (p : ℕ) (v : Vec 5 ℤ) : ρ.frac p v = (ρ.D : ZMod p)⁻¹ • res p v := by
  funext i; simp [Row.frac, res, mul_comm]
theorem frac_add (p : ℕ) (u v : Vec 5 ℤ) : ρ.frac p (u + v) = ρ.frac p u + ρ.frac p v := by simp only [frac_eq, res_add, smul_add]
theorem frac_zero (p : ℕ) : ρ.frac p 0 = 0 := by funext i; simp [Row.frac]
theorem frac_sum {ι : Type} (p : ℕ) (s : Finset ι) (v : ι → Vec 5 ℤ) : ρ.frac p (∑ i ∈ s, v i) = ∑ i ∈ s, ρ.frac p (v i) := by
  simp only [frac_eq, res_sum, smul_sum]
theorem frac_scale (p : ℕ) (c : Fin 256 → ℤ) (v : Vec 5 ℤ) : ρ.frac p (scale c v) = scale c (ρ.frac p v) := by
  simp only [frac_eq, res_scale, scale_smul]
theorem frac_smul {p : ℕ} (h : ρ.D.Coprime p) (v : Vec 5 ℤ) : ρ.frac p (ρ.D • v) = res p v := by
  funext i
  have := ZMod.coe_mul_inv_eq_one ρ.D h
  simp only [Row.frac, res, Pi.smul_apply, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  linear_combination (v i : ZMod p) * this
theorem cop₁ (h : ρ.Fits) : ρ.D.Coprime ρ.p₁ := h.denominator.coprime_mul_right_right
theorem cop₂ (h : ρ.Fits) : ρ.D.Coprime ρ.p₂ := h.denominator.coprime_mul_left_right
theorem join_res (h : ρ.Fits) {z : Vec 5 ℤ} (hz : size z < 524288 - 196) : ρ.join h.coprime (res _ z) (res _ z) = z := by
  funext ι
  have e : (ZMod.chineseRemainder h.coprime).symm (res _ z ι, res _ z ι) = (z ι : ZMod _) := by
    rw [RingEquiv.symm_apply_eq, map_intCast]; rfl
  have r := h.range
  have b : (z ι).natAbs ≤ size z := le_sup (f := fun i => (z i).natAbs) (mem_univ ι)
  haveI : NeZero (ρ.p₁ * ρ.p₂) := ⟨by omega⟩
  rw [Row.join, e, ZMod.valMinAbs_spec]
  exact ⟨rfl, by constructor <;> omega⟩

/-! ## Masks -/
variable [LinearOrder P] {G : Type} [AddCommGroup G]
theorem pairs_eq (t : P → P → G) (W : Finset P) (i : P) :
    pairs t W i = ∑ g ∈ W, ((if i < g then t i g else 0) - if g < i then t g i else 0) := by
  simp only [pairs, sum_filter, sum_sub_distrib]
theorem pairs_add (t t' : P → P → G) (W : Finset P) (i : P) : pairs (t + t') W i = pairs t W i + pairs t' W i := by
  simp only [pairs, Pi.add_apply, sum_add_distrib]; abel
theorem pairs_sub (t t' : P → P → G) (W : Finset P) (i : P) : pairs (t - t') W i = pairs t W i - pairs t' W i := by
  simp only [pairs, Pi.sub_apply, sum_sub_distrib]; abel
/-- The masks of a set cancel. -/
theorem sum_pairs (t : P → P → G) (W : Finset P) : ∑ i ∈ W, pairs t W i = 0 := by
  simp only [pairs_eq, sum_sub_distrib]
  rw [sum_comm, sub_self]
/-- Each set U of f members has one first member of W outside it. -/
theorem sum_first {W : Finset P} (hW : ρ.f < #W) (H : Finset P) (hH : H ⊆ W) (v : ρ.Sets → G)
    (hv : ∀ U, ¬ W \ U.1 ⊆ H → v U = 0) : ∑ i ∈ H, ∑ U with i ∉ U.1 ∧ ∀ j ∈ W \ U.1, i ≤ j, v U = ∑ U, v U := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun U _ => ?_
  by_cases c : W \ U.1 ⊆ H
  · have ne : (W \ U.1).Nonempty := sdiff_nonempty_of_card_lt_card (U.2.symm ▸ hW)
    have m := min'_mem _ ne
    rw [sum_eq_single_of_mem _ (c m) fun i hi e => if_neg fun t => e (le_antisymm (t.2 _ m)
      (min'_le _ _ (mem_sdiff.2 ⟨hH hi, t.1⟩))), if_pos ⟨(mem_sdiff.1 m).2, fun j hj => min'_le _ _ hj⟩]
  · simp [hv U c]
theorem sum_outside (W : Finset P) (v : P → ρ.Sets → G) :
    ∑ U : ρ.Sets, ∑ i ∈ W \ U.1, v i U = ∑ i ∈ W, ∑ U with i ∉ U.1, v i U := by
  simp only [sdiff_eq_filter, sum_filter]
  exact sum_comm

theorem decodes : Decodes := by
  intro P _ _ ρ h L τ x W₀ y share share₀ pub z ok w₀ hy hs hz short
  have key {p : ℕ} (hp : ρ.D.Coprime p) : res p z =
      ∑ i ∈ L.W x, res p (y i) + scale (L.c x) (∑ i ∈ L.W x, ρ.frac p (share i)) + ρ.frac p pub := by
    rw [← frac_smul hp, hz, frac_add, frac_add, frac_smul hp, res_sum, frac_scale, frac_sum]
  rw [← join_res h short, combine]
  congr 1
  · rw [lanes_of h (τ.sums x) ok.2.2, key (cop₁ h)]
    · simp only [Streams.opened, Streams.sums, sum_add_distrib, sum_pairs, sum_sub_distrib, sum_outside,
        sum_first (L.many _ w₀) W₀ Subset.rfl _ fun U c => absurd sdiff_subset c, scale_add, add_zero, ← frac_sum, hs]
      rw [sum_congr rfl hy, scale_sum]
      simp only [Streams.classOf]
      abel
    · intro l hl
      have : ∑ g ∈ (L.W x).erase l, (τ.response (y g) (share g) x g).2.1 l = ∑ g ∈ (L.W x).erase l, τ.cover x l g :=
        sum_congr rfl fun g hg => if_pos (mem_erase.2 ⟨(mem_erase.1 hg).1.symm, hl⟩)
      simp only [this]
      simp [Streams.response, Streams.locked]
  · simp only [Streams.response, sum_add_distrib, sum_pairs, add_zero, key (cop₂ h), scale_sum]
end PackedResponses.Proof
