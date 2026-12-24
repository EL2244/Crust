import Aggregate.Outer.Proof.Constraints.Lem

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop
namespace Front

variable {K E E4 : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Field E4] [Algebra E E4]
  [Algebra K E4] (S : Sys K E E4)

def IsPoly (d : ℕ) (g : E → E) : Prop := ∃ h : E[X], h.natDegree ≤ d ∧ ∀ r, h.eval r = g r

theorem IsPoly.const (d : ℕ) (c : E) : IsPoly d (fun _ => c) := ⟨C c, by simp, by simp⟩

theorem IsPoly.mul {d d' : ℕ} {g g' : E → E} (h : IsPoly d g) (h' : IsPoly d' g') :
    IsPoly (d + d') (fun r => g r * g' r) := by
  obtain ⟨p, hp, e⟩ := h
  obtain ⟨p', hp', e'⟩ := h'
  exact ⟨p * p', natDegree_mul_le.trans (add_le_add hp hp'), fun r => by rw [eval_mul, e, e']⟩

theorem IsPoly.sum {d : ℕ} {ι : Type} (I : Finset ι) {g : ι → E → E} (h : ∀ i, IsPoly d (g i)) :
    IsPoly d (fun r => ∑ i ∈ I, g i r) := by
  choose p hp e using h
  exact ⟨∑ i ∈ I, p i, natDegree_sum_le_of_forall_le _ _ fun i _ => hp i,
    fun r => by simp only [eval_finsetSum, e]⟩

theorem IsPoly.quad (a b c : E) : IsPoly 2 (fun r => a + b * r + c * r ^ 2) :=
  ⟨C a + C b * X + C c * X ^ 2, by compute_degree, fun r => by simp⟩

theorem AffOn.isPoly {s : Set ℕ} {f : (ℕ → E) → E} (hf : AffOn s f) (p : ℕ → E) (b : ℕ) :
    IsPoly 1 (fun r => f (Function.update p b r)) := by
  obtain ⟨a, c, h⟩ := hf.aff p b
  exact ⟨C a + C c * X, by compute_degree, fun r => by simp [h]⟩

theorem ext_line (W : ℕ → K) (j : Fin 4) (p : ℕ → E) (k : ℕ) :
    ∃ a c : E4, ∀ r, S.ext W j (Function.update p k r) = a + c * algebraMap E E4 r := by
  choose a c h using fun x => (AffOn.eqv (E := E) S.ly.m x).aff p k
  refine ⟨∑ x ∈ range (2 ^ S.ly.m), S.MW W j x * algebraMap E E4 (a x),
    ∑ x ∈ range (2 ^ S.ly.m), S.MW W j x * algebraMap E E4 (c x), fun r => ?_⟩
  simp only [Sys.ext, h, map_add, map_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem isPoly_lam (W : ℕ → K) (ρ : E) (p : ℕ → E) (k : ℕ) :
    IsPoly 2 (fun r => S.lam ρ (S.ext W 0 (Function.update p k r) *
      S.ext W 1 (Function.update p k r) + S.ext W 2 (Function.update p k r))) := by
  obtain ⟨a₀, c₀, h₀⟩ := ext_line S W 0 p k
  obtain ⟨a₁, c₁, h₁⟩ := ext_line S W 1 p k
  obtain ⟨a₂, c₂, h₂⟩ := ext_line S W 2 p k
  convert IsPoly.quad (S.lam ρ (a₀ * a₁ + a₂)) (S.lam ρ (a₀ * c₁ + c₀ * a₁ + c₂))
    (S.lam ρ (c₀ * c₁)) using 2 with r
  rw [mul_comm _ r, mul_comm _ (r ^ 2), ← lam_mul, ← lam_mul, ← lam_add, ← lam_add, h₀, h₁, h₂,
    map_pow]
  congr 1
  ring

theorem aff_wl_right (τ : ℕ → E) : AffOn (Set.Iio 5) (fun x => wl τ x) := by
  refine AffOn.add ?_ (((AffOn.coord 4).const_mul _).mono (by simp))
  refine ((((AffOn.const {4} 1).add (AffOn.coord 4)).const_mul (1 + τ 4)).mul
    (AffOn.eqPt_right 4 τ) (by simp)).mono ?_
  rintro b (hb | hb)
  · simp only [Set.mem_singleton_iff] at hb; simp [hb]
  · simp only [Set.mem_Iio] at hb ⊢; omega

theorem aff_wl_left (x : ℕ → E) : AffOn (Set.Iio 5) (fun τ => wl τ x) := by
  refine AffOn.add ?_ (((AffOn.coord 4).mul_const _).mono (by simp))
  refine ((((AffOn.const {4} 1).add (AffOn.coord 4)).mul_const (1 + x 4)).mul
    (AffOn.eqPt_left 4 x) (by simp)).mono ?_
  rintro b (hb | hb)
  · simp only [Set.mem_singleton_iff] at hb; simp [hb]
  · simp only [Set.mem_Iio] at hb ⊢; omega

theorem isPoly_rowSum (W : ℕ → K) (τ : ℕ → E) (ρ : E) (k : ℕ) (rx : ℕ → E) :
    IsPoly (if 5 ≤ k then 2 else 3) (fun r => S.rowSum W τ ρ k (Function.update rx k r)) := by
  simp only [Sys.rowSum, mixPt_update]
  refine IsPoly.sum _ fun u => ?_
  split_ifs with hk
  · simp only [(aff_wl_right τ).update_of_notMem (b := k) (by simpa using hk)]
    exact (IsPoly.const 0 _).mul (isPoly_lam S W ρ _ k)
  · exact ((IsPoly.const 0 _).mul ((aff_wl_right τ).isPoly _ k)).mul (isPoly_lam S W ρ _ k)

theorem rowSum_zero (W : ℕ → K) (τ : ℕ → E) (ρ : E) (rx : ℕ → E) :
    S.rowSum W τ ρ 0 rx = wl τ rx * S.lam ρ (S.ext W 0 rx * S.ext W 1 rx + S.ext W 2 rx) := by
  simp [Sys.rowSum, mixPt_zero]

theorem ext_zero_subsingleton [Finite E] (W : ℕ → K) (k : ℕ) (rx : ℕ → E)
    (h : ∃ u < 2 ^ (k + 1), S.ext W 3 (Sys.mixPt (k + 1) u rx) ≠ 0) :
    Set.ncard {r : E | ∀ u < 2 ^ k, S.ext W 3 (Sys.mixPt k u (Function.update rx k r)) = 0} ≤ 1 := by
  refine Set.ncard_le_one_iff_subsingleton.2 fun r hr r' hr' => ?_
  by_contra hne
  have key : ∀ u < 2 ^ k, ∀ t, S.ext W 3 (Function.update (Sys.mixPt k u rx) k t) = 0 := by
    intro u hu t
    obtain ⟨a, c, e⟩ := ext_line S W 3 (Sys.mixPt k u rx) k
    have h1 := hr u hu
    have h2 := hr' u hu
    rw [mixPt_update, e] at h1 h2
    have hc : c = 0 := by
      have : c * algebraMap E E4 (r - r') = 0 := by rw [map_sub]; linear_combination h1 - h2
      exact (mul_eq_zero.1 this).resolve_right ((_root_.map_ne_zero _).2 (sub_ne_zero.2 hne))
    rw [e, hc]
    rw [hc] at h1
    simpa using h1
  obtain ⟨u, hu, hu'⟩ := h
  by_cases hlt : u < 2 ^ k
  · exact hu' (by rw [mixPt_low hlt]; exact key u hlt 0)
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hlt)
    have hlt : u < 2 ^ k := by rw [pow_succ] at hu; omega
    exact hu' (by rw [mixPt_high hlt]; exact key u hlt 1)

variable [CharP E 2]

theorem rowSum_succ (W : ℕ → K) (τ : ℕ → E) (ρ : E) (k : ℕ) (rx : ℕ → E) :
    S.rowSum W τ ρ (k + 1) rx = if 5 ≤ k then
      (1 + τ k) * S.rowSum W τ ρ k (Function.update rx k 0) +
        τ k * S.rowSum W τ ρ k (Function.update rx k 1)
      else S.rowSum W τ ρ k (Function.update rx k 0) + S.rowSum W τ ρ k (Function.update rx k 1) := by
  have hb : ∀ u, ∏ b ∈ Ico 5 k, (1 + τ b + bitsOf (2 ^ k + u) b) =
      ∏ b ∈ Ico 5 k, (1 + τ b + bitsOf u b) := fun u =>
    Finset.prod_congr rfl fun b hb => by
      simp only [bitsOf, testBit_add_lt u (Finset.mem_Ico.1 hb).2]
  unfold Sys.rowSum
  rw [sum_pow_succ]
  split_ifs with hk
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu := Finset.mem_range.1 hu
    have b0 : (bitsOf u k : E) = 0 := by simp [bitsOf, testBit_low hu]
    have b1 : (1 + τ k + bitsOf (2 ^ k + u) k : E) = τ k := by
      simp only [bitsOf, testBit_high hu, if_true]; linear_combination one_add_one (E := E)
    rw [Finset.prod_Ico_succ_top hk, Finset.prod_Ico_succ_top hk, hb, b0, b1, mixPt_low hu,
      mixPt_high hu, mixPt_update, mixPt_update]
    ring
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu := Finset.mem_range.1 hu
    rw [Finset.Ico_eq_empty_of_le (show k + 1 ≤ 5 by omega),
      Finset.Ico_eq_empty_of_le (show k ≤ 5 by omega), mixPt_low hu, mixPt_high hu, mixPt_update,
      mixPt_update]
    simp

theorem ext_bits (W : ℕ → K) (j : Fin 4) {u : ℕ} (hu : u < 2 ^ S.ly.m) {p : ℕ → E}
    (hp : ∀ b < S.ly.m, p b = bitsOf u b) : S.ext W j p = S.MW W j u := by
  unfold Sys.ext
  rw [Finset.sum_eq_single u]
  · rw [eqv_congr hp, eqv_bits hu hu]; simp
  · intro x hx hne
    rw [eqv_congr hp, eqv_bits hu (Finset.mem_range.1 hx), if_neg hne.symm]; simp
  · intro h; exact absurd (Finset.mem_range.2 hu) h

theorem testBit_div32 (u b : ℕ) : (u / 32).testBit b = u.testBit (5 + b) := by
  rw [show 32 = 2 ^ 5 from rfl, Nat.testBit_div_two_pow, add_comm]

theorem rowSum_top (W : ℕ → K) (τ : ℕ → E) (ρ : E) (rx : ℕ → E) :
    S.rowSum W τ ρ S.ly.m rx = S.rowTotal W τ ρ := by
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu := Finset.mem_range.1 hu
  have hp : ∀ b < S.ly.m, Sys.mixPt S.ly.m u rx b = bitsOf u b := fun b hb => by
    simp [Sys.mixPt, hb]
  have hm : S.ly.m = S.ly.mi + 5 := rfl
  rw [ext_bits S W 0 hu hp, ext_bits S W 1 hu hp, ext_bits S W 2 hu hp,
    (aff_wl_right τ).reads _ (bitsOf u) fun b hb => hp b (by simp only [Set.mem_Iio] at hb; omega),
    ← eqPt_bits, Finset.prod_Ico_eq_prod_range, show S.ly.m - 5 = S.ly.mi by omega]
  congr 2
  exact Finset.prod_congr rfl fun b _ => by simp only [drop, bitsOf, testBit_div32]

omit [CharP E 2] in
theorem aff_rowTotal (W : ℕ → K) :
    AffOn (Set.Iio (S.ly.m + 1)) (fun p => S.rowTotal W p (p S.ly.m)) := by
  have hm : S.ly.m = S.ly.mi + 5 := rfl
  refine AffOn.sum _ fun x _ => ?_
  refine ((((AffOn.eqv S.ly.mi (x / 32)).drop 5).mul (aff_wl_left (bitsOf x)) ?_).mul
    ((AffOn.const {S.ly.m} _).add ((AffOn.coord S.ly.m).mul_const _)) ?_).mono ?_
  · exact Set.disjoint_left.2 fun b hb hb' => absurd hb' (not_lt.2 hb.1)
  · refine Set.disjoint_singleton_right.2 ?_
    simp only [Set.mem_union, Set.mem_Ico, Set.mem_Iio]; omega
  · intro b
    simp only [Set.mem_union, Set.mem_Ico, Set.mem_Iio, Set.mem_singleton_iff]; omega

omit [CharP E 2] in
theorem drop_bits (n x : ℕ) : drop n (bitsOf x : ℕ → E) = bitsOf (x / 2 ^ n) := by
  funext b
  simp only [drop, bitsOf, Nat.testBit_div_two_pow, add_comm]

theorem rowTotal_bits (W : ℕ → K) {x : ℕ} (hx : x < 2 ^ S.ly.m) (ρ : E) :
    S.rowTotal W (bitsOf x) ρ = ∑ l ∈ range 32, wl (bitsOf x) (bitsOf l) *
      S.lam ρ (S.MW W 0 (32 * (x / 32) + l) * S.MW W 1 (32 * (x / 32) + l) +
        S.MW W 2 (32 * (x / 32) + l)) := by
  have hm : 2 ^ S.ly.m = 32 * 2 ^ S.ly.mi := by rw [Layout.m, pow_add]; ring
  have hh : x / 32 < 2 ^ S.ly.mi := by omega
  unfold Sys.rowTotal
  rw [hm, sum_mul_range, drop_bits, Finset.sum_eq_single (x / 32)]
  · refine Finset.sum_congr rfl fun l hl => ?_
    have hl := Finset.mem_range.1 hl
    rw [show (32 * (x / 32) + l) / 32 = x / 32 by omega, show 2 ^ 5 = 32 from rfl, eqv_bits hh hh,
      if_pos rfl, one_mul, (aff_wl_right (bitsOf x)).reads _ (bitsOf l) fun b hb => ?_]
    simp only [bitsOf]
    rw [show 32 = 2 ^ 5 from rfl, Nat.testBit_two_pow_mul_add _ hl,
      if_pos (show b < 5 from hb)]
  · intro h hh' hne
    refine Finset.sum_eq_zero fun l hl => ?_
    have hl := Finset.mem_range.1 hl
    rw [show (32 * h + l) / 32 = h by omega, show 2 ^ 5 = 32 from rfl,
      eqv_bits hh (Finset.mem_range.1 hh'), if_neg hne.symm]
    ring
  · intro h; exact absurd (Finset.mem_range.2 hh) h

omit [CharP E 2] in
theorem bits_low {l : ℕ} (hl : l < 16) : (bitsOf l 4 : E) = 0 := by
  simp [bitsOf, testBit_low (k := 4) hl]

omit [CharP E 2] in
theorem bits_high {l : ℕ} (hl : l < 16) : (bitsOf (16 + l) 4 : E) = 1 := by
  simp only [bitsOf]; exact if_pos (testBit_high (k := 4) hl)

theorem sum_wl (τ : ℕ → E) (F : ℕ → E) : ∑ l ∈ range 32, wl τ (bitsOf l) * F l =
    (1 + τ 4) * ∑ l ∈ range 16, eqv 4 τ l * F l + τ 4 * ∑ l ∈ range 16, F (16 + l) := by
  rw [show range 32 = range (2 ^ (4 + 1)) from rfl, sum_pow_succ, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl : l < 16 := Finset.mem_range.1 hl
  simp only [wl, show 2 ^ 4 = 16 from rfl, bits_low hl, bits_high hl, one_add_one, eqPt_bits]
  ring

theorem exists_rowTotal_ne (hS : S.Ok) {W : ℕ → K} (h : ¬ S.Items12 W) :
    ∃ x < 2 ^ S.ly.m, ∃ ρ : E, S.rowTotal W (bitsOf x) ρ ≠ 0 := by
  have : CharP E4 2 := charP_of_injective_algebraMap (algebraMap E E4).injective 2
  have hm : 2 ^ S.ly.m = 32 * 2 ^ S.ly.mi := by rw [Layout.m, pow_add]; ring
  rcases not_and_or.1 h with h | h
  · push Not at h
    obtain ⟨x, hx, hb, hne⟩ := h
    obtain ⟨ρ, hρ⟩ := exists_lam_ne S hS (mt CharTwo.add_eq_zero.1 hne)
    refine ⟨x, hx, ρ, ?_⟩
    have h16 : x % 32 < 16 := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at hb
      simp only [decide_eq_false_iff_not] at hb; omega
    have e : ∀ l, eqv 4 (bitsOf x : ℕ → E) l = eqv 4 (bitsOf (x % 32)) l :=
      eqv_congr fun b hb => by
        simp only [bitsOf]
        rw [show 32 = 2 ^ 5 from rfl, Nat.testBit_mod_two_pow]
        simp [show b < 5 by omega]
    rw [rowTotal_bits S W hx, sum_wl, show (bitsOf x 4 : E) = 0 by simp [bitsOf, hb]]
    simp only [e]
    rw [show range 16 = range (2 ^ 4) from rfl, sum_eqv_bits (n := 4) h16, Nat.div_add_mod]
    simpa using hρ
  · push Not at h
    obtain ⟨xh, hx, hne⟩ := h
    obtain ⟨ρ, hρ⟩ := exists_lam_ne S hS (mt CharTwo.add_eq_zero.1 hne)
    have hb : (bitsOf (16 + 32 * xh) 4 : E) = 1 := by
      simp only [bitsOf]
      rw [if_pos]
      rw [Nat.testBit_eq_decide_div_mod_eq]
      simp only [decide_eq_true_eq]; omega
    refine ⟨16 + 32 * xh, by omega, ρ, ?_⟩
    rw [rowTotal_bits S W (by omega), sum_wl, hb, one_add_one, zero_mul, zero_add, one_mul,
      show (16 + 32 * xh) / 32 = xh by omega, ← lam_sum, Finset.sum_add_distrib]
    simpa only [show ∀ l, 32 * xh + (16 + l) = l + 16 + 32 * xh from fun l => by omega] using hρ

theorem exists_rowTotal_ne' (hS : S.Ok) {W : ℕ → K} (h : ¬ S.Items12 W) :
    ∃ p : ℕ → E, S.rowTotal W p (p S.ly.m) ≠ 0 := by
  obtain ⟨x, hx, ρ, hρ⟩ := exists_rowTotal_ne S hS h
  refine ⟨Function.update (bitsOf x) S.ly.m ρ, ?_⟩
  have hm : S.ly.m = S.ly.mi + 5 := rfl
  rw [Function.update_self]
  convert hρ using 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [(aff_wl_left (bitsOf y)).update_of_notMem (by simp only [Set.mem_Iio]; omega),
    ((AffOn.eqv S.ly.mi (y / 32)).drop 5).update_of_notMem (by simp only [Set.mem_Ico]; omega)]

theorem rowTotal_zero {W : ℕ → K} (h : S.Items12 W) (τ : ℕ → E) (ρ : E) : S.rowTotal W τ ρ = 0 := by
  have : CharP E4 2 := charP_of_injective_algebraMap (algebraMap E E4).injective 2
  have hm : 2 ^ S.ly.m = 32 * 2 ^ S.ly.mi := by rw [Layout.m, pow_add]; ring
  unfold Sys.rowTotal
  rw [hm, sum_mul_range]
  refine Finset.sum_eq_zero fun xh hxh => ?_
  have hxh := Finset.mem_range.1 hxh
  rw [Finset.sum_congr rfl (g := fun l => eqv S.ly.mi (drop 5 τ) xh * (wl τ (bitsOf l) *
    S.lam ρ (S.MW W 0 (32 * xh + l) * S.MW W 1 (32 * xh + l) + S.MW W 2 (32 * xh + l))))
    fun l hl => ?_, ← Finset.mul_sum, sum_wl, ← lam_sum, Finset.sum_add_distrib]
  · have h2 := h.2 xh hxh
    simp only [show ∀ l, l + 16 + 32 * xh = 32 * xh + (16 + l) from fun l => by omega] at h2
    rw [h2, CharTwo.add_self_eq_zero, lam_zero, Finset.sum_eq_zero fun l hl => ?_]
    · ring
    · have hl := Finset.mem_range.1 hl
      rw [h.1 _ (by omega) (by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        simp only [decide_eq_false_iff_not]; omega), CharTwo.add_self_eq_zero, lam_zero, mul_zero]
  · have hl := Finset.mem_range.1 hl
    rw [show (32 * xh + l) / 32 = xh by omega, mul_assoc,
      (aff_wl_right τ).reads _ (bitsOf l) fun b hb => ?_]
    simp only [bitsOf]
    rw [show 32 = 2 ^ 5 from rfl, Nat.testBit_two_pow_mul_add _ hl,
      if_pos (show b < 5 from hb)]

omit [CharP E 2] [Algebra K E4] in
theorem aff_gapSum (g : Fin 4 → E4) :
    AffOn (Set.Iio 3) (fun p => ∑ j : Fin 4, eqv 2 p j * S.lam (p 2) (g j)) := by
  refine AffOn.sum _ fun j _ => ((AffOn.eqv 2 j).mul
    ((AffOn.const {2} _).add ((AffOn.coord 2).mul_const _)) (by simp)).mono ?_
  intro b
  simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff]; omega

omit [Algebra K E4] in
theorem exists_gapSum_ne (hS : S.Ok) {g : Fin 4 → E4} (h : ∃ j, g j ≠ 0) :
    ∃ p : ℕ → E, ∑ j : Fin 4, eqv 2 p j * S.lam (p 2) (g j) ≠ 0 := by
  obtain ⟨j, hj⟩ := h
  obtain ⟨ρ, hρ⟩ := exists_lam_ne S hS hj
  refine ⟨Function.update (bitsOf j) 2 ρ, ?_⟩
  have e : ∀ i : Fin 4, eqv 2 (Function.update (bitsOf j : ℕ → E) 2 ρ) i = if j = i then 1 else 0 :=
    fun i => by
      rw [(AffOn.eqv 2 i).update_of_notMem (by simp), eqv_bits (n := 2) j.2 i.2]
      simp [Fin.ext_iff]
  simpa [e] using hρ

end Front

open Aggregate.Iop.Front

theorem front_rows : RowsStmt := by
  intro K E E4 _ _ _ _ _ _ _ _ _ _ S W hS
  refine ⟨fun h => ?_, fun τ ρ rx => ⟨rowSum_top S W τ ρ rx, rowSum_zero S W τ ρ rx, fun k => ?_⟩,
    fun k rx h => ext_zero_subsingleton S W k rx h,
    fun rx v => ⟨fun rs rh => row_gap S (lay_of_ok hS) W rx rs rh v, fun h => ?_⟩⟩
  · have := chance_zero (aff_rowTotal S W) (exists_rowTotal_ne' S hS h)
    exact this
  · obtain ⟨h, hd, he⟩ := isPoly_rowSum S W τ ρ k rx
    refine ⟨h, he, ?_⟩
    have hs := rowSum_succ S W τ ρ k rx
    split_ifs at hd hs ⊢
    · exact ⟨hd, by rw [hs, he, he]⟩
    · exact ⟨hd, by rw [hs, he, he]⟩
  · have := chance_zero (aff_gapSum S (S.gaps W rx v)) (exists_gapSum_ne S hS h)
    simp only [show ∀ d : Fin 3 → E, pt0 d 2 = d 2 from fun _ => rfl, Nat.cast_ofNat] at this
    exact this

end Aggregate.Iop
