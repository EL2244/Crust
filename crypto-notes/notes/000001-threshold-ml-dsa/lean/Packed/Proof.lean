import Packed.Statement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! Proofs of the cores of truth and privacy. -/

namespace Packed

open Polynomial Finset

section Truth

variable {F : Type} [Field F] [DecidableEq F] {M : ℕ} (cols : Columns F M)

/-- The columns on which two words agree. -/
def agree (g h : F[X]) : Finset (Fin M) := univ.filter fun i => g.eval (cols.pt i) = h.eval (cols.pt i)

theorem agree_lt {d : ℕ} {g h : F[X]} (hg : g.degree < d) (hh : h.degree < d) (hne : g ≠ h) :
    (agree cols g h).card < d := by
  by_contra hc
  push Not at hc
  apply hne
  rw [← sub_eq_zero]
  apply eq_zero_of_degree_lt_of_eval_finset_eq_zero ((agree cols g h).image cols.pt)
  · rw [card_image_of_injective _ cols.pt_inj]
    have hlt : (g - h).degree < d := by
      rw [← mem_degreeLT] at hg hh ⊢
      exact Submodule.sub_mem _ hg hh
    exact lt_of_lt_of_le hlt (by exact_mod_cast hc)
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
    rw [eval_sub, sub_eq_zero]
    exact (mem_filter.1 hi).2

theorem agree_add_diff (g h : F[X]) : (agree cols g h).card + (diff cols g h).card = M := by
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin M)))
    (fun i : Fin M => g.eval (cols.pt i) = h.eval (cols.pt i))
  simpa [agree, diff] using this

end Truth

theorem distance : Distance := by
  intro F _ _ M cols d g h hg hh hne
  have h1 := agree_lt cols hg hh hne
  have h2 := agree_add_diff cols g h
  omega

/-- `descFactorial a k · M^k ≤ a^k · descFactorial M k` for `a ≤ M`. -/
theorem descFactorial_mul_pow_le {a M : ℕ} (haM : a ≤ M) :
    ∀ k : ℕ, a.descFactorial k * M ^ k ≤ a ^ k * M.descFactorial k
  | 0 => by simp
  | k + 1 => by
    have ih := descFactorial_mul_pow_le haM k
    have hstep : (a - k) * M ≤ a * (M - k) := by
      rcases le_or_gt k a with hk | hk
      · obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le hk
        obtain ⟨M', rfl⟩ := Nat.exists_eq_add_of_le (hk.trans haM)
        simp only [Nat.add_sub_cancel_left]
        have : a' ≤ M' := by omega
        nlinarith
      · rw [Nat.sub_eq_zero_of_le hk.le, zero_mul]
        exact Nat.zero_le _
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    calc (a - k) * a.descFactorial k * (M ^ k * M)
        = ((a - k) * M) * (a.descFactorial k * M ^ k) := by ring
      _ ≤ (a * (M - k)) * (a ^ k * M.descFactorial k) := Nat.mul_le_mul hstep ih
      _ = a ^ k * a * ((M - k) * M.descFactorial k) := by ring

theorem choose_ratio_le {a M : ℕ} (haM : a ≤ M) (hM : 0 < M) (k : ℕ) :
    (a.choose k : ℝ) / (M.choose k : ℝ) ≤ ((a : ℝ) / M) ^ k := by
  rcases Nat.eq_zero_or_pos (M.choose k) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]
    positivity
  · have hfa := Nat.descFactorial_eq_factorial_mul_choose a k
    have hfM := Nat.descFactorial_eq_factorial_mul_choose M k
    have hle := descFactorial_mul_pow_le haM k
    have hkf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hMc : (0 : ℝ) < (M.choose k : ℝ) := by exact_mod_cast hpos
    have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    rw [div_pow, div_le_div_iff₀ hMc (pow_pos hMr k)]
    have hle' : (a.descFactorial k : ℝ) * (M : ℝ) ^ k ≤ (a : ℝ) ^ k * (M.descFactorial k : ℝ) := by
      exact_mod_cast hle
    rw [hfa, hfM] at hle'
    push_cast at hle'
    nlinarith

theorem misses : Misses := by
  intro F _ _ M cols d P' g h hM _hP hd hg hh hne
  have ha := agree_lt cols hg hh hne
  have hset : ((univ : Finset (Fin M)).powersetCard P').filter
      (fun J => ∀ i ∈ J, g.eval (cols.pt i) = h.eval (cols.pt i)) = (agree cols g h).powersetCard P' := by
    ext J
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨hc, hJ⟩
      exact ⟨fun i hi => mem_filter.2 ⟨mem_univ _, hJ i hi⟩, hc⟩
    · rintro ⟨hJ, hc⟩
      exact ⟨hc, fun i hi => (mem_filter.1 (hJ hi)).2⟩
  rw [hset, card_powersetCard, card_powersetCard, card_univ, Fintype.card_fin]
  have haM : (agree cols g h).card ≤ M := by
    have := agree_add_diff cols g h
    omega
  refine (choose_ratio_le haM hM P').trans (pow_le_pow_left₀ (by positivity) ?_ P')
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  rw [le_sub_iff_add_le, ← add_div, div_le_one hMr]
  have : (agree cols g h).card + (M + 1 - d) ≤ M := by omega
  exact_mod_cast this

theorem coinMisses : CoinMisses := by
  intro M D P' B hM _hP hB
  unfold missShare
  have hset : ((univ : Finset (Fin M)).powersetCard P').filter (fun J => Disjoint J B)
      = Bᶜ.powersetCard P' := by
    ext J
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, subset_compl_iff_disjoint_right]
    tauto
  rw [hset, card_powersetCard, card_powersetCard, card_univ, Fintype.card_fin]
  have hc : Bᶜ.card + B.card = M := by rw [card_compl_add_card]; simp
  refine (choose_ratio_le (by omega) hM P').trans (pow_le_pow_left₀ (by positivity) ?_ P')
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  rw [le_sub_iff_add_le, ← add_div, div_le_one hMr]
  have : Bᶜ.card + D ≤ M := by omega
  exact_mod_cast this

theorem flaggedTruth : FlaggedTruth := by
  refine ⟨?_, ?_, ?_⟩
  · intro F _ _ M cols d P' g h chk bad hM hP hg hh hne hbad
    have hsub : diff cols g h ⊆ bad ∪ univ.filter fun i => g.eval (cols.pt i) ≠ chk i := by
      intro i hi
      simp only [diff, mem_filter, mem_univ, true_and] at hi
      simp only [mem_union, mem_filter, mem_univ, true_and]
      by_cases hb : i ∈ bad
      · exact Or.inl hb
      · right
        rw [hbad i hb]
        exact hi
    have hD := distance F M cols d g h hg hh hne
    have hc := card_le_card hsub
    have hfl : M + 1 - d ≤ (bad ∪ univ.filter fun i => g.eval (cols.pt i) ≠ chk i).card := by omega
    exact ⟨hfl, coinMisses M (M + 1 - d) P' _ hM hP hfl⟩
  · intro F _ _ M cols n D P' g w hM hP hg hfar
    have hfl := hfar g hg
    exact ⟨hfl, coinMisses M D P' _ hM hP hfl⟩
  · intro F _ _ M cols n D P' g r w hM hP hg hr hne hnear hhalf
    have hd := distance F M cols n g r hg hr hne
    have hsub : diff cols g r ⊆ (univ.filter fun i => g.eval (cols.pt i) ≠ w i) ∪
        (univ.filter fun i => r.eval (cols.pt i) ≠ w i) := by
      intro i hi
      simp only [diff, mem_filter, mem_univ, true_and] at hi
      simp only [mem_union, mem_filter, mem_univ, true_and]
      by_cases e : g.eval (cols.pt i) = w i
      · right
        rw [← e]
        exact fun h => hi h.symm
      · left
        exact e
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    have hfl : D ≤ (univ.filter fun i => g.eval (cols.pt i) ≠ w i).card := by omega
    exact ⟨hfl, coinMisses M D P' _ hM hP hfl⟩

section Weights

variable {E : Type} [Field E] [Fintype E] [DecidableEq E] {m : ℕ}

/-- The weights that take a nonzero vector `e` to a given value are a share `1/|E|` of all weights. -/
theorem weights_card (e : Fin m → E) (e₀ : E) (he : e ≠ 0) :
    (univ.filter fun χ : Fin m → E => e₀ + ∑ i, χ i * e i = 0).card * Fintype.card E
      = Fintype.card E ^ m := by
  obtain ⟨j, hj⟩ : ∃ j, e j ≠ 0 := by
    by_contra h
    push Not at h
    exact he (funext h)
  let f : (Fin m → E) →+ E :=
    { toFun := fun χ => ∑ i, χ i * e i
      map_zero' := by simp
      map_add' := by
        intro a b
        simp [add_mul, sum_add_distrib] }
  have hs : ∀ y, y ∈ Set.range f := fun y => ⟨Pi.single j (y / e j), by
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [sum_eq_single j (by intro b _ hb; simp [Pi.single_eq_of_ne hb]) (by simp)]
    simp [hj]⟩
  have h1 : ∀ y, (univ.filter fun χ => f χ = y).card = (univ.filter fun χ => f χ = -e₀).card :=
    fun y => AddMonoidHom.card_fiber_eq_of_mem_range f (hs y) (hs _)
  have h2 : (univ : Finset (Fin m → E)).card = ∑ y : E, (univ.filter fun χ => f χ = y).card :=
    card_eq_sum_card_fiberwise (fun _ _ => by simp)
  have h3 : (univ.filter fun χ : Fin m → E => e₀ + ∑ i, χ i * e i = 0)
      = univ.filter fun χ => f χ = -e₀ := by
    ext χ
    simp only [mem_filter, mem_univ, true_and, f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    constructor <;> intro h <;> linear_combination h
  rw [h3]
  simp only [h1, sum_const, card_univ, smul_eq_mul, Fintype.card_fun, Fintype.card_fin] at h2
  rw [h2, mul_comm]

omit [DecidableEq E] in
/-- From a count of weights to a share. -/
theorem share_le {a b : ℕ} (h : a * Fintype.card E ≤ b * Fintype.card E ^ m) :
    (a : ℝ) / (Fintype.card E : ℝ) ^ m ≤ (b : ℝ) / (Fintype.card E : ℝ) := by
  have hE : (0 : ℝ) < (Fintype.card E : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ (pow_pos hE m) hE]
  exact_mod_cast h

end Weights

theorem trueFlags : TrueFlags := by
  intro E _ _ _ M m δ
  -- the errors of the rows and of the mask row at each column
  set e : Fin M → Fin m → E := fun j i => (δ.row i).eval (δ.pt j) - δ.sym i j with he
  set e₀ : Fin M → E := fun j => δ.maskRow.eval (δ.pt j) - δ.maskSym j with he₀
  have hflag : ∀ χ j, j ∈ δ.flags χ ↔ e₀ j + ∑ i, χ i * e j i ≠ 0 := by
    intro χ j
    simp only [Decoded.flags, mem_filter, mem_univ, true_and, eval_add, eval_finsetSum, eval_mul,
      eval_C, he, he₀, mul_sub, sum_sub_distrib]
    constructor <;> intro h h' <;> apply h <;> linear_combination h'
  have hbad : ∀ j, j ∈ δ.bad ↔ e₀ j ≠ 0 ∨ e j ≠ 0 := by
    intro j
    simp only [Decoded.bad, mem_filter, mem_univ, true_and, he, he₀, Function.ne_iff,
      Pi.zero_apply, sub_ne_zero]
    constructor
    · rintro (h | ⟨i, h⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨i, h.symm⟩
    · rintro (h | ⟨i, h⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨i, h.symm⟩
  have hsub : ∀ χ : Fin m → E, δ.flags χ ⊆ δ.bad := by
    intro χ j hj
    rw [hflag] at hj
    rw [hbad]
    by_contra hn
    push Not at hn
    exact hj (by simp [hn.1, hn.2])
  suffices hshare : ((univ.filter fun χ : Fin m → E => δ.flags χ ≠ δ.bad).card : ℝ)
      / (Fintype.card E : ℝ) ^ m ≤ (δ.bad.card : ℝ) / (Fintype.card E : ℝ) by
    refine ⟨hsub, hshare, fun F _ _ cols d hM => le_trans ?_ hshare⟩
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine Nat.cast_le.2 (card_le_card fun χ hχ => ?_)
    simp only [mem_filter, mem_univ, true_and] at hχ ⊢
    intro heq
    obtain ⟨g, h, chk, hg, hh, hne, hchk, hlt⟩ := hχ
    rw [heq] at hlt
    have := (flaggedTruth.1 F M cols d 0 g h chk δ.bad hM (Nat.zero_le _) hg hh hne hchk).1
    omega
  refine share_le ?_
  have hcover : (univ.filter fun χ : Fin m → E => δ.flags χ ≠ δ.bad) ⊆
      (univ.filter fun j => e j ≠ 0).biUnion fun j =>
        univ.filter fun χ : Fin m → E => e₀ j + ∑ i, χ i * e j i = 0 := by
    intro χ hχ
    simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hχ ⊢
    obtain ⟨j, hjb, hjf⟩ := exists_of_ssubset (ssubset_of_subset_of_ne (hsub χ) hχ)
    rw [hflag, not_not] at hjf
    refine ⟨j, fun h0 => ?_, hjf⟩
    rcases (hbad j).1 hjb with h | h
    · exact h (by simpa [h0] using hjf)
    · exact h h0
  calc _ ≤ (∑ j ∈ univ.filter (fun j => e j ≠ 0),
          (univ.filter fun χ : Fin m → E => e₀ j + ∑ i, χ i * e j i = 0).card) * Fintype.card E :=
        Nat.mul_le_mul_right _ ((card_le_card hcover).trans card_biUnion_le)
    _ = ∑ j ∈ univ.filter (fun j => e j ≠ 0), Fintype.card E ^ m := by
        rw [sum_mul]
        exact sum_congr rfl fun j hj => weights_card (e j) (e₀ j) (by simpa using hj)
    _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        refine Nat.mul_le_mul_right _ (card_le_card fun j hj => ?_)
        exact (hbad j).2 (Or.inr (mem_filter.1 hj).2)

section Degrees

variable {F : Type} [Field F]

theorem degLt {p : F[X]} {n : ℕ} (h : p.natDegree < n) : p.degree < n :=
  lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast h)

theorem natDegLe {p : F[X]} {n : ℕ} (h : p.degree < n) : p.natDegree ≤ n - 1 := by
  by_cases hp : p = 0
  · simp [hp]
  · have := (natDegree_lt_iff_degree_lt hp).2 h
    omega

end Degrees

theorem trueDegree : TrueDegree := by
  intro F _ K P U V x y R₀ R₁ R₂ Z hP hU hV hx hy h0 h1 h2 hZ
  have bU := natDegLe hU
  have bV := natDegLe hV
  have bx := natDegLe hx
  have byy := natDegLe hy
  have b0 := natDegLe h0
  have b1 := natDegLe h1
  have b2 := natDegLe h2
  apply degLt
  have hX := natDegree_X_pow_le (R := F) (P - 1)
  have e1 : (U * V).natDegree ≤ 2 * (K + P) - 2 := natDegree_mul_le.trans (by omega)
  have e2 : (x * V).natDegree ≤ 2 * (K + P) - 2 := natDegree_mul_le.trans (by omega)
  have e3 : (y * U).natDegree ≤ 2 * (K + P) - 2 := natDegree_mul_le.trans (by omega)
  have e4 : (X ^ (P - 1) * R₂ : F[X]).natDegree ≤ K + 2 * P - 2 := natDegree_mul_le.trans (by omega)
  have e5 : (R₁ + X ^ (P - 1) * R₂).natDegree ≤ K + 2 * P - 2 :=
    natDegree_add_le_of_degree_le (by omega) e4
  have e6 : (Z * (R₁ + X ^ (P - 1) * R₂)).natDegree ≤ 2 * (K + P) - 2 :=
    natDegree_mul_le.trans (by omega)
  have e7 : (R₀ + Z * (R₁ + X ^ (P - 1) * R₂)).natDegree ≤ 2 * (K + P) - 2 :=
    natDegree_add_le_of_degree_le (by omega) e6
  have e8 := natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le e1 e2) e3) e7
  omega

set_option exponentiation.threshold 2000 in
theorem crateSizes : CrateSizes := by
  refine ⟨by norm_num, ?_, by norm_num, by norm_num, ?_⟩ <;> norm_num [zpow_neg]

set_option exponentiation.threshold 2000 in
theorem designMisses : DesignMisses := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  norm_num

theorem designTruth : DesignTruth := by
  intro F _ _ Pk g h hg hh hne
  have hd : (2 * (10311 + (980 + 128)) - 1 : ℕ) = 22837 := by norm_num
  rw [hd] at hg hh
  have h1 := misses F 25000 Pk.toColumns 22837 980 g h (by norm_num) (by norm_num) (by norm_num)
    hg hh hne
  have h2 : ((25000 + 1 - 22837 : ℕ) : ℝ) = 2164 := by norm_num
  rw [h2] at h1
  exact h1.trans designMisses.2.2

section Privacy

variable {F : Type} [Field F]

theorem rowOf_add {n : ℕ} (c c' : Fin n → F) : rowOf (c + c') = rowOf c + rowOf c' := by
  simp [rowOf, add_mul, sum_add_distrib]

theorem rowOf_coeff {n : ℕ} {z : F[X]} (hz : z.degree < n) : rowOf (fun m : Fin n => z.coeff m) = z := by
  by_cases h0 : z = 0
  · simp [rowOf, h0]
  have hn : z.natDegree < n := (natDegree_lt_iff_degree_lt h0).2 hz
  conv_rhs => rw [z.as_sum_range' n hn]
  simp only [rowOf, C_mul_X_pow_eq_monomial]
  exact Fin.sum_univ_eq_sum_range (fun i => monomial i (z.coeff i)) n

theorem coeff_rowOf {n : ℕ} (c : Fin n → F) (m : Fin n) : (rowOf c).coeff m = c m := by
  simp [rowOf, coeff_C_mul, coeff_X_pow, Fin.val_inj]

theorem values_add {M : ℕ} (cols : Columns F M) (J : Finset (Fin M)) (w w' : F[X]) :
    cols.values J (w + w') = cols.values J w + cols.values J w' := by
  funext j
  simp only [Columns.values, Pi.add_apply]
  split_ifs <;> simp

theorem values_of_zero {M : ℕ} (cols : Columns F M) (J : Finset (Fin M)) (w : F[X])
    (h : ∀ j ∈ J, w.eval (cols.pt j) = 0) : cols.values J w = 0 := by
  funext j
  simp only [Columns.values, Pi.zero_apply]
  split_ifs with hj
  · exact h j hj
  · rfl

variable {K M P : ℕ} (Pk : Packing F K M P)

theorem Packing.distinct : Function.Injective (Sum.elim Pk.sec Pk.pt) := by
  rintro (a | a) (b | b) h
  · exact congrArg _ (Pk.sec_inj h)
  · exact absurd h (Pk.apart a b)
  · exact absurd h.symm (Pk.apart b a)
  · exact congrArg _ (Pk.pt_inj h)

theorem Packing.shown_add (J : Finset (Fin M)) (c c' : Fin (K + P) → F) :
    Pk.shown J (c + c') = Pk.shown J c + Pk.shown J c' := by
  simp only [Packing.shown, rowOf_add, values_add]

theorem Packing.zero_monic : Pk.zero.Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)

theorem Packing.zero_natDegree : Pk.zero.natDegree = K := by
  unfold Packing.zero
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

theorem Packing.zero_eval_sec (k : Fin K) : Pk.zero.eval (Pk.sec k) = 0 := by
  unfold Packing.zero
  rw [eval_prod]
  exact prod_eq_zero (mem_univ k) (by simp)

theorem Packing.zero_eval_pt (j : Fin M) : Pk.zero.eval (Pk.pt j) ≠ 0 := by
  unfold Packing.zero
  rw [eval_prod, prod_ne_zero_iff]
  intro k _
  simp only [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.2 (Pk.apart k j).symm

/-- A word that vanishes at the secret points is a multiple of `Z`. -/
theorem Packing.mod_zero {W : F[X]} (hW : ∀ k, W.eval (Pk.sec k) = 0) : W %ₘ Pk.zero = 0 := by
  classical
  have hm := Pk.zero_monic
  apply eq_zero_of_degree_lt_of_eval_finset_eq_zero (univ.image Pk.sec)
  · rw [card_image_of_injective _ Pk.sec_inj, card_univ, Fintype.card_fin]
    have := degree_modByMonic_lt W hm
    rwa [degree_eq_natDegree hm.ne_zero, Pk.zero_natDegree] at this
  · intro z hz
    obtain ⟨k, -, rfl⟩ := mem_image.1 hz
    have h := congrArg (eval (Pk.sec k)) (modByMonic_add_div W Pk.zero)
    rw [eval_add, eval_mul, Pk.zero_eval_sec, zero_mul, add_zero] at h
    rw [h, hW]

/-- The free part of the mask pair of proofs/nunatak-ot.md reaches every word of degree below `2(K + P) - 1` that is zero on
`J` and at the secret points, for `|J| ≤ K + 1`. -/
theorem Packing.free_onto (J : Finset (Fin M)) (hP : 0 < P) (hJ : J.card ≤ K + 1) (W : F[X])
    (hW : W.degree < (2 * (K + P) - 1 : ℕ)) (hWJ : ∀ j ∈ J, W.eval (Pk.pt j) = 0)
    (hWs : ∀ k, W.eval (Pk.sec k) = 0) :
    ∃ R₁ R₂ : F[X], R₁.degree < (K + P : ℕ) ∧ R₂.degree < (K + P : ℕ) ∧
      (∀ j ∈ J, R₁.eval (Pk.pt j) = 0 ∧ R₂.eval (Pk.pt j) = 0) ∧
      Pk.zero * (R₁ + X ^ (P - 1) * R₂) = W := by
  classical
  have hm := Pk.zero_monic
  have hWQ : W = Pk.zero * (W /ₘ Pk.zero) := by
    have := modByMonic_add_div W Pk.zero
    rw [Pk.mod_zero hWs, zero_add] at this
    exact this.symm
  have hQd : (W /ₘ Pk.zero).natDegree ≤ K + 2 * P - 2 := by
    rw [natDegree_divByMonic W hm, Pk.zero_natDegree]
    have := natDegLe hW
    omega
  have hQJ : ∀ j ∈ J, (W /ₘ Pk.zero).eval (Pk.pt j) = 0 := by
    intro j hj
    have h := hWJ j hj
    rw [hWQ, eval_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (Pk.zero_eval_pt j)
  have hXm : (X ^ (P - 1) : F[X]).Monic := monic_X_pow _
  have hQAB := modByMonic_add_div (W /ₘ Pk.zero) (X ^ (P - 1))
  have hA0' := degree_modByMonic_lt (W /ₘ Pk.zero) hXm
  rw [degree_X_pow] at hA0'
  have hA0 := natDegLe hA0'
  have hB0 : ((W /ₘ Pk.zero) /ₘ X ^ (P - 1)).natDegree ≤ K + P - 1 := by
    rw [natDegree_divByMonic _ hXm, natDegree_X_pow]
    omega
  have hinj : Set.InjOn Pk.pt J := Pk.pt_inj.injOn
  have hL := natDegLe (Lagrange.degree_interpolate_lt
    (fun j => ((W /ₘ Pk.zero) /ₘ X ^ (P - 1)).eval (Pk.pt j)) hinj)
  have hLJ : ∀ j ∈ J, (Lagrange.interpolate J Pk.pt
      (fun j => ((W /ₘ Pk.zero) /ₘ X ^ (P - 1)).eval (Pk.pt j))).eval (Pk.pt j)
        = ((W /ₘ Pk.zero) /ₘ X ^ (P - 1)).eval (Pk.pt j) :=
    fun j hj => Lagrange.eval_interpolate_at_node _ hinj hj
  set Q := W /ₘ Pk.zero
  set A0 := Q %ₘ X ^ (P - 1)
  set B0 := Q /ₘ X ^ (P - 1)
  set L := Lagrange.interpolate J Pk.pt (fun j => B0.eval (Pk.pt j))
  have hX := natDegree_X_pow_le (R := F) (P - 1)
  refine ⟨A0 + X ^ (P - 1) * L, B0 - L, ?_, ?_, ?_, ?_⟩
  · apply degLt
    have : (X ^ (P - 1) * L).natDegree ≤ K + P - 1 := natDegree_mul_le.trans (by omega)
    have := natDegree_add_le_of_degree_le (show A0.natDegree ≤ K + P - 1 by omega) this
    omega
  · apply degLt
    have := natDegree_sub_le_of_le (show B0.natDegree ≤ K + P - 1 from hB0)
      (show L.natDegree ≤ K + P - 1 by omega)
    omega
  · intro j hj
    have hQ := congrArg (eval (Pk.pt j)) hQAB
    rw [eval_add, eval_mul, hQJ j hj] at hQ
    refine ⟨?_, ?_⟩
    · rw [eval_add, eval_mul, hLJ j hj]
      exact hQ
    · rw [eval_sub, hLJ j hj, sub_self]
  · conv_rhs => rw [hWQ, ← hQAB]
    ring

/-- The whole mask reaches every word of degree below `2(K + P) - 1` that is zero on `J`, for
`|J| ≤ P ≤ K + 1`. -/
theorem Packing.whole_onto (J : Finset (Fin M)) (hP : 0 < P) (hJP : J.card ≤ P) (hPK : P ≤ K + 1)
    (W : F[X]) (hW : W.degree < (2 * (K + P) - 1 : ℕ)) (hWJ : ∀ j ∈ J, W.eval (Pk.pt j) = 0) :
    ∃ R₀ R₁ R₂ : F[X], R₀.degree < (K + P : ℕ) ∧ R₁.degree < (K + P : ℕ) ∧
      R₂.degree < (K + P : ℕ) ∧
      (∀ j ∈ J, R₀.eval (Pk.pt j) = 0 ∧ R₁.eval (Pk.pt j) = 0 ∧ R₂.eval (Pk.pt j) = 0) ∧
      Pk.mask R₀ R₁ R₂ = W := by
  classical
  set s : Finset (Fin K ⊕ Fin M) := (univ.map Function.Embedding.inl) ∪ (J.map Function.Embedding.inr)
  set pt : Fin K ⊕ Fin M → F := Sum.elim Pk.sec Pk.pt
  set r : Fin K ⊕ Fin M → F := Sum.elim (fun k => W.eval (Pk.sec k)) (fun _ => 0)
  have hinj : Set.InjOn pt s := Pk.distinct.injOn
  have hcard : s.card = K + J.card := by
    rw [card_union_of_disjoint, card_map, card_map, card_univ, Fintype.card_fin]
    rw [disjoint_left]
    intro x hx hx'
    simp only [mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hx hx'
    obtain ⟨a, -, rfl⟩ := hx
    obtain ⟨b, -, hb⟩ := hx'
    cases hb
  have hR0 : (Lagrange.interpolate s pt r).degree < (K + P : ℕ) := by
    refine lt_of_lt_of_le (Lagrange.degree_interpolate_lt r hinj) ?_
    rw [hcard]
    exact_mod_cast (by omega : K + J.card ≤ K + P)
  have hR0s : ∀ k, (Lagrange.interpolate s pt r).eval (Pk.sec k) = W.eval (Pk.sec k) :=
    fun k => Lagrange.eval_interpolate_at_node r hinj (i := Sum.inl k) (by simp [s])
  have hR0J : ∀ j ∈ J, (Lagrange.interpolate s pt r).eval (Pk.pt j) = 0 :=
    fun j hj => Lagrange.eval_interpolate_at_node r hinj (i := Sum.inr j) (by simp [s, hj])
  set R₀ := Lagrange.interpolate s pt r
  have hd : (W - R₀).degree < (2 * (K + P) - 1 : ℕ) := by
    apply degLt
    have := natDegree_sub_le_of_le (natDegLe hW) (show R₀.natDegree ≤ 2 * (K + P) - 1 - 1 by
      have := natDegLe hR0; omega)
    omega
  obtain ⟨R₁, R₂, h1, h2, hJ12, heq⟩ := Pk.free_onto J hP (by omega) (W - R₀) hd
    (fun j hj => by rw [eval_sub, hWJ j hj, hR0J j hj, sub_self])
    (fun k => by rw [eval_sub, hR0s k, sub_self])
  refine ⟨R₀, R₁, R₂, hR0, h1, h2, fun j hj => ⟨hR0J j hj, (hJ12 j hj).1, (hJ12 j hj).2⟩, ?_⟩
  unfold Packing.mask
  rw [heq]
  ring

end Privacy

theorem uniform : Uniform := by
  intro F _ _ K M P Pk J hJ σ σ' v v' hv hv'
  classical
  -- the shift: values σ' - σ at the secret points and v' - v at the columns of J
  set s : Finset (Fin K ⊕ Fin M) := (univ.map Function.Embedding.inl) ∪ (J.map Function.Embedding.inr)
  set pt : Fin K ⊕ Fin M → F := Sum.elim Pk.sec Pk.pt
  set r : Fin K ⊕ Fin M → F := Sum.elim (σ' - σ) (v' - v)
  set z : F[X] := Lagrange.interpolate s pt r
  have hinj : Set.InjOn pt s := Pk.distinct.injOn
  have hcard : s.card = K + J.card := by
    rw [card_union_of_disjoint, card_map, card_map, card_univ, Fintype.card_fin]
    rw [disjoint_left]
    intro x hx hx'
    simp only [mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hx hx'
    obtain ⟨a, -, rfl⟩ := hx
    obtain ⟨b, -, hb⟩ := hx'
    cases hb
  have hz : z.degree < (K + P : ℕ) := by
    have := Lagrange.degree_interpolate_lt r hinj
    refine lt_of_lt_of_le this ?_
    rw [hcard]
    exact_mod_cast (by omega : K + J.card ≤ K + P)
  have hzsec : ∀ i, z.eval (Pk.sec i) = σ' i - σ i := by
    intro i
    have := Lagrange.eval_interpolate_at_node r hinj (i := Sum.inl i) (by simp [s])
    exact this
  have hzcol : ∀ j ∈ J, z.eval (Pk.pt j) = v' j - v j := by
    intro j hj
    have := Lagrange.eval_interpolate_at_node r hinj (i := Sum.inr j) (by simp [s, hj])
    exact this
  set zc : Fin (K + P) → F := fun m => z.coeff m
  have hrow : rowOf zc = z := rowOf_coeff hz
  refine Finset.card_equiv (Equiv.addRight zc) fun c => ?_
  simp only [mem_filter, mem_univ, true_and, Equiv.coe_addRight]
  have hsec : Pk.secrets (c + zc) = Pk.secrets c + (σ' - σ) := by
    funext i
    simp [Packing.secrets, rowOf_add, hrow, hzsec]
  have hshown : ∀ j, Pk.shown J (c + zc) j = Pk.shown J c j + (v' j - v j) := by
    intro j
    by_cases hj : j ∈ J
    · simp [Packing.shown, Columns.values, hj, rowOf_add, hrow, hzcol j hj]
    · simp [Packing.shown, Columns.values, hj, hv j hj, hv' j hj]
  rw [hsec]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [h1]; abel, ?_⟩
    funext j
    rw [hshown, h2]
    ring
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · funext i
      have := congrFun h1 i
      simp only [Pi.add_apply, Pi.sub_apply] at this
      linear_combination this
    · funext j
      have := hshown j
      rw [h2] at this
      linear_combination -this

theorem hides : Hides := by
  intro F _ _ K M P Pk J hJ σ σ' v
  classical
  by_cases hv : ∀ j ∉ J, v j = 0
  · exact uniform F K M P Pk J hJ σ σ' v v hv hv
  · push Not at hv
    obtain ⟨j, hj, hvj⟩ := hv
    have h : ∀ τ : Fin K → F, (univ.filter fun c => Pk.secrets c = τ ∧ Pk.shown J c = v) = ∅ := by
      intro τ
      rw [filter_eq_empty_iff]
      rintro c - ⟨-, hc⟩
      have := congrFun hc j
      simp [Packing.shown, Columns.values, hj] at this
      exact hvj this.symm
    rw [h σ, h σ']

theorem maskOnto : MaskOnto := by
  intro F _ K M P Pk J hP
  exact ⟨fun hJ W hW hWJ hWs => Pk.free_onto J hP hJ W hW hWJ hWs,
    fun hJP hPK W hW hWJ => Pk.whole_onto J hP hJP hPK W hW hWJ⟩

theorem shownFits : ShownFits := by
  intro M P' s
  have := card_union_le s.opened s.tested
  have := s.opened_card
  have := s.tested_card
  unfold Shown.cols
  omega

theorem maskHides : MaskHides := by
  intro F _ _ K M P Pk J hP hJP hPK A A' hA hA' hAJ
  classical
  have hdeg : (A - A').degree < (2 * (K + P) - 1 : ℕ) := by
    apply degLt
    have := natDegree_sub_le_of_le (natDegLe hA) (natDegLe hA')
    omega
  have hzJ : ∀ j ∈ J, (A - A').eval (Pk.pt j) = 0 := by
    intro j hj
    rw [eval_sub, hAJ j hj, sub_self]
  constructor
  · intro W v
    obtain ⟨R₀, R₁, R₂, h0, h1, h2, hJ, heq⟩ := Pk.whole_onto J hP hJP hPK (A - A') hdeg hzJ
    set k : Fin 3 → Fin (K + P) → F := ![fun m => R₀.coeff m, fun m => R₁.coeff m, fun m => R₂.coeff m]
    have e0 : rowOf (k 0) = R₀ := rowOf_coeff h0
    have e1 : rowOf (k 1) = R₁ := rowOf_coeff h1
    have e2 : rowOf (k 2) = R₂ := rowOf_coeff h2
    have hk : ∀ i, Pk.shown J (k i) = 0 := by
      intro i
      apply values_of_zero
      intro j hj
      fin_cases i
      · simpa [e0] using (hJ j hj).1
      · simpa [e1] using (hJ j hj).2.1
      · simpa [e2] using (hJ j hj).2.2
    refine Finset.card_equiv (Equiv.addRight k) fun c => ?_
    simp only [mem_filter, mem_univ, true_and, Equiv.coe_addRight, Pi.add_apply, rowOf_add,
      Pk.shown_add, hk, add_zero, e0, e1, e2]
    have hm : Pk.mask (rowOf (c 0) + R₀) (rowOf (c 1) + R₁) (rowOf (c 2) + R₂)
        = Pk.mask (rowOf (c 0)) (rowOf (c 1)) (rowOf (c 2)) + (A - A') := by
      rw [← heq]
      unfold Packing.mask
      ring
    rw [hm]
    constructor
    · rintro ⟨h, hs⟩
      exact ⟨by rw [← h]; ring, hs⟩
    · rintro ⟨h, hs⟩
      exact ⟨by rw [← h]; ring, hs⟩
  · intro hAs W v
    obtain ⟨R₁, R₂, h1, h2, hJ, heq⟩ := Pk.free_onto J hP (by omega) (A - A') hdeg hzJ
      (fun k => by rw [eval_sub, hAs k, sub_self])
    set k : Fin 2 → Fin (K + P) → F := ![fun m => R₁.coeff m, fun m => R₂.coeff m]
    have e1 : rowOf (k 0) = R₁ := rowOf_coeff h1
    have e2 : rowOf (k 1) = R₂ := rowOf_coeff h2
    have hk : ∀ i, Pk.shown J (k i) = 0 := by
      intro i
      apply values_of_zero
      intro j hj
      fin_cases i
      · simpa [e1] using (hJ j hj).1
      · simpa [e2] using (hJ j hj).2
    refine Finset.card_equiv (Equiv.addRight k) fun c => ?_
    simp only [mem_filter, mem_univ, true_and, Equiv.coe_addRight, Pi.add_apply, rowOf_add,
      Pk.shown_add, hk, add_zero, e1, e2]
    have hm : Pk.zero * (rowOf (c 0) + R₁ + X ^ (P - 1) * (rowOf (c 1) + R₂))
        = Pk.zero * (rowOf (c 0) + X ^ (P - 1) * rowOf (c 1)) + (A - A') := by
      rw [← heq]
      ring
    rw [hm]
    constructor
    · rintro ⟨h, hs⟩
      exact ⟨by rw [← h]; ring, hs⟩
    · rintro ⟨h, hs⟩
      exact ⟨by rw [← h]; ring, hs⟩

theorem maskedTest : MaskedTest := by
  intro E _ _ M n cols T hT
  classical
  refine ⟨fun W hW => ?_, fun J T' hT' hJ W v => ?_⟩
  · rw [card_eq_one]
    refine ⟨fun m => (W - T).coeff m, ?_⟩
    have hd : (W - T).degree < n := by
      rw [← mem_degreeLT] at hW hT ⊢
      exact Submodule.sub_mem _ hW hT
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h
      funext m
      rw [← coeff_rowOf c m, ← h]
      simp
    · rintro rfl
      rw [rowOf_coeff hd]
      ring
  · have hd : (T - T').degree < n := by
      rw [← mem_degreeLT] at hT hT' ⊢
      exact Submodule.sub_mem _ hT hT'
    set k : Fin n → E := fun m => (T - T').coeff m
    have e : rowOf k = T - T' := rowOf_coeff hd
    have hk : cols.values J (T - T') = 0 := by
      apply values_of_zero
      intro j hj
      rw [eval_sub, hJ j hj, sub_self]
    refine Finset.card_equiv (Equiv.addRight k) fun c => ?_
    simp only [mem_filter, mem_univ, true_and, Equiv.coe_addRight, rowOf_add, values_add, hk,
      add_zero, e]
    constructor
    · rintro ⟨h, hs⟩
      exact ⟨by rw [← h]; ring, hs⟩
    · rintro ⟨h, hs⟩
      exact ⟨by rw [← h]; ring, hs⟩

theorem bitRow : BitRow := by
  refine ⟨?_, ?_, ?_⟩
  · intro E _ K P m row χ hP hd
    have hterm : ∀ i, C (χ i) * (row i ^ 2 - row i) ∈ degreeLT E (2 * (K + P) - 1) := by
      intro i
      rw [← smul_eq_C_mul]
      refine Submodule.smul_mem _ _ (mem_degreeLT.2 (degLt ?_))
      have h1 := natDegLe (hd i)
      have h2 : (row i ^ 2).natDegree ≤ 2 * (row i).natDegree := natDegree_pow_le
      have h3 := natDegree_sub_le (row i ^ 2) (row i)
      omega
    exact mem_degreeLT.1 (Submodule.sum_mem _ fun i _ => hterm i)
  · intro E _ K M P m Pk row χ hb k
    rw [bitTestRow, eval_finsetSum]
    refine sum_eq_zero fun i _ => ?_
    rcases hb i k with h | h <;> simp [h]
  · intro E _ _ K M P m Pk row ⟨i, k, h0, h1⟩
    classical
    set e : Fin m → E := fun i => (row i).eval (Pk.sec k) ^ 2 - (row i).eval (Pk.sec k) with he
    have hne : e ≠ 0 := by
      intro h
      have hi := congrFun h i
      simp only [he, Pi.zero_apply] at hi
      have : (row i).eval (Pk.sec k) * ((row i).eval (Pk.sec k) - 1) = 0 := by
        linear_combination hi
      rcases mul_eq_zero.1 this with h | h
      · exact h0 h
      · exact h1 (sub_eq_zero.1 h)
    have hshare := share_le (E := E) (m := m) (b := 1)
      (a := (univ.filter fun χ : Fin m → E => ∀ k, (bitTestRow row χ).eval (Pk.sec k) = 0).card) ?_
    · simpa using hshare
    rw [one_mul, ← weights_card e 0 hne]
    refine Nat.mul_le_mul_right _ (card_le_card fun χ hχ => ?_)
    simp only [mem_filter, mem_univ, true_and] at hχ ⊢
    have := hχ k
    simpa [bitTestRow, eval_finsetSum, he] using this

theorem bitMask : BitMask := by
  refine ⟨?_, ?_, ?_⟩
  · intro F _ K M P Pk T R₁ R₂ hP hT h1 h2
    have h0 : (0 : F[X]).degree < (K + P : ℕ) := by
      rw [degree_zero]
      exact WithBot.bot_lt_coe _
    have hm := trueDegree F K P 0 0 0 0 0 R₁ R₂ Pk.zero hP h0 h0 h0 h0 h0 h1 h2
      Pk.zero_natDegree.le
    simp only [mul_zero, zero_add] at hm
    exact lt_of_le_of_lt (degree_add_le _ _) (max_lt hT hm)
  · intro F _ K M P Pk T R₁ R₂ k
    rw [eval_add, eval_mul, Pk.zero_eval_sec, zero_mul, add_zero]
  · intro F _ _ K M P Pk J hP hJ hPK T T' hT hT' hTJ hTs
    exact (maskHides F K M P Pk J hP hJ hPK T T' hT hT' hTJ).2 hTs

theorem subcodeDistance : SubcodeDistance := by
  intro F _ _ K M P Pk d g h hg hh hne hs
  classical
  have hlt : (g - h).degree < d := by
    rw [← mem_degreeLT] at hg hh ⊢
    exact Submodule.sub_mem _ hg hh
  have hdisj : Disjoint ((agree Pk.toColumns g h).image Pk.pt) (univ.image Pk.sec) := by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨j, -, rfl⟩ := mem_image.1 hz
    obtain ⟨k, -, hk⟩ := mem_image.1 hz'
    exact Pk.apart k j hk
  have hcard : (((agree Pk.toColumns g h).image Pk.pt) ∪ (univ.image Pk.sec)).card
      = (agree Pk.toColumns g h).card + K := by
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ Pk.pt_inj,
      card_image_of_injective _ Pk.sec_inj, card_univ, Fintype.card_fin]
  have hsmall : (agree Pk.toColumns g h).card + K < d := by
    by_contra hc
    push Not at hc
    apply hne
    rw [← sub_eq_zero]
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero
      (((agree Pk.toColumns g h).image Pk.pt) ∪ (univ.image Pk.sec))
    · rw [hcard]
      exact lt_of_lt_of_le hlt (by exact_mod_cast hc)
    · intro z hz
      rcases mem_union.1 hz with hz | hz
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
        rw [eval_sub, sub_eq_zero]
        exact (mem_filter.1 hi).2
      · obtain ⟨k, -, rfl⟩ := mem_image.1 hz
        rw [eval_sub, sub_eq_zero]
        exact hs k
  have h2 := agree_add_diff Pk.toColumns g h
  omega

set_option exponentiation.threshold 2000 in
theorem subcodeSizes : SubcodeSizes := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;> norm_num [zpow_neg]

end Packed
