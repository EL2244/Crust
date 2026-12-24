import LowerBounds.Generic.Dispersed.Statement.Windows
/-! # Divided differences, and the shifts of the simulator -/
namespace LowerBounds.Generic.Dispersed
open Finset Polynomial

theorem hom_zero (A : Finset ℤ) : hom A 0 = 1 := by simp [hom]
theorem hom_empty (j : ℕ) : hom ∅ (j + 1) = 0 := by simp [hom]
theorem hom_insert {A : Finset ℤ} {a : ℤ} (h : a ∉ A) (n : ℕ) :
    hom (insert a A) n = ∑ p ∈ antidiagonal n, a ^ p.1 * hom A p.2 := by
  rw [hom, ← cons_eq_insert _ _ h, piAntidiag_cons h, sum_disjiUnion]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_map, hom, mul_sum]
  refine sum_congr rfl fun e he => ?_
  have h0 : e a = 0 := by_contra fun h' => h ((mem_piAntidiag.1 he).2 a h')
  rw [prod_cons]
  congr 1
  · simp [h0]
  · exact prod_congr rfl fun x hx => by
      have : x ≠ a := fun e => h (e ▸ hx)
      simp [this]
theorem hom_succ {A : Finset ℤ} {a : ℤ} (h : a ∉ A) (j : ℕ) :
    hom (insert a A) (j + 1) = a * hom (insert a A) j + hom A (j + 1) := by
  rw [hom_insert h, hom_insert h, Nat.sum_antidiagonal_succ, mul_sum, add_comm]
  simp only [pow_zero, one_mul, pow_succ]
  congr 1
  exact sum_congr rfl fun p _ => by ring

theorem hom_le (M n j : ℕ) (A : Finset ℤ) (hA : #A = n) (hM : ∀ a ∈ A, a.natAbs ≤ M) :
    (hom A j).natAbs ≤ n.multichoose j * M ^ j := by
  induction n generalizing A j with
  | zero =>
    rw [card_eq_zero] at hA; subst hA
    cases j <;> simp [hom_zero, hom_empty]
  | succ n ih =>
    obtain ⟨a, B, ha, rfl, hB⟩ := card_eq_succ.1 hA
    induction j with
    | zero => simp [hom_zero]
    | succ j ihj =>
      rw [hom_succ ha, Nat.multichoose_succ_succ]
      have h1 := ih (j + 1) B hB fun x hx => hM x (mem_insert_of_mem hx)
      have h2 : (a * hom (insert a B) j).natAbs ≤ M * ((n + 1).multichoose j * M ^ j) := by
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hM a (mem_insert_self _ _)) ihj
      refine (Int.natAbs_add_le _ _).trans ((Nat.add_le_add h2 h1).trans (le_of_eq ?_))
      ring

theorem gaps_insert {B : Finset ℤ} {a x : ℤ} (ha : a ∉ B) (hx : x ∈ B) : gaps (insert a B) x = (x - a) * gaps B x := by
  have hne : a ≠ x := fun e => ha (e ▸ hx)
  rw [gaps, erase_insert_of_ne hne, prod_insert fun h => ha (mem_of_mem_erase h), gaps]

section Field
variable {K : Type} [Field K]
/-- The divided difference of `X^m` on `A`, in the field `K`. -/
noncomputable def dd (K : Type) [Field K] (A : Finset ℤ) (m : ℕ) : K := ∑ x ∈ A, (x : K) ^ m / (gaps A x : K)

theorem gaps_ne_zero {A : Finset ℤ} (hA : Set.InjOn (Int.cast : ℤ → K) A) {x : ℤ} (hx : x ∈ A) : (gaps A x : K) ≠ 0 := by
  rw [gaps, Int.cast_prod]
  refine prod_ne_zero_iff.2 fun k hk => ?_
  rw [Int.cast_sub, sub_ne_zero]
  exact fun e => (ne_of_mem_erase hk) (hA hx (mem_of_mem_erase hk) e).symm

theorem dd_succ {B : Finset ℤ} {a : ℤ} (ha : a ∉ B) (hA : Set.InjOn (Int.cast : ℤ → K) (insert a B : Finset ℤ)) (m : ℕ) :
    dd K (insert a B) (m + 1) = a * dd K (insert a B) m + dd K B m := by
  rw [dd, dd, dd, sum_insert ha, sum_insert ha, mul_add, mul_sum, add_assoc, ← sum_add_distrib]
  congr 1
  · ring
  · refine sum_congr rfl fun x hx => ?_
    have h := gaps_ne_zero hA (mem_insert_of_mem hx)
    rw [gaps_insert ha hx, Int.cast_mul, Int.cast_sub] at h ⊢
    have h1 := left_ne_zero_of_mul h
    have h2 := right_ne_zero_of_mul h
    field_simp
    ring

theorem dd_eq (f m : ℕ) (A : Finset ℤ) (hA : #A = f + 1) (inj : Set.InjOn (Int.cast : ℤ → K) A) :
    dd K A m = if m < f then 0 else (hom A (m - f) : K) := by
  induction f generalizing A m with
  | zero =>
    obtain ⟨a, rfl⟩ := card_eq_one.1 hA
    have : ∀ j, hom {a} j = a ^ j := fun j => by
      induction j with
      | zero => simp [hom_zero]
      | succ j ih =>
        have := hom_succ (notMem_empty a) j
        rw [insert_empty_eq] at this
        rw [this, ih, hom_empty]; ring
    simp [dd, gaps, this]
  | succ f ih =>
    have sub : ∀ x, Set.InjOn (Int.cast : ℤ → K) (A.erase x : Finset ℤ) := fun x => inj.mono (coe_subset.2 (erase_subset _ _))
    have step : ∀ x ∈ A, ∀ m, dd K A (m + 1) = x * dd K A m + if m < f then 0 else (hom (A.erase x) (m - f) : K) := by
      intro x hx m
      have := dd_succ (K := K) (notMem_erase x A) (by rwa [insert_erase hx]) m
      rw [insert_erase hx, ih m (A.erase x) (by rw [card_erase_of_mem hx, hA]; rfl) (sub x)] at this
      exact this
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (show 1 < #A by omega)
    induction m with
    | zero =>
      have h1 := step a ha 0
      have h2 := step b hb 0
      simp only [Nat.zero_sub, hom_zero] at h1 h2
      have : ((a : K) - b) * dd K A 0 = 0 := by linear_combination h2 - h1
      rw [if_pos (Nat.succ_pos f)]
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 fun e => hab (inj ha hb e))
    | succ m ihm =>
      rw [step a ha m, ihm]
      rcases lt_trichotomy m f with h | rfl | h
      · simp [h, show m < f + 1 by omega]
      · simp [hom_zero]
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h
        have := hom_succ (notMem_erase a A) j
        rw [insert_erase ha] at this
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show f + j + 1 - (f + 1) = j by omega,
          show f + j + 1 - f = j + 1 by omega, show f + j + 1 + 1 - (f + 1) = j + 1 by omega, this]
        push_cast; ring

/-- The divided difference on `f + 1` nodes kills each polynomial of degree under `f`. -/
theorem dd_low {f : ℕ} {A : Finset ℤ} (hA : #A = f + 1) (inj : Set.InjOn (Int.cast : ℤ → K) A) (p : K[X])
    (hp : p.degree < f) : ∑ x ∈ A, p.eval (x : K) / (gaps A x : K) = 0 := by
  by_cases h0 : p = 0
  · simp [h0]
  have hd : p.natDegree < f := (natDegree_lt_iff_degree_lt h0).2 hp
  simp only [eval_eq_sum_range' hd, sum_div]
  rw [sum_comm]
  refine sum_eq_zero fun d hd' => ?_
  have := dd_eq (K := K) f d A hA inj
  rw [if_pos (mem_range.1 hd'), dd] at this
  simp only [mul_div_assoc, ← mul_sum, this, mul_zero]
end Field

theorem gaps_dvd {A : Finset ℤ} {x : ℤ} (hx : x ∈ A) : gaps A x ∣ (clear A : ℤ) :=
  Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (dvd_lcm (f := fun a => (gaps A a).natAbs) hx))

theorem divided : Divided := fun A f m hA => by
  have inj : Set.InjOn (Int.cast : ℤ → ℚ) A := Int.cast_injective.injOn
  have h := dd_eq (K := ℚ) f m A hA inj
  have e : ((∑ x ∈ A, weight A x * x ^ m : ℤ) : ℚ) = clear A * dd ℚ A m := by
    rw [dd, mul_sum, Int.cast_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [weight, Int.cast_mul, Int.cast_div (gaps_dvd hx) (gaps_ne_zero inj hx)]
    push_cast; ring
  rw [h] at e
  apply Int.cast_injective (α := ℚ)
  rw [e]; split_ifs <;> simp

theorem node_injective (N : ℕ) : Function.Injective (node N) := fun i j h => by
  simp only [node] at h; exact Fin.ext (by omega)
theorem node_le (N : ℕ) (i : Fin N) : (node N i).natAbs ≤ N / 2 := by
  have := i.isLt; simp only [node]; omega

theorem prod_le_desc (n : ℕ) (s : Finset ℕ) (h : ∀ t ∈ s, t ≤ n) : ∏ t ∈ s, t ≤ n.descFactorial #s := by
  induction n generalizing s with
  | zero =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
    · simp
    · rw [prod_eq_zero ht (by simpa using h t ht)]; exact Nat.zero_le _
  | succ n ih =>
    by_cases hn : n + 1 ∈ s
    · rw [← mul_prod_erase s _ hn, ← card_erase_add_one hn, Nat.succ_descFactorial_succ]
      exact Nat.mul_le_mul_left _ (ih _ fun t ht => by
        have := h t (mem_of_mem_erase ht); have := ne_of_mem_erase ht; omega)
    · refine (ih s fun t ht => ?_).trans (Nat.descFactorial_le _ (Nat.le_succ n))
      have := h t ht; have : t ≠ n + 1 := fun e => hn (e ▸ ht); omega

theorem prod_nodes_le {N : ℕ} (D : Finset (Fin N)) (i : Fin N) (hi : i ∉ D) :
    (∏ k ∈ D, (node N i - node N k)).natAbs ≤ (N - 1).descFactorial #D := by
  let φ : Fin N → ℕ := fun k => if k.val < i.val then i.val - k.val else k.val
  have hne : ∀ k ∈ D, k.val ≠ i.val := fun k hk e => hi (Fin.ext e ▸ hk)
  have inj : Set.InjOn φ D := fun k hk l hl e => by
    have := hne k hk; have := hne l hl
    simp only [φ] at e
    exact Fin.ext (by split_ifs at e <;> omega)
  calc _ = ∏ k ∈ D, (node N i - node N k).natAbs := map_prod Int.natAbsHom _ _
    _ ≤ ∏ k ∈ D, φ k := prod_le_prod' fun k _ => by simp only [φ, node]; split_ifs <;> omega
    _ = ∏ t ∈ D.image φ, t := (prod_image (f := fun t => t) inj).symm
    _ ≤ (N - 1).descFactorial #(D.image φ) := prod_le_desc _ _ fun t ht => by
        obtain ⟨k, -, rfl⟩ := mem_image.1 ht
        have := k.isLt; have := i.isLt
        simp only [φ]; split_ifs <;> omega
    _ = _ := by rw [card_image_of_injOn inj]

theorem shifts : Shifts := fun N f D i hD hi => by
  have hcard : #((insert i D).image (node N)) = f + 1 := by
    rw [card_image_of_injective _ (node_injective N), card_insert_of_notMem hi, hD]
  refine ⟨fun K _ inj j => ?_, fun g => ?_⟩
  · set A := (insert i D).image (node N) with hA
    have injA : Set.InjOn (Int.cast : ℤ → K) A := fun x hx y hy e => by
      obtain ⟨k, -, rfl⟩ := mem_image.1 hx
      obtain ⟨l, -, rfl⟩ := mem_image.1 hy
      rw [inj e]
    set I := Lagrange.interpolate D (fun k => (node N k : K)) fun k => (node N k : K) ^ (f + j)
    have h1 := dd_eq (K := K) f (f + j) A hcard injA
    rw [if_neg (by omega), Nat.add_sub_cancel_left] at h1
    have h2 := dd_low hcard injA I (hD ▸ Lagrange.degree_interpolate_lt _ inj.injOn)
    have h3 : ∑ x ∈ A, ((x : K) ^ (f + j) - I.eval (x : K)) / (gaps A x : K) = hom A j := by
      simp only [sub_div, sum_sub_distrib, h2, sub_zero]; exact h1
    have hiA : node N i ∈ A := mem_image_of_mem _ (mem_insert_self _ _)
    rw [sum_eq_single_of_mem _ hiA fun x hx hne => ?_] at h3
    · have hg : gaps A (node N i) = ∏ k ∈ D, (node N i - node N k) := by
        rw [gaps, hA, ← image_erase (node_injective N), erase_insert hi, prod_image (node_injective N).injOn]
      rw [div_eq_iff (gaps_ne_zero injA hiA)] at h3
      rw [h3, shift, hg]; push_cast; ring
    · obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
      have hk' : k ∈ D := (mem_insert.1 hk).resolve_left fun e => hne (by rw [e])
      rw [Lagrange.eval_interpolate_at_node _ inj.injOn hk', sub_self, zero_div]
  · rw [spread, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [shift, Int.natAbs_mul]
    refine Nat.mul_le_mul (hD ▸ prod_nodes_le D i hi) ((hom_le (N / 2) (f + 1) j _ hcard fun a ha => ?_).trans (le_of_eq ?_))
    · obtain ⟨k, -, rfl⟩ := mem_image.1 ha; exact node_le N k
    · rw [Nat.multichoose_eq, show f + 1 + j - 1 = f + j by omega]

end LowerBounds.Generic.Dispersed
