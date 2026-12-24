import Mathlib
/-! Strided shortness test (coin_count_single, coin_count_strided). -/
set_option linter.deprecated false
open Finset Polynomial
namespace StridedShortness
variable {F : Type*} [CommRing F]

/-- a size function (centred size mod p is one) -/
structure Size (F : Type*) [CommRing F] where
  N : F → ℝ
  zero : N 0 = 0
  neg : ∀ x, N (-x) = N x
  add : ∀ x y, N (x + y) ≤ N x + N y

lemma Size.nonneg (S : Size F) (x : F) : 0 ≤ S.N x := by
  have := S.add x (-x); rw [add_neg_cancel, S.zero, S.neg] at this; linarith

lemma Size.sub (S : Size F) (x y : F) : S.N (x - y) ≤ S.N x + S.N y := by
  rw [sub_eq_add_neg, ← S.neg y]; exact S.add _ _

lemma Size.sum (S : Size F) {ι : Type*} (s : Finset ι) (f : ι → F) :
    S.N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, S.N (f i) :=
  Finset.le_sum_of_subadditive S.N S.zero.le S.add s f

lemma doubling (a : ℕ → ℝ) (E : ℝ) (h : ∀ j, a j ≤ E + ∑ i ∈ range j, a i) (j : ℕ) :
    a j ≤ 2 ^ j * E := by
  have : ∀ j, E + ∑ i ∈ range j, a i ≤ 2 ^ j * E := by
    intro j; induction j with
    | zero => simp
    | succ j ih => rw [sum_range_succ, pow_succ]; have := h j; linarith
  exact (h j).trans (this j)

/-- solve from one end along an arithmetic progression (s of either sign) -/
lemma one_end (S : Size F) {ι : Type*} [Fintype ι] [DecidableEq ι] (pos : ι → ℤ)
    (hpos : Function.Injective pos) (d : ι → ℤ) (hd : ∀ i, d i = 0 ∨ d i = 1 ∨ d i = -1)
    (i0 : ι) (h0 : d i0 ≠ 0) (hmin : ∀ i, d i ≠ 0 → pos i0 ≤ pos i)
    (f : ℤ → F) (s : ℤ) (E : ℝ) (he : ∀ k, S.N (∑ i, d i • f (k - pos i * s)) ≤ E)
    (k0 : ℤ) (hk0 : ∀ n : ℤ, n < 0 → f (k0 + n * s) = 0) (j : ℕ) :
    S.N (f (k0 + j * s)) ≤ 2 ^ j * E := by
  classical
  have hN : ∀ i x, d i ≠ 0 → S.N (d i • x) = S.N x := by
    intro i x hi
    rcases hd i with h | h | h
    · exact absurd h hi
    · simp [h]
    · simp [h, S.neg]
  refine doubling (fun j => S.N (f (k0 + j * s))) E (fun j => ?_) j
  have h1 := he (k0 + j * s + pos i0 * s)
  rw [← add_sum_erase _ _ (mem_univ i0), add_sub_cancel_right] at h1
  set R := ∑ i ∈ univ.erase i0, d i • f (k0 + j * s + pos i0 * s - pos i * s) with hR
  have h2 := S.sub (d i0 • f (k0 + j * s) + R) R
  rw [add_sub_cancel_right, hN _ _ h0] at h2
  have h3 : S.N R ≤ ∑ i ∈ range j, S.N (f (k0 + i * s)) := by
    set J := (univ.erase i0).filter (fun i => d i ≠ 0 ∧ 0 ≤ j + pos i0 - pos i) with hJ
    have hRJ : R = ∑ i ∈ J, d i • f (k0 + ((j + pos i0 - pos i).toNat : ℤ) * s) := by
      rw [hR, hJ, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rw [Int.toNat_of_nonneg h.2]; congr 2; ring
      · by_cases hdi : d i = 0
        · simp [hdi]
        · have : (j : ℤ) + pos i0 - pos i < 0 := by
            by_contra hc; exact h ⟨hdi, not_lt.mp hc⟩
          have h4 := hk0 _ this
          have : k0 + j * s + pos i0 * s - pos i * s = k0 + (j + pos i0 - pos i) * s := by ring
          rw [this, h4, smul_zero]
    rw [hRJ]
    refine (S.sum _ _).trans ?_
    rw [sum_congr rfl (fun i hi => hN i _ (mem_filter.mp hi).2.1)]
    rw [← sum_image (s := J) (g := fun i => (j + pos i0 - pos i).toNat)
      (f := fun n : ℕ => S.N (f (k0 + n * s)))]
    · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => S.nonneg _)
      intro n hn
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
      simp only [hJ, mem_filter, mem_erase] at hi
      have h5 := hmin i hi.2.1
      have h6 : pos i ≠ pos i0 := fun h => hi.1.1 (hpos h)
      have h7 := hi.2.2
      rw [mem_range]; omega
    · intro a ha b hb hab
      simp only [hJ, coe_filter, Set.mem_setOf_eq] at ha hb
      have h5 := ha.2.2
      have h6 := hb.2.2
      simp only at hab
      apply hpos; omega
  linarith

/-- both ends: a ternary nonzero multiplier in T^sg, sequence supported on [0,m), m ≤ 2 h sg -/
lemma two_ends (S : Size F) {D : ℕ} (d : Fin D → ℤ) (hd : ∀ i, d i = 0 ∨ d i = 1 ∨ d i = -1)
    (hd0 : d ≠ 0) (f : ℤ → F) (sg m h : ℕ) (hm : m ≤ 2 * h * sg)
    (hlo : ∀ k, k < 0 → f k = 0) (hhi : ∀ k : ℤ, (m : ℤ) ≤ k → f k = 0) (Y : ℝ) (hY : 0 ≤ Y)
    (he : ∀ k, S.N (∑ i, d i • f (k - ((i : ℕ) : ℤ) * sg)) ≤ 2 * Y) (k : ℕ) :
    S.N (f k) ≤ 2 ^ h * Y := by
  classical
  by_cases hk : m ≤ k
  · rw [hhi k (by exact_mod_cast hk), S.zero]; positivity
  have hk : k < 2 * h * sg := by omega
  have hsg : 0 < sg := Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) hk)
  have hne : (univ.filter fun i => d i ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hd0
    exact ⟨i, by simpa using hi⟩
  have hq : k / sg < 2 * h := (Nat.div_lt_iff_lt_mul hsg).mpr hk
  have hr : k % sg < sg := Nat.mod_lt _ hsg
  have hkk : k % sg + k / sg * sg = k := Nat.mod_add_div' k sg
  generalize k / sg = q at hq hkk
  generalize k % sg = r at hr hkk
  have fin : ∀ j, j < h → (2:ℝ) ^ j * (2 * Y) ≤ 2 ^ h * Y := by
    intro j hj
    have : (2:ℝ) ^ (j+1) ≤ 2 ^ h := pow_le_pow_right₀ (by norm_num) hj
    rw [← mul_assoc, ← pow_succ]; exact mul_le_mul_of_nonneg_right this hY
  have hrz : (r : ℤ) < sg := by exact_mod_cast hr
  have hsz : (0 : ℤ) < sg := by exact_mod_cast hsg
  have hmz : (m : ℤ) ≤ 2 * h * sg := by exact_mod_cast hm
  by_cases hqh : q < h
  · obtain ⟨i0, hi0, hmin⟩ := exists_min_image _ (fun i : Fin D => ((i : ℕ) : ℤ)) hne
    have := one_end S (fun i : Fin D => ((i : ℕ) : ℤ))
      (fun a b hab => Fin.ext (by simpa using hab)) d hd i0 (by simpa using hi0)
      (fun i hi => hmin i (by simpa using hi)) f sg _ he r
      (fun n hn => hlo _ (by nlinarith)) q
    rw [← hkk]; push_cast; exact this.trans (fin q hqh)
  · obtain ⟨i0, hi0, hmin⟩ := exists_min_image _ (fun i : Fin D => -((i : ℕ) : ℤ)) hne
    obtain ⟨j, hj⟩ : ∃ j, q + j + 1 = 2 * h := ⟨2 * h - q - 1, by omega⟩
    have hjz : (q : ℤ) + j + 1 = 2 * h := by exact_mod_cast hj
    have := one_end S (fun i : Fin D => -((i : ℕ) : ℤ))
      (fun a b hab => Fin.ext (by simpa using hab)) d hd i0 (by simpa using hi0)
      (fun i hi => hmin i (by simpa using hi)) f (-sg) _ (by simpa using he)
      (r + (q + j) * sg)
      (fun n hn => hhi _ (by rw [← hjz] at hmz; nlinarith [Int.natCast_nonneg r])) j
    have e : (r : ℤ) + (q + j) * sg + j * -(sg : ℤ) = k := by rw [← hkk]; push_cast; ring
    rw [e] at this
    exact this.trans (fin j (by omega))

/-- zeta = sum_{j<D} bit_j T^(j.sg) -/
noncomputable def zeta {D : ℕ} (sg : ℕ) (b : Fin D → Bool) : F[X] :=
  ∑ j, if b j then X ^ ((j : ℕ) * sg) else 0

def ext (u : F[X]) (k : ℤ) : F := if 0 ≤ k then u.coeff k.toNat else 0

lemma ext_zeta {D : ℕ} (sg : ℕ) (b : Fin D → Bool) (u : F[X]) (k : ℤ) :
    ext (zeta sg b * u) k = ∑ j, (if b j then (1:ℤ) else 0) • ext u (k - ((j : ℕ) : ℤ) * sg) := by
  have hnn : ∀ j : Fin D, (0:ℤ) ≤ ((j : ℕ) : ℤ) * sg := fun j => by positivity
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    simp only [ext, zeta, sum_mul, Int.natCast_nonneg, if_true, Int.toNat_natCast, finset_sum_coeff]
    refine sum_congr rfl fun j _ => ?_
    cases b j
    · simp
    · simp only [if_true, coeff_X_pow_mul', one_smul]
      rw [← Nat.cast_mul]
      generalize (j : ℕ) * sg = n
      by_cases hn : n ≤ k
      · rw [if_pos hn, if_pos (by omega)]; congr 1; omega
      · rw [if_neg hn, if_neg (by omega)]
  · rw [ext, if_neg hk]; symm
    refine sum_eq_zero fun j _ => ?_
    have hneg : ¬ 0 ≤ k - ((j : ℕ) : ℤ) * sg := by have := hnn j; omega
    rw [ext, if_neg hneg, smul_zero]

/-- |u|_inf ≤ Y -/
def Small (S : Size F) (u : F[X]) (Y : ℝ) : Prop := ∀ k, S.N (u.coeff k) ≤ Y
/-- J is a window of width 2Y -/
def Window (S : Size F) (J : Set F) (Y : ℝ) : Prop := ∀ x ∈ J, ∀ x' ∈ J, S.N (x - x') ≤ 2 * Y
/-- every coefficient of u lies in J -/
def Passes (J : Set F) (u : F[X]) : Prop := ∀ k, u.coeff k ∈ J
/-- the elements of size at most Y form a window of width 2Y, and u passes it iff |u|_inf ≤ Y -/
lemma window_ball (S : Size F) (Y : ℝ) : Window S {x | S.N x ≤ Y} Y := fun x hx x' hx' => by
  have := S.sub x x'
  simp only [Set.mem_setOf_eq] at hx hx'
  linarith
/-- deg u < m -/
def DegLt (u : F[X]) (m : ℕ) : Prop := ∀ k, m ≤ k → u.coeff k = 0

lemma degLt_iff (u : F[X]) (m : ℕ) : DegLt u m ↔ u.degree < m :=
  (degree_lt_iff_coeff_zero u m).symm

lemma ext_nat (u : F[X]) (k : ℕ) : ext u k = u.coeff k := by simp [ext]

lemma ext_hi {u : F[X]} {m : ℕ} (hu : DegLt u m) (k : ℤ) (hk : (m : ℤ) ≤ k) : ext u k = 0 := by
  rw [ext, if_pos (by omega)]; exact hu _ (by omega)

lemma degLt_sum {ι : Type*} [Fintype ι] {D : ℕ} (sg m : ℕ) (b : ι → Fin D → Bool) (u : ι → F[X])
    (hu : ∀ t, DegLt (u t) m) : DegLt (∑ t, zeta sg (b t) * u t) (m + (D - 1) * sg) := by
  intro k hk
  rw [finset_sum_coeff]
  refine sum_eq_zero fun t _ => ?_
  rw [← ext_nat, ext_zeta]
  refine sum_eq_zero fun j _ => ?_
  have : (j : ℕ) * sg ≤ (D - 1) * sg := Nat.mul_le_mul_right _ (by have := j.2; omega)
  rw [ext_hi (hu t) _ (by rw [← Nat.cast_mul]; omega), smul_zero]

/-- two passing values of one zeta force u small -/
theorem two_values (S : Size F) {D : ℕ} (sg m h : ℕ) (hm : m ≤ 2 * h * sg) (u y0 : F[X])
    (hu : DegLt u m) {J : Set F} {Y : ℝ} (hJ : Window S J Y) (b b' : Fin D → Bool) (hb : b ≠ b')
    (h1 : Passes J (y0 + zeta sg b * u)) (h2 : Passes J (y0 + zeta sg b' * u)) :
    Small S u (2 ^ h * Y) := by
  have hY : 0 ≤ Y := by have := (S.nonneg _).trans (hJ _ (h1 0) _ (h1 0)); linarith
  intro k
  rw [← ext_nat]
  refine two_ends S (fun j => (if b j then (1:ℤ) else 0) - (if b' j then 1 else 0)) ?_ ?_ (ext u)
    sg m h hm (fun k hk => by rw [ext, if_neg (by omega)]) (ext_hi hu) Y hY ?_ k
  · intro i; cases b i <;> cases b' i <;> simp
  · intro hc; apply hb; funext i
    have := congrFun hc i
    revert this; cases b i <;> cases b' i <;> simp
  · intro k
    simp only [sub_smul, sum_sub_distrib, ← ext_zeta]
    unfold ext
    split_ifs
    · have := hJ _ (h1 k.toNat) _ (h2 k.toNat)
      rwa [coeff_add, coeff_add, add_sub_add_left_eq_sub] at this
    · rw [sub_zero, S.zero]; linarith

open Classical in
/-- Pr ≤ 2^-D as a count over all bit coins. Only u_{t0} needs degree < m. -/
theorem coin_count_single (S : Size F) {ι : Type*} [Fintype ι] [DecidableEq ι] (D sg m h : ℕ)
    (hm : m ≤ 2 * h * sg) (u : ι → F[X]) (t0 : ι) (hu : DegLt (u t0) m) {J : Set F} {Y : ℝ}
    (hJ : Window S J Y) (hbig : ¬ Small S (u t0) (2 ^ h * Y)) :
    #{b : ι → Fin D → Bool | Passes J (∑ t, zeta sg (b t) * u t)} * 2 ^ D
      ≤ Fintype.card (ι → Fin D → Bool) := by
  have hc : 2 ^ D = #(univ : Finset (Fin D → Bool)) := by simp
  rw [hc, ← card_product, ← card_univ]
  refine card_le_card_of_injOn (fun x => Function.update x.1 t0 x.2) (fun _ _ => by simp) ?_
  rintro ⟨b, c⟩ hb ⟨b', c'⟩ hb' hx
  simp only [coe_product, coe_filter, mem_univ, true_and, coe_univ, Set.mem_prod,
    Set.mem_setOf_eq, Set.mem_univ, and_true] at hb hb' hx
  have hcc : c = c' := by simpa using congrFun hx t0
  have hoff : ∀ t, t ≠ t0 → b t = b' t := fun t ht => by simpa [ht] using congrFun hx t
  have h0 : b t0 = b' t0 := by
    by_contra hne
    rw [← sum_erase_add _ _ (mem_univ t0)] at hb hb'
    have hs : ∑ x ∈ univ.erase t0, zeta sg (b' x) * u x = ∑ x ∈ univ.erase t0, zeta sg (b x) * u x :=
      sum_congr rfl (fun t ht => by rw [hoff t (mem_erase.mp ht).1])
    rw [hs] at hb'
    exact hbig (two_values S sg m h hm _ _ hu hJ _ _ hne hb hb')
  refine Prod.ext (funext fun t => ?_) hcc
  by_cases ht : t = t0
  · subst ht; exact h0
  · exact hoff t ht

/-- the choice h = ceil(ceil(m/sg)/2) meets the hypothesis m ≤ 2 h sg -/
lemma ceil_half_h_covers (m sg : ℕ) (hsg : 0 < sg) : m ≤ 2 * (((m + sg - 1) / sg + 1) / 2) * sg := by
  have h1 : m + sg - 1 < ((m + sg - 1) / sg + 1) * sg := by
    rw [← Nat.div_lt_iff_lt_mul hsg]; omega
  have h2 : (m + sg - 1) / sg ≤ 2 * (((m + sg - 1) / sg + 1) / 2) := by omega
  have h3 := Nat.mul_le_mul_right sg h2
  rw [add_mul] at h1; omega

open Classical in
lemma chain {A B : Type*} [Fintype A] [Fintype B] (Q : A → Prop) (P : A × B → Prop) (n k : ℕ)
    (hQ : #{a | Q a} * n ≤ k * Fintype.card A)
    (hP : ∀ a, ¬ Q a → #{b | P (a, b)} * n ≤ Fintype.card B) :
    #{x | P x} * n ≤ (k + 1) * Fintype.card (A × B) := by
  have h1 : #{x | P x} = ∑ a, #{b | P (a, b)} := by
    simp only [card_filter, Fintype.sum_prod_type]
  have h2 : ∑ a, #{b | P (a, b)} * n
      ≤ ∑ a, ((if Q a then 1 else 0) * n * Fintype.card B + Fintype.card B) := by
    refine sum_le_sum fun a _ => ?_
    split_ifs with h
    · have : #{b | P (a, b)} ≤ Fintype.card B := card_le_univ _
      nlinarith
    · simpa using hP a h
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul, ← card_filter, ← h1] at h2
  simp only [sum_const, card_univ, smul_eq_mul] at h2
  have h3 := Nat.mul_le_mul_right (Fintype.card B) hQ
  rw [Fintype.card_prod]; nlinarith

open Classical in
/-- Any D, strides and admissible h: Pr ≤ 3/2^D. -/
theorem coin_count_strided (S : Size F) {I1 I2 I3 : Type*} [Fintype I1] [Fintype I2] [Fintype I3]
    [DecidableEq I1] [DecidableEq I2] [DecidableEq I3] (D s1 s2 s3 h1 h2 h3 : ℕ)
    (H1 : 1 ≤ 2 * h1 * s1) (H2 : 1 + (D - 1) * s1 ≤ 2 * h2 * s2)
    (H3 : 1 + (D - 1) * s1 + (D - 1) * s2 ≤ 2 * h3 * s3)
    (s : I1 × I2 × I3 → F) {J : Set F} {Y : ℝ} (hJ : Window S J Y)
    (hbig : ∃ i, 2 ^ (h1 + h2 + h3) * Y < S.N (s i)) :
    #{x : ((I1 → Fin D → Bool) × (I2 → Fin D → Bool)) × (I3 → Fin D → Bool) |
        Passes J (∑ i, zeta s1 (x.1.1 i.1) * zeta s2 (x.1.2 i.2.1) * zeta s3 (x.2 i.2.2) * C (s i))}
      * 2 ^ D ≤ 3 * Fintype.card
        (((I1 → Fin D → Bool) × (I2 → Fin D → Bool)) × (I3 → Fin D → Bool)) := by
  obtain ⟨⟨i1, i2, i3⟩, hi⟩ := hbig
  let v1 (b1 : I1 → Fin D → Bool) (t2 : I2) (t3 : I3) : F[X] :=
    ∑ t1, zeta s1 (b1 t1) * C (s (t1, t2, t3))
  let v2 (b : (I1 → Fin D → Bool) × (I2 → Fin D → Bool)) (t3 : I3) : F[X] :=
    ∑ t2, zeta s2 (b.2 t2) * v1 b.1 t2 t3
  have d0 : ∀ a : F, DegLt (C a) 1 := fun a k hk => by rw [coeff_C, if_neg (by omega)]
  have d1 : ∀ b t2 t3, DegLt (v1 b t2 t3) (1 + (D - 1) * s1) :=
    fun b t2 t3 => degLt_sum _ _ _ _ fun _ => d0 _
  have d2 : ∀ b t3, DegLt (v2 b t3) (1 + (D - 1) * s1 + (D - 1) * s2) :=
    fun b t3 => degLt_sum _ _ _ _ fun _ => d1 _ _ _
  have l1 := coin_count_single S D s1 1 h1 H1 (fun t1 => C (s (t1, i2, i3))) i1 (d0 _)
    (window_ball S (2 ^ h2 * (2 ^ h3 * Y)))
    (fun hc => by
      have := hc 0
      rw [coeff_C_zero, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add] at this
      linarith)
  have l2 := chain (fun b1 => Small S (v1 b1 i2 i3) (2 ^ h2 * (2 ^ h3 * Y)))
    (fun b => Small S (v2 b i3) (2 ^ h3 * Y)) (2 ^ D) 1 (by rw [one_mul]; convert l1 using 3; rfl)
    (fun a ha => by
      convert coin_count_single S D s2 _ h2 H2 (fun t2 => v1 a t2 i3) i2 (d1 _ _ _) (window_ball S _) ha
        using 3; rfl)
  have l3 := chain (fun b => Small S (v2 b i3) (2 ^ h3 * Y))
    (fun x : _ × (I3 → Fin D → Bool) => Passes J (∑ t3, zeta s3 (x.2 t3) * v2 x.1 t3)) (2 ^ D) 2
    (by convert l2)
    (fun a ha => by convert coin_count_single S D s3 _ h3 H3 (fun t3 => v2 a t3) i3 (d2 _ _) hJ ha)
  have e : ∀ x : ((I1 → Fin D → Bool) × (I2 → Fin D → Bool)) × (I3 → Fin D → Bool),
      (∑ i : I1 × I2 × I3,
        zeta s1 (x.1.1 i.1) * zeta s2 (x.1.2 i.2.1) * zeta s3 (x.2 i.2.2) * C (s i))
      = ∑ t3, zeta s3 (x.2 t3) * v2 x.1 t3 := by
    intro x
    simp only [v2, v1, mul_sum, Fintype.sum_prod_type]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun t2 _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun t3 _ => sum_congr rfl fun t1 _ => by ring
  simp only [e]
  convert l3

/-- centred size mod p (any modulus, prime or not) -/
noncomputable def centred (p : ℕ) : Size (ZMod p) where
  N x := (x.valMinAbs.natAbs : ℝ)
  zero := by simp
  neg x := by rw [ZMod.natAbs_valMinAbs_neg]
  add x y := by
    have h := (ZMod.natAbs_valMinAbs_add_le x y).trans (Int.natAbs_add_le _ _)
    exact_mod_cast h

/-- the values sum_t 4^t δ_t of L digits δ_t in {-1, 0, 1, 2} -/
def digits (F : Type*) [CommRing F] (L : ℕ) : Set F :=
  {x | ∃ δ : Fin L → ℤ, (∀ t, -1 ≤ δ t ∧ δ t ≤ 2) ∧ x = ((∑ t : Fin L, 4 ^ (t : ℕ) * δ t : ℤ) : F)}

lemma zero_mem_digits (L : ℕ) : (0 : F) ∈ digits F L := ⟨0, by simp, by simp⟩

/-- both ends of the window are values -/
example (L : ℕ) : ((∑ t : Fin L, 4 ^ (t : ℕ) * (-1) : ℤ) : F) ∈ digits F L ∧
    ((∑ t : Fin L, 4 ^ (t : ℕ) * 2 : ℤ) : F) ∈ digits F L :=
  ⟨⟨fun _ => -1, by simp, rfl⟩, ⟨fun _ => 2, by simp, rfl⟩⟩

/-- they form a window of width 4^L -/
lemma digits_window (p L : ℕ) [NeZero p] : Window (centred p) (digits (ZMod p) L) (4 ^ L / 2) := by
  rintro _ ⟨δ, hδ, rfl⟩ _ ⟨δ', hδ', rfl⟩
  have g : ∀ L : ℕ, ∑ t : Fin L, (4:ℤ) ^ (t : ℕ) * 3 = 4 ^ L - 1 := fun L => by
    induction L with
    | zero => simp
    | succ L ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih]; ring
  set n : ℤ := ∑ t : Fin L, 4 ^ (t : ℕ) * δ t - ∑ t : Fin L, 4 ^ (t : ℕ) * δ' t with hn
  have h1 : |n| ≤ 4 ^ L - 1 := by
    rw [hn, ← sum_sub_distrib, ← g]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    have := hδ t; have := hδ' t
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by omega, by omega⟩) (by positivity)
  have h2 : ((n : ZMod p)).valMinAbs.natAbs ≤ n.natAbs :=
    ZMod.natAbs_min_of_le_div_two p _ _ (by simp) (ZMod.natAbs_valMinAbs_le _)
  have h3 : n.natAbs ≤ 4 ^ L := by
    have : |n| ≤ 4 ^ L := by linarith
    rw [← Int.natCast_natAbs] at this; exact_mod_cast this
  rw [← Int.cast_sub, ← hn]
  show (((n : ZMod p)).valMinAbs.natAbs : ℝ) ≤ _
  have h4 : (((n : ZMod p)).valMinAbs.natAbs : ℝ) ≤ ((4 ^ L : ℕ) : ℝ) := Nat.cast_le.2 (h2.trans h3)
  rw [Nat.cast_pow, Nat.cast_ofNat] at h4
  linarith

open Classical in
/-- Lemma 4(b) as Theorem 6 uses it: D = 134, strides 1, 2, 6, outputs written in 22 digits, entry above 2^112 -/
theorem strided_instance (p : ℕ) [NeZero p] {I1 I2 I3 : Type*} [Fintype I1] [Fintype I2] [Fintype I3]
    [DecidableEq I1] [DecidableEq I2] [DecidableEq I3]
    (s : I1 × I2 × I3 → ZMod p) (hbig : ∃ i, 2 ^ 112 < (s i).valMinAbs.natAbs) :
    #{x : ((I1 → Fin 134 → Bool) × (I2 → Fin 134 → Bool)) × (I3 → Fin 134 → Bool) |
        Passes (digits (ZMod p) 22)
          (∑ i, zeta 1 (x.1.1 i.1) * zeta 2 (x.1.2 i.2.1) * zeta 6 (x.2 i.2.2) * C (s i))}
      * 2 ^ 134 ≤ 3 * Fintype.card
        (((I1 → Fin 134 → Bool) × (I2 → Fin 134 → Bool)) × (I3 → Fin 134 → Bool)) := by
  refine coin_count_strided (centred p) 134 1 2 6 1 34 34 (by norm_num) (by norm_num) (by norm_num) s
    (digits_window p 22) ?_
  obtain ⟨i, hi⟩ := hbig
  refine ⟨i, lt_of_eq_of_lt (b := 2 ^ 112) (by norm_num) ?_⟩
  show (2:ℝ) ^ 112 < ((s i).valMinAbs.natAbs : ℝ)
  exact_mod_cast hi

open Classical in
/-- two levels, on polynomials of degree below m: Pr ≤ 2/2^D -/
theorem coin_count_two (S : Size F) {I1 I2 : Type*} [Fintype I1] [Fintype I2] [DecidableEq I1] [DecidableEq I2]
    (D s1 s2 m h1 h2 : ℕ) (H1 : m ≤ 2 * h1 * s1) (H2 : m + (D - 1) * s1 ≤ 2 * h2 * s2)
    (u : I1 → I2 → F[X]) (hu : ∀ a b, DegLt (u a b) m) {J : Set F} {Y : ℝ} (hJ : Window S J Y)
    (hbig : ∃ a b, ¬ Small S (u a b) (2 ^ (h1 + h2) * Y)) :
    #{x : (I1 → Fin D → Bool) × (I2 → Fin D → Bool) |
        Passes J (∑ a, ∑ b, zeta s1 (x.1 a) * zeta s2 (x.2 b) * u a b)} * 2 ^ D
      ≤ 2 * Fintype.card ((I1 → Fin D → Bool) × (I2 → Fin D → Bool)) := by
  obtain ⟨a0, b0, h0⟩ := hbig
  let w (c : I1 → Fin D → Bool) (b : I2) : F[X] := ∑ a, zeta s1 (c a) * u a b
  have l1 := coin_count_single S D s1 m h1 H1 (fun a => u a b0) a0 (hu _ _)
    (window_ball S (2 ^ h2 * Y)) (by rwa [← mul_assoc, ← pow_add])
  have l2 := chain (fun c => Small S (w c b0) (2 ^ h2 * Y))
    (fun x : _ × (I2 → Fin D → Bool) => Passes J (∑ b, zeta s2 (x.2 b) * w x.1 b)) (2 ^ D) 1
    (by rw [one_mul]; convert l1 using 3; rfl)
    (fun c hc => by
      convert coin_count_single S D s2 _ h2 H2 (w c) b0 (degLt_sum _ _ _ _ fun a => hu a b0) hJ hc)
  have e : ∀ x : (I1 → Fin D → Bool) × (I2 → Fin D → Bool),
      ∑ a, ∑ b, zeta s1 (x.1 a) * zeta s2 (x.2 b) * u a b = ∑ b, zeta s2 (x.2 b) * w x.1 b := fun x => by
    simp only [w, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [e]
  convert l2

open Classical in
/-- the test of the closed merge: D = 136, strides 4 and 9, a grid of polynomials of degree below 256 -/
theorem two_level_instance (p : ℕ) {I1 I2 : Type*} [Fintype I1] [Fintype I2] [DecidableEq I1] [DecidableEq I2]
    (u : I1 → I2 → (ZMod p)[X]) (hu : ∀ a b, DegLt (u a b) 256) (Y : ℝ)
    (hbig : ∃ a b, ¬ Small (centred p) (u a b) (2 ^ 77 * Y)) :
    #{x : (I1 → Fin 136 → Bool) × (I2 → Fin 136 → Bool) |
        Passes {v | (centred p).N v ≤ Y} (∑ a, ∑ b, zeta 4 (x.1 a) * zeta 9 (x.2 b) * u a b)} * 2 ^ 136
      ≤ 2 * Fintype.card ((I1 → Fin 136 → Bool) × (I2 → Fin 136 → Bool)) :=
  coin_count_two (centred p) 136 4 9 256 32 45 (by norm_num) (by norm_num) u hu (window_ball _ Y) hbig

/-- The bound 2^-D cannot be lowered: whatever the one polynomial is, the zero test polynomial passes. -/
theorem zero_coins_pass {J : Set F} (h0 : 0 ∈ J) (D sg : ℕ) (u : F[X]) :
    Passes J (zeta sg (fun _ : Fin D => false) * u) := fun k => by simpa [zeta] using h0

/-- Norm lift: entries ≤ B, |I|·B² < p, 0 ≤ nu < p: the squared-norm claim mod p holds over Z. -/
theorem norm_lifts (p : ℕ) [NeZero p] {I : Type*} [Fintype I] (s : I → ZMod p) (B nu : ℕ)
    (hB : ∀ i, (s i).valMinAbs.natAbs ≤ B) (hp : Fintype.card I * B ^ 2 < p) (hnu : nu < p)
    (h : ∑ i, s i ^ 2 = (nu : ZMod p)) : ∑ i, (s i).valMinAbs.natAbs ^ 2 = nu := by
  have h1 : ∑ i, (s i).valMinAbs.natAbs ^ 2 ≤ Fintype.card I * B ^ 2 := by
    have := sum_le_card_nsmul univ (fun i => (s i).valMinAbs.natAbs ^ 2) (B ^ 2)
      (fun i _ => Nat.pow_le_pow_left (hB i) 2)
    simpa using this
  have h2 : ((∑ i, (s i).valMinAbs.natAbs ^ 2 : ℕ) : ZMod p) = nu := by
    rw [← h, Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq, Int.cast_pow, ZMod.coe_valMinAbs]
  rw [ZMod.natCast_eq_natCast_iff'] at h2
  rwa [Nat.mod_eq_of_lt (h1.trans_lt hp), Nat.mod_eq_of_lt hnu] at h2

example : 2 ^ 17 * (2 ^ 112) ^ 2 = 2 ^ 241 := by norm_num
example : ((1 + 1 - 1) / 1 + 1) / 2 = 1 ∧ ((134 + 2 - 1) / 2 + 1) / 2 = 34 ∧
    ((400 + 6 - 1) / 6 + 1) / 2 = 34 ∧ 1 + 133 * 1 = 134 ∧ 134 + 133 * 2 = 400 ∧
    400 + 133 * 6 = 1198 := by norm_num
end StridedShortness
#print axioms StridedShortness.norm_lifts
#print axioms StridedShortness.two_values
#print axioms StridedShortness.coin_count_single
#print axioms StridedShortness.ceil_half_h_covers
#print axioms StridedShortness.coin_count_strided
#print axioms StridedShortness.strided_instance
#print axioms StridedShortness.two_level_instance
