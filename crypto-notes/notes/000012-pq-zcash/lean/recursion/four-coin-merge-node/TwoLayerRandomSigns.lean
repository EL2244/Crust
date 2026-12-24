import Mathlib
import SignedCountLemma
open Polynomial Finset
namespace ShortnessTest
variable {Z : Type*} [AddCommGroup Z]

namespace TwoLayer
variable (S : Size Z)

lemma N_zero_nonneg : 0 ≤ S.N 0 := by have := S.add 0 0; simp at this; linarith

lemma N_sub (x y : Z) : S.N (x - y) ≤ S.N x + S.N y := by
  have := S.add x (-y); rw [S.neg] at this; simpa [sub_eq_add_neg] using this

lemma N_unit (c : ℤ) (hc : c = 1 ∨ c = -1) (x : Z) : S.N (c • x) = S.N x := by
  rcases hc with rfl | rfl <;> simp [S.neg]

lemma N_sub_sum (T : Finset ℕ) (x : Z) (f : ℕ → Z) :
    S.N (x - ∑ l ∈ T, f l) ≤ S.N x + ∑ l ∈ T, S.N (f l) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have h := N_sub S (x - ∑ l ∈ T, f l) (f a)
    have e : x - (f a + ∑ l ∈ T, f l) = x - ∑ l ∈ T, f l - f a := by abel
    rw [e]; linarith

lemma coeff_sub (x y : PolynomialModule ℤ Z) (i : ℕ) :
    (x - y).coeff i = x.coeff i - y.coeff i := by
  have : (x - y).coeff = x.coeff - y.coeff :=
    map_sub (PolynomialModule.coeffAddEquiv (R := ℤ) (M := Z)) x y
  rw [this]; rfl

lemma Le_sub {x y : PolynomialModule ℤ Z} {a b : ℝ} (hx : Le S x a) (hy : Le S y b) :
    Le S (x - y) (a + b) := fun i => by
  rw [coeff_sub]; linarith [N_sub S (x.coeff i) (y.coeff i), hx i, hy i]

lemma zero_le {x : PolynomialModule ℤ Z} {E : ℝ} (hx : Le S x E) : S.N 0 ≤ E := by
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset x.coeff.support
  have := hx i
  rwa [Finsupp.notMem_support_iff.mp hi] at this

lemma key {δ : ℤ[X]} (hδ : Tern δ) {w : PolynomialModule ℤ Z} {E : ℝ} (h : Le S (δ • w) E)
    (n j : ℕ) (hj : j ≤ n) (hc : δ.coeff (n - j) ≠ 0) (T : Finset ℕ) (B : ℕ → ℝ)
    (hB : ∀ l ∈ T, S.N (w.coeff l) ≤ B l ∧ E ≤ B l)
    (hz : ∀ l ≤ n, l ≠ j → l ∉ T → δ.coeff (n - l) • w.coeff l = 0) :
    S.N (w.coeff j) ≤ E + ∑ l ∈ T, B l := by
  classical
  have h0 := zero_le S h
  have h00 := N_zero_nonneg S
  have e1 : (δ • w).coeff n = ∑ l ∈ range (n + 1), δ.coeff (n - l) • w.coeff l := by
    rw [PolynomialModule.smul_apply, ← Finset.Nat.sum_antidiagonal_swap,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rfl
  have hjm : j ∈ range (n + 1) := mem_range.mpr (by omega)
  rw [← add_sum_erase _ _ hjm] at e1
  set U := ((range (n + 1)).erase j).filter (· ∈ T) with hU
  have e2 : ∑ l ∈ (range (n + 1)).erase j, δ.coeff (n - l) • w.coeff l
      = ∑ l ∈ U, δ.coeff (n - l) • w.coeff l := by
    rw [hU, sum_filter_of_ne]
    intro l hl hne
    by_contra hT
    simp only [mem_erase, mem_range] at hl
    exact hne (hz l (by omega) hl.1 hT)
  have e3 : δ.coeff (n - j) • w.coeff j
      = (δ • w).coeff n - ∑ l ∈ U, δ.coeff (n - l) • w.coeff l := by
    rw [e1, e2]; abel
  have hu : δ.coeff (n - j) = 1 ∨ δ.coeff (n - j) = -1 := by
    rcases hδ.2 (n - j) with h | h | h <;> simp_all
  rw [← N_unit S _ hu, e3]
  have a1 := N_sub_sum S U ((δ • w).coeff n) (fun l => δ.coeff (n - l) • w.coeff l)
  have hUT : U ⊆ T := fun l hl => (mem_filter.mp hl).2
  have a2 : ∑ l ∈ U, S.N (δ.coeff (n - l) • w.coeff l) ≤ ∑ l ∈ U, B l := by
    apply sum_le_sum
    intro l hl
    obtain ⟨b1, b2⟩ := hB l (hUT hl)
    rcases hδ.2 (n - l) with h | h | h <;> rw [h]
    · simpa [S.neg] using b1
    · simp; linarith
    · simpa using b1
  have a3 : ∑ l ∈ U, B l ≤ ∑ l ∈ T, B l :=
    sum_le_sum_of_subset_of_nonneg hUT (fun l hl _ => by linarith [(hB l hl).2])
  linarith [h n]

lemma geom (E : ℝ) (j : ℕ) : E + ∑ l ∈ range j, 2 ^ l * E = 2 ^ j * E := by
  induction j with
  | zero => simp
  | succ j ih => rw [sum_range_succ, pow_succ]; linarith

lemma E_le {E : ℝ} (hE : 0 ≤ E) (l : ℕ) : E ≤ 2 ^ l * E :=
  le_mul_of_one_le_left hE (one_le_pow₀ (by norm_num))

/-- m = 1, low end. -/
lemma fact_low {δ : ℤ[X]} (hδ : Tern δ) {w : PolynomialModule ℤ Z} {E : ℝ}
    (h : Le S (δ • w) E) (j : ℕ) : S.N (w.coeff j) ≤ 2 ^ j * E := by
  have hE : 0 ≤ E := (N_zero_nonneg S).trans (zero_le S h)
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rw [← geom]
    apply key S hδ h (δ.natTrailingDegree + j) j (by omega)
    · simpa using coeff_natTrailingDegree_ne_zero.mpr hδ.1
    · intro l hl; exact ⟨ih l (mem_range.mp hl), E_le hE l⟩
    · intro l h1 h2 h3
      rw [coeff_eq_zero_of_lt_natTrailingDegree (by simp at h3; omega), zero_smul]

/-- m = 1, high end. -/
lemma fact_high {δ : ℤ[X]} (hδ : Tern δ) {w : PolynomialModule ℤ Z} {E : ℝ}
    (h : Le S (δ • w) E) (D : ℕ) (hw : ∀ l, D ≤ l → w.coeff l = 0) (j : ℕ) (hj : j < D) :
    S.N (w.coeff (D - 1 - j)) ≤ 2 ^ j * E := by
  have hE : 0 ≤ E := (N_zero_nonneg S).trans (zero_le S h)
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have hs : ∑ l ∈ (range j).image (fun i => D - 1 - i), (2:ℝ) ^ (D - 1 - l) * E
        = ∑ l ∈ range j, 2 ^ l * E := by
      rw [sum_image]
      · apply sum_congr rfl
        intro i hi
        have := mem_range.mp hi
        rw [show D - 1 - (D - 1 - i) = i by omega]
      · intro a ha b hb hab
        simp only [coe_range, Set.mem_Iio] at ha hb
        simp only at hab
        omega
    rw [← geom, ← hs]
    apply key S hδ h (δ.natDegree + (D - 1 - j)) (D - 1 - j) (by omega)
    · simpa using hδ.1
    · intro l hl
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hl
      have := mem_range.mp hi
      rw [show D - 1 - (D - 1 - i) = i by omega]
      exact ⟨ih i this (by omega), E_le hE i⟩
    · intro l h1 h2 h3
      by_cases hl : D ≤ l
      · rw [hw l hl, smul_zero]
      · have : l < D - 1 - j := by
          by_contra hh
          exact h3 (mem_image.mpr ⟨D - 1 - l, mem_range.mpr (by omega), by omega⟩)
        rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_smul]

lemma lead {δ : ℤ[X]} (hδ : Tern δ) : δ.leadingCoeff = 1 ∨ δ.leadingCoeff = -1 := by
  have h1 : δ.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hδ.1
  rcases hδ.2 δ.natDegree with h | h | h
  · right; exact h
  · exact absurd h h1
  · left; exact h

/-- constant polynomial with value s -/
noncomputable def cst (s : Z) : PolynomialModule ℤ Z := PolynomialModule.single ℤ 0 s

lemma smul_cst (p : ℤ[X]) (s : Z) (n : ℕ) : (p • cst s).coeff n = p.coeff n • s := by
  simp [cst, PolynomialModule.smul_single_apply]

/-- m = 2, constant w. -/
lemma fact_two {δ δ' : ℤ[X]} (hδ : Tern δ) (hδ' : Tern δ') {s : Z} {E : ℝ}
    (h : Le S ((δ * δ') • cst s) E) : S.N s ≤ E := by
  have := h (δ * δ').natDegree
  rw [smul_cst, coeff_natDegree, leadingCoeff_mul] at this
  rwa [N_unit] at this
  rcases lead hδ with a | a <;> rcases lead hδ' with b | b <;> simp [a, b]

/-- signed polynomial with coefficient vector x -/
noncomputable def P {D : ℕ} (sg : Fin D → ℤˣ) (x : Fin D → ℤ) : ℤ[X] :=
  ∑ t : Fin D, monomial (t : ℕ) ((sg t : ℤ) * x t)

def bit {D : ℕ} (b : Fin D → Bool) (t : Fin D) : ℤ := if b t then 1 else 0

lemma P_coeff {D : ℕ} (sg : Fin D → ℤˣ) (x : Fin D → ℤ) (t : Fin D) :
    (P sg x).coeff t = sg t * x t := by
  simp only [P, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single t]
  · simp
  · intro b _ hb; rw [if_neg]; exact fun h => hb (Fin.ext h)
  · simp

lemma P_coeff_ge {D : ℕ} (sg : Fin D → ℤˣ) (x : Fin D → ℤ) (n : ℕ) (hn : D ≤ n) :
    (P sg x).coeff n = 0 := by
  simp only [P, finsetSum_coeff, coeff_monomial]
  apply sum_eq_zero
  intro t _
  rw [if_neg]; have := t.2; omega

lemma P_sub {D : ℕ} (sg : Fin D → ℤˣ) (x y : Fin D → ℤ) : P sg x - P sg y = P sg (x - y) := by
  simp only [P, ← sum_sub_distrib, ← map_sub, Pi.sub_apply, mul_sub]

lemma bit_sub_ne {D : ℕ} {b b' : Fin D → Bool} {t : Fin D} (h : b t ≠ b' t) :
    bit b t - bit b' t = 1 ∨ bit b t - bit b' t = -1 := by
  unfold bit; cases hb : b t <;> cases hb' : b' t <;> simp_all

lemma bit_sub_eq {D : ℕ} {b b' : Fin D → Bool} {t : Fin D} (h : b t = b' t) :
    bit b t - bit b' t = 0 := by
  unfold bit; simp [h]

lemma bit_inj {D : ℕ} {b b' : Fin D → Bool} (h : bit b = bit b') : b = b' := by
  funext t
  by_contra hne
  have := bit_sub_ne hne
  rw [h] at this; simp at this

lemma unit_mul (u : ℤˣ) (c : ℤ) (hc : c = 1 ∨ c = -1) : (u : ℤ) * c = 1 ∨ (u : ℤ) * c = -1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases hc with rfl | rfl <;> simp

lemma tern_diff {D : ℕ} (sg : Fin D → ℤˣ) {b b' : Fin D → Bool} (h : b ≠ b') :
    Tern (P sg (bit b - bit b')) := by
  constructor
  · obtain ⟨t, ht⟩ := Function.ne_iff.mp h
    intro h0
    have := P_coeff sg (bit b - bit b') t
    rw [h0, coeff_zero, Pi.sub_apply] at this
    rcases unit_mul (sg t) _ (bit_sub_ne ht) with a | a <;> omega
  · intro i
    by_cases hi : i < D
    · have := P_coeff sg (bit b - bit b') ⟨i, hi⟩
      simp only [Pi.sub_apply] at this
      rw [this]
      by_cases hb : b ⟨i, hi⟩ = b' ⟨i, hi⟩
      · simp [bit_sub_eq hb]
      · rcases unit_mul (sg ⟨i, hi⟩) _ (bit_sub_ne hb) with a | a <;> simp [a]
    · simp [P_coeff_ge sg _ i (by omega)]

/-- y = s a b + a u + b v + h -/
noncomputable def yy (s : Z) (u v h : PolynomialModule ℤ Z) (a b : ℤ[X]) :
    PolynomialModule ℤ Z := (a * b) • cst s + a • u + b • v + h

lemma yy_a (s : Z) (u v h : PolynomialModule ℤ Z) (a a' b : ℤ[X]) :
    yy s u v h a b - yy s u v h a' b = (a - a') • (b • cst s + u) := by
  simp only [yy, smul_add, sub_smul, mul_smul]; abel

lemma yy_ab (s : Z) (u v h : PolynomialModule ℤ Z) (a a' b b0 b' b0' d : ℤ[X])
    (h1 : b - b0 = d) (h2 : b' - b0' = d) :
    (yy s u v h a b - yy s u v h a b0) - (yy s u v h a' b' - yy s u v h a' b0')
      = ((a - a') * d) • cst s := by
  have e1 : b = b0 + d := by rw [← h1]; ring
  have e2 : b' = b0' + d := by rw [← h2]; ring
  subst e1 e2
  simp only [yy, add_smul, sub_smul, mul_smul, mul_add]; abel

lemma ends {D1 D2 g : ℕ} (sg1 : Fin D1 → ℤˣ) (sg2 : Fin D2 → ℤˣ) (s : Z)
    (u v h : PolynomialModule ℤ Z) (hu : ∀ l, D2 ≤ l → u.coeff l = 0) {η : ℝ}
    {a a' : Fin D1 → Bool} (haa : a ≠ a') {b : Fin D2 → Bool}
    (h1 : Le S (yy s u v h (P sg1 (bit a)) (P sg2 (bit b))) η)
    (h2 : Le S (yy s u v h (P sg1 (bit a')) (P sg2 (bit b))) η)
    (t : Fin D2) (ht : (t : ℕ) < g ∨ D2 - g ≤ t) :
    S.N ((sg2 t * bit b t) • s + u.coeff t) ≤ 2 ^ g * η := by
  have hη : 0 ≤ η := (N_zero_nonneg S).trans (zero_le S h1)
  have h3 := Le_sub S h1 h2
  rw [yy_a, P_sub] at h3
  have hT := tern_diff sg1 haa
  have hc : (P sg2 (bit b) • cst s + u).coeff t = (sg2 t * bit b t) • s + u.coeff t := by
    rw [PolynomialModule.coeff_add, Finsupp.add_apply, smul_cst, P_coeff]
  have mono : ∀ j, j < g → (2:ℝ) ^ j * (η + η) ≤ 2 ^ g * η := by
    intro j hj
    have : (2:ℝ) ^ (j + 1) ≤ 2 ^ g := pow_le_pow_right₀ (by norm_num) hj
    rw [pow_succ] at this
    nlinarith
  rw [← hc]
  rcases ht with ht | ht
  · exact (fact_low S hT h3 t).trans (mono _ ht)
  · have t2 := t.2
    have := fact_high S hT h3 D2 (by
      intro l hl
      rw [PolynomialModule.coeff_add, Finsupp.add_apply, smul_cst, P_coeff_ge _ _ _ hl, hu l hl]
      simp) (D2 - 1 - t) (by omega)
    rw [show D2 - 1 - (D2 - 1 - t) = t by omega] at this
    exact this.trans (mono _ (by omega))

/-- ternary vectors vanishing on the g lowest and g highest positions -/
def Mid (D g : ℕ) : Finset (Fin D → ℤ) :=
  Fintype.piFinset fun t : Fin D => if (t : ℕ) < g ∨ D - g ≤ t then {0} else {-1, 0, 1}

lemma card_Mid (D g : ℕ) : (Mid D g).card = 3 ^ (D - 2 * g) := by
  rw [Mid, Fintype.card_piFinset]
  have : ∀ t : Fin D, (if (t : ℕ) < g ∨ D - g ≤ t then ({0} : Finset ℤ) else {-1, 0, 1}).card
      = if ¬ ((t : ℕ) < g ∨ D - g ≤ t) then 3 else 1 := by
    intro t; split_ifs <;> simp_all
  simp only [this]
  rw [Fin.prod_univ_eq_prod_range (fun t => if ¬ (t < g ∨ D - g ≤ t) then 3 else 1) D,
    ← prod_filter, prod_const]
  congr 1
  have : (range D).filter (fun t => ¬ (t < g ∨ D - g ≤ t)) = Ico g (D - g) := by
    ext t; simp; omega
  rw [this, Nat.card_Ico]; omega

open Classical in
/-- Core counting form. -/
theorem core {D1 D2 g : ℕ} (hg : 1 ≤ g) (sg1 : Fin D1 → ℤˣ) (sg2 : Fin D2 → ℤˣ) (s : Z)
    (u v h : PolynomialModule ℤ Z) (hu : ∀ l, D2 ≤ l → u.coeff l = 0) {η : ℝ}
    (hs : 2 ^ (g + 1) * η < S.N s) :
    (univ.filter fun p : (Fin D1 → Bool) × (Fin D2 → Bool) =>
      Le S (yy s u v h (P sg1 (bit p.1)) (P sg2 (bit p.2))) η).card
      ≤ 2 ^ D2 + 2 ^ D1 + (3 ^ (D2 - 2 * g) - 1) / 2 := by
  set pass : (Fin D1 → Bool) → (Fin D2 → Bool) → Prop := fun a b =>
    Le S (yy s u v h (P sg1 (bit a)) (P sg2 (bit b))) η with hpass
  let two : (Fin D2 → Bool) → Prop := fun b => ∃ a a', a ≠ a' ∧ pass a b ∧ pass a' b
  let b0 : (Fin D1 → Bool) → (Fin D2 → Bool) := fun a =>
    if hh : ∃ b, pass a b ∧ two b then hh.choose else default
  have hb0 : ∀ a b, pass a b → two b → pass a (b0 a) ∧ two (b0 a) := by
    intro a b h1 h2
    have hh : ∃ b, pass a b ∧ two b := ⟨b, h1, h2⟩
    simp only [b0, dite_eq_left hh]
    exact hh.choose_spec
  let A1 := univ.filter fun p : (Fin D1 → Bool) × (Fin D2 → Bool) => pass p.1 p.2 ∧ ¬ two p.2
  let A2 := univ.filter fun p : (Fin D1 → Bool) × (Fin D2 → Bool) => p.2 = b0 p.1
  let A3 := univ.filter fun p : (Fin D1 → Bool) × (Fin D2 → Bool) =>
    pass p.1 p.2 ∧ two p.2 ∧ p.2 ≠ b0 p.1
  have c1 : A1.card ≤ 2 ^ D2 := by
    have : A1.card ≤ (univ : Finset (Fin D2 → Bool)).card := by
      apply card_le_card_of_injOn Prod.snd (fun _ _ => by simp)
      intro p hp q hq hpq
      simp only [A1, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
      by_contra hne
      have hne1 : p.1 ≠ q.1 := fun e => hne (Prod.ext e hpq)
      exact hp.2 ⟨p.1, q.1, hne1, hp.1, hpq ▸ hq.1⟩
    simpa using this
  have c2 : A2.card ≤ 2 ^ D1 := by
    have : A2.card ≤ (univ : Finset (Fin D1 → Bool)).card := by
      apply card_le_card_of_injOn Prod.fst (fun _ _ => by simp)
      intro p hp q hq hpq
      simp only [A2, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
      exact Prod.ext hpq (by rw [hp, hq, hpq])
    simpa using this
  have agree : ∀ b b', two b → two b' → ∀ t : Fin D2, ((t : ℕ) < g ∨ D2 - g ≤ t) →
      b t = b' t := by
    rintro b b' ⟨a, a', n1, q1, q2⟩ ⟨c, c', n2, r1, r2⟩ t ht
    by_contra hne
    have e1 := ends S sg1 sg2 s u v h hu n1 q1 q2 t ht
    have e2 := ends S sg1 sg2 s u v h hu n2 r1 r2 t ht
    have e3 := N_sub S ((sg2 t * bit b t) • s + u.coeff t) ((sg2 t * bit b' t) • s + u.coeff t)
    have e4 : ((sg2 t * bit b t) • s + u.coeff t) - ((sg2 t * bit b' t) • s + u.coeff t)
        = (sg2 t * (bit b t - bit b' t)) • s := by
      rw [mul_sub, sub_smul]; abel
    rw [e4, N_unit S _ (unit_mul _ _ (bit_sub_ne hne))] at e3
    rw [pow_succ] at hs
    linarith
  have mem : ∀ b b', two b → two b' → b ≠ b' → bit b - bit b' ∈ (Mid D2 g).erase 0 := by
    intro b b' q2 r2 hne
    refine mem_erase.2 ⟨fun e => hne (bit_inj (sub_eq_zero.1 e)), ?_⟩
    simp only [Mid, Fintype.mem_piFinset, Pi.sub_apply]
    intro t
    split_ifs with ht
    · simp [bit_sub_eq (agree _ _ q2 r2 t ht)]
    · by_cases hb : b t = b' t
      · simp [bit_sub_eq hb]
      · rcases bit_sub_ne hb with a | a <;> simp [a]
  have one : ∀ a a' b c b' c', pass a b → pass a c → pass a' b' → pass a' c' → b ≠ c →
      bit b - bit c = bit b' - bit c' → a = a' := by
    intro a a' b c b' c' q1 q2 r1 r2 hbc hpq
    by_contra hne
    have k3 := Le_sub S (Le_sub S q1 q2) (Le_sub S r1 r2)
    rw [yy_ab s u v h _ _ _ _ _ _ (P sg2 (bit b - bit c)) (P_sub _ _ _)
      (by rw [P_sub, hpq]), P_sub] at k3
    have k4 := fact_two S (tern_diff sg1 hne) (tern_diff sg2 hbc) k3
    have hη : 0 ≤ η := (N_zero_nonneg S).trans (zero_le S q1)
    have : (2:ℝ) ^ 2 ≤ 2 ^ (g + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  have opp : ∀ b b' c : Fin D2 → Bool, bit b - bit c = bit c - bit b' → b = c := by
    intro b b' c e
    funext t
    have := congrFun e t
    simp only [Pi.sub_apply, bit] at this
    revert this
    cases b t <;> cases b' t <;> cases c t <;> simp
  have c3' : (A3 ×ˢ (univ : Finset Bool)).card ≤ ((Mid D2 g).erase 0).card := by
    apply card_le_card_of_injOn (fun x => if x.2 then bit x.1.2 - bit (b0 x.1.1)
      else bit (b0 x.1.1) - bit x.1.2)
    · rintro ⟨p, e⟩ hx
      have hp := (mem_filter.1 (mem_product.1 (mem_coe.1 hx)).1).2
      obtain ⟨q1, q2, q3⟩ := hp
      cases e
      · exact mem_coe.2 (mem _ _ (hb0 _ _ q1 q2).2 q2 q3.symm)
      · exact mem_coe.2 (mem _ _ q2 (hb0 _ _ q1 q2).2 q3)
    · rintro ⟨⟨a, b⟩, e⟩ hx ⟨⟨a', b'⟩, e'⟩ hy hpq
      obtain ⟨q1, q2, q3⟩ := (mem_filter.1 (mem_product.1 (mem_coe.1 hx)).1).2
      obtain ⟨r1, r2, r3⟩ := (mem_filter.1 (mem_product.1 (mem_coe.1 hy)).1).2
      have q4 := (hb0 _ _ q1 q2).1
      have r4 := (hb0 _ _ r1 r2).1
      simp only at q1 q2 q3 r1 r2 r3 q4 r4
      cases e <;> cases e' <;> simp only [if_true, Bool.false_eq_true, if_false] at hpq
      · obtain rfl := one _ _ _ _ _ _ q4 q1 r4 r1 q3.symm hpq
        rw [bit_inj (sub_right_injective hpq)]
      · obtain rfl := one _ _ _ _ _ _ q4 q1 r1 r4 q3.symm hpq
        exact absurd (opp _ _ _ hpq.symm) r3
      · obtain rfl := one _ _ _ _ _ _ q1 q4 r4 r1 q3 hpq
        exact absurd (opp _ _ _ hpq) q3
      · obtain rfl := one _ _ _ _ _ _ q1 q4 r1 r4 q3 hpq
        rw [bit_inj (sub_left_injective hpq)]
  have h0 : (0 : Fin D2 → ℤ) ∈ Mid D2 g := by
    simp only [Mid, Fintype.mem_piFinset]
    intro t; split_ifs <;> simp
  rw [card_product, card_erase_of_mem h0, card_Mid] at c3'
  simp only [card_univ, Fintype.card_bool] at c3'
  have c3 : A3.card ≤ (3 ^ (D2 - 2 * g) - 1) / 2 := by omega
  have hsub : (univ.filter fun p : (Fin D1 → Bool) × (Fin D2 → Bool) => pass p.1 p.2)
      ⊆ A1 ∪ A2 ∪ A3 := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    simp only [A1, A2, A3, mem_union, mem_filter, mem_univ, true_and]
    by_cases h2 : two p.2
    · by_cases h3 : p.2 = b0 p.1
      · exact Or.inl (Or.inr h3)
      · exact Or.inr ⟨hp, h2, h3⟩
    · exact Or.inl (Or.inl ⟨hp, h2⟩)
  have := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le A1 A2) _))
  exact this.trans (by omega)

/-- the coin: eps * sum_t sg_t bit_t T^t -/
noncomputable def coin {D : ℕ} (eps : ℤˣ) (sg : Fin D → ℤˣ) (b : Fin D → Bool) : ℤ[X] :=
  C (eps : ℤ) * ∑ t : Fin D, C ((sg t : ℤ) * bit b t) * X ^ (t : ℕ)

lemma coin_eq {D : ℕ} (eps : ℤˣ) (sg : Fin D → ℤˣ) (b : Fin D → Bool) :
    coin eps sg b = P (fun t => eps * sg t) (bit b) := by
  simp only [coin, P, mul_sum, C_mul_X_pow_eq_monomial, C_mul_monomial, Units.val_mul, mul_assoc]

open Classical in
lemma avg {Ω W R : Type*} [Fintype Ω] [Fintype W] [Fintype R] (e : W × R ≃ Ω) (Q : Ω → Prop)
    (c : ℕ) (h : ∀ r, (univ.filter fun w => Q (e (w, r))).card ≤ c) :
    (univ.filter Q).card * Fintype.card W ≤ c * Fintype.card Ω := by
  have h1 : (univ.filter Q).card = ∑ r, (univ.filter fun w => Q (e (w, r))).card := by
    simp only [card_filter]
    rw [← e.sum_comp, Fintype.sum_prod_type_right]
  have h2 : ∑ r, (univ.filter fun w => Q (e (w, r))).card ≤ c * Fintype.card R := by
    calc _ ≤ ∑ _r : R, c := sum_le_sum fun r _ => h r
      _ = _ := by simp [mul_comm]
  rw [← Fintype.card_congr e, Fintype.card_prod, h1]
  calc _ ≤ c * Fintype.card R * Fintype.card W := Nat.mul_le_mul_right _ h2
    _ = _ := by ring

lemma split {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (s : I → J → Z) (i0 : I) (j0 : J) (a a' : I → ℤ[X]) (b b' : J → ℤ[X])
    (ha : ∀ i, i ≠ i0 → a i = a' i) (hb : ∀ j, j ≠ j0 → b j = b' j) :
    ∑ i, ∑ j, (a i * b j) • cst (s i j)
      = yy (s i0 j0) (∑ j ∈ univ.erase j0, b' j • cst (s i0 j))
          (∑ i ∈ univ.erase i0, a' i • cst (s i j0))
          (∑ i ∈ univ.erase i0, ∑ j ∈ univ.erase j0, (a' i * b' j) • cst (s i j)) (a i0) (b j0) := by
  have e1 : ∀ i, ∑ j, (a i * b j) • cst (s i j) = (a i * b j0) • cst (s i j0)
      + ∑ j ∈ univ.erase j0, (a i * b' j) • cst (s i j) := by
    intro i
    rw [← add_sum_erase _ _ (mem_univ j0)]
    congr 1
    exact sum_congr rfl fun j hj => by rw [hb j (ne_of_mem_erase hj)]
  simp only [e1]
  rw [← add_sum_erase _ _ (mem_univ i0), sum_add_distrib, yy, smul_sum, smul_sum]
  simp only [← mul_smul]
  have e2 : ∑ i ∈ univ.erase i0, (a i * b j0) • cst (s i j0)
      = ∑ i ∈ univ.erase i0, (b j0 * a' i) • cst (s i j0) :=
    sum_congr rfl fun i hi => by rw [ha i (ne_of_mem_erase hi), mul_comm]
  have e3 : ∑ i ∈ univ.erase i0, ∑ j ∈ univ.erase j0, (a i * b' j) • cst (s i j)
      = ∑ i ∈ univ.erase i0, ∑ j ∈ univ.erase j0, (a' i * b' j) • cst (s i j) :=
    sum_congr rfl fun i hi => by rw [ha i (ne_of_mem_erase hi)]
  rw [e2, e3]; abel

open Classical in
/-- Two layers: mu = 2, m0 = 1, full tensor, uniform independent bits, arbitrary fixed signs. -/
theorem two_layer_pass {I J : Type*} [Fintype I] [Fintype J] {D1 D2 g : ℕ} (hg : 1 ≤ g)
    (s : I → J → Z) (i0 : I) (j0 : J)
    (eps1 : I → ℤˣ) (sg1 : I → Fin D1 → ℤˣ) (eps2 : J → ℤˣ) (sg2 : J → Fin D2 → ℤˣ)
    {η : ℝ} (hs : 2 ^ (g + 1) * η < S.N (s i0 j0)) :
    ((univ.filter fun ω : (I → Fin D1 → Bool) × (J → Fin D2 → Bool) =>
      Le S (∑ i, ∑ j, (coin (eps1 i) (sg1 i) (ω.1 i) * coin (eps2 j) (sg2 j) (ω.2 j))
        • cst (s i j)) η).card : ℝ)
      / Fintype.card ((I → Fin D1 → Bool) × (J → Fin D2 → Bool))
      ≤ 1 / 2 ^ D1 + 1 / 2 ^ D2 + (1 / 2) * 3 ^ (D2 - 2 * g) / 2 ^ (D1 + D2) := by
  let e : ((Fin D1 → Bool) × (Fin D2 → Bool)) ×
      (({i // i ≠ i0} → Fin D1 → Bool) × ({j // j ≠ j0} → Fin D2 → Bool))
      ≃ (I → Fin D1 → Bool) × (J → Fin D2 → Bool) :=
    (Equiv.prodProdProdComm _ _ _ _).trans
      (Equiv.prodCongr (Equiv.funSplitAt i0 _).symm (Equiv.funSplitAt j0 _).symm)
  have h := avg e (fun ω => Le S (∑ i, ∑ j, (coin (eps1 i) (sg1 i) (ω.1 i)
      * coin (eps2 j) (sg2 j) (ω.2 j)) • cst (s i j)) η) (2 ^ D2 + 2 ^ D1 + (3 ^ (D2 - 2 * g) - 1) / 2) (by
    intro r
    let ω0 := e (default, r)
    have := core S hg (fun t => eps1 i0 * sg1 i0 t) (fun t => eps2 j0 * sg2 j0 t) (s i0 j0)
      (∑ j ∈ univ.erase j0, coin (eps2 j) (sg2 j) (ω0.2 j) • cst (s i0 j))
      (∑ i ∈ univ.erase i0, coin (eps1 i) (sg1 i) (ω0.1 i) • cst (s i j0))
      (∑ i ∈ univ.erase i0, ∑ j ∈ univ.erase j0,
        (coin (eps1 i) (sg1 i) (ω0.1 i) * coin (eps2 j) (sg2 j) (ω0.2 j)) • cst (s i j))
      (by
        intro l hl
        rw [PolynomialModule.coeff_sum, Finsupp.finsetSum_apply]
        apply sum_eq_zero
        intro j _
        rw [smul_cst, coin_eq, P_coeff_ge _ _ _ hl, zero_smul]) hs
    refine le_trans (le_of_eq ?_) this
    congr 1
    apply filter_congr
    intro w _
    rw [split s i0 j0 (fun i => coin (eps1 i) (sg1 i) ((e (w, r)).1 i))
      (fun i => coin (eps1 i) (sg1 i) (ω0.1 i))
      (fun j => coin (eps2 j) (sg2 j) ((e (w, r)).2 j)) (fun j => coin (eps2 j) (sg2 j) (ω0.2 j))
      (by intro i hi; simp [e, ω0, Equiv.funSplitAt, Equiv.piSplitAt, hi])
      (by intro j hj; simp [e, ω0, Equiv.funSplitAt, Equiv.piSplitAt, hj])]
    have k1 : (e (w, r)).1 i0 = w.1 := by simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
    have k2 : (e (w, r)).2 j0 = w.2 := by simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
    simp only [k1, k2]
    rw [coin_eq (eps1 i0), coin_eq (eps2 j0)])
  have hW : Fintype.card ((Fin D1 → Bool) × (Fin D2 → Bool)) = 2 ^ D1 * 2 ^ D2 := by simp
  rw [hW] at h
  have hpos : (0:ℝ) < Fintype.card ((I → Fin D1 → Bool) × (J → Fin D2 → Bool)) := by
    exact_mod_cast Fintype.card_pos
  have hk : 2 * ((3 ^ (D2 - 2 * g) - 1) / 2) ≤ 3 ^ (D2 - 2 * g) :=
    (Nat.mul_div_le _ _).trans (Nat.sub_le _ _)
  generalize (3 ^ (D2 - 2 * g) - 1) / 2 = k at h hk
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  have hk' := (Nat.cast_le (α := ℝ)).mpr hk
  push_cast at h' hk'
  have e4 : (1:ℝ) / 2 ^ D1 + 1 / 2 ^ D2 + (1 / 2) * 3 ^ (D2 - 2 * g) / 2 ^ (D1 + D2)
      = (2 ^ D2 + 2 ^ D1 + (1 / 2) * 3 ^ (D2 - 2 * g)) / (2 ^ D1 * 2 ^ D2) := by
    rw [pow_add]; field_simp
  rw [e4, div_le_div_iff₀ hpos (by positivity)]
  refine le_trans (by convert h') (mul_le_mul_of_nonneg_right (by linarith) hpos.le)

end TwoLayer

open Classical in
/-- averaging: a finite law w on Om, an independent uniform coin -/
lemma avgLaw {Ω K : Type*} [Fintype Ω] [Fintype K] (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o)
    (h1 : ∑ o, w o = 1) (Q : Ω → K → Prop) (p : ℝ)
    (h : ∀ o, ((univ.filter fun c => Q o c).card : ℝ) / Fintype.card K ≤ p) :
    ∑ x : Ω × K, (if Q x.1 x.2 then w x.1 / Fintype.card K else 0) ≤ p := by
  rw [Fintype.sum_prod_type]
  calc _ ≤ ∑ o, w o * p := by
        refine sum_le_sum fun o _ => le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h o) (hw o))
        dsimp only
        rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
    _ = p := by rw [← sum_mul, h1, one_mul]

/-- all signs of all layers (L is used for its shape n_l, D_l only) -/
def Sg : List Layer → Type
  | [] => Unit
  | l :: L => ((Fin l.n → ℤˣ) × (Fin l.n → Fin l.D → ℤˣ)) × Sg L

/-- product of coins eps * sum sg_t bit_t T^t with the signs σ -/
noncomputable def wtS : ∀ L, Sg L → Coin L → Idx L → ℤ[X]
  | [], _, _, _ => 1
  | l :: L, σ, c, i => (C (σ.1.1 i.1 : ℤ) * ∑ t : Fin l.D,
      C ((σ.1.2 i.1 t : ℤ) * bit (c.1 i.1 t)) * X ^ (t : ℕ)) * wtS L σ.2 c.2 i.2

noncomputable def yS (L : List Layer) (σ : Sg L) (c : Coin L)
    (s : Idx L → PolynomialModule ℤ Z) : PolynomialModule ℤ Z := ∑ i, wtS L σ c i • s i

def re : ∀ L, Sg L → List Layer
  | [], _ => []
  | l :: L, σ => ⟨l.n, l.D, σ.1.1, σ.1.2⟩ :: re L σ.2
def eI : ∀ L σ, Idx L ≃ Idx (re L σ)
  | [], _ => Equiv.refl _
  | _ :: L, σ => Equiv.prodCongr (Equiv.refl _) (eI L σ.2)
def eC : ∀ L σ, Coin L ≃ Coin (re L σ)
  | [], _ => Equiv.refl _
  | _ :: L, σ => Equiv.prodCongr (Equiv.refl _) (eC L σ.2)
lemma re_len : ∀ L σ, (re L σ).length = L.length
  | [], _ => rfl
  | _ :: L, σ => by simp [re, re_len L σ.2]
lemma re_pr : ∀ L σ, pr (re L σ) = pr L
  | [], _ => rfl
  | _ :: L, σ => by simp only [re, pr, re_pr L σ.2]
lemma re_wt : ∀ L σ c i, wt (re L σ) (eC L σ c) (eI L σ i) = wtS L σ c i
  | [], _, _, _ => rfl
  | _ :: L, σ, c, i => by
    have := re_wt L σ.2 c.2 i.2
    unfold wtS
    rw [← this]; rfl

open Classical in
lemma test_pass_signs (S : Size Z) (L : List Layer) (σ : Sg L) (s : Idx L → PolynomialModule ℤ Z)
    (i : Idx L) (η : ℝ) (m0 : ℕ) (hdeg : ∀ k, m0 ≤ k → (s i).coeff k = 0) (k : ℕ)
    (hk : 2 ^ L.length * (c L.length ((m0 + 1) / 2 - 1) : ℝ) * η < S.N ((s i).coeff k)) :
    ((univ.filter fun b : Coin L => Le S (yS L σ b s) η).card : ℝ) / Fintype.card (Coin L)
      ≤ pr L := by
  have h := big_entry_pass S (re L σ) (fun j => s ((eI L σ).symm j)) (eI L σ i) m0
    (by simpa using hdeg) η ⟨k, by simpa [re_len] using hk⟩
  rw [re_pr, ← Fintype.card_congr (eC L σ)] at h
  refine le_trans (le_of_eq ?_) h
  congr 2
  refine card_equiv (eC L σ) fun b => ?_
  have : yv (re L σ) (eC L σ b) (fun j => s ((eI L σ).symm j)) = yS L σ b s := by
    unfold yv yS
    rw [← (eI L σ).sum_comp]
    simp only [re_wt, Equiv.symm_apply_apply]
  simp only [mem_filter, mem_univ, true_and, this]

open Classical in
/-- The bound of big_entry_pass with signs from any finite law independent of the bits; entries, the long entry
and its long coefficient may depend on the same outcome o (so on the signs). -/
theorem big_entry_pass_rand {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (h1 : ∑ o, w o = 1)
    (S : Size Z) (L : List Layer) (σ : Ω → Sg L) (s : Ω → Idx L → PolynomialModule ℤ Z)
    (η : ℝ) (m0 : ℕ)
    (hs : ∀ o, ∃ i k, (∀ k, m0 ≤ k → (s o i).coeff k = 0) ∧
      2 ^ L.length * (c L.length ((m0 + 1) / 2 - 1) : ℝ) * η < S.N ((s o i).coeff k)) :
    ∑ x : Ω × Coin L, (if Le S (yS L (σ x.1) x.2 (s x.1)) η
      then w x.1 / Fintype.card (Coin L) else 0) ≤ pr L :=
  avgLaw w hw h1 (fun o b => Le S (yS L (σ o) b (s o)) η) _ fun o => by
    obtain ⟨i, k, a, b⟩ := hs o
    exact test_pass_signs S L (σ o) (s o) i η m0 a k b

open Classical in
/-- The bound of two_layer_pass with signs from any finite law independent of the bits. -/
theorem two_layer_pass_rand {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (h1 : ∑ o, w o = 1)
    (S : Size Z) {I J : Type*} [Fintype I] [Fintype J] {D1 D2 g : ℕ} (hg : 1 ≤ g)
    (s : Ω → I → J → Z) (eps1 : Ω → I → ℤˣ) (sg1 : Ω → I → Fin D1 → ℤˣ) (eps2 : Ω → J → ℤˣ)
    (sg2 : Ω → J → Fin D2 → ℤˣ) {η : ℝ} (hs : ∀ o, ∃ i j, 2 ^ (g + 1) * η < S.N (s o i j)) :
    ∑ x : Ω × ((I → Fin D1 → Bool) × (J → Fin D2 → Bool)),
      (if Le S (∑ i, ∑ j, (TwoLayer.coin (eps1 x.1 i) (sg1 x.1 i) (x.2.1 i)
          * TwoLayer.coin (eps2 x.1 j) (sg2 x.1 j) (x.2.2 j)) • TwoLayer.cst (s x.1 i j)) η
        then w x.1 / Fintype.card ((I → Fin D1 → Bool) × (J → Fin D2 → Bool)) else 0)
      ≤ 1 / 2 ^ D1 + 1 / 2 ^ D2 + (1 / 2) * 3 ^ (D2 - 2 * g) / 2 ^ (D1 + D2) :=
  avgLaw w hw h1 (fun o (b : (I → Fin D1 → Bool) × (J → Fin D2 → Bool)) =>
    Le S (∑ i, ∑ j, (TwoLayer.coin (eps1 o i) (sg1 o i) (b.1 i)
      * TwoLayer.coin (eps2 o j) (sg2 o j) (b.2 j)) • TwoLayer.cst (s o i j)) η) _ fun o => by
    obtain ⟨i, j, h⟩ := hs o
    convert TwoLayer.two_layer_pass S hg (s o) i j (eps1 o) (sg1 o) (eps2 o) (sg2 o) h

set_option exponentiation.threshold 400 in
open Classical in
/-- centred Z_q^4, any q, D1 = D2 = 134, slack 2^26: 2.28 * 2^-134 = 2^-132.81 -/
theorem two_layer_pass_Zq (q : ℕ) {I J : Type*} [Fintype I] [Fintype J]
    (s : I → J → Fin 4 → ZMod q) (i0 : I) (j0 : J)
    (eps1 : I → ℤˣ) (sg1 : I → Fin 134 → ℤˣ) (eps2 : J → ℤˣ) (sg2 : J → Fin 134 → ℤˣ)
    {η : ℝ} (hs : 2 ^ 26 * η < cn (s i0 j0)) :
    ((univ.filter fun ω : (I → Fin 134 → Bool) × (J → Fin 134 → Bool) =>
      Le (centred q (Fin 4)) (∑ i, ∑ j, (TwoLayer.coin (eps1 i) (sg1 i) (ω.1 i)
        * TwoLayer.coin (eps2 j) (sg2 j) (ω.2 j)) • TwoLayer.cst (s i j)) η).card : ℝ)
      / Fintype.card ((I → Fin 134 → Bool) × (J → Fin 134 → Bool)) ≤ 228 / 100 / 2 ^ 134 :=
  (TwoLayer.two_layer_pass (g := 25) (centred q (Fin 4)) (by norm_num) s i0 j0 eps1 sg1 eps2 sg2 hs).trans
    (by norm_num)

/-! ## signs that read the bits break the bound of big_entry_pass: mu=1, n=3, D=1, Z_3, all entries 1, eta=0 -/
def L0 : List Layer := [⟨3, 1, 1, 1⟩]
def epsB (b : Fin 3 → Fin 1 → Bool) : Fin 3 → ℤˣ :=
  if b 0 0 && b 1 0 && b 2 0 then 1 else if b 0 0 then ![1, -1, -1] else ![1, 1, -1]
def sigB (b : Coin L0) : Sg L0 := ((epsB b.1, 1), ())
def good (b : Fin 3 → Fin 1 → Bool) : Prop :=
  ((∑ j, (epsB b j : ℤ) * bit (b j 0) : ℤ) : ZMod 3) = 0
instance : DecidablePred good := fun b => by unfold good; infer_instance
lemma good_card : (univ.filter good).card = 5 := by decide

open Classical in
theorem signs_must_be_independent :
    let S := centred 3 (Fin 1)
    let s : Idx L0 → PolynomialModule ℤ (Fin 1 → ZMod 3) := fun _ => TwoLayer.cst 1
    (∀ i, (∀ k, 1 ≤ k → (s i).coeff k = 0) ∧
      2 ^ L0.length * (c L0.length ((1 + 1) / 2 - 1) : ℝ) * 0 < S.N ((s i).coeff 0)) ∧
    pr L0 = 1 / 2 ∧
    5 / 8 ≤ ((univ.filter fun b : Coin L0 => Le S (yS L0 (sigB b) b s) 0).card : ℝ)
      / Fintype.card (Coin L0) := by
  intro S s
  have hc : ∀ k, (TwoLayer.cst (1 : Fin 1 → ZMod 3)).coeff k = if k = 0 then 1 else 0 := by
    intro k
    have := TwoLayer.smul_cst 1 (1 : Fin 1 → ZMod 3) k
    rw [one_smul, coeff_one] at this
    rw [this]; split_ifs <;> simp
  refine ⟨fun i => ⟨fun k hk => ?_, ?_⟩, ?_, ?_⟩
  · simp only [s, hc]; rw [if_neg (by omega)]
  · simp only [s, hc, mul_zero, if_true]
    have : cn (1 : Fin 1 → ZMod 3) = 1 := by decide
    show (0 : ℝ) < (cn (1 : Fin 1 → ZMod 3) : ℝ)
    rw [this]; norm_num
  · simp [L0, pr]
  · have h8 : Fintype.card (Coin L0) = 8 := by
      have : Fintype.card (Coin L0) = Fintype.card ((Fin 3 → Fin 1 → Bool) × Unit) := rfl
      rw [this]; simp
    rw [h8]
    have h5 : 5 ≤ (univ.filter fun b : Coin L0 => Le S (yS L0 (sigB b) b s) 0).card := by
      rw [← good_card]
      refine card_le_card_of_injOn (fun b => ((b, ()) : Coin L0)) ?_
        (fun a _ b _ h => congrArg Prod.fst h)
      intro b hb
      have hb : good b := (mem_filter.1 (mem_coe.1 hb)).2
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun k => ?_⟩)
      have e : yS L0 (sigB (b, ())) (b, ()) s
          = C (∑ j, (epsB b j : ℤ) * bit (b j 0)) • TwoLayer.cst 1 := by
        unfold yS
        rw [← Finset.sum_smul]
        congr 1
        have := Fintype.sum_prod_type (fun i : Fin 3 × Unit => wtS L0 (sigB (b, ())) (b, ()) i)
        refine this.trans ?_
        rw [map_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_unique]
        show (C (epsB b j : ℤ) * ∑ t : Fin 1, C (((1 : ℤˣ) : ℤ) * bit (b j t)) * X ^ (t : ℕ)) * 1 = _
        simp
      have z : (yS L0 (sigB (b, ())) (b, ()) s).coeff k = 0 := by
        rw [e, TwoLayer.smul_cst, coeff_C]
        split_ifs
        · funext t
          rw [Pi.smul_apply, zsmul_eq_mul, hb]; simp
        · simp
      show S.N ((yS L0 (sigB (b, ())) (b, ()) s).coeff k) ≤ 0
      rw [z]
      have : cn (0 : Fin 1 → ZMod 3) = 0 := by decide
      show (cn (0 : Fin 1 → ZMod 3) : ℝ) ≤ 0
      rw [this]; norm_num
    have : (5 : ℝ) ≤ _ := Nat.cast_le.2 h5
    push_cast
    linarith [div_le_div_of_nonneg_right this (by norm_num : (0:ℝ) ≤ 8)]

end ShortnessTest
#print axioms ShortnessTest.TwoLayer.core
#print axioms ShortnessTest.TwoLayer.two_layer_pass
#print axioms ShortnessTest.big_entry_pass_rand
#print axioms ShortnessTest.two_layer_pass_rand
#print axioms ShortnessTest.two_layer_pass_Zq
#print axioms ShortnessTest.signs_must_be_independent
