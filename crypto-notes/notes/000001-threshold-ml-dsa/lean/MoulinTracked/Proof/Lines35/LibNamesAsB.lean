import MoulinTracked.Proof.Lines35.LibNamesL2B
import MoulinTracked.Proof.Lines35.LibNamesLcC

open Finset
open scoped BigOperators Classical Nat

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs35.Names

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt]

def cs (x : Fin 93) : Bool := decide (x.val < 4)
def cL (T : Finset (Fin 93)) : ℕ := (T.filter fun x => x.val < 4).card
def cH (T : Finset (Fin 93)) : ℕ := (T.filter fun x => ¬ x.val < 4).card
noncomputable def oL (G : PLines ι Pt 93) (a : ι) (x : Fin 93) : ℝ := if x.val < 4 then 1 else (G.w a x : ℝ) ^ 2 / 6422

lemma oL_nonneg (G : PLines ι Pt 93) (a : ι) (x : Fin 93) : 0 ≤ oL G a x := by unfold oL; split_ifs <;> positivity

lemma lo4 (i : Fin 4) : ((Fin.castAdd 89 i : Fin (4 + 89)) : ℕ) < 4 := i.2
lemma hi4 (j : Fin 89) : ¬ ((Fin.natAdd 4 j : Fin (4 + 89)) : ℕ) < 4 := by simp

lemma prod_split (T : Finset (Fin 93)) (f : Fin 93 → ℝ) : ∏ x ∈ T, f x =
    (∏ i ∈ univ.filter (fun i : Fin 4 => Fin.castAdd 89 i ∈ T), f (Fin.castAdd 89 i)) *
      ∏ j ∈ univ.filter (fun j : Fin 89 => Fin.natAdd 4 j ∈ T), f (Fin.natAdd 4 j) := by
  rw [prod_filter, prod_filter, ← Fin.prod_univ_add (a := 4) (b := 89) (fun x => if x ∈ T then f x else 1),
    prod_ite_mem, univ_inter]

lemma nL_eq (T : Finset (Fin 93)) : nL T = cL T := by
  have := prod_split T fun x => if x.val < 4 then (2 : ℝ) else 1
  simp only [if_pos (lo4 _), if_neg (hi4 _), prod_const_one, mul_one, prod_const, ← prod_filter] at this
  exact (pow_right_injective₀ (by norm_num) (by norm_num) this).symm

lemma TH_card (T : Finset (Fin 93)) : (TH T).card = cH T := by
  have := prod_split T fun x => if ¬ x.val < 4 then (2 : ℝ) else 1
  simp only [if_neg (not_not.2 (lo4 _)), if_pos (hi4 _), prod_const_one, one_mul, prod_const, ← prod_filter] at this
  rw [TH, card_map]
  exact (pow_right_injective₀ (by norm_num) (by norm_num) this).symm

lemma TH_prod (G : PLines ι Pt 93) (a : ι) (T : Finset (Fin 93)) : ∏ x ∈ TH T, uO G a x ^ 2 = ∏ x ∈ T, oL G a x := by
  rw [prod_split, TH, prod_map]
  simp only [oL, if_pos (lo4 _), if_neg (hi4 _), prod_const_one, one_mul, Function.Embedding.some_apply, uO, div_pow,
    Real.sq_sqrt (show (0 : ℝ) ≤ 6422 by norm_num)]

lemma cL_le (T : Finset (Fin 93)) : cL T ≤ 4 := by rw [← nL_eq]; exact (card_le_univ _).trans (by simp)
lemma cL_cH (T : Finset (Fin 93)) : cL T + cH T = T.card := card_filter_add_card_filter_not _

lemma c_erase {T : Finset (Fin 93)} {x : Fin 93} (hx : x ∈ T) :
    (x.val < 4 → cL T = cL (T.erase x) + 1 ∧ cH T = cH (T.erase x)) ∧
    (¬ x.val < 4 → cL T = cL (T.erase x) ∧ cH T = cH (T.erase x) + 1) := by
  unfold cL cH
  rw [filter_erase, filter_erase]
  refine ⟨fun h => ⟨(card_erase_add_one (mem_filter.2 ⟨hx, h⟩)).symm, ?_⟩,
    fun h => ⟨?_, (card_erase_add_one (mem_filter.2 ⟨hx, h⟩)).symm⟩⟩
  · rw [erase_eq_of_notMem (s := T.filter fun x => ¬ x.val < 4) fun h' => (mem_filter.1 h').2 h]
  · rw [erase_eq_of_notMem (s := T.filter fun x => x.val < 4) fun h' => h (mem_filter.1 h').2]

structure HfOK (π : Bool → Bool → ℝ) (Hf : ℕ → ℕ → ℝ) : Prop where
  π0 : ∀ s t, 0 ≤ π s t
  H0 : ∀ i j, 0 ≤ Hf i j
  one : Hf 0 0 = 1
  low : ∀ i j, i ≤ 3 → Hf (i + 1) j ≤ i * (π true true * Hf (i - 1) j) + j * (π true false * Hf i (j - 1))
  high : ∀ i j, i ≤ 4 → Hf i (j + 1) ≤ i * (π false true * Hf (i - 1) j) + j * (π false false * Hf i (j - 1))

theorem peel_haf (G : PLines ι Pt 93) {π c : Bool → Bool → ℝ} {Hf : ℕ → ℕ → ℝ} (h : HfOK π Hf) {o : Fin 93 → ℝ}
    (ho : ∀ a x, oL G a x ≤ o x) {om : Bool → ℝ} (hom : ∀ x, o x ≤ om (cs x))
    (hc : ∀ u s t, π u s * π t u * om u ^ 2 ≤ c s t) :
    Peel (fun a T => Hf (cL T) (cH T) * ∏ x ∈ T, oL G a x) (fun a x y => π (cs x) (cs y) * oL G a x * oL G a y)
      (fun x y => π (cs x) (cs y) * o x * o y) (fun x y => c (cs x) (cs y) * o x * o y) where
  W0 a := by simp [cL, cH, h.one]
  Wn a T := mul_nonneg (h.H0 _ _) (prod_nonneg fun x _ => oL_nonneg G a x)
  omn a x y := mul_nonneg (mul_nonneg (h.π0 _ _) (oL_nonneg G a x)) (oL_nonneg G a y)
  hM a x y := mul_le_mul (mul_le_mul_of_nonneg_left (ho a x) (h.π0 _ _)) (ho a y) (oL_nonneg G a y)
    (mul_nonneg (h.π0 _ _) ((oL_nonneg G a x).trans (ho a x)))
  hcl a b x0 x y := by
    have p1 := h.π0 (cs x0) (cs x); have p2 := h.π0 (cs y) (cs x0)
    have n := oL_nonneg G
    have m : ∀ a, oL G a x0 ≤ om (cs x0) := fun a => (ho a x0).trans (hom x0)
    have m0 := (n a x0).trans (m a)
    have ox := (n a x).trans (ho a x); have oy := (n a y).trans (ho a y)
    calc _ = (π (cs x0) (cs x) * π (cs y) (cs x0) * (oL G a x0 * oL G b x0)) * (oL G a x * oL G b y) := by ring
      _ ≤ (π (cs x0) (cs x) * π (cs y) (cs x0) * (om (cs x0) * om (cs x0))) * (o x * o y) := by
          have := n a x0; have := n b x0; have := n a x; have := n b y
          gcongr; exacts [m a, m b, ho a x, ho b y]
      _ ≤ c (cs x) (cs y) * (o x * o y) := by rw [← pow_two]; exact mul_le_mul_of_nonneg_right (hc _ _ _) (by positivity)
      _ = _ := by ring
  peel a T x hx := by
    set T' := T.erase x
    have e : ∀ y ∈ T', π (cs x) (cs y) * oL G a x * oL G a y * (Hf (cL (T'.erase y)) (cH (T'.erase y)) * ∏ z ∈ T'.erase y, oL G a z) =
        (if y.val < 4 then π (cs x) true * Hf (cL T' - 1) (cH T') else π (cs x) false * Hf (cL T') (cH T' - 1)) *
          ∏ z ∈ T, oL G a z := by
      intro y hy
      rw [← mul_prod_erase T _ hx, ← mul_prod_erase T' _ hy]
      split_ifs with hl
      · obtain ⟨e1, e2⟩ := (c_erase hy).1 hl
        rw [e1, e2, Nat.add_sub_cancel, show cs y = true from decide_eq_true hl]; ring
      · obtain ⟨e1, e2⟩ := (c_erase hy).2 hl
        rw [e1, e2, Nat.add_sub_cancel, show cs y = false from decide_eq_false hl]; ring
    rw [sum_congr rfl e, ← sum_mul, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun z _ => oL_nonneg G a z)
    by_cases hl : x.val < 4
    · obtain ⟨e1, e2⟩ := (c_erase hx).1 hl
      have := cL_le T
      rw [e1, e2, show cs x = true from decide_eq_true hl]
      exact h.low _ _ (by omega)
    · obtain ⟨e1, e2⟩ := (c_erase hx).2 hl
      rw [e1, e2, show cs x = false from decide_eq_false hl]
      exact h.high _ _ (cL_le _)

lemma aI_zero : ∀ i ≤ 4, ∀ n < 4, ∀ l < 2, n + 2 * l < i → aI i n l = 0 := by decide

lemma lc_ne {G : PLines ι Pt 93} (hG : Norm4 G) (ρ : ℝ) (a : ι) {T : Finset (Fin 93)} {k : ℕ} (h : lc G ρ a T k ≠ 0) :
    T.card ≤ 2 * k := by
  have h1 : cH T ≤ k := not_lt.1 fun h' => h (lc_low hG ρ a (TH_card T ▸ h'))
  have h2 : cL T ≤ k := not_lt.1 fun h' => h (by
    have := cL_le T
    rw [lc_formula hG, sum_eq_zero fun n hn => ?_, mul_zero]
    have := mem_range.1 hn
    rw [nL_eq, aI_zero _ (cL_le T) n (by omega) _ (by omega) (by omega)]; simp)
  have := cL_cH T
  omega

lemma Zd_big {G : PLines ι Pt 93} (hG : Norm4 G) (ρ : ℝ) {L K : ℕ} (h : K < L) : Zd G ρ (2 * L) K = 0 := by
  refine sum_eq_zero fun S hS => sum_eq_zero fun m hm => by_contra fun h0 => ?_
  have h1 : ∑ a ∈ lns S, (S a).card ≤ ∑ a ∈ lns S, 2 * m a :=
    sum_le_sum fun a ha => lc_ne hG ρ a fun h => h0 (prod_eq_zero ha (by rw [h]; simp))
  have h2 : ∑ a ∈ lns S, m a = K := (mem_piAntidiag.1 hm).1
  rw [← card_inc, (mem_filter.1 hS).2.2, ← mul_sum, h2] at h1
  omega

lemma aRK_le {d : ℕ → ℝ} {A : ℕ → ℕ → ℝ} {R N : ℕ} (h0 : ∀ n ≤ N, (if n = 0 then 1 else 0) ≤ A 0 n)
    (h : ∀ r < R, ∀ n ≤ N, ∑ k ∈ range (n + 1), d k ^ 2 * A r (n - k) ≤ A (r + 1) n) :
    ∀ r ≤ R, ∀ n ≤ N, aRK d r n ≤ A r n := by
  intro r
  induction r with
  | zero => intro _ n hn; rw [aRK_eq, pow_zero, PowerSeries.coeff_one]; exact h0 n hn
  | succ r ih =>
    intro hr n hn
    rw [aRK_eq, pow_succ', PowerSeries.coeff_mul, sum_congr rfl fun p _ => by rw [← aRK_eq d r p.2], Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (PowerSeries.mk fun k => d k ^ 2) * aRK d r j)]
    refine le_trans (sum_le_sum fun k _ => ?_) (h r (by omega) n hn)
    rw [PowerSeries.coeff_mk]
    exact mul_le_mul_of_nonneg_left (ih (by omega) _ (by omega)) (sq_nonneg _)

lemma aRK_zero {d : ℕ → ℝ} (hd : ∀ k < 4, d k = 0) {r n : ℕ} (h : n < 4 * r) : aRK d r n = 0 := by
  refine sum_eq_zero fun m hm => by_contra fun h0 => ?_
  have h1 : ∑ _i : Fin r, 4 ≤ ∑ i, m i := sum_le_sum fun i _ => not_lt.1 fun hi =>
    h0 (prod_eq_zero (mem_univ i) (by rw [hd _ hi]; simp))
  have h2 : ∑ i, m i = n := (mem_piAntidiag.1 hm).1
  rw [h2] at h1; simp at h1; omega

end MoulinTracked.Proof.Signs35.Names
