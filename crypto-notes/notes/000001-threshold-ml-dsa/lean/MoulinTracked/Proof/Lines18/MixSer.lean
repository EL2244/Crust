import Mathlib

open Finset PowerSeries

namespace MoulinTracked.Proof.Lines18.Mix

def NN (F : ℝ⟦X⟧) : Prop := ∀ n, 0 ≤ coeff n F

lemma NN.mul {F G : ℝ⟦X⟧} (hF : NN F) (hG : NN G) : NN (F * G) := fun n => by
  rw [coeff_mul]; exact sum_nonneg fun p _ => mul_nonneg (hF _) (hG _)

lemma nn_one : NN 1 := fun n => by rw [coeff_one]; split_ifs <;> norm_num

lemma NN.prod {ι : Type} (s : Finset ι) {F : ι → ℝ⟦X⟧} (h : ∀ a, NN (F a)) : NN (∏ a ∈ s, F a) :=
  prod_induction _ NN (fun _ _ => NN.mul) nn_one fun a _ => h a

lemma NN.pow {F : ℝ⟦X⟧} (h : NN F) : ∀ n, NN (F ^ n)
  | 0 => by rw [pow_zero]; exact nn_one
  | n + 1 => by rw [pow_succ]; exact (h.pow n).mul h

lemma mul_le {F G : ℝ⟦X⟧} (hF : NN F) (hG : NN G) {N : ℕ} {e v : ℕ → ℝ} (h1 : ∀ n ≤ N, coeff n F ≤ e n)
    (h2 : ∀ n ≤ N, coeff n G ≤ v n) {n : ℕ} (hn : n ≤ N) : coeff n (F * G) ≤ ∑ k ∈ range (n + 1), e k * v (n - k) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ fun i j => coeff i F * coeff j G]
  refine sum_le_sum fun k hk => ?_
  have := mem_range.1 hk
  exact mul_le_mul (h1 k (by omega)) (h2 _ (by omega)) (hG _) ((hF k).trans (h1 k (by omega)))

lemma prod_le_pow {ι : Type} [DecidableEq ι] (s : Finset ι) {F : ι → ℝ⟦X⟧} {G : ℝ⟦X⟧} (hF : ∀ a, NN (F a)) {N : ℕ}
    (h : ∀ a ∈ s, ∀ n ≤ N, coeff n (F a) ≤ coeff n G) : ∀ n ≤ N, coeff n (∏ a ∈ s, F a) ≤ coeff n (G ^ s.card) := by
  induction s using Finset.induction_on with
  | empty => intro n _; simp
  | insert a s ha ih =>
    intro n hn
    rw [prod_insert ha, card_insert_of_notMem ha, pow_succ', coeff_mul n G,
      Nat.sum_antidiagonal_eq_sum_range_succ fun i j => coeff i G * coeff j (G ^ s.card)]
    exact mul_le (hF a) (NN.prod s hF) (h a (mem_insert_self _ _)) (ih fun b hb => h b (mem_insert_of_mem hb)) hn

lemma pow_le_rec {D E : ℕ → ℝ} (hD : ∀ k, 0 ≤ D k) (D0 : D 0 = 0) {M N : ℕ} {Hr : ℝ} (hM : (M : ℝ) ≤ Hr) (E0 : 1 ≤ E 0)
    (hE : ∀ n < N, Hr * ∑ k ∈ range (n + 1), (D (k + 1) * (k + 1)) * E (n - k) ≤ E (n + 1) * (n + 1)) :
    ∀ n ≤ N, coeff n ((1 + mk D) ^ M) ≤ E n := by
  have n1 : NN (1 + mk D) := fun n => by rw [map_add, coeff_mk]; exact add_nonneg (nn_one n) (hD n)
  have mono : ∀ n, coeff n ((1 + mk D) ^ (M - 1)) ≤ coeff n ((1 + mk D) ^ M) := fun n => by
    rcases M with _ | M
    · exact le_rfl
    · rw [Nat.add_sub_cancel, pow_succ, mul_add, mul_one, map_add]
      exact le_add_of_nonneg_right (((n1.pow M).mul fun k => by rw [coeff_mk]; exact hD k) n)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases n with _ | n
    · simpa [coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply (mk D), D0] using E0
    · have hd : coeff (n + 1) ((1 + mk D) ^ M) * ((n : ℝ) + 1) =
          (M : ℝ) * coeff n (mk (fun k => D (k + 1) * (k + 1)) * (1 + mk D) ^ (M - 1)) := by
        have e : d⁄dX (1 + PowerSeries.mk D) = mk fun k => D (k + 1) * (k + 1) := by
          ext k; simp [coeff_derivative]
        rw [← coeff_derivative, Derivation.leibniz_pow, e, smul_eq_mul, mul_comm ((1 + mk D) ^ (M - 1)), map_nsmul,
          nsmul_eq_mul]
      have nD : NN (mk fun k => D (k + 1) * (k + 1)) := fun k => by
        rw [coeff_mk]; exact mul_nonneg (hD _) (by positivity)
      have h1 := mul_le (N := n) nD (n1.pow (M - 1)) (fun k _ => (coeff_mk k _).le)
        (fun k hk => (mono k).trans (ih k (by omega) (by omega))) le_rfl
      refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < n + 1 by positivity)
      rw [hd]
      exact (mul_le_mul hM h1 ((nD.mul (n1.pow _)) n) ((Nat.cast_nonneg M).trans hM)).trans (hE n (by omega))

theorem table_le {ι κ : Type} [DecidableEq ι] {j : κ → ℕ} {e : κ → ℕ → ℝ} {V : ℕ → ℕ → ℝ} {Lm N : ℕ}
    (step : ∀ L ≤ Lm, ∀ x, 1 ≤ j x → j x ≤ L → ∀ n ≤ N, ∑ k ∈ range (n + 1), e x k * V (L - j x) (n - k) ≤ V L n)
    {F : ι → ℝ⟦X⟧} {B : ℝ⟦X⟧} (hF : ∀ a, NN (F a)) (hB : NN B) (hB0 : ∀ n ≤ N, coeff n B ≤ V 0 n) {kind : ι → κ}
    {ω : ι → ℝ} (hω : ∀ a, 0 ≤ ω a) (s : Finset ι) (h : ∀ a ∈ s, 1 ≤ j (kind a) ∧ ∀ n ≤ N, coeff n (F a) ≤ ω a * e (kind a) n)
    (hL : ∑ a ∈ s, j (kind a) ≤ Lm) :
    ∀ n ≤ N, coeff n ((∏ a ∈ s, F a) * B) ≤ (∏ a ∈ s, ω a) * V (∑ a ∈ s, j (kind a)) n := by
  induction s using Finset.induction_on with
  | empty => intro n hn; simpa using hB0 n hn
  | insert a s ha ih =>
    intro n hn
    rw [sum_insert ha] at hL
    obtain ⟨h1, h2⟩ := h a (mem_insert_self _ _)
    rw [prod_insert ha, prod_insert ha, sum_insert ha, mul_assoc]
    refine (mul_le (hF a) ((NN.prod s hF).mul hB) h2 (ih (fun b hb => h b (mem_insert_of_mem hb)) (by omega)) hn).trans ?_
    have := mul_le_mul_of_nonneg_left (step _ hL (kind a) h1 (Nat.le_add_right _ _) n hn)
      (mul_nonneg (hω a) (prod_nonneg fun b (_ : b ∈ s) => hω b))
    rw [Nat.add_sub_cancel_left, mul_sum] at this
    exact (sum_congr rfl fun k _ => by ring).trans_le this

def dot : List ℕ → List ℕ → ℕ
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0

def go (s : ℕ) (e : List ℕ) : List ℕ → List ℕ → List ℕ → Bool
  | acc, v :: vs, w :: ws => Nat.ble (dot e (v :: acc)) (w <<< s) && go s e (v :: acc) vs ws
  | _, _, _ => true

lemma dot_eq : ∀ e l : List ℕ, dot e l = ∑ k ∈ range l.length, e.getD k 0 * l.getD k 0
  | [], l => by cases l <;> simp [dot]
  | _ :: _, [] => by simp [dot]
  | a :: as, b :: bs => by rw [dot, dot_eq as bs, List.length_cons, sum_range_succ']; simp [add_comm]

lemma go_le (s : ℕ) (e : List ℕ) : ∀ (vs acc ws : List ℕ), go s e acc vs ws = true → ∀ n < vs.length, n < ws.length →
    dot e ((vs.take (n + 1)).reverse ++ acc) ≤ ws.getD n 0 * 2 ^ s
  | [], _, _ => fun _ n hn => by simp at hn
  | _ :: _, _, [] => fun _ n _ hn => by simp at hn
  | v :: vs, acc, w :: ws => fun h n h1 h2 => by
    rw [go, Bool.and_eq_true, Nat.ble_eq, Nat.shiftLeft_eq] at h
    rcases n with _ | n
    · simpa using h.1
    · simpa using go_le s e vs (v :: acc) ws h.2 n (by simpa using h1) (by simpa using h2)

theorem conv_le {s : ℕ} {e vs ws : List ℕ} (h : go s e [] vs ws = true) {n : ℕ} (h1 : n < vs.length) (h2 : n < ws.length) :
    ∑ k ∈ range (n + 1), e.getD k 0 * vs.getD (n - k) 0 ≤ ws.getD n 0 * 2 ^ s := by
  have := go_le s e vs [] ws h n h1 h2
  have hl : (vs.take (n + 1)).length = n + 1 := by rw [List.length_take]; omega
  rw [List.append_nil, dot_eq, List.length_reverse, hl] at this
  refine le_of_eq_of_le (sum_congr rfl fun k hk => ?_) this
  have hk' := mem_range.1 hk
  rw [List.getD_eq_getElem?_getD (l := (vs.take (n + 1)).reverse), List.getElem?_reverse (by omega), hl,
    List.getElem?_take_of_lt (by omega), List.getD_eq_getElem?_getD (l := vs), show n + 1 - 1 - k = n - k by omega]

end MoulinTracked.Proof.Lines18.Mix
