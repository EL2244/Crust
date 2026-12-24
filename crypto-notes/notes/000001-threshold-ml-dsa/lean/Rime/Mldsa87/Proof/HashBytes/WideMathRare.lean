import Rime.Mldsa87.Proof.HashBytes.WideMathFill
open Common
namespace Rime.Mldsa87.Wide
open Finset Shared.Games
abbrev Triple := Fin 3 → Fin 256
def Bad (t : Triple) : Prop := 224 ≤ (t 1).val ∧ (t 2).val % 128 = 127
instance : DecidablePred Bad := fun _ => inferInstanceAs (Decidable (_ ∧ _))
def group : Stream ≃ (Fin 448 → Triple) :=
  (Equiv.arrowCongr (finProdFinEquiv (m := 448) (n := 3)).symm (Equiv.refl _)).trans (Equiv.curry _ _ _)
theorem group_val (x : Stream) (j e) : (group x j e).val = byte x j e := by
  unfold byte
  exact congrArg (fun i => (x i).val) (Fin.ext (by simp [finProdFinEquiv]; ring))
theorem bad_of {x : Stream} {j} (h : ¬ triple x j < q) : Bad (group x j) := by
  have b0 := byte_lt x j 0; have b1 := byte_lt x j 1
  unfold Bad; rw [group_val, group_val]
  unfold triple q at h; omega
def tripleWeight (t : Triple) : ℕ := if Bad t then 512 else 1
theorem count_bad : ∑ t : Triple, (if Bad t then 1 else 0 : ℕ) = 2 ^ 14 := by
  let g : Fin 3 → Fin 256 → ℕ := ![fun _ => 1, fun b => if 224 ≤ b.val then 1 else 0, fun b => if b.val % 128 = 127 then 1 else 0]
  have e : ∀ t : Triple, (if Bad t then 1 else 0 : ℕ) = ∏ e, g e (t e) := fun t => by
    simp only [Fin.prod_univ_three, g, Bad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    by_cases h1 : 224 ≤ (t 1).val <;> by_cases h2 : (t 2).val % 128 = 127 <;> simp [h1, h2]
  simp_rw [e]
  rw [← Fintype.prod_sum, Fin.prod_univ_three]
  decide +kernel
theorem sum_ite_of {T : Type} [Fintype T] (P : T → Prop) [DecidablePred P] :
    ∑ t, (if P t then 512 else 1 : ℕ) = Fintype.card T + 511 * ∑ t, (if P t then 1 else 0 : ℕ) := by
  have e : ∀ t, (if P t then 512 else 1 : ℕ) = 1 + 511 * (if P t then 1 else 0) := fun t => by split_ifs <;> rfl
  rw [sum_congr rfl fun t _ => e t, sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul, mul_one]
theorem card_triple : Fintype.card Triple = 2 ^ 24 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
theorem sum_tripleWeight : ∑ t : Triple, tripleWeight t = 2 ^ 24 + 511 * 2 ^ 14 :=
  (sum_ite_of Bad).trans (congrArg₂ (· + 511 * ·) card_triple count_bad)
theorem heavy {x : Stream} (h : (taken x).length < 256) : 512 ^ 193 ≤ ∏ j, tripleWeight (group x j) := by
  have c : #{j | triple x j < q} = (taken x).length := by
    rw [← List.toFinset_card_of_nodup (taken_nodup x)]; congr 1; ext j; simp [mem_taken]
  have s := card_filter_add_card_filter_not (s := (univ : Finset (Fin 448))) (fun j => triple x j < q)
  rw [card_univ, Fintype.card_fin, c] at s
  have m : #{j | ¬ triple x j < q} ≤ #{j | Bad (group x j)} := card_le_card fun j hj => by
    simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact bad_of hj
  unfold tripleWeight
  rw [prod_ite, prod_const, prod_const_one, mul_one]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)
theorem markov {X J T : Type} [Fintype X] [Fintype J] [DecidableEq J] [Fintype T] (g : X ≃ (J → T)) (w : T → ℕ) (P : X → Prop)
    [DecidablePred P] (m : ℕ) (h : ∀ x, P x → m ≤ ∏ j, w (g x j)) : #{x | P x} * m ≤ (∑ t, w t) ^ Fintype.card J := by
  have t : ∑ x : X, ∏ j, w (g x j) = (∑ t, w t) ^ Fintype.card J := by
    rw [Equiv.sum_comp g (fun y => ∏ j, w (y j)), ← Fintype.prod_sum (fun (_ : J) t => w t), prod_const, card_univ]
  rw [← t, ← smul_eq_mul]
  exact (card_nsmul_le_sum _ _ _ fun x hx => h x (mem_filter.1 hx).2).trans (sum_le_sum_of_subset (subset_univ _))
theorem unif_le {X : Type} [Fintype X] [Nonempty X] (P : X → Prop) [DecidablePred P] (k : ℕ)
    (h : #{x | P x} * 2 ^ k ≤ Fintype.card X) : (unif X).toOuterMeasure {x | P x} ≤ .ofReal (1 / 2 ^ k) := by
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, Fintype.card_subtype]
  have e : ENNReal.ofReal (1 / 2 ^ k) = (2 ^ k : ENNReal)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]; norm_num
  rw [e]
  refine ENNReal.div_le_of_le_mul ?_
  rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by simp))]
  exact_mod_cast h
theorem small {X J T : Type} [Fintype X] [Nonempty X] [Fintype J] [DecidableEq J] [Fintype T] (g : X ≃ (J → T)) (w : T → ℕ)
    (P : X → Prop) [DecidablePred P] (m S c N k : ℕ) (h : ∀ x, P x → m ≤ ∏ j, w (g x j)) (hS : ∑ t, w t = S)
    (hc : Fintype.card J = c) (hN : Fintype.card X = N) (hm : 0 < m) (n : S ^ c * 2 ^ k ≤ N * m) :
    (unif X).toOuterMeasure {x | P x} ≤ .ofReal (1 / 2 ^ k) := by
  have := Nat.mul_le_mul_right (2 ^ k) (markov g w P m h)
  rw [hS, hc, Nat.mul_right_comm] at this
  exact unif_le P k (hN ▸ Nat.le_of_mul_le_mul_right (this.trans n) hm)
theorem card_stream : Fintype.card Stream = 256 ^ 1344 := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
theorem numbers : (2 ^ 24 + 511 * 2 ^ 14) ^ 448 * 2 ^ 1400 ≤ 256 ^ 1344 * 512 ^ 193 := by decide +kernel
theorem rare : (unif Stream).toOuterMeasure {x | (taken x).length < 256} ≤ .ofReal (1 / 2 ^ 1400) :=
  small group tripleWeight (fun x => (taken x).length < 256) _ _ _ _ 1400 (fun _ => heavy) sum_tripleWeight (Fintype.card_fin _) card_stream
    (by positivity) numbers
theorem facts_of (ntt : Function.LeftInverse intt ntt ∧ Function.RightInverse intt ntt) : Facts := ⟨ntt, fills, rare⟩
end Rime.Mldsa87.Wide
