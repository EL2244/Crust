import Rime.Mldsa87.Proof.HashBytes.OffsetRead
import Rime.Mldsa87.Proof.HashBytes.ShortDigits
noncomputable section
set_option exponentiation.threshold 700
namespace Rime.Mldsa87.Streamed
open Finset Function Shared.Games Common
theorem fits_card {e : ℕ} (h : e < 80) : #{v : Fin 65536 | fits e v} = 32 * (1713 + e) := by
  rw [← card_range 32, ← card_range (1713 + e), ← card_product]
  refine card_nbij' (fun v => (v.val / 2048, v.val % 2048)) (fun z => .ofNat _ (2048 * z.1 + z.2)) (fun v hv => ?_) (fun z hz => ?_)
    (fun v _ => Fin.ext ?_) fun z hz => ?_
  · have := fits_iff.1 (mem_filter.1 hv).2; have := v.2
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]; omega
  · simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hz
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, fits_iff, Fin.val_ofNat]; omega
  · have := v.2; simp only [Fin.val_ofNat]; omega
  · simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hz
    simp only [Fin.val_ofNat]; exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
def tails (r e : ℕ) : ℕ := ∑ w : Fin r → Fin 65536, if count fits e (List.ofFn fun i => (w i).val) < 80 then 1 else 0
theorem tails_past (r : ℕ) {e : ℕ} (h : ¬ e < 80) : tails r e = 0 :=
  sum_eq_zero fun w _ => if_neg (by rw [count_eq]; omega)
theorem tails_zero (e : ℕ) : tails 0 e ≤ 1 := by rw [tails, Fintype.sum_unique]; split_ifs <;> omega
theorem tails_succ (r : ℕ) {e : ℕ} (h : e < 80) :
    tails (r + 1) e = 32 * (1713 + e) * tails r (e + 1) + 32 * (335 - e) * tails r e := by
  have s (v : Fin 65536) : (∑ w : Fin r → Fin 65536, if count fits (if fits e v then e + 1 else e)
      (List.ofFn fun i => (w i).val) < 80 then 1 else 0) = if fits e v then tails r (e + 1) else tails r e := by
    split_ifs <;> rfl
  rw [tails, ← (Fin.consEquiv fun _ => Fin 65536).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, count, s]
  have a := fits_card h
  have b := card_filter_add_card_filter_not (s := (univ : Finset (Fin 65536))) fun v => fits e v = true
  rw [card_univ, Fintype.card_fin, a] at b
  rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul, a, show #{v : Fin 65536 | ¬ fits e v = true} = 32 * (335 - e) by omega]
theorem tails_le (r e : ℕ) : tails r e * ∏ i ∈ Ico e 80, (75 + i) ≤ (∏ i ∈ Ico e 80, (1713 + i)) * (32 * 410) ^ r := by
  induction r generalizing e with
  | zero =>
    rw [pow_zero, mul_one]
    exact (Nat.mul_le_mul_right _ (tails_zero e)).trans ((one_mul _).trans_le (prod_le_prod' fun i _ => by omega))
  | succ r ih =>
    by_cases h : e < 80
    · have a := Nat.mul_le_mul_left (32 * (1713 + e) * (75 + e)) (ih (e + 1))
      have b := Nat.mul_le_mul_left (32 * (335 - e)) (ih e)
      rw [tails_succ r h, pow_succ]
      rw [prod_eq_prod_Ico_succ_bot h, prod_eq_prod_Ico_succ_bot h] at b ⊢
      obtain ⟨c, hc⟩ : ∃ c, c = 335 - e := ⟨_, rfl⟩
      rw [← hc] at b ⊢
      rw [show 410 = 75 + e + c by omega] at a b ⊢
      generalize (32 * (75 + e + c)) ^ r = z at a b ⊢
      linarith
    · rw [tails_past _ h, zero_mul]; exact Nat.zero_le _
theorem ratio_le : (∏ i ∈ Ico 0 80, (1713 + i)) * (32 * 410) ^ 403 * 2 ^ 600 ≤ 65536 ^ 403 * ∏ i ∈ Ico 0 80, (75 + i) := by
  decide +kernel
theorem chain {a c d n t : ℕ} (p : 0 < d) (h : a * d ≤ n) (h' : n * c ≤ t * d) : a * c ≤ t :=
  Nat.le_of_mul_le_mul_right ((mul_right_comm ..).trans_le ((Nat.mul_le_mul_right _ h).trans h')) p
theorem chain' {a c s b t u : ℕ} (h : a ≤ s * b) (h' : b * c ≤ t) (e : s * t = u) : a * c ≤ u :=
  (Nat.mul_le_mul_right _ h).trans ((mul_assoc ..).trans_le ((Nat.mul_le_mul_left _ h').trans e.le))
theorem small_of {T : ℕ} (h : T * ∏ i ∈ Ico 0 80, (75 + i) ≤ (∏ i ∈ Ico 0 80, (1713 + i)) * (32 * 410) ^ 403) :
    T * 2 ^ 600 ≤ 65536 ^ 403 := chain (prod_pos fun i _ => Nat.lt_add_right i (by norm_num)) h ratio_le
theorem ofFn_words {n : ℕ} {l : List ℕ} (h : l.length = n) (lt : ∀ v ∈ l, v < 65536) :
    (List.ofFn fun i : Fin n => (Fin.ofNat 65536 (l.getD i 0)).val) = l :=
  List.ext_getElem (List.length_ofFn.trans h.symm) fun i _ h => by
    simp only [List.getElem_ofFn, Fin.val_ofNat, List.getD_eq_getElem _ _ h]
    exact Nat.mod_eq_of_lt (lt _ (List.getElem_mem h))
theorem card_le_tails {X A : Type} [Fintype X] [Fintype A] {r : ℕ} (ws : X → List ℕ) (s : X → A)
    (len : ∀ x, (ws x).length = r) (lt : ∀ x, ∀ v ∈ ws x, v < 65536) (one : ∀ x y, ws x = ws y → s x = s y → x = y) :
    #{x | count fits 0 (ws x) < 80} ≤ Fintype.card A * tails r 0 := by
  classical
  rw [tails, ← card_filter, ← card_univ, ← card_product]
  refine card_le_card_of_injOn (fun x => (s x, fun i => .ofNat _ ((ws x).getD i 0)))
    (fun x hx => mem_coe.2 (mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩)) fun x _ y _ e => one x y ?_ (congrArg Prod.fst e)
  · rw [ofFn_words (len x) (lt x)]; exact (mem_filter.1 hx).2
  · rw [← ofFn_words (len x) (lt x), ← ofFn_words (len y) (lt y)]
    exact congrArg (fun z : A × (Fin r → Fin 65536) => List.ofFn fun i => (z.2 i).val) e
theorem offsets_rare : (unif (B 816)).toOuterMeasure {o | count fits 0 (words o) < 80} ≤ .ofReal (1 / 2 ^ 600) := by
  have c := card_le_tails words (B.take 10) words_length words_lt fun _ _ w s => stream_ext w fun _ _ => by rw [s]
  have b := tails_le 403 0
  generalize tails 403 0 = T at b c
  rw [card_bytes] at c
  have e : 256 ^ 10 * 65536 ^ 403 = 256 ^ 816 := by decide +kernel
  exact (unif_mass _).trans_le (mass_le Fintype.card_ne_zero ((chain' c (small_of b) e).trans_eq (card_bytes 816).symm))
end Rime.Mldsa87.Streamed
