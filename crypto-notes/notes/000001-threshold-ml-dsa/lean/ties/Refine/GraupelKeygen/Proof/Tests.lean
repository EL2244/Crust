import Refine.GraupelKeygen.Proof.Rounds
import Refine.GraupelKeygen.Statement.Joined
import Graupel.Keygen.Checks.Main
/-! # K1 to K5 give the tests of the model -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
omit X
open Finset
open _root_.Graupel.Keygen.Checks (count Upload Lengths Groups Key Shares Small digitSum groupWeight groupTotal OnPoly padded centred joined P')
open Common.Projection (ternary normSq)

namespace Join
/-! ## The tables -/
def seedRow : Kind → Bool | .Seed => true | _ => false
theorem seedRow_iff (k : Kind) : k = .Seed ↔ seedRow k = true := by cases k <;> simp [seedRow]
def offset' (r : ℕ) : ℕ := if seedRow (shape r).kind then 61440 * (51 + (shape r).number) else
  (((List.range r).filter fun i => !seedRow (shape i).kind).map fun i => (shape i).count).sum
theorem offset_is (r : ℕ) : offset r = offset' r := by
  unfold offset offset'
  simp only [seedRow_iff]
  split
  · rfl
  · rw [sum_filter, ← List.sum_toFinset _ (List.nodup_range.filter _), List.toFinset_filter, List.toFinset_range, sum_filter]
    exact sum_congr rfl fun i _ => by cases (shape i).kind <;> simp [seedRow]
theorem some_prime : ∀ b < 54, ∃ r < 72, offset' r / 61440 = b ∧ ∃ l : Fin 34, prime l ∈ (shape r).primes := by decide +kernel
theorem prime_big : ∀ l, 13009921 ≤ prime l := by decide +kernel
theorem fits : groups.Fits := fun (b : Fin 55) => by
  show 0 < boundSq b ∧ 16 * boundSq b ≤ (∏ l ∈ holds b, prime l) ^ 2
  have pos (l : Fin 34) : 1 ≤ prime l := le_trans (by norm_num) (prime_big l)
  by_cases h : b = 54
  · have : ({0, 1, 2} : Finset (Fin 34)) ⊆ holds b := fun l hl => by
      simp only [holds, h, if_true, mem_filter, mem_univ, true_and]; revert l; decide
    have := prod_le_prod_of_subset_of_one_le' (f := prime) this fun l _ _ => pos l
    have e : ∏ l ∈ ({0, 1, 2} : Finset (Fin 34)), prime l = 232798721 * 234572801 * 232207361 := by decide +kernel
    subst h
    refine ⟨by decide, le_trans (by decide +kernel) (Nat.pow_le_pow_left (e ▸ this) 2)⟩
  · have hb : b.val < 54 := by have := b.2; have : b.val ≠ 54 := fun e => h (Fin.ext e); omega
    obtain ⟨r, hr, e, l, hl⟩ := some_prime b hb
    have : l ∈ holds b := by simp only [holds, h, if_false, mem_filter, mem_univ, true_and]; exact ⟨r, hr, offset_is r ▸ e, hl⟩
    have := le_trans (prime_big l) (single_le_prod' (f := prime) (fun l _ => pos l) this)
    refine ⟨by unfold boundSq; split_ifs <;> norm_num, le_trans ?_ (Nat.pow_le_pow_left this 2)⟩
    unfold boundSq; split_ifs <;> norm_num
theorem target_rows : ∀ l, ∀ k < count l, target (onRows l k) = .rows l ∧ onRows l k < 182 := by
  have : ∀ l, ∀ k < count l, (match target (onRows l k) with | .rows l' => decide (l' = l) | _ => false) = true ∧ onRows l k < 182 := by
    decide +kernel
  intro l k hk
  obtain ⟨h, h'⟩ := this l k hk
  refine ⟨?_, h'⟩
  revert h; cases target (onRows l k) <;> simp
theorem target_key : ∀ k < 6, target (182 + k) = .key := by
  have : ∀ k < 6, (match target (182 + k) with | .key => true | _ => false) = true := by decide +kernel
  intro k hk; have h := this k hk; revert h; cases target (182 + k) <;> simp
theorem target_shares : ∀ l : Fin 6, ∀ k < 10, target (188 + 10 * l + k) = .shares l := by
  have : ∀ l : Fin 6, ∀ k < 10, (match target (188 + 10 * l + k) with | .shares l' => decide (l' = l) | _ => false) = true := by
    decide +kernel
  intro l k hk; have h := this l k hk; revert h; cases target (188 + 10 * l + k) <;> simp
theorem firstDigit_le {c j} (hc : c < 248) (hj : j < (target c).digits) : firstDigit c + j < 4364 := by
  have : firstDigit (c + 1) ≤ firstDigit 248 := sum_le_sum_of_subset (range_subset_range.2 hc)
  rw [firstDigit_end.2, firstDigit, sum_range_succ] at this
  unfold firstDigit; omega

/-! ## Sums over the long row -/
theorem sum_window {R : Type} [AddCommMonoid R] (N a n : ℕ) (h : a + n ≤ N) (g : ℕ → R) (hg : ∀ i < N, ¬ (a ≤ i ∧ i < a + n) → g i = 0) :
    ∑ i ∈ range N, g i = ∑ j : Fin n, g (a + j) := by
  rw [← sum_subset (s₁ := Ico a (a + n)) (fun i hi => by rw [mem_Ico] at hi; exact mem_range.2 (by omega))
    fun i hi hn => hg i (mem_range.1 hi) (mt mem_Ico.2 hn), sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, sum_range]
theorem sum_one (N j : ℕ) (h : j < N) (z : ℕ → Fp) : ∑ i ∈ range N, (if i = j then 1 else 0) * z i = z j := by
  simp [ite_mul, h]
theorem entry_fin (v : Public) (r : Fin 512) (j : Fin 61440) : v.entry U r j = ternary (v.bits U r j) := by
  unfold Public.entry; congr 2 <;> exact Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))
theorem cast_centred {n} (x : Fin n → Fp) (i) : ((centred (n := n) x i : ℤ) : Fp) = x i := ZMod.coe_valMinAbs (x i)
/-- The image of a short vector under its mask, modulo P. -/
theorem cast_image (v : Public) {n} (hn : n ≤ 61440) (x : Fin n → Fp) (o : Fin 512 → Fp) (r : Fin 512) :
    ((Projection.image (v.bits U) (padded (centred x)) (centred o) r : ℤ) : Fp) = ∑ j : Fin n, (v.entry U r j : Fp) * x j + o r := by
  unfold Projection.image
  rw [Int.cast_add, cast_centred, Int.cast_sum]
  refine congrArg₂ (· + ·) ?_ rfl
  let g (j : ℕ) : Fp := if h : j < n then (v.entry U r j : Fp) * x ⟨j, h⟩ else 0
  have e1 : ∀ j : Fin 61440, ((ternary (v.bits U r j) * padded (centred x) j : ℤ) : Fp) = g j := fun j => by
    simp only [g, Graupel.Keygen.Checks.padded, ← entry_fin]; split_ifs <;> simp [cast_centred]
  refine (Fintype.sum_congr _ _ e1).trans ((Fin.sum_univ_eq_sum_range g 61440).trans
    ((sum_window _ 0 n (by omega) g fun i _ hi => dif_neg (by omega)).trans (Fintype.sum_congr _ _ fun j => by simp [g])))
theorem short_iff {T a bound : ℕ} {forms : List Fp} {w : Fin 512 → ℤ} (h : ∀ r : Fin 512, forms.getD (a + r) 0 = (w r : Fp))
    (k : Public.Short T forms a bound) : 128 * normSq P' w ≤ 88 * T * bound := by
  unfold Public.Short Graupel.Keygen.Checks.lenSq at k
  simp only [h] at k
  exact k

variable {v : Public} {e : Errors} {z : ℕ → Fp} {H : Finset ℕ} {x : ℕ → ℕ → ZQ}
theorem form_masks (r : Fin 512) : v.form U z 1 (2 + r) = ∑ j : Fin 28672, (v.entry U r j : Fp) * z (At.m + j) + z (At.m2 + r) := by
  have hr := r.2
  unfold Public.form Public.factor
  simp only [show ¬ 2 + r.val < 2 by omega, show 2 + r.val < 514 by omega, show ¬ 514 ≤ 2 + r.val by omega, if_true, if_false, false_and,
    Nat.add_sub_cancel_left, add_mul, sum_add_distrib, sub_zero]
  rw [sum_one _ _ (by simp only [At.m2, At.long]; omega), add_comm, sum_window _ At.m 28672 (by norm_num) _ fun i _ hi => by rw [if_neg hi, zero_mul]]
  refine congrArg₂ (· + ·) (Fintype.sum_congr _ _ fun j => ?_) rfl
  rw [if_pos ⟨by omega, by have := j.2; simp only [At.m, At.m2]; omega⟩, Nat.add_sub_cancel_left]
theorem form_gamma (r : Fin 512) : v.form U z 1 (514 + r) = ∑ j : Fin 128, (v.entry U r j : Fp) *
    (z (At.gamma + j) - rounded j * z (At.a + j) - if j = 0 then 116906 else 0) + z (At.m3 + r) := by
  have hr := r.2
  unfold Public.form Public.factor
  simp only [show ¬ 514 + r.val < 2 by omega, show ¬ 514 + r.val < 514 by omega, show 514 + r.val < 1026 by omega, show 514 ≤ 514 + r.val by omega,
    if_true, if_false, and_self, Nat.add_sub_cancel_left, add_mul, sum_add_distrib]
  rw [sum_one _ _ (by simp only [At.m3, At.long]; omega)]
  have split (i : ℕ) : (if At.gamma ≤ i then (v.entry U r (i - At.gamma) : Fp) else if At.a ≤ i ∧ i < At.bits then
      ((-rounded (i - At.a) * v.entry U r (i - At.a) : ℤ) : Fp) else 0) * z i =
      (if At.gamma ≤ i then (v.entry U r (i - At.gamma) : Fp) * z i else 0) +
      if At.a ≤ i ∧ i < At.bits then ((-rounded (i - At.a) * v.entry U r (i - At.a) : ℤ) : Fp) * z i else 0 := by
    by_cases h : At.gamma ≤ i
    · rw [if_pos h, if_pos h, if_neg (by simp only [At.gamma, At.bits] at *; omega), add_zero]
    · rw [if_neg h, if_neg h, zero_add, ite_mul, zero_mul]
  simp only [split, sum_add_distrib]
  rw [sum_window _ At.gamma 128 (by norm_num) _ fun i hi hn => if_neg (by simp only [At.gamma, At.long] at *; omega),
    sum_window _ At.a 128 (by norm_num) _ fun i _ hn => if_neg hn]
  have e0 : ∑ j : Fin 128, (v.entry U r j : Fp) * (if j = 0 then 116906 else 0) = 1 * 116906 * v.entry U r 0 := by
    simp [mul_comm]
  simp only [mul_sub, sum_sub_distrib, e0]
  have e1 (j : Fin 128) : (if At.gamma ≤ At.gamma + j then (v.entry U r (At.gamma + j - At.gamma) : Fp) * z (At.gamma + j) else 0) =
      v.entry U r j * z (At.gamma + j) := by rw [if_pos (by omega), Nat.add_sub_cancel_left]
  have e2 (j : Fin 128) : (if At.a ≤ At.a + j ∧ At.a + j < At.bits then
      ((-rounded (At.a + j - At.a) * v.entry U r (At.a + j - At.a) : ℤ) : Fp) * z (At.a + j) else 0) =
      -(v.entry U r j * (rounded j * z (At.a + j))) := by
    rw [if_pos ⟨by omega, by have := j.2; simp only [At.a, At.bits]; omega⟩, Nat.add_sub_cancel_left]; push_cast; ring
  simp only [e1, e2, sum_neg_distrib]
  ring
theorem form_digit {c j} (hc : c < 248) (hj : j < (target c).digits) : v.form U z 1 (1026 + (firstDigit c + j)) =
    ∑ i ∈ range At.long, (v.digitAt U c j i : Fp) * z i + z (At.n + firstDigit c + j) := by
  have := firstDigit_le hc hj
  unfold Public.form Public.factor
  simp only [show ¬ 1026 + (firstDigit c + j) < 2 by omega, show ¬ 1026 + (firstDigit c + j) < 514 by omega,
    show ¬ 1026 + (firstDigit c + j) < 1026 by omega, if_false, and_false, Nat.add_sub_cancel_left, add_mul, sum_add_distrib, sub_zero,
    ofDigit_first hc hj]
  rw [sum_one _ _ (by simp only [At.n, At.long]; omega), add_comm, add_assoc]
theorem digit_zero' (j : ℕ) : digit 0 j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Graupel.Keygen.Checks.digit, Function.iterate_succ_apply]; exact ih

theorem joinedAt_eq {J : List Fp} {c n} (h : (target c).digits = n) :
    Public.joinedAt J c = joined fun j : Fin n => J.getD (firstDigit c + j) 0 := by subst h; rfl
/-- The digit sums of claim c, as the model forms them on values a and weights w that are those of the long row in other places. -/
theorem sums_eq {forms : List Fp} (ht : ∀ f, 2 ≤ f → f < 5390 → forms.getD f 0 = v.form U z 1 f) {c k} (hc : c < 248) (hk : target c = k)
    {ι : Type} [Fintype ι] (w : ι → ZMod k.p) (a : ι → ℤ) (h : ∀ g : ZMod k.p → Fp, g 0 = 0 →
      ∑ i ∈ range At.long, g ((v.weigh U c k).1 i) * z i = ∑ i, g (w i) * (a i : Fp)) :
    digitSum (P' := Moulin.P) w a (fun j => z (At.n + firstDigit c + j)) =
      fun j : Fin (Nat.clog 3 k.p) => (forms.drop 1026).getD (firstDigit c + j) 0 := by
  subst hk
  funext j
  have hj : j.val < (target c).digits := j.2
  have := firstDigit_le hc hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD, ht _ (by omega) (by omega), form_digit hc hj, digitSum]
  refine congrArg₂ (· + ·) ?_ rfl
  push_cast
  exact (h (fun y => (digit y.valMinAbs j : ℤ)) (by simp [digit_zero'])).symm
theorem small_of {T : ℕ} {J : List Fp} (hl : J.length = 4364) (h : ∀ y ∈ J, y.valMinAbs ^ 2 ≤ 183 * 2 ^ 70 * (T : ℤ)) {c n} (hc : c < 248)
    (hn : (target c).digits = n) : Graupel.Keygen.Checks.Small T fun j : Fin n => J.getD (firstDigit c + j) 0 := fun j => by
  have := firstDigit_le (j := j) hc (by rw [hn]; exact j.2)
  exact h _ (by show J.getD _ 0 ∈ J; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)

/-- A sum over the long row, cut into the secrets, the masks m and Γ. -/
theorem cut_long (g : ℕ → Fp) (h : ∀ i, At.bits ≤ i ∧ i < At.m ∨ At.m2 ≤ i ∧ i < At.gamma → g i = 0) : ∑ i ∈ range At.long, g i =
    ∑ i : Fin At.bits, g i + ∑ k : Fin 128, g (At.gamma + k) + ∑ i : Fin 28672, g (At.m + i) := by
  have a1 : ∑ i ∈ range At.long, g i = ∑ i ∈ range At.gamma, g i + ∑ k ∈ range 128, g (At.gamma + k) := sum_range_add g At.gamma 128
  have a2 : ∑ i ∈ range At.gamma, g i = ∑ i ∈ range At.bits, g i + ∑ k ∈ range 34062, g (At.bits + k) := sum_range_add g At.bits 34062
  have a3 := sum_window 34062 2 28672 (by norm_num) (fun k => g (At.bits + k)) fun i hi hn =>
    h _ (by simp only [At.bits, At.m, At.m2, At.gamma]; omega)
  have a4 : ∑ j : Fin 28672, g (At.bits + (2 + j)) = ∑ j : Fin 28672, g (At.m + j) :=
    Fintype.sum_congr _ _ fun j => congrArg g (by simp only [At.bits, At.m]; omega)
  rw [a1, a2, a3, a4, Fin.sum_univ_eq_sum_range g, Fin.sum_univ_eq_sum_range fun k => g (At.gamma + k)]
  ring
theorem cast_values (i : Fin At.bits ⊕ Fin 128) : (((upload U v e z H x).values i : ℤ) : Fp) = z (i.elim (·.val) (At.gamma + ·)) := by
  rcases i with i | k
  · exact ZMod.coe_valMinAbs (z i)
  · show (((rounded k * (z (At.a + k)).valMinAbs + if k = 0 then 116906 else 0) +
      centred (n := 128) (fun k => (z (At.gamma + k) - rounded k * z (At.a + k) - if k = 0 then 116906 else 0 : Fp)) k : ℤ) : Fp) = z (At.gamma + k)
    rw [Int.cast_add, cast_centred]
    push_cast
    ring

section rows
variable {l : Fin 34} {c : ℕ} {w : (Fin 55 → ZMod (prime l)) × (Fin 512 → ZMod (prime l))}
/-- A sum over the groups that hold the prime, cut into the 54 groups of rows and the tie. -/
theorem cut_groups (ha : ∀ b, l ∈ holds b → v.alpha U c l b = w.1 b) (g : Fin 55 → ZMod (prime l)) :
    ∑ b with l ∈ holds b, w.1 b * g b = ∑ b : Fin 54 with l ∈ holds b.castSucc, v.alpha U c l b.castSucc * g b.castSucc +
      v.alpha U c l 54 * g 54 := by
  rw [sum_filter, sum_filter, Fin.sum_univ_castSucc]
  congr 1
  · exact sum_congr rfl fun b _ => by split_ifs with h; rw [ha _ h]; rfl
  · show (if l ∈ holds 54 then _ else _) = _
    split_ifs with h
    · rw [ha _ h]; rfl
    · rw [Public.alpha, if_neg h, zero_mul]
theorem all_groups (ha : ∀ b, l ∈ holds b → v.alpha U c l b = w.1 b) (g : Fin 55 → ZMod (prime l)) :
    ∑ b with l ∈ holds b, w.1 b * g b = ∑ b, v.alpha U c l b * g b := by
  rw [sum_filter]
  exact sum_congr rfl fun b _ => by
    split_ifs with h
    · rw [ha _ h]
    · rw [Public.alpha, if_neg h, zero_mul]
theorem swap_image (β : Fin 512 → ZMod (prime l)) (f : Fin 61440 → ℤ) :
    ∑ r, β r * (Projection.image (v.bits U) f 0 r : ℤ) = ∑ j : Fin 61440, (∑ r, β r * v.entry U r j) * f j := by
  simp only [Projection.image, Pi.zero_apply, add_zero, Int.cast_sum, Int.cast_mul, mul_sum, sum_mul, entry_fin, mul_assoc]
  exact sum_comm
theorem pick_one {p : ℕ} (η : ℕ → ZMod p) (k : ℕ) (hk : k < 61440) (a : ℕ → ℤ) (Q : Fin 61440 → Prop) [DecidablePred Q] (h : ∀ j, Q j ↔ j.val = k) :
    ∑ j : Fin 61440, η j * ((if Q j then a j else 0 : ℤ) : ZMod p) = η k * a k := by
  rw [Fintype.sum_eq_single (⟨k, hk⟩ : Fin 61440) fun j hj => by rw [if_neg (fun e => hj (Fin.ext ((h j).1 e))), Int.cast_zero, mul_zero],
    if_pos ((h _).2 rfl)]
theorem weight_rows (hW : Weighs U v e) (ha : ∀ b, l ∈ holds b → v.alpha U c l b = w.1 b) (hb : v.beta U c l = w.2)
    (i : (Fin At.bits ⊕ Fin 128) ⊕ Fin 28672) : groupWeight (upload U v e z H x) (v.bits U) l w i =
      (v.weigh U c (.rows l)).1 (i.elim (Sum.elim Fin.val fun k => At.gamma + k.val) fun k => At.m + k.val) := by
  obtain ⟨h1, h2, -⟩ := hW l (fun i => ∑ r, v.beta U c l r * v.entry U r i) (v.alpha U c l)
  rcases i with (i | k) | i
  · show -∑ b : Fin 55 with l ∈ holds b, w.1 b * ∑ r, w.2 r * (Projection.image (v.bits U) (fun j => (upload U v e z H x).lin b j (.inl i)) 0 r : ℤ) = _
    simp only [← hb, swap_image, cut_groups ha, Public.weigh, Sum.elim_inl]
    have hi := i.2
    by_cases h : i.val < At.a
    · rw [dif_pos h, h1]
      have e1 (b : Fin 54) (j) : (upload U v e z H x).lin b.castSucc j (.inl i) = e.lin (.inl ⟨i, h⟩) b j := by
        simp only [upload, Fin.val_castSucc, b.2, dif_pos, h, Fin.eta]
      have e2 (j : Fin 61440) : (upload U v e z H x).lin (54 : Fin 55) j (.inl i) = 0 := if_neg (by omega)
      simp only [e1, e2, Int.cast_zero, mul_zero, sum_const_zero, add_zero]
    · rw [dif_neg h, if_pos hi]
      have e1 (b : Fin 54) (j) : (upload U v e z H x).lin b.castSucc j (.inl i) = 0 := by
        simp only [upload, Fin.val_castSucc, b.2, dif_pos, h, dif_neg, not_false_eq_true]
      have e2 (j : Fin 61440) : (upload U v e z H x).lin (54 : Fin 55) j (.inl i) = if i.val = At.a + j then weight j else 0 := rfl
      simp only [e1, e2, Int.cast_zero, mul_zero, sum_const_zero, zero_add]
      rw [pick_one (fun j => ∑ r, v.beta U c l r * (v.entry U r j : ZMod (prime l))) (i - At.a) (by simp only [At.a, At.bits] at *; omega) weight _
        fun j => by simp only [At.a, At.bits] at *; omega, mul_assoc]
  · show -∑ b : Fin 55 with l ∈ holds b, w.1 b * ∑ r, w.2 r * (Projection.image (v.bits U) (fun j => (upload U v e z H x).lin b j (.inr k)) 0 r : ℤ) = _
    have hk := k.2
    simp only [← hb, swap_image, cut_groups ha, Public.weigh, Sum.elim_inl, Sum.elim_inr]
    rw [dif_neg (by simp only [At.a, At.gamma]; omega), if_neg (by simp only [At.bits, At.gamma]; omega), if_neg (by simp only [At.m, At.gamma]; omega),
      if_neg (by simp only [At.m, At.gamma]; omega), if_neg (by simp only [At.m2, At.gamma]; omega), if_neg (by omega), Nat.add_sub_cancel_left,
      show Fin.ofNat 128 k.val = k from Fin.ext (Nat.mod_eq_of_lt hk), h2]
    have e1 (b : Fin 54) (j) : (upload U v e z H x).lin b.castSucc j (.inr k) = e.lin (.inr k) b j := by
      simp only [upload, Fin.val_castSucc, b.2, dif_pos, Fin.eta]
    have e2 (j : Fin 61440) : (upload U v e z H x).lin (54 : Fin 55) j (.inr k) = if k.val = j then -2 ^ 24 else 0 := rfl
    simp only [e1, e2]
    rw [pick_one (fun j => ∑ r, v.beta U c l r * (v.entry U r j : ZMod (prime l))) k (by omega) (fun _ => -2 ^ 24) _ fun j => eq_comm]
    push_cast
    ring
  · show ∑ b : Fin 55 with l ∈ holds b, w.1 b * ∑ r : Fin 512, w.2 r *
      ((if i.val = 512 * b + r then 1 else if b.val = 54 ∧ i.val = 512 * 55 + r then 2 ^ 16 else 0 : ℤ) : ZMod (prime l)) = _
    have hi := i.2
    simp only [← hb, all_groups ha, Public.weigh, Sum.elim_inr]
    rw [dif_neg (by simp only [At.a, At.m]; omega), if_neg (by simp only [At.bits, At.m]; omega), if_neg (by omega), Nat.add_sub_cancel_left]
    by_cases h : i.val < 55 * 512
    · rw [if_pos (by omega), Fintype.sum_eq_single (Fin.ofNat 55 (i / 512)) fun b hb' => ?_, Fintype.sum_eq_single (Fin.ofNat 512 i) fun r hr => ?_,
        if_pos (by simp only [Fin.val_ofNat]; omega), Int.cast_one, mul_one]
      · have := r.2
        rw [if_neg fun e => hr (Fin.ext (by simp only [Fin.val_ofNat] at *; omega)), if_neg (by omega), Int.cast_zero, mul_zero]
      · rw [sum_eq_zero fun r _ => ?_, mul_zero]
        have := r.2
        rw [if_neg fun e => hb' (Fin.ext (by simp only [Fin.val_ofNat]; omega)), if_neg (by omega), Int.cast_zero, mul_zero]
    · rw [if_neg (by omega), if_pos (by simp only [At.m, At.m2]; omega), Fintype.sum_eq_single (54 : Fin 55) fun b hb' => ?_,
        Fintype.sum_eq_single (Fin.ofNat 512 i) fun r hr => ?_, if_neg (by simp only [Fin.val_ofNat]; show ¬ _ = 512 * 54 + _; omega),
        if_pos ⟨rfl, by simp only [Fin.val_ofNat]; omega⟩, mul_assoc]
      · norm_num
      · have := r.2
        rw [if_neg (by show ¬ _ = 512 * 54 + _; omega), if_neg fun e => hr (Fin.ext (by simp only [Fin.val_ofNat]; omega)), Int.cast_zero, mul_zero]
      · rw [sum_eq_zero fun r _ => ?_, mul_zero]
        have := r.2; have := b.2
        rw [if_neg (by omega), if_neg fun e => hb' (Fin.ext e.1), Int.cast_zero, mul_zero]
theorem total_rows (hW : Weighs U v e) (ha : ∀ b, l ∈ holds b → v.alpha U c l b = w.1 b) (hb : v.beta U c l = w.2) :
    groupTotal (upload U v e z H x) (v.bits U) v.shown l w = (v.weigh U c (.rows l)).2 := by
  obtain ⟨-, -, h3⟩ := hW l (fun i => ∑ r, v.beta U c l r * v.entry U r i) (v.alpha U c l)
  show ∑ b : Fin 55 with l ∈ holds b, w.1 b * ∑ r, w.2 r * (v.shown b r - Projection.image (v.bits U) ((upload U v e z H x).ct b) 0 r : ℤ) = _
  simp only [← hb, Int.cast_sub, mul_sub, sum_sub_distrib, swap_image, Public.weigh]
  rw [all_groups ha, cut_groups ha, h3]
  have e1 (b : Fin 54) : (upload U v e z H x).ct b.castSucc = e.ct b := by simp only [upload, Fin.val_castSucc, b.2, dif_pos, Fin.eta]
  have e2 : (upload U v e z H x).ct (54 : Fin 55) = 0 := rfl
  simp only [e1, e2, Pi.zero_apply, Int.cast_zero, mul_zero, sum_const_zero, add_zero]
end rows

theorem tests : Tests := by
  refine ⟨fits, fun U v e z H x c T N forms y hW ⟨hb, hr, hk, hs⟩ hl ht hy k1 k2 k3 k4 k5 => ⟨⟨k1, ?_, ?_⟩, ?_, ?_, ?_⟩⟩
  · exact_mod_cast short_iff (fun r => by
      rw [ht _ (by omega) (by have := r.2; omega), form_masks, ← hb]
      exact (cast_image v (by norm_num) (fun j : Fin 28672 => z (At.m + j)) (fun r => z (At.m2 + r)) r).symm) k2
  · exact_mod_cast short_iff (fun r => by
      rw [ht _ (by omega) (by have := r.2; omega), form_gamma, ← hb]
      exact (cast_image v (by norm_num) (fun j : Fin 128 => z (At.gamma + j) - rounded j * z (At.a + j) - if j = 0 then 116906 else 0)
        (fun r => z (At.m3 + r)) r).symm) k3
  · intro l k
    obtain ⟨e1, e2⟩ := target_rows l k k.2
    obtain ⟨ha, hβ⟩ := hr l k
    have key := sums_eq (k := .rows l) ht (by omega) e1 (groupWeight (upload U v e z H x) c.1 l (c.2.1 l k))
      (Sum.elim (upload U v e z H x).values (centred (upload U v e z H x).mask)) fun g hg => by
        rw [cut_long _ fun i hi => by
          have : (v.weigh U (onRows l k) (.rows l)).1 i = 0 := by
            simp only [Public.weigh]
            rw [dif_neg (by simp only [At.a, At.bits, At.m2] at *; omega), if_neg (by simp only [At.bits, At.m2] at *; omega)]
            rcases hi with hi | hi
            · exact if_pos hi.2
            · rw [if_neg (by simp only [At.m, At.m2] at *; omega), if_neg (by simp only [At.m, At.m2] at *; omega), if_neg (by omega), if_pos hi.2]
          rw [this, hg, zero_mul], ← hb]
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Fintype.sum_congr _ _ fun i => ?_) (Fintype.sum_congr _ _ fun i => ?_))
          (Fintype.sum_congr _ _ fun i => ?_)
        · exact congrArg₂ (· * ·) (congrArg g (weight_rows hW ha hβ (.inl (.inl i))).symm) (cast_values (.inl i)).symm
        · exact congrArg₂ (· * ·) (congrArg g (weight_rows hW ha hβ (.inl (.inr i))).symm) (cast_values (.inr i)).symm
        · exact congrArg₂ (· * ·) (congrArg g (weight_rows hW ha hβ (.inr i)).symm) (ZMod.coe_valMinAbs (z (At.m + i))).symm
    have d : (target (onRows l k)).digits = Nat.clog 3 (prime l) := by rw [e1]; rfl
    have t := k4.2 _ (show onRows l k < 188 by omega)
    rw [joinedAt_eq d, e1, ← total_rows (z := z) (H := H) (x := x) hW ha hβ, hb] at t
    intro J
    have key : J = _ := key
    rw [key]
    exact ⟨small_of (by simp [hl]) k4.1 (by omega) d, t⟩
  · intro k
    have e1 := target_key k k.2
    have hk6 := k.2
    have key := sums_eq (k := .key) ht (by omega) e1 (fun i => ∑ r, c.2.2.1 k r * (upload U v e z H x).A r i)
      (upload U v e z H x).secret fun g hg => by
        rw [sum_window _ 0 At.bits (by norm_num) _ fun i _ hi => by
          simp only [Public.weigh]; rw [if_neg (by simp only [At.a, At.bits] at *; omega), hg, zero_mul]]
        refine Fintype.sum_congr _ _ fun i => ?_
        rw [zero_add, show (((upload U v e z H x).secret i : ℤ) : Fp) = z i from ZMod.coe_valMinAbs (z i)]
        refine congrArg₂ (· * ·) (congrArg g ?_) rfl
        simp only [Public.weigh, upload, hk]
        split_ifs <;> simp
    have d : (target (182 + k)).digits = Nat.clog 3 q := by rw [e1]; rfl
    have t := k4.2 _ (show 182 + k.val < 188 by omega)
    rw [joinedAt_eq d, e1] at t
    simp only [Public.weigh, hk] at t
    intro J
    have key : J = _ := key
    rw [key]
    exact ⟨small_of (by simp [hl]) k4.1 (by omega) d, t⟩
  · intro l k
    have e1 := target_shares l k k.2
    have hl6 := l.2; have hk10 := k.2
    have key := sums_eq (k := .shares l) ht (by omega) e1 (c.2.2.2 l k) (fun j => (upload U v e z H x).secret (groups.key j)) fun g hg => by
      rw [sum_window _ At.ok 15360 (by norm_num) _ fun i _ hi => by simp only [Public.weigh]; rw [if_neg hi, hg, zero_mul]]
      refine Fintype.sum_congr _ _ fun j => ?_
      have := j.2
      rw [show (((upload U v e z H x).secret (groups.key j) : ℤ) : Fp) = z (At.ok + j) from ZMod.coe_valMinAbs (z (At.ok + j))]
      simp only [Public.weigh]
      rw [if_pos ⟨by omega, by simp only [At.ok, At.g]; omega⟩, Nat.add_sub_cancel_left, hs]
    have d : (target (188 + 10 * l + k)).digits = Nat.clog 3 (primeQ l) := by rw [e1]; rfl
    obtain ⟨f, f1, f2, f3⟩ := k5 l k k.2
    rw [joinedAt_eq d, ← Fin.sum_univ_eq_sum_range fun j => v.drawn U (188 + 10 * l + k) (primeQ l) j * (v.opened (At.ok + j) : ZMod (primeQ l))] at f2
    simp only [hs] at f2
    intro β J
    have key : J = _ := key
    rw [key]
    refine ⟨small_of (by simp [hl]) k4.1 (by omega) d, f, f1, f2, fun i hi => ?_⟩
    refine (f3 i (hy i hi).1).trans (((hy i hi).2 l k k.2).trans ?_)
    rw [Public.listed,
      ← Fin.sum_univ_eq_sum_range fun j => v.drawn U (188 + 10 * l + k) (primeQ l) j * ((x i j).val : ZMod (primeQ l))]
    simp only [hs]
    rfl
end Join
end Refine.GraupelKeygen
