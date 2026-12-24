import Model.Reject.Words2
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo
open WordsAux

noncomputable def cv (f : Nat → Nat → ℝ) : Nat → Nat → ℝ
  | 0, m => iv (m = 0)
  | k + 1, m => sumTo (m + 1) (fun d => f k d / (fact d : ℝ) * cv f k (m - d))
theorem WordsAux.cv_succ (f : Nat → Nat → ℝ) (k m : Nat) :
    cv f (k + 1) m = sumTo (m + 1) (fun d => f k d / (fact d : ℝ) * cv f k (m - d)) := rfl

theorem WordsAux.split_top (n m : Nat) {F : List Nat → ℝ} (h : Sym F) :
    sumVec (n + 1) m F
      = sumTo (m + 1) (fun d => (choose m d : ℝ) * sumVec n (m - d) (fun w => F (List.replicate d n ++ w))) := by
  induction m generalizing F with
  | zero => rw [sumTo_succ, sumTo_zero, ch_zero, Noise.cast_one]; show F [] = 0 + 1 * F []; grind
  | succ m ih =>
    rw [sumVec_succ, sumTo_succ n, pascal2, ih (h.cons n), sumTo_congr (n := n) (fun x _ => ih (h.cons x)), sumTo_comm]
    congr 1
    · apply sumTo_congr; intro d hd
      rw [sumTo_mul_left, show m + 1 - d = (m - d) + 1 by omega, sumVec_succ]
      congr 1
      exact sumTo_congr (fun x _ => sumVec_congr (fun l _ _ => h _ _ List.perm_middle.symm))
    · exact sumTo_congr (fun d _ => by rw [show m + 1 - (d + 1) = m - d by omega]; rfl)

theorem WordsAux.fact_ne (d : Nat) : ((fact d : Nat) : ℝ) ≠ 0 := Noise.cast_ne (fact_pos d)

theorem words_eq_cv (f : Nat → Nat → ℝ) (k m : Nat) :
    sumVec k m (fun w => prodTo k (fun j => f j (w.count j))) = (fact m : ℝ) * cv f k m := by
  induction k generalizing m with
  | zero =>
    cases m with
    | zero => show (1 : ℝ) = ((1 : Nat) : ℝ) * iv (0 = 0); rw [iv_true rfl, Noise.cast_one]; grind
    | succ m => rw [sumVec_succ, sumTo_zero]; show _ = _ * iv (m + 1 = 0); rw [iv_false (by omega)]; grind
  | succ k ih =>
    rw [split_top k m (fun _ _ p => prodTo_congr (fun j _ => by rw [p.count_eq j])), cv_succ, ← sumTo_mul_left]
    apply sumTo_congr; intro d hd
    rw [sumVec_congr (G := fun w => f k d * prodTo k (fun j => f j (w.count j))) (fun w _ hw => by
      have c0 : w.count k = 0 := List.count_eq_zero.2 (fun hk => Nat.lt_irrefl _ (hw k hk))
      rw [prodTo_succ, List.count_append, List.count_replicate_self, c0, Nat.add_zero, CommSemiring.mul_comm]
      congr 1
      exact prodTo_congr (fun j hj => by
        rw [List.count_append, List.count_replicate, if_neg (by simp; omega), Nat.zero_add])),
      sumVec_mul_left, ih, ← choose_fact (m := m) (d := d) (by omega), Noise.cast_mul, Noise.cast_mul]
    have := fact_ne d
    grind

theorem cv_eq_zero (f : Nat → Nat → ℝ) (M k : Nat) (hf : ∀ j d, M < d → f j d = 0) {m : Nat} (hm : k * M < m) :
    cv f k m = 0 := by
  induction k generalizing m with
  | zero => exact iv_false (by omega)
  | succ k ih =>
    rw [cv_succ]
    apply sumTo_eq_zero; intro d _
    by_cases e : M < d
    · rw [hf k d e, Field.div_eq_mul_inv, Semiring.zero_mul, Semiring.zero_mul]
    · rw [ih (by rw [Nat.succ_mul] at hm; omega), Semiring.mul_zero]

theorem WordsAux.sum_extend {a b : Nat} (f : Nat → ℝ) (hab : a ≤ b) (h : ∀ i, a ≤ i → f i = 0) : sumTo b f = sumTo a f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [sumTo_split, sumTo_eq_zero (n := d) (fun i _ => h _ (by omega)), Semiring.add_zero]
theorem WordsAux.triangle (T : Nat) (a b : Nat → ℝ) :
    sumTo T (fun m => sumTo (m + 1) (fun d => a d * b (m - d))) = sumTo T (fun d => a d * sumTo (T - d) b) := by
  induction T with
  | zero => rw [sumTo_zero, sumTo_zero]
  | succ T ih =>
    rw [sumTo_succ T, ih, sumTo_congr (n := T + 1) (f := fun d => a d * sumTo (T + 1 - d) b)
      (g := fun d => a d * sumTo (T - d) b + a d * b (T - d))
      (fun d hd => by rw [show T + 1 - d = (T - d) + 1 by omega, sumTo_succ]; grind), sumTo_add,
      sumTo_succ T (fun d => a d * sumTo (T - d) b), Nat.sub_self, sumTo_zero]
    grind

theorem prod_eq_sum_cv (f : Nat → Nat → ℝ) (M k : Nat) (hf : ∀ j d, M < d → f j d = 0) :
    prodTo k (fun j => sumTo (M + 1) (fun d => f j d / (fact d : ℝ))) = sumTo (k * M + 1) (cv f k) := by
  induction k with
  | zero => rw [Nat.zero_mul, sumTo_succ, sumTo_zero]; show (1 : ℝ) = 0 + iv (0 = 0); rw [iv_true rfl]; grind
  | succ k ih =>
    have z : ∀ d, M + 1 ≤ d → f k d / (fact d : ℝ) = 0 := fun d hd => by
      rw [hf k d (by omega), Field.div_eq_mul_inv, Semiring.zero_mul]
    rw [prodTo_succ, ih, sumTo_congr (n := (k + 1) * M + 1) (fun m _ => cv_succ f k m),
      triangle _ (fun d => f k d / (fact d : ℝ)) (cv f k),
      sum_extend (a := M + 1) (b := (k + 1) * M + 1) _ (by rw [Nat.succ_mul]; omega)
        (fun d hd => by rw [z d hd, Semiring.zero_mul]), CommSemiring.mul_comm, ← sumTo_mul_right]
    exact sumTo_congr (fun d hd => by
      rw [sum_extend (a := k * M + 1) (b := (k + 1) * M + 1 - d) _ (by rw [Nat.succ_mul]; omega)
        (fun i hi => cv_eq_zero f M k hf (by omega))])

noncomputable def sumSub : Nat → Nat → (List Nat → ℝ) → ℝ
  | _, 0, F => F []
  | 0, _ + 1, _ => 0
  | n + 1, k + 1, F => sumSub n (k + 1) F + sumSub n k (fun J => F (n :: J))
def IsSub (n k : Nat) (J : List Nat) : Prop := J.length = k ∧ J.Nodup ∧ ∀ j ∈ J, j < n

theorem WordsAux.sub_zero (n : Nat) (F : List Nat → ℝ) : sumSub n 0 F = F [] := by cases n <;> rfl
theorem WordsAux.sub_nil (k : Nat) (F : List Nat → ℝ) : sumSub 0 (k + 1) F = 0 := rfl
theorem WordsAux.sub_succ (n k : Nat) (F : List Nat → ℝ) :
    sumSub (n + 1) (k + 1) F = sumSub n (k + 1) F + sumSub n k (fun J => F (n :: J)) := rfl
theorem WordsAux.isSub_nil (n : Nat) : IsSub n 0 [] := ⟨rfl, List.nodup_nil, fun _ h => nomatch h⟩
theorem WordsAux.isSub_up {n k : Nat} {J : List Nat} (h : IsSub n k J) : IsSub (n + 1) k J :=
  ⟨h.1, h.2.1, fun j hj => Nat.lt_succ_of_lt (h.2.2 j hj)⟩
theorem WordsAux.isSub_cons {n k : Nat} {J : List Nat} (h : IsSub n k J) : IsSub (n + 1) (k + 1) (n :: J) :=
  ⟨by rw [List.length_cons, h.1], List.nodup_cons.2 ⟨fun hn => Nat.lt_irrefl _ (h.2.2 n hn), h.2.1⟩, fun j hj => by
    rcases List.mem_cons.1 hj with e | e
    · omega
    · exact Nat.lt_succ_of_lt (h.2.2 j e)⟩

theorem sumSub_mono {n k : Nat} {F G : List Nat → ℝ} (h : ∀ J, IsSub n k J → F J ≤ G J) : sumSub n k F ≤ sumSub n k G := by
  induction n generalizing k F G with
  | zero =>
    cases k with
    | zero => exact h [] (isSub_nil 0)
    | succ k => exact Std.le_refl _
  | succ n ih =>
    cases k with
    | zero => exact h [] (isSub_nil _)
    | succ k =>
      have a := ih (k := k + 1) (fun J hJ => h J (isSub_up hJ))
      have b := ih (k := k) (F := fun J => F (n :: J)) (G := fun J => G (n :: J)) (fun J hJ => h _ (isSub_cons hJ))
      rw [sub_succ, sub_succ]; grind
theorem sumSub_congr {n k : Nat} {F G : List Nat → ℝ} (h : ∀ J, IsSub n k J → F J = G J) : sumSub n k F = sumSub n k G :=
  Std.le_antisymm (sumSub_mono (fun J hJ => by rw [h J hJ]; exact Std.le_refl _))
    (sumSub_mono (fun J hJ => by rw [h J hJ]; exact Std.le_refl _))
theorem comm_sumSub (n k : Nat) : Comm (sumSub n k) := by
  intro β E' hE F
  induction n generalizing k F with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => exact (lin_zero hE).symm
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [sub_succ]; rw [hE.add, ih (k + 1) F, ih k (fun J => F (n :: J))]
theorem pos_sumSub (n k : Nat) : Pos (sumSub n k) where
  add F G := by
    induction n generalizing k F G with
    | zero => cases k with
      | zero => rfl
      | succ k => simp only [sub_nil]; grind
    | succ n ih => cases k with
      | zero => rfl
      | succ k => simp only [sub_succ]; rw [ih, ih]; grind
  smul c F := by
    induction n generalizing k F with
    | zero => cases k with
      | zero => rfl
      | succ k => simp only [sub_nil]; grind
    | succ n ih => cases k with
      | zero => rfl
      | succ k => simp only [sub_succ]; rw [ih, ih]; grind
  mono _ _ h := sumSub_mono (fun J _ => h J)
theorem sumSub_const (n k : Nat) (c : ℝ) : sumSub n k (fun _ => c) = (choose n k : ℝ) * c := by
  induction n generalizing k with
  | zero => cases k with
    | zero => rw [sub_zero, ch_zero, Noise.cast_one, Semiring.one_mul]
    | succ k => rw [sub_nil, ch_lt (by omega), Noise.cast_zero, Semiring.zero_mul]
  | succ n ih => cases k with
    | zero => rw [sub_zero, ch_zero, Noise.cast_one, Semiring.one_mul]
    | succ k => rw [sub_succ, ih, ih, ch_succ, Noise.cast_add]; grind
theorem WordsAux.sub_lt {n k : Nat} (h : n < k) (F : List Nat → ℝ) : sumSub n k F = 0 := by
  induction n generalizing k F with
  | zero => cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih => cases k with
    | zero => omega
    | succ k => rw [sub_succ, ih (by omega), ih (by omega), Semiring.add_zero]

noncomputable def esym (n k : Nat) (a : Nat → ℝ) : ℝ := sumSub n k (fun J => prodTo k (fun t => a (J.getD t 0)))
theorem esym_zero (n : Nat) (a : Nat → ℝ) : esym n 0 a = 1 := sub_zero n _
theorem esym_succ (n k : Nat) (a : Nat → ℝ) : esym (n + 1) (k + 1) a = esym n (k + 1) a + a n * esym n k a := by
  unfold esym
  rw [sub_succ, ← (pos_sumSub n k).smul]
  congr 2; funext J
  rw [prodTo_succ']; rfl
theorem prod_one_add (n : Nat) (a : Nat → ℝ) : prodTo n (fun j => 1 + a j) = sumTo (n + 1) (fun k => esym n k a) := by
  induction n with
  | zero => rw [sumTo_succ, sumTo_zero, esym_zero, prodTo_zero]; grind
  | succ n ih =>
    have top : esym n (n + 1) a = 0 := sub_lt (by omega) _
    have e : sumTo (n + 1) (fun k => esym n (k + 1) a) + 1 = sumTo (n + 1) (fun k => esym n k a) := by
      rw [sumTo_succ n, top, sumTo_succ' n, esym_zero]; grind
    rw [prodTo_succ, ih, sumTo_succ' (n + 1), esym_zero, sumTo_congr (fun k _ => esym_succ n k a), sumTo_add,
      sumTo_mul_left]
    grind
theorem choose_le_pow (n k : Nat) : choose n k * fact k ≤ n ^ k := by
  induction k with
  | zero => rw [ch_zero]; exact Nat.le_refl 1
  | succ k ih =>
    rw [fact_succ, ← Nat.mul_assoc, choose_succ_right, Nat.pow_succ, Nat.mul_right_comm]
    exact Nat.mul_le_mul ih (Nat.sub_le n k)

end Rej
