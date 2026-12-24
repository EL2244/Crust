import Model.Reject.Words1
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo
open WordsAux

theorem WordsAux.ch_zero (n : Nat) : choose n 0 = 1 := by cases n <;> rfl
theorem WordsAux.ch_succ (n k : Nat) : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
theorem WordsAux.ch_lt : ∀ {n k : Nat}, n < k → choose n k = 0
  | _, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by rw [ch_succ, ch_lt (by omega), ch_lt (by omega)]
theorem WordsAux.succ_mul_choose : ∀ n k : Nat, (n + 1) * choose n k = choose (n + 1) (k + 1) * (k + 1)
  | 0, 0 => rfl
  | 0, k + 1 => by rw [ch_lt (n := 0) (by omega), ch_lt (n := 1) (by omega)]; omega
  | n + 1, 0 => by
    have := succ_mul_choose n 0
    rw [ch_succ (n + 1) 0, ch_zero] at *
    omega
  | n + 1, k + 1 => by
    have h1 := succ_mul_choose n k
    have h2 := succ_mul_choose n (k + 1)
    have h3 := ch_succ n k
    rw [ch_succ (n + 1) (k + 1)]
    generalize choose (n + 1) (k + 1) = X at *
    generalize choose (n + 1) (k + 1 + 1) = Y at *
    generalize choose n k = a at *
    generalize choose n (k + 1) = b at *
    subst h3
    grind
theorem WordsAux.choose_succ_right (n k : Nat) : choose n (k + 1) * (k + 1) = choose n k * (n - k) := by
  by_cases h : k ≤ n
  · have h1 := succ_mul_choose n k
    rw [ch_succ] at h1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show k + d - k = d by omega]
    generalize choose (k + d) k = a at *
    generalize choose (k + d) (k + 1) = b at *
    grind
  · rw [ch_lt (n := n) (k := k + 1) (by omega), ch_lt (n := n) (k := k) (by omega)]; omega
theorem WordsAux.fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl
theorem WordsAux.choose_fact {m d : Nat} (h : d ≤ m) : choose m d * fact d * fact (m - d) = fact m := by
  induction d with
  | zero => rw [ch_zero]; show 1 * 1 * fact m = _; omega
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 := choose_succ_right m d
    rw [show m - d = (m - (d + 1)) + 1 by omega, fact_succ] at h1
    rw [show m - d = (m - (d + 1)) + 1 by omega] at h2
    rw [fact_succ, ← h1]
    generalize m - (d + 1) = e at *
    calc choose m (d + 1) * ((d + 1) * fact d) * fact e = (choose m (d + 1) * (d + 1)) * (fact d * fact e) := by grind
      _ = choose m d * (e + 1) * (fact d * fact e) := by rw [h2]
      _ = _ := by grind
theorem WordsAux.choose_mul_sub (m r : Nat) : choose (m + 1) r * (m + 1 - r) = (m + 1) * choose m r := by
  rw [← choose_succ_right, succ_mul_choose]
theorem WordsAux.pascal2 (m : Nat) (g : Nat → ℝ) :
    sumTo (m + 1 + 1) (fun r => (choose (m + 1) r : ℝ) * g r)
      = sumTo (m + 1) (fun r => (choose m r : ℝ) * g r) + sumTo (m + 1) (fun r => (choose m r : ℝ) * g (r + 1)) := by
  have e : sumTo (m + 1 + 1) (fun r => (choose m r : ℝ) * g r) = sumTo (m + 1) (fun r => (choose m r : ℝ) * g r) := by
    rw [sumTo_succ (m + 1), ch_lt (n := m) (k := m + 1) (by omega), Noise.cast_zero]; grind
  rw [← e, sumTo_succ' (m + 1), sumTo_succ' (m + 1), ch_zero, ch_zero,
    sumTo_congr (g := fun r => (choose m (r + 1) : ℝ) * g (r + 1) + (choose m r : ℝ) * g (r + 1))
      (fun r _ => by rw [ch_succ, Noise.cast_add]; grind), sumTo_add]
  grind

theorem poly_congr (v : ℝ) (n m : Nat) {φ ψ : List Nat → ℝ} {y y' : Nat → ℝ}
    (h : ∀ w, w.length = m → (∀ i ∈ w, i < n) → φ w = ψ w) (hy : ∀ i, i < n → y i = y' i) :
    poly v n m φ y = poly v n m ψ y' :=
  sumVec_congr (fun w h1 h2 => by rw [h w h1 h2, W_congr v n w hy])
theorem WordsAux.poly_sumTo (v : ℝ) (n m k : Nat) (c : Nat → ℝ) (φ : Nat → List Nat → ℝ) (y : Nat → ℝ) :
    poly v n m (fun u => sumTo k (fun t => c t * φ t u)) y = sumTo k (fun t => c t * poly v n m (φ t) y) := by
  unfold poly
  simp only [← sumVec_mul_left]
  rw [← vec_sumTo]
  apply sumVec_congr; intro w _ _
  rw [← sumTo_mul_right]; exact sumTo_congr (fun t _ => by grind)

theorem poly_succ (v : ℝ) (n m : Nat) {φ : List Nat → ℝ} (h : Sym φ) (y : Nat → ℝ) :
    poly v n (m + 1) φ y = sumTo n (fun j => y j * poly v n m (fun u => φ (j :: u)) y)
      - (m : ℝ) * v * sumTo n (fun j => poly v n (m - 1) (fun u => φ (j :: j :: u)) y) := by
  rw [← sumTo_mul_left, ← sumTo_sub]
  unfold poly
  rw [sumVec_succ]
  apply sumTo_congr; intro j hj
  have e : sumVec n m (fun l => φ (j :: l) * W v n (j :: l) y)
      = y j * sumVec n m (fun w => φ (j :: w) * W v n w y)
        + -v * sumVec n m (fun w => (w.count j : ℝ) * (φ (j :: w) * W v n (w.erase j) y)) := by
    rw [← sumVec_mul_left, ← sumVec_mul_left, ← sumVec_add]
    exact sumVec_congr (fun l _ _ => by rw [W_cons v hj]; grind)
  rw [e]
  cases m with
  | zero => rw [sumVec_zero n (fun w => (w.count j : ℝ) * _), List.count_nil, Noise.cast_zero]; grind
  | succ m =>
    have s : Sym (fun w => φ (j :: w) * W v n (w.erase j) y) :=
      (h.cons j).mul (fun _ _ p => W_perm v n (p.erase j) y)
    rw [sum_count hj m s, cast_succ, Nat.add_sub_cancel]
    simp only [List.erase_cons_head]
    grind

theorem poly_rot (v : ℝ) {n k : Nat} {A : Nat → Nat → ℝ} (hA : Orth n k A) (m : Nat) {φ : List Nat → ℝ} (h : Sym φ)
    (y : Nat → ℝ) : poly v k m φ (tmul n A y) = poly v n m (hat k A φ) y := by
  induction m using Nat.strongRecOn generalizing φ with
  | _ m ih =>
  cases m with
  | zero => unfold poly; rw [sumVec_zero, sumVec_zero, W_nil, W_nil]; rfl
  | succ m =>
    have one : ∀ (ψ : List Nat → ℝ) (i : Nat), (fun u => hat k A ψ (i :: u))
        = fun u => sumTo k (fun j => A i j * hat k A (fun u => ψ (j :: u)) u) := fun ψ i => by
      funext u; exact hat_sumTo k A k (A i) (fun j u => ψ (j :: u)) u
    rw [poly_succ v k m h, poly_succ v n m (h.hat k A),
      sumTo_congr (n := k) (fun j _ => by rw [ih m (by omega) (h.cons j)]),
      sumTo_congr (n := k) (f := fun j => poly v k (m - 1) (fun u => φ (j :: j :: u)) (tmul n A y))
        (fun j _ => ih (m - 1) (by omega) ((h.cons j).cons j))]
    congr 1
    · simp only [one φ, poly_sumTo]
      unfold tmul
      simp only [← sumTo_mul_left, ← sumTo_mul_right]
      rw [sumTo_comm]
      exact sumTo_congr (fun i _ => sumTo_congr (fun j _ => by grind))
    · congr 1
      rw [← orth_sum hA (fun j j' => poly v n (m - 1) (hat k A (fun u => φ (j :: j' :: u))) y)]
      apply sumTo_congr; intro i _
      have two : (fun u => hat k A φ (i :: i :: u)) = fun u => sumTo k (fun j' => A i j' *
          sumTo k (fun j => A i j * hat k A (fun u => φ (j :: j' :: u)) u)) := by
        funext u
        rw [hat_cons, congrFun (one (contr k (A i) φ) i) u]
        exact sumTo_congr (fun j' _ => by
          rw [← hat_sumTo k A k (A i) (fun j u => φ (j :: j' :: u)) u]; rfl)
      rw [two, poly_sumTo]
      exact sumTo_congr (fun j' _ => by rw [poly_sumTo])

noncomputable def contrPow (n : Nat) (a : Nat → ℝ) : Nat → (List Nat → ℝ) → List Nat → ℝ
  | 0, φ => φ
  | r + 1, φ => contr n a (contrPow n a r φ)
theorem WordsAux.sym_contrPow {φ : List Nat → ℝ} (h : Sym φ) (n : Nat) (a : Nat → ℝ) (r : Nat) : Sym (contrPow n a r φ) := by
  induction r with
  | zero => exact h
  | succ r ih => exact ih.contr n a
theorem WordsAux.contrPow_cons {φ : List Nat → ℝ} (h : Sym φ) (n : Nat) (a : Nat → ℝ) (r j : Nat) :
    contrPow n a r (fun u => φ (j :: u)) = fun u => contrPow n a r φ (j :: u) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext u
    show contr n a (contrPow n a r (fun u => φ (j :: u))) u = contr n a (contrPow n a r φ) (j :: u)
    rw [ih]
    exact sumTo_congr (fun t _ => congrArg (a t * ·) (sym_contrPow h n a r _ _ (List.Perm.swap t j u)))

theorem poly_shift (v : ℝ) (n m : Nat) {φ : List Nat → ℝ} (h : Sym φ) (y δ : Nat → ℝ) :
    poly v n m φ (fun i => y i + δ i)
      = sumTo (m + 1) (fun r => (choose m r : ℝ) * poly v n (m - r) (contrPow n δ r φ) y) := by
  induction m using Nat.strongRecOn generalizing φ with
  | _ m ih =>
  cases m with
  | zero =>
    rw [sumTo_succ, sumTo_zero, ch_zero, Noise.cast_one]
    unfold poly; rw [sumVec_zero, sumVec_zero, W_nil, W_nil]
    show _ = 0 + 1 * (φ [] * 1); grind
  | succ m =>
    let a : Nat → ℝ := fun r => sumTo n (fun j => y j * poly v n (m - r) (fun u => contrPow n δ r φ (j :: u)) y)
    let b : Nat → ℝ := fun r => sumTo n (fun j => poly v n (m - r - 1) (fun u => contrPow n δ r φ (j :: j :: u)) y)
    let c : Nat → ℝ := fun r => poly v n (m - r) (contrPow n δ (r + 1) φ) y
    have rhs : sumTo (m + 1 + 1) (fun r => (choose (m + 1) r : ℝ) * poly v n (m + 1 - r) (contrPow n δ r φ) y)
        = sumTo (m + 1) (fun r => (choose m r : ℝ) * (a r - ((m - r : Nat) : ℝ) * v * b r))
          + sumTo (m + 1) (fun r => (choose m r : ℝ) * c r) := by
      rw [pascal2]
      congr 1
      · exact sumTo_congr (fun r hr => by
          rw [show m + 1 - r = (m - r) + 1 by omega, poly_succ v n (m - r) (sym_contrPow h n δ r)])
      · exact sumTo_congr (fun r _ => by rw [show m + 1 - (r + 1) = m - r by omega])
    have l1 : sumTo n (fun j => (y j + δ j) * poly v n m (fun u => φ (j :: u)) (fun i => y i + δ i))
        = sumTo (m + 1) (fun r => (choose m r : ℝ) * a r) + sumTo (m + 1) (fun r => (choose m r : ℝ) * c r) := by
      rw [sumTo_congr (fun j _ => by rw [ih m (by omega) (h.cons j), ← sumTo_mul_left]), sumTo_comm, ← sumTo_add]
      apply sumTo_congr; intro r _
      have hc : c r = sumTo n (fun j => δ j * poly v n (m - r) (fun u => contrPow n δ r φ (j :: u)) y) :=
        poly_sumTo v n (m - r) n δ (fun j u => contrPow n δ r φ (j :: u)) y
      rw [hc, ← sumTo_mul_left, ← sumTo_mul_left, ← sumTo_add]
      exact sumTo_congr (fun j _ => by rw [contrPow_cons h]; grind)
    have l2 : (m : ℝ) * sumTo n (fun j => poly v n (m - 1) (fun u => φ (j :: j :: u)) (fun i => y i + δ i))
        = sumTo (m + 1) (fun r => (choose m r : ℝ) * ((m - r : Nat) : ℝ) * b r) := by
      cases m with
      | zero => rw [sumTo_succ, sumTo_zero, Noise.cast_zero]; grind
      | succ m =>
        rw [sumTo_succ (m + 1), Nat.sub_self, Noise.cast_zero, Nat.add_sub_cancel,
          sumTo_congr (n := n) (fun j _ => ih m (by omega) ((h.cons j).cons j)), sumTo_comm, ← sumTo_mul_left,
          Semiring.mul_zero, Semiring.zero_mul, Semiring.add_zero]
        apply sumTo_congr; intro r _
        rw [← Noise.cast_mul, choose_mul_sub, Noise.cast_mul, sumTo_mul_left, Semiring.mul_assoc]
        congr 2
        exact sumTo_congr (fun j _ => by
          rw [contrPow_cons (h.cons j), contrPow_cons h, show m + 1 - r - 1 = m - r by omega])
    rw [rhs, poly_succ v n m h, l1, CommSemiring.mul_comm (m : ℝ) v, Semiring.mul_assoc, l2, ← sumTo_mul_left,
      sumTo_congr (n := m + 1) (f := fun r => (choose m r : ℝ) * (a r - ((m - r : Nat) : ℝ) * v * b r))
        (g := fun r => (choose m r : ℝ) * a r - v * ((choose m r : ℝ) * ((m - r : Nat) : ℝ) * b r)) (fun r _ => by grind),
      sumTo_sub]
    grind

end Rej
