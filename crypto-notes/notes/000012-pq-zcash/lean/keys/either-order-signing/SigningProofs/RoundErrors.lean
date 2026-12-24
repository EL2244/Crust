import ProbabilityFramework.RandomOracleFramework
import Mathlib
/-! Round errors in general form: coins read through a map φ, root counts,
    tensor and eq folds, and the message forms. -/
namespace EitherOrderSigning.Round
open DecisionTreeGames Polynomial Finset Classical
variable {C F : Type} [Fintype C] [Nonempty C]
theorem avg_le {Ω : Type} [Fintype Ω] [Nonempty Ω] {f : Ω → ℝ} {c} (h : ∀ a, f a ≤ c) : avg f ≤ c := (avg_mono h).trans_eq (avg_const c)
theorem ind_le (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
theorem step_le {Ω : Type} [Fintype Ω] [Nonempty Ω] (B : Ω → Prop) (f : Ω → ℝ) {ε δ : ℝ} (h0 : 0 ≤ δ) (hB : Pr B ≤ ε)
    (f1 : ∀ a, f a ≤ 1) (h : ∀ a, ¬ B a → f a ≤ δ) : avg f ≤ ε + δ :=
  (avg_mono (g := fun a => ind (B a) + δ) fun a => by
    by_cases b : B a
    · rw [ind_pos b]; linarith [f1 a]
    · rw [ind_neg b, zero_add]; exact h a b).trans (by rw [avg_add, avg_const]; exact add_le_add_left hB _)
/-- a set of d values is met with chance at most ε -/
def Hit (φ : C → F) (d : ℕ) (ε : ℝ) : Prop := ∀ S : Finset F, S.card ≤ d → Pr (fun c => φ c ∈ S) ≤ ε
omit [Nonempty C] in
theorem hit_of {φ : C → F} {T : Type} (g : C → T) (S' : Finset F → Finset T) (inj : Function.Injective g) (m : ∀ S c, φ c ∈ S → g c ∈ S' S)
    {d} {n : ℕ} (h : ∀ S, S.card ≤ d → (S' S).card ≤ n) : Hit φ d (n / Fintype.card C) := fun S l => by
  rw [Pr_eq]; gcongr
  exact (card_le_card_of_injOn g (fun c q => m S c (by simpa using q)) inj.injOn).trans (h S l)
omit [Nonempty C] in
theorem hit_inj {φ : C → F} (h : Function.Injective φ) (d) : Hit φ d (d / Fintype.card C) := hit_of φ id h (fun _ _ => id) fun _ => id
/-- a coin word read mod M in F_(M-1) (M = 2^127): d roots err (d + 1) / M -/
theorem hit_l (l d : ℕ) : Hit (fun c : Fin (2 * (l + 2)) => ((c.val % (l + 2) : ℕ) : ZMod (l + 1))) d ((d + 1) / (l + 2)) := by
  have := hit_of (φ := fun c : Fin (2 * (l + 2)) => ((c.val % (l + 2) : ℕ) : ZMod (l + 1))) (fun c => (c.val / (l + 2), c.val % (l + 2)))
    (fun S => range 2 ×ˢ insert (l + 1) (S.image ZMod.val)) (fun a b e => Fin.ext (Nat.ext_div_mod (congrArg Prod.fst e) (congrArg Prod.snd e)))
    (fun S c m => by
      have := Nat.mod_lt c.val (show 0 < l + 2 by omega)
      refine mem_product.2 ⟨mem_range.2 (Nat.div_lt_of_lt_mul (by have := c.2; omega)), mem_insert.2 ((Classical.em _).imp_right fun n => ?_)⟩
      exact mem_image.2 ⟨_, m, ZMod.val_cast_of_lt (by omega)⟩) (d := d) (n := 2 * (d + 1)) fun S h => by
      have := card_insert_le (l + 1) (S.image ZMod.val); have := card_image_le (s := S) (f := ZMod.val)
      rw [card_product, card_range]; omega
  convert this using 1; simp; field_simp
variable [CommRing F] [IsDomain F] {φ : C → F} {d : ℕ} {ε : ℝ}
omit [Nonempty C] in
theorem root_le (h : Hit φ d ε) {p q : F[X]} (ne : p ≠ q) (a : p.natDegree ≤ d) (b : q.natDegree ≤ d) :
    Pr (fun c => p.eval (φ c) = q.eval (φ c)) ≤ ε :=
  (Pr_mono fun c e => by simp [sub_ne_zero.2 ne, e]).trans (h (p - q).roots.toFinset ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans ((natDegree_sub_le ..).trans (max_le a b)))))
omit [Nonempty C] in
/-- the switch and the lift: two polynomials that stay apart under a ring map -/
theorem root_map {R} [CommRing R] (g : R →+* F) (h : Hit φ d ε) {p q : R[X]} {i} (ne : g (p.coeff i) ≠ g (q.coeff i))
    (a : p.natDegree ≤ d) (b : q.natDegree ≤ d) : Pr (fun c => p.eval₂ g (φ c) = q.eval₂ g (φ c)) ≤ ε := by
  simpa only [eval_map] using root_le h (p := p.map g) (q := q.map g) (fun e => ne (by simpa using congrArg (·.coeff i) e))
    (natDegree_map_le.trans a) (natDegree_map_le.trans b)
omit [Nonempty C] in
/-- closing checks, eq and affine folds: one root -/
theorem line (h : Hit φ 1 ε) {a b a' b' : F} (ne : (a, b) ≠ (a', b')) :
    Pr (fun c => (1 - φ c) * a + φ c * b = (1 - φ c) * a' + φ c * b') ≤ ε := by
  have dg : ∀ a b : F, ((1 - X) * Polynomial.C a + X * Polynomial.C b).natDegree ≤ 1 := fun a b => by compute_degree
  simpa only [eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_C] using root_le h (fun e => ne (Prod.ext (by simpa using congrArg (eval 0) e) (by simpa using congrArg (eval 1) e))) (dg a b) (dg a' b')

def mle : (n : ℕ) → ((Fin n → Bool) → F) → (Fin n → F) → F
  | 0, T, _ => T Fin.elim0
  | n + 1, T, x => mle n (fun b => (1 - x 0) * T (Fin.cons false b) + x 0 * T (Fin.cons true b)) (Fin.tail x)
omit [IsDomain F] in
theorem mle_eq (n) : ∀ T (x : Fin n → F), mle n T x = ∑ b, (∏ t, if b t then x t else 1 - x t) * T b := by
  induction n with
  | zero => intro T x; simp [mle]; congr 1
  | succ n ih =>
    intro T x
    rw [mle, ih, ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, sum_comm]
    exact sum_congr rfl fun b _ => by simp [Fin.prod_univ_succ, Fin.consEquiv, Fin.tail]; ring
/-- EQ-SUM: a nonzero table keeps a nonzero eq-sum but for one root a coin -/
theorem eqsum (h : Hit φ 1 ε) (e0 : 0 ≤ ε) (n) : ∀ T ≠ 0, Pr (fun c : Fin n → C => mle n T (fun t => φ (c t)) = 0) ≤ n * ε := by
  induction n with
  | zero => exact fun T ne => avg_le fun c => by rw [ind_neg fun e => ne (funext fun b => (congrArg T (Subsingleton.elim ..)).trans e)]; simp
  | succ n ih =>
    intro T ne
    obtain ⟨b, nb⟩ := Function.ne_iff.1 ne
    have : Pr (fun c : Fin (n + 1) → C => mle (n + 1) T (fun t => φ (c t)) = 0) = avg fun a => Pr fun c : Fin n → C =>
        mle n (fun b => (1 - φ a) * T (Fin.cons false b) + φ a * T (Fin.cons true b)) (fun t => φ (c t)) = 0 := by
      simp only [Pr, avg]
      rw [← (Fin.consEquiv fun _ => C).sum_comp, Fintype.sum_prod_type, ← sum_div, div_div]
      congr 1; simp [pow_succ]
    rw [this]
    refine (step_le _ _ (by positivity) (line h (a := T (Fin.cons false (Fin.tail b))) (b := T (Fin.cons true (Fin.tail b))) (a' := 0) (b' := 0)
      fun e => nb ?_) (fun _ => avg_le fun _ => ind_le _) fun a q => ih _ fun e => q (by simpa using congrFun e (Fin.tail b))).trans_eq (by push_cast; ring)
    rw [← Fin.cons_self_tail b]; cases b 0
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
/-- one tensor factor of coins keeps a nonzero array nonzero but for one value -/
theorem lin1 {ι κ : Type} [Fintype ι] (inj : Function.Injective φ) (E : ι → κ → F) (ne : ∃ i k, E i k ≠ 0) :
    Pr (fun c : ι → C => ∀ k, ∑ i, φ (c i) * E i k = 0) ≤ 1 / Fintype.card C := by
  obtain ⟨i, k, ne⟩ := ne
  rw [Pr, avg_resample (· i) (Function.update · i) (by simp) (by simp)]
  refine avg_le fun c => le_trans (Pr_mono fun a e => ?_) ((root_le (hit_inj inj 1) (p := X * Polynomial.C (E i k))
    (q := Polynomial.C (-∑ j ∈ univ.erase i, φ (c j) * E j k)) (fun e => ne (by
      simpa only [coeff_X_mul, coeff_C_zero, coeff_C_succ] using congrArg (·.coeff (0 + 1)) e)) (by compute_degree) (by compute_degree!)).trans_eq (by simp))
  have := e k
  rw [← add_sum_erase _ _ (mem_univ i), Function.update_self, sum_congr rfl fun j m => by rw [Function.update_of_ne (ne_of_mem_erase m)]] at this
  simpa only [eval_mul, eval_X, eval_C] using eq_neg_of_add_eq_zero_left this
/-- four tensor factors -/
theorem lin4 {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L] (inj : Function.Injective φ) (E : I → J → K → L → F)
    (ne : ∃ i j k l, E i j k l ≠ 0) : (avg fun a : I → C => avg fun b : J → C => avg fun c : K → C => Pr fun e : L → C =>
      ∑ l, φ (e l) * ∑ k, φ (c k) * ∑ j, φ (b j) * ∑ i, φ (a i) * E i j k l = 0) ≤ 4 / Fintype.card C := by
  have p : (0 : ℝ) ≤ 1 / Fintype.card C := by positivity
  obtain ⟨i, j, k, l, ne⟩ := ne
  refine (step_le _ _ (by positivity) (lin1 inj (fun i (y : J × K × L) => E i y.1 y.2.1 y.2.2) ⟨i, (j, k, l), ne⟩)
    (fun _ => avg_le fun _ => avg_le fun _ => avg_le fun _ => ind_le _) fun a q => step_le _ _ (by positivity)
      (lin1 inj (fun j (y : K × L) => ∑ i, φ (a i) * E i j y.1 y.2) (by simpa using q)) (fun _ => avg_le fun _ => avg_le fun _ => ind_le _)
      fun b q => step_le _ _ p (lin1 inj (fun k l => ∑ j, φ (b j) * ∑ i, φ (a i) * E i j k l) (by simpa using q))
        (fun _ => avg_le fun _ => ind_le _) fun c q => ?_).trans_eq (by ring)
  simpa [Pr] using lin1 inj (fun l (_ : Unit) => ∑ k, φ (c k) * ∑ j, φ (b j) * ∑ i, φ (a i) * E i j k l) (by simpa using q)

/-! message forms -/
omit [IsDomain F]
/-- E_n(z) and crd(c): the verifier's update is a polynomial of degree n with (1 + z) q(0) + z q(1) = v -/
theorem En [CharP F 2] (n : ℕ) (h : ℕ → F) (v z : F) : ∃ q : F[X], q.natDegree ≤ n ∧ (∀ x, q.eval x = v + ∑ j ∈ range n, (x ^ (j + 1) + z) * h j) ∧
    (1 + z) * q.eval 0 + z * q.eval 1 = v := by
  have e : ∀ x, (Polynomial.C v + ∑ j ∈ range n, (X ^ (j + 1) + Polynomial.C z) * Polynomial.C (h j)).eval x =
      v + ∑ j ∈ range n, (x ^ (j + 1) + z) * h j := fun x => by simp [eval_finset_sum]
  refine ⟨_, (natDegree_add_le ..).trans (max_le (by simp) (natDegree_sum_le_of_forall_le _ _ fun j m => ?_)), e, ?_⟩
  · have := mem_range.1 m; compute_degree; omega
  · simp only [e, zero_pow (Nat.succ_ne_zero _), one_pow, zero_add, ← mul_sum]
    linear_combination (z * v + (1 + z) * z * ∑ j ∈ range n, h j) * (CharTwo.two_eq_zero (R := F))
/-- merged: the factor e(X) moves the host's weights (1 + r, r) to the lane's (1 + z, z) -/
theorem merged {K} [Field K] [CharP K 2] (r z g0 g1 : K) (z0 : z ≠ 0) (z1 : 1 + z ≠ 0) : let e x := (1 + r) * (1 + x) / (1 + z) + r * x / z
    (1 + z) * (g0 * e 0) + z * (g1 * e 1) = (1 + r) * g0 + r * g1 ∧ (e 0 ≠ 0 ∨ e 1 ≠ 0) := by
  intro e
  have a : e 0 = (1 + r) / (1 + z) := by simp [e]
  have b : e 1 = r / z := by simp [e, CharTwo.add_self_eq_zero]
  rw [a, b]
  exact ⟨by field_simp, (Classical.em (r = 0)).imp (fun q => by simp [q, z1]) fun q => div_ne_zero q z0⟩
/-- value messages: the weights y^(a+1), and y eq((y^2, y^4); k), are independent and have no constant term -/
theorem values (n : ℕ) (e : F) (f : Fin n → F) (h : Polynomial.C e + ∑ a, X ^ (a.val + 1) * Polynomial.C (f a) = 0) : e = 0 ∧ f = 0 :=
  ⟨by simpa using congrArg (·.coeff 0) h, funext fun a => by
    simpa [coeff_C, coeff_X_pow, Fin.val_inj] using congrArg (·.coeff (a + 1)) h⟩
theorem values4 (e a b c f : F) (h : Polynomial.C e + X * ((1 + X ^ 2) * (1 + X ^ 4) * Polynomial.C a + X ^ 2 * (1 + X ^ 4) * Polynomial.C b +
    (1 + X ^ 2) * X ^ 4 * Polynomial.C c + X ^ 2 * X ^ 4 * Polynomial.C f) = 0) : e = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 ∧ f = 0 := by
  obtain ⟨p, q⟩ := values 7 e ![a, 0, a + b, 0, a + c, 0, a + b + c + f] (by rw [← h]; simp [Fin.sum_univ_succ]; ring)
  have q0 : a = 0 := congrFun q 0
  have q2 : a + b = 0 := congrFun q 2
  have q4 : a + c = 0 := congrFun q 4
  have q6 : a + b + c + f = 0 := congrFun q 6
  simp_all
end EitherOrderSigning.Round
#print axioms EitherOrderSigning.Round.hit_l
#print axioms EitherOrderSigning.Round.root_map
#print axioms EitherOrderSigning.Round.eqsum
#print axioms EitherOrderSigning.Round.mle_eq
#print axioms EitherOrderSigning.Round.lin4
#print axioms EitherOrderSigning.Round.En
#print axioms EitherOrderSigning.Round.merged
#print axioms EitherOrderSigning.Round.values4
