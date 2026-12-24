import RegisteredClaims.CompressedRunEquivalence
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
/-! Lemma 5 of ledger-registered-claims, the joint law of an algorithm's output and the database, and the sum over
classical queries in Theorem 1(a). -/
namespace HashProofs.CompressedOracleModel
open Finset Function
open scoped BigOperators
variable {X Y H O : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]

section quantum
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype O]

/-- A quantum algorithm: an initial state, steps that each end in a query, and a measurement with outcomes in O. -/
structure Alg (X Y H O : Type*) [Fintype X] [Fintype O] [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  φ : X → H
  steps : List (Step X Y H)
  M : O → (X → H) →ₗ[ℝ] (X → H)
  hφ : ∑ x, ‖φ x‖ ^ 2 ≤ 1
  hA : ∀ s ∈ steps, ∀ ψ, ∑ x, ‖s.A ψ x‖ ^ 2 ≤ ∑ x, ‖ψ x‖ ^ 2
  hU : ∀ s ∈ steps, ∀ x c h, ‖s.U x c h‖ ≤ ‖h‖
  hM : ∀ ψ, ∑ o, ∑ x, ‖M o ψ x‖ ^ 2 ≤ ∑ x, ‖ψ x‖ ^ 2

variable (a : Alg X Y H O)
/-- the part of the final state with outcome o, against the function g -/
def Alg.out (g : X → Y) (o : O) : X → H := a.M o (runT (fun z => some (g z)) a.φ a.steps)
/-- the probability of the outcome o against a uniformly random function -/
noncomputable def Alg.real (o : O) : ℝ := (∑ g : X → Y, ∑ x, ‖a.out g o x‖ ^ 2) / Fintype.card (X → Y)
/-- the probability of the outcome o and the database D against the compressed oracle -/
noncomputable def Alg.joint (o : O) (D : X → Option Y) : ℝ := ∑ x, ‖a.M o (runC a.φ a.steps D) x‖ ^ 2
/-- the outcome o names the pairs L o, and occurs only against functions that hold them -/
def Alg.Reads (L : O → Finset (X × Y)) : Prop := ∀ o g, ∀ e ∈ L o, g e.1 ≠ e.2 → a.out g o = 0

omit [Nonempty Y] in
theorem Alg.joint_nonneg (o D) : 0 ≤ a.joint o D := sum_nonneg fun _ _ => sq_nonneg _

theorem Alg.marginal (o : O) : ∑ D, a.joint o D = a.real o := by
  unfold Alg.joint Alg.real Alg.out
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun (g : X → Y) x => _), sum_div]
  exact sum_congr rfl fun x _ => view_eq a.φ a.steps (a.M o) x

omit [Nonempty Y] in
open Classical in
theorem Alg.le_mass (P : (X → Option Y) → Prop) : ∑ o, ∑ D with P D, a.joint o D ≤ mass P (runC a.φ a.steps) := by
  rw [sum_comm]; exact sum_le_sum fun D _ => a.hM _

/-- f vanishes unless cell z holds y -/
def Holds (z : X) (y : Y) (f : (X → Option Y) → H) : Prop := ∀ D, D z ≠ some y → f D = 0

omit [Fintype X] in
theorem Holds.strip {z u : X} {y : Y} (n : u ≠ z) {f : (X → Option Y) → H} (h : Holds z y (Cz u f)) :
    Holds z y f := fun D a => by
  rw [← Cz_Cz u f, Cz, show (fun c => Cz u f (update D u c)) = fun _ => 0 from
    funext fun c => h _ (by rwa [update_of_ne n.symm])]
  simp [Cop, m]

omit [Fintype X] in
theorem Holds.call {z : X} {y : Y} : ∀ (l : List X) {f : (X → Option Y) → H}, l.Nodup → Holds z y (Call l f) →
    if z ∈ l then Holds z y (Cz z f) else Holds z y f
  | [], _, _, h => h
  | u :: l, f, n, h => by
    rw [List.nodup_cons] at n
    by_cases e : u = z
    · rw [e] at n h ⊢; rw [if_pos (.head _)]
      simpa [n.1] using Holds.call l n.2 ((Call_notMem l z n.1 0 f).1 ▸ h : Holds z y (Call l (Cz z f)))
    · simpa [Ne.symm e] using Holds.call l n.2 (Holds.strip e h)

open Classical in
theorem Holds.lost {z : X} {y : Y} {f : (X → Option Y) → H} (h : Holds z y (Cz z f)) :
    ∑ D with D z ≠ some y, ‖f D‖ ^ 2 ≤ 2 / Fintype.card Y * ∑ D, ‖f D‖ ^ 2 := by
  rw [← Call_norm [z] f, sum_filter, sum_blocks z, sum_blocks z fun D => ‖Call [z] f D‖ ^ 2, mul_sum]
  refine sum_le_sum fun D _ => ?_
  have a : m (fun c => Cz z f (update D z c)) = v Y (some y) • Cz z f (update D z (some y)) :=
    sum_eq_single _ (fun c _ n => by beta_reduce; rw [h _ (by simpa using n), smul_zero]) (by simp)
  calc _ ≤ ∑ c, v Y c ^ 2 * (v Y (some y) ^ 2 * ‖Cz z f (update D z (some y))‖ ^ 2) := sum_le_sum fun c _ => by
        split_ifs with n
        · conv_lhs => rw [← Cz_Cz z f, Cz]
          simp only [Cop, update_idem, update_self, a, h _ n, zero_sub, norm_neg, norm_smul, mul_pow,
            Real.norm_eq_abs, sq_abs, le_refl]
        · positivity
    _ ≤ _ := by
      rw [← sum_mul, v_sq, v_some_sq, ← mul_assoc, ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun c => ‖Cz z f (update D z c)‖ ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ _)) (by positivity)

open Classical in
/-- Lemma 5: the database holds the pairs that the outcome names, except with probability 2k/N -/
theorem Alg.recorded {L : O → Finset (X × Y)} (rd : a.Reads L) {k : ℕ} (hk : ∀ o, #(L o) ≤ k) :
    ∑ o, ∑ D with ¬ ∀ e ∈ L o, D e.1 = some e.2, a.joint o D ≤ 2 * k / Fintype.card Y := by
  have one : ∀ o, ∀ e ∈ L o, ∑ D with D e.1 ≠ some e.2, a.joint o D ≤ 2 / Fintype.card Y * ∑ D, a.joint o D := by
    intro o e i
    unfold Alg.joint
    rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun D x => ‖a.M o (runC a.φ a.steps D) x‖ ^ 2), mul_sum]
    refine sum_le_sum fun x _ => Holds.lost ?_
    refine (if_pos (mem_toList.mpr (mem_univ _))).mp (Holds.call univ.toList (nodup_toList _) fun D n => ?_)
    rw [Call_adv]; simp only [Call_runC]
    refine (congrFun (map_smul (a.M o) _ (runT D a.φ a.steps)) x).trans ?_
    split_ifs with t
    · have hD : D = fun z => some ((D z).get (t z)) := by simp
      have := rd o (fun z => (D z).get (t z)) e i fun c => n (by rw [← c]; simp)
      rw [Alg.out, ← hD] at this
      simp [this]
    · simp
  have all := (a.le_mass fun _ => True).trans (reach_runC a.φ a.hφ a.steps a.hA a.hU).inv.1
  simp only [filter_true] at all
  refine le_trans (sum_le_sum fun o _ => (?_ : _ ≤ 2 * k / Fintype.card Y * ∑ D, a.joint o D)) ?_
  · have nn : 0 ≤ ∑ D, a.joint o D := sum_nonneg fun D _ => a.joint_nonneg o D
    refine le_trans ?_ ((sum_le_card_nsmul _ _ _ (one o)).trans (by
      rw [nsmul_eq_mul, ← mul_assoc, mul_div_assoc', mul_comm _ 2]; gcongr; exact hk o))
    simp only [sum_filter]
    rw [sum_comm (s := L o)]
    refine sum_le_sum fun D _ => ?_
    have nn : ∀ e ∈ L o, 0 ≤ if D e.1 ≠ some e.2 then a.joint o D else 0 := fun e _ => by
      split_ifs; exacts [a.joint_nonneg o D, le_rfl]
    split_ifs with b
    · exact sum_nonneg nn
    · push Not at b
      obtain ⟨e, i, n⟩ := b
      exact le_trans (le_of_eq (if_pos n).symm) (single_le_sum nn i)
  · rw [← mul_sum]
    exact mul_le_of_le_one_right (by positivity) all

open Classical in
/-- Lemmas 4 and 5 together: an event that needs D ∈ P or a lost pair -/
theorem Alg.joint_bound {P : (X → Option Y) → Prop} (hP : ¬ P fun _ => none) {I : ℝ} (hI0 : 0 ≤ I)
    (hI : Instab P a.steps.length I) {L : O → Finset (X × Y)} (rd : a.Reads L) {k : ℕ} (hk : ∀ o, #(L o) ≤ k)
    (Fail : O → (X → Option Y) → Prop) (g : ∀ o D, Fail o D → (∀ e ∈ L o, D e.1 = some e.2) → P D) :
    ∑ o, ∑ D with Fail o D, a.joint o D ≤ 8 * a.steps.length ^ 2 * I + 2 * k / Fintype.card Y := by
  refine le_trans ?_ (add_le_add ((a.le_mass P).trans
    (instability_bound_prog P hP hI0 a.φ a.hφ a.steps hI a.hA a.hU)) (a.recorded rd hk))
  rw [← sum_add_distrib]
  refine sum_le_sum fun o _ => ?_
  simp only [sum_filter]
  rw [← sum_add_distrib]
  refine sum_le_sum fun D _ => ?_
  have := a.joint_nonneg o D
  have := g o D
  split_ifs <;> first | linarith | tauto

open Classical in
/-- One classical query at x₀, as an algorithm: the register holds y₀, the query swaps y₀ with the answer, and the
register is measured. -/
noncomputable def ask (x₀ : X) (y₀ : Y) : Alg X Y (EuclideanSpace ℝ Y) Y where
  φ := Pi.single x₀ (EuclideanSpace.single y₀ 1)
  steps := [⟨.id, fun _ c => (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap y₀ (c.getD y₀))).toLinearMap⟩]
  M y := LinearMap.compLeft (LinearMap.smulRight (EuclideanSpace.projₗ y) (EuclideanSpace.single y 1)) X
  hφ := by simp [Pi.single_apply, apply_ite norm]
  hA := by simp
  hU := by simp
  hM ψ := by
    rw [sum_comm]
    refine sum_le_sum fun x _ => ?_
    simp [EuclideanSpace.norm_sq_eq, norm_smul]

open Classical in
theorem ask_out (x₀ : X) (y₀ : Y) (g : X → Y) (y : Y) :
    (ask x₀ y₀).out g y = if g x₀ = y then Pi.single x₀ (EuclideanSpace.single y 1) else 0 := by
  funext x
  by_cases e : x = x₀
  · subst e
    simp [ask, Alg.out, runT, Equiv.symm_swap, Equiv.swap_apply_eq_iff, Pi.single_apply, eq_comm, ite_apply]
  · simp [ask, Alg.out, runT, Pi.single_apply, e, ite_apply]

/-- The model reads its oracle: the outcome of ask is the answer at x₀, and every answer has probability 1/N. -/
theorem ask_reads (x₀ : X) (y₀ : Y) :
    (ask x₀ y₀).Reads (fun y => {(x₀, y)}) ∧ ∀ y, (ask x₀ y₀).real y = 1 / Fintype.card Y := by
  classical
  refine ⟨fun y g e he n => ?_, fun y => ?_⟩
  · obtain rfl := mem_singleton.1 he
    rw [ask_out, if_neg n]
  · have : ∀ g : X → Y, ∑ x, ‖(ask x₀ y₀).out g y x‖ ^ 2 = if g x₀ = y then 1 else 0 := fun g => by
      rw [ask_out]; split_ifs <;> simp [Pi.single_apply, apply_ite norm]
    have c : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
    have d : (0 : ℝ) < Fintype.card (X → Y) := by exact_mod_cast Fintype.card_pos
    simp only [Alg.real, this]
    rw [div_eq_div_iff d.ne' c.ne', ← (Equiv.piSplitAt x₀ fun _ => Y).symm.sum_comp, Fintype.sum_prod_type,
      Fintype.card_congr (Equiv.piSplitAt x₀ fun _ => Y), Fintype.card_prod]
    simp [mul_comm]
end quantum

section classical
/-- a classical algorithm, as a tree of queries -/
inductive Tree (X Y : Type*) | done | ask (x : X) (k : Y → Tree X Y)
/-- the list of queries and answers of a run against g, added to D -/
def Tree.log (g : X → Y) : Tree X Y → (X → Option Y) → X → Option Y
  | .done, D => D
  | .ask x k, D => (k (g x)).log g (update D x (some (g x)))
/-- at most n queries on every run -/
def Tree.Le : Tree X Y → ℕ → Prop
  | .done, _ => True
  | .ask .., 0 => False
  | .ask _ k, n + 1 => ∀ y, (k y).Le n

open Classical in
theorem Tree.bound_from {P : (X → Option Y) → Prop} {I : ℕ → ℝ} (I0 : ∀ j, 0 ≤ I j)
    (hI : ∀ D x, D x = none → (flips (fun c => P (update D x c)) : ℝ) / Fintype.card Y ≤ I (size D)) (t : Tree X Y) :
    ∀ n D, t.Le n → 𝔼 g : X → Y, (if P (t.log (fun z => (D z).getD (g z)) D) then (1 : ℝ) else 0)
      ≤ (if P D then 1 else 0) + ∑ j ∈ range n, I (size D + j) := by
  induction t with
  | done =>
    intro n D _
    have : 0 ≤ ∑ j ∈ range n, I (size D + j) := sum_nonneg fun j _ => I0 _
    by_cases p : P D <;> simp [Tree.log, p, this]
  | ask x k ih =>
    rintro (_ | n) D h
    · exact h.elim
    have nn : ∀ s n, 0 ≤ ∑ j ∈ range n, I (s + j) := fun s n => sum_nonneg fun j _ => I0 _
    by_cases p : P D
    · rw [if_pos p]
      exact le_add_of_le_of_nonneg (expect_le univ_nonempty fun g _ => by split_ifs <;> simp) (nn _ _)
    cases hx : D x with
    | some y =>
      have e : update D x (some y) = D := by rw [← hx, update_eq_self]
      simp only [Tree.log, hx, Option.getD_some, e]
      refine (ih y n D (h y)).trans ?_
      rw [sum_range_succ]; linarith [I0 (size D + n)]
    | none =>
      let F := fun (y : Y) (g : X → Y) => if P ((k y).log (fun z => (update D x (some y) z).getD (g z))
        (update D x (some y))) then (1 : ℝ) else 0
      have e1 : ∀ g : X → Y, (if P ((Tree.ask x k).log (fun z => (D z).getD (g z)) D) then (1 : ℝ) else 0)
          = F (g x) g := fun g => by
        have : (fun z => (update D x (some (g x)) z).getD (g z)) = fun z => (D z).getD (g z) := funext fun z => by
          by_cases c : z = x <;> simp [c, hx]
        simp only [Tree.log, hx, Option.getD_none, F, this]
      have e2 : ∀ y y' g, F y (update g x y') = F y g := fun y y' g => by
        have : (fun z => (update D x (some y) z).getD (update g x y' z))
            = fun z => (update D x (some y) z).getD (g z) := funext fun z => by by_cases c : z = x <;> simp [c]
        simp only [F, this]
      have e3 : 𝔼 g : X → Y, F (g x) g = 𝔼 y, 𝔼 g : X → Y, F y g := by
        have := Fintype.expect_bijective (fun p : Y × (X → Y) => (p.2 x, update p.2 x p.1))
          (Involutive.bijective fun p => by simp) (fun p => F (p.2 x) p.2) (fun p => F p.1 p.2) fun p => by simp [e2]
        rw [← univ_product_univ, expect_product, expect_product] at this
        simpa using this
      have sz : ∀ y, size (update D x (some y)) = size D + 1 := fun y => by
        unfold size
        rw [← card_insert_of_notMem (a := x) (by simp [hx])]
        congr 1; ext z; by_cases c : z = x <;> simp [c]
      simp only [e1, e3]
      refine (expect_le_expect fun y _ => ih y n _ (h y)).trans ?_
      have e : update D x none = D := by rw [← hx, update_eq_self]
      have := hI D x hx
      simp only [flips, e, p, iff_false, not_not] at this
      rw [expect_add_distrib, sum_range_succ', if_neg p, expect_eq_sum_div_card, sum_boole]
      simp only [sz, Fintype.expect_const, add_assoc, add_comm 1, add_zero, card_univ]
      linarith

open Classical in
/-- The classical sum: if a new record changes P with probability at most I j when the list has j records, then the
list of a run with at most Q queries has P with probability at most the sum of the I j. -/
theorem Tree.bound {P : (X → Option Y) → Prop} (hP : ¬ P fun _ => none) {I : ℕ → ℝ} (I0 : ∀ j, 0 ≤ I j)
    (hI : ∀ D x, D x = none → (flips (fun c => P (update D x c)) : ℝ) / Fintype.card Y ≤ I (size D))
    (t : Tree X Y) {Q : ℕ} (hQ : t.Le Q) :
    (#{g : X → Y | P (t.log g fun _ => none)} : ℝ) / Fintype.card (X → Y) ≤ ∑ j ∈ range Q, I j := by
  have := t.bound_from I0 hI Q (fun _ => none) hQ
  simpa [hP, size, expect_eq_sum_div_card] using this
end classical
end HashProofs.CompressedOracleModel
#print axioms HashProofs.CompressedOracleModel.Alg.recorded
#print axioms HashProofs.CompressedOracleModel.Alg.joint_bound
#print axioms HashProofs.CompressedOracleModel.ask_reads
#print axioms HashProofs.CompressedOracleModel.Tree.bound
