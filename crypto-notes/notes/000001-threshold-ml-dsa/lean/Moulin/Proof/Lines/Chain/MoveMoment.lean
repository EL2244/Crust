import Common.Hops.Proof.LawVia
import Moulin.Proof.Lines.Chain.MoveCharge
import Moulin.Proof.Lines.Chain.MoveGauss
open Common.Hop Common.Hop.Moment
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Chain.Move
open Classical Finset Function Shared.Games Common Moulin.Proof.Lines.Box Shared.Gauss.Core
open scoped ENNReal
variable {C : Caps} {a : ℝ} {g : (z : Ora) → z.Ans} {k : KeyState} {β : Type}

abbrev weight (a : ℝ) (g : (z : Ora) → z.Ans) (k : KeyState) (r : Option (β × KeyState)) : ℝ≥0∞ :=
  xp (charge a g k - charge a g (r.elim k (·.2)))
theorem moment_same (ha : 1 < a) {p : X (Option (β × KeyState))}
    (h : Leaves (fun r => charge a g (r.elim k (·.2)) = charge a g k) p) :
    moment a (fixed g p) (fixed g p) (weight a g k) ≤ 1 := by
  rw [moment_self ha]
  refine (avg_le_avg fun r hr => ?_).trans (avg_const _ 1).le
  rw [weight, support_leaves g h r hr, sub_self, xp_zero]
theorem moment_none (ha : 1 < a) : moment a (fixed g (pure none : X (Option (β × KeyState))))
    (fixed g (pure none)) (weight a g k) ≤ 1 := moment_same ha rfl
theorem moment_pays (ha : 1 < a) {γ : Type} {P P' : PMF γ} (f : γ → Option (β × KeyState)) {x : ℝ}
    (h : moment a P P' 1 ≤ xp x) (w : ∀ y, charge a g k - charge a g ((f y).elim k (·.2)) = -x) :
    moment a (P.map f) (P'.map f) (weight a g k) ≤ 1 := by
  refine (moment_map ha ..).trans ?_
  simp only [weight, w]
  exact moment_xp h (by simp)
theorem avg_mul {γ : Type} (P : PMF γ) (c : ℝ≥0∞) (f : γ → ℝ≥0∞) : avg P (fun y => c * f y) = c * avg P f := by
  simp only [avg, ← ENNReal.tsum_mul_left, mul_left_comm]
theorem omega_mean (ha : 1 < a) (hb : a ≤ 2 ^ 16) (hg : Fair a g) (rid : Dig) {s1 : Vec 5 ℤ} (h : norm2 s1 ≤ 250040)
    {L : ℝ} (hL : Real.exp L = psibar a) :
    avg (unif Omega) (fun ω => xp (lam a * norm2 s1 - (L - lam a * rows (g (.tie rid ω)) s1))) ≤ 1 := by
  have e (y : ℝ) : xp (lam a * norm2 s1 - (L - y)) = xp (lam a * norm2 s1 - L) * xp y := by rw [← xp_add]; congr 1; ring
  simp only [e, avg_mul]
  refine (mul_le_mul_right (hg rid s1 h) _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_le_one, Real.exp_sub, div_mul_eq_mul_div,
    div_le_one (Real.exp_pos _), hL, psibar_eq]
  have p : 0 ≤ Psi a := zero_le_one.trans (one_le_Psi ha hb)
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h (lam_pos ha).le)) (by positivity)
theorem moment_move1 (ha : 1 < a) (p : Passes k.cls.row k.s) (j : ℕ) (rid : Dig) :
    moment a (fixed g (step C (.mask j rid) k)) (fixed g (moves C none (.mask j rid) k)) (weight a g k) ≤ 1 := by
  simp only [step, moves]; split_ifs
  · let f (D : Vec 5 ℤ) : Option (Vec 5 ℤ × KeyState) := some (D, { k with runs := k.runs ++ [(j, ⟨rid, D, none, none⟩)] })
    have := moment_pays (g := g) (k := k) ha f (moment_sub ha k.s.1) fun D => by
      simp only [f, Option.elim, charge, p, if_true, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, cost, norm2]; ring
    rw [PMF.map_comp] at this
    exact this
  · exact moment_none ha
theorem moment_omega (ha : 1 < a) (hb : a ≤ 2 ^ 16) (hg : Fair a g) (p : Passes k.cls.row k.s) (h : Fine C k) (j : ℕ) :
    moment a (fixed g (step C (.seed j) k)) (fixed g (moves C none (.seed j) k)) (weight a g k) ≤ 1 := by
  cases l : k.runs.lookup j with
  | none => simp only [step, moves, l]; exact moment_none ha
  | some x =>
    obtain ⟨rid, D, _ | ω, Xi⟩ := x
    · simp only [step, moves, l, ite_self, Option.elim]
      rw [moment_self ha, fixed_map, avg_map]
      simp only [Function.comp_def, weight, Option.elim, charge_put p h _ l]
      rw [show fixed g (sample (unif Omega) : X Omega) = unif Omega from PMF.bind_pure _]
      cases Xi with
      | none => exact omega_mean ha hb hg rid (norm2_le p) (Real.exp_log (by linarith [one_le_psibar ha hb]))
      | some Xi => simp only [cost, sub_self, xp_zero, avg_const, le_refl]
    · simp only [step, moves, l]; exact moment_none ha
theorem moment_move2 (ha : 1 < a) (p : Passes k.cls.row k.s) (h : Fine C k) (j : ℕ) :
    moment a (fixed g (step C (.sums j) k)) (fixed g (moves C none (.sums j) k)) (weight a g k) ≤ 1 := by
  cases l : k.runs.lookup j with
  | none => simp only [step, moves, l]; exact moment_none ha
  | some x =>
    obtain ⟨rid, D, _ | ω, _ | Xi⟩ := x <;> simp only [step, moves, l]
    any_goals exact moment_none ha
    let f (Xi : Fin 21 → ℤ) : Option ((Fin 21 → ℤ) × KeyState) := some (Xi, k.put j ⟨rid, D, some ω, some Xi⟩)
    have := moment_pays (g := g) (k := k) ha f (moment_add ha (weigh (g (.tie rid ω)) k.s.1)) fun Xi => by
      simp only [f, Option.elim, charge_put p h _ l, cost, rows]; ring
    rw [PMF.map_comp] at this
    exact this
theorem moment_step (ha : 1 < a) (hb : a ≤ 2 ^ 16) (hg : Fair a g) (x : Step) (h : Fine C k) :
    moment a (fixed g (mixed C x k)) (fixed g (ideal C .moved x k)) (weight a g k) ≤ 1 := by
  unfold mixed; split_ifs with p
  · cases x with
    | mask j rid => simp only [ideal, reduceCtorEq, if_false, if_true]; exact moment_move1 ha p j rid
    | seed j => simp only [ideal, reduceCtorEq, if_false, if_true]; exact moment_omega ha hb hg p h j
    | sums j => simp only [ideal, reduceCtorEq, if_false, if_true]; exact moment_move2 ha p h j
    | publish =>
      refine moment_same ha ?_
      simp only [ideal]; split
      · exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => rfl
      · rfl
    | use u =>
      refine moment_same ha ?_
      simp only [ideal, step]; split
      · exact leaves_map _ fun | none => rfl | some _ => rfl
      · rfl
  · rw [moment_self ha]
    refine (avg_le_avg fun r hr => ?_).trans (avg_const _ 1).le
    have := support_leaves g (kept .moved x k) r hr
    cases r with
    | none => simp [weight, xp_zero]
    | some y => simp [weight, charge, p, (this y rfl).1, (this y rfl).2.1, xp_zero]
end Moulin.Proof.Lines.Chain.Move
