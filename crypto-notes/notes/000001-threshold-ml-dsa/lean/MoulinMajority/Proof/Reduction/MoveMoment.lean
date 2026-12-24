import Moulin.Proof.Chain.MoveMoment
import MoulinMajority.Proof.Reduction.MoveCharge
open Common.Hop Common.Hop.Moment Moulin.Proof.Chain.Move
noncomputable section
namespace MoulinMajority.Reduction.Move
open Moulin.Proof Moulin.Proof.Chain Moulin.Proof.Chain.Move MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Classical Finset Function Shared.Games Common Shared.Gauss.Core
open scoped ENNReal
variable {C : Caps} {a : ℝ} {g : (z : Ora) → z.Ans} {k : KeyState}

theorem moment_move1 (ha : 1 < a) (p : Moulin.Proof.Passes k.cls.row k.s) (j : ℕ) (rid : Dig) :
    moment a (fixed g (step C (.mask j rid) k)) (fixed g (keygenFree C none (.mask j rid) k)) (Move.weight a g k) ≤ 1 := by
  simp only [step, keygenFree]; split_ifs
  · let f (D : Vec 5 ℤ) : Option (Vec 5 ℤ × KeyState) := some (D, { k with runs := k.runs ++ [(j, ⟨rid, D, none, none⟩)] })
    have := moment_pays (g := g) (k := k) ha f (moment_sub ha k.s.1) fun D => by
      simp only [f, Option.elim, charge, p, if_true, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, cost, norm2]; ring
    rw [PMF.map_comp] at this
    exact this
  · exact moment_none ha
theorem moment_omega (ha : 1 < a) (hb : a ≤ 2 ^ 16) (hg : Fair a g) (p : Moulin.Proof.Passes k.cls.row k.s) (h : Fine C k) (j : ℕ) :
    moment a (fixed g (step C (.seed j) k)) (fixed g (keygenFree C none (.seed j) k)) (Move.weight a g k) ≤ 1 := by
  cases l : k.runs.lookup j with
  | none => simp only [step, keygenFree, l]; exact moment_none ha
  | some x =>
    obtain ⟨rid, D, _ | ω, Xi⟩ := x
    · simp only [step, keygenFree, l, ite_self, Option.elim]
      rw [moment_self ha, fixed_map, avg_map]
      simp only [Function.comp_def, Move.weight, Option.elim, charge_put p h _ l]
      rw [show fixed g (sample (unif Omega) : X Omega) = unif Omega from PMF.bind_pure _]
      cases Xi with
      | none => exact omega_mean ha hb hg rid (norm2_le p) (Real.exp_log (by linarith [one_le_psibar ha hb]))
      | some Xi => simp only [cost, sub_self, xp_zero, avg_const, le_refl]
    · simp only [step, keygenFree, l]; exact moment_none ha
theorem moment_move2 (ha : 1 < a) (p : Moulin.Proof.Passes k.cls.row k.s) (h : Fine C k) (j : ℕ) :
    moment a (fixed g (step C (.sums j) k)) (fixed g (keygenFree C none (.sums j) k)) (Move.weight a g k) ≤ 1 := by
  cases l : k.runs.lookup j with
  | none => simp only [step, keygenFree, l]; exact moment_none ha
  | some x =>
    obtain ⟨rid, D, _ | ω, _ | Xi⟩ := x <;> simp only [step, keygenFree, l]
    any_goals exact moment_none ha
    let f (Xi : Fin 21 → ℤ) : Option ((Fin 21 → ℤ) × KeyState) := some (Xi, k.put j ⟨rid, D, some ω, some Xi⟩)
    have := moment_pays (g := g) (k := k) ha f (moment_add ha (weigh (g (.tie rid ω)) k.s.1)) fun Xi => by
      simp only [f, Option.elim, charge_put p h _ l, cost, rows]; ring
    rw [PMF.map_comp] at this
    exact this
theorem moment_step (ha : 1 < a) (hb : a ≤ 2 ^ 16) (hg : Fair a g) (x : Step) (h : Fine C k) :
    moment a (fixed g (mixed C x k)) (fixed g (ideal C .moved x k)) (Move.weight a g k) ≤ 1 := by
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
    | none => simp [Move.weight, xp_zero]
    | some y => simp [Move.weight, charge, p, (this y rfl).1, (this y rfl).2.1, xp_zero]
end MoulinMajority.Reduction.Move
