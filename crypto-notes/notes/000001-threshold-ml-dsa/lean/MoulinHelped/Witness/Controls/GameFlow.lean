import MoulinMajority.Proof.AlgVals
import MoulinHelped.Witness.Controls.GameFits
import MoulinHelped.Witness.Controls.GameLine
open MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup}

def feed : PreCommit G (PrepResult G) → Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)
  | .send _ k, r, l => k r l
  | f, _, _ => f

theorem t4_new : t4.receivers = ∅ := rfl
theorem t4_k : t4.slots = 0 := rfl
theorem t4_tries : t4.attempts = 0 := rfl
theorem t4_old : t4.parties = univ := G4_on_zero
theorem t4_f : t4.f = 1 := rfl
theorem t4_dealers : t4.dealers.toFinset = univ := by
  show ((t4.parties.sort (· ≤ ·)).take (2 * 1 + 1)).toFinset = univ
  rw [t4_old, Fin.sort_univ]; decide
theorem P0_signs : P0.signs = 0 := rfl
theorem P0_run : P0.program = fun _ _ => .done ⟨fun _ => none, fun x k => if x = .keyMask ∧ k = 0 then cell true 0 else 0⟩ := rfl
theorem P0_k2 : P0.k2 = 1 := by decide

theorem line_exists (e : Vals) : ∃ c : ℕ → Vals, ∀ j ∈ (univ : Finset (Party G4)),
    lineOf G4.point i4 e j = curve 1 c (G4.point j) :=
  ⟨fun k => if k = 1 then (G4.point i4 : Twin)⁻¹ • e else 0, fun j _ => by simp [curve_one, lineOf, mul_smul]⟩
def lineFit (e : Vals) : ℕ → Vals := (line_exists e).choose
theorem fitted_line (e : Vals) : (fitted univ 1 (lineOf G4.point i4 e) : PreCommit G4 (ℕ → Vals)) = .done (lineFit e) := by
  simp only [fitted, fit, dif_pos (line_exists e)]; rfl
theorem unit_01 : IsUnit ((G4.point ⟨0, by decide⟩ : Twin) - G4.point ⟨1, by decide⟩) := by
  have : (G4.point ⟨0, by decide⟩ : Twin) - G4.point ⟨1, by decide⟩ = -1 := by
    show ((1 : ℕ) : Twin) - ((2 : ℕ) : Twin) = -1
    push_cast; ring
  rw [this]; exact isUnit_one.neg
theorem lineFit_zero (e : Vals) : lineFit e 0 = 0 :=
  line_zero G4.point i4 ⟨0, by decide⟩ ⟨1, by decide⟩ unit_01 e _ ((line_exists e).choose_spec _ (mem_univ _))
    ((line_exists e).choose_spec _ (mem_univ _))
theorem skip_lineOf (n : ℕ × ℕ) (e : Vals) : (fun j => skip n (lineOf G4.point i4 e j)) = lineOf G4.point i4 (skip n e) := by
  funext j k; simp [skip, lineOf, Prod.ext_iff]
theorem cut_lineOf (n : ℕ × ℕ) (e : Vals) : (fun j => cut n (lineOf G4.point i4 e j)) = lineOf G4.point i4 (cut n e) := by
  funext j k; simp only [cut, lineOf, Pi.smul_apply, smul_eq_mul, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul]
  constructor <;> split_ifs <;> simp
theorem skip_zero (n : ℕ × ℕ) : skip n (0 : Vals) = 0 := by funext k; simp [skip]

def lineC (e : Vals) : Broadcast G4 := { list := lineOf G4.point i4 e }
def rep (n : ℕ) (e : Vals) : Broadcast G4 × (Party G4 → Vals) := if n = 0 then (r1, 0) else (lineC e, lineOf G4.point i4 e)
def reps (es : ℕ → Vals) : List (Broadcast G4 × (Party G4 → Vals)) := (List.range 10).map fun n => rep n (es n)
def stage (n : ℕ) (es : ℕ → Vals) : PreCommit G4 (PrepResult G4) :=
  ((reps es).take n).foldl (fun f r => feed f r.1 r.2) (own P0 t4 i4)

theorem r2_ok : ∀ e ∈ Icc (1 : ℕ) 1, (0 : Kp) ≠ ((e : ℕ) : Kp) := by
  intro e he; rw [Finset.mem_Icc] at he; obtain rfl : e = 1 := by omega
  simp
theorem stage_done (es : ℕ → Vals) : ∃ κ, stage 10 es = .done κ ∧
    ∀ o, κ.out i4 o .keyMask 0 = ((P0.points t4 i4 o true 0).1, 0) := by
  simp only [stage, reps, rep, List.range_succ, List.range_zero, List.map, List.nil_append, List.cons_append, List.take, Nat.succ_ne_zero, OfNat.ofNat_ne_zero, if_false, if_true, List.foldl, own, memberC, engineC, feed, exchange, bind, PartySteps.bind, pure, require,
    t4_k, ne_eq, not_true_eq_false, t4_new, t4_tries, P0_signs, if_true, Finset.card_empty, empty_subset, not_lt_zero, false_imp_iff, implies_true,
    true_and, and_self, P0_run, Plan.openings, checkF, openCoin, listing, Functor.map, foldRound, Function.comp, lineC,
    t4_dealers, t4_f, t4_old, fitted_line, lineFit_zero, wide_zero, skip_zero, P0_k2, Prod.fst_zero, mem_univ, decide_true]
  rw [if_pos r2_ok]
  simp only [PartySteps.bind, fitted_line, lineFit_zero, skip_lineOf, cut_lineOf, wide_zero, skip_zero, Prod.fst_zero,
    mul_zero, if_true]
  exact ⟨_, rfl, fun o => by simp [Plan.eval, cell]⟩

theorem stage_fly (es : ℕ → Vals) (n : ℕ) (hn : n < 10) : ∃ m k, stage n es = .send m k ∧ m.spread = false := by
  interval_cases n <;>
  simp only [stage, reps, rep, List.range_succ, List.range_zero, List.map, List.nil_append, List.cons_append, List.take, Nat.succ_ne_zero, OfNat.ofNat_ne_zero, if_false, if_true, List.foldl, own, memberC, engineC, feed, exchange, bind, PartySteps.bind, pure, require,
    t4_k, ne_eq, not_true_eq_false, t4_new, t4_tries, P0_signs, if_true, Finset.card_empty, empty_subset, not_lt_zero, false_imp_iff, implies_true,
    true_and, and_self, P0_run, Plan.openings, checkF, openCoin, listing, Functor.map, foldRound, Function.comp, lineC,
    t4_dealers, t4_f, t4_old, fitted_line, lineFit_zero, wide_zero, skip_zero, P0_k2, Prod.fst_zero, mem_univ,
    decide_true] <;>
  first | exact ⟨_, _, rfl, rfl⟩ | (rw [if_pos r2_ok]; simp only [PartySteps.bind, fitted_line, lineFit_zero, skip_lineOf,
    cut_lineOf, wide_zero, skip_zero, Prod.fst_zero, mul_zero, if_true]; exact ⟨_, _, rfl, rfl⟩)
end MoulinHelped.Ablation.Game
