import Adaptive.CcaEnd
import Adaptive.ControlsB
/-! The terms of the adaptive bound at the counts of the tables, and a list of commands at 17 of 25 that keeps the budgets. -/
namespace Threshold.Moulin.Control
open Skel Processor
open E2E (advMLWE succSTM)
open E2E.AK (advOpen)
open E2E.RO (advCCA)
set_option exponentiation.threshold 600

/-- All terms of Bounds besides the advantages, and the term that the step to IND-CCA adds besides its advantages and failures. -/
def terms (z : Size) (ν : Nat) (γ : Rat) : Rat :=
  21 / 20 * (z.g * (1 / 2 ^ 195 + seeds (z.all 0) z.n) + checks z ν + deltaA γ (z.all 0) z.n (z.k * z.r))
def added (z : Size) (γ : Rat) : Rat := 21 / 20 * (z.k * z.r * (2 * (2 ^ 9 * z.n : Nat) * γ + (z.all 0 : Nat) / 2 ^ 256))
theorem terms_of {x γ : Rat} {B : RedA} {z : Size} {ν : Nat} (h : Bounds x 0 B z ν γ) :
    x ≤ 21 / 20 * (z.g * (153 / 100 * (advMLWE B.dist + succSTM B.solve)) + advOpen mlkem z.k z.r B.kem) + terms z ν γ := by
  have a := h.1.1
  unfold terms
  rw [Nat.add_zero] at a
  grind
theorem added_of {cca} {x γ δ : Rat} {B : RedA} {z : Size} {ν : Nat} (h : BoundsCca cca x B z ν γ δ) :
    x ≤ 21 / 20 * (z.g * (153 / 100 * (advMLWE B.dist + succSTM B.solve)) +
      lsum (List.range z.k) (fun u => lsum (List.range z.r) fun t => advCCA mlkem.toKem (cca z.k z.r B.kem u t)) + z.k * z.r * δ) +
      terms z ν γ + added z γ := by
  have a := h.1.1
  unfold terms added
  rw [Nat.add_zero] at a
  grind
/-- 2^q queries and 2^n commands, 2^10 keys, key runs and key generations. -/
def counts (q n : Nat) : Size := ⟨2 ^ q, 2 ^ n, 2 ^ 10, 2 ^ 10, 2 ^ 10, 2 ^ n⟩
/-- The binary logarithm of x, rounded up, is -e. -/
def At (x : Rat) (e : Nat) : Prop := 1 / 2 ^ (e + 1) < x ∧ x ≤ 1 / 2 ^ e
instance (x : Rat) (e : Nat) : Decidable (At x e) := inferInstanceAs (Decidable (_ ∧ _))
/-- **The values of the table**: q, n, ν, the terms, the term for IND-CCA. -/
theorem table : ∀ r ∈ [(64, 40, 2 ^ 127, 180, 161), (64, 59, 2 ^ 127, 158, 142), (128, 40, 2 ^ 127, 126, 107), (128, 59, 2 ^ 127, 123, 107)],
    At (terms (counts r.1 r.2.1) r.2.2.1 (1 / 2 ^ 255)) r.2.2.2.1 ∧ At (added (counts r.1 r.2.1) (1 / 2 ^ 255)) r.2.2.2.2 := by
  decide +kernel

/-- The commands l, then the output o. -/
def script {C A α : Type} (o : α) : List C → Prog C A α
  | [] => .ret o
  | c :: l => .ask c fun _ => script o l
theorem script_budget {C A α : Type} (o : α) (f : C → Nat) (l : List C) : ∀ n, (l.map f).sum ≤ n → (script (A := A) o l).Budget f n := by
  induction l with
  | nil => exact fun _ _ => trivial
  | cons c l ih => intro n h; simp only [List.map_cons, List.sum_cons] at h; exact ⟨by omega, fun _ => ih _ (by omega)⟩
def W25 : Num → Com := fun _ => ⟨17, 8, 25, 17, []⟩
/-- 83 commands on empty inputs and stores: 25 Make, 25 starts of keygen, 25 calls of first, and 8 corruptions. -/
def play25 : List (Adaptive (Cmd XQ)) := (List.range 25).map (fun i => .base (.make (0, i))) ++
  (List.range 25).map (fun i => .base (.start (0, i) .keygen 0 0 0 [] [])) ++ (List.range 25).map (fun i => .base (.call i .first [] [])) ++
  (List.range 8).map fun i => .corrupt (0, i)
/-- **These commands keep the budgets of Within at 17 of 25**, for each γ with Spread. Only the commands are counted. -/
theorem within25 {γ : Rat} (s : Spread γ) : Within some W25 (script (([], [], []) : Forgery) play25) ⟨2 ^ 252, 2 ^ 59, 25, 25, 25, 25⟩ 1807781 γ :=
  ⟨fun _ => ⟨by unfold Com.Fit W25; decide, Nat.le_of_eq sets_values.2.1⟩, s, Nat.le_refl _, Nat.le_refl _, script_budget _ _ _ _ (by decide),
    script_budget _ _ _ _ (by decide), script_budget _ _ _ _ (by decide), script_budget _ _ _ _ (by decide), script_budget _ _ _ _ (by decide),
    script_budget _ _ _ _ (by decide)⟩
/-- The same commands on the binary i, under a calling program H. -/
def play25On (i : Bool) (H : Caller Entry) : List (Adaptive (CmdOn Bool)) := play25.map fun | .base c => .base (c, i, H) | .corrupt p => .corrupt p
/-- **They meet the premises of the guess** among all sets of committee 0, **and the adaptive bound applies to them on each binary**. -/
theorem applies {γ : Rat} (s : Spread γ) :
    (Guess.Given some (fun f _ => (script (([], [], []) : Forgery) play25 : Guess.Adv (Cmd XQ)).Budget f) W25 (Guess.free W25 [0]) γ 0 75 25 25 25) ∧
    ∀ i, ∃ H, let A : AdvA (CmdOn Bool) Forgery := script ([], [], []) (play25On i H); let z : Size := ⟨0, 83, 25, 25, 25, 25⟩
      Bounds (chance (stepOnA (moulin JCode.entry) JCode.entry) (W25, start _, ())
        (fun o s => won (codeMachine JCode.entry) s.1 s.2.1 Fips.verify o) A) 0 (Adaptive.reductionOn W25 A z) z 1807781 γ := by
  have fit : ∀ d, (W25 d).Fit := fun _ => by unfold Com.Fit W25; decide
  refine ⟨⟨fit, Guess.free_ok fit _, s, by decide, by decide, script_budget _ _ _ _ ?_, script_budget _ _ _ _ (by decide),
    script_budget _ _ _ _ (by decide), script_budget _ _ _ _ (by decide), script_budget _ _ _ _ (by decide), script_budget _ _ _ _ (by decide)⟩, ?_⟩
  · simp [play25, List.range, List.range.loop, Guess.outside, Guess.free]
  intro i
  obtain ⟨H, h⟩ := (On.carried i).2.2.1
  refine ⟨H, Adaptive.secureOn _ _ _ _ _ ⟨fun d => ⟨fit d, Nat.le_of_eq sets_values.2.1⟩, s, by decide, by decide, script_budget _ _ _ _ ?_,
    script_budget _ _ _ _ ?_, script_budget _ _ _ _ ?_, script_budget _ _ _ _ ?_, script_budget _ _ _ _ ?_, script_budget _ _ _ _ ?_⟩
    (script_budget _ _ _ _ ?_)⟩
  all_goals simp [play25On, play25, List.range, List.range.loop, Adaptive.cost, Cmd.isXof, Cmd.isCall, Cmd.isMake, Cmd.isKeyRun, Cmd.isKeygen,
    Cmd.isFirst, off, unfit] <;> exact h
/-- Spread holds at γ = 1. -/
theorem spread_one : Spread 1 := fun _ _ _ => Dist.E_le_const _ (by decide) fun _ _ => ind_le_one _
/-- The family after the corruptions l (the last one first) is W with the parties of l added to the corrupt sets. -/
theorem corrupted_flat (W : Num → Com) (l : List Id) :
    l.foldr (fun p V => corruption V p) W = fun d => { W d with bad := (l.filter (·.1 = d)).map (·.2) ++ (W d).bad } := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    funext d
    rw [List.foldr_cons, ih]
    by_cases e : p.1 = d
    · simp [corruption, e]
    · simp [corruption, e, Ne.symm e]
end Threshold.Moulin.Control

/-- info: 'Threshold.Moulin.Control.added_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Control.added_of
/-- info: 'Threshold.Moulin.Control.spread_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Control.spread_one
/-- info: 'Threshold.Moulin.Control.table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Control.table
/-- info: 'Threshold.Moulin.Control.terms_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Control.terms_of
/-- info: 'Threshold.Moulin.Control.within25' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Control.within25
/-- info: 'Threshold.Moulin.Control.applies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Control.applies
/-- info: 'Threshold.Moulin.Control.corrupted_flat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Control.corrupted_flat
