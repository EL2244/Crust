import DevicePrivacy.LedgerRules.LiveDuty
import DevicePrivacy.LedgerRules.PublicStepMap
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Words of a reachable world hold no coin of a later step. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace DevicePrivacy.LedgerRules.Priv.Age
open LedgerRules.ChainCircuits
section
variable {W : Type} [DecidableEq W] {c : Core W} {E : Env W} {w v : World c} {f : Nat → Nat → W}
theorem steps_coin : runSteps { E with coin := f } w = runSteps E w := by
  funext K held tab st
  induction st generalizing tab with
  | nil => rfl
  | cons s r ih => cases s <;> simp only [runSteps, ih] <;> rfl
theorem step_coin (h : ∀ t, t ≤ w.t → f t = E.coin t) (m : Move c) : step { E with coin := f } w m = step E w m := by
  have e := h _ (Nat.le_refl _)
  cases m
  case plan p d tip q tape =>
    simp only [step]; by_cases l : tape ≤ w.t
    · rw [h _ (by split <;> omega)]; rfl
    · cases w.nodes[tip]? <;> simp [guard, l]
  all_goals simp only [step, steps_coin, e] <;> rfl
end
/-- no coin of step T or later -/
def Old (T : Nat) : Term → Prop
  | .coin a _ => a % 3 = 0 → a < 3 * T | .cons a b => Old T a ∧ Old T b | .h _ a => Old T a | _ => True
variable {T : Nat} {lt : Term → Term → Bool}
theorem old_list : ∀ {xs : List Term}, Old T (.ofList xs) ↔ ∀ x ∈ xs, Old T x
  | [] => by simp [Term.ofList, Old] | x :: xs => by simp [Term.ofList, Old, old_list (xs := xs)]
theorem old_built {ok} (h : ∀ x, ok x = true → Old T x) : ∀ x b, Term.built ok b x = true → Old T x := by
  intro x; induction x with
  | cons a b p q => intro k e; cases k <;> simp [Term.built] at e; exact ⟨p _ e.1, q _ e.2⟩
  | h g a p => intro k e; cases k <;> simp [Term.built] at e; exact e.elim (h _) (p _)
  | coin a b => intro k e; cases k <;> simp [Term.built] at e; exact h _ e
  | _ => exact fun _ _ => trivial
theorem old_closed : ChainCircuits.Closed (symOps lt) (Old T) := ⟨fun _ _ h => old_list.2 h, fun _ => trivial⟩
theorem run_noV {P Hs low accts roles} (hP : P.Ok) (hv : P.vt = .empty) (pl : PubLaw (symOps lt) P Hs) (law : ChainCircuits.Sound (symOps lt) P Hs) {w : World (coreR (symOps lt) P Hs low)} {ms}
    (r : run (symEnv accts roles lt) (World.start _) ms = some w) : Clean (Old w.t) w := by
  have D : Duty (coreR (symOps lt) P Hs low) { symEnv accts roles lt with coin := fun t i => if t < w.t then .coin (3 * t) i else .num 0 } (Old w.t) :=
    core_duty old_closed pl (virtPub_empty hv) hP law (fun K x k e => old_built (fun y q => k y (by simpa using q)) x _ e)
      (fun t i => by dsimp only; split; exact fun _ => (by omega); trivial) (fun t i => by show _ → _; omega) (fun t => by show _ → _; omega)
      fun p j => by simp [pak, pakV, key, box, symOps, symEnv, Old, Term.ofList]
  have : ∀ b u G, Inv (symEnv accts roles lt) u G → run (symEnv accts roles lt) u b = some w → Clean (Old w.t) u → Clean (Old w.t) w := fun b => by
    induction b with
    | nil => intro u _ _ e o; cases e; exact o
    | cons m b ih =>
      intro u G i rb o; obtain ⟨v, st, rb⟩ := LedgerRules.run_cons rb; have iv := (LedgerRules.step_ok i st).inv
      have l := (run_ok iv rb).1.le.t; have t := (LedgerRules.Criterion.step_nx i st).t
      exact ih v _ iv rb (step_clean D o ((step_coin (fun t l => funext fun i => if_pos (by omega)) m).trans st) fun _ _ => trivial)
  exact this ms _ _ inv_start r ⟨nofun, all_one nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
#print axioms run_noV
end DevicePrivacy.LedgerRules.Priv.Age
