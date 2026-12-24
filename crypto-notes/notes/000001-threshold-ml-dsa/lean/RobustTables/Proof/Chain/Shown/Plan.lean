import RobustTables.Statement.Chain.Shown
import RobustTables.Proof.Run.Plan

/-! # The run for `u` with `e_u` shown early: the caller of the inner game, and the steps as claims -/
noncomputable section
namespace RobustTables.Shown
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course Run
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
section
variable {β : Type} (U : Sets p.Party p.f) (N : ℕ) (key : Key) (g : Run.Base X β)
/-- All but the steps of the run, as a host that calls the inner game. -/
def outer : (x : Y.Calls C) → (X.State × β) × Prop × Cut → Caller Y C (x.Reply × (X.State × β) × Prop × Cut) :=
  let play (x : X.Move) (s : X.State × β) : Caller Y C (x.Reply × X.State × β) :=
    (fun r => (r.1.1, r.1.2, r.2)) <$> sample (lawWith g (move C U.1 N key x s.1) s.2)
  fun
  | .inl z, s => (fun r => (r.1, (s.1.1, r.2), s.2)) <$> sample (g (.inl (.inl (.inl z))) s.1.2)
  | .inr (.inl x), (s, broken, D) => (fun r => (r.1, r.2, broken, leaving (Y := Y) (C := C) D (.inr (.inl x)))) <$> shownMoved Y play x s
  | .inr (.inr x), (s, broken, D) => do
    let D := leaving D (.inr (.inr x))
    let r : x.Reply × Passed Y ← call (R := Run.Ask.Ans) ⟨unnamed s.1.1 D, (trueUnder key s.1.2.2).less X D, x⟩
    r.2.elim (pure (r.1, s, broken, D)) fun y => (fun t => (r.1, t.2, broken ∨ BreaksRead s.1 D y.2.1 y.2.2, D)) <$> play (.pass y.1 y.2.1 y.2.2.first.2) s
/-- The adversary with the holders, the oracles and the vault. -/
def caller {α : Type} (P : Y.Player C α) (t : β) : Caller Y C (α × (X.State × β) × Prop × Cut) := P.serve (outer U N key g) ((({}, {}, {}), t), False, fun _ => none)
end
variable (Y C) (U : Sets p.Party p.f)
/-- The counts of all programs in the proof. -/
def Counts : Prop := ∀ (β α : Type) (N : ℕ) (key : Key) (g : Run.Base X β) (P : Y.Player C α) (t : β) (h h' m : ℕ), P.Calls h h' m →
  Law.Calls Run.Ask.Chains (caller U N key g P t) (h' + m) ∧ Counted (P.serve (shownHost U N key) (({}, {}, {}), {}, False, fun _ => none)) ⟨h', h', m, m, m⟩
/-- The game with true values and simulated tools is the inner game of its caller. -/
def FoldTrue : Prop := ∀ (β α : Type) (N : ℕ) (key : Key) (g : Run.Base X β) (P : Y.Player C α) (t : β) (F : α × X.State × β → ℝ≥0∞), (∀ a, F a ≤ 1) →
  mean (lawWith (machine g) (P.serve (shownHost U N key) (({}, {}, {}), {}, False, fun _ => none)) (t, {}))
      (fun r => if r.2.2.Foul ∨ r.1.2.2.2.1 then 1 else F (r.1.1, r.1.2.1, r.2.1)) ≤
    mean (lawWith (world U id) (caller U N key g P t) ({}, {})) fun r => if r.2.2.Foul ∨ r.2.1.Broken then 1 else F (r.1.1, r.1.2.1)
/-- The game of the simulator is the inner game of the same caller on the values of the simulator. -/
def FoldBlank : Prop := ∀ (β α : Type) (N : ℕ) (key : Key) (g : Run.Base X β) (P : Y.Player C α) (t : β),
  (lawWith (world U blank) (caller U N key g P t) ({}, {})).map (fun r => (r.1.1, r.1.2.1)) =
    (lawWith g (played C U.1 N key (unshown U P)) t).map fun r => (r.1.1, r.1.2, r.2)

end RobustTables.Shown
