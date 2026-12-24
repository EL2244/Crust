import Caller.Served
/-! Forgery against calling programs, and the step to the game. -/
namespace Threshold.Caller
open Skel Lang Moulin Classical
open E2E (Y)
variable (tests : Test → Proc) {Q σ : Type} (m : Machine Q σ) (W : Num → Com)

/-- As won and succ, with Approved in the place of Signed. -/
noncomputable def forged (verify : Bytes → Bytes → Bytes → Prog Q Y (Option Bool)) (s : World σ × List Approval) (o : Forgery) : Prog Q Y Bool :=
  if s.1.flag then .ret true
  else if ¬ s.1.NoGood W ∧ s.1.Born m o.1.nat ∧ ¬ Approved W s.2 o.1.nat o.2.1.nat then (verify o.1.nat o.2.1.nat o.2.2.nat).map (· != some false)
  else .ret false
noncomputable def served (verify : Bytes → Bytes → Bytes → Prog Q Y (Option Bool)) (A : Prog (Move Q) Ans Forgery) : Rat :=
  (((A.via (serve tests m W) (Moulin.start σ, [])).bind fun r => forged m W verify r.2 r.1).run (lazy (MM.univ Y)) []).Pr (·.1)

/-- The command of the game by which a move is counted. -/
def Move.counts : Move Q → Cmd Q
  | .xof p => .xof p | .make p => .make p | .claim p ek => .claim p ek | .copy h kg => .copy h kg
  | .frame f => if f.asked.entry ∈ [1, 2, 3, 4] then .start f.who (entryOf f.asked.entry) 0 0 0 [] [] else .call 0 .first [] []
/-- Each adversary A against calling programs gives the adversary front W A in the game, which wins at least as often and keeps the five budgets. -/
def Fronts (code : Entry → Proc) (front : (Num → Com) → Prog (Move XQ) Ans Forgery → Adv XQ) : Prop :=
  ∀ W A, (∀ d, (W d).Fit) → served tests (codeMachine code) W Fips.verify A ≤ succ (codeMachine code) W Fips.verify (front W A) ∧
    ∀ c ∈ [Cmd.isXof, Cmd.isCall, Cmd.isMake, Cmd.isKeyRun, Cmd.isKeygen], ∀ n, A.Budget (c ·.counts) n → (front W A).Budget c n
/-- The rules can be kept: in one world there are frames within them on which an honest party starts each kind of run, and calls each entry of l on a process. -/
def Reached (l : List Entry) : Prop := ∃ (W : Num → Com) (w : World Store), (∀ d, (W d).Fit) ∧
  (∀ e ∈ [Entry.keygen, .batch, .leave, .join], ∃ f : Frame, f.Kept W w ∧ Honest W f.who ∧ ∃ o msg priv, f.order tests W w = .start e o msg priv) ∧
  ∀ e ∈ l, ∃ f : Frame, f.Kept W w ∧ Honest W f.who ∧ w.procs[f.slot]?.isSome ∧ ∃ msg yes, f.order tests W w = .call e msg yes

end Threshold.Caller
