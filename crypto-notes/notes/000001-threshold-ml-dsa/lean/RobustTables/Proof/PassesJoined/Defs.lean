import RobustTables.Statement.Joined.Blame
import RobustTables.Proof.Joined.Game.Shared
import RobustTables.Proof.Blame.Tools

/-! # Blame with joined accounts and the run on messages: the two runs

The simulated run has simulated accounts and signatures, and its runs for `u` have true words and tallies on a nonce and a key of zero. The ideal run has cheaters that hold all of these. -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
export RobustTables.Blame (bare)

/-! ## The game below -/
variable (J) in
/-- The calls on the chains of runs, with their answers. -/
abbrev Trail := Tb (Name × Bytes) J.R.Dg J.R.Reply J.R.Coins
variable (J C) in
/-- The state of the game below, with the record of these calls. -/
abbrev Low := J.Inside C × Trail J
/-- A nonce and a key of zero, and `r = -e_u`. -/
def blanked (e : Name → Fin 256 → Short) : Course.Under := ⟨0, 0, -e⟩
/-- The values `e_u`. -/
def opened (s : X.State) : Name → Fin 256 → Short := fun a => (s.2.2.nonces a).reply
variable (U : Sets p.Party p.f) (w : Hid J C) (Q : ℕ) (key : Key)
/-- One step of a run under true words and tallies, as code over the oracles of runs. -/
def stepping (F : X.Front) (e : Name → Fin 256 → Short) (T : J.R.Track) (S : Seats J C) (x : J.R.Turn C) :
    Prog (J.R.Extra C) Course.Extra.Val ((x.Reply × J.R.Track × Option (p.Party × Name × J.R.Sight)) × Seats J C) :=
  ((Course.running (Q := Empty) (A := fun _ => Unit) U F (blanked e) T x).serve
    (fun | .inl z, s => (·, s) <$> call (R := Two (fun _ : Empty => Unit) Course.Extra.Val) z | .inr z, s => Course.trueTools w.1 w.2 z s) S).via
    fun | .inl z => z.elim | .inr z => call z
/-- Records the calls on chains. -/
def trailing : (z : J.R.Extra C) → Trail J → Prog (J.R.Extra C) Course.Extra.Val (z.Val × Trail J)
  | .inl z, T => (fun a => (a, update T z (T z <|> some a))) <$> call (R := Course.Extra.Val) (.inl z)
  | .inr z, T => (·, T) <$> call (R := Course.Extra.Val) (.inr z)
/-- One call of the game below. -/
def below : (x : J.R.Calls C) → Low J C → J.R.Below C (Course.Oracle X) Course.Oracle.Val (x.Reply × Low J C)
  | .inl z, s => (·, s) <$> lift (call (R := Course.Oracle.Val) (.inl (.inl (.inl z))))
  | .inr (.inl x), s => (fun r => (r.1, ((r.2, s.1.1.2), s.1.2), s.2)) <$> lift (Course.shownMoved J.R (Firm.move C U.1 Q key) x s.1.1.1)
  | .inr (.inr x), s => (fun r => (r.1.1.1, (Knitting.passed s.1 r.1.1.2.1 r.1.1.2.2, r.1.2), r.2)) <$>
      ((stepping U w s.1.1.1.1 (opened s.1.1.1) s.1.1.2.1 s.1.2 x).serve trailing s.2).via (own (V := Course.Extra.Val))
/-- The game below, beside the further oracles. -/
def playing : (z : J.Inner C) → Low J C → J.Code C (Inner.Val z × Low J C)
  | .inl x, s => lift (below U w Q key x s)
  | .inr z, s => (·, s) <$> extra z
variable (J C) in
def first : Low J C := (Knitting.first J C, fun _ => none)
/-- The simulator in the game below, with the record of its calls and a test at the end. -/
def simRun {α : Type} (A : J.Player C α) (test : X.Look α) : J.Code C (Prop × Note J C × Trail J) := do
  let r ← ((Knitting.core U A).serve noting []).serve (playing U w Q key) (first J C)
  (·, r.1.2, r.2.2) <$> lift (lift (test r.1.1 r.2.1.1.1.1 r.2.1.1.1.2.1.toCore r.2.1.1.1.2.2))
variable (J C) in
abbrev Right := ((J.Board × Set Item × Prop) × J.Oath C) × Log J C × Keys J.Y × Note J C × Low J C × Unit
/-- The host of the calls of the simulator. -/
def inner (g : Fns J C) : (z : J.Inner C) → Note J C × Low J C × Unit → PMF (Inner.Val z × Note J C × Low J C × Unit) :=
  under (under (byFun g) (playing U w Q key)) noting
def right (g : Fns J C) : (x : Bytes ⊕ J.Deed C) → Right J C → PMF (Two (fun _ => Out) Knit.Deed.Reply x × Right J C) :=
  under (tower (own (V := Extra.Val)) (inner U w Q key g)) (feigned U)

/-! ## The simulated run, with a record -/
variable (J) in
/-- A prover and a matter. -/
abbrev Named' := p.Party × J.Matter
variable (J C) in
/-- A statement, and the hand of the prover under each digest. -/
abbrev Val := J.Statement × (J.Y.Dg → (J.accounting C).Hand)
variable (J C) in
/-- The calls on names and steps of accounts with their answers, and the values at the first call on each name. -/
abbrev Chains := Tb (Named' J) J.Y.Dg (J.accounting C).Part (J.accounting C).Coins × (Named' J → Option (Val J C))
variable (J C) in
/-- The state of the simulator, of accounts and signatures, the record of calls, and the game below. -/
abbrev Upper := ((J.Board × Set Item × Prop) × J.Oath C) × Log J C × Keys J.Y × Note J C × Low J C
def deedFee : Bytes ⊕ J.Deed C → Count | .inl _ => (1, 0, 0) | .inr x => if x.Tries then (0, 1, 0) else (0, 0, 1)
/-- The transcript of a corrupt prover is caught, and that of an honest one has met no node. -/
def Safe' (j : p.Party) (v : Val J C) (st : J.Y.Dg) (t : (J.accounting C).Talk) : Prop := Groups.Valid (G := (J.accounting C).toChecks) v.1 →
  (j ∈ C → Groups.Caught (G := (J.accounting C).toChecks) v.1 t (v.2 st)) ∧ (j ∉ C → ¬ Checks.Stops (G := (J.accounting C).toChecks) (flat C v.1) t)
/-- The record holds a chain of an account that has met a node or has freed a false account. -/
def Freed (R : Chains J C) : Prop := ∃ x v st d t, Leads R.1 x st d t ∧ R.2 x = some v ∧ ¬ Safe' x.1 v st t
/-- Two calls on chains of runs have one digest, or a coin meets a node. -/
def Knotted (T : Trail J) : Prop := ¬ (Proof.Chain.Clean T ∧ Proof.Chain.Safe T fun _ _ t => ∀ y ∈ t, ¬ SeedEngine.Meets J.R.node y.2.2)
def valOf (k : J.Streams C) (j : p.Party) (S : J.Statement) (W : J.World C) : Val J C := (S, fun st => withKnown k j st S j (hand U W j))
/-- The named streams, or none. -/
def streams (O : J.Oath C) : X.Side × J.Streams C := O.fixed.getD ({}, 0, 0)
/-- The statement for a matter, from the oracles. -/
def stating (F : X.Front) (j : p.Party) : J.Matter → J.Code C J.Statement
  | .inl c => (fun S r => Groups.lone (wider S r)) <$> Ledger.statement (fun z => lift (lift (Firm.early z))) (fun z => lift (lift (lift (Firm.asked z)))) F j c
  | .inr y => pure (J.account y.1 j y.2)
/-- What the simulator holds of the wires, from the oracles. -/
def holdingOf (B : J.Board) (src : X.Sources) (runs : List Name) (side : X.Side) : J.Code C (J.World C) := do
  let t : Sym2 p.Party → X.R.K ← extra (.inr ())
  (·, { known := B.known, offers := fun b => if b ∈ runs then (B.offers b).map (·, 0) else none }) <$>
    src.disputes.foldlM (fun (W : X.World) d => (fun r : Sym2 p.Party → X.Both => { W with masks := update W.masks d fun e => if Meets C e then r e else 0 }) <$>
      lift (lift (lift (Firm.masksOf d)))) { Ledger.named B.front src side with pair := fun e => if Meets C e then t e else 0 }
/-- The values for the name that a call may hash. -/
def valuing (u : Upper J C) : Bytes ⊕ J.Deed C → J.Code C (Val J C) :=
  let B := u.1.1.1; let k := streams u.1.2
  let v (j : p.Party) (c : J.Matter) : J.Code C (Val J C) := do
    let S ← stating B.front j c
    valOf U k.2 j S <$> holdingOf B (sourcesOf c).1 (sourcesOf c).2 k.1
  fun | .inr (.ask (.name j c)) => v j c | .inr (.prove j c) => v j c | _ => pure (fun _ => ⟨[], [], 0, [], []⟩, 0)
/-- Records the calls on names and steps. -/
def recording (v : Val J C) : (z : J.Oracle C) → Chains J C → J.Code C (Oracle.Val z × Chains J C)
  | .inr (.inl (.name j c)), T => (fun a : J.Y.Dg => (a, update T.1 (.name (j, c)) (T.1 (.name (j, c)) <|> some a), update T.2 (j, c) (T.2 (j, c) <|> some v))) <$>
      extra (.inl (.name j c))
  | .inr (.inl (.step r d e)), T => (fun a : J.Y.Dg × (J.accounting C).Coins => (a, update T.1 (.step r d e) (T.1 (.step r d e) <|> some a), T.2)) <$>
      extra (.inl (.step r d e))
  | z, T => (·, T) <$> call (R := Oracle.Val) z
/-- One call, answered by the simulator in the game below. -/
def whole (x : Bytes ⊕ J.Deed C) (u : Upper J C) : J.Code C (Two (fun _ => Out) Knit.Deed.Reply x × Upper J C) :=
  (fun r => (r.1.1.1.1.1, r.1.1.1.1.2, r.1.1.1.2, r.1.1.2, r.1.2, r.2)) <$>
    ((lowered (own (V := Extra.Val)) (feigned U x u.1) u.2.1 u.2.2.1).serve noting u.2.2.2.1).serve (playing U w Q key) u.2.2.2.2
/-- The call has signed a text, from the keys `b` to the keys `b'`, and its reply holds no signature that passes. -/
def Fails (b b' : Keys J.Y) : (x : Bytes ⊕ J.Deed C) → Two (fun _ => Out) Knit.Deed.Reply x → Prop
  | .inr (.prove j _), r => ∃ m, b'.signed = (j, m) :: b.signed ∧ ¬ ∃ t σ, r = some (t, some σ) ∧ J.Y.Γ.checks (b.key j).1 m σ
  | .inr (.sign j ..), r => ∃ m, b'.signed = (j, m) :: b.signed ∧ ¬ ∃ σ, r = some σ ∧ J.Y.Γ.checks (b.key j).1 m σ
  | _, _ => False
variable (J C) in
/-- Counts, chains, whether a signature has failed, and all else. -/
structure Sim where (count : Count) (chains : Chains J C) (failed : Prop) (up : Upper J C)
/-- The same, with the record. -/
def watch (x : Bytes ⊕ J.Deed C) (u : Sim J C) : J.Code C (Two (fun _ => Out) Knit.Deed.Reply x × Sim J C) := do
  let r ← (whole U w Q key x u.up).serve (recording (← valuing U u.up x)) u.chains
  pure (r.1.1, ⟨u.count + deedFee x, r.2, u.failed ∨ Fails u.up.2.2.1 r.1.2.2.2.1 x r.1.1, r.1.2⟩)
def Sim.start (b : Keys J.Y) : Sim J C := ⟨0, (fun _ => none, fun _ => none), False, (({}, ∅, False), {}), .start, b, [], first J C⟩
namespace Sim
variable (u : Sim J C)
abbrev board : J.Board := u.up.1.1.1
abbrev front : X.Front := u.up.1.1.1.front
abbrev oath : J.Oath C := u.up.1.2
abbrev log : Log J C := u.up.2.1
abbrev book : Keys J.Y := u.up.2.2.1
abbrev note : Note J C := u.up.2.2.2.1
abbrev low : Low J C := u.up.2.2.2.2
abbrev inside : J.Inside C := u.up.2.2.2.2.1
abbrev state : X.State := u.up.2.2.2.2.1.1.1
abbrev track : J.R.Track := u.up.2.2.2.2.1.1.2.1
abbrev seats : Seats J C := u.up.2.2.2.2.1.2
abbrev trail : Trail J := u.up.2.2.2.2.2
/-- Two summaries have one digest, a chain of an account is lucky, a signature has failed, or a chain of a run is knotted. -/
def Bad : Prop := Clash summaryOf u.note ∨ Freed u.chains ∨ u.failed ∨ Knotted u.trail
end Sim
/-- The run from the keys `b`, with a test at its end. -/
def watchedFrom {α : Type} (A : J.Player C α) (test : X.Look α) (b : Keys J.Y) : J.Code C (Prop × Sim J C) := do
  let r ← A.serve (watch U w Q key) (.start b)
  (·, r.2) <$> lift (lift (test r.1 r.2.state.1 r.2.state.2.1.toCore r.2.state.2.2))
def watched {α : Type} (A : J.Player C α) (test : X.Look α) : J.Code C (Prop × Sim J C) := do watchedFrom U w Q key A test (← sample (J.Y.Γ.start p.N))

end RobustTables.Passes.Onward
