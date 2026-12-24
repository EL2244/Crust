import RobustTables.Statement.Sworn.Blame
import RobustTables.Proof.Blame.Counts
import RobustTables.Proof.Sworn.Shared
import RobustTables.Proof.Sound.Paths
import SeedEngine.Proof.ChainTable

/-! # Blame with accounts as messages: the two runs

The simulated run is played with a record of chains of digests and with counts. The ideal run has cheaters that hold the simulation of accounts and signatures. -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}

/-! ## The simulated run, with a record -/
/-- A prover and a claim. -/
abbrev Named' (X : Firm p) := p.Party × (X.Fore ⊕ X.Aft)
variable (Y C) in
/-- A statement, and the hand of the prover under each digest. -/
abbrev Val := Y.Statement × (Y.Dg → (Y.accounting C).Hand)
variable (Y C) in
/-- The calls on names and steps with their answers, and the values at the first call on each name. -/
abbrev Chains := Tb (Named' X) Y.Dg (Y.accounting C).Part (Y.accounting C).Coins × (Named' X → Option (Val Y C))
variable (Y C) in
/-- The state of the simulator, of accounts and signatures, the record of calls, and the state of the holders. -/
abbrev Upper := ((X.Front × Set Item × Prop) × Y.Oath C) × Log Y C × Keys Y × Note Y C × X.State
def deedFee : Bytes ⊕ Y.Deed C → Count | .inl _ => (1, 0, 0) | .inr x => if x.Tries then (0, 1, 0) else (0, 0, 1)
/-- The transcript of a corrupt prover is caught, and that of an honest one has met no node. -/
def Safe' (j : p.Party) (v : Val Y C) (st : Y.Dg) (t : (Y.accounting C).Talk) : Prop := Checks.Valid (G := (Y.accounting C).toChecks) v.1 →
  (j ∈ C → Checks.Caught (G := (Y.accounting C).toChecks) v.1 t (v.2 st)) ∧ (j ∉ C → ¬ Checks.Stops (G := (Y.accounting C).toChecks) v.1 t)
/-- The record holds a chain that has met a node or has freed a false account. -/
def Freed (R : Chains Y C) : Prop := ∃ x v st d t, Leads R.1 x st d t ∧ R.2 x = some v ∧ ¬ Safe' x.1 v st t
variable (C' : Finset p.Party) (Q : ℕ) (key : Key)
def valOf (k : Y.Streams C) (j : p.Party) (S : Y.Statement) (W : X.World) : Val Y C := (S, fun st => withKnown k j st S j (handOf Y C' W j))
/-- The named streams, or none. -/
def streams (O : Y.Oath C) : X.Side × Y.Streams C := O.fixed.getD ({}, 0, 0)
/-- The values for the name that a call may hash. -/
def valuing (u : Upper Y C) : Bytes ⊕ Y.Deed C → Y.Code C (Val Y C) :=
  let s := u.2.2.2.2; let k := streams u.1.2
  let v (j : p.Party) (c : X.Fore ⊕ X.Aft) : Y.Code C (Val Y C) := do
    let S ← statement (truePorts key s).early (truePorts key s).late s.1 j c
    valOf C' k.2 j S <$> trueWorld key s (sourcesOf c) k.1
  fun | .inr (.ask (.name j c)) => v j c | .inr (.prove j c) => v j c | _ => pure (fun c => plain c [], 0)
/-- Records the calls on names and steps. -/
def recording (v : Val Y C) : (z : Y.Oracle C) → Chains Y C → Y.Code C (Oracle.Val z × Chains Y C)
  | .inr (.inl (.name j c)), R => (fun a : Y.Dg => (a, update R.1 (.name (j, c)) (R.1 (.name (j, c)) <|> some a), update R.2 (j, c) (R.2 (j, c) <|> some v))) <$>
      extra (.inl (.name j c))
  | .inr (.inl (.step r d e)), R => (fun a : Y.Dg × (Y.accounting C).Coins => (a, update R.1 (.step r d e) (R.1 (.step r d e) <|> some a), R.2)) <$>
      extra (.inl (.step r d e))
  | z, R => (·, R) <$> call (R := Oracle.Val) z
/-- One call, answered by the simulator in the game below. -/
def whole (x : Bytes ⊕ Y.Deed C) (u : Upper Y C) : Y.Code C (Two (fun _ => Out) Ledger.Deed.Reply x × Upper Y C) :=
  (fun r => (r.1.1.1.1.1, r.1.1.1.1.2, r.1.1.1.2, r.1.1.2, r.1.2, r.2)) <$>
    ((lowered (own (V := Extra.Val)) (feigned' C' x u.1) u.2.1 u.2.2.1).serve noting u.2.2.2.1).serve (playing C' Q key) u.2.2.2.2
/-- The call has signed a text, from the keys `b` to the keys `b'`, and its reply holds no signature that passes. -/
def Fails (b b' : Keys Y) : (x : Bytes ⊕ Y.Deed C) → Two (fun _ => Out) Ledger.Deed.Reply x → Prop
  | .inr (.prove j _), r => ∃ m, b'.signed = (j, m) :: b.signed ∧ ¬ ∃ t σ, r = some (t, some σ) ∧ Y.Γ.checks (b.key j).1 m σ
  | .inr (.sign j ..), r => ∃ m, b'.signed = (j, m) :: b.signed ∧ ¬ ∃ σ, r = some σ ∧ Y.Γ.checks (b.key j).1 m σ
  | _, _ => False
variable (Y C) in
/-- Counts, chains, whether a signature has failed, and all else. -/
structure Sim where (count : Count) (chains : Chains Y C) (failed : Prop) (up : Upper Y C)
/-- The same, with the record. -/
def watch (x : Bytes ⊕ Y.Deed C) (u : Sim Y C) : Y.Code C (Two (fun _ => Out) Ledger.Deed.Reply x × Sim Y C) := do
  let r ← (whole C' Q key x u.up).serve (recording (← valuing C' key u.up x)) u.chains
  pure (r.1.1, ⟨u.count + deedFee x, r.2, u.failed ∨ Fails u.up.2.2.1 r.1.2.2.2.1 x r.1.1, r.1.2⟩)
def Sim.start (b : Keys Y) : Sim Y C := ⟨0, (fun _ => none, fun _ => none), False, (({}, ∅, False), {}), .start, b, [], {}, {}, {}⟩
namespace Sim
variable (u : Sim Y C)
abbrev front : X.Front := u.up.1.1.1
abbrev oath : Y.Oath C := u.up.1.2
abbrev log : Log Y C := u.up.2.1
abbrev book : Keys Y := u.up.2.2.1
abbrev note : Note Y C := u.up.2.2.2.1
abbrev state : X.State := u.up.2.2.2.2
/-- Two summaries have one digest, a chain is lucky, or a signature has failed. -/
def Bad : Prop := Clash summaryOf u.note ∨ Freed u.chains ∨ u.failed
end Sim
/-- The run from the keys `b`, with a test at its end. -/
def watchedFrom {α : Type} (A : Y.Player C α) (test : X.Look α) (b : Keys Y) : Y.Code C (Prop × Sim Y C) := do
  let r ← A.serve (watch C' Q key) (.start b)
  (·, r.2) <$> lift (test r.1 r.2.state.1 r.2.state.2.1.toCore r.2.state.2.2)
def watched {α : Type} (A : Y.Player C α) (test : X.Look α) : Y.Code C (Prop × Sim Y C) := do watchedFrom C' Q key A test (← sample (Y.Γ.start p.N))

/-! ## The cheaters of the ideal run -/
/-- Code of the cheaters of `Progress`. -/
abbrev Peeps (X : Firm p) := Prog (Bytes ⊕ X.Peep) (Two (fun _ => Out) Firm.Peep.Reply)
def peer (x : X.Peep) : Peeps X x.Reply := call (R := Two (fun _ => Out) (Firm.Peep.Reply (X := X))) (.inr x)
/-- The moves that the cheaters can make. -/
def peeping : (x : X.Move) → Peeps X (Option x.Reply)
  | .ask z => some <$> peer (.early z)
  | .keys a => some <$> peer (.keys a)
  | .shown y => some <$> peer (.shown y)
  | .late (.hash z) => some <$> peer (.hash z)
  | .late (.ask (.known _)) => pure none
  | .late (.ask z) => some <$> peer (.late z)
  | .late (.masks d) => some <$> peer (.masks d)
  | .late (.probe v i j k) => some <$> peer (.probe v i j k)
  | .late (.call (.plus κ l i) _) => (fun r : Plus => some (r, none)) <$> peer (.plus κ l i)
  | _ => pure none
variable (Y C) in
/-- Functions for the further oracles. -/
abbrev Extras := (z : Y.Extra C) → z.Val
section Inside
variable (e : Extras Y C) (F : X.Front) (told : p.Party → Prop)
/-- The ports of the simulator, where `told` holds the honest parties that have passed the ideal test. -/
def ports : Ports Y C (Bytes ⊕ X.Peep) (Two (fun _ => Out) Firm.Peep.Reply) where
  early z := peer (.early z)
  late z := peer (.late z)
  extra
    | .inl (.pad l x k) => if Meets C x ∧ k = (e (.inr ()) : PairKeys X) x then (fun π : Sym2 p.Party → l.Msg X.R => π x) <$> peer (.late (.known l))
        else pure (e (.inl (.pad l x k)))
    | z => pure (e z)
  world src side := src.disputes.foldlM (fun (W : X.World) d => (fun r => { W with masks := update W.masks d r }) <$> peer (.masks d))
      { named F src side with pair := fun x => if Meets C x then (e (.inr ()) : PairKeys X) x else 0 }
  told j _ := pure (told j)
  holds j _ _ := pure (told j)
def inside : (x : Bytes ⊕ Y.Deed C) → Y.Oath C →
    Y.Over C (Bytes ⊕ X.Peep) (Two (fun _ => Out) Firm.Peep.Reply) (Two (fun _ => Out) Ledger.Deed.Reply x × Y.Oath C)
  | .inl z, O => (·, O) <$> port (call (R := Two (fun _ => Out) (Firm.Peep.Reply (X := X))) (.inl z))
  | .inr (.move x), O => (·, O) <$> port (peeping x)
  | .inr x, O => deed C' (ports e F told) F O True x
variable (Y C) in
/-- What the cheaters hold of accounts and signatures. -/
abbrev Held' := Y.Oath C × Log Y C × Keys Y
/-- Code of the network, run by the cheaters. -/
def within {α : Type} (c : Y.Player C α) (u : Held' Y C) : Peeps X (α × Held' Y C) :=
  (fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) <$> lowered (fun z => pure (e z)) (c.serve (inside C' e F told) u.1) u.2.1 u.2.2
end Inside
/-- Named points, with residues modulo `P`. -/
def trim (m : Wire.Named X.R) : Wire.Named X.R := let r (x : X.R.L) := X.R.up (X.R.pr x)
  { m with gram := fun i j => r (m.gram i j), second := fun i j => r (m.second i j), mask := fun j => r (m.mask j) }
variable (Z : Y.Cheats C)
/-- The part of the network that runs under a word. -/
def clerk : (w : X.Word) → Y.Net Z.σ → Y.Player C (w.Reply × Y.Net Z.σ)
  | .name y, N => (fun r => ((trim r.1.1, r.1.2), { r.2 with
      fixed := r.2.fixed ∪ {x | y = some x}, front := r.2.front.note Set.univ (trimmed (.name y r.1.1 r.1.2)) })) <$> Ledger.tell Z (.word (.name y)) N
  | .hear .key k, N => do
    let (_, N) ← Ledger.tell Z (.word (.hear .key k)) N
    C.toList.forM fun j => (fun _ => ()) <$> Ledger.does (.secret j)
    let (s, N) ← Ledger.tell Z .fix N; Ledger.does (.fix s.1 s.2); pure ((), N)
  | .round S (.sign d ψ other) _, N => Ledger.network Z (.inr (.round S (.sign d ψ other))) N
  | .round S r h, N => (fun b => let a j := if j ∈ S ∩ C then b.1 j else h j; (a, noted r a b.2)) <$> Ledger.tell Z (.word (.round S r h)) N
  | .account S c _, N => (fun r : (p.Party → Option Prop) × _ => (fun j => (r.1 j).map (decide ·), r.2)) <$> Ledger.network Z (.inr (.account S c)) N
  | .pair j l d ψ ψ', N => (fun r => ((), r.2)) <$> Ledger.network Z (.inr (.pair j l d ψ ψ')) N
  | w, N => Ledger.tell Z (.word w) N
/-- The honest parties that have answered. -/
def toldBy : X.Word → p.Party → Prop | .round _ _ h => (h · ≠ none) | .account _ _ h => (h · ≠ none) | _ => fun _ => False
/-- The cheaters of the ideal run. -/
@[reducible] def cheats (e : Extras Y C) (b : Keys Y) : X.Cheats where
  σ := Y.Net Z.σ × Held' Y C
  start := ({ own := Z.start }, {}, .start, b)
  act w u := (fun r => (r.1.1, r.1.2, r.2)) <$> within C' e u.1.front (toldBy w) (clerk Z w u.1) u.2

/-! ## Hosts under fixed functions -/
variable (g : Fns Y C)
def extras : Extras Y C := fun z => g (.inr z)
/-- A call of the network in the simulated run. -/
def onDeed (x : Bytes ⊕ Y.Deed C) (u : Sim Y C) : PMF (Two (fun _ => Out) Ledger.Deed.Reply x × Sim Y C) := fixed g (watch C' Q key x u)
/-- The counts and the state of the holders in the ideal run. -/
abbrev Ideal (X : Firm p) := Count × X.State
/-- A move in the ideal run. -/
def onMove (x : Bytes ⊕ X.Move) (v : Ideal X) : PMF (Two (fun _ => Out) Firm.Move.Reply x × Ideal X) :=
  (fixed (low g) (Firm.host C C' Q key x v.2)).map fun r => (r.1, v.1 + moveFee x, r.2)
/-- An order in the simulated run. -/
abbrev simOrder := under (onDeed C' Q key g) (Ledger.network Z)
/-- An order in the ideal run. -/
abbrev idealOrder (b : Keys Y) := under (onMove C' Q key g) (Firm.network C (cheats C' Z (extras g) b))
/-- A call of the cheaters in the ideal run, while the items `M` are fixed. -/
abbrev onPeep (M : Set Item) := under (onMove C' Q key g) (Firm.peep M)
/-- A path of calls in the simulated run. -/
abbrev Acts {α : Type} (c : Y.Player C α) (u : Sim Y C) (a : α) (u' : Sim Y C) : Prop :=
  Path (fun x u r u' => (r, u') ∈ (onDeed C' Q key g x u).support) c u a u'

end RobustTables.Blame
