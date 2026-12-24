import RobustTables.Proof.PassesJoined.Defs

/-! # Blame with joined accounts and the run on messages: the cheaters of the ideal run, and hosts under fixed functions -/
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
variable (U : Sets p.Party p.f) (w : Hid J C) (Q : ℕ) (key : Key)

/-! ## The cheaters of the ideal run -/
variable (J C) in
/-- Functions for the oracles of runs and of accounts. -/
abbrev Extras := Links J C × ((z : J.Extra C) → z.Val)
variable (J C) in
/-- The calls of the cheaters of `Progress`, and the steps of runs. -/
abbrev Asks := (Bytes ⊕ X.Peep) ⊕ J.R.Turn C
abbrev Asks.Val : Asks J C → Type := Two (Two (fun _ => Out) Firm.Peep.Reply) Course.Turn.Reply
/-- The record with all parties ready. -/
def readied (F : X.Front) : X.Front := { F with stage := fun _ _ => .ready }
section Inside
variable (e : Extras J C) (F : X.Front) (v : Name → Fin 256 → Short) (told : p.Party → Prop)
/-- The ports of the simulator, where `told` holds the honest parties that have passed the ideal test. -/
def ports (B : J.Board) : Ports J C (Asks J C) Asks.Val where
  early z := lift (peer (.early z))
  late z := lift (peer (.late z))
  extra
    | .inl (.pad l x k) => if Meets C x ∧ k = (e.2 (.inr ()) : PairKeys X) x then (fun π : Sym2 p.Party → l.Msg X.R => π x) <$> lift (peer (.late (.known l)))
        else pure (e.2 (.inl (.pad l x k)))
    | z => pure (e.2 z)
  world src runs side := (·, { known := B.known, offers := fun b => if b ∈ runs then (B.offers b).map (·, 0) else none }) <$>
    src.disputes.foldlM (fun (W : X.World) d => (fun r => { W with masks := update W.masks d r }) <$> lift (peer (.masks d)))
      { Ledger.named B.front src side with pair := fun x => if Meets C x then (e.2 (.inr ()) : PairKeys X) x else 0 }
  told j _ := pure (told j)
  holds j _ _ := pure (told j)
  chain z := own (V := Course.Turn.Reply) (.ask z)
def inside : (x : Bytes ⊕ J.Deed C) → J.Oath C × J.Board → J.Over C (Asks J C) Asks.Val (Two (fun _ => Out) Knit.Deed.Reply x × J.Oath C × J.Board)
  | .inl z, s => (·, s) <$> port (lift (call (R := Two (fun _ => Out) (Firm.Peep.Reply (X := X))) (.inl z)))
  | .inr (.move (.inl x)), s => (·, s) <$> port (lift (peeping x))
  | .inr (.move (.inr x)), s => port do
    let r : x.Reply ← own (V := Course.Turn.Reply) x
    let K ← Knit.recorded (ports e told s.2) s.2 x r
    pure (some r, s.1, { (followed (s.2, ∅, False) (.inr x) r).1 with records := K })
  | .inr x, s => (fun r => (r.1, r.2, s.2)) <$> deed U (ports e told s.2) s.2 s.1 True x
/-- The cheaters take the steps of runs themselves. -/
def turning : (x : Asks J C) → J.R.Track × Seats J C → Peeps X (x.Val × J.R.Track × Seats J C)
  | .inl z, s => (·, s) <$> call z
  | .inr x, s => (fun r => (r.1.1, r.1.2.1, r.2)) <$> sample (fixed e.1 (stepping U w (readied F) v s.1 s.2 x))
variable (J C) in
/-- What the cheaters hold of accounts, signatures and runs. The board holds no named points. -/
abbrev Held' := J.Oath C × Log J C × Keys J.Y × J.Board × J.R.Track × Seats J C
/-- Code of the network, run by the cheaters. -/
def within {α : Type} (c : J.Player C α) (u : Held' J C) : Peeps X (α × Held' J C) :=
  (fun r => (r.1.1.1.1, r.1.1.1.2.1, r.1.1.2, r.1.2, { r.1.1.1.2.2 with front := {} }, r.2)) <$>
    (lowered (fun z => pure (e.2 z)) (c.serve (inside U e told) (u.1, { u.2.2.2.1 with front := F })) u.2.1 u.2.2.1).serve (turning U w e F v) u.2.2.2.2
end Inside
variable (Z : J.Cheats C)
/-- The part of the network that runs under a word. -/
def clerk : (x : X.Word) → J.Net Z.σ → J.Player C (x.Reply × J.Net Z.σ)
  | .name y, N => (fun r => ((trim (J.placed y r.1.1), r.1.2), { r.2 with
      fixed := r.2.fixed ∪ {x | y = some x}, front := r.2.front.note Set.univ (Ledger.trimmed (.name y (J.placed y r.1.1) r.1.2)) })) <$> Knit.tell Z (.word (.name y)) N
  | .hear .key k, N => do
    let (_, N) ← Knit.tell Z (.word (.hear .key k)) N
    C.toList.forM fun j => (fun _ => ()) <$> Knit.does (.secret j)
    let (s, N) ← Knit.tell Z .fix N; Knit.does (.fix s.1.1 s.1.2); let _ ← Knit.turn (.fix s.2); pure ((), N)
  | .hear (.nonce a c) r, N => Knit.tell Z (.word (.hear (.nonce a c) r)) N
  | .settle b (some K), N => Knit.run Z b K N
  | .round S (.sign d ψ other) _, N => Knit.network Z (.inr (.round S (.sign d ψ other))) N
  | .round S r h, N => (fun b => let a j := if j ∈ S ∩ C then b.1 j else h j; (a, Joint.noted r a b.2)) <$> Knit.tell Z (.word (.round S r h)) N
  | .account S c _, N => (fun r : (p.Party → Option Prop) × _ => (fun j => (r.1 j).map (decide ·), r.2)) <$> Knit.network Z (.inr (.account S c)) N
  | .pair j l d ψ ψ', N => (fun r => ((), r.2)) <$> Knit.network Z (.inr (.pair j l d ψ ψ')) N
  | x, N => Knit.tell Z (.word x) N
/-- The values `e_u` after a word. -/
def heard (v : Name → Fin 256 → Short) : X.Word → Name → Fin 256 → Short | .hear (.nonce a _) (some e) => update v a e | _ => v
/-- The cheaters of the ideal run. -/
@[reducible] def cheats (e : Extras J C) (b : Keys J.Y) : X.Cheats where
  σ := J.Net Z.σ × Held' J C × (Name → Fin 256 → Short)
  start := ({ own := Z.start }, ({}, .start, b, {}, {}, .start _, ()), 0)
  act x u := (fun r => (r.1.1, r.1.2, r.2, heard u.2.2 x)) <$> within U w e u.1.front u.2.2 (Blame.toldBy x) (clerk Z x u.1) u.2.1

/-! ## Hosts under fixed functions -/
variable (g : Fns J C)
def extras : Extras J C := ((mid g).links, fun z => g (.inr z))
/-- A call of the network in the simulated run. -/
def onDeed (x : Bytes ⊕ J.Deed C) (u : Sim J C) : PMF (Two (fun _ => Out) Knit.Deed.Reply x × Sim J C) := fixed g (watch U w Q key x u)
/-- A move in the ideal run. -/
def onMove (x : Bytes ⊕ X.Move) (v : Ideal X) : PMF (Two (fun _ => Out) Firm.Move.Reply x × Ideal X) :=
  (fixed (low g) (Firm.host C U.1 Q key x v.2)).map fun r => (r.1, v.1 + moveFee x, r.2)
/-- An order in the simulated run. -/
abbrev simOrder := under (onDeed U w Q key g) (Knit.network Z)
/-- An order in the ideal run. -/
abbrev idealOrder (b : Keys J.Y) := under (onMove U Q key g) (Firm.network C (cheats U w Z (extras g) b))
/-- A call of the cheaters in the ideal run, while the items `M` are fixed. -/
abbrev onPeep (M : Set Item) := under (onMove U Q key g) (Firm.peep M)
/-- One call in the simulated run. -/
abbrev Step (x : Bytes ⊕ J.Deed C) (u : Sim J C) (r : Two (fun _ => Out) Knit.Deed.Reply x) (u' : Sim J C) : Prop := (r, u') ∈ (onDeed U w Q key g x u).support
/-- A path of calls in the simulated run. -/
abbrev Acts {α : Type} (c : J.Player C α) (u : Sim J C) (a : α) (u' : Sim J C) : Prop := Path (Step U w Q key g) c u a u'
/-- One step of a run, under the functions `c`. -/
def turned (c : Links J C) (s : J.Inside C) (x : J.R.Turn C) : PMF ((x.Reply × J.R.Track × Option (p.Party × Name × J.R.Sight)) × Seats J C) :=
  fixed c (stepping U w s.1.1.1 (opened s.1.1) s.1.2.1 s.2 x)

end RobustTables.Passes.Onward
