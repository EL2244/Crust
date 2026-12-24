import Graupel.Statement.Reductions.Numbering
import Graupel.Statement.Reductions.PairKeys
import Graupel.Statement.Reductions.Thin
import Graupel.Statement.Resharing.Reductions
open Graupel.Proof
/-! # Graupel across resharing: the reduction to the game on single attempts

The game below holds the shares of all committees. It answers one request for each step of each attempt, as for signing
alone, and it runs one process for each run of resharing: an old signer deals, and a new party adds, lists and writes.
The layer toWide does the parties' public work and keeps the key stores. A run is live if both committees have fewer corrupt parties than their thresholds and each honest old signer drew
the listed nonce for the request and holds a live share, and the dealer's shares are live. For live runs and shares the
layer holds no share or blind of an honest party, and no stream between two honest parties. It runs all others by the
parties' own code, on cells of its own. -/
noncomputable section
namespace Graupel.Reshare
open Classical Finset Function Common Common.Threshold
open Common (Layer)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Whole (number code)
variable {E : Evaluator} {L : Line} {kem : Kem} {β : Type} (F : Prims E L kem.CT) (C : Finset (Seat L))

/-! ## The scheme's data in the terms of the game below -/
/-- The corrupt parties of committee r. -/
def bad (r : ℕ) : Finset Party := {j | ∃ p : L.Place, p.val = r ∧ (p, j) ∈ C}
/-- Committee r has fewer corrupt parties than its threshold. -/
def Tolerated (r : ℕ) : Prop := #{j ∈ bad C r | j.val < L.n r} < L.t r
/-- The corrupt parties below. No live share belongs to a later committee that is not tolerated. -/
def kept (r : ℕ) : Finset Party := if r = 0 then bad C 0 else if Tolerated C r then {j ∈ bad C r | j.val < L.n r} else ∅
variable (E) in
/-- The setup of the claim on signing, at committee 0. -/
abbrev setup := Graupel.setup E (L.t 0) (L.n 0) (bad C 0)
variable (E) in
/-- All committees of the line, with sizes up to 128 and no change to the table. The corrupt parties of a committee are
those of `kept`. -/
def rosters : Two.Up.Held.Rosters (setup E C) := ⟨L.t, L.n, kept C, 128, Two.Actual.zeroRow, (· = 0)⟩
/-- The hashes of signing in the terms of the game below. -/
abbrev links := Graupel.links F.base (L.t 0) (L.n 0) (bad C 0)
variable (E) in
/-- The requests of the game below. -/
abbrev Below := Graupel.Below (E := E) (L.t 0) (L.n 0) (bad C 0)
/-- The name of the dealer's group key, whose records below have the number 0. -/
def first (table : Table) : Digest := F.hash (.inl (.sharing table.toPublished (L.t 0) (L.n 0)))
/-- The request in the terms of the game below, which names the dealers' record by a number. -/
def Request.below (q : Request L) (table : Table) : Offsets.Task 128 :=
  ⟨q.old, q.new, code (first F table) q.handle, q.signers⟩
/-- The number of the keys of a run, which depends on rid alone. The other part of the numbered value is a fixed filler,
taken by choice. -/
def keyNumber (rid : Digest) : ℕ := number ((some (Classical.arbitrary _), rid) : Option Whole.Made × Digest)
/-- A batch names the party's committee and record, and the pads toward corrupt signers come from its store. -/
def placed (s : Seat L) (g : Named L kem.CT) (p : Secrets) : (x : Below E C) → Prog (Below E C) Wide.Call.Reply x.Reply
  | .b1 j U _ => call (Wide.Call.b1 j ⟨{ U.text with record := g.rid }, U.nb, s.1, code (first F p.table) p.handle⟩
      (toward F.base (kept C s.1) { p with keys := fun j => (g.held j).getLeft?.getD 0 } U.set))
  | x => call x

/-! ## Live runs and shares -/
/-- The nonces that holders of live shares drew as old signers, the live runs, and the machines that stored in one. -/
structure Flags (L : Line) where (olds : List (Digest × Request L × Party)) (lives : List Digest) (holders : List (Seat L))
/-- The machine `s` holds a live share: it belongs to the dealer's committee, or it stored its share in a live run. -/
def Flags.Holds (f : Flags L) (s : Seat L) : Prop := s.1 = 0 ∨ s ∈ f.holders
/-- Each honest old signer of the request drew the nonce that the list `v` names for it, for this request and on a live
share. -/
def Flags.Present (f : Flags L) (q : Request L) (v : Number → Option Digest) : Prop :=
  ∀ j ∈ q.signers, (q.old, j) ∉ C → ∃ x ∈ v (oldNo j), (x, q, j) ∈ f.olds
/-- A run on the request and the list of nonces is live: both committees are tolerated, and all honest old signers are
present. -/
def Flags.Admits (f : Flags L) (q : Request L) (v : Number → Option Digest) : Prop :=
  Tolerated C q.old ∧ f.Present C q v ∧ Tolerated C q.new
/-- The run has its name, and this name is among the live runs. -/
def Stage.Live (lives : List Digest) : Stage L → Prop
  | .joined _ d | .added _ d .. | .weighed _ d .. | .listed _ d .. => d ∈ lives | _ => False
/-- The flags after a step of the run r of the machine c on the input x, which ended with y. -/
def Flags.after (f : Flags L) (c : Core E L) (r : ℕ) (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT)
    (y : (Output ⊕ Reply kem.CT) × Core E L) : Flags L :=
  match x, y.1, y.2.runs r with
  | _, .inr (.greeting u _), .greeted o .. =>
      if o.me.val < 128 ∧ f.Holds c.seat then { f with olds := (u, o.q, c.seat.2) :: f.olds } else f
  | .inr (.inr (.greetings v _)), .inr (.tags _), .joined o d => if f.Admits C o.q v then { f with lives := d :: f.lives } else f
  | _, .inr (.stored _), _ => if (c.runs r).Live f.lives then { f with holders := c.seat :: f.holders } else f
  | _, _, _ => f
/-- The cell of its own for a place that is not live. -/
def ownCell {CT : Type} : Option (Site L) → Name L CT
  | none => .dealt 0 0 | some (r, d, i, j) => .stored (.hk (r, i)) d i j
/-- The cell that the machine s reads for the cell c. -/
def Flags.route {CT : Type} (f : Flags L) (s : Seat L) (c : Spot L CT) : Name L CT ⊕ Option (Site L) :=
  match c with
  | (.inr o, .base _) => if f.Holds s then .inr o else .inl (ownCell o)
  | (.inr o, .point d ..) => if d ∈ f.lives then .inr o else .inl (ownCell o)
  | c => c.1
/-- Hidden keys at stage 3, where a value for a share or a run that is not live is read from a cell of its own. -/
def steered {CT Z : Type} {V : Z → Type} (f : Flags L) (s : Seat L) (read : (c : Spot L CT) → Prog Z V c.Ans) :=
  hidden 3 fun c => read (f.route s c, c.2)

/-! ## The parties' public work -/
variable (L kem) in
/-- Programs that make the calls of a party's code and requests below. -/
abbrev Mixed := Prog (Ask E L kem.CT ⊕ Below E C) (Two Ask.Ans Wide.Call.Reply)
variable {C}
/-- A party's own code, with no request below. -/
def own (p : Steps E L kem.CT β) : Mixed (E := E) L kem C β := p.via fun x => call (Sum.inl x)
/-- Passes one step of resharing below. -/
def hand (x : Two.Up.Held.Step (setup E C)) : Mixed (E := E) L kem C (Option x.Reply) :=
  Option.join <$> call (Sum.inr (Wide.Call.pass (.hand x)))
/-- The numbers below: those of signing, the process of each run, the process that drew each nonce, and the numbers of
the nonces that name a run. -/
structure Ghost (L : Line) where
  (numbers : Seat L → Numbers) (process : Seat L → ℕ → ℕ) (drew : List (Digest × ℕ)) (named : Seat L → ℕ → Number → ℕ)
/-- A nonce of an honest run stands for its process, and any other nonce for a number that no process has, since the cap
on requests keeps processes below 2 ^ 32. A missing nonce gives 0. It searches the list of all nonces drawn so far. -/
def Ghost.code (u : Ghost L) (x : Option Digest) : ℕ := x.elim 0 fun x => (u.drew.lookup x).getD (2 ^ 32 + number x)
variable (C) (f : Flags L) (c : Core E L) (g : Named L kem.CT) (u : Ghost L) (r : ℕ)
/-- The stream with the participant k if its key is a value, as for a corrupt k, and else 0. -/
def known (me k : Number) (rid : Digest) (pad : Bool) : Point :=
  (g.made r k).getLeft?.elim 0 fun y => F.prf y (.point rid (min me k) (max me k) pad)
/-- Rounds 2 to 7, on a state that holds 0 in place of the share and of the dealt point. Dealing, adding points, the list
and the write of the new share are requests below, and all tests and tags are those of advance. -/
def lean (x : Msg kem.CT) : Mixed (E := E) L kem C (Reply kem.CT × Core E L × Ghost L) :=
  let plain := (fun y => (y.1, y.2, u)) <$> own (advance c r x)
  let stop := pure (.dropped, c.put r .idle, u)
  let p := u.process c.seat r; let old := u.named c.seat r ∘ oldNo; let new := u.named c.seat r ∘ newNo
  match c.runs r, x with
  | .greeted .., .greetings v _ => (fun y => (y.1, y.2,
      { u with named := update u.named c.seat (update (u.named c.seat) r fun k => u.code (v k)) })) <$> own (advance c r x)
  | .joined o rid, .tags t => if 128 ≤ o.me.val then stop else do
      if ← own (o.heard r (fun k => o.q.Old k ∨ o.q.New k) rid .joined rid t) then do
        let T := L.t o.q.new
        let y ← hand (.deal p old new (fun _ => keyNumber rid) fun i => known F g r o.me (newNo i) rid (i ∉ low T))
        (fun d => (.points (fun i => if i ∈ low T ∨ L.n o.q.new ≤ i.val then none else y.join.map (· i)) d, c.put r .idle, u)) <$>
          own (o.tags r o.q.New rid .dealt rid)
      else stop
  | .joined o rid, .points x t => let near := o.me.party ∈ low (L.t o.q.new)
    if 128 ≤ o.me.val ∧ On (fun j => j ∈ o.q.signers ∧ ¬ near) x then do
      if ← own (o.heard r o.q.Old rid .dealt rid t) then do
        let _ ← hand (.add p old new (fun _ => keyNumber rid) (fun j => known F g r o.me (oldNo j) rid (¬ near)) fun j => (x j).getD 0)
        (fun b => (.bytes b, c.put r (.added o rid 0 b), u)) <$> own (keys (.draw o.me o.fresh .bytes rid))
      else stop
    else stop
  | .weighed o rid view _ w, .tags t => do
      if ← own (o.heard r o.q.New rid .weights view t) then
        (fun y => let v := y.join.elim 0 (·.2.2); (.list v, c.put r (.listed o rid view 0 v), u)) <$>
          call (Sum.inr (Wide.Call.pass (.list p w)))
      else stop
  | .listed .., .lists _ => plain >>= fun y => match y.1, y.2.1.held with
      | .stored _, some s => (fun _ => y) <$> hand (.write p (code (first F c.table) s.secrets.handle))
      | _, _ => pure y
  | _, _ => plain
/-- One step of a machine in a live run, or on a live share. A step of signing runs thin, the start of a run of resharing
runs round 1 and starts a process below, and a message of such a run goes to lean. An old signer whose share is not live
gets a process that nothing uses. -/
def slim (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT) :
    Mixed (E := E) L kem C ((Output ⊕ Reply kem.CT) × Core E L × Ghost L) :=
  let refuse := pure (.inr .refused, c, u)
  match action c x with
  | none => refuse
  | some (.sign x) => c.held.elim refuse fun s =>
      (fun y => (.inl y.1, { c with held := some y.2.1 }, { u with numbers := update u.numbers c.seat y.2.2 })) <$>
      (thin F.base s (u.numbers c.seat) r x).via fun
        | .inl y => own (signing y)
        | .inr y => (placed F C c.seat g s.secrets y).via fun z => call (Sum.inr z)
  | some (.start q) => if q.Admits then (c.role q).elim refuse fun me => do
      let y ← own (greet c r q me)
      let U := q.below F c.table
      let p ← if me.val < 128 ∧ f.Holds c.seat then Option.join <$> hand (.startOld U me.party)
        else Option.join <$> hand (.startNew { U with target := c.seat.1 } me.party)
      pure (.inr y.1, y.2, { u with
        process := update u.process c.seat (update (u.process c.seat) r (p.getD 0))
        drew := match y.1 with | .greeting x _ => (x, p.getD 0) :: u.drew | _ => u.drew })
    else refuse
  | some (.msg x) => Prod.map .inr id <$> lean F C c g u r x
/-- The step concerns the game below. -/
def Boxed (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT) : Prop := match action c x, c.runs r with
  | some (.sign _), _ => f.Holds c.seat
  | some (.msg _), .greeted .. => True
  | some (.msg _), y => y.Live f.lives
  | _, _ => True
/-- One step of a machine. -/
def steer (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT) :
    Mixed (E := E) L kem C ((Output ⊕ Reply kem.CT) × Core E L × Ghost L) :=
  if Boxed f c r x then slim F C f c g u r x else (fun y => (y.1, y.2, u)) <$> own (c.step r x)

/-! ## The layer -/
/-- The layer's private oracles: the gate's and the weights' oracles, which it keeps, and the cells of the random
functions. -/
abbrev Side (L : Line) (CT : Type) := Oracles ⊕ Spot L CT
/-- Their answers. -/
abbrev Side.Ans {CT : Type} : Side L CT → Type := Two Oracles.Ans Spot.Ans
variable (E L kem) in
/-- Programs that make requests below and call the layer's private oracles. -/
abbrev Lower := Prog (Below E C ⊕ Side L kem.CT) (Two Wide.Call.Reply Side.Ans)
/-- The oracles of signing are those of the game below, apart from the gate's. The layer keeps this one and the weights. -/
def relay : (z : Oracles) → Lower E L kem C z.Ans
  | .inl z => (Graupel.relay (L.t 0) (L.n 0) (bad C 0) z).via fun
    | .inl y => call (Sum.inl y)
    | .inr (.inl y) => call (Sum.inr (Sum.inl (Sum.inl y)))
    | .inr (.inr y) => sample y.2.dist
  | .inr z => call (Sum.inr (Sum.inl (Sum.inr z)))
/-- The log of the game above, the machines, the numbers below, the key stores and the flags. For live runs and shares,
honest machines hold 0 in place of shares, dealt points and the secrets of batches. -/
structure Holding where
  (log : Log (scheme F)) (core : Seat L → Core E L) (ghost : Ghost L) (vault : Vault L kem.CT) (flags : Flags L)
/-- The layer. It makes the ML-KEM keys and the stores itself, with all PRF keys that no corrupt machine holds hidden
(level 6). A hidden key acts as a private random function, draws under it are fresh, and a tag under it passes only if
it was sent. The layer reads A and the uniform halves of the table by three oracle calls, names the added error 0, and
gives the adversary the corrupt machines' states, whose dealt shares come from below. Each step runs `steer`: on live
runs and shares this is `slim`, whose steps of signing are those of `thin`, and on all others it is the party's own
step. The evaluator runs once for each machine and block. The layer passes a forgery on if its hint has weight at most
55. -/
def toWide : Layer (Given F) (Moves F) (Forgery (types L kem.EK)) (Two.Up.Given (setup E C))
    (Wide.Call.Reply (C := caps) (S := setup E C)) Sign.Output where
  σ := ((Seat L → kem.EK) × (Seat L → Ring kem)) × Holding F
  Z := Side L kem.CT
  V := Side.Ans
  ν := laws Oracles.dist fun c => c.2.dist
  first y := do
    let k ← closed (rings L kem)
    let A ← relay C (.inl (.expandA y.1.rho)); let a ← relay C (.inl (.halvesSk y.1.seed))
    let a' ← relay C (.inl (.halvesOk y.1.seed)); let table := Table.above ⟨y.1, A, a, a'⟩
    let _ ← call (Sum.inl (Wide.Call.pass (.add 0)))
    pure (((table, k.1), fun s => ((issued C k).2 s).map (cores F k.1 table y.2 s, ·, k.1)), k,
      ⟨⟨(table, k.1), C.toList.map .corrupt⟩, cores F k.1 table y.2, ⟨fun _ => ⟨0, 0⟩, 0, [], 0⟩, .start C 6 k.2, ⟨[], [], []⟩⟩)
  host
    | .oracle z, s => (·, s) <$> relay C z
    | .step i run x, (k, h) => if Allowed F h.log i run x then
        (fun y => let n := notes h.log.pub.1.pk y.1.1
          (some (y.1.1, n), k, ⟨h.log.add (.step i run x y.1.1 n), update h.core i y.1.2.1, y.1.2.2, y.2,
            h.flags.after C (h.core i) run x (y.1.1, y.1.2.1)⟩)) <$>
          (steer F C h.flags (h.core i) (h.vault.ring i) h.ghost run x).serve (fun
            | .inl (.oracle z), v => (·, v) <$> relay C z
            | .inl (.hash x), v => pure (F.hash x, v)
            | .inl (.key x), v => vault F C 6 true (means k fun n o x => if (x matches .base _) ∧ h.flags.Holds i then
                call (Sum.inr (Sum.inr (.inr o, x))) else steered h.flags i (fun c => call (Sum.inr (Sum.inr c))) n o x) (i, x) v
            | .inr y, v => (·, v) <$> call (Sum.inl y)) h.vault
      else pure (none, k, h)
    | .corrupt _, s => pure (none, s)
    | .ideal _ x, _ => x.elim
  last f _ := pure (if weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none)
/-- The game below, with at most 2 ^ 32 lists. Used in the proof alone. -/
abbrev wideGame := Wide.game (rosters E C) (links F C) caps (2 ^ 32) (fun a _ _ => a) Up.Held.forging
end Graupel.Reshare
