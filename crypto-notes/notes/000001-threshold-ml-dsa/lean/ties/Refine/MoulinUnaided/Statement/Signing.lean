import Refine.MoulinUnaided.Statement.Channel
import Refine.MoulinUnaided.Statement.Framing
import Refine.MoulinUnaided.Statement.Online
import MoulinUnaided.Statement.Scheme
/-! # A signing request on bytes

Section 8 of specs/moulin-unaided.md. A request carries several attempts side by side in one padded field, and each attempt
takes the model's steps. Plays says that these are the values that a party of the scheme posts. -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Common _root_.Moulin _root_.MoulinUnaided Classical

/-- The value of a program that calls H alone. -/
def value {α : Type} [Nonempty α] (H : Bytes → Out) (p : Prog Bytes (fun _ => Out) α) : α := epsilon (Gives H p)
/-- Piece k of n values. -/
def chunk (n : ℕ) (v : List Fp) (k : ℕ) : Fin n → Fp := fun i => v.getD (n * k + i) 0

/-- What a batch fixes for all its attempts. ks is the party's share of s₁ modulo q. -/
structure Fixed where (party first : Bool) (k : Size) (pk : PK) (d : KeyVec) (ks : Vec 5 Fq)
/-- One attempt of a batch. -/
structure Item where (dw : Fin 768 → Fp) (ypub : Vec 5 Fq) (a : Attempt)
def Fixed.setting (b : Fixed) (t : Item) : Setting := ⟨b.party, b.first, b.k, b.pk, b.d, t.dw, t.ypub, t.a⟩
/-- A loaded batch: its channel after the last check, and its attempts, of which none marks one that is void or spent,
and the M' of the key file of its sharing. -/
structure Batch where (fixed : Fixed) (ch : Chan) (left : List (Option Item)) (keyFile : Bytes)
/-- An attempt with the returned W' and its pick. -/
structure Chosen where (t : Item) (W' : Fin 768 → Fp) (p : Moulin.Pick)
/-- The attempts in flight, by the value whose sum they await. Only the coordinator awaits z. -/
inductive Flight | w (l : List Item) | v (l : List Chosen) | check (l : List Chosen) | z (l : List Chosen) | over (l : List Sig)
structure Request where (msg : Bytes) (flight : Flight)

variable (O : Calls) (H : Bytes → Out)
namespace Fixed
variable (b : Fixed)
def mu (msg : Bytes) : Bytes := value H (digest call b.pk msg)
/-- The four shares of one attempt, and the signature. -/
def shareW (t : Item) : Fin 768 → Fp := t.a.openW b.first t.dw
def shareV (msg : Bytes) (t : Item) (W' : Fin 768 → Fp) : Option (Moulin.Pick × Fp) :=
  value H (t.a.openV b.first call b.k.row b.d b.pk.A (b.mu H msg) W')
def shareCheck (c : Chosen) (v' : Fp) : F := c.t.a.openCheck b.k.row b.d c.p.c c.t.dw c.W' v'
def shareZ (c : Chosen) (σ' : F) : Vec 5 Fp := c.t.a.respond c.p.c b.ks σ'
def signature (msg : Bytes) (c : Chosen) (Z : Vec 5 Fp) : Option Sig :=
  value H (assemble call b.pk msg c.p c.W' c.t.a.pub c.t.ypub Z)
end Fixed

/-- Round ι on the values v, under the zero-share for ι and the digest. -/
def padded (ch : Chan) (ι : ℕ) (v : List Fp) : Round :=
  ⟨[.values v.length], [packMod (ch.pad O "online" [le 1 ι, ch.dg] v)]⟩
/-- The steps after a reply, which read the batch b. -/
def signing (b : Batch) : Session Request Unit (List Sig) where
  step ch r l := do
    check .OutOfTurn (b.ch.sid = ch.sid ∧ b.ch.place = ch.place ∧ b.ch.party = ch.party)
    let sums := l.values P 0; let f := b.fixed
    match r.flight with
    | .w ts =>
      let got := ts.zipIdx.map fun (t, k) => (f.shareV H r.msg t (chunk 768 sums k)).map fun (p, v) =>
        (Chosen.mk t (chunk 768 sums k) p, v)
      let picks := got.map fun | some (c, _) => le 2 c.p.offset ++ c.p.ct | none => []
      let ch := { ch with dg := O.digest "pick" (ch.dg :: picks) }
      let kept := got.reduceOption
      if kept = [] then pure (.done, ch, { r with flight := .over [] })
      else pure (.round (padded O ch 2 (kept.map (·.2))), ch, { r with flight := .v (kept.map (·.1)) })
    | .v cs =>
      let shares := cs.zipIdx.flatMap fun (c, k) => List.ofFn (coords (f.shareCheck c (sums.getD k 0)))
      pure (.round (padded O ch 3 shares), ch, { r with flight := .check cs })
    | .check cs =>
      if ch.party then
        let shares := cs.zipIdx.flatMap fun (c, k) => List.ofFn (f.shareZ c (coords.symm (chunk 3 sums k)))
        pure (.last (padded O ch 4 shares), ch, { r with flight := .over [] })
      else pure (.last ⟨[.values (1280 * cs.length)], [[]]⟩, ch, { r with flight := .z cs })
    | .z cs =>
      let sigs := cs.zipIdx.filterMap fun (c, k) => f.signature H r.msg c (chunk 1280 sums k)
      pure (.done, ch, { r with flight := .over sigs })
    | .over _ => .error .OutOfTurn
  handOut _ _ _ := []
  atParty _ := pure ()
  atCoordinator r := match r.flight with | .over l => pure l | _ => pure []

namespace Batch
variable (b : Batch)
/-- C12 on the listed attempts, which the same act spends, and the first round. A refused request spends nothing. -/
def spend (listed msg : Bytes) : Except Abort (Party Request) × Batch :=
  match rising listed with
  | none => (.error .Request, b)
  | some ns => if ns ≠ [] ∧ ∀ n ∈ ns, (b.left.getD n none).isSome then
      let ts := ns.filterMap (b.left.getD · none)
      let ch := { b.ch with dg := O.digest "sign" [b.ch.dg, listed, msg], task := none, next := 1 }
      (.ok ⟨ch, ⟨msg, .w ts⟩, padded O ch 1 (ts.flatMap fun t => List.ofFn (b.fixed.shareW t))⟩,
        { b with left := ns.foldl (·.set · none) b.left })
    else (.error .Request, b)
/-- At a signer: starts on a request y that names this batch and the message msg. -/
def start (y msg : Bytes) : Except Abort (Party Request × Bytes) × Batch :=
  if ¬ b.ch.party then (.error .OutOfTurn, b) else match decode 3 y with
  | some [sid, listed, m] => if sid = b.ch.sid ∧ m = msg then
      let (r, b') := b.spend O listed msg
      (r >>= fun p => do
        check .OutOfTurn (p.ch.place ∈ p.ch.parties.places .signers)
        pure ({ p with ch := p.ch.sent }, p.ch.message O p.waiting), b')
    else (.error .Request, b)
  | _ => (.error .Request, b)
/-- The same on a message that the caller approves for the sharing with this key file. -/
def sign (sharing y msg : Bytes) : Except Abort (Party Request × Bytes) × Batch :=
  if Framed msg ∧ sharing = b.keyFile then b.start O y msg else (.error .Request, b)
/-- The same on the key file, with the mark of the signer's share. -/
def signKeyFile (mark y : Bytes) : Except Abort (Party Request × Bytes) × Batch :=
  if ¬ b.ch.party then (.error .OutOfTurn, b) else
  if mark = markOf b.keyFile (b.ch.parties.signers.getD b.ch.place 0) then b.start O y b.keyFile else (.error .Request, b)
/-- At the coordinator: opens a session on these attempts, and gives the request. -/
def request (ns : List ℕ) (msg : Bytes) : Except Abort (Coordinator Request × Bytes) × Batch :=
  if b.ch.party then (.error .OutOfTurn, b) else if 256 ≤ ns.length then (.error .Request, b) else
  let (r, b') := b.spend O (counted ns) msg
  ((fun p => (⟨p.ch, p.state, some ⟨p.waiting.fields, p.ch.parties, fun _ => none⟩, false⟩,
    encode [b.ch.sid, counted ns, msg])) <$> r, b')
end Batch

/-! ## Facts on this layer -/
/-- Pads cancel: if all signers hold the same set, symmetric keys and one input, their zero-shares sum to 0. -/
def PadsCancel : Prop := ∀ O (ps : Parties) (ch : ℕ → Chan) s input m n,
  (∀ i ∈ ps.places .signers, (ch i).parties = ps ∧ (ch i).place = i ∧ (ch i).party ∧
    ∀ j ∈ ps.places .signers, (ch i).key j = (ch j).key i) →
  ((ps.places .signers).map fun i => (ch i).zero O s input m n).sum = 0
/-- Reading inverts writing, for values modulo P and q, parts and counted lists. -/
def Inverts : Prop :=
  (∀ v : List Fp, readMod P (packMod v) = v ∧ Fits [.mod P v.length] (packMod v)) ∧
  (∀ v : List Fq, readMod q (packMod v) = v ∧ Fits [.mod q v.length] (packMod v)) ∧
  (∀ n y, Fits [.mod P n] y → (readMod P y).length = n ∧ packMod (readMod P y) = y) ∧
  (∀ ps : List Bytes, (∀ p ∈ ps, p.length < 2 ^ 61) → decode ps.length (encode ps) = some ps) ∧
  ∀ l : List ℕ, l.length < 256 → (∀ x ∈ l, x < 256) → l.Pairwise (· < ·) → rising (counted l) = some l

/-- Runs a step of the scheme's party on the oracles g, where ok answers each release and each pass. It gives the result
and the acts on the board. -/
def play {α : Type} (g : (z : IdealSigner.Oracle) → z.Answer) (ok : Prop) :
    _root_.MoulinUnaided.Party α → Option (α × List (Channels.Act rounds Val F))
  | .ret a => some (a, [])
  | .ask (.inl (.inl z)) k => play g ok (k (g z))
  | .ask (.inr x) k => (play g ok (k (match x with
      | .release _ | .passes _ => ok | .send .. | .commit .. | .follow _ => ()))).map fun r => (r.1, x :: r.2)
  | _ => none
/-- The shares of a request are the values that the scheme's party sends for each attempt, and an attempt goes on just
when the scheme's run does. -/
def Plays : Prop := ∀ g ok i n (m : Machine) sid (b : Loaded) a ypub msg, m.loaded sid = some b →
  let H := fun y => g (.hash y); let A := g (.expandA b.hold.key.1); let first := b.task.first i
  let f : Fixed := ⟨true, first, b.task.size, ⟨b.hold.key.1, A, b.hold.key.2⟩, b.D.1,
    b.task.weight Fq i • m.sq b.old + (m.got sid false).pads.2⟩
  let t : Item := ⟨b.dw a, ypub, (m.got sid false).attempt first b.task.size A a⟩
  let run c L := play g ok (m.online i n sid a msg c L)
  let send L (y : Val) : Channels.Act rounds Val F := .send (Place.at ⟨sid, b.task, (a, msg), L ++ [.loaded b.D b.dw]⟩) y
  let next c L := ((none, []), m.set n (Run.online sid a msg c L))
  (∀ c, run c [] = some (((none, [.release []]), (next none []).2), [.follow b.run, send [] (_root_.MoulinUnaided.Field.W.of (f.shareW t))])) ∧
  (∀ c W', run c [.W W'] = some (match f.shareV H msg t W' with
    | some (p, v) => (next p [.W W'], [send [.W W'] (_root_.MoulinUnaided.Field.v.of v)])
    | none => (((none, []), m.set n none), []))) ∧
  (∀ p W' v', run (some p) [.v v', .W W'] =
    some (next p [.v v', .W W'], [send [.v v', .W W'] (_root_.MoulinUnaided.Field.masked.of (f.shareCheck ⟨t, W', p⟩ v'))])) ∧
  ∀ p W' v' σ', run (some p) [.sum σ', .v v', .W W'] = some (((none, []), m.set n none),
    [send [.sum σ', .v v', .W W'] (_root_.MoulinUnaided.Field.z.of (f.shareZ ⟨t, W', p⟩ σ'))])
end Refine.MoulinUnaided.Wire
