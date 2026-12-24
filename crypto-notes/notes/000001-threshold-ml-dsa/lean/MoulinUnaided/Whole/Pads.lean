import MoulinUnaided.Layout.Join
/-! # Real channels: pads after the final check from uniform streams

This module defines the game after the final check, in which each honest party of the set S sends its opening message
of a run and its messages of online rounds 1 to 4 at once, each under a pad. A pad sums the streams that the party
shares with the other honest parties of S. The streams of a run are drawn at the final check, and the streams of a
request's round are drawn when the first party sends on its digest. The streams are ideal: they are drawn uniformly,
where the protocol derives them with a PRF from the pairwise key. Beyond the protocol, the adversary gets each padded
message as 40,960 values, where the protocol sends only the first ones, and the game does not show how many values the
protocol sends. The game has two forms. In the first form, the loading message is unpadded at entry and the streams
also enter each party's share of s1 modulo q. In the second form, neither happens. The module also defines a reduction
that builds the padded messages itself from the game without pads. It states four claims. First, the two forms give
each adversary the same chance. Second, the second form is lawful. Third, with the ideal preprocessing F_prep, and
when the last step reads no field of a request that waits to show, the second form gives each adversary the same
chance as the game without pads gives the reduction wrapped around that adversary, with no added term. Fourth, the
reduction passes each oracle call on, makes no oracle call of its own, and makes at most 130 other calls for each
message. -/
open Moulin.Engine MoulinUnaided.Box
noncomputable section
namespace MoulinUnaided.Whole.PadLayer
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Layout MoulinUnaided.Join
open Moulin.Engine (Task Face After Tossed Top)
open _root_.Common (Layer Nothing Game onBelow)
open Moulin.Proof.Box (Ora X)
variable {G : Box.Setup} {α β : Type}

/-- A padded field: a fixed vector of 40,960 values of `Fp`. -/
abbrev Long := Fin 40960 → Moulin.Fp
/-- Writes the list `l` into a padded field. Values beyond 40,960 are dropped, and zeros fill the rest. -/
def vec (l : List Moulin.Fp) : Long := fun i => l.getD i 0
/-- Lists the values of the attempts that `v` holds, as given by `f`, in rising order over the 32 attempt indices. Indices
without an attempt contribute nothing. -/
def tried (v : Tn → Option β) (f : β → List Moulin.Fp) : List Moulin.Fp :=
  (List.ofFn fun n : Fin (8 * 4) => (v (n.divNat, n.modNat)).elim [] f).flatten
/-- The first field after the final check for the task `t` and the first message `x`. For key generation it is the first
message of share conversion. For a batch it is the message L_i sh_i - M of loading, followed by the messages Lift(x) -
mw of the attempts. For resharing it is the message L_i sh_i - M of loading, followed by the first message of share
conversion. -/
def opening (t : Moulin.Engine.Task (eng G)) (x : First) : List Moulin.Fp :=
  let key := List.ofFn fun i => x.key (spotAt i); let move := List.ofFn x.move.1 ++ List.ofFn x.move.2
  match t.kind with | .make _ => move | .batch .. => key ++ tried x.attempts (List.ofFn ·.1) | .hand .. => key ++ move
/-- The field that a round of a signing request sends on the digest `L`, read from its message. In online round 2 only the
first value of each element is sent. A cover gives its values, and other messages give an empty field. -/
def field : Box.Seen G → Msg → List Moulin.Fp
  | _, .digits v => tried v fun y => List.ofFn (Box.flat fun g => Moulin.coords (y g))
  | .two _ :: _, .values v => tried v fun y => [Moulin.coords y 0]
  | _, .values v => tried v fun y => List.ofFn (Moulin.coords y)
  | _, .cover v => tried v List.ofFn
  | _, _ => []

/-- Identifies a padded round by the set S, the number of the run, and the digest. -/
abbrev Key (G : Box.Setup) := Finset (Box.Party G) × ℕ × Box.Seen G
/-- The state of the game. It holds the underlying state with the tosses. In `pads` it holds the streams of each key on
which a party has sent, and in `bare` it holds the newest fields before their pads. -/
structure State (G : Box.Setup) where
  (w : Box.State G × Tossed (eng G)) (pads : Key G → Option (Streams G Long)) (bare : Box.Party G → Long)
/-- The replies of the game. A call of the underlying game also returns a padded field, if there is one. A toss returns
its value, if any. The final check returns the padded first field of each honest party of S, if the run produced first
messages. -/
abbrev Reply : Join.Ask G → Type
  | .up x => x.1.Reply × Option Long | .coin .. => Option CoinE | .gate .. => Option (Box.Party G → Option Long)
/-- The interface of the game after the final check. Only calls of the underlying game are outer queries. Tosses and the
final check go to the ideal preprocessing F_prep, and a final check without a session identifier returns nothing. -/
abbrev face (G : Box.Setup) : Face (eng G) where
  Q := Join.Ask G
  W := Dig
  I := Unit
  T := Box.Party G → Option Long
  R := Reply
  outer x := ∃ y, x = .up y
  box | _, .toss ρ v => .ask (Ask.coin ρ v) .ret
      | some sid, .final a u out => .ask (Ask.gate sid a u out) .ret
      | none, .final .. => pure none
/-- If the newest run is a batch, sets the share of s1 modulo q of each party in that run that has entered its loading
state. The new share is the party's weighted share of the key plus its pad on the streams `π`. Other parties keep
their state. If the newest run is not a batch, the state is unchanged. -/
def shared (s : Box.State G) (π : Streams G (Vec 5 Fq)) : Box.State G := match s.runs.getLast? with
  | some (.batch P key) => let r := s.runs.length - 1
    { s with place := update s.place r fun j => match s.place r j with
      | ⟨L, .entered k pool⟩ => ⟨L, .entered k { pool with ks := Box.weight Fq P j • s.sq key j + pad π P j }⟩ | m => m }
  | _ => s
/-- Pads the first field of each honest party of `P` with the streams `π` and returns the padded fields. Corrupt parties
and parties outside `P` get nothing. When `text` is true, the streams also enter the party's share of s1 modulo q
through `shared`. -/
def State.finalOn (z : State G) (text : Bool) (P : Finset (Box.Party G)) (π : Streams G (Long × Vec 5 Fq)) :
    Option (Box.Party G → Option Long) × State G :=
  (some fun j => if j ∈ P \ G.C then some (z.bare j + pad (fun a b => (π a b).1) P j) else none,
    if text then { z with w := (shared z.w.1 fun a b => (π a b).2, z.w.2) } else z)
/-- Returns party `j`'s field on the key `d`, padded with the streams `π`, and stores `π` for `d`. The message itself is
returned as quiet. -/
def State.sentOn (z : State G) (d : Key G) (j : Box.Party G) (π : Streams G Long) : (Option Msg × Option Long) × State G :=
  ((some .quiet, some (z.bare j + pad π d.1 j)), { z with pads := update z.pads d (some π) })
/-- Continues after the final check of a run on the task `t` gave `r`. If the run gave no first messages, it only updates
the state. Otherwise it draws uniform streams and pads the first fields of the set S of old parties. -/
def State.final (z : State G) (text : Bool) (t : Moulin.Engine.Task (eng G)) (r : Firsts G × Box.State G × Tossed (eng G)) :
    X (Option (Box.Party G → Option Long) × State G) := r.1.elim (pure (none, { z with w := r.2 })) fun f =>
  State.finalOn ⟨r.2, z.pads, fun j => (f j).elim 0 fun x => vec (opening t x)⟩ text t.old <$> sample (unif _)
/-- The signing request that the call `x` has advanced, taken from the list `l`. It is the last entry for a network call
that starts a request, and entry `c` for turn `c`. -/
def moved : Call G → List β → Option β | .net _ _ (.request ..), l => l.getLast? | .turn c _, l => l[c]? | _, _ => none
/-- What request `a` sends under a pad once its round gave `m`. After the start of the request it sends its message of
online round 1, after round 1 it sends the values of round 2, and after round 2 it sends the values of round 3.
Otherwise it sends `m`. -/
def due (a : Request G) (m : Msg) : Option Msg := match a.seen with
  | .request .. :: _ => a.out2.map .digits | .two _ :: _ => a.out3.map (.values ·.2) | .three _ :: _ => a.out4.map (.values ·.2)
  | _ => some m
/-- The key, the sender and the field of a padded round, if the call `x` gave a message for a request of a known run. -/
def trip (x : Call G) (m : Option Msg) (s : Box.State G) : Option (Key G × Box.Party G × Long) := do
  let a ← moved x s.requests; let u ← s.runs[a.run]?; let y ← due a (← m)
  pure ((u.parties, a.run, a.seen), a.party, vec (field a.seen y))
/-- Continues after the call `x` gave `r`. If the call gave a padded round, it pads the sender's field with the streams
stored for that key. If no party has sent on that key yet, it uses fresh uniform streams. -/
def State.stepped (z : State G) (x : Call G) (r : Option Msg × Box.State G × Tossed (eng G)) :
    X ((Option Msg × Option Long) × State G) := (trip x r.1 r.2.1).elim (pure ((r.1, none), { z with w := r.2 })) fun y =>
  (fun π => State.sentOn ⟨r.2, z.pads, fun _ => y.2.2⟩ y.1 y.2.1 ((z.pads y.1).getD π)) <$> sample (unif _)
/-- Answers a query of the game. Network calls and turns pass to the underlying game, and a result that is a round of a signing request is then padded.
Requests to unpad get no answer, and other calls and tosses pass through. The final check passes through, and its
first fields are then padded without touching the share of s1. -/
def answer : (x : Join.Ask G) → State G → X (Reply x × State G)
  | .up ⟨.unpad _, _⟩, z => pure ((none, none), z)
  | .up ⟨.net r j y, h⟩, z => Join.answer (.up ⟨.net r j y, h⟩) z.w >>= z.stepped (.net r j y)
  | .up ⟨.turn c y, h⟩, z => Join.answer (.up ⟨.turn c y, h⟩) z.w >>= z.stepped (.turn c y)
  | .up x, z => (fun r => ((r.1, none), { z with w := r.2 })) <$> Join.answer (.up x) z.w
  | .coin ρ v, z => (fun r => (r.1, { z with w := r.2 })) <$> Join.answer (.coin ρ v) z.w
  | .gate sid a u out, z => Join.answer (.gate sid a u out) z.w >>= z.final false a.t
/-- Party `j`'s first message `x`, with the message L_i sh_i - M of loading before its pad. For key generation, `x` is
unchanged. -/
def unpadded (e : Entered G) (s : Box.State G) (j : Box.Party G) (x : First) : First := match e.t.kind with
  | .make _ => x
  | .batch P _ no K => { x with key := s.entry P (recOf no) 0 j (batchOf (K / 4) e j).entry.k }
  | .hand P _ no _ => { x with key := s.entry P (recOf no) 0 j ((reshareOf e).2 j).1.k }
/-- Enters the engine's outputs `e` into the underlying game with the given session identifier and continues as after the final check. When `text` is true, it
first removes the pad from the loading message of each first message. -/
def enter (text : Bool) (sid : Dig) (e : Entered G) (z : State G) : X (Option (Box.Party G → Option Long) × State G) := do
  let r ← Join.enter sid e z.w.1
  z.final text e.t (if text then r.1.map fun f j => (f j).map (unpadded e z.w.1 j) else r.1, r.2, z.w.2)
/-- The game after the final check with padded fields, which ends with the step `last` on the underlying state. It starts
with no streams and zero fields. When `text` is true, entry removes the pad from the loading message, and the streams
also enter the party's share of s1 modulo q. -/
def padded (text : Bool) (last : α → Box.State G → X Bool) : After (face G) α :=
  ⟨State G, Ora, Ora.Ans, Ora.law, pure ((), ⟨(.init, []), fun _ => none, 0⟩), answer, enter text, fun b z => last b z.w.1⟩

/-- The state of the reduction. It holds the set S of each run. For each key it holds the parties that have sent, with the
sum of the differences between the values sent and the fields of the messages that the underlying game showed. -/
abbrev Kept (G : Box.Setup) := List (Finset (Box.Party G)) × (Key G → Finset (Box.Party G) × Long)
/-- Programs of the reduction, which call only the underlying game. -/
abbrev Below (G : Box.Setup) := Prog (Join.Ask G ⊕ Empty) (Two Join.Ask.Reply Nothing)
/-- Passes the query `x` to the underlying game. -/
def pass (x : Join.Ask G) : Below G x.Reply := call (R := Two Join.Ask.Reply Nothing) (Sum.inl x)
/-- The sum of the next fields of the requests numbered `l`, read on the digest `L`. A request without a field adds zero. -/
def unpads (L : Box.Seen G) : List ℕ → Below G Long
  | [] => pure 0
  | c :: l => do
    let m : Option Msg ← pass (.up ⟨.unpad c, trivial⟩)
    (m.elim 0 (fun m => vec (field L m)) + ·) <$> unpads L l
/-- Tells whether a message is a cover. -/
def covers : Msg → Bool | .cover _ => true | _ => false
/-- Answers party `j`'s round on the digest `L` of run `r` with uniform values until all honest parties of S have sent
there. The last party's answer is the sum of the fields of the requests `l`, plus the field of the shown message `y`, which is zero in online rounds 1 to 3, less the sum kept so
far. It records the sender and the difference between its answer and that field. -/
def mask (y : Msg) (j : Box.Party G) (r : ℕ) (L : Box.Seen G) (l : List ℕ) (k : Kept G) : Below G ((Option Msg × Option Long) × Kept G) :=
  let d : Key G := (k.1.getD r ∅, r, L); let S := insert j (k.2 d).1; let own := vec (field L y)
  (fun p => ((some .quiet, some p), k.1, update k.2 d (S, (k.2 d).2 + (p - own)))) <$>
    if d.1 \ G.C ⊆ S then (own + · - (k.2 d).2) <$> unpads L l else sample (unif Long)
/-- Continues the reduction after the call `x` gave `m`, and reads the log first. A cover is masked with no other fields.
A round that the log shows is masked with the fields of up to 128 requests of the same run whose history has `L` as a
suffix. Other messages pass unchanged. -/
def cover (x : Call G) (m : Option Msg) (k : Kept G) : Below G ((Option Msg × Option Long) × Kept G) := do
  let v : (Call.look : Call G).Reply ← pass (.up ⟨.look, trivial⟩)
  let some (y, j, r, L) := m.bind fun y => (moved x v.2.1).map (y, ·) | pure ((m, none), k)
  if covers y then mask y j r L [] k else if (j, r, L, none) ∈ v.2.2 then
    mask y j r L (((v.2.1.zipIdx.filter fun b => b.1.2.1 = r ∧ L <:+ b.1.2.2).map (·.2)).take 128) k
  else pure ((m, none), k)
/-- Answers a query in the reduction. It gives no answer to a request to unpad, passes each other query to the underlying game, and masks rounds through `cover`. At the final
check it pads the first fields of the set S of old parties with fresh uniform streams and records S. -/
def host : (x : Join.Ask G) → Kept G → Below G (Reply x × Kept G)
  | .up ⟨.unpad _, _⟩, k => pure ((none, none), k)
  | .up ⟨.net r j y, h⟩, k => pass (.up ⟨.net r j y, h⟩) >>= fun m => cover (.net r j y) m k
  | .up ⟨.turn c y, h⟩, k => pass (.up ⟨.turn c y, h⟩) >>= fun m => cover (.turn c y) m k
  | .up x, k => (fun r => ((r, none), k)) <$> pass (.up x)
  | .coin ρ v, k => (·, k) <$> pass (.coin ρ v)
  | .gate sid a u out, k => pass (.gate sid a u out) >>= fun f : Firsts G => f.elim (pure (none, k)) fun f =>
    (fun π : Streams G (Long × Vec 5 Fq) => (some fun j => if j ∈ a.t.old \ G.C then
      some ((f j).elim 0 (fun x => vec (opening a.t x)) + pad (fun a b => (π a b).1) a.t.old j) else none,
      k.1 ++ [a.t.old], k.2)) <$> sample (unif _)
def plain : Layer Unit (Reply (G := G)) α Unit (Join.Ask.Reply (G := G)) α :=
  ⟨Kept G, Empty, Nothing, fun z => z.elim, fun _ => pure ((), [], fun _ => (∅, 0)), host, fun b _ => pure b⟩

def tops {E} {F : Face E} (K : After F α) : Game F.I (Top.Reply F) α := .on K.ν K.init K.around K.last
def Same : Prop := ∀ (G : Box.Setup) (α : Type) (last : α → Box.State G → X Bool)
  (B : Unit → Prog (Moulin.Engine.Top (face G)) (Top.Reply (face G)) α), (tops (padded true last)).chance B = (tops (padded false last)).chance B
def Lawful : Prop := ∀ (G : Box.Setup) (α : Type) (last : α → Box.State G → X Bool), G.Ok →
  (∀ t : Moulin.Engine.Task (eng G), t.Ok → (placing (kindOf t)).Ok (kindOf t)) → (padded false last).IdealRules (layoutOf placing G.cls)
def Unread (last : α → Box.State G → X Bool) : Prop :=
  ∀ b s, last b { s with requests := s.requests.map fun a => { a with out2 := none, out3 := none, out4 := none } } = last b s
def Padded : Prop := ∀ (G : Box.Setup) (α : Type) (last : α → Box.State G → X Bool) (B : Unit → Prog (Join.Ask G) Reply α),
  Unread last → (padded false last).ideal.chance B = (after last).ideal.chance (plain.run B)
def Passing : Prop := ∀ (G : Box.Setup) (α : Type), let L := plain (G := G) (α := α)
  (∃ ans, L.Reads Ask.isOra Ask.isOra (fun _ => ()) ans id) ∧
  L.Steps Ask.isOra (Sum.elim Ask.isOra fun _ => true) (fun _ => True) 0 ∧
  L.Steps Ask.isOra (onBelow (!·.isOra)) (fun _ => True) 130 ∧
  Unread (verdict (G := G) Unmet) ∧ Unread (verdict (G := G) Unsigned) ∧ Unread (broken (G := G))
end MoulinUnaided.Whole.PadLayer
