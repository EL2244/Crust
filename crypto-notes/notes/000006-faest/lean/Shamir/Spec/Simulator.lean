import Shamir.Spec.Party
/-!
# The simulator for larger committees

It follows the branch that the box has opened (until the box runs, that of all zeros), and runs all honest members in step, on zero inputs
and hidden streams of its own, without tests and with zeros for the messages that corrupt members have not sent yet. From this completed
run it reads off what each honest member sends and whether it passes each test. In an opening to all or to a corrupt member, it adds a
multiple of 1^H to the honest shares, so that the output of the box is revealed.
-/
namespace Faest.Shamir
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined
open List (finRange range)
variable {n : Nat}

def Choice.path (C : Choice n) (inputs : Party → Nat) (opened : Bits) : List (Op n) := C.settings.path inputs (Three.follow C.listing opened)

/-- The first k honest members. -/
def firstHonest (corrupt : Members n) (k : Nat) : Members n := fun i =>
  !corrupt i && ((finRange n).countP fun j => j < i ∧ corrupt j = false) < k

/-- sent c i are the messages of the corrupt member c to i after the set-up. -/
abbrev Sent (n : Nat) := Fin n → Fin n → List Msg

/-- The place of step r's message in the queue from i to j. -/
def Committee.place (G : Committee n) (path : List (Op n)) (i j : Fin n) (r : Nat) : Nat := (path.take r).countP (G.link · i j)

/-- The values that the box has fixed for what step op reveals to j. -/
def Committee.targets (G : Committee n) (out : Output) (j : Fin n) : Op n → List K
  | .opening x before _ => (range x.length).map fun k => .ofBool (out.opened.getD (before + k) false)
  | .give x before => (givenTo G.roles x before j).map fun e => .ofBool ((out.given e.1).getD e.2.1 false)
  | .spread op => targets G out j op
  | _ => []

/-- The completed run. -/
structure Full (G : Committee n) where
  corrupt : Members n
  path : List (Op n)
  /-- each member's copy of the streams -/
  streams : Fin n → Streams n
  input : Fin n → Input
  sent : Sent n
  /-- what the box has told the simulator -/
  out : Output

namespace Full
variable {G : Committee n} (F : Full G)

abbrev op (r : Nat) : Op n := opAt F.path r
def H : Members n := firstHonest F.corrupt (n - G.scheme.d)
def source (r : Nat) (i : Fin n) : Source G := ⟨i, r, (F.op r).supply, F.streams i, F.input i⟩

/-- What the corrupt member c sends to i in step r. -/
def got (r : Nat) (c i : Fin n) : Msg := if G.link (F.op r) c i then (F.sent c i).getD (G.place F.path c i r) [] else []

/-- The value of a sharing, from the shares of H. -/
def worth (x : Sharing n G.ν) : K := value (G.scheme.recovered F.H x)

def forces (r : Nat) (j : Fin n) : Bool :=
  match F.op r with | .opening _ _ parts => !parts | .spread (.opening ..) => true | .give .. => F.corrupt j | _ => false

/-- The message from i to j in step r, which may be i itself, if the members are me. -/
def messageOf (me : Fin n → Me G) (r : Nat) (i j : Fin n) : Msg :=
  let secret (k : Nat) : Sharing n G.ν := fun i => ((me i).secrets j (F.op r)).getD k fun _ => 0
  if F.corrupt i then F.got r i j
  else if F.forces r j then
    (G.keys (F.op r) i j).map <| (me i).reveal (F.op r) j <| (G.targets F.out j (F.op r)).mapIdx fun k v p =>
      secret k i p + (G.scheme.one F.H).scale (v + F.worth (secret k)) i p
  else (me i).message (F.op r) j

/-- The state of each member before each step. -/
def state : Nat → Fin n → Local n G.ν
  | 0, _ => {}
  | r + 1, i =>
    let me (j : Fin n) : Me G := ⟨F.source r j, state r j⟩
    (me i).update (F.op r) fun j => readKey (G.keys (F.op r) j i) (F.messageOf me r j i)

def me (r : Nat) (i : Fin n) : Me G := ⟨F.source r i, F.state r i⟩

/-- The sharing of value number k that step r reveals to j. -/
def secret (r : Nat) (j : Fin n) (k : Nat) : Sharing n G.ν := fun i => ((F.me r i).secrets j (F.op r)).getD k fun _ => 0

def message (r : Nat) (i j : Fin n) : Msg := F.messageOf (F.me r) r i j

def inbox (r : Nat) (i : Fin n) : Inbox n G.ν := fun j => readKey (G.keys (F.op r) j i) (F.message r j i)

def passes (r : Nat) (i : Fin n) : Bool := G.wellFormed (F.op r) i (F.message r · i) && (F.me r i).accepts (F.op r) (F.inbox r i)

/-- Member i follows the completed run from step r on. -/
def script (i : Fin n) : List (Op n) → (r : Nat) → Proc n Output
  | [], _ => .done ⟨[], fun _ => []⟩
  | op :: ops, r => .round (fun j => if G.link op i j then some (F.message r i j) else none) (G.link op · i) fun _ =>
      if F.passes r i then script i ops (r + 1) else .stop

def body (i : Fin n) : Proc n Output := F.script i F.path 0

/-- The published values of two honest members at one comparison, if they differ and have one hash. -/
def clash : Msg × Msg :=
  let honest := (finRange n).filter (!F.corrupt ·)
  let pairs := ((range F.path.length).filter (F.op · matches .compare)).flatMap fun r =>
    honest.flatMap fun i => honest.map fun j => ((F.state r i).published, (F.state r j).published)
  (pairs.find? fun x => x.1 ≠ x.2 ∧ G.hash x.1 = G.hash x.2).getD ([], [])

end Full

/-! ## The set-up -/

/-- The messages of the corrupt member c to j. The first two belong to the set-up. -/
def queue (h : List (Action n)) (c j : Fin n) : List Msg :=
  h.filterMap fun | .send c' j' m => if c' = c ∧ j' = j then some m else none | _ => none

def sentOf (h : List (Action n)) : Sent n := fun c j => (queue h c j).drop 2

def streamsAfter (E : Setting n) (ids : List (StreamId n)) (σ : Streams n) (h : List (Action n)) (i : Fin n) : Streams n := fun s =>
  E.streams σ s (seedOf ids (E.fresh i) i (fun j => if E.corrupt j && !E.corrupt i then (queue h j i).headD [] else strings ids (E.fresh j) j i) s)

/-- The identifier of the first honest member that has joined. -/
def identOf (corrupt : Members n) (h : List (Action n)) : Bits :=
  ((finRange n).findSome? fun i => if corrupt i then none else (joined h i).map (·.1)).getD []

/-- The honest members run the set-up, and then body. -/
def play (E : Setting n) (ids : List (StreamId n)) (body : Fin n → Proc n Output) : World n :=
  viewAfter E.corrupt fun i => Protocol.start (fun i _ _ _ => body i) ids E.expand (E.fresh i) i

/-- The corrupt members have dealt their inputs to all honest members. -/
def supplied (G : Committee n) (inputs : Party → Nat) (corrupt : Members n) (sent : Sent n) : Bool :=
  (finRange n).all fun c => (finRange n).all fun i =>
    !(corrupt c && !corrupt i && G.link (.input (inputBits inputs) (Op.compare).supply) c i) || !(sent c i).isEmpty

/-- The values of the corrupt members' input sharings. -/
def extract (G : Committee n) (inputs : Party → Nat) (u : Supply n) (corrupt : Members n) (streams : Fin n → Streams n) (sent : Sent n) : Input := fun a =>
  let F : Full G := ⟨corrupt, [.input (inputBits inputs) u], streams, fun _ _ => [], sent, ⟨[], fun _ => []⟩⟩
  (range (inputs a)).map fun b => corrupt (G.roles.owner a b) && K.bit (F.worth fun i => (F.state 1 i).share (.wire (.input a b)))

def simulator (G : Committee n) (inputs : Party → Nat) (choice : Bits → Choice n) (E : Setting n) (σ : Streams n) : Simulator n :=
  let full (h : List (Action n)) (out : Option Output) : Full G :=
    let out := out.getD ⟨[], fun _ => []⟩
    ⟨E.corrupt, (choice (identOf E.corrupt h)).path inputs out.opened, streamsAfter E G.ids σ h, fun _ _ => [], sentOf h, out⟩
  { supply h :=
      let seeded := (finRange n).all fun c => (finRange n).all fun i => !(E.corrupt c && !E.corrupt i) || !(queue h c i).isEmpty
      if seeded && supplied G inputs E.corrupt (sentOf h) then
        some (extract G inputs (choice (identOf E.corrupt h)).settings.first E.corrupt (streamsAfter E G.ids σ h) (sentOf h))
      else none
    view h out :=
      let v := play E G.ids (full h out).body h
      ⟨v.messages, fun i => match v.status i with | .waiting => .waiting | .stopped => .stopped | .output _ => .output ()⟩
    pair h out := (full h out).clash }

end Faest.Shamir
