import GyreHelped.Links.Statement.Kem
import Common.Tools.Law

/-! # The set-up of keys: the protocol

Holders make one key for each set of a public family, from keys that pairs of holders share. The seeds of the engine are the
case in which a set holds all holders but `f`. Keys for covers are further sets of the same family. This file holds the labels,
the code of honest parties (steps 1 and 2 up to the name, and steps 3 to 5 from the pair keys on, of Algorithm 6 in
`specs/seed-engine.md`) and the world with ideal pair keys.

The *environment* is any program that makes the calls below. It plays the corrupt holders, the coordinator and the network,
it gives each run its terms, and it stands for all honest code that uses the stored keys later. Runs interleave in any way. Any set of
parties may be corrupt, fixed at the start.

**Model.**
* Salts are uniform, and no memory is copied.
* The three hashes are fixed functions. The claims need only that no collision is found.
* Each hash reads its input in a form that is one to one. The terms hold all that fixes holders, members and makers.
* A party has one name and one rank in all runs, and `F` gives one value for each label, as in `proofs/seed-engine.md`. The specification
  writes places in the list of holders and reads pads at positions of one stream. It agrees with this file where all terms list
  the same holders in one order with one family.
* A message out of turn, or a list that lacks the own salt, is refused and leaves the run as it was. Timeouts, restarts and
  tests on public values only stop a run, so the environment can play them itself. -/
noncomputable section
namespace SeedEngine.Setup
open Finset Function Classical Common
open GyreHelped.Links (eachOf Nil)

/-- The types, the public rules and the corrupt set. All fields of labels have fixed lengths, so the types are finite. -/
structure Setting where
  /-- Parties, the terms that a caller gives (ordered holders, degree, family), names of sets, and names of runs. -/
  (H Terms S Id : Type)
  [parties : Fintype H] [order : LinearOrder H] [terms : Fintype Terms] [terms' : Nonempty Terms]
  [sets : Fintype S] [sets' : Nonempty S] [rank : LinearOrder S] [ids : Fintype Id]
  holders : Terms → Finset H
  /-- The holders of the key of a set. A name with no member is no set of the family. -/
  members : Terms → S → Finset H
  (maker next : Terms → S → H)
  corrupt : Finset H
  /-- Keys and MACs (32 bytes), and salts and digests (64 bytes). -/
  (K Dg : Type)
  [key : AddCommGroup K] [key' : Fintype K] [dg : Fintype Dg] [dg' : Nonempty Dg]
  /-- The labels of other steps under a pair key, and their answers. -/
  X : Type
  [other : Fintype X]
  Out : X → Type
  [out : ∀ y, Fintype (Out y)] [out' : ∀ y, Nonempty (Out y)]
  /-- The hash for names, on the terms and the salts of the holders. -/
  hashName : Terms × (H → Option Dg) → Dg
  /-- The hash of a key, the name and the set. -/
  hashKey : K × Dg × S → Dg
  /-- The hash of a list of such digests. -/
  hashList : List Dg → Dg

attribute [instance] Setting.parties Setting.order Setting.terms Setting.terms' Setting.sets Setting.sets' Setting.rank Setting.ids
  Setting.key Setting.key' Setting.dg Setting.dg' Setting.other Setting.out Setting.out'

namespace Setting
variable (G : Setting)

/-- The members of a set are holders, and its maker and its next holder are two of them. -/
def Ok : Prop := ∀ τ U, G.members τ U ⊆ G.holders τ ∧ ((G.members τ U).Nonempty →
  G.maker τ U ∈ G.members τ U ∧ G.next τ U ∈ G.members τ U ∧ G.maker τ U ≠ G.next τ U)

/-- What a name hashes: the terms and a salt for each holder. -/
abbrev Named := G.Terms × (G.H → Option G.Dg)

/-! ## Labels -/

/-- The uses of a pair key in the set-up. An echo names sender and receiver in order, and holds a value of `D`. -/
inductive Own (D : Type)
  | key (U : G.S)
  | send (U : G.S) (sender receiver : G.H)
  | echo (sender receiver : G.H) (h : D)

instance {D : Type} [Fintype D] : Fintype (G.Own D) := Fintype.ofEquiv _ (proxy_equiv% G.Own D)

/-- An input of `F` under a pair key: the name, the pair, and a use in the set-up or a label of another step. -/
abbrev Label := G.Dg × Sym2 G.H × (G.Own G.Dg ⊕ G.X)
/-- The answer. -/
abbrev Label.Ans (z : G.Label) : Type := Two (fun _ => G.K) G.Out z.2.2

instance Label.fin : (z : G.Label) → Fintype (Label.Ans G z)
  | (_, _, .inl _) => G.key'
  | (_, _, .inr y) => G.out y
instance Label.some : (z : G.Label) → Nonempty (Label.Ans G z)
  | (_, _, .inl _) => ⟨(0 : G.K)⟩
  | (_, _, .inr y) => G.out' y

/-- A *plain* input holds what the hashes read in place of their digests: terms and salts for the name, and keys in an echo. -/
abbrev Plain := G.Named × Sym2 G.H × (G.Own (G.S → G.K) ⊕ G.X)

variable {G}

/-- The sets that hold both parties. -/
def common (τ : G.Terms) (j l : G.H) : Finset G.S := univ.filter fun U => j ∈ G.members τ U ∧ l ∈ G.members τ U

/-- The digests `h_U` of the keys of all sets that hold both parties, by rising sets. -/
def digests (x : G.Named) (j l : G.H) (k : G.S → G.K) : List G.Dg :=
  ((common x.1 j l).sort (· ≤ ·)).map fun U => G.hashKey (k U, G.hashName x, U)

/-- An echo with the hash of these digests. -/
def Own.hashed (x : G.Named) : G.Own (G.S → G.K) → G.Own G.Dg
  | .key U => .key U
  | .send U j l => .send U j l
  | .echo j l k => .echo j l (G.hashList (digests x j l k))

/-- The label that `F` reads. -/
def Plain.label (z : G.Plain) : G.Label := (G.hashName z.1, z.2.1, z.2.2.map (Own.hashed z.1) id)
/-- The answer to a plain input is that to its label. -/
abbrev Plain.Ans (z : G.Plain) : Type := Label.Ans G z.label

/-! ## Honest parties -/

variable (G) in
/-- Honest code asks for `F` on a plain input, under the key that a *link* of type `L` stands for. -/
abbrev Code (L : Type) := Prog (L × G.Plain) fun y => Plain.Ans y.2

variable (G) in
/-- A run that has its links to the other holders, with its copies of the keys of sets. -/
structure Live (L : Type) where
  party : G.H
  named : G.Named
  links : G.H → L
  keys : G.S → G.K

variable (G) in
/-- The state of a run. -/
inductive Run (L : Type)
  | unused
  | salted (i : G.H) (τ : G.Terms) (salt : G.Dg)
  | named (i : G.H) (x : G.Named)
  | dealt (r : G.Live L)
  | echoed (r : G.Live L)
  | stored (r : G.Live L)
  | failed (r : G.Live L)

variable (G) in
/-- The state of all runs. -/
abbrev State (L : Type) := G.Id → G.Run L

variable (G) in
/-- Who runs, on which terms, under which name. All of it is public. -/
structure Head where
  party : G.H
  terms : G.Terms
  name : G.Dg

variable (G) in
/-- What a run stores: its head, and a key for each set that holds its party. -/
structure Result extends G.Head where
  keys : G.S → Option G.K

variable (G) in
/-- The messages to a run. -/
inductive Step (L : Type)
  /-- Party `i` starts a run on the terms of its caller and sends a salt. -/
  | start (m : G.Id) (i : G.H) (τ : G.Terms)
  /-- It gets the list of salts and forms the name. -/
  | name (m : G.Id) (salts : G.H → G.Dg)
  /-- It gets its links, derives keys, and sends those that it makes under pads. -/
  | deal (m : G.Id) (links : G.H → L)
  /-- It gets a padded key for each set, and sends its MACs. -/
  | echo (m : G.Id) (got : G.S → G.K)
  /-- It gets the MACs of the others, and stores or fails. -/
  | finish (m : G.Id) (macs : G.H → G.K)

variable (G) in
/-- The calls of code that uses the keys. -/
inductive Look
  | result (m : G.Id)
  /-- `F` under the key with `l`, on a label of another step. -/
  | read (m : G.Id) (l : G.H) (y : G.X)

variable {L : Type}

/-- The answers. `none` is a refusal. -/
@[reducible] def Step.Ans : G.Step L → Type
  | .start .. => Option G.Dg
  | .name .. => Option G.Head
  | .deal .. => Option (G.H → G.S → G.K)
  | .echo .. => Option (G.H → G.K)
  | .finish .. => Prop

/-- The answers. -/
@[reducible] def Look.Ans : G.Look → Type
  | .result _ => Option G.Result
  | .read _ _ y => Option (G.Out y)

variable (G) in
/-- All calls of the environment. -/
abbrev Call (L : Type) := G.Step L ⊕ G.Look
/-- The answers. -/
abbrev Call.Ans : G.Call L → Type := Two Step.Ans Look.Ans

/-- The party derives the key of the set: it is its maker or its next holder. -/
def Derives (τ : G.Terms) (U : G.S) (j : G.H) : Prop := j ∈ G.members τ U ∧ (j = G.maker τ U ∨ j = G.next τ U)
/-- The party gets the key of the set from its maker. -/
def Gets (τ : G.Terms) (U : G.S) (j : G.H) : Prop := j ∈ G.members τ U ∧ j ≠ G.maker τ U ∧ j ≠ G.next τ U

namespace Live
variable (r : G.Live L)
/-- The head of the run. -/
def head : G.Head := ⟨r.party, r.named.1, G.hashName r.named⟩
/-- The other holders. -/
def peers : Finset G.H := (G.holders r.named.1).erase r.party
/-- The copies of the keys that the run shares with `l`. -/
def both (l : G.H) : G.S → G.K := fun U => if U ∈ common r.named.1 r.party l then r.keys U else 0
/-- The link to `l` with a plain input. -/
def input (l : G.H) (w : G.Own (G.S → G.K) ⊕ G.X) : L × G.Plain := (r.links l, r.named, s(r.party, l), w)
/-- `F` under the key with `l`, for a use in the set-up. -/
def ask (l : G.H) (w : G.Own (G.S → G.K)) : G.Code L G.K := .ask (r.input l (.inl w)) .ret
/-- `F` under the key with `l`, on a label of another step. -/
def read (l : G.H) (y : G.X) : G.Code L (G.Out y) := .ask (r.input l (.inr y)) .ret
/-- What the run stores. -/
def result : G.Result := ⟨r.head, fun U => if r.party ∈ G.members r.named.1 U then some (r.keys U) else none⟩
end Live

/-- The steps of a run. -/
def steps : (c : G.Step L) → G.State L → G.Code L (c.Ans × G.State L)
  | .start m i τ, s =>
    match s m with
    | .unused =>
      if i ∉ G.corrupt ∧ i ∈ G.holders τ then (fun a => (some a, update s m (.salted i τ a))) <$> sample (unif G.Dg)
      else pure (none, s)
    | _ => pure (none, s)
  | .name m salts, s =>
    match s m with
    | .salted i τ a =>
      let x : G.Named := (τ, fun j => if j ∈ G.holders τ then some (salts j) else none)
      pure (if salts i = a then (some ⟨i, τ, G.hashName x⟩, update s m (.named i x)) else (none, s))
    | _ => pure (none, s)
  | .deal m links, s =>
    match s m with
    | .named i x => do
      let r : G.Live L := ⟨i, x, links, 0⟩
      let keys ← eachOf fun U => if Derives x.1 U i then
        r.ask (if i = G.maker x.1 U then G.next x.1 U else G.maker x.1 U) (.key U) else pure 0
      let sent ← eachOf fun v => eachOf fun U => if i = G.maker x.1 U ∧ Gets x.1 U v then
        (keys U + ·) <$> r.ask v (.send U i v) else pure 0
      pure (some sent, update s m (.dealt { r with keys := keys }))
    | _ => pure (none, s)
  | .echo m got, s =>
    match s m with
    | .dealt r => do
      let keys ← eachOf fun U => if Gets r.named.1 U r.party then
        (got U - ·) <$> r.ask (G.maker r.named.1 U) (.send U (G.maker r.named.1 U) r.party) else pure (r.keys U)
      let r := { r with keys := keys }
      let macs ← eachOf fun l => if l ∈ r.peers then r.ask l (.echo r.party l (r.both l)) else pure 0
      pure (some macs, update s m (.echoed r))
    | _ => pure (none, s)
  | .finish m macs, s =>
    match s m with
    | .echoed r => do
      let due ← eachOf fun l => if l ∈ r.peers then r.ask l (.echo l r.party (r.both l)) else pure 0
      let ok := ∀ l ∈ r.peers, macs l = due l
      pure (ok, update s m (if ok then .stored r else .failed r))
    | _ => pure (False, s)

/-- Only a run that has stored shows its keys or reads its pair keys. -/
def looks : (c : G.Look) → G.State L → G.Code L c.Ans
  | .result m, s => pure (match s m with | .stored r => some r.result | _ => none)
  | .read m l y, s =>
    match s m with
    | .stored r => if l ∈ r.peers then some <$> r.read l y else pure none
    | _ => pure none

/-- The honest parties. -/
def honest : (c : G.Call L) → G.State L → G.Code L (Call.Ans c × G.State L)
  | .inl c, s => steps c s
  | .inr c, s => (·, s) <$> looks c s

/-- The environment with the honest parties, from the state in which no run is used. -/
def play {α : Type} (A : Prog (G.Call L) Call.Ans α) : G.Code L (α × G.State L) := A.serve honest fun _ => .unused

/-! ## Ideal pair keys

Under a key of two honest holders `F` is a random function. The environment names an *origin* for each end, and two ends read
one function just when their origins are equal. With a single origin these are lasting ideal keys. With more, they are pair keys
that only the echo confirms. Under a key with a corrupt end the environment names all answers, anew for each run. -/

variable (G) in
/-- An answer for each label. -/
abbrev Known := (z : G.Label) → Label.Ans G z
variable (G) in
/-- A link: the origin, read toward an honest holder, and the answers, read toward a corrupt one. -/
abbrev Link (O : Type) := O × G.Known

/-- Both ends are honest. -/
def Quiet (a : Sym2 G.H) : Prop := ∀ j ∈ a, j ∉ G.corrupt

variable {O Q : Type} {R : Q → Type}

/-- The answers of a link, where `hid` serves honest pairs. -/
def reach (hid : O → (z : G.Plain) → Prog Q R z.Ans) (y : G.Link O × G.Plain) : Prog Q R y.2.Ans :=
  if Quiet y.2.2.1 then hid y.1.1 y.2 else pure (y.1.2 y.2.label)

variable (G) in
/-- A call under a key of an honest pair: the origin and the pair, which name the key, and the label. -/
abbrev Keyed (O : Type) := (O × Sym2 G.H) × G.Label
/-- The answer. -/
abbrev Keyed.Ans (y : G.Keyed O) : Type := Label.Ans G y.2

/-- Honest pairs call a function of origin, pair and label. -/
def hashed : (y : G.Link O × G.Plain) → Prog (G.Keyed O) Keyed.Ans y.2.Ans := reach fun o z => call ((o, z.2.1), z.label)

/-- The honest parties, where `E` answers the calls under keys of honest pairs. -/
def onKeys (E : Env (G.Keyed O) Keyed.Ans) : Env (G.Call (G.Link O)) Call.Ans :=
  E.served (fun c s => (honest c s).via hashed) fun _ => .unused

variable (G O) in
/-- The real world with ideal pair keys. -/
def real : Env (G.Call (G.Link O)) Call.Ans := onKeys (Env.random fun y => unif y.Ans)

end Setting
end SeedEngine.Setup
