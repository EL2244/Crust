import SeedEngine.Setup.Statement.Simulator

/-! # The set-up of keys: pair keys from a KEM

This is Algorithm 6 of `specs/seed-engine.md` from the salts to the store, with the departures below. Once a run has its name, it encapsulates to each other holder. The key
of a pair is the hash of the name, the pair and both secrets. Keys of sets leave under these keys before anything confirms them,
and the echo confirms both. The claim joins Lemma 1 of `proofs/cores-joined.md`, for a run that is joined to a set-up, with
Lemma 6 of `proofs/seed-engine.md`.

**Model.**
* The KEM, such as ML-KEM-1024, is a fixed scheme with secrets of 32 bytes. Each party has one lasting key pair for all runs,
  and it serves nothing else.
* *Authentic keys.* Toward an honest holder a run uses the key that this holder made. Toward a corrupt holder it uses the key
  that the terms list, which may be any key. Terms may hold any list of keys, so also copies of honest ones. The name hashes the terms.
* The network may deliver any ciphertext, and may pass an honest one off as that of another party or run.
* The hash for pair keys is a random oracle with classical calls. The other three hashes and `F` are fixed functions.

**Departures from the specification.** Salts and the coins of the KEM are uniform, where the specification derives them from
64 fresh bytes and the seed of the lasting key (`Statement.Hedged` closes this gap). Tests on public values (two equal keys, the input checks of the KEM) only stop
a run and are left to the environment. **Departures from the two lemmas.** Repeated salts and collisions of names count once.
The terms for the KEM count one *slot* for each run and honest party, used or not. Solvers, finders and the simulator make all slots
at the start and search them at each decapsulation, so their work grows with the number of slots. **Not covered.** Fresh KEM
keys for a run, and all that `Statement.Simulator` leaves out. A run for pair keys apart from the set-up is in `Statement.Stored`. -/
noncomputable section
namespace SeedEngine.Setup
open Finset Function Classical Common
open Common.Channels (Capsule)
open GyreHelped.Links (eachOf Nil Key)
open GyreHelped.Links.Kem (Ask Seeds Client seeds owner opener)
open SeedEngine.Keyed (fetch)

namespace Setting
variable (G : Setting)

/-- The KEM, the keys that terms list, and the PRF. -/
structure Wiring where
  κ : Capsule Key
  ek : G.Terms → G.H → κ.EK
  F : G.K → G.Known

/-- An encapsulation of a run toward an honest party. -/
abbrev Slot := G.Id × {j : G.H // j ∉ G.corrupt}
/-- An input of the hash for pair keys: the name, the pair, and both secrets, that of the lesser party first. -/
abbrev Pairing (E : Type) := G.Dg × Sym2 G.H × E × E

variable {G} (W : G.Wiring)

/-- The party under whose key a slot encapsulates. -/
def Slot.host (x : G.Slot) : G.H := x.2.1

/-- The calls of the network. -/
inductive Wire
  /-- The public keys. Those at places of corrupt parties serve nothing. -/
  | keys
  | hash (z : G.Pairing Key)
  | start (m : G.Id) (i : G.H) (τ : G.Terms)
  /-- The run forms its name and sends a ciphertext to each other holder. -/
  | name (m : G.Id) (salts : G.H → G.Dg)
  /-- It gets a ciphertext from each other holder, forms its pair keys, and sends the keys of sets that it makes. -/
  | deal (m : G.Id) (cts : G.H → W.κ.CT)
  | echo (m : G.Id) (got : G.S → G.K)
  | finish (m : G.Id) (macs : G.H → G.K)

variable {W}

/-- The answers. -/
@[reducible] def Wire.Ans : Wire W → Type
  | .keys => G.H → W.κ.EK
  | .hash _ => G.K
  | .start .. => Option G.Dg
  | .name .. => Option (G.Head × (G.H → Option W.κ.CT))
  | .deal .. => Option (G.H → G.S → G.K)
  | .echo .. => Option (G.H → G.K)
  | .finish .. => Prop

variable (W) in
/-- An environment. -/
abbrev Network := Prog (Wire W ⊕ G.Look) (Two Wire.Ans Look.Ans)

variable (W) in
/-- How the code below reaches the KEM, the hash and the steps of `Statement.Real`. Secrets have the type `E`. -/
structure Box (Q : Type) (R : Q → Type) (E L : Type) where
  ek : G.H → W.κ.EK
  enc : G.Slot → Prog Q R (W.κ.CT × E)
  dec : G.H → W.κ.CT → Prog Q R E
  /-- A string of 32 bytes as a secret. -/
  known : Key → E
  hash : G.Pairing E → Prog Q R G.K
  /-- The link that an input of the hash gives. -/
  link : G.Pairing E → Prog Q R L
  below : (c : G.Call L) → Prog Q R c.Ans

variable (G) in
/-- What a run keeps between its name and its pair keys: its head and the secrets that it has sent. -/
abbrev Kept (E : Type) := G.Id → Option (G.Head × (G.H → Option E))

variable {Q E L α : Type} {R : Q → Type}

/-- The code for pair keys, in front of the steps. -/
def layer [Nonempty L] (b : Box W Q R E L) :
    (c : Wire W ⊕ G.Look) → G.Kept E → Prog Q R (Two Wire.Ans Look.Ans c × G.Kept E)
  | .inl .keys, t => pure (b.ek, t)
  | .inl (.hash z), t => (·, t) <$> b.hash (z.1, z.2.1, b.known z.2.2.1, b.known z.2.2.2)
  | .inl (.start m i τ), t => (·, t) <$> b.below (.inl (.start m i τ))
  | .inl (.name m salts), t => do
    let some h : Option G.Head ← b.below (.inl (.name m salts)) | pure (none, t)
    let out ← eachOf fun l => if l ∈ (G.holders h.terms).erase h.party then
      some <$> if c : l ∈ G.corrupt then Prod.map id b.known <$> sample (W.κ.encaps (W.ek h.terms l)) else b.enc (m, ⟨l, c⟩)
      else pure none
    pure (some (h, fun l => (out l).map Prod.fst), update t m (some (h, fun l => (out l).map Prod.snd)))
  | .inl (.deal m cts), t =>
    match t m with
    | none => pure (none, t)
    | some (h, mine) => do
      let links ← eachOf fun l =>
        match mine l with
        | none => pure (Classical.arbitrary L)
        | some e => do
          let e' ← b.dec h.party (cts l)
          b.link (h.name, s(h.party, l), if h.party < l then (e, e') else (e', e))
      (·, update t m none) <$> b.below (.inl (.deal m links))
  | .inl (.echo m got), t => (·, t) <$> b.below (.inl (.echo m got))
  | .inl (.finish m macs), t => (·, t) <$> b.below (.inl (.finish m macs))
  | .inr c, t => (·, t) <$> b.below (.inr c)

/-! ## The real world -/

variable (W) in
/-- Calls of the KEM and of the hash. -/
abbrev Outer := Ask W.κ G.H G.Slot ⊕ G.Pairing Key
/-- The answers. -/
abbrev Outer.Ans : Outer W → Type := Two Ask.Reply fun _ => G.K

/-- Secrets are strings, and a link is the key that the hash gives. -/
def onBytes (ek : G.H → W.κ.EK) : Box W (G.Call G.K ⊕ Outer W) (Two Call.Ans Outer.Ans) Key G.K where
  ek := ek
  enc x := .ask (.inr (.inl (.link x))) .ret
  dec j c := .ask (.inr (.inl (.open j c))) .ret
  known := id
  hash z := .ask (.inr (.inr z)) .ret
  link z := .ask (.inr (.inr z)) .ret
  below c := .ask (.inl c) .ret

/-- The honest parties with `F` under these keys. -/
def underBytes : (c : G.Call G.K ⊕ Outer W) → G.State G.K → Prog (Outer W) Outer.Ans (Two Call.Ans Outer.Ans c × G.State G.K)
  | .inl c, s => (honest c s).via fun y : G.K × G.Plain => pure (W.F y.1 y.2.label)
  | .inr c, s => .ask c fun a => .ret (a, s)

/-- The whole game but for the KEM: the environment, the honest parties and the random oracle. -/
def client (A : Network W Prop) : Client W.κ G.H G.Slot := fun ek =>
  aside (fun _ => unif G.K) ((·.1.1) <$> (A.serve (layer (onBytes ek)) fun _ => none).serve underBytes fun _ => .unused)

/-- **The real world.** Each party makes its key pair, and each encapsulation draws fresh coins. -/
def wired (A : Network W Prop) : ℝ := Env.closed.Pr do
  let keys ← sample (eachOf fun _ : G.H => W.κ.keygen)
  (client A fun j => (keys j).1).via fun
    | .link x => sample (W.κ.encaps (keys x.host).1)
    | .open j c => pure (W.κ.decaps (keys j).2 c)

/-! ## The simulator

It makes the key pairs of honest parties and the ciphertexts of all slots. It never reads the secret of a slot, and writes the
slot in its place. Toward an honest peer, the name with both secrets in this form is the origin. Toward a corrupt peer it takes
the key from a random function, which also answers the environment's calls of the hash and is set nowhere. -/

variable (G) in
/-- A secret: the slot that made it, or a string. -/
abbrev Mark := G.Slot ⊕ Key
variable (G) in
/-- An origin: the name and both secrets. -/
abbrev Origin := G.Dg × G.Mark × G.Mark

instance : Nonempty G.Mark := ⟨.inr 0⟩

/-- The box on marks, for drawn keys and ciphertexts. Equal ciphertexts under one key count as one slot. -/
def onMarks (z : Seeds W.κ G.H G.Slot) :
    Box W (G.Call (G.Link G.Origin) ⊕ G.Pairing G.Mark) (Two Call.Ans fun _ => G.K) G.Mark (G.Link G.Origin) :=
  let ct (x : G.Slot) := (z.links x).1
  { ek j := (z.keys j).1
    enc x := pure (ct x, .inl ((owner Slot.host ct x.host (ct x)).getD x))
    dec j c := pure ((owner Slot.host ct j c).elim (.inr (W.κ.decaps (z.keys j).2 c)) .inl)
    known := .inr
    hash y := .ask (.inr y) .ret
    link y := if Quiet y.2.1 then pure ((y.1, y.2.2), Classical.arbitrary _)
      else .ask (.inr y) fun k => .ret ((y.1, y.2.2), W.F k)
    below c := .ask (.inl c) .ret }

/-- Below the layer stand the simulator for ideal pair keys and the random function. A look gets no answer. -/
def underMarks : (c : G.Call (G.Link G.Origin) ⊕ G.Pairing G.Mark) →
    (G.simulator G.Origin).σ × (G.Pairing G.Mark → Option G.K) → Prog G.Adv (fun _ => Unit)
      (Two Call.Ans (fun _ => G.K) c × (G.simulator G.Origin).σ × (G.Pairing G.Mark → Option G.K))
  | .inl (.inl c), s => (fun r => (r.1, r.2, s.2)) <$> (G.simulator G.Origin).act c s.1
  | .inl (.inr (.result _)), s | .inl (.inr (.read ..)), s => pure (none, s)
  | .inr y, s => (fun r => (r.1, s.1, r.2)) <$> fetch (fun _ => unif G.K) y s.2

variable (W) in
/-- The simulator. -/
def wiredSimulator : G.Simulator (Wire W) Wire.Ans where
  σ := Seeds W.κ G.H G.Slot × G.Kept G.Mark × (G.simulator G.Origin).σ × (G.Pairing G.Mark → Option G.K)
  first := (seeds W.κ Slot.host).bind fun z => (G.simulator G.Origin).first.map fun u => (z, fun _ => none, u, fun _ => none)
  act c s := (fun r => (r.1.1, s.1, r.1.2, r.2)) <$> (layer (onMarks s.1) (.inl c) s.2.1).serve underMarks s.2.2

/-- The message starts a run. -/
def Wire.opens : Wire W → Option (G.Id × G.H × G.Terms)
  | .start m i τ => some (m, i, τ)
  | _ => none

variable (W) in
/-- The ideal world. -/
def wiredIdeal : Env (Wire W ⊕ G.Look) (Two Wire.Ans Look.Ans) := idealWith Wire.opens (wiredSimulator W)

/-! ## The reductions -/

/-- The environment with the layer on marks, as an environment for ideal pair keys. -/
def inner (A : Network W α) : Prog (G.Call (G.Link G.Origin)) Call.Ans α := do
  let z ← sample (seeds W.κ Slot.host)
  aside (fun _ => unif G.K) (Prod.fst <$> A.serve (layer (onMarks z)) fun _ => none)

/-- A party has formed one name in two runs. -/
def State.Twice (s : G.State L) : Prop :=
  ∃ m m' i x x', m ≠ m' ∧ (s m).input = some (i, x) ∧ (s m').input = some (i, x') ∧ G.hashName x = G.hashName x'

/-- The call goes to the hash for pair keys. -/
def Wire.isHash : Wire W ⊕ G.Look → Bool
  | .inl (.hash _) => true
  | _ => false

/-- For `q` calls of the hash by the environment: one term of IND-CCA security and one failure for each slot, guessed secrets,
one PRF term for each run and peer, and the bound for ideal pair keys. A solver against the KEM (`opener`) runs the whole game
once and returns its bit. A solver against the PRF also returns true if a party has formed a name twice. -/
def wiredBound (A : Network W Prop) (q : ℕ) : ℝ :=
  let n := Fintype.card G.Id * Fintype.card G.H
  ∑ x, W.κ.kem.cca Env.closed (opener Slot.host (client A) x) + Fintype.card G.Slot * W.κ.failure +
    2 * (q + n) / 2 ^ 256 + prfTerms W.F n (game (fun r => r.1 ∨ r.2.Twice) (inner A)) + bound (inner A)

/-- On each path all calls of the challenge hold one name and one pair. -/
def OneKey : Prog (Empty ⊕ G.Label) (Two Nil (Label.Ans G)) α → Option (G.Dg × Sym2 G.H) → Prop
  | .ret _, _ => True
  | .draw _ k, a => ∀ b, OneKey (k b) a
  | .ask (.inl _) k, a => ∀ r, OneKey (k r) a
  | .ask (.inr z) k, a => (∀ p ∈ a, p = (z.1, z.2.1)) ∧ ∀ r, OneKey (k r) (some (z.1, z.2.1))

variable (G) in
/-- A label without the name and the pair. -/
abbrev Rest := G.Own G.Dg ⊕ G.X
/-- The answer. -/
abbrev Rest.Ans (w : G.Rest) : Type := Two (fun _ => G.K) G.Out w

instance : (w : G.Rest) → Fintype w.Ans
  | .inl _ => G.key'
  | .inr y => G.out y
instance : (w : G.Rest) → Nonempty w.Ans
  | .inl _ => ⟨(0 : G.K)⟩
  | .inr y => G.out' y

/-- Drops the name and the pair from each call of the challenge. -/
def strip : (c : Empty ⊕ G.Label) → Prog (Empty ⊕ G.Rest) (Two Nil Rest.Ans) (Two Nil (Label.Ans G) c)
  | .inl e => e.elim
  | .inr z => .ask (.inr z.2.2) .ret

end Setting
open Setting

/-- **The set-up on pair keys from a KEM realizes the ideal step.** -/
def FromKem : Prop := ∀ (G : Setting), G.Ok → ∀ (W : G.Wiring) (A : Network W Prop) (q : ℕ), A.Calls Wire.isHash q →
  wired A ≤ (wiredIdeal W).Pr A + wiredBound A q

/-- **The calls of the solvers.** Let the environment send `t` messages to runs and make `q` reads. A solver against the KEM asks
for at most one decapsulation for each message and peer. The environment that the other solvers run sends at most `t` messages and
makes at most `q` reads. -/
def WiredCalls : Prop := ∀ (G : Setting) (W : G.Wiring) (A : Network W Prop) (t q : ℕ),
  A.Calls (fun | .inl .keys | .inl (.hash _) | .inr _ => false | _ => true) t → A.Calls (fun | .inr (.read ..) => true | _ => false) q →
  (∀ x w, (opener Slot.host (client A) x w).Calls Sum.isRight (t * Fintype.card G.H)) ∧
    (inner A).Calls Call.isStep t ∧ (inner A).Calls Call.isRead q

/-- **A key from the KEM serves one name and one pair.** -/
def OneName : Prop := ∀ (G : Setting), G.Ok → ∀ (W : G.Wiring) (A : Network W Prop) (n : ℕ)
  (out : Prop × G.State (G.Link G.Origin) → Prop), OneKey (solver W.F n (game out (inner A))) none

/-- **So `F` need not read them.** If it drops name and pair, each PRF term is a term for the function on the rest of the label. -/
def DropName : Prop := ∀ (G : Setting), G.Ok → ∀ (W : G.Wiring) (F : G.K → (w : G.Rest) → w.Ans), (W.F = fun k (z : G.Label) => F k z.2.2) →
  ∀ (A : Network W Prop) (n : ℕ) (out : Prop × G.State (G.Link G.Origin) → Prop),
  Keyed.prf Env.closed W.F (solver W.F n (game out (inner A))) = Keyed.prf Env.closed F ((solver W.F n (game out (inner A))).via strip)

end SeedEngine.Setup
