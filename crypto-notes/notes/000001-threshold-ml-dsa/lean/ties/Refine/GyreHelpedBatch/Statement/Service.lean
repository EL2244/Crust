import Refine.GyreHelpedBatch.Statement.Links
import GyreHelped.Links.Statement.Service
/-! # The steps of the links are steps of the model's link service

The model's real service (`Net.real`) runs here on a capsule made from the KEM on bytes, for any net whose members are numbered in
their order, with its KEM calls answered by the real KEM service and its oracle by `O`. Each step of `Statement/Links` that answers is
then a run of the service's step, with the same reply and the same next place, and a false MAC in step 3 stops both.

The claim is on single runs and bounds no chance. The service draws key pairs, coins and private seeds, where the crate hashes
them, so the claim asks that key pairs and seeds be the party's, and says that its encapsulations are among those that the capsule
can draw. It asks, as the service does, that the party hold the true lasting keys of its honest peers. Refusals for a length or by
the KEM are not compared, since the service has none. The later uses of the keys (`use`, `tag`, `test`, `nonce`) are not compared.
A second claim says that two parties of one run that finish hold one pair key and one run key if the encapsulations at hand open and
their messages arrive unchanged. -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Rust Classical Finset Common Common.Channels Refine.GyreHelped _root_.GyreHelped.Links
open gyre_helped.wire (Abort)
open List (ofFn)

/-- The bits of 32 bytes, low bits first, and the bytes of 256 bits. -/
def keyOf (b : Bytes) : Key := fun i => if (b.getD (i / 8) 0).val.testBit (i % 8) then 1 else 0
def keyBytes (k : Key) : Bytes := ofFn fun i : Fin 32 => .ofNat 256 (∑ j : Fin 8, (k ⟨8 * i + j, by omega⟩).val * 2 ^ j.val)
/-- The capsule of a KEM on bytes: seeds of 64 bytes and coins of 32 bytes are uniform. -/
@[reducible] def Kem.capsule (K : Kem) : Capsule Key where
  EK := Bytes
  DK := Bytes
  CT := Bytes
  keygen := (unif (Fin 64 → Fin 256)).map fun s => (K.key (ofFn s), ofFn s)
  encaps e := (unif (Fin 32 → Fin 256)).map fun c => let x := (K.enc e (ofFn c)).getD ([], []); (x.1, keyOf x.2)
  decaps d c := keyOf ((K.dec d c).getD [])
/-- Some draws lead a program without calls to the result `x`. -/
def Can {α : Type} (x : α) : Prog Empty Nil α → Prop
  | .ret a => a = x
  | .draw p k => ∃ b ∈ p.support, Can x (k b)
  | .ask e _ => e.elim

variable (O : Oracles) (K : Kem) {N : Net} {S : ℕ}
/-- What the two sides share: the numbers of parties and the names of runs, the answers of the oracle, the key pairs and links, and
the private seeds. -/
structure Scene (κ : Capsule Key) (N : Net) (S : ℕ) where
  (num : N.P → ℕ) (runName : N.R → Bytes) (ora : (x : Net.Raw N κ) → x.Out)
  (z : _root_.GyreHelped.Links.Kem.Seeds κ (N.Pair S) (N.Link S)) (own : N.R → N.P → Key × Key)
variable {K} (w : Scene K.capsule N S)
/-- The oracle answers keys and the MACs of step 2 as `O` does on the same inputs in bytes. -/
structure Scene.Reads : Prop where
  pair : ∀ fresh r a b s t, keyBytes (w.ora (.pair fresh r a b s t)) = ofFn (O.short (label (if fresh then "run" else "pair"))
    [w.runName r, le 4 (w.num a), le 4 (w.num b), keyBytes s, keyBytes t])
  link : ∀ k r a b e e' c, keyBytes (w.ora (.link k r a b e e' c)) =
    ofFn (O.short (label "link") [keyBytes k, w.runName r, le 4 (w.num a), le 4 (w.num b), e, e', c])
def Scene.pub (k : N.Pair S) : Bytes := (w.z.keys k).1
/-- The service can answer the call `x` in the state `u` with `res`. -/
def Scene.Answers (x : Net.Ask N K.capsule) (u : Net.Ends N K.capsule × List N.R) (res : x.Reply × Net.Ends N K.capsule × List N.R) : Prop :=
  Can res ((Net.real w.pub w.own x u).via fun
    | .inl q => _root_.GyreHelped.Links.Kem.real w.z q
    | .inr q => pure (w.ora q))
/-- The scene `w'` differs from `w` at most in links that `a` sends in one pass of the run `σ`, each of which the capsule can draw under
the key of its receiver. -/
def Scene.Redraws (w' : Scene K.capsule N S) (σ : Fin S) (fresh : Bool) (a : N.P) : Prop := ∃ links, w' = { w with z := { w.z with links } } ∧
  ∀ x, links x = w.z.links x ∨ (x.1.1 = σ ∧ x.1.2.1 = fresh ∧ x.1.2.2.1 = a ∧ links x ∈ (K.capsule.encaps (w.pub (N.host x))).support)

variable (r : N.R) (σ : Fin S) (a : N.P) (y : Linking)
/-- Party `a` in run `r`, which started as number `σ`, is the party `y`: the members are numbered from 0 in their order, and the name, the
key pairs and the private seeds agree. -/
structure Scene.Is : Prop where
  order : StrictMonoOn w.num N.members ∧ N.members.image w.num = range y.n
  me : a ∈ N.members ∧ w.num a = y.me ∧ w.runName r = y.run
  keys : (w.z.keys (none, a)).2 = y.own ∧ w.z.keys (some σ, a) = (K.key y.fresh, y.fresh)
  seeds : keyBytes (w.own r a).1 = y.lasting y.me ∧ keyBytes (w.own r a).2 = ofFn (O.short (label "run-self") [y.run, y.own])
/-- The place of the service holds what the party holds after step 1 or step 2. -/
def Scene.At : Net.End N K.capsule → Prop
  | .first sent => y.freshKey y.me = w.pub (some σ, a) ∧ ∀ p ∈ N.members.erase a, ∃ x ∈ sent p, keyBytes x.2 = y.sent (w.num p)
  | .second lasting _ fresh sent => y.freshKey y.me = w.pub (some σ, a) ∧ (∀ p ∈ N.members, keyBytes (lasting p) = y.lasting (w.num p)) ∧
      ∀ p ∈ N.members.erase a, fresh p = y.freshKey (w.num p) ∧ keyBytes (sent p) = y.freshSent (w.num p)
  | _ => False

variable (b : Net.Ends N K.capsule) (l : List N.R)
/-- **Step 1**, by an honest party that holds the true lasting keys of its honest peers. -/
def StepOne : Prop := b r a = .idle → N.slot S (N.enter l r) r = some σ → a ∈ N.honest →
  (∀ p ∈ N.members, p ∈ N.honest → w.pub (none, p) = y.keys (w.num p)) → ∀ out y', y.first O K = .ok (out, y') →
  ∃ w' e cts sent, w.Redraws w' σ false a ∧
    w'.Answers (.first r a fun p => y.keys (w.num p)) (b, l) (some (e, cts), b.put r a (.first sent), N.enter l r) ∧
    (∃ c, out = e ++ y.peers.flatMap c ∧ ∀ p ∈ N.members.erase a, cts p = some (c (w.num p))) ∧
    w'.Is O r σ a y' ∧ w'.At σ a y' (.first sent)
/-- **Step 2**, on the fresh keys and ciphertexts that the message `m` holds. -/
def StepTwo : Prop := ∀ sent, b r a = .first sent → N.slot S l r = some σ → w.At σ a y (.first sent) →
  ∀ m out y', y.second O K m = .ok (out, y') → ∃ w' v k cts e s, w.Redraws w' σ true a ∧
    w'.Answers (.second r a (fun p => y.part m 3136 0 1568 (w.num p)) fun p => y.part m 3136 1568 1568 (w.num p)) (b, l)
      (some v, b.put r a (.second k cts e s), l) ∧
    (∃ c t : ℕ → Bytes, out = y.peers.flatMap (fun i => c i ++ t i) ∧
      ∀ p ∈ N.members.erase a, ∃ τ, v p = some (c (w.num p), τ) ∧ keyBytes τ = t (w.num p)) ∧
    w'.Is O r σ a y' ∧ w'.At σ a y' (.second k cts e s)
/-- **Step 3**, on the ciphertexts and MACs that the message `m` holds. The service has one answer: it links the party with the same
keys, or it stops the party where a MAC is false. -/
def StepThree : Prop := ∀ k cts e s, b r a = .second k cts e s → N.slot S l r = some σ → w.At σ a y (.second k cts e s) → ∀ m,
  let x : Net.Ask N K.capsule := .third r a (fun p => y.part m 1600 0 1568 (w.num p)) fun p => keyOf (y.part m 1600 1568 32 (w.num p))
  (∀ keys, y.third O K m = .ok keys → ∃ run, (∀ res, w.Answers x (b, l) res ↔ res = (true, b.put r a (.linked k run), l)) ∧
    ∀ p ∈ N.members, keyBytes (k p) = keys.1 (w.num p) ∧ keyBytes (run p) = keys.2 (w.num p)) ∧
  (y.third O K m = .error .Echo → ∀ res, w.Answers x (b, l) res ↔ res = (false, b.put r a .failed, l))

/-- **The links follow the service.** -/
def Serves : Prop := ∀ O (K : Kem) (N : Net) S (w : Scene K.capsule N S) r σ a y b l, w.Reads O → w.Is O r σ a y →
  StepOne O w r σ a y b l ∧ StepTwo O w r σ a y b l ∧ StepThree O w r σ a y b l

/-- Decapsulation under a seed opens each encapsulation under the key of that seed. -/
def Kem.Correct (K : Kem) : Prop := ∀ s c x, K.enc (K.key s) c = some x → K.dec s x.1 = some x.2
/-- The party `y` answered steps 1 and 2 with `o₁` and `o₂`, took the messages `m₂` and `m₃`, and ended with `keys`. -/
structure Linkage (K : Kem) (y : Linking) where
  (o₁ o₂ m₂ m₃ : Bytes) (y₁ y₂ : Linking) (keys : (ℕ → Bytes) × (ℕ → Bytes))
  (steps : y.first O K = .ok (o₁, y₁) ∧ y₁.second O K m₂ = .ok (o₂, y₂) ∧ y₂.third O K m₃ = .ok keys)
/-- The party `y` is a peer of `y'` in one run and holds its lasting key, and what `y'` sent for `y` reached it unchanged. -/
structure Linkage.Heard {K : Kem} {y y' : Linking} (u : Linkage O K y) (u' : Linkage O K y') : Prop where
  peer : y'.me ∈ y.peers ∧ y.run = y'.run ∧ y.keys y'.me = K.key y'.own
  fresh : y.part u.m₂ 3136 0 1568 y'.me = u'.o₁.take 1568
  first : y.part u.m₂ 3136 1568 1568 y'.me = y'.part (u'.o₁.drop 1568) 1568 0 1568 y.me
  second : y.part u.m₃ 1600 0 1568 y'.me = y'.part u'.o₂ 1600 0 1568 y.me
/-- The two encapsulations that `y` made for `y'` open under the seeds of `y'`. -/
def OpensFor (K : Kem) (y y' : Linking) : Prop :=
  (∀ x, y.enclose O K 0 (K.key y'.own) y'.me = some x → K.dec y'.own x.1 = some x.2) ∧
  ∀ x, y.enclose O K 1 (K.key y'.fresh) y'.me = some x → K.dec y'.fresh x.1 = some x.2
/-- **One key for a pair.** If the four encapsulations at hand open, two parties that heard each other end with one pair key and one run
key. ML-KEM fails to open with a small chance, which no claim here bounds. -/
def OneKey : Prop := ∀ O (K : Kem) y y' (u : Linkage O K y) (u' : Linkage O K y'), OpensFor O K y y' → OpensFor O K y' y →
  u.Heard O u' → u'.Heard O u →
  u.keys.1 y'.me = u'.keys.1 y.me ∧ u.keys.2 y'.me = u'.keys.2 y.me
end Refine.GyreHelpedBatch
