import Refine.Seed.Statement.Parse
import Refine.Seed.Statement.Lock

/-!
# Links from the code's values to the model's claims

Three calls give values that the model's claims speak of only under a fact about the caller or about ML-KEM. The claims
here name each fact and join the two sides. named gives the model's signed seed when its entries come from distinct
signers. A voter holds the model's secrets when Decaps opens each honest capsule to its key. A reader of a sealed
message gives the model's verdict when Decaps on the rebuilt key is the model's. ML-KEM is an outside call, so the facts
on Decaps are premises. FIPS 203 gives the first for an honest capsule up to its failure rate, if the listed key is the
voter's. The game of Seed.Statement.Capsules counts that rate, and it is not carried to the code. For sealed messages,
Refine.Seed.Statement.LockTop carries the games that count it.
-/

namespace Refine.Seed

open Aeneas Aeneas.Std Aeneas.Std.WP Finset
open _root_.Seed.Keys (InRange app unpack)
open _root_.Seed.Timelock (Kem Ek Sent verdict)

/-! ## The signed seed -/

/-- The signed seed (Seed.Setup.SignedSeed). Let the entries be the votes of distinct signers, let fewer than T parties be
corrupt, and let all others vote for y. Then named gives y if T entries name it and it is not 32 zero bytes, and else nothing. That
the signers are distinct and that their signatures passed is the caller's to check: one signer listed T times names any seed. -/
def NamedSigned : Prop := ∀ (st : varve.setup.Setup) (signed : Slice (Array U8 32#usize)) (P : Type)
    (signers : List P) (corrupt : Finset P) (vote : P → Key) (y : Key),
  signers.Nodup → signed.val.map key = signers.map vote → #corrupt < st.t.val → (∀ j ∉ corrupt, vote j = y) →
  varve.named st signed ⦃ r => r.map key = if st.t.val ≤ (signers.map vote).count y ∧ y ≠ 0 then some y else none ⦄

/-! ## A voter's keys -/

/-- What Decaps gives under the party's lasting key for the capsule of helper number h to the missing party number a. -/
def opened (K : Kems) (me : varve.setup.Identity) (hd : varve.table.Head) (c : List U8) (a h : ℕ) : Option Key :=
  K.decaps (K.expanded (K.kemSeed (Rust.nats me.secret.val)))
    (Rust.nats ((c.drop (1568 * (a * hd.helpers.length + h))).take 1568))

/-- What the tie needs of party j's capsules. Decaps opens each honest capsule to the key that the model draws for it,
which asks that the setup lists the KEM key of me for party j, and that ML-KEM does not fail on that capsule. Where the record names a forged capsule's key, it names what Decaps gives, or zero if Decaps refuses. -/
def CapsulesOpen {S : Type} (K : Kems) (st : varve.setup.Setup) (me : varve.setup.Identity)
    (hd : varve.table.Head) (c : List U8) (j : U16) (ω : (setupOf S st).Draws Key Key) (s : S)
    (X : (setupOf S st).Fix Key) : Prop :=
  ∀ a ∈ hd.missing.val.idxOf? j, ∀ h < hd.helpers.length,
    match (if pt hd.helpers.val[h]! ∈ X.forged then X.capsule (pt j) (pt hd.helpers.val[h]!) else none) with
    | some κ => (opened K me hd c a h).getD 0 = κ
    | none => opened K me hd c a h = some (ω.secret (.capsule s (pt j) (pt hd.helpers.val[h]!)))

/-- On whole capsules with the head's digest, Voter::new gives a voter of party j that meets VoterIs, the premise of
Votes, if the head names the session, the party's own secret is the model's and its capsules open as CapsulesOpen says. -/
def VoterMeets [varve.Ext] : Prop := ∀ (H : Digests) (K : Kems) (st : varve.setup.Setup)
    (me : varve.setup.Identity) (j : U16) (hd : varve.table.Head) (c : Slice U8) (S : Type)
    (ω : (setupOf S st).Draws Key Key) (s : S) (X : (setupOf S st).Fix Key),
  DigestsAre H → KemsAre K → hd.missing.length ≤ 128 → hd.helpers.length ≤ 128 →
  c.length = 1568 * hd.missing.length * hd.helpers.length → H.capsules (Rust.nats c.val) = dig hd.capsules →
  key me.own = ω.secret (.own ((setupOf S st).party s (pt j))) → CapsulesOpen K st me hd c.val j ω s X → hd.sid = st.sid →
  varve.table.Voter.new me j hd c ⦃ r => ∃ vt ∈ r, vt.j = j ∧ VoterIs st hd vt ω s X ⦄

/-! ## A reader's verdict -/

/-- FIPS 203's expanded decapsulation key: the secret s in NTT form, the key's bytes, their hash, and the seed z. -/
def dkBytes (L : Locks) (ek : List ℕ) (s : _root_.Seed.Keys.Vec) (z : Key) : List ℕ :=
  encoded s ++ ek ++ List.ofFn (fun i => (L.keyHash ek i).val) ++ List.ofFn fun i => (z i).val
/-- What the tie needs of ML-KEM on a view's key: on each expanded key with the bytes ek, Decaps is the model's for the
key x. -/
def DecapsIs (L : Locks) (kem : Kem Capsule) (ek : List ℕ) (x : Ek) : Prop := ∀ s z c,
  (L.decaps (dkBytes L ek s z) (capsuleBytes c)).map bitsOf = some (kem.decaps (x, s) (bitsOf z) c)
/-- The ciphertext, the tag and the masked message in 1,632 bytes. -/
def sentOf (b : List U8) : Sent Capsule :=
  (fun i => Rust.byte (b.getD i.val 0#u8), bitsOf fun i => Rust.byte (b.getD (1568 + i.val) 0#u8),
    bitsOf fun i => Rust.byte (b.getD (1600 + i.val) 0#u8))

/-- Opening and unsealing give the model's verdict. Let the key's bytes hold the model's key x: its vector in NTT form,
and a seed whose matrix is that of x. On any candidate and any bytes, a reader whose candidate opens the key gives the
verdict of the candidate's secret on 1,632 bytes, and refuses other lengths. If x is the key of a short pair y, the
packed form of y 0 opens it, and if no other short pair fits x, each verdict is that of y 0 (Seed.Timelock.Agree). -/
def Verdicts [varve_keys.Ext] : Prop := ∀ L, LocksAre L →
  ∀ (kem : Kem Capsule) (x : Ek) (k : varve_keys.key.Key) (rho : Slice U8) (cand : Slice U16) (l b : Slice U8) (lb : Label),
    k.ek.length = 1568 → Rust.nats rho.val = Rust.nats (k.ek.val.drop 1536) →
    (∃ v ∈ unpack12 (Rust.nats (k.ek.val.take 1536)) 1024, ∀ i : Fin 4, block (v.map fun a => (a : F)) i = nttOne (x.2 i)) →
    (∀ i j : Usize, i.val < 4 → j.val < 4 → varve_keys.hash.matrix_entry rho i j ⦃ e =>
      e.length = 256 ∧ Reduced e.val ∧ ∀ i' j' : Fin 4, i'.val = i.val → j'.val = j.val →
        block (fvs e.val) 0 = nttOne (kem.Ex x.1 i' j') ⦄) →
    DecapsIs L kem (Rust.nats k.ek.val) x → Rust.nats l.val = labelBytes lb →
    let T := tablesOf L (keyRun k) k.view.val
    let s := unpack fun g => fv cand.val[g.val]!
    varve_keys.key.Key.open k cand ⦃ r =>
      (∀ o ∈ r, varve_keys.key.Opened.unseal o l b ⦃ m => m.map (fun y => bitsOf (key y)) =
        if b.length = 1632 then verdict kem T (x, s) lb (sentOf b.val) else none ⦄) ∧
      ∀ y, x = (kem.keyOf x.1 y).1 → (∀ t, InRange 2 (y t)) →
        (Rust.nats cand.val = List.ofFn (fun g => (_root_.Seed.Keys.pack (y 0) g).val) → r.isSome) ∧
        (r.isSome → (∀ y' ≠ y, (∀ t, InRange 2 (y' t)) → app (kem.Ex x.1) (y' 0) + y' 1 ≠ app (kem.Ex x.1) (y 0) + y 1) →
          verdict kem T (x, s) lb (sentOf b.val) = verdict kem T (kem.keyOf x.1 y) lb (sentOf b.val)) ⦄

end Refine.Seed
