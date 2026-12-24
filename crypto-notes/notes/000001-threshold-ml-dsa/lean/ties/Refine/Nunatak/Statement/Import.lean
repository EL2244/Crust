import Refine.Nunatak.Statement.Keygen
/-!
# The import of a stock key: split and the private Keygen.import

The model of key generation leaves the import out, so this file states it directly. split reads a secret key of ML-DSA-65
and three identity keys, refuses a string that is not a key and a list that is not Distinct, and deals three pieces that sum to the
key, from a digest of its seed, the key and the list. Each party takes the public key, t₀ and its two pieces, closed by a
digest of its number and these bytes, which has no key.
Rounds 0 and 1 are those of key generation. In round 2 the parties form the run's name and pair keys and open the pieces of
t, in round 3 each party checks that its three pieces of t give the dealt key and sends its echoes and seals, and finish checks
them. The links are those of key generation, with nothing before the body. The private call import takes the party's own seed,
and the rounds are steps of the private call advance, as in Statement.Keygen. No claim of security is made for the import. No
claim says that another seed, key or list gives other pieces, that other bytes or another number give another digest, or joins
the list of split to that of the parties.
-/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open nunatak (Abort)

variable (H : Hashes) (own : Bytes)
/-- What a party takes from the dealer: ρ, t and its two pieces. -/
structure Dealing where (rho : Rho) (t : Vec 6 Fq) (piece : Party → ModPair)
def Dealing.key (K : Dealing) : Key := ((K.rho, expandA K.rho), K.t)
/-- The bytes for party i before their digest: the public key, t₀ and the two pieces that i holds. -/
def Dealing.bytesFor (K : Dealing) (i : Party) : Bytes := (PK.of K.key.1 K.t).encode ++ packQ (modq (low K.t)) ++
  ((List.finRange 3).filter (· ≠ i)).flatMap fun j => packQ (pairVals (K.piece j))
/-- The bytes y for party i, closed by their digest. -/
def closedBy (i : Party) (y : Bytes) : Bytes := y ++ H.sha (label "handing" ++ [.ofNat 256 i] ++ y)
/-- What the dealer hands party i. -/
def Dealing.handed (K : Dealing) (i : Party) : Bytes := closedBy H i (K.bytesFor i)
/-- The dealing of a secret key on a seed of the pieces: the first two pieces are drawn from this seed, and the third is the rest. A key of
another length, with a coefficient outside [-4, 4], or whose tr or t₀ is not that of its s₁ and s₂, is refused. -/
def splitOf (sk seed : Bytes) : Except Abort Dealing :=
  let y := Fips204.skDecode Fips204.ml65 sk
  let s : Pair := (Fips204.toVec y.s1, Fips204.toVec y.s2)
  let ρ : Rho := fix 32 sk
  let t := image (expandA ρ) s
  let drawn (i : ℕ) := ofCoeffs fun c => (Rule.modq.kept (ownFlow H seed "split" i) 0 c : Fq)
  if sk.length = 4032 ∧ size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ y.tr = Fips204.real.h (PK.of (ρ, expandA ρ) t).encode 64 ∧
      Fips204.toVec y.t0 = low t
  then .ok ⟨ρ, t, ![drawn 0, drawn 1, (modq s.1, modq s.2) - drawn 0 - drawn 1]⟩ else .error .Malformed
/-- The three identity keys as bytes. -/
def identityKeys (keys : Std.Array (alloc.vec.Vec U8) 3#usize) : Party → Bytes := fun p => bytes (keys.val[p.val]!).val
/-- No key is empty, and no two are equal. -/
def Distinct (keys : Party → Bytes) : Prop := (∀ p, keys p ≠ []) ∧ Function.Injective keys
/-- What the owner hashes under its seed. -/
def ownerInput (sk : Bytes) (keys : Party → Bytes) : Bytes :=
  label "owner" ++ sk ++ (List.finRange 3).flatMap fun p => le 8 (keys p).length ++ keys p
/-- The dealing for these identity keys. The seed of the pieces is the first half of the digest. -/
def splitFor (sk seed : Bytes) (keys : Party → Bytes) : Except Abort Dealing :=
  if Distinct keys then splitOf H sk ((H.digest seed (ownerInput sk keys)).take 32) else .error .Malformed
def importLength (r : ℕ) (i j : Party) : ℕ :=
  if i = j then 0 else match r with
  | 0 => 32 + (2 - i.val) * 1568
  | 1 => i.val * 1568
  | 2 => openedT i j + 32
  | 3 => 160
  | _ => 0
variable (K : Dealing)
/-- The pieces of t come from the dealt pieces. -/
def Dealing.ext : Over := fun p => some (0, tOf (expandA K.rho) (K.piece p))
variable {H} in
def echoOf (st : State H) (i j : Party) : Str64 := oracle H
  (.digest ((record H (st.keys (third i j)) st.sid).echo i) (.echo st.sid K.rho K.t (K.piece (third i j))))
variable {H} in
def sealOf (st : State H) (j : Party) : Str64 := oracle H (.digest (record H (st.keys j) st.sid).hashSalt (.pieceHash (K.piece j)))
/-- A step of a party on the plain bytes of each sender. -/
def importStep (st : State H) (parts : Party → Bytes) : Except Abort (Outbox field (kem H) × State H) :=
  let others (f : Party → Body field) : Outbox field (kem H) := fun j => if j = st.me then none else some (.body (none, none) (f j))
  let (value, tag) := (parts (st.me + 1), parts (st.me + 2))
  match st.stage with
  | 0 | 1 => (run H own (st.step noExt expandA (inbox H own st parts))).elim (.error .Malformed) .ok
  | 2 =>
    let cs (j : Party) : Cts (kem H) := if j = st.me then (st.heard₁ j).getD [] else blocksAt (parts j) 0 j.val
    let sid := read64 (H.sha (ascii "nunatak/keygen" ++ [0] ++
      (List.finRange 3).flatMap (fun j => helloBytes H ((st.heard₀ j).getD default)) ++ (List.finRange 3).flatMap (ctsBytes H <| cs ·)))
    let keys (p : Party) := if p = st.me then 0 else (record H ((run H own (st.shared (some <| cs ·) (third st.me p))).getD 0) sid).pair
    let st : State H := { st with stage := 3, sid := sid, keys := keys }
    .ok (others fun j => .t ((run H own (st.tOpening K.ext (expandA K.rho) j)).getD (.inr 0)), st)
  | 3 =>
    let key := (record H (st.keys (st.me + 1)) st.sid).opening (PState.openIdx st.me 1)
    if tag ≠ .ofFn (H.mac (str32 key) (label "open") value) then .error .Key else
    match unpackQ (6 * 256) value 0 with
    | none => .error .Malformed
    | some v => if v + tOf (expandA K.rho) (K.piece (st.me + 1)) + tOf (expandA K.rho) (K.piece (st.me + 2)) ≠ K.t then .error .Key
      else .ok (others fun j => .echo (echoOf K st st.me j) (sealOf K st j), { st with stage := 4 })
  | _ =>
    if ∃ j ≠ st.me, read64 (parts j) ≠ echoOf K st j st.me then .error .Mac
    else if value.drop 64 ≠ tag.drop 64 then .error .Key
    else .ok (fun _ => none, { st with
      stage := 5, kept := some ⟨Function.update K.piece st.me 0, K.key⟩,
      got := fun _ j => some (.echo (read64 (parts j)) (read64 ((parts j).drop 64))) })
def importNext (st : State H) (x : Bytes) : Except Abort (Outbox field (kem H) × State H) :=
  openWith H (fun _ _ _ => []) importLength st x >>= importStep H own K st
/-- A Keygen of an import holds the dealing K and the state st. -/
structure HoldsImport (x : nunatak.keygen.Keygen) (st : State H) : Prop where
  place : x.job = .Import ∧ x.party.val = st.me ∧ x.step.val = st.stage ∧ st.stage ≤ 4
  seeds : bytes x.own.val = own ∧ bytes x.nonce.val = str32 st.fresh
  hello : ∀ j : Party, st.stage = 1 ∧ j = st.me ∨ st.stage = 2 →
    ∃ h ∈ st.heard₀ j, h.2.length = 2 - j.val ∧ bytes ((x.heard.val[0]!).val[j.val]!).val = helloBytes H h
  cts : st.stage = 2 → ∃ c ∈ st.heard₁ st.me, c.length = st.me.val ∧ bytes ((x.heard.val[1]!).val[st.me.val]!).val = ctsBytes H c
  secrets : st.stage = 2 → ∀ j < st.me,
    Is H own (st.shared (fun _ => none) j) fun k => bytes (x.keys.val[(third st.me j).val]!).val = str32 k
  unused : bytes (x.keys.val[st.me.val]!).val = List.replicate 32 0
  keys : 3 ≤ st.stage → bytes x.sid.val = str64 st.sid ∧ ∀ p : Party, bytes (x.keys.val[p.val]!).val = str32 (st.keys p)
  pieces : ∀ p ≠ st.me, IsPiece (x.pieces.val[p.val]!).val (K.piece p)
  key : bytes x.rho.val = rhoBytes K.rho ∧ bytes x.pk.val = (PK.of K.key.1 K.t).encode ∧ Below q x.t0.val (modq (low K.t))
  t : Below q x.t.val (if st.stage = 3 then
    tOf (expandA K.rho) (K.piece (st.me + 1)) + tOf (expandA K.rho) (K.piece (st.me + 2)) else K.t)
/-- **The calls of an import**, on all bytes but for identity keys of 2^30 bytes or more. import takes exactly the bytes of a dealing
with the digest for its number. -/
structure Imports [nunatak.Ext] : Prop where
  split : ∀ (sk : Slice U8) seed keys, (∀ p, (identityKeys keys p).length < 2 ^ 30) → nunatak.keygen.split sk seed keys ⦃ r =>
    Gives r (splitFor H (bytes sk.val) (bytes seed.val) (identityKeys keys)) fun y K => y.val.map (fun v => bytes v.val.val) = (List.finRange 3).map (K.handed H) ⦄
  start : ∀ party (dealt : Slice U8) mine clock, nunatak.keygen.Keygen.import party dealt mine clock ⦃ r =>
    match r with
    | .Err e => e = .Malformed ∧ ¬ ∃ (p : Party) (K : Dealing), party.val = p ∧ bytes dealt.val = K.handed H p
    | .Ok x => ∃ (p : Party) (K : Dealing), party.val = p ∧ bytes dealt.val = K.handed H p ∧
        HoldsImport H (bytes mine.val) K x (.init p (.refl _) (freshOf H (bytes mine.val) clock.val)) ⦄
  advance : ∀ own K x st incoming, HoldsImport H own K x st → nunatak.keygen.Keygen.advance x incoming ⦃ r =>
    Gives r (if st.stage = 4 then .error .Order else importNext H own K st (bytes incoming.val)) fun y z =>
      HoldsImport H own K y.1 z.2 ∧ bytes y.2.val = sealed H z.2 st.stage z.1 ⦄
  finish : ∀ own K x st incoming, HoldsImport H own K x st → nunatak.keygen.Keygen.finish x incoming ⦃ r =>
    Gives r (if st.stage = 4 then importNext H own K st (bytes incoming.val) else .error .Order) fun y z =>
      ∃ sh ∈ z.2.kept, IsShare H y z.2 sh ⦄
  length : ∀ r i j : Usize, nunatak.keygen.length .Import r i j ⦃ n => n.val = between importLength r.val i.val j.val ⦄
  outbound : ∀ r i : Usize, nunatak.keygen.outbound .Import r i ⦃ n => n.val = outbound importLength r.val i.val ⦄
  relay : ∀ (r : Usize) replies, nunatak.keygen.relay .Import r replies ⦃ y =>
    Gives y (relayWith importLength 4 r.val (replies.val.map fun v => bytes v.val)) fun a b => a.val.map (fun v => bytes v.val) = b ⦄
  seals : ∀ salt (s1 s2 : Slice U32), nunatak.keygen.seal salt s1 s2 ⦃ r =>
    match r with
    | .Err e => e = .Malformed ∧ ¬ ∃ piece, IsPair s1.val s2.val piece
    | .Ok y => ∃ piece, IsPair s1.val s2.val piece ∧ bytes y.val = H.digest (bytes salt.val) (hashBytes (.pieceHash piece)) ⦄
/-- **An honest import ends.** Three parties that took one dealing, whose pieces give t, finish with shares of it, if ML-KEM takes their keys and decapsulation
gives the encapsulated secret. -/
def ImportCompletes [nunatak.Ext] : Prop := ∀ (own : Party → Bytes) (x : Party → nunatak.keygen.Keygen) (K : Dealing)
  (fresh : Party → Str32), tOf (expandA K.rho) (∑ p, K.piece p) = K.t →
  (∀ p, HoldsImport H (own p) K (x p) (.init p (.refl _) (fresh p))) → KemAgrees H own →
  togetherTo .Import 3 4 (.ofFn x) (List.replicate 3 (alloc.vec.Vec.new U8)) ⦃ r => ∃ (y : Party → nunatak.keygen.Share)
    (pair : Party → Str32), r = some (.ofFn y) ∧ ∀ p, ∃ st, st.me = p ∧ (∀ j ≠ p, st.keys j = pair j) ∧
      IsShare H (y p) st ⟨Function.update K.piece p 0, K.key⟩ ⦄
/-- The dealing of split sums to the key, and its pieces give t. -/
def Splits : Prop := ∀ sk seed keys K, splitFor H sk seed keys = .ok K → let y := Fips204.skDecode Fips204.ml65 sk
  ∑ p, K.piece p = (modq (Fips204.toVec y.s1), modq (Fips204.toVec y.s2)) ∧ tOf (expandA K.rho) (∑ p, K.piece p) = K.t
/-- Another key or another list gives the owner's digest another input. No claim says that the digests then differ. -/
def OwnerNames : Prop := ∀ sk sk' keys keys', sk.length = sk'.length → (∀ p, (keys p).length < 2 ^ 30 ∧ (keys' p).length < 2 ^ 30) →
  ownerInput sk keys = ownerInput sk' keys' → sk = sk' ∧ keys = keys'
/-- **The import does what this file states.** -/
def Imported : Prop := Words64 → ∀ [nunatak.Ext] (H : Hashes), Runs H → Imports H ∧ ImportCompletes H ∧ Splits H ∧ OwnerNames

end Refine.Nunatak.Keygen
