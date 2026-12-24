import Rime.Model.Protocol
/-! # Bound sessions: key generation with locked openings, recovery and the inner game

The inner game of Rime.Model.Protocol, with the locks of round 4. The lock of a pair i < l is the hash of the pair's
value and of view 3. A dealer sends its opening xor the locks of its pairs with the parties above it, and each party
lists the locks of its pairs with the dealers below it. Certification reads each opening through the listed locks. A
dealer with no party above it sends its opening bare. No run is copied, so the claims do not show what the locks are
for. -/
open Common Common.Hop
namespace Rime.BoundSessions.Wide
export Rime.Wide (of read xor)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions
open Classical Finset Function Shared.Games Common

variable {G : Setting} {α : Type}

inductive Entry (G : Setting) | one (e : FirstEntry) | two (e : SecondEntry G) | three (e : ThirdEntry G) | four (e : List Seed)
def cutAt (x : Bytes) (a m : ℕ) : B m := fun i => x.getD (a + i) 0
/-- An entry of round 4 as the point of its bytes. With at most five parties, two strings have the bytes of an entry of
round 1, and four strings those of an entry of round 3, so each is hashed as that entry. -/
def Entry.ofFour (l : List Seed) : Entry G := let x := l.flatMap B.bytes
  if l.length = 2 then .one ⟨cutAt x 0 32, cutAt x 32 64, []⟩
  else if l.length = 4 ∧ G.pairs then .three ⟨[cutAt x 0 64], cutAt x 64 64, [cutAt x 128 64], none, none⟩ else .four l
/-- The parties below i that deal a piece. -/
def dealers (i : Party G) : List (Party G) := (below i).filter (dealtBy · ≠ [])
/-- The string x xor the locks in l. -/
def unlock (x : Seed) (l : List Seed) : Seed := l.foldr (fun k s => xor s k) x
/-- The number of strings of 48 bytes in the entry of party i in round 4. -/
def fourLength (i : Party G) : ℕ := (if dealtBy i = [] then 0 else 1) + (dealers i).length
/-- The opening of a dealer m, read through the locks that the parties above it list. -/
def openingOf (e : Party G → List Seed) (m : Party G) : Option Seed := if dealtBy m = [] then none else
  some (unlock ((e m).headD 0) ((above m).map fun l => (e l).getD ((if dealtBy l = [] then 0 else 1) + (dealers l).idxOf m) 0))
/-- The inputs of the hash H, one constructor for each tag of key generation in the specification, the tag of locks among
them, with the fields that the tag frames. One more, other, holds a byte string in place of a description. The answer at an input has the bytes that the
specification reads there, but the answers at pad and box are longer. -/
inductive Point (G : Setting)
  | identity (seed : Key) | description (p : Description G) | other (x : Bytes) | run (seed : Key) (V : Dig) (r : Key)
  | draw (sigma V : Dig) (x : DrawName G) | entry (e : Entry G) | round (V : Dig) (k j : ℕ) (e : Dig)
  | view (V : Dig) (k : ℕ) (es : List Dig) (common : Bytes) | pair (key : Key) (V : Dig) (i j : ℕ) (ct : G.W.kem.CT)
  | pad (p : Dig) | tag (p : Dig) (x : List Key) | give (p : Dig) | group (pid V pub : Dig) | publicValues (P : Public G)
  | mac (seed : Key) (gid : Dig) (i : ℕ) (secret : Bytes) | box (seed : Key) (mac : Dig) | certify (gid : Dig) (j : ℕ) (b : Box)
  | id (sid : Dig) | piece (sid : Dig) (C : PieceSet G) (r : Fin 64) | pieceKey (seed : Key) (sid : Dig) (C : PieceSet G)
  | dealDraw (rs : Dig) (x : Deal G) | rootKey (root : Key) | coin (pid : Dig) (i : Party G) (c : Key)
  | dealDigest (pid : Dig) (i j : Party G) (payload : List Key) | rho (V : Dig) (coins : Party G → Key) | pairKey (p : Dig)
  | image (V : Dig) (i : Party G) (si : Seed) | lock (p V : Dig)
abbrev Point.Ans : Point G → Type
  | identity _ | pieceKey .. | pairKey _ => Key
  | draw _ _ x => x.Ans
  | dealDraw _ x => x.Ans
  | pad _ => Fin G.width → Key
  | box .. => B (32 * G.width)
  | rootKey _ => Key × Key
  | rho .. => Key × Dig
  | lock .. => Seed
  | image _ i _ => Dig × (Fin (dealtBy i).length → Wide)
  | description _ | other _ | run .. | entry _ | round .. | view .. | pair .. | tag .. | give _ | group .. | publicValues _ | mac ..
  | certify .. | id _ | piece .. | coin .. | dealDigest .. => Dig
def Point.law : (x : Point G) → PMF x.Ans
  | draw _ _ x => x.law
  | dealDraw _ x => x.law
  | identity _ | pieceKey .. | pairKey _ | pad _ | box .. | rootKey _ | rho .. | image .. | description _ | other _ | run ..
  | entry _ | round .. | view .. | pair .. | tag .. | give _ | group .. | publicValues _ | mac .. | certify .. | id _ | piece ..
  | coin .. | dealDigest .. | lock .. => unif _

variable {T : Signer G}

inductive Ora (T : Signer G) | h (x : Point G) | a (rho : Key) | s (x : T.P) | f (y : Bytes)
abbrev Ora.Ans : Ora T → Type | h x => x.Ans | a _ => Mat | s x => T.A x | f _ => Out
def Ora.law : (z : Ora T) → PMF z.Ans | h x => x.law | a _ => unif _ | s x => T.law x | f _ => unif _
abbrev X (T : Signer G) := Prog (Ora T) Ora.Ans
abbrev Y (T : Signer G) := OptionT (X T)
def H (x : Point G) : Y T x.Ans := OptionT.lift (call (Ora.h x))
def expandA (rho : Key) : Y T Mat := OptionT.lift (call (Ora.a rho))
def test (p : Prop) : Y T Unit := if p then pure () else failure
def need (o : Option α) : Y T α := OptionT.mk (pure o)
def all {ι : Type} (l : List ι) (f : ι → Y T Unit) : Y T Unit := l.forM f

def pieceTries (key : Key) (sid : Dig) (C : PieceSet G) : List (Fin 64) → Y T (Fin 64 × Pair)
  | [] => failure
  | r :: l => do
    let E ← need (G.dist.draw (G.W.prf.use key (.piece (← H (.piece sid C r)))))
    if G.t < G.n ∨ G.redraw (scaled E) then pure (r, E) else pieceTries key sid C l
/-- Piece of the specification: the draw of the piece of U from its seed and the run's label sid. At n = t a Gaussian
piece is drawn again, up to 64 draws in all, until it passes the key check. -/
def piece (seed : Key) (sid : Dig) (C : PieceSet G) : Y T (Fin 64 × Pair) := do
  pieceTries (← H (.pieceKey seed sid C)) sid C (List.finRange 64)
/-- A key identifier of the specification: the first 64 bytes of F under the key, with the purpose ID and the pair's
number. -/
def keyId (K : Key) (sid : Dig) (i j : Party G) : Y T Dig := do pure (G.W.prf.use K (.id (256 * pairNumber i j) (← H (.id sid))))
structure Held (G : Setting) extends Share G where (rootKey : Key) (pairKeys : Party G → Key)
/-- Load of the specification: checks (V8) and (V9). The identifiers of the party's root key and pair keys match the
public values, each held piece drawn from its seed has the listed image, and the key check passes on the party's share
in every signer set that holds it. -/
def load (P : Public G) (i : Party G) (secret : List Key) : Y T (Held G) := do
  let (K, ks) ← H (.rootKey (secret.getD 0 0)); let A ← expandA P.rho
  let k (j : Party G) := if G.pairs ∧ j ≠ i then secret.getD (1 + (others i).idxOf j) 0 else 0
  let seed (C : PieceSet G) := secret.getD (1 + (if G.pairs then G.n - 1 else 0) + (held i).idxOf C) 0
  test ((← keyId K P.sid i i) = (P.ids i).1 ∧ (¬ G.pairs → (P.ids i).2.2 = some (G.W.identity.gen ks).1))
  if G.pairs then all (others i) fun j => do
    test ((P.ids (min i j)).2.1[(above (min i j)).idxOf (max i j)]? = some (← keyId (k j) P.sid i j))
  let E ← (held i).mapM fun C => piece (seed C) P.sid C
  let E (C : PieceSet G) : Pair := (E[(held i).idxOf C]?.map (·.2)).getD 0
  test (∀ C ∈ held i, Common.image A (E C) = P.img C)
  test (∀ S : SignerSet G, i ∈ S.1 → G.check i S.1 (shareOf E i S))
  pure ⟨⟨i, ks, E⟩, K, k⟩
/-- Check of the specification (V10): the recovery data have the right lengths, and each party's certification verifies
under its identity key on the group identifier. It gives the group. -/
def check (p : Description G) (r : RecoveryData G) : Y T (Group G) := do
  test (∀ j, Listed j (r.publicValues.ids j).2.1 (r.publicValues.ids j).2.2 ∧ (r.certifications j).1.1.length = 32 * secretLength j)
  let gid ← H (.group (← H (.description p)) r.view (← H (.publicValues r.publicValues)))
  all (parties G) fun j => do
    test (G.W.identity.verify (p.keys j) (context "certify") (← H (.certify gid (number j) (r.certifications j).1)).bytes (r.certifications j).2)
  pure ⟨gid, r.publicValues.rho, ← expandA r.publicValues.rho, r.publicValues.img, fun j => (r.publicValues.ids j).2.2⟩
/-- Opens a party's box: it takes off the pad, and returns the secret only if the MAC on it matches. -/
def unbox (seed : Key) (gid : Dig) (i : ℕ) (b : Box) : Y T Bytes := do
  let secret := xorBytes b.1 (← H (.box seed b.2)).bytes
  test ((← H (.mac seed gid i secret)) = b.2); pure secret
/-- Recover of the specification: Check, then the party's own box, then Load. -/
def recover (p : Description G) (seed : Key) (i : Party G) (r : RecoveryData G) : Y T (Group G × Held G) := do
  let g ← check p r; pure (g, ← load r.publicValues i (keys (← unbox seed g.gid (number i) (r.certifications i).1)))
def unboxed (p : Description G) (seed : Key) (i : Party G) (r : RecoveryData G) : Y T Bytes := do
  unbox seed (← check p r).gid (number i) (r.certifications i).1

def identitySign (seed : Key) (c : String) (m : Dig) (rnd : Key) : Y T G.W.identity.Sig := do
  let k := G.W.identity.gen (← H (.identity seed)); let s ← need (G.W.identity.sign k.2 (context c) m.bytes rnd)
  test (G.W.identity.verify k.1 (context c) m.bytes s); pure s
def dealSeeds (rs : Dig) (i j : Party G) : Y T (List Key) := (sent i j).mapM fun C => H (.dealDraw rs (.seed C))
/-- The view after a round: the hash of the view before it, the round's number, and the digests of all entries. -/
def view (V : Dig) (k : ℕ) (es : Party G → Entry G) : Y T Dig := do
  H (.view V k (← (parties G).mapM fun j => H (.entry (es j))) [])
/-- The state of a run of key generation between two rounds. -/
inductive Run (G : Setting)
  | one (sigma rs : Dig) (mine : FirstEntry)
  | two (sigma rs V₁ : Dig) (e₁ : Party G → FirstEntry) (mine : SecondEntry G × G.W.identity.Sig)
  | three (sigma rs V₁ V₂ : Dig) (e₁ : Party G → FirstEntry) (rho : Key) (sid : Dig) (p : Party G → Dig × Dig) (mine : ThirdEntry G)
  | four (sigma rs V₂ V₃ : Dig) (rho : Key) (sid : Dig) (e₃ : Party G → ThirdEntry G) (p : Party G → Dig)
      (got : Party G → List Key) (mine : List Seed)
inductive Reply (G : Setting)
  | one (e : Party G → FirstEntry) | two (e : Party G → SecondEntry G × G.W.identity.Sig)
  | three (e : Party G → ThirdEntry G) (parcel : Party G → Parcel G) | four (e : Party G → List Seed)
inductive Message (G : Setting)
  | one (e : FirstEntry) | two (e : SecondEntry G × G.W.identity.Sig) | three (e : ThirdEntry G) (parcels : List (Parcel G)) (tries : List (Fin 64))
  | four (e : List Seed) | certification (V : Dig) (pub : Public G) (s : Box × G.W.identity.Sig)
  | failed (keys : List Key) (si : Seed) (p : List Dig)
variable (p : Description G) (seed : Key) (i : Party G)
/-- Round 1 of key generation in the inner game. -/
def start : Y T (Message G × Run G) := do
  let pid ← H (.description p); let sigma ← H (.run seed pid (← OptionT.lift (sample (unif Key))))
  let rs ← H (.draw sigma pid .role)
  let e : FirstEntry := ⟨← H (.draw sigma pid .nonce), ← H (.coin pid i (← H (.dealDraw rs .coin))),
    ← (above i).mapM fun j => do H (.dealDigest pid i j (← dealSeeds rs i j))⟩
  pure (.one e, .one sigma rs e)
/-- Rounds 2 to 4 and the certification in the inner game. -/
def Run.step : Run G → Reply G → Y T (Message G × Option (Run G))
  | .one sigma rs mine, .one e => do
    let pid ← H (.description p)
    test (e i = mine ∧ ∀ j, (e j).deals.length = (above j).length)
    all (parties G) fun j => all ((above j).filter (sent j · = [])) fun k => do
      test ((e j).deal j k = some (← H (.dealDigest pid j k [])))
    let V₁ ← view pid 1 fun j => .one (e j)
    let m : SecondEntry G := ⟨(G.W.kem.gen (← H (.draw sigma V₁ .kem))).1, ← H (.dealDraw rs .coin)⟩
    let s ← identitySign seed "round" (← H (.round V₁ 2 (number i) (← H (.entry (.two m))))) (← H (.draw sigma V₁ .sig))
    pure (.two (m, s), some (.two sigma rs V₁ e (m, s)))
  | .two sigma rs V₁ e₁ mine, .two e => do
    let pid ← H (.description p); test (e i = mine)
    all (others i) fun j => do test (G.W.identity.verify (p.keys j) (context "round")
      (← H (.round V₁ 2 (number j) (← H (.entry (.two (e j).1))))).bytes (e j).2)
    test (∀ j, G.W.kem.valid (e j).1.ek)
    all (parties G) fun j => do test ((← H (.coin pid j (e j).1.coin)) = (e₁ j).coin)
    let V₂ ← view V₁ 2 fun j => .two (e j).1
    let (rho, sid) ← H (.rho V₁ fun j => (e j).1.coin); let A ← expandA rho
    let out ← (above i).mapM fun j => do
      let (ct, key) := G.W.kem.enc (e j).1.ek (← H (.draw sigma V₂ (.m (number j) (e j).1.ek)))
      let s ← H (.pair key V₂ (number i) (number j) ct); let y ← dealSeeds rs i j; let x := hide y (← H (.pad s))
      test (y = [] ∨ x ≠ y); pure ((ct, x), ← H (.tag s x), ← H (.give s), s)
    let (K, ks) ← H (.rootKey (← H (.dealDraw rs .root)))
    let ids ← if G.pairs then ((above i).zip out).mapM fun (j, o) => do keyId (← H (.pairKey o.2.2.1)) sid i j else pure []
    let E ← (dealtBy i).mapM fun C => do piece (← H (.dealDraw rs (.seed C))) sid C
    let img ← if dealtBy i = [] then pure none else do
      let si ← H (.dealDraw rs (.opening V₂)); let (di, pad) ← H (.image V₂ i si)
      test (si ≠ 0 ∧ ∀ k, pad k ≠ 0); pure (some (di, List.zipWith Wide.xor (E.map fun x => Wide.of (Common.image A x.2)) (List.ofFn pad)))
    let m : ThirdEntry G := ⟨out.map (·.2.1), ← keyId K sid i i, ids, if G.pairs then none else some (G.W.identity.gen ks).1, img⟩
    pure (.three m (out.map (·.1)) (E.map (·.1)),
      some (.three sigma rs V₁ V₂ e₁ rho sid (fun j => (out[(above i).idxOf j]?.map (·.2.2)).getD 0) m))
  | .three sigma rs V₁ V₂ e₁ rho sid mine₀ mine, .three e parcel => do
    let pid ← H (.description p)
    test ((∀ j, (e j).tags.length = (above j).length) ∧ (∀ j ∈ below i, (parcel j).2.length = (sent j i).length) ∧ e i = mine)
    let dk := (G.W.kem.gen (← H (.draw sigma V₁ .kem))).2
    let got ← (below i).mapM fun j => do
      let s ← H (.pair (G.W.kem.dec dk (parcel j).1) V₂ (number j) (number i) (parcel j).1)
      test ((e j).tags[(above j).idxOf i]? = some (← H (.tag s (parcel j).2)))
      pure (hide (parcel j).2 (← H (.pad s)), ← H (.give s), s)
    test (∀ j, Listed j (e j).pairIds (e j).sessionKey ∧ (e j).images.map (·.2.length) = if dealtBy j = [] then none else some (dealtBy j).length)
    all ((below i).zip got) fun (j, x) => do test ((e₁ j).deal j i = some (← H (.dealDigest pid j i x.1)))
    let V₃ ← view V₂ 3 fun j => .three (e j)
    let ps (j : Party G) : Dig × Dig := (got[j.val]?.map (·.2)).getD (mine₀ j)
    let top ← if dealtBy i = [] then pure [] else do
      let si ← H (.dealDraw rs (.opening V₂)); pure [unlock si (← (above i).mapM fun j => H (.lock (ps j).2 V₃))]
    let low ← (dealers i).mapM fun j => H (.lock (ps j).2 V₃)
    pure (.four (top ++ low), some (.four sigma rs V₂ V₃ rho sid e (fun j => (ps j).1)
      (fun j => (got[j.val]?.map (·.1)).getD []) (top ++ low)))
  | .four sigma rs V₂ V₃ rho sid e₃ s got mine, .four e => do
    test (e i = mine ∧ ∀ j, (e j).length = fourLength j)
    let pads ← (parties G).mapM fun j => (openingOf e j).elim (pure []) fun si => do
      let (di, pad) ← H (.image V₂ j si); test ((e₃ j).images.map (·.1) = some di); pure (List.ofFn pad)
    let im (C : PieceSet G) : Option (Vec 6 Fq) := do
      let j ← dealer C; let k := (dealtBy j).idxOf C
      Wide.read (Wide.xor (← (← (e₃ j).images).2[k]?) (← (← pads[j.val]?)[k]?))
    test (∀ C, (im C).isSome)
    let P : Public G := ⟨rho, sid, fun j => ((e₃ j).rootId, (e₃ j).pairIds, (e₃ j).sessionKey), fun C => (im C).getD 0⟩
    let V₄ ← view V₃ 4 fun j => .ofFour (e j)
    let gid ← H (.group (← H (.description p)) V₄ (← H (.publicValues P)))
    let k ← if G.pairs then (others i).mapM fun j => H (.pairKey (s j)) else pure []
    let held ← (held i).mapM fun C => match dealer C with
      | some j => if j = i then H (.dealDraw rs (.seed C)) else pure ((got j).getD ((sent j i).idxOf C) 0)
      | none => failure
    let secret := flat ((← H (.dealDraw rs .root)) :: k ++ held)
    let mac ← H (.mac seed gid (number i) secret); let b : Box := (xorBytes secret (← H (.box seed mac)).bytes, mac)
    discard (load P i (keys (← unbox seed gid (number i) b))); test (b.1 ≠ secret)
    pure (.certification V₄ P (b, ← identitySign seed "certify" (← H (.certify gid (number i) b)) (← H (.draw sigma V₄ .sig))), none)
  | _, _ => failure
def Run.spill : Run G → Reply G → Y T (Message G)
  | .two sigma rs V₁ .., .two e => do
    let V₂ ← view V₁ 2 fun j => .two (e j).1
    let m ← (above i).mapM fun j => H (.draw sigma V₂ (.m (number j) (e j).1.ek))
    let x ← (dealtBy i).mapM fun C => H (.dealDraw rs (.seed C))
    pure (.failed ((← H (.dealDraw rs .root)) :: m ++ x) (← H (.dealDraw rs (.opening V₂))) [])
  | .three sigma _ V₁ .., .three _ parcel => do
    let dk := (G.W.kem.gen (← H (.draw sigma V₁ .kem))).2
    pure (.failed ((below i).map fun j => G.W.kem.dec dk (parcel j).1) 0 [])
  | .four _ rs _ _ _ _ _ s got _, .four _ => do
    let x ← (dealtBy i).mapM fun C => H (.dealDraw rs (.seed C))
    pure (.failed ((← H (.dealDraw rs .root)) :: x ++ (below i).flatMap got) 0 ((parties G).map s))
  | _, _ => pure (.failed [] 0 [])

abbrev Root (G : Setting) := Description G ⊕ Bytes
def Root.value : Root G → Y T Dig | .inl p => H (.description p) | .inr x => H (.other x)
inductive Trail (G : Setting) | root (z : Root G) | near (z : Root G) (s : Step) | far (V : Dig) (s s' : Step)
def Trail.value : Trail G → Y T Dig
  | root z => z.value
  | near z s => do H (.view (← z.value) s.1 s.2.1 s.2.2)
  | far V s s' => do H (.view (← H (.view V s.1 s.2.1 s.2.2)) s'.1 s'.2.1 s'.2.2)
inductive Away (G : Setting)
  | run (z : Root G) (r : Key) | round (V : Trail G) (k j : ℕ) (e : Dig) (rnd : Key)
  | certify (z : Root G) (V pub : Dig) (j : ℕ) (secret tail : Bytes) (rnd : Key)
  | reopen (z : Root G) (V pub : Dig) (j : ℕ) (b : Box) (s : G.W.identity.Sig) | ack (gid : Dig) (rnd : Key)
abbrev Away.Reply : Away G → Type
  | run .. => Dig | round .. | ack .. => G.W.identity.Sig | certify .. => Dig × B (32 * G.width) × G.W.identity.Sig
  | reopen .. => B (32 * G.width)
def Away.root : Away G → Option (Root G)
  | run z _ | certify z .. | reopen z .. | round (.root z) .. | round (.near z _) .. => some z
  | round (.far ..) .. | ack .. => none
def Away.answer (seed : Key) : (x : Away G) → Y T x.Reply
  | run z r => do H (.run seed (← z.value) r)
  | round V k j e rnd => do identitySign seed "round" (← H (.round (← V.value) k j e)) rnd
  | certify z V pub j secret tail rnd => do
    let gid ← H (.group (← z.value) V pub); let mac ← H (.mac seed gid j secret); let pad ← H (.box seed mac)
    pure (mac, pad, ← identitySign seed "certify" (← H (.certify gid j (xorBytes secret pad.bytes ++ tail, mac))) rnd)
  | reopen z V pub j b s => do
    let gid ← H (.group (← z.value) V pub)
    test (G.W.identity.verify (G.W.identity.gen (← H (.identity seed))).1 (context "certify") (← H (.certify gid j b)).bytes s)
    H (.box seed b.2)
  | ack gid rnd => identitySign seed "ack" gid rnd

inductive Call (T : Signer G)
  | ora (z : Ora T) | name (p : Description G) | start (i : Party G) | step (m : ℕ) (r : Reply G) | recover (i : Party G) (r : RecoveryData G)
  | request (s link : ℕ) (x : T.Req) | away (i : Party G) (x : Away G)
abbrev Call.Reply : Call T → Type
  | ora z => z.Ans | name _ => Unit | start _ | step .. => Option (Message G) | recover .. => Bool × Bytes
  | request _ _ x => Option (T.Rep x) | away _ x => Option x.Reply
def Call.isOra : Call T → Bool | ora _ => true | _ => false
structure State (T : Signer G) where
  (seed : Party G → Key) (vk : Party G → Option G.W.identity.VK) (description : Option (Description G)) (away : List (Description G))
  (runs : List (Party G × Option (Run G))) (signers : List (Group G × Held G)) (links : ℕ × ℕ → T.Link)
  (log : List (Dig × Party G × Note G))
def Held.answer (a : Held G) : (x : Ask G T.P) → X T (x.Reply T.A)
  | .h x => call (Ora.s x) | .f y => call (Ora.f y) | .own u => pure (G.W.prf.use a.rootKey u) | .pair j u => pure (G.W.prf.use (a.pairKeys j) u)
def answer : (x : Call T) → State T → X T (x.Reply × State T)
  | .ora z, s => (·, s) <$> call z
  | .name p, s => pure ((), if s.description = none ∧ p ∉ s.away ∧ Injective p.keys ∧ ∀ i, Honest i → s.vk i = some (p.keys i)
      then { s with description := p } else s)
  | .start i, s => match s.description with
    | some p => if Honest i ∧ s.runs.length < G.W.qRun ∧ (i = G.W.h → s.runs.countP (·.1 = i) < G.W.qG) then
        (fun r => (r.map (·.1), { s with runs := s.runs ++ [(i, r.map (·.2))] })) <$> (start p (s.seed i) i).run
      else pure (none, s)
    | none => pure (none, s)
  | .step m r, s => match s.description, s.runs[m]? with
    | some p, some (i, some a) =>
      (a.step p (s.seed i) i r).run >>= fun o => (·, { s with runs := s.runs.set m (i, o.bind (·.2)) }) <$>
        o.elim (a.spill i r).run fun x => pure (some x.1)
    | _, _ => pure (none, s)
  | .recover i r, s => match s.description with
    | some p => if Honest i then
        (recover p (s.seed i) i r).run >>= fun o => (fun b => ((o.isSome, b.getD []), { s with signers := s.signers ++ o.toList })) <$>
          o.elim (unboxed p (s.seed i) i r).run fun _ => pure none
      else pure ((false, []), s)
    | none => pure ((false, []), s)
  | .request n l x, s => match s.signers[n]? with
    | some (g, a) => (fun r => (r.1, { s with links := update s.links (n, l) r.2.1, log := r.2.2.map (g.gid, a.i, ·) ++ s.log }))
        <$> (T.step g a.toShare (room s.log g.gid) x (s.links (n, l))).via a.answer
    | none => pure (none, s)
  | .away i x, s => if Honest i ∧ ∀ p ∈ s.description, x.root ≠ some (.inl p) then
      (·, { s with away := (x.root.bind Sum.getLeft?).toList ++ s.away }) <$> (x.answer (s.seed i)).run
    else pure (none, s)
/-- The inner game of the proof. The header of Rime.Model.Protocol says where it gives the adversary more than the forgery game,
and where less. -/
def game (T : Signer G) (c : Win) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) where
  σ := State T
  Z := Ora T
  V := Ora.Ans
  ν := Ora.law
  first _ := lower do
    let seed ← sample (unif (Party G → Key))
    let xi ← each G.n fun i => if Honest i then (H (T := T) (.identity (seed i))).run else pure none
    let vk := fun i => (xi i).map fun x => (G.W.identity.gen x).1
    pure (vk, ⟨seed, vk, none, [], [], [], fun _ => T.empty, []⟩)
  host x s := lower (answer x s)
  last f s := lower <| s.description.elim (pure false) fun p => do
    (← (check p f.recoveryData).run).elim (pure false) fun g =>
      verdict T c (fun y => call (Ora.f y)) g.pk (under s.log g.gid) f.ctx f.msg f.first f.second
abbrev Attacker (T : Signer G) := (Party G → Option G.W.identity.VK) → Prog (Call T) Call.Reply (Forgery G)
end Rime.BoundSessions
