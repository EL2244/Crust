import RimeCapped.Statement.Keygen.Setting
/-! # Key generation and recovery, as a party runs them

The steps are those of the inner game of Rime's proof. They are more generous to the adversary than the specification. A failed step shows the secret
values that its checks read, and round 3 shows the number of the kept draw with the samples of all key checks. In one point they are less generous.
Four checks fail only at a zero output of the hash and are not in the specification: an encrypted deal or a box that equals its content, and a zero opening
or pad of images. No term pays for them, and no claim joins this game to one without them.

At its last step a party finds the number of its draw again by the same search, which gives the value of round 3. -/
noncomputable section
namespace RimeCapped.Keygen
open Classical Finset Function Common
variable {G : Setting} {T : Signer G}

/-! ## Pieces -/
/-- What a search for a piece shows: the number of the kept draw, and the samples of all its checks. -/
abbrev Tried (G : Setting) := Fin 64 × List G.Samples
/-- The search over the numbers of the first list. The second list holds the samples so far. A draw that fails ends the search. -/
def pieceTries (key : Key) (sid : Dig) (C : PieceSet G) : List (Fin 64) → List G.Samples → Y T (Tried G × Pair)
  | [], _ => failure
  | r :: l, seen => do
    let E ← need (G.draw (G.W.prf.use key (.piece (← H (.piece sid C r)))))
    let x := G.samples (G.W.prf.use key (.check (← H (.check sid C r))))
    if G.check E x then pure ((r, seen ++ [x]), E) else pieceTries key sid C l (seen ++ [x])
/-- Step 12: the piece of U from its seed and the run's label sid, at the first of 64 draws that passes the key check. -/
def piece (seed : Key) (sid : Dig) (C : PieceSet G) : Y T (Tried G × Pair) := do
  pieceTries (← H (.pieceKey seed sid C)) sid C (List.finRange 64) []
/-- The draw that the byte b names, with no key check. -/
def pieceAt (seed : Key) (sid : Dig) (C : PieceSet G) (b : Fin 256) : Y T Pair := do
  let r ← need (if h : b.val < 64 then some ⟨b, h⟩ else none); let key ← H (.pieceKey seed sid C)
  need (G.draw (G.W.prf.use key (.piece (← H (.piece sid C r)))))

/-! ## Load, Check and Recover -/
/-- A key identifier: the first 64 bytes of F under the key, with the purpose ID and the pair's number. -/
def keyId (K : Key) (sid : Dig) (i j : Party G) : Y T Dig := do pure (G.W.prf.use K (.id (256 * pairNumber i j) (← H (.id sid))))
structure Held (G : Setting) extends Share G where (rootKey : Key) (pairKeys : Party G → Key)
/-- The number of 32-byte values in a party's secret, and its length in bytes. -/
def secretLength (i : Party G) : ℕ := 1 + (if G.pairs then G.n - 1 else 0) + (held i).length
def secretSize (i : Party G) : ℕ := 32 * secretLength i + (held i).length
/-- Step 20: the root value and the pair keys, the seeds of the held pieces, and the numbers of their draws in one byte each. -/
def packed (k : List Key) (xs : List (Key × Fin 64)) : Bytes := flat (k ++ xs.map (·.1)) ++ xs.map fun x => x.2.castLE (by decide)
/-- Load, with the check (V8). The identifiers of the party's root key and pair keys match the public values, and each held piece has the listed image at
the draw that the secret names. No key check runs. -/
def load (P : Public G) (i : Party G) (secret : Bytes) : Y T (Held G) := do
  let (K, ks) ← H (.rootKey ((keys secret).getD 0 0)); let A ← expandA P.rho
  let k (j : Party G) := if G.pairs ∧ j ≠ i then (keys secret).getD (1 + (others i).idxOf j) 0 else 0
  let seed (C : PieceSet G) := (keys secret).getD (1 + (if G.pairs then G.n - 1 else 0) + (held i).idxOf C) 0
  test ((← keyId K P.sid i i) = (P.ids i).1 ∧ (¬ G.pairs → (P.ids i).2.2 = some (G.W.identity.gen ks).1))
  if G.pairs then all (others i) fun j => do
    test ((P.ids (min i j)).2.1[(above (min i j)).idxOf (max i j)]? = some (← keyId (k j) P.sid i j))
  let E ← (held i).mapM fun C => pieceAt (seed C) P.sid C (secret.getD (32 * secretLength i + (held i).idxOf C) 0)
  let E (C : PieceSet G) : Pair := E[(held i).idxOf C]?.getD 0
  test (∀ C ∈ held i, G.image A (E C) = P.img C)
  pure ⟨⟨i, ks, E⟩, K, k⟩
def Listed (i : Party G) (ids : List Dig) (vs : Option G.W.identity.VK) : Prop :=
  ids.length = (if G.pairs then (above i).length else 0) ∧ (vs.isSome ↔ ¬ G.pairs)
/-- Check (V10): the recovery data have the right lengths, and each party's certification verifies under its identity key on the group's identifier. -/
def check (p : Description G) (r : RecoveryData G) : Y T (Group G) := do
  test (∀ j, Listed j (r.publicValues.ids j).2.1 (r.publicValues.ids j).2.2 ∧ (r.certifications j).1.1.length = secretSize j)
  let gid ← H (.group (← H (.description p)) r.view (← H (.publicValues r.publicValues)))
  all (parties G) fun j => do
    test (G.W.identity.verify (p.keys j) (context "certify") (← H (.certify gid (number j) (r.certifications j).1)).bytes (r.certifications j).2)
  pure ⟨gid, r.publicValues.rho, ← expandA r.publicValues.rho, r.publicValues.img, fun j => (r.publicValues.ids j).2.2⟩
/-- Opens a party's box: it takes off the pad, and returns the secret only if the MAC on it matches. -/
def unbox (seed : Key) (gid : Dig) (i : ℕ) (b : Box) : Y T Bytes := do
  let secret := xorBytes b.1 (← H (.box seed b.2)).bytes
  test ((← H (.mac seed gid i secret)) = b.2); pure secret
/-- Recover: Check, then the party's own box, then Load. -/
def recover (p : Description G) (seed : Key) (i : Party G) (r : RecoveryData G) : Y T (Group G × Held G) := do
  let g ← check p r; pure (g, ← load r.publicValues i (← unbox seed g.gid (number i) (r.certifications i).1))
/-- What a failed Recover shows: the content of the box, if it opens. -/
def unboxed (p : Description G) (seed : Key) (i : Party G) (r : RecoveryData G) : Y T Bytes := do
  unbox seed (← check p r).gid (number i) (r.certifications i).1

/-! ## The rounds -/
def identitySign (seed : Key) (c : String) (m : Dig) (rnd : Key) : Y T G.W.identity.Sig := do
  let k := G.W.identity.gen (← H (.identity seed)); let s ← need (G.W.identity.sign k.2 (context c) m.bytes rnd)
  test (G.W.identity.verify k.1 (context c) m.bytes s); pure s
def dealSeeds (rs : Dig) (i j : Party G) : Y T (List Key) := (sent i j).mapM fun C => H (.dealDraw rs (.seed C))
/-- The view after a round: the hash of the view before it, the round's number, and the digests of all entries. -/
def view (V : Dig) (k : ℕ) (es : Party G → Entry G) : Y T Dig := do
  H (.view V k (← (parties G).mapM fun j => H (.entry (es j))) [])
def hide (x : List Key) (pad : Fin G.width → Key) : List Key := List.zipWith xor x (List.ofFn pad)
/-- The state of a run between two rounds. -/
inductive Run (G : Setting)
  | one (sigma rs : Dig) (mine : FirstEntry)
  | two (sigma rs V₁ : Dig) (e₁ : Party G → FirstEntry) (mine : SecondEntry G × G.W.identity.Sig)
  | three (sigma rs V₁ V₂ : Dig) (e₁ : Party G → FirstEntry) (rho : Key) (sid : Dig) (p : Party G → Dig) (mine : ThirdEntry G)
  | four (sigma rs V₂ V₃ : Dig) (rho : Key) (sid : Dig) (e₃ : Party G → ThirdEntry G) (p : Party G → Dig)
      (got : Party G → List Key) (mine : Option Seed)
inductive Reply (G : Setting)
  | one (e : Party G → FirstEntry) | two (e : Party G → SecondEntry G × G.W.identity.Sig)
  | three (e : Party G → ThirdEntry G) (parcel : Party G → Parcel G) | four (e : Party G → Option Seed)
inductive Message (G : Setting)
  | one (e : FirstEntry) | two (e : SecondEntry G × G.W.identity.Sig) | three (e : ThirdEntry G) (parcels : List (Parcel G)) (tries : List (Tried G))
  | four (si : Option Seed) | certification (V : Dig) (pub : Public G) (s : Box × G.W.identity.Sig)
  | failed (keys : List Key) (si : Seed) (p : List Dig)
variable (p : Description G) (seed : Key) (i : Party G)
/-- Round 1, on 32 fresh bytes. -/
def start : Y T (Message G × Run G) := do
  let pid ← H (.description p); let sigma ← H (.run seed pid (← OptionT.lift (sample (unif Key))))
  let rs ← H (.draw sigma pid .role)
  let e : FirstEntry := ⟨← H (.draw sigma pid .nonce), ← H (.coin pid i (← H (.dealDraw rs .coin))),
    ← (above i).mapM fun j => do H (.dealDigest pid i j (← dealSeeds rs i j))⟩
  pure (.one e, .one sigma rs e)
def FirstEntry.deal (e : FirstEntry) (j k : Party G) : Option Dig := e.deals[(above j).idxOf k]?
/-- Rounds 2 to 4 and the certification. -/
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
      test (y = [] ∨ x ≠ y); pure ((ct, x), ← H (.tag s x), ← H (.give s))
    let (K, ks) ← H (.rootKey (← H (.dealDraw rs .root)))
    let ids ← if G.pairs then ((above i).zip out).mapM fun (j, o) => do keyId (← H (.pairKey o.2.2)) sid i j else pure []
    let E ← (dealtBy i).mapM fun C => do piece (← H (.dealDraw rs (.seed C))) sid C
    let img ← if dealtBy i = [] then pure none else do
      let si ← H (.dealDraw rs (.opening V₂)); let (di, pad) ← H (.image V₂ i si)
      test (si ≠ 0 ∧ ∀ k, pad k ≠ 0); pure (some (di, List.zipWith Wide.xor (E.map fun x => Wide.of (G.image A x.2)) (List.ofFn pad)))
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
      pure (hide (parcel j).2 (← H (.pad s)), ← H (.give s))
    test (∀ j, Listed j (e j).pairIds (e j).sessionKey ∧ (e j).images.map (·.2.length) = if dealtBy j = [] then none else some (dealtBy j).length)
    all ((below i).zip got) fun (j, x) => do test ((e₁ j).deal j i = some (← H (.dealDigest pid j i x.1)))
    let V₃ ← view V₂ 3 fun j => .three (e j)
    let si ← if dealtBy i = [] then pure none else some <$> H (.dealDraw rs (.opening V₂))
    pure (.four si, some (.four sigma rs V₂ V₃ rho sid e (fun j => (got[j.val]?.map (·.2)).getD (mine₀ j))
      (fun j => (got[j.val]?.map (·.1)).getD []) si))
  | .four sigma rs V₂ V₃ rho sid e₃ s got mine, .four e => do
    test (e i = mine ∧ ∀ j, (e j).isSome ↔ dealtBy j ≠ [])
    let pads ← (parties G).mapM fun j => (e j).elim (pure []) fun si => do
      let (di, pad) ← H (.image V₂ j si); test ((e₃ j).images.map (·.1) = some di); pure (List.ofFn pad)
    let im (C : PieceSet G) : Option (Vec 6 Fq) := do
      let j ← dealer C; let k := (dealtBy j).idxOf C
      Wide.read (Wide.xor (← (← (e₃ j).images).2[k]?) (← (← pads[j.val]?)[k]?))
    test (∀ C, (im C).isSome)
    let P : Public G := ⟨rho, sid, fun j => ((e₃ j).rootId, (e₃ j).pairIds, (e₃ j).sessionKey), fun C => (im C).getD 0⟩
    let V₄ ← view V₃ 4 fun j => .four (e j)
    let gid ← H (.group (← H (.description p)) V₄ (← H (.publicValues P)))
    let k ← if G.pairs then (others i).mapM fun j => H (.pairKey (s j)) else pure []
    let held ← (held i).mapM fun C => do
      let x ← match dealer C with
        | some j => if j = i then H (.dealDraw rs (.seed C)) else pure ((got j).getD ((sent j i).idxOf C) 0)
        | none => failure
      pure (x, (← piece x sid C).1.1)
    let secret := packed ((← H (.dealDraw rs .root)) :: k) held
    let mac ← H (.mac seed gid (number i) secret); let b : Box := (xorBytes secret (← H (.box seed mac)).bytes, mac)
    discard (load P i (← unbox seed gid (number i) b)); test (b.1 ≠ secret)
    pure (.certification V₄ P (b, ← identitySign seed "certify" (← H (.certify gid (number i) b)) (← H (.draw sigma V₄ .sig))), none)
  | _, _ => failure
/-- What a failed step shows. -/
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
end RimeCapped.Keygen
