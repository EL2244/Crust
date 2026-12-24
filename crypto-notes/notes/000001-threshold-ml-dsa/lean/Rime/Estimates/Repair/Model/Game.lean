import Rime.Estimates.Repair.Proof.Recorded.Spec
/-! # Suites 7 and 11: the game with the specification's checks

The game of Model.Protocol less six checks that the specification does not run. Five fail only at a zero output of the
hash: the pad of a private message, the opening and the pads of images, the stream of a box (at certification and at
Restore), and the pad of a helper's message. The sixth is a signer's check of its own signature, which is free under
the premise that a returned signature verifies (Fit). No theorem here takes ML-DSA-87 as code for the identity scheme,
so this stays a premise. The game is still an inner game: it keeps the ten caps, the secret values shown at a failed
step, the work of honest seeds elsewhere, the premise on helpers and one session for each link. Model.Forgery has the
forgery game above it. -/
open Common Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Plain
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G}
/-- A signature under the identity key, with no check. -/
def sign (seed : Key) (c : String) (m : Dig) (rnd : Key) : Y T G.W.identity.Sig := do
  need (G.W.identity.sign (G.W.identity.gen (← H (.identity seed))).2 (context c) m.bytes rnd)
variable (p : Description G) (seed : Key) (i : Party G)
/-- A run on a reply, with no check on zero outputs. -/
def step : Run G → Reply G → Y T (Message G × Option (Run G))
  | .one sigma rs mine, .one e => do
    let pid ← H (.description p)
    test (e i = mine ∧ ∀ j, (e j).deals.length = (above j).length)
    all (parties G) fun j => all ((above j).filter (sent j · = [])) fun k => do
      test ((e j).deal j k = some (← H (.dealDigest pid j k [])))
    let V₁ ← view pid 1 fun j => .one (e j)
    let m : SecondEntry G := ⟨(G.W.kem.gen (← H (.draw sigma V₁ .kem))).1, ← H (.dealDraw rs .coin)⟩
    let s ← sign seed "round" (← H (.round V₁ 2 (number i) (← H (.entry (.two m))))) (← H (.draw sigma V₁ .sig))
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
      pure ((ct, x), ← H (.tag s x), ← H (.give s))
    let ids ← (dealtBy i).mapM fun C => do seedId (← H (.dealDraw rs (.seed C))) sid C
    let E ← (dealtBy i).mapM fun C => do piece (← H (.dealDraw rs (.seed C))) sid C
    let img ← if dealtBy i = [] then pure none else do
      let si ← H (.dealDraw rs (.opening V₂)); let (di, pad) ← H (.image V₂ i si)
      pure (some (di, List.zipWith Wide.xor (E.map fun x => Wide.of (Common.image A x.2)) (List.ofFn pad)))
    let m : ThirdEntry G := ⟨out.map (·.2.1), ids, img⟩
    pure (.three m (out.map (·.1)) (E.map (·.1)),
      some (.three sigma rs V₁ V₂ e₁ rho sid (fun j => (out[(above i).idxOf j]?.map (·.2.2)).getD 0) m))
  | .four sigma rs V₂ V₃ rho sid e₃ _ got mine, .four e => do
    test (e i = mine ∧ ∀ j, (e j).isSome ↔ dealtBy j ≠ [])
    let pads ← (parties G).mapM fun j => (e j).elim (pure []) fun si => do
      let (di, pad) ← H (.image V₂ j si); test ((e₃ j).images.map (·.1) = some di); pure (List.ofFn pad)
    let im (C : PieceSet G) : Option (Vec 6 Fq) := do
      let j ← dealer C; let k := (dealtBy j).idxOf C
      Wide.read (Wide.xor (← (← (e₃ j).images).2[k]?) (← (← pads[j.val]?)[k]?))
    test (∀ C, (im C).isSome)
    let P : Public G := ⟨rho, sid, fun j => (e₃ j).pairIds, fun C => (im C).getD 0⟩
    let V₄ ← view V₃ 4 fun j => .four (e j)
    let gid ← H (.group (← H (.description p)) V₄ (← H (.publicValues P)))
    let held ← (held i).mapM fun C => match dealer C with
      | some j => if j = i then H (.dealDraw rs (.seed C)) else pure ((got j).getD ((sent j i).idxOf C) 0)
      | none => failure
    let secret := flat held
    let mac ← H (.mac seed gid (number i) secret); let b : Box := (xorBytes secret (← H (.box seed mac)).bytes, mac)
    discard (load P i (keys (← unbox seed gid (number i) b)))
    pure (.certification V₄ P (b, ← sign seed "certify" (← H (.certify gid (number i) b)) (← H (.draw sigma V₄ .sig))), none)
  | a, r => a.step p seed i r
section
variable (gid : Dig) (q : Party G)
/-- Help, with no check on the pad. -/
def give (a : Held G) (ek : G.W.kem.EK) : Y T (Parcel G) := do
  test (G.W.kem.valid ek)
  let (ct, key) := G.W.kem.enc ek (← H (.mend seed gid (.coin (number a.i) (number q) ek)))
  let x := (common a.i q).map a.seed; let y := hide x (← stream gid q key a.i ct)
  pure (ct, y)
/-- The end of Restore, with no check on the stream. -/
def rebox (P : Public G) (x : List Key) : Y T Box := do
  let secret := flat x
  let mac ← H (.mac seed gid (number q) secret); let b : Box := (xorBytes secret (← H (.box seed mac)).bytes, mac)
  discard (load P q (keys (← unbox seed gid (number q) b))); pure b
end
/-- The work of an honest seed outside the named description. -/
def away (seed : Key) : (x : Away G) → Y T x.Reply
  | .round V k j e rnd => do sign seed "round" (← H (.round (← V.value) k j e)) rnd
  | .certify z V pub j secret tail rnd => do
    let gid ← H (.group (← z.value) V pub); let mac ← H (.mac seed gid j secret); let pad ← H (.box seed mac)
    pure (mac, pad, ← sign seed "certify" (← H (.certify gid j (xorBytes secret pad.bytes ++ tail, mac))) rnd)
  | .ack gid rnd => sign seed "ack" gid rnd
  | x => x.answer seed
variable [M : Caps]
/-- How the game answers each call. At give, the test on shown stands for check (V19): a helper answers an honest party's
place only on a key that publish gave for it. -/
def answer : (x : Call T) → State T → X T (x.Reply × State T)
  | .step m r, s => match s.description, s.runs[m]? with
    | some p, some (i, some a) =>
      (step p (s.seed i) i a r).run >>= fun o => (·, { s with runs := s.runs.set m (i, o.bind (·.2)) }) <$>
        o.elim (a.spill i r).run fun x => pure (some x.1)
    | _, _ => pure (none, s)
  | .away i x, s => if Honest i ∧ ∀ p ∈ s.description, x.root ≠ some (.inl p) then
      (·, { s with away := (x.root.bind Sum.getLeft?).toList ++ s.away }) <$> (away (s.seed i) x).run
    else pure (none, s)
  | .give n q ek, s => match s.signers[n]?, s.homes[n]? with
    | some (g, a), some h =>
      match if Honest q then (addGift s.gifts (h, g.gid, a.i, q, ek)).filter fun _ => (g.gid, q, ek) ∈ s.shown else s.gifts with
      | some l => (·, { s with gifts := l }) <$> (give (s.at h) g.gid q a ek).run
      | none => pure (none, s)
    | _, _ => pure (none, s)
  | .take k r q l, s => (·.getD ((none, [], []), s)) <$> OptionT.run do
    let p ← need s.description; test (k < M.devices ∧ Honest q); let g ← check p r; test (l.length ≤ G.n ∧ s.takes < M.restores)
    let c ← need (addPair s.pairs (k, g.gid, q)); let e ← repairKem (s.more k) g.gid q
    let s := { s with pairs := c, takes := s.takes + 1 }
    let x ← offered g.gid q e.2 l; let ok ← tested r.publicValues x
    match found q (passed x ok) with
    | some x => OptionT.lift ((fun b => ((b, ok, if b.isSome then [] else x), s)) <$> (rebox (s.more k) g.gid q r.publicValues x).run)
    | none => pure ((none, ok, []), s)
  | x, s => Repair.answer x s
/-- The game for the weak, released or strong win. -/
def game (T : Signer G) (c : Win) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) :=
  { Repair.game T c with host := fun x s => lower (answer x s) }
/-- The game for the win on the challenge hash (Recorded). -/
def recorded (T : Signer G) (E : Recorded.Notion G) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) :=
  { Recorded.game T E with host := fun x s => lower (answer x s) }
end Rime.Estimates.Repair.Plain
