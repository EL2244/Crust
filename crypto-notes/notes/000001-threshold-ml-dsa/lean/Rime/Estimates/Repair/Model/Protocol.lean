import Rime.Estimates.Model.Entries
/-! # Suites 7 and 11: key generation from seeds, repair and the inner game

All keys of F follow from the seeds of the pieces. A dealer lists an identifier for each seed, the secret of a party
is the seeds that it holds, and Load derives the party's own key and its pair keys from them. The label of estimates
is H(estimate, sid). Honest code reads this label and the noise at each row, and the rows with stock pieces do not use
them. The noise is read at purpose 9 of F, where the specification has 10. Each claim holds for all F, and Purposes of
Proof.Stock.Purpose renames the purpose.

*Repair.* A party's place can move to a new device with a new seed. The calls publish, give, take and reload are
Request, Help, Restore and Recover with a party and a box. A signer that reload makes signs and helps as any other,
and its records count for its party.

*Premises.* For an honest party q, give runs only on a key that publish gave for this group and q. This stands for
check (V19). For a corrupt q it runs on any key. New seeds are uniform, and no call shows a new seed or the seed of an
honest party. So a lost seed is a destroyed seed: a party whose old device is read counts among the T - 1 corrupt
parties from the start, and repair revokes nothing. Under the named description the first seed of an honest party
runs no Restore, no Recover with a box, and no Request for an honest party. For a corrupt place, other gives its values of Coins.

*Against the specification.* This is the proof's inner game. It gives the adversary more: a failed step shows secret
values that its checks read (and on reply 4 the hashes under the prefix give), a take on at most N messages that passes Check and the caps shows which values
meet their identifiers (and the seeds, if all were found and it then fails),
honest seeds work on other descriptions and sign there with an rnd that the adversary names, and give does not test
that helper and q differ. Also, take does not test that publish came first and reads messages that name q as sender, and a new seed may serve several places.
The game gives less in two places. It refuses calls past ten caps, five on runs and sessions
(World) and five on repairs (Caps). A link holds one session. As in the specification, Request (publish) runs Check,
so a Request on data that are not yet certified has no call. Unlike Request there, publish asks for no acknowledgement and does not compare gid with the
published one. Honest parties also run five
checks on zero outputs of the hash and check their own signatures, which Model.Game removes. Option bits of the suite
byte are not modelled.

The corrupt set is fixed first. SHAKE is a random oracle. ML-DSA-87 for identity keys, ML-KEM-1024 and F are fixed
functions whose own hashes stay apart from the oracles, and they enter by named advantages. Model.Forgery has the
forgery game of the specification, which reads the counts in its win, keeps one state for each handle and shows
nothing at a failed step. Rime/Estimates/Statement.lean states the claims on it. -/
open Common Common.Hop
noncomputable section
namespace Rime.Estimates.Repair
open Classical Finset Function Shared.Games Common
variable {G : Setting} {α : Type}

/-- The sets that miss both parties. At i = j these are the sets whose pieces i holds. -/
def common (i j : Party G) : List (PieceSet G) := (held i).filter (j ∉ ·.1)
/-- The entry of round 3: the tags of the private messages, the identifiers of the dealt seeds (pairIds), and the hidden
images with their digest. -/
structure ThirdEntry (G : Setting) where (tags pairIds : List Dig) (images : Option (Dig × List Wide))
/-- An entry of one of the four rounds, as an input of the hash. -/
inductive Entry (G : Setting) | one (e : FirstEntry) | two (e : SecondEntry G) | third (e : ThirdEntry G) | four (si : Option Seed)
/-- The entry of round 3 as an input of the hash. The hash reads an entry's bytes without its round. The entry of a party
that deals no piece holds tags alone. With no tag it has the bytes of an empty entry of round 4, and with two or more
those of an entry of round 1, so these are one input. -/
def Entry.three (e : ThirdEntry G) : Entry G :=
  if e.images = none ∧ e.pairIds = [] ∧ e.tags = [] then .four none
  else if e.images = none ∧ e.pairIds = [] ∧ 2 ≤ e.tags.length then
    let byte (p : ℕ) := e.tags.getD (p / 64) 0 (.ofNat _ p)
    .one ⟨fun i => byte i, fun i => byte (32 + i), e.tags.drop 2⟩
  else .third e
theorem Entry.three.inj {e e' : ThirdEntry G} (h : three e = three e') : e = e' := by
  unfold three at h
  obtain ⟨t, i, m⟩ := e; obtain ⟨t', i', m'⟩ := e'
  split_ifs at h with c c' c'' d d' d''
  · obtain ⟨rfl, rfl, rfl⟩ := c; obtain ⟨rfl, rfl, rfl⟩ := c'; rfl
  · obtain ⟨rfl, rfl, a⟩ := d; obtain ⟨rfl, rfl, a'⟩ := d''
    simp only [one.injEq, FirstEntry.mk.injEq] at h a a'
    have n := congrArg List.length h.2.2
    simp only [List.length_drop] at n
    have byte (p) (hp : p < 128) : t.getD (p / 64) 0 (.ofNat _ p) = t'.getD (p / 64) 0 (.ofNat _ p) := by
      by_cases s : p < 32
      · exact congrFun h.1 ⟨p, s⟩
      · simpa only [show 32 + (p - 32) = p by omega] using congrFun h.2.1 ⟨p - 32, by omega⟩
    have l : t = t' := List.ext_getElem (by omega) fun j u u' => by
      by_cases s : j < 2
      · funext x
        have := byte (64 * j + x) (by omega)
        rwa [show (64 * j + x) / 64 = j by omega, show Fin.ofNat 64 (64 * j + x) = x from Fin.ext (by simp),
          List.getD_eq_getElem _ _ u, List.getD_eq_getElem _ _ u'] at this
      · have := congrArg (·[j - 2]?) h.2.2
        simpa [show 2 + (j - 2) = j by omega, List.getElem?_eq_getElem u, List.getElem?_eq_getElem u'] using this
    rw [l]
  · exact third.inj h
@[simp] theorem Entry.three.injEq (e e' : ThirdEntry G) : (three e = three e') = (e = e') := propext ⟨three.inj, congrArg _⟩
/-- The public values: ρ, sid, the seed identifiers that each dealer lists, and the image of each piece. -/
structure Public (G : Setting) where (rho : Key) (sid : Dig) (ids : Party G → List Dig) (img : PieceSet G → Vec 6 Fq)
/-- The identifier that the dealer of C lists for its seed. -/
def Public.id (P : Public G) (C : PieceSet G) : Option Dig := do let j ← dealer C; (P.ids j)[(dealtBy j).idxOf C]?
/-- The recovery data: the last view, the public values and the certifications. -/
structure RecoveryData (G : Setting) where (view : Dig) (publicValues : Public G) (certifications : Party G → Box × G.W.identity.Sig)
/-- The inputs of Coins after the seed and gid: for the key pair of a Request for party p, and for the message of helper i
to p under ek. -/
inductive Mend (G : Setting) | kem (p : ℕ) | coin (i p : ℕ) (ek : G.W.kem.EK)
abbrev Mend.Ans : Mend G → Type | kem _ => Dig | coin .. => Key
def Mend.law : (x : Mend G) → PMF x.Ans | kem _ | coin .. => unif _
/-- The party for which the seed acts. -/
def Mend.place : Mend G → ℕ | kem p => p | coin i .. => i
/-- The inputs of the hash in key generation, recovery and repair. pieceKey gives the key of a piece and the identifier of
its seed, partyKey is Key of the specification, mend is Coins, and wrap is the inner hash of Wrap. -/
inductive Point (G : Setting)
  | identity (seed : Key) | description (p : Description G) | other (x : Bytes) | run (seed : Key) (V : Dig) (r : Key)
  | draw (sigma V : Dig) (x : DrawName G) | entry (e : Entry G) | round (V : Dig) (k j : ℕ) (e : Dig)
  | view (V : Dig) (k : ℕ) (es : List Dig) (common : Bytes) | pair (key : Key) (V : Dig) (i j : ℕ) (ct : G.W.kem.CT)
  | pad (p : Dig) | tag (p : Dig) (x : List Key) | give (p : Dig) | group (pid V pub : Dig) | publicValues (P : Public G)
  | mac (seed : Key) (gid : Dig) (i : ℕ) (secret : Bytes) | box (seed : Key) (mac : Dig) | certify (gid : Dig) (j : ℕ) (b : Box)
  | piece (sid : Dig) (C : PieceSet G) (r : Fin 64) | pieceKey (seed : Key) (sid : Dig) (C : PieceSet G)
  | dealDraw (rs : Dig) (x : Deal G) | coin (pid : Dig) (i : Party G) (c : Key)
  | dealDigest (pid : Dig) (i j : Party G) (payload : List Key) | rho (V : Dig) (coins : Party G → Key)
  | image (V : Dig) (i : Party G) (si : Seed) | partyKey (sid : Dig) (pair : Finset (Party G)) (seeds : List Key)
  | mend (seed : Key) (gid : Dig) (x : Mend G) | wrap (key : Key) (gid : Dig) (i p : ℕ) (ct : G.W.kem.CT)
abbrev Point.Ans : Point G → Type
  | identity _ | partyKey .. => Key
  | pieceKey .. => Key × Dig
  | draw _ _ x => x.Ans
  | dealDraw _ x => x.Ans
  | mend _ _ x => x.Ans
  | pad _ => Fin G.width → Key
  | box .. => B (32 * G.width)
  | rho .. => Key × Dig
  | coin .. => Coin
  | image _ i _ => Dig × (Fin (dealtBy i).length → Wide)
  | description _ | other _ | run .. | entry _ | round .. | view .. | pair .. | tag .. | give _ | group .. | publicValues _ | mac ..
  | certify .. | piece .. | dealDigest .. | wrap .. => Dig
def Point.law : (x : Point G) → PMF x.Ans
  | draw _ _ x => x.law
  | dealDraw _ x => x.law
  | mend _ _ x => x.law
  | identity _ | pieceKey .. | partyKey .. | pad _ | box .. | rho .. | image .. | description _ | other _ | run ..
  | entry _ | round .. | view .. | pair .. | tag .. | give _ | group .. | publicValues _ | mac .. | certify .. | piece ..
  | coin .. | dealDigest .. | wrap .. => unif _

/-- The group that Check gives, with sid. -/
structure Group (G : Setting) extends Rime.Group G where (sid : Dig)
instance : Coe (Group G) (Rime.Group G) := ⟨Group.toGroup⟩
/-- A signing form: its inputs of the hash with their laws, its requests and replies, the state of a link, one step, and
the notion of a released attempt. tag names the input that gives the label of estimates at sid, and ready is the last
check of Load. -/
structure Signer (G : Setting) where
  (P : Type) (A : P → Type) (law : (x : P) → PMF (A x)) (Req : Type) (Rep : Req → Type) (Link : Type) (empty : Link)
  (step : Group G → Share G → Room → (x : Req) → Link → Prog (Ask G P) (Ask.Reply A) (Option (Rep x) × Link × List (Note G)))
  (Released : List (Party G × Note G) → (msg point : Bytes) → Prop)
  (tag : Dig → P) (label : ∀ sid, A (tag sid) → Dig) (ready : Party G → (PieceSet G → Pair) → (Party G → Strings) → Bool)
variable {T : Signer G}

/-- The typed oracles: the hash in key generation, ExpandA, the hash in signing, and FIPS 204's hash. -/
inductive Ora (T : Signer G) | h (x : Point G) | a (rho : Key) | s (x : T.P) | f (y : Bytes)
abbrev Ora.Ans : Ora T → Type | h x => x.Ans | a _ => Mat | s x => T.A x | f _ => Out
def Ora.law : (z : Ora T) → PMF z.Ans | h x => x.law | a _ => unif _ | s x => T.law x | f _ => unif _
abbrev X (T : Signer G) := Prog (Ora T) Ora.Ans
/-- A step of key generation or recovery, which returns nothing at its first failed check. -/
abbrev Y (T : Signer G) := OptionT (X T)
def H (x : Point G) : Y T x.Ans := OptionT.lift (call (Ora.h x))
def expandA (rho : Key) : Y T Mat := OptionT.lift (call (Ora.a rho))
def test (p : Prop) : Y T Unit := if p then pure () else failure
def need (o : Option α) : Y T α := OptionT.mk (pure o)
def all {ι : Type} (l : List ι) (f : ι → Y T Unit) : Y T Unit := l.forM f

/-- Piece, from the tries of the list on, with the number of the try that is kept. At N > T, as in each listed row, the
first draw is kept. -/
def pieceTries (key : Key) (sid : Dig) (C : PieceSet G) : List (Fin 64) → Y T (Fin 64 × Pair)
  | [] => failure
  | r :: l => do
    let E ← need (G.dist.draw (G.W.prf.use key (.piece (← H (.piece sid C r)))))
    if G.t < G.n ∨ G.redraw (scaled E) then pure (r, E) else pieceTries key sid C l
/-- The piece of the set C from its seed. -/
def piece (seed : Key) (sid : Dig) (C : PieceSet G) : Y T (Fin 64 × Pair) := do
  pieceTries (← H (.pieceKey seed sid C)).1 sid C (List.finRange 64)
/-- SeedId: the identifier of a seed. -/
def seedId (seed : Key) (sid : Dig) (C : PieceSet G) : Y T Dig := (·.2) <$> H (.pieceKey seed sid C)
/-- A share with the keys that enter F alone, and the seeds. -/
structure Held (G : Setting) extends Share G where (rootKey : Key) (pairKeys : Party G → Key) (seed : PieceSet G → Key)
/-- How the game answers a signer's calls. -/
def Held.answer (a : Held G) : (x : Ask G T.P) → X T (x.Reply T.A)
  | .h x => call (Ora.s x) | .f y => call (Ora.f y) | .own u => pure (G.W.prf.use a.rootKey u) | .pair j u => pure (G.W.prf.use (a.pairKeys j) u)
/-- Load, on the seeds of the held pieces. It checks each seed against its identifier, derives the keys, checks the images
(V8), and ends with ready, which holds (V9). -/
def load (P : Public G) (i : Party G) (secret : List Key) : Y T (Held G) := do
  let seed (C : PieceSet G) : Key := if i ∈ C.1 then 0 else secret.getD ((held i).idxOf C) 0
  all (held i) fun C => do test (P.id C = some (← seedId (seed C) P.sid C))
  let k ← (parties G).mapM fun j => H (.partyKey P.sid {i, j} ((common i j).map seed))
  let A ← expandA P.rho
  let E ← (held i).mapM fun C => piece (seed C) P.sid C
  let E (C : PieceSet G) : Pair := (E[(held i).idxOf C]?.map (·.2)).getD 0
  test (∀ C ∈ held i, Common.image A (E C) = P.img C)
  test (∀ S : SignerSet G, i ∈ S.1 → G.check i S.1 (shareOf E i S))
  let a : Held G := ⟨⟨i, 0, E⟩, k.getD i 0, fun j => if j = i then 0 else k.getD j 0, seed⟩
  test (T.ready i E (← OptionT.lift ((noise (T.tag P.sid) (T.label P.sid) i).via a.answer)))
  pure a
/-- A party lists one identifier for each set that it deals. -/
def Listed (i : Party G) (ids : List Dig) : Prop := ids.length = (dealtBy i).length
/-- The number of seeds in a party's box. -/
def secretLength (i : Party G) : ℕ := (held i).length
/-- Check (V10), for the named description. -/
def check (p : Description G) (r : RecoveryData G) : Y T (Group G) := do
  test (∀ j, Listed j (r.publicValues.ids j) ∧ (r.certifications j).1.1.length = 32 * secretLength j)
  let gid ← H (.group (← H (.description p)) r.view (← H (.publicValues r.publicValues)))
  all (parties G) fun j => do
    test (G.W.identity.verify (p.keys j) (context "certify") (← H (.certify gid (number j) (r.certifications j).1)).bytes (r.certifications j).2)
  pure ⟨⟨gid, r.publicValues.rho, ← expandA r.publicValues.rho, r.publicValues.img, fun _ => none⟩, r.publicValues.sid⟩
/-- It opens a box and checks the mac before anything is read. -/
def unbox (seed : Key) (gid : Dig) (i : ℕ) (b : Box) : Y T Bytes := do
  let secret := xorBytes b.1 (← H (.box seed b.2)).bytes
  test ((← H (.mac seed gid i secret)) = b.2); pure secret
/-- Recover on the party's first seed. -/
def recover (p : Description G) (seed : Key) (i : Party G) (r : RecoveryData G) : Y T (Group G × Held G) := do
  let g ← check p r; pure (g, ← load r.publicValues i (keys (← unbox seed g.gid (number i) (r.certifications i).1)))
/-- What a failed Recover shows: the bytes of its box, if Check and the mac pass. -/
def unboxed (p : Description G) (seed : Key) (i : Party G) (r : RecoveryData G) : Y T Bytes := do
  unbox seed (← check p r).gid (number i) (r.certifications i).1

/-- A signature under the identity key, with the given rnd. The signer checks it before it leaves. -/
def identitySign (seed : Key) (c : String) (m : Dig) (rnd : Key) : Y T G.W.identity.Sig := do
  let k := G.W.identity.gen (← H (.identity seed)); let s ← need (G.W.identity.sign k.2 (context c) m.bytes rnd)
  test (G.W.identity.verify k.1 (context c) m.bytes s); pure s
/-- The seeds that party i deals to party j. -/
def dealSeeds (rs : Dig) (i j : Party G) : Y T (List Key) := (sent i j).mapM fun C => H (.dealDraw rs (.seed C))
/-- The view after round k: the hash of the view before and of the digests of all entries. -/
def view (V : Dig) (k : ℕ) (es : Party G → Entry G) : Y T Dig := do
  H (.view V k (← (parties G).mapM fun j => H (.entry (es j))) [])
/-- A run of key generation before the reply to round 1, 2, 3 or 4. -/
inductive Run (G : Setting)
  | one (sigma rs : Dig) (mine : FirstEntry)
  | two (sigma rs V₁ : Dig) (e₁ : Party G → FirstEntry) (mine : SecondEntry G × G.W.identity.Sig)
  | three (sigma rs V₁ V₂ : Dig) (e₁ : Party G → FirstEntry) (rho : Key) (sid : Dig) (p : Party G → Dig) (mine : ThirdEntry G)
  | four (sigma rs V₂ V₃ : Dig) (rho : Key) (sid : Dig) (e₃ : Party G → ThirdEntry G) (p : Party G → Dig)
      (got : Party G → List Key) (mine : Option Seed)
/-- What the coordinator hands to a run after each round. -/
inductive Reply (G : Setting)
  | one (e : Party G → FirstEntry) | two (e : Party G → SecondEntry G × G.W.identity.Sig)
  | three (e : Party G → ThirdEntry G) (parcel : Party G → Parcel G) | four (e : Party G → Option Seed)
/-- What a run sends. The message of round 3 also shows the number of tries of each dealt piece, and failed is what a
failed step shows. -/
inductive Message (G : Setting)
  | one (e : FirstEntry) | two (e : SecondEntry G × G.W.identity.Sig) | three (e : ThirdEntry G) (parcels : List (Parcel G)) (tries : List (Fin 64))
  | four (si : Option Seed) | certification (V : Dig) (pub : Public G) (s : Box × G.W.identity.Sig)
  | failed (keys : List Key) (si : Seed) (p : List Dig)
variable (p : Description G) (seed : Key) (i : Party G)
/-- Round 1, from 32 fresh bytes. -/
def start : Y T (Message G × Run G) := do
  let pid ← H (.description p); let sigma ← H (.run seed pid (← OptionT.lift (sample (unif Key))))
  let rs ← H (.draw sigma pid .role)
  let e : FirstEntry := ⟨← H (.draw sigma pid .nonce), ← H (.coin pid i (← H (.dealDraw rs .coin))),
    ← (above i).mapM fun j => do H (.dealDigest pid i j (← dealSeeds rs i j))⟩
  pure (.one e, .one sigma rs e)
/-- A run on a reply. It ends at its first failed check, and with the certification. It still computes the outputs of
give, which no later check reads. -/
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
    let ids ← (dealtBy i).mapM fun C => do seedId (← H (.dealDraw rs (.seed C))) sid C
    let E ← (dealtBy i).mapM fun C => do piece (← H (.dealDraw rs (.seed C))) sid C
    let img ← if dealtBy i = [] then pure none else do
      let si ← H (.dealDraw rs (.opening V₂)); let (di, pad) ← H (.image V₂ i si)
      test (si ≠ 0 ∧ ∀ k, pad k ≠ 0); pure (some (di, List.zipWith Wide.xor (E.map fun x => Wide.of (Common.image A x.2)) (List.ofFn pad)))
    let m : ThirdEntry G := ⟨out.map (·.2.1), ids, img⟩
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
    test (∀ j, Listed j (e j).pairIds ∧ (e j).images.map (·.2.length) = if dealtBy j = [] then none else some (dealtBy j).length)
    all ((below i).zip got) fun (j, x) => do test ((e₁ j).deal j i = some (← H (.dealDigest pid j i x.1)))
    let V₃ ← view V₂ 3 fun j => .three (e j)
    let si ← if dealtBy i = [] then pure none else some <$> H (.dealDraw rs (.opening V₂))
    pure (.four si, some (.four sigma rs V₂ V₃ rho sid e (fun j => (got[j.val]?.map (·.2)).getD (mine₀ j))
      (fun j => (got[j.val]?.map (·.1)).getD []) si))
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
    discard (load P i (keys (← unbox seed gid (number i) b))); test (b.1 ≠ secret)
    pure (.certification V₄ P (b, ← identitySign seed "certify" (← H (.certify gid (number i) b)) (← H (.draw sigma V₄ .sig))), none)
  | _, _ => failure
/-- What a run shows when a step fails: secret values that the checks of that step read, and on reply 4 also the hashes under the prefix give, which no check reads. -/
def Run.spill : Run G → Reply G → Y T (Message G)
  | .two sigma rs V₁ .., .two e => do
    let V₂ ← view V₁ 2 fun j => .two (e j).1
    let m ← (above i).mapM fun j => H (.draw sigma V₂ (.m (number j) (e j).1.ek))
    let x ← (dealtBy i).mapM fun C => H (.dealDraw rs (.seed C))
    pure (.failed (m ++ x) (← H (.dealDraw rs (.opening V₂))) [])
  | .three sigma _ V₁ .., .three _ parcel => do
    let dk := (G.W.kem.gen (← H (.draw sigma V₁ .kem))).2
    pure (.failed ((below i).map fun j => G.W.kem.dec dk (parcel j).1) 0 [])
  | .four _ rs _ _ _ _ _ s got _, .four _ => do
    let x ← (dealtBy i).mapM fun C => H (.dealDraw rs (.seed C))
    pure (.failed (x ++ (below i).flatMap got) 0 ((parties G).map s))
  | _, _ => pure (.failed [] 0 [])

section
variable (gid : Dig) (q : Party G)
/-- The key pair of a Request, from the new seed. -/
def repairKem : Y T (G.W.kem.EK × G.W.kem.DK) := G.W.kem.gen <$> H (.mend seed gid (.kem (number q)))
/-- The pad of Wrap, for a message from helper j to party q. -/
def stream (key : Key) (j : Party G) (ct : G.W.kem.CT) : Y T (Fin G.width → Key) := do
  H (.pad (← H (.wrap key gid (number j) (number q) ct)))
/-- Help, after the approval: it checks ek, encapsulates with Coins, and wraps the seeds that helper and q share. It
refuses if the pad leaves them unchanged. -/
def give (a : Held G) (ek : G.W.kem.EK) : Y T (Parcel G) := do
  test (G.W.kem.valid ek)
  let (ct, key) := G.W.kem.enc ek (← H (.mend seed gid (.coin (number a.i) (number q) ek)))
  let x := (common a.i q).map a.seed; let y := hide x (← stream gid q key a.i ct)
  test (y ≠ x); pure (ct, y)
/-- The values that the messages of the right length offer, with their sets, in order. -/
def offered (dk : G.W.kem.DK) (l : List (Party G × Parcel G)) : Y T (List (PieceSet G × Key)) :=
  List.flatten <$> (l.filter fun b => b.2.2.length = (common b.1 q).length).mapM fun b => do
    pure ((common b.1 q).zip (hide b.2.2 (← stream gid q (G.W.kem.dec dk b.2.1) b.1 b.2.1)))
/-- Whether each offered value meets its identifier. -/
def tested (P : Public G) (l : List (PieceSet G × Key)) : Y T (List Bool) :=
  l.mapM fun x => do pure (decide (P.id x.1 = some (← seedId x.2 P.sid x.1)))
/-- The values that do. -/
def passed (l : List (PieceSet G × Key)) (ok : List Bool) : List (PieceSet G × Key) := ((l.zip ok).filter (·.2)).map (·.1)
/-- The last such value for each set whose piece q holds, if each has one. -/
def found (l : List (PieceSet G × Key)) : Option (List Key) := (held q).mapM fun C => (l.reverse.find? (·.1 = C)).map (·.2)
/-- The end of Restore: it boxes the seeds x under the new seed and runs Load. -/
def rebox (P : Public G) (x : List Key) : Y T Box := do
  let secret := flat x
  let mac ← H (.mac seed gid (number q) secret); let b : Box := (xorBytes secret (← H (.box seed mac)).bytes, mac)
  discard (load P q (keys (← unbox seed gid (number q) b))); test (b.1 ≠ secret); pure b
/-- The group and the opened box of Recover with a party and a box. -/
def reopen (r : RecoveryData G) (b : Box) : Y T (Group G × Bytes) := do
  let g ← check p r; test (b.1.length = 32 * secretLength q); pure (g, ← unbox seed g.gid (number q) b)
end

/-- The first value of a run on another description: the digest of that description, or of other bytes. -/
abbrev Root (G : Setting) := Description G ⊕ Bytes
def Root.value : Root G → Y T Dig | .inl p => H (.description p) | .inr x => H (.other x)
/-- A view of such a run: its first value, one step from it, or two steps from any value. So it is never a view one step
from the named description. -/
inductive Trail (G : Setting) | root (z : Root G) | near (z : Root G) (s : Step) | far (V : Dig) (s s' : Step)
def Trail.value : Trail G → Y T Dig
  | root z => z.value
  | near z s => do H (.view (← z.value) s.1 s.2.1 s.2.2)
  | far V s s' => do H (.view (← H (.view V s.1 s.2.1 s.2.2)) s'.1 s'.2.1 s'.2.2)
/-- The work of an honest seed outside the named description: the secret of a run, a signature on a round, a certification
of any secret, the stream of a box whose certification verifies, and an acknowledgement of any group identifier. The
adversary names rnd for each signature, and these calls have no cap. -/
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

/-- Where a seed acts outside the honest places of the named description: under a group of another description, or for a
corrupt party. -/
inductive Abroad (G : Setting) | foreign (z : Root G) (V pub : Dig) | corrupt (gid : Dig)
def Abroad.gid : Abroad G → Y T Dig | foreign z V pub => do H (.group (← z.value) V pub) | corrupt gid => pure gid
/-- The work that the adversary gets there: a value of Coins, the mac and stream of a box for any secret, and the secret
of a box whose mac passes. -/
inductive Work (G : Setting) | mend (x : Mend G) | shut (j : ℕ) (secret : Bytes) | unshut (j : ℕ) (b : Box) (tail : Bytes)
abbrev Work.Reply : Work G → Type | mend x => x.Ans | shut .. => Dig × B (32 * G.width) | unshut .. => Bytes
def Work.place : Work G → ℕ | mend x => x.place | shut j _ | unshut j .. => j
def Work.answer (seed : Key) (gid : Dig) : (x : Work G) → Y T x.Reply
  | mend x => H (.mend seed gid x)
  | shut j secret => do let mac ← H (.mac seed gid j secret); pure (mac, ← H (.box seed mac))
  | unshut j b tail => do
    let secret := xorBytes b.1 (← H (.box seed b.2)).bytes ++ tail
    test ((← H (.mac seed gid j secret)) = b.2); pure secret
/-- The identity seed of a new seed, or the secret of a run under it. -/
inductive Bare | host | run (V : Dig) (r : Key)
abbrev Bare.Reply : Bare → Type | host => Key | run .. => Dig
def Bare.answer (seed : Key) : (x : Bare) → Y T x.Reply | host => H (.identity seed) | run V r => H (.run seed V r)
def Abroad.params : Abroad G → Option (Description G) | foreign (.inl p) .. => some p | _ => none

/-- The caps on repairs: new seeds (devices), key pairs for honest parties (keys), messages of helpers to them (messages),
messages to one key (perKey), and calls of take that pass Check (restores). -/
class Caps where (devices keys messages perKey restores : ℕ)
/-- The first seed of a party, or a new seed by its number. -/
abbrev Home (G : Setting) := Party G ⊕ ℕ
/-- The adversary's calls. It calls the oracles, names the description, starts and steps runs, recovers signers, sends
requests on their links, and uses honest seeds elsewhere (away). For repair it has publish (Request), give (Help),
take (Restore), reload (Recover on a new seed), and the work of seeds for corrupt parties or other groups (other and
bare). Runs and signers have the numbers of their making. -/
inductive Call (T : Signer G)
  | ora (z : Ora T) | name (p : Description G) | start (i : Party G) | step (m : ℕ) (r : Reply G) | recover (i : Party G) (r : RecoveryData G)
  | request (s link : ℕ) (x : T.Req) | away (i : Party G) (x : Away G)
  | publish (k : ℕ) (r : RecoveryData G) (q : Party G) | give (s : ℕ) (q : Party G) (ek : G.W.kem.EK)
  | take (k : ℕ) (r : RecoveryData G) (q : Party G) (l : List (Party G × Parcel G)) | reload (k : ℕ) (r : RecoveryData G) (q : Party G) (b : Box)
  | other (h : Home G) (w : Abroad G) (x : Work G) | bare (k : ℕ) (x : Bare)
abbrev Call.Reply : Call T → Type
  | ora z => z.Ans | name _ => Unit | start _ | step .. => Option (Message G) | recover .. => Bool × Bytes
  | request _ _ x => Option (T.Rep x) | away _ x => Option x.Reply | .publish .. => Option G.W.kem.EK | give .. => Option (Parcel G)
  | take .. => Option Box × List Bool × List Key | reload .. => Bool × Bytes | other _ _ x => Option x.Reply | bare _ x => Option x.Reply
def Call.isOra : Call T → Bool | ora _ => true | _ => false
/-- A message that a seed makes under gid, from a helper to a party with this key. -/
abbrev Gift (G : Setting) := Home G × Dig × Party G × Party G × G.W.kem.EK
/-- The seeds, the honest identity keys, the named description, the other descriptions in use, the runs, the signers, the
states of their links and the records. Then the new seeds (more), the seed of each signer (homes), the key pairs made,
the keys that publish gave (shown), the messages to honest parties (gifts), and the count of calls of take on at most N messages that passed Check and the caps. -/
structure State (T : Signer G) where
  (seed : Party G → Key) (vk : Party G → Option G.W.identity.VK) (description : Option (Description G)) (away : List (Description G))
  (runs : List (Party G × Option (Run G))) (signers : List (Group G × Held G)) (links : ℕ × ℕ → T.Link)
  (log : List (Dig × Party G × Note G)) (more : ℕ → Key) (homes : List (Home G)) (pairs : List (ℕ × Dig × Party G))
  (shown : List (Dig × Party G × G.W.kem.EK)) (gifts : List (Gift G)) (takes : ℕ)
def State.at (s : State T) : Home G → Key := Sum.elim s.seed s.more
variable [M : Caps]
/-- The seeds that the game serves. -/
def Ours : Home G → Prop | .inl i => Honest i | .inr k => k < M.devices
/-- The list with x, if it holds x or the cap leaves room. -/
def within {β : Type} (l : List β) (x : β) (room : Prop) : Option (List β) :=
  if x ∈ l then some l else if room then some (l ++ [x]) else none
/-- The key pairs made, with one more if the cap keys leaves room. -/
def addPair (l : List (ℕ × Dig × Party G)) (x : ℕ × Dig × Party G) := within l x (l.length < M.keys)
/-- The messages to honest parties, with one more if the caps messages and perKey leave room. -/
def addGift (l : List (Gift G)) (x : Gift G) :=
  within l x (l.length < M.messages ∧ l.countP (fun y => (y.2.1, y.2.2.2) = (x.2.1, x.2.2.2)) < M.perKey)
/-- How the game answers each call. At give, the test on shown is the premise on helpers. publish, take and reload refuse
a corrupt party's place. -/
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
        (recover p (s.seed i) i r).run >>= fun o => (fun b => ((o.isSome, b.getD []),
          { s with signers := s.signers ++ o.toList, homes := s.homes ++ o.toList.map fun _ => .inl i })) <$>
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
  | .publish k r q, s => (fun o => (o.map (·.1), (o.map (·.2)).getD s)) <$> OptionT.run do
    let p ← need s.description; test (k < M.devices ∧ Honest q); let g ← check p r; let l ← need (addPair s.pairs (k, g.gid, q))
    let e ← repairKem (s.more k) g.gid q; pure (e.1, { s with pairs := l, shown := (g.gid, q, e.1) :: s.shown })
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
  | .reload k r q b, s => (·.getD ((false, []), s)) <$> OptionT.run do
    let p ← need s.description; test (k < M.devices ∧ Honest q); let x ← reopen p (s.more k) q r b
    OptionT.lift ((fun a : Option (Held G) => ((a.isSome, if a.isSome then [] else x.2), { s with
      signers := s.signers ++ a.toList.map (x.1, ·), homes := s.homes ++ a.toList.map fun _ => .inr k })) <$>
      (load r.publicValues q (keys x.2)).run)
  | .other h w x, s =>
    if Ours h ∧ (h.isLeft → x matches .mend _) ∧ (∀ p ∈ w.params, s.description ≠ some p) ∧
        (w matches .corrupt _ → ∀ j : Party G, Honest j → number j ≠ x.place) then
      (·, { s with away := w.params.toList ++ s.away }) <$> OptionT.run do x.answer (s.at h) (← w.gid)
    else pure (none, s)
  | .bare k x, s => (·, s) <$> if k < M.devices then (x.answer (s.more k)).run else pure none
/-- Recovery data, a context, a message and two strings, which may be equal. -/
structure Forgery (G : Setting) where (recoveryData : RecoveryData G) (ctx msg first second : Bytes)
/-- The win under a key, from its records. The first signature verifies, with a context of under 256 bytes. For the weak
win no honest party bound a session on the message. For the released win its challenge input is not released. The
strong win also counts two different signatures on one challenge input. -/
def verdict {Q : Type} {R : Q → Type} (T : Signer G) (c : Win) (hash : Bytes → Prog Q R Out) (k : PK)
    (l : List (Party G × Note G)) (ctx M first second : Bytes) : Prog Q R Bool := do
  let msg := format ctx M; let a ← pointOf hash k msg first; let b ← pointOf hash k msg second
  pure (decide (ctx.length < 256 ∧ ∃ x ∈ a, match c with
    | .weak => ∀ i S ct, (i, .bind S ct msg) ∉ l
    | .released => ¬ T.Released l msg x
    | .strong => ¬ T.Released l msg x ∨ (first ≠ second ∧ b = some x)))
/-- The game draws the seeds and the new seeds, and shows the honest identity keys. The adversary wins under the key of
recovery data that Check accepts. -/
def game (T : Signer G) (c : Win) : Game (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) where
  σ := State T
  Z := Ora T
  V := Ora.Ans
  ν := Ora.law
  first _ := lower do
    let seed ← sample (unif (Party G → Key)); let more ← sample (unif (Fin M.devices → Key))
    let xi ← each G.n fun i => if Honest i then (H (T := T) (.identity (seed i))).run else pure none
    let vk := fun i => (xi i).map fun x => (G.W.identity.gen x).1
    pure (vk, ⟨seed, vk, none, [], [], [], fun _ => T.empty, [], fun k => if h : k < M.devices then more ⟨k, h⟩ else 0, [], [], [], [], 0⟩)
  host x s := lower (answer x s)
  last f s := lower <| s.description.elim (pure false) fun p => do
    (← (check p f.recoveryData).run).elim (pure false) fun g =>
      verdict T c (fun y => call (Ora.f y)) g.pk (under s.log g.gid) f.ctx f.msg f.first f.second
/-- An adversary: given the honest identity keys, a program that makes calls and hands in a forgery. -/
abbrev Attacker (T : Signer G) := (Party G → Option G.W.identity.VK) → Prog (Call T) Call.Reply (Forgery G)
end Rime.Estimates.Repair
