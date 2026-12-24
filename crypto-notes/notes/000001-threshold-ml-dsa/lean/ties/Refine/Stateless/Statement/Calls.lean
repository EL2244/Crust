import Refine.Stateless.Statement.Steps
import Refine.Mldsa.Statement.Samplers
import Refine.Nunatak.Statement.Bodies
/-!
# The calls of a party and of the coordinator

A party's answer reads its request, forms M' from its caller's context and message, refuses any other message, and runs the rounds of the session.
Each round opens its delivery under the view, runs the role's part, and seals what it sends under the next view. The last
rounds of a session for attempts are steps 6 to 9. No call fails to return on any bytes, from the states that decode,
answer and forget reach, or new, requests, take, file_cookie and rekeyed at the coordinator. Only decode makes a party, since Party::new is private.
The coordinator reports only a signature that verifies;
its requests and a party's notices of refusal are shown to return, and no more. The dealer's import gives keys that
hold the model's values, unless a pair key is drawn as zero, whose chance is not claimed.
-/
noncomputable section
namespace Refine.Stateless
open Aeneas Aeneas.Std Result Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function Finset
open Refine.Nunatak (H IsKey Rule)
open nunatak_stateless

/-! ## Links -/

/-- The hash of views, and the stream of a key for a purpose. -/
structure Streams where (view : Bytes → Bytes → Fin 64 → Fin 256) (prf : Bytes → Bytes → Bytes → ℕ → Fin 256)
/-- The calls that give these values, and the other outside calls of rounds 0 to E + 3, which return. A stream is squeezed from
one state of Keccak, so no random function in place of prf meets this law. -/
structure Draws [nunatak_stateless.Ext] (T : Streams) : Prop where
  view : ∀ p x, Brief p → Brief x → oracle.view p x ⦃ r =>
    bytes r.val = .ofFn (T.view (bytes p.val) (bytes x.val)) ⦄
  prf : ∀ k p x, Brief p → Brief x → oracle.prf k p x ⦃ s =>
    Mldsa.Gives s (T.prf (bytes k.val) (bytes p.val) (bytes x.val)) 0 ⦄
  others : (∀ v p x, Brief p → Brief x → oracle.view_at v p x ⦃ _ => True ⦄) ∧ (∀ h, oracle.coin_point h ⦃ _ => True ⦄) ∧
    oracle.RULES ⦃ _ => True ⦄
  weights : ∀ s d n, nunatak.hash.oracle_words s d n ⦃ r => r.val.length = n.val ⦄
  /-- Values below q by rejection, which the dealer's stream holds for three pieces of the key. -/
  uniform : ∀ s f i v, Mldsa.Gives s f i → Rule.modq.Serves f i v.val.length → nunatak.hash.uniform s v ⦃ s' w =>
    nats w.val = .ofFn (fun k : Fin v.val.length => Rule.modq.kept f i k) ∧ Mldsa.Gives s' f (Rule.modq.place f i v.val.length) ⦄
  dealing : ∀ k x : Bytes, k.length = 32 → x.length = 64 → Rule.modq.Serves (T.prf k (ascii "dealing") x) 0 (3 * 2816)
def str8 (x : Bytes) : Bytes := le 8 x.length ++ x
def xor (x : Bytes) (f : ℕ → Fin 256) : Bytes := x.zipIdx.map fun y => .ofNat 256 (y.1.val ^^^ (f y.2).val)
variable (T : Streams) (mac : Mac)
/-- A message from i to l under the key k and the view v: the pad, then the MAC. -/
def sealed (k v : Bytes) (i l : ℕ) (m : Bytes) : Bytes :=
  let label := v ++ le 4 i ++ le 4 l
  let c := xor m (T.prf k (ascii "pad") label)
  c ++ .ofFn (mac k (ascii "link") (label ++ str8 c))
def opened (k v : Bytes) (i l : ℕ) (x : Bytes) : Except Abort Bytes :=
  let label := v ++ le 4 i ++ le 4 l
  let c := x.take (x.length - 32)
  if x.length < 32 then .error .Malformed else
  if x.drop (x.length - 32) ≠ .ofFn (mac k (ascii "link") (label ++ str8 c)) then .error .Link else
  .ok (xor c (T.prf k (ascii "pad") label))
/-- A message as it travels: the name n of the pair key comes first, unless it is zero. -/
def sealedAs (k n v : Bytes) (i l : ℕ) (m : Bytes) : Bytes :=
  (if n = List.replicate 64 0 then [] else n) ++ sealed T mac k v i l m
def openedAs (k n v : Bytes) (i l : ℕ) (x : Bytes) : Except Abort Bytes :=
  if n = List.replicate 64 0 then opened T mac k v i l x else
  if x.take 64 ≠ n then .error .Link else opened T mac k v i l (x.drop 64)
def slotOf (kd x : Bytes) : Bytes := .ofFn (T.view (ascii "slot") (kd ++ str8 x))
def nextView (v : Bytes) (slots : List (Option Bytes)) : Bytes :=
  .ofFn (T.view (ascii "V") (v ++ slots.flatMap fun s => s.elim [0] (1 :: ·)))
def placeOf : adder.Role → ℕ | .Dealer => 0 | .First => 1 | .Second => 2
/-- The place of the slot from role x to role y. -/
def slotAt (x y : ℕ) : ℕ := 2 * x + if y < x then y else y - 1
/-- A message from the role in place l is due in the delivery after reply r, with E exchanges. -/
def Due (role : adder.Role) (attempts : Bool) (E r l : ℕ) : Prop := match role, l with
  | .Dealer, 1 | .Dealer, 2 => r = E + 1
  | .First, 0 => r = E + 1 ∨ r = E + 2
  | .First, 2 => 1 ≤ r ∧ r ≤ E + 3 ∨ attempts ∧ (r = E + 4 ∨ r = E + 6)
  | .Second, 0 => r ≤ E + 2
  | .Second, 1 => 1 ≤ r ∧ r ≤ E + 3 ∨ attempts ∧ r = E + 5
  | _, _ => False
/-- A delivery opens if its slots name what the party sent and what it receives, and each message is due, carries the name
of its key, and is authentic. -/
def opens (k : keys.Keys) (r : party.Run) (d : Carried) : Except Abort (List Bytes) :=
  let me := placeOf r.role
  let kd := bytes k.kd.val
  if d.1[me]! ≠ none then .error .Link else (List.range 3).mapM fun l => if l = me then .ok [] else
    if d.2[slotAt me l]! ≠ (r.sent.val[l]!).map (fun x => slotOf T kd (bytes x.val)) ∨
      d.2[slotAt l me]! ≠ (d.1[l]!).map (slotOf T kd) ∨
      ¬ ((d.1[l]!).isSome ↔ Due r.role (listing r.session).attempts r.exchanges.val r.round.val l) then .error .Link else
    let other := (r.parties.val[l]!).val
    (d.1[l]!).elim (.ok []) (openedAs T mac (bytes (k.pair.val[other]!).val) (bytes (k.names.val[other]!).val)
      (bytes r.view.val) other r.me.val)
/-- The bytes of a reply to the request rq. -/
def replyBytes (kd rq : Bytes) (out : List (Option Bytes)) (report : List Bytes) (σ : Option Bytes) (done : Bool) : Bytes :=
  let string (x : Option Bytes) : Bytes := x.elim [0] fun y => 1 :: (le 4 y.length ++ y)
  .ofFn (T.view (ascii "answers") (kd ++ str8 rq)) ++ out.flatMap string ++ le 4 report.length ++ report.flatten ++
    string σ ++ [if done then 1 else 0]

/-- V₀: the hash of the key's digest, μ and the session with an empty message. -/
def firstView (kd mu : Bytes) (s : Listing) : Bytes := .ofFn (T.view (ascii "V0") (kd ++ mu ++ str8
  ([if s.attempts then 1 else 0, .ofNat 256 s.plan, .ofNat 256 s.D, .ofNat 256 s.E₁, .ofNat 256 s.E₂] ++ le 4 0 ++
    le 4 s.items.length ++ s.items.flatMap fun x => le 4 x.1 ++ le 4 x.2)))
/-- The one-time MAC on x under the seed k and the view v: Σ x_j Δ^(B + 2 - j) + L Δ + β over the B blocks of 32 bytes and the
length L, with Δ and β the first two draws of the stream. -/
def etaTag (k v x : Bytes) : Bytes :=
  let f := T.prf k (ascii "eta-mac") v
  let Δ := Nunatak.fieldAt (Mldsa.read f 0 32) 0
  let sum := (List.range ((x.length + 31) / 32)).foldl (fun s j => (s + Nunatak.fieldAt x (32 * j)) * Δ) 0
  Nunatak.fieldBytes ((sum + Nunatak.gfOf x.length) * Δ + Nunatak.fieldAt (Mldsa.read f 32 32) 0)
/-- Words as bytes, least byte first. -/
def wordBytes (w : List U64) : Bytes := w.flatMap (le 8 ·.val)
/-- A set of key tags as bytes, 27 for each tag, at place 256 p + c. -/
def setBytes (U : Poly → Fin 256 → Tag) : Bytes :=
  (highs ++ lows).flatMap fun p => (List.finRange 256).flatMap fun c => Nunatak.tagBytes (U p c)
/-- The parts of a run that rounds before the rounding may change. -/
def Early (r r' : party.Run) : Prop := r' = { r with
  adder := r'.adder, top_view := r'.top_view, other_pair := r'.other_pair,
  other_coins := r'.other_coins, other_view := r'.other_view, dealer_pair := r'.dealer_pair,
  dealer_coins := r'.dealer_coins, eta_mac := r'.eta_mac, dealer_tags := r'.dealer_tags, done := r'.done }

/-! ## The claims -/

variable (O : Oracles) (K : Keys)
/-- **A round.** The run's parties are below 4, its rounds are counted below 2^32, and messages have under 2^30 bytes. -/
structure Rounds [nunatak_stateless.Ext] (e : Party) (k : keys.Keys) : Prop where
  opens : ∀ r d x, IsCarried d x → (∀ j < 3, (r.parties.val[j]!).val < 4) → r.exchanges.val < 2 ^ 32 →
    (∀ m ∈ x.1, ∀ y ∈ m, y.length < 2 ^ 30) → (∀ m ∈ r.sent.val, ∀ y ∈ m, y.val.length < 2 ^ 31) →
    party.Run.open_delivery r k d ⦃ y =>
      Gives y (opens T O.mac k r x) fun p z => p.val.map (bytes ·.val) = z ⦄
  /-- A session starts on keys that fit it, under its first view, in the role of the party, with the exchanges of its plan. -/
  begins : ∀ s l r reply, party.Run.start k s l = ok (.Ok (r, reply)) → let z := listing s
    r.session = s ∧ z.Valid ∧ r.me.val = e ∧ r.parties = s.roles ∧ (s.roles.val[placeOf r.role]!).val = e ∧
    bytes r.mu.val = muOf H (.of K.a K.t) z.msg ∧ bytes r.view.val = firstView T K.Z.kd (bytes r.mu.val) z ∧
    r.exchanges.val = (if z.plan = 1 then 3 else if z.attempts then 5 else 6) ∧ r.round.val = 0 ∧ r.sent = reply.out ∧
    r.words.val = z.items.length * (if z.attempts then 24 else 20) ∧ r.report.val = [] ∧ r.signature = none ∧ r.done = false ∧
    K.Fits z e
  /-- Reply 0 holds the dealer's halves for E₂ alone, and the dealer's run holds the pieces on which it makes tags (Deals). -/
  first : ∀ s (l : Slice link.Given) l', List.Forall₂ IsOffered l.val l' → party.Run.start k s l ⦃ y => ∀ r reply,
    y = .Ok (r, reply) → let z := listing s
    reply.report.val = [] ∧ reply.signature = none ∧ reply.done = false ∧
    (r.role ≠ .Dealer → reply.out.val = [none, none, none]) ∧ (r.role = .Dealer →
      (∃ a a' u, adder.Adder.deal_round a r.view = ok a' ∧ adder.Adder.dealt a' = ok (u, r.adder) ∧
        reply.out.val.map (·.map (bytes ·.val)) = [none, none, some (sealedAs T O.mac (bytes (k.pair.val[z.E₂]!).val)
          (bytes (k.names.val[z.E₂]!).val) (bytes r.view.val) e z.E₂ (wordBytes u.val))]) ∧
      ∀ W : Party, W ≠ e → z.attempts → let L := setting O K z W 0 0 0
        List.Forall₂ (fun (h : party.NonceHeld) ν => h.nu.val = ν.val ∧
          Below q (h.xi.val[W.val]!).val fun i => ((L.X ν W i).val : Fq)) r.nonces.val L.nonces ∧
        List.Forall₂ (fun (v : Std.Array (alloc.vec.Vec U32) 4#usize) i =>
          Below q (v.val[W.val]!).val (itemPart K.a.2 (L.X i.1 W) (L.P i W)).low) r.xi2.val L.items) ⦄
  /-- The dealer starts each valid session that its keys fit. -/
  leads : ∀ s (l : Slice link.Given) l', List.Forall₂ IsOffered l.val l' → (listing s).Valid → e.val = (listing s).D →
    K.Fits (listing s) e → party.Run.start k s l ⦃ y => ∃ x, y = .Ok x ⦄
  /-- Up to the rounding, a round changes the adder, the state of the proofs, the dealt tags and the dealer's end alone. The
  dealt tags change after reply E + 1 alone, and the view of the top masks after reply E alone. -/
  early : ∀ r p v y r', (party.Run.dealer_round r k p = ok (y, r') → Early r r' ∧ r'.dealer_tags = r.dealer_tags ∧
      (r.round ≠ r.exchanges → r'.top_view = r.top_view)) ∧
    (r.round.val ≤ r.exchanges.val + 2 → party.Run.evaluator_round r k p v = ok (y, r') → Early r r' ∧ r'.done = r.done ∧
      (r.round.val ≠ r.exchanges.val + 1 → r'.dealer_tags = r.dealer_tags) ∧
      (r.round ≠ r.exchanges → r'.top_view = r.top_view))
  /-- After reply E the view of the top masks is the round's view. The dealer's messages then hold the MAC on each evaluator's
  halves under the seed that it lacks, just before its tags. -/
  tops : ∀ r p v o r', r.round = r.exchanges → r.exchanges.val ≠ 0 →
    (party.Run.evaluator_round r k p v = ok (.Ok o, r') → r'.top_view = r.view) ∧
    (party.Run.dealer_round r k p = ok (.Ok o, r') → r'.top_view = r.view ∧ ∀ (j : Usize) h, j.val < 2 →
      adder.Adder.eta_of r'.adder j = ok h → h.val.length < 2 ^ 20 →
      let (P, W) := (r.parties.val[j.val + 1]!, r.parties.val[2 - j.val]!)
      ∃ x t : List U8, (if (listing r.session).attempts then ∃ u, party.Run.dealer_tags_for r k P W = ok u ∧ t = u.val
        else t = []) ∧ bytes (o.1.val[j.val + 1]!).val =
          bytes x ++ etaTag T (bytes (k.seeds.val[P.val]!).val) (bytes r.view.val) (wordBytes h.val) ++ bytes t)
  /-- In reply E + 1 the dealer's messages end with its tags for each evaluator. -/
  deals : ∀ r p o r' t₁ t₂, r.round = r.exchanges → (listing r.session).attempts = true →
    party.Run.dealer_round r k p = ok (.Ok o, r') →
    party.Run.dealer_tags_for r k r.parties.val[1]! r.parties.val[2]! = ok t₁ →
    party.Run.dealer_tags_for r k r.parties.val[2]! r.parties.val[1]! = ok t₂ →
    t₁.val <:+ (o.1.val[1]!).val ∧ t₂.val <:+ (o.1.val[2]!).val
  /-- In reply E + 1 of a session for attempts, an evaluator whose pair key with the dealer has a name ends its message to the
  dealer with the hash of the view of this reply and of the key tags with which it proves in steps 6 to 8. -/
  binds : ∀ r p v o r' g w1 dealt, let s := listing r.session; let L := setting O K s e g w1 dealt
    Begun s L r → K.Fits s e → s.attempts = true → K.M.named e s.D ≠ List.replicate 64 0 → r.exchanges.val ≠ 0 →
    r.round = r.exchanges → party.Run.evaluator_round r k p v = ok (.Ok o, r') → o.2.val[0]! = true ∧
      .ofFn (T.view (ascii "held-set") (bytes r.view.val ++ setBytes L.U)) <:+ bytes (o.1.val[0]!).val
  /-- The dealer's round passes only if this message has 352 bytes, or 288 in a session for nonces or under a key with no
  name. By reading, the code does not test the hash; no claim says what the dealer's verdict reads. -/
  takes : ∀ r (p : Std.Array (alloc.vec.Vec U8) 3#usize) o r', r.round.val = r.exchanges.val + 1 →
    party.Run.dealer_round r k p = ok (.Ok o, r') → ∀ j ∈ [1, 2], (p.val[j]!).val.length =
      if (listing r.session).attempts = true ∧ bytes (k.names.val[(r.parties.val[j]!).val]!).val ≠ List.replicate 64 0
      then 352 else 288
  /-- An evaluator takes its tags from the end of the dealer's message, each value below q. -/
  hears : ∀ r (p : Std.Array (alloc.vec.Vec U8) 3#usize) v o r', r.role ≠ .Dealer → r.exchanges.val ≠ 0 →
    r.round.val = r.exchanges.val + 1 → (listing r.session).attempts = true →
    party.Run.evaluator_round r k p v = ok (.Ok o, r') → ∃ τ : List Tag, List.Forall₂ Nunatak.IsTag r'.dealer_tags.val τ ∧
      τ.length = 6 * r.session.items.val.length + 5 * r.nonces.val.length ∧
      τ.flatMap Nunatak.tagBytes <:+ bytes (p.val[0]!).val
  /-- An evaluator stops after reply E + 2 if a verdict fails, and after reply E + 3 if the other's halves are refused. -/
  waits : ∀ r (p : Std.Array (alloc.vec.Vec U8) 3#usize) v, r.role ≠ .Dealer → r.exchanges.val ≠ 0 → r.exchanges.val < 2 ^ 32 →
    (r.round.val = r.exchanges.val + 2 → ∀ a r', party.Run.verdicts r k p = ok (.Err a, r') →
      party.Run.evaluator_round r k p v = ok (.Err a, r')) ∧
    (r.round.val = r.exchanges.val + 3 → ∀ y r',
      party.Run.unmask r k (p.val[if r.role = .First then 2 else 1]!).deref = ok (y, r') → Early r r' ∧ r'.done = r.done ∧
      r'.dealer_tags = r.dealer_tags ∧ ∀ a, y = .Err a → party.Run.evaluator_round r k p v = ok (.Err a, r'))
  /-- Both proofs pass: each pair comes with the hash of the coins that were used, and meets u v = z₁ + z₂. -/
  verdicts : ∀ r (p : Std.Array (alloc.vec.Vec U8) 3#usize), r.other_coins.val.length < 2 ^ 30 →
    r.dealer_coins.val.length < 2 ^ 30 → let d := bytes (p.val[0]!).val
    let o := bytes (p.val[if r.role = .First then 2 else 1]!).val
    party.Run.verdicts r k p = ok (if d.length ≠ 128 ∨ o.length ≠ 128 then .Err .Malformed else
      if (d.drop 64 = .ofFn (T.view (ascii "verdict") (K.Z.kd ++ bytes r.other_view.val ++ str8 (bytes r.other_coins.val))) ∧
          Nunatak.fieldAt d 0 * Nunatak.gf r.other_pair.1 = Nunatak.fieldAt d 32 + Nunatak.gf r.other_pair.2) ∧
        o.drop 64 = .ofFn (T.view (ascii "coins-used") (K.Z.kd ++ str8 (bytes r.dealer_coins.val))) ∧
          Nunatak.gf r.dealer_pair.1 * Nunatak.fieldAt o 0 = Nunatak.gf r.dealer_pair.2 + Nunatak.fieldAt o 32
      then .Ok () else .Err .Proof, r)
  /-- The other's halves of the top masks are taken only at their length and with the dealer's MAC on them. -/
  masks : ∀ r (x : Slice U8) y r', x.val.length < 2 ^ 30 → party.Run.unmask r k x = ok (y, r') →
    let n := 8 * (r.adder.plan.top.val * r.words.val)
    let seed := k.seeds.val[(r.parties.val[if r.role = .First then 2 else 1]!).val]!
    (x.val.length ≠ n + 32 → y = .Err .Malformed) ∧ (x.val.length = n + 32 →
      (bytes x.val).drop n ≠ etaTag T (bytes seed.val) (bytes r.top_view.val) ((bytes x.val).take n) → y = .Err .Tag)
  done : ∀ r d, r.done = true → party.Run.step r k d = ok (.Err .Order, r)
  shut : ∀ r d a, r.done = false → party.Run.open_delivery r k d = ok (.Err a) → party.Run.step r k d = ok (.Err a, r)
  /-- The role's part runs on the opened messages under the next view, and its messages, facts and signature go out. -/
  step : ∀ r d x p v y r₁ told, r.done = false → IsCarried d x → party.Run.open_delivery r k d = ok (.Ok p) →
    bytes v.val = nextView T (bytes r.view.val) x.2 →
    (if r.role = .Dealer then party.Run.dealer_round { r with view := v } k p
      else party.Run.evaluator_round { r with view := v } k p r.view) = ok (y, r₁) →
    (∀ o, y = .Ok o → r₁.me.val = e ∧ (∀ j < 3, (r₁.parties.val[j]!).val < 4) ∧ r₁.round.val < 2 ^ 32 ∧
      List.Forall₂ IsTold r₁.report.val told ∧ told.length < 2 ^ 20 ∧ ∀ m ∈ o.1.val, m.val.length < 2 ^ 30) →
    party.Run.step r k d ⦃ z r' => match y, z with
      | .Err a, .Err b => a = b ∧ r' = r₁
      | .Ok o, .Ok reply => reply.out = r'.sent ∧ reply.out.val.map (·.map (bytes ·.val)) = (List.range 3).map (fun l =>
          let w := (r₁.parties.val[l]!).val
          if o.2.val[l]! then some (sealedAs T O.mac (bytes (k.pair.val[w]!).val) (bytes (k.names.val[w]!).val)
            (bytes r₁.view.val) e w (bytes (o.1.val[l]!).val)) else none) ∧
        List.Forall₂ (fun (x : link.Reported) f => IsTold x.fact f ∧ reportBytes x f.bytes = K.report (bytes r₁.mu.val) e f)
          reply.report.val (told.drop r₁.reported_until.val) ∧ reply.done = r₁.done ∧
        reply.signature = (if r₁.done then r₁.signature else none) ∧ r'.round.val = r₁.round.val + 1 ∧
        r' = { r₁ with
          round := r'.round, sent := r'.sent, reported_until := r₁.report.len,
          signature := if r₁.done then none else r₁.signature }
      | _, _ => False ⦄
  /-- After the rounding, an evaluator records g, or prepares its attempts, and E₂ sends step 6. -/
  rounded : ∀ r (p : Std.Array (alloc.vec.Vec U8) 3#usize) v h r₁, r.role ≠ .Dealer → r.exchanges.val < 2 ^ 32 →
    r.round.val = r.exchanges.val + 3 →
    party.Run.unmask r k (p.val[if r.role = .First then 2 else 1]!).deref = ok (.Ok h, r₁) →
    party.Run.evaluator_round r k p v = if (listing r.session).attempts then do
        let r₂ ← party.Run.prepare_attempts r₁ k h.deref
        let m ← (if r.role = .First then ok (alloc.vec.Vec.new U8) else party.Run.step_six r₂ k)
        ok (.Ok (.make 3#usize [.new U8, m, .new U8], .make 3#usize [false, r.role ≠ .First, false]), r₂)
      else do
        let r₂ ← party.Run.record_roundings r₁ h.deref
        ok (.Ok (.make 3#usize [.new U8, .new U8, .new U8], .make 3#usize [false, false, false]), { r₂ with done := true })
  /-- The last three rounds of a session for attempts are steps 7, 8 and 9, at the evaluator that speaks. -/
  late : ∀ r (p : Std.Array (alloc.vec.Vec U8) 3#usize) v, (listing r.session).attempts = true → r.exchanges.val < 2 ^ 32 →
    let none₃ : Std.Array (alloc.vec.Vec U8) 3#usize := .make 3#usize [.new U8, .new U8, .new U8]
    (r.role = .First → r.round.val = r.exchanges.val + 4 → party.Run.evaluator_round r k p v = do
      let (y, r') ← party.Run.step_seven r k (p.val[2]!).deref
      ok (match y with
        | .Ok m => .Ok (.make 3#usize [.new U8, .new U8, m], .make 3#usize [false, false, true]) | .Err a => .Err a, r')) ∧
    (r.role = .Second → r.round.val = r.exchanges.val + 5 → party.Run.evaluator_round r k p v = do
      let (y, r') ← party.Run.step_eight r k (p.val[1]!).deref
      ok (match y with
        | .Ok m => (.Ok (.make 3#usize [.new U8, m, .new U8], .make 3#usize [false, true, false]), { r' with done := true })
        | .Err a => (.Err a, r'))) ∧
    (r.role = .First → r.round.val = r.exchanges.val + 6 → party.Run.evaluator_round r k p v = do
      let (y, r') ← party.Run.step_nine r k (p.val[2]!).deref
      ok (match y with
        | .Ok _ => (.Ok (none₃, .make 3#usize [false, false, false]), { r' with done := true }) | .Err a => (.Err a, r'))) ∧
    (r.role = .Second ∧ r.round.val = r.exchanges.val + 4 ∨ r.role = .First ∧ r.round.val = r.exchanges.val + 5 →
      party.Run.evaluator_round r k p v = ok (.Ok (none₃, .make 3#usize [false, false, false]), r))

/-- The rounds of a replay, in order. -/
def through [nunatak_stateless.Ext] (k : keys.Keys) :
    List link.Delivery → party.Run × link.Reply → Result (core.result.Result (party.Run × link.Reply) Abort)
  | [], y => ok (.Ok y)
  | d :: l, y => do
    let (z, r) ← party.Run.step y.1 k d
    match z with
    | .Ok reply => through k l (r, reply)
    | .Err a => ok (.Err a)
/-- The run and the reply that a request asks for. A start or a replay does not read the cache. -/
def asked [nunatak_stateless.Ext] (x : party.Party) : link.Request → Result (core.result.Result (party.Run × link.Reply) Abort)
  | .Start s l => party.Run.start x.keys s l.deref
  | .Replay s l ds => do
    let y ← party.Run.start x.keys s l.deref
    match y with
    | .Ok y => through x.keys ds.val y
    | .Err a => ok (.Err a)
  | .Next v d => match x.cache with
    | none => ok (.Err .Cache)
    | some r => if bytes v.val ≠ nextView T (bytes r.view.val) (d.slots.val.map (·.map (bytes ·.val))) ∨ r.done then
        ok (.Err .Cache) else through x.keys [d] (r, ⟨v, .make 3#usize [none, none, none], .new _, none, false⟩)
/-- The message that the caller must have approved. -/
def names (x : party.Party) : link.Request → Option Bytes
  | .Start s _ | .Replay s _ _ => some (bytes s.message.val)
  | .Next .. => x.cache.map fun r => bytes r.session.message.val
/-- **An answer** under the caller's context and message, which form the approved bytes ap, given the run and reply y that its
request asks for. A run that has ended is not kept. -/
def Answers [nunatak_stateless.Ext] : Prop := ∀ (x : party.Party) (rq ctx msg : Slice U8), rq.val.length < 2 ^ 40 →
  (readAsked (bytes rq.val) = none → party.Party.answer x rq ctx msg = ok (.Err .Malformed, x)) ∧
  ∀ req, link.Request.decode rq = ok (.Ok req) →
    (formed (bytes ctx.val) (bytes msg.val) = none → party.Party.answer x rq ctx msg = ok (.Err .Unapproved, x)) ∧
    ∀ ap ∈ formed (bytes ctx.val) (bytes msg.val),
    ((∃ m ∈ names x req, m ≠ ap) → party.Party.answer x rq ctx msg =
      ok (.Err (match req with | .Next .. => .Cache | _ => .Unapproved), x)) ∧
    ∀ y, (∀ m ∈ names x req, m = ap) → asked T x req = ok y → match y with
      | .Err a => party.Party.answer x rq ctx msg = ok (.Err a, if a = .Cache ∧ req matches .Next .. then x else ⟨x.keys, none⟩)
      | .Ok (r, reply) => ∀ told, List.Forall₂ (fun (z : link.Reported) f => IsTold z.fact f) reply.report.val told →
        told.length < 2 ^ 20 → (∀ o ∈ reply.signature :: reply.out.val, ∀ m ∈ o, m.val.length < 2 ^ 31) →
        party.Party.answer x rq ctx msg ⦃ z x' => x' = ⟨x.keys, if r.done then none else some r⟩ ∧ ∃ b, z = .Ok b ∧ bytes b.val =
          replyBytes T (bytes x.keys.kd.val) (bytes rq.val) (reply.out.val.map (·.map (bytes ·.val)))
            (List.zipWith (fun z f => reportBytes z f.bytes) reply.report.val told) (reply.signature.map (bytes ·.val))
            reply.done ⦄

/-- **A named answer** is the answer, and a refusal comes with the digest of the request. -/
def NamedAnswers [nunatak_stateless.Ext] : Prop := ∀ (x : party.Party) (rq ctx msg : Slice U8) y x', rq.val.length < 2 ^ 40 →
  party.Party.answer x rq ctx msg = ok (y, x') → ∃ d : Std.Array U8 64#usize,
    bytes d.val = .ofFn (T.view (ascii "answers") (bytes x'.keys.kd.val ++ str8 (bytes rq.val))) ∧
    party.Party.answer_named x rq ctx msg = ok (match y with | .Ok b => .Ok b | .Err a => .Err ⟨a, d⟩, x')
/-- The number in the n bytes of b at place a, least byte first. -/
def numberAt (b : List U8) (a n : ℕ) : ℕ := number (bytes ((b.drop a).take n))
/-- Mark k of stored keys: the flags of missing pair keys, then a form for each other party. The short form, of 258,885
bytes, stores none and has the marks of whole keys. -/
def markAt (b : List U8) (k : ℕ) : ℕ := if b.length = 258885 then (if k = 0 then 0 else 4) else numberAt b (b.length - 72 + k) 1
/-- The stored name of the pair key with party l, which is zero in the short form. -/
def nameAt (b : List U8) (l : ℕ) : Bytes :=
  if b.length = 258885 then List.replicate 64 0 else bytes ((b.drop (b.length - 328 + 64 * l)).take 64)
/-- The end of the sets of key tags for the first n other parties. Form 0 stores no set, form 3 two, and the others one. -/
def setsEnd (b : List U8) (n : ℕ) : ℕ :=
  30721 + 76032 * ∑ k ∈ range n, if markAt b (1 + k) = 0 then 0 else if markAt b (1 + k) = 3 then 2 else 1
/-- The place of w among the parties other than me. -/
def rank (me w : ℕ) : ℕ := if w ≤ me then w else w - 1
/-- Where party me stores its key tags for the verifier w from the giver g, if it holds them: form 1 holds the lower giver's
set, 2 the higher giver's, 3 both, lower first, and 4 one set for both. -/
def setAt (b : List U8) (me w g : ℕ) : Option ℕ :=
  let form := markAt b (1 + rank me w)
  let lower := 2 * g + me + w < 6
  if w = me ∨ g = me ∨ g = w ∨ form = 0 ∨ form = 1 ∧ ¬ lower ∨ form = 2 ∧ lower then none
  else some (setsEnd b (rank me w) + if form = 3 ∧ ¬ lower then 76032 else 0)
/-- The version r of stored keys does not lie above the version of the rules that the code holds. -/
def NoLater [nunatak_stateless.Ext] (r : U32) : Prop := ∀ v, oracle.RULES = ok v → r.val ≤ v.val
/-- The bytes b store the keys k. They have the length that their marks give, end with the digest of their other bytes, and
hold each field of k, in its range, under no later version of the rules. The seed and piece at the party's own place are empty. A pair key is zero exactly where the
party holds none, and so is its name in the long form. The public key is expanded from pk, whose t₁ fits t₀. -/
def Stores [nunatak_stateless.Ext] (b : List U8) (k : keys.Keys) : Prop :=
  let n := b.length; let me := k.me.val
  (n = 258885 ∨ n = setsEnd b 3 + 328) ∧ markAt b 0 < 16 ∧ (∀ i < 3, markAt b (1 + i) ≤ 4) ∧
  (∀ (p s : Slice U8) d, bytes p.val = ascii "stored-keys" → s.val = b.take (n - 64) →
    oracle.view_at k.rules p s = ok d → d.val = b.drop (n - 64)) ∧
  (k.rules.val = numberAt b (n - 68) 4 ∧ NoLater k.rules) ∧
  (∀ x ∈ (k.seeds.val[me]!).val, x.val = 0) ∧ (k.pieces.val[me]!).val = [] ∧ k.lacks.val[me]! = false ∧
  me = (b[0]!).val ∧ me < 4 ∧
  k.kd.val = (b.drop 1).take 64 ∧ k.cookie.val = (b.drop 321).take 32 ∧ k.pk.val = (b.drop 353).take 1952 ∧
  mldsa.verify.PublicKey.expand .MlDsa65 k.pk.deref = ok (some k.public) ∧
  (k.t0.val.length = 1536 ∧ ∀ i < 1536, (k.t0.val[i]!).val = 4096 - (numberAt b (2305 + 2 * i) 2 : ℤ) ∧
    numberAt b (2305 + 2 * i) 2 < 8192 ∧ let t := 8192 * (Nunatak.bitsAt 10 (bytes k.pk.val) 32 i : ℤ) + (k.t0.val[i]!).val
    0 ≤ t ∧ t < q) ∧
  ∀ j < 4, (k.seeds.val[j]!).val = (b.drop (65 + 32 * j)).take 32 ∧ (k.pair.val[j]!).val = (b.drop (193 + 32 * j)).take 32 ∧
    k.lacks.val[j]! = (markAt b 0).testBit j ∧ bytes (k.names.val[j]!).val = nameAt b j ∧
    ((∀ x ∈ (k.pair.val[j]!).val, x.val = 0) ↔ j = me ∨ k.lacks.val[j]!) ∧
    (n ≠ 258885 → (nameAt b j = List.replicate 64 0 ↔ j = me ∨ k.lacks.val[j]!)) ∧
    (j ≠ me → (k.pieces.val[j]!).val.length = 2816 ∧ ∀ i < 2816, let x := ((k.pieces.val[j]!).val[i]!).val
      x = numberAt b (5377 + 8448 * rank me j + 3 * i) 3 ∧ x < q) ∧
    ∀ g < 4, let u := ((k.key_tags.val[j]!).val[g]!).val
      match setAt b me j g with
      | none => u = []
      | some a => u.length = 2816 ∧ ∀ i < 2816, ∀ r < 9, let x := ((u[i]!).val[r]!).val
        x = numberAt b (a + 27 * i + 3 * r) 3 ∧ x < q
/-- **Stored keys.** decode gives the keys that the bytes store, and refuses bytes that store none. A party starts from them
with no cache. -/
def Decodes [nunatak_stateless.Ext] : Prop := ∀ b : Slice U8, keys.Keys.decode b ⦃ y =>
  party.Party.decode b = ok (match y with | .Ok k => .Ok ⟨k, none⟩ | .Err a => .Err a) ∧ match y with
  | .Err a => a = .Key ∧ ∀ k, ¬ Stores b.val k
  | .Ok k => Stores b.val k ⦄
/-- **Encoding.** Keys come back from their encoding if they came from decode, or if they hold a key of the model under no later
version, with pk and its expansion, nothing at places that name no other party or giver, and zero pair keys and names exactly
where none is held. -/
def Encodes [nunatak_stateless.Ext] : Prop := ∀ k, (∃ b, keys.Keys.decode b = ok (.Ok k)) ∨ (∃ K e, HoldsKeys K e k ∧
    NoLater k.rules ∧ bytes k.pk.val = (PK.of K.a K.t).encode ∧ mldsa.verify.PublicKey.expand .MlDsa65 k.pk.deref = ok (some k.public) ∧
    (∀ x ∈ (k.seeds.val[e.val]!).val, x.val = 0) ∧ (k.pieces.val[e.val]!).val = [] ∧ k.lacks.val[e.val]! = false ∧
    ∀ j : ℕ, j < 4 → (∀ g : ℕ, g < 4 → j = e.val ∨ g = e.val ∨ g = j → ((k.key_tags.val[j]!).val[g]!).val = []) ∧
      ((∀ x ∈ (k.pair.val[j]!).val, x.val = 0) ↔ j = e.val ∨ k.lacks.val[j]!) ∧
      (bytes (k.names.val[j]!).val = List.replicate 64 0 ↔ j = e.val ∨ k.lacks.val[j]!)) →
  keys.Keys.encode k ⦃ c => keys.Keys.decode c.val.deref = ok (.Ok k) ⦄

/-- The states of a party: from stored keys that decode, through answers on any bytes. -/
inductive Reached [nunatak_stateless.Ext] : party.Party → Prop
  | decode {b x} : party.Party.decode b = ok (.Ok x) → Reached x
  | answer {x rq ctx msg y x'} : Reached x → rq.val.length < 2 ^ 40 → party.Party.answer x rq ctx msg = ok (y, x') → Reached x'
  | named {x rq ctx msg y x'} : Reached x → rq.val.length < 2 ^ 40 → party.Party.answer_named x rq ctx msg = ok (y, x') →
    Reached x'
  | forget {x} : Reached x → Reached ⟨x.keys, none⟩
/-- The states of a coordinator for the formatted message msg, after n calls on any replies. -/
inductive Steered [nunatak_stateless.Ext] (pk msg : Bytes) : ℕ → coordinator.Coordinator → Prop
  | new {p ctx m : Slice U8} {kd fresh plan live spare attempts order c} : bytes p.val = pk →
    formed (bytes ctx.val) (bytes m.val) = some msg → order.val.length < 2 ^ 20 →
    coordinator.Coordinator.new p kd ctx m fresh plan live spare attempts order = ok (.Ok c) → Steered pk msg 0 c
  | requests {n c l c'} : Steered pk msg n c → coordinator.Coordinator.requests c = ok (l, c') → Steered pk msg (n + 1) c'
  | take {n c e y b c'} : Steered pk msg n c → coordinator.Coordinator.take_named c e y = ok (b, c') → Steered pk msg (n + 1) c'
  | answer {n c e} {rq : Slice U8} {y b c'} : Steered pk msg n c → rq.val.length < 2 ^ 40 →
    coordinator.Coordinator.take c e rq y = ok (b, c') → Steered pk msg (n + 1) c'
  | cookie {n c e f x c'} : Steered pk msg n c → coordinator.Coordinator.file_cookie c e f x = ok c' → Steered pk msg (n + 1) c'
  | rekeyed {n c e d c'} : Steered pk msg n c → coordinator.Coordinator.rekeyed c e d = ok c' → Steered pk msg (n + 1) c'
/-- **No call fails to return**, and the coordinator reports only a signature that verifies. -/
structure Total [nunatak_stateless.Ext] : Prop where
  decode : ∀ b, party.Party.decode b ⦃ _ => True ⦄
  answer : ∀ x (rq ctx msg : Slice U8), Reached x → rq.val.length < 2 ^ 40 →
    party.Party.answer x rq ctx msg ⦃ _ => True ⦄ ∧ party.Party.answer_named x rq ctx msg ⦃ _ => True ⦄ ∧
    ∀ a, party.Party.stop_notice x rq a ⦃ _ => True ⦄
  /-- A reached state has the shapes and sizes that rounds and answers read, and a rounding has its range. -/
  kept : ∀ x, Reached x → ∀ r ∈ x.cache, r.me = x.keys.me ∧ (listing r.session).Valid ∧ r.parties = r.session.roles ∧
    1 ≤ r.exchanges.val ∧ r.exchanges.val ≤ 6 ∧ r.round.val ≤ r.exchanges.val + 7 ∧
    (∀ m ∈ r.sent.val, ∀ y ∈ m, y.val.length < 2 ^ 30) ∧ (∃ told, List.Forall₂ IsTold r.report.val told ∧ told.length ≤ 2 ^ 16) ∧
    ∀ b h r', r.role ≠ .Dealer → r.round.val = r.exchanges.val + 3 → party.Run.unmask r x.keys b = ok (.Ok h, r') →
      h.val.length = 64 * r.words.val ∧ ∀ y ∈ h.val, y.val < if (listing r.session).attempts then 16 else 8
  /-- A reached party holds keys of the model, and an evaluator's run at work meets the premises of the steps that come next. -/
  chains : ∀ x, Reached x → ∃ K e, K.Z.mac = O.mac ∧ HoldsKeys K e x.keys ∧ ∀ r ∈ x.cache, r.role ≠ .Dealer → r.done = false →
    r.signature = none ∧ K.Fits (listing r.session) e ∧ ∃ g, let s := listing r.session; let L := setting O K s e g; let E := r.exchanges.val
    if r.round.val ≤ E + 3 then Begun s (L 0 0) r ∧ r.report.val = [] ∧ r.other_coins.val.length ≤ 2 ^ 10 ∧
      r.dealer_coins.val.length ≤ 2 ^ 10 ∧ (E + 2 ≤ r.round.val → s.attempts → ∃ dealt, IsDealt (L 0 dealt) r.dealer_tags.val)
    else ∃ w1 dealt, if r.round.val = E + 4 ∨ r.role = .Second then r.round.val ≤ E + 5 ∧ Ready s (L w1 dealt) [] [] r
      else r.round.val ≤ E + 6 ∧ ∃ m z, (L w1 dealt).step7 m = .ok z ∧ Ready s (L w1 dealt) z.2.2 z.2.1 r
  replies : ∀ x rq req r reply, Reached x → link.Request.decode rq = ok (.Ok req) → asked T x req = ok (.Ok (r, reply)) →
    (∃ told, List.Forall₂ (fun (z : link.Reported) f => IsTold z.fact f) reply.report.val told ∧ told.length ≤ 2 ^ 16) ∧
    ∀ o ∈ reply.signature :: reply.out.val, ∀ m ∈ o, m.val.length < 2 ^ 31
  /-- A coordinator starts only on a context and a message that have a form, and on fresh bytes that are not all zero. No claim says that it keeps or uses these bytes. -/
  new : ∀ p kd ctx m fresh plan live spare attempts order,
    coordinator.Coordinator.new p kd ctx m fresh plan live spare attempts order ⦃ r => ∀ c, r = .Ok c →
      (formed (bytes ctx.val) (bytes m.val)).isSome ∧ bytes fresh.val ≠ List.replicate 32 0 ⦄
  calls : ∀ pk msg n c, Steered pk msg n c → n < 2 ^ 20 → coordinator.Coordinator.requests c ⦃ _ => True ⦄ ∧
    (∀ e y, coordinator.Coordinator.take_named c e y ⦃ _ => True ⦄) ∧ (∀ e (rq : Slice U8) y, rq.val.length < 2 ^ 40 →
      coordinator.Coordinator.take c e rq y ⦃ _ => True ⦄) ∧
    (∀ e f x, coordinator.Coordinator.file_cookie c e f x ⦃ _ => True ⦄) ∧
    ∀ e d, coordinator.Coordinator.rekeyed c e d ⦃ _ => True ⦄
  stops : (∀ s, link.Stop.encode s ⦃ _ => True ⦄) ∧ ∀ x, link.Stop.decode x ⦃ _ => True ⦄
  signed : ∀ pk msg n c σ, Steered pk msg n c → n ≤ 2 ^ 20 → c.status = .Signed σ →
    Fips204.verifyInternal Fips204.ml65 Fips204.real Mldsa.used pk msg (bytes σ.val) = some true
/-- The keys that the dealer gives for the key (a, s), read in order from the stream of its seed and tr: pieces 0 to 2, the
seeds, the pair keys and the cookie keys. Piece 3 is the rest of s, and kd hashes pk, t and all draws. One set of key tags
stands for both givers, and the marks are whole. -/
def dealt (rules : ℕ) (a : Rho × Mat) (s : Pair) (seed tr : Bytes) : Keys :=
  let f := T.prf seed (ascii "dealing") tr
  let drawn (j : ℕ) : KeyPiece := (fun i => Rule.modq.kept f 0 (2816 * j + i), fun i => Rule.modq.kept f 0 (2816 * j + 1280 + i))
  let piece (j : Party) := if j.val < 3 then drawn j else (modq s.1, modq s.2) - drawn 0 - drawn 1 - drawn 2
  let key (n : ℕ) := Mldsa.read f (Rule.modq.place f 0 8448 + 32 * n) 32
  let pair (i l : ℕ) := key (4 + (min i l * (7 - min i l) / 2 + (max i l - min i l - 1)))
  let draws := (List.finRange 4).flatMap fun j => (List.ofFn (piece j).1 ++ List.ofFn (piece j).2).flatMap (le 3 ·.val) ++
    key j ++ key (10 + j) ++ (List.range' (j + 1) (3 - j)).flatMap (pair j)
  let t := image a.2 s
  let kd := .ofFn (T.view (ascii "key-digest")
    ((PK.of a t).encode ++ (List.ofFn t).flatMap (le 4 ·.val) ++ .ofFn (T.view (ascii "dealer-draws") draws)))
  ⟨a, t, piece, (key ·), rules, fun P W _ => let y := O.lasting (key P) kd rules W; keyTags (y.1, y.2, 0) (piece W),
    ⟨O.mac, kd, (key <| 10 + ·), pair⟩, .whole⟩
/-- **The import** refuses a key whose length, matrix, size, t0 or tr is wrong, and a seed of zeros. Else the four encoded keys have the short
form, and decode to keys that hold the dealt values and the public key, and nothing at each party's own place (Decodes). A
party's keys do not decode if one of its pair keys was drawn as 32 zero bytes. -/
def Imports [nunatak_stateless.Ext] : Prop := ∀ (sk : Slice U8) (seed : Std.Array U8 32#usize),
  let x := Fips204.skDecode Fips204.ml65 (bytes sk.val)
  let a : Rho × Mat := (fix 32 x.rho, Fips204.toMat (Mldsa.matrixOf Fips204.ml65 Fips204.real Mldsa.used x.rho))
  let s : Pair := (centred (modq (Fips204.toVec x.s1)), centred (modq (Fips204.toVec x.s2)))
  keys.import sk seed ⦃ r => if sk.val.length = 4032 ∧ (Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used x.rho).isSome ∧
      size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ modq (low (image a.2 s)) = modq (Fips204.toVec x.t0) ∧
      Fips204.real.h (PK.of a (image a.2 s)).encode 64 = x.tr ∧ bytes seed.val ≠ List.replicate 32 0 then
    ∃ out v, r = .Ok out ∧ oracle.RULES = ok v ∧ let K := dealt T O v.val a s (bytes seed.val) x.tr
      ∀ e : Party, let b := (out.val.map (·.val))[e.val]!
        b.val.length = 258885 ∧ if ∃ j : Party, j ≠ e ∧ K.Z.pair e j = List.replicate 32 0 then
          keys.Keys.decode b.deref = ok (.Err .Key)
        else ∃ k, keys.Keys.decode b.deref = ok (.Ok k) ∧ HoldsKeys K e k ∧
          bytes k.pk.val = (PK.of a (image a.2 s)).encode
    else r = .Err .Key ⦄
/-- **The calls.** -/
def Calls : Prop := Words64 → ∀ [nunatak_stateless.Ext] (O : Oracles) (T : Streams), Runs O → Draws T →
  Answers T ∧ NamedAnswers T ∧ Decodes ∧ Encodes ∧ Total T O ∧ Imports T O ∧ ∀ K e k, K.Z.mac = O.mac → HoldsKeys K e k → Rounds T O K e k

end Refine.Stateless
