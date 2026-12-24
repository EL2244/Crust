import Refine.Nunatak.Statement.JoinedKmac
import Refine.Nunatak.Statement.KeygenBound
import Nunatak.Whole.Bound.Statement
/-!
# From key generation over the design's own links to a signature

The game of Statement.Joined, with key generation as in Statement.KeygenBound: the honest parties play the crate's public calls
new, round, bind, checked and finish under three fixed identity keys, round 0 has no authentication, and a reply of round 1 is bound
to its sender and not to its run. Each run holds one instance of each honest party. In its first stage the adversary starts runs,
delivers bytes, carries broadcasts across runs and opens any instance, which shows its fresh string, its coins of ML-KEM and, once
kept, its share and pair keys. It then names a pair, one instance of each honest party, from one run or from two. The pair
counts if, at that time, one of the two was given its own digest by the other and by the corrupt party in round 2 and is not
opened, and no opened instance heard the same three broadcasts in the same roles (Nunatak.Whole.Bound.Wins). The note of
this is also set where checked refuses a label or a length, which only helps the adversary. A win counts on a pair in a set J. What follows is the hand-over of
Statement.Joined on the shares of these two instances, which the second stage may not open. toBound runs the adversary once as a
forger of Nunatak.Whole.Bound.

**The terms.** Carried leaves three: the model's game, a forged MAC of signing, and the chance that an instance passes its check
on another instance than its one pair. Secure takes the first to stock ML-DSA-65, MLWE, ML-KEM and KMAC under one key, for each
pair in J of the n₁ runs of the first stage, and pays the binding twice. Linked takes the second to the MAC of signing, pair by pair, with its PRF
terms for F, which have content only as Statement.Joined says. SecurePrf joins them at KMAC under one key, as SecureOneKey does in
Statement.JoinedKmac, and pays the binding three times. The binding is n² / 2^255 for two equal fresh strings in the n runs of both stages, and the chance that
two instances in a written run of the model hash different bytes to one digest. The hash is any fixed function, which is SHA3-512
at the design's hashes. Statement.Collision takes that chance to a written finder of collisions, and no claim gives it a number. The one call hash::sid is a random table at the names of runs and
a fixed function at digests and at the names of pads.

**Sizes**, from those of Statement.JoinedLink. At m = b = 2^20, d = T = 2^30 and as many calls of each oracle, the terms of SecurePrf
that are numbers sum to 2^-167.5, 2^-103.5 and 2^-39.5 a pair at 2^64, 2^128 and 2^192 calls. For all pairs of n₁ = 2^20 runs this is
2^-127.5, 2^-63.5 and more than 1, and these terms alone reach 1 near 2^231.5 / n₁² calls. ML-KEM's failure adds 2^-133.8. **The
terms for the hard problems set the margin.** The stock term loses 40 bits, MLWE 67.6 or 68, IND-CCA of ML-KEM 41, the 62 n₁² PRF
terms under one key 46, and the MAC of signing under many keys 40. At 181 bits for a forgery and for MLWE, with the advantage
linear in the work (the heuristic of Nunatak.Whole.Bound), the first two leave 141 and 113 bits by hand, or 106 and 78
with the simulator's factor 2^35. So at n₁ = 2^20 the bound passes 1 below 2^128 calls. Statement.JoinedLate pays these two terms n₁
times. An adversary that fixes its pair ahead pays one pair. The sum in section 3 of proofs/nunatak.md bears no opened run, and pays n₁² on ML-KEM and on repeated strings alone
and the engine's error once. Each solver runs the adversary once and plays the 2 n - 2 other instances.
Statement.JoinedReads counts the queries of the PRF solvers at forgedPair and atPair.

**Ideal or left out.** The caller's authentication of a reply of round 1 is ideal: no term pays for a forged one, and the key
behind it does not leak. Statement.JoinedSigned pays for it. All runs have the same
three parties, numbers and identity keys, and round 2 takes replies of these runs alone, not those of an import, of another list
of keys or of the party itself. Each start draws a new fresh string and new coins, so a seed that is used twice, a repeated clock
and a restored copy are outside, and by hand, with one seed in two instances, an opening of one loses the key of the other. An opening shows
no own seed or secret of an identity, and the opened instance goes on as the protocol says. A pair that does not count when it is
named is no win, even if it counts later, and no batch runs between other instances. The other limits are those of
Statement.KeygenBound, Joined, JoinedLink and JoinedKmac, and of the model's Keygen.Bind and Whole.Bound. Witness/JoinedBound
reaches the hand-over on a pair of one run and of two, and plays no batch after it, so no control shows a forged MAC. It meets
Reads, and Witness/KeygenPublic meets AtKmac under unproved premises. With a constant digest the adversary takes the piece and the
pair key that it lacks on a pair that counts (Witness/JoinedBoundTaken), and so, by hand, the key.
-/
noncomputable section
namespace Refine.Nunatak.Joined.Bound
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Finset MeasureTheory
open _root_.Nunatak.Engine (B32)
open _root_.Nunatak.Engine.Keygen (Call Str32)
open _root_.Nunatak.Engine.Keygen.Bind (Note Unbound byFunction)
open _root_.Nunatak.Engine.Labels (kmac)
open _root_.Nunatak.Whole (Raw BothProg BatchReply Forger corrupt engineLoss played)
open _root_.Nunatak.Whole.Bytes (wired joint bytesAt others ByteProg keygenLoss)
open _root_.Nunatak.Whole.Bytes.Kmac (oneKeyLoss)
open _root_.Nunatak.Whole.Bound (paired pairAt Wins pairs onPair outside Kept)
open Refine.Nunatak.Keygen (kem field expandA str32 read64)
open Refine.Nunatak.Keygen.Bound (hashed)
open Refine.Nunatak.Keygen.Game (Seen padLength padName linkMac)
open Refine.Nunatak.Keygen.Linked (Identity Keyed)
open Refine.Nunatak.Engine.Exchange (padLen crateCode)
open Refine.Nunatak.Wire (world)
open Refine.Nunatak.Batch (the Books)
open Refine.Nunatak.Code (Output sigOf wins macWins)
open scoped BigOperators

/-- A call on the runs of key generation. -/
inductive Run (B : Keygen.Hashes)
  | start (roles : Roles)
  | deliver (k : ℕ) (i : Party) (z : Bytes) (src : Option ℕ)
  | oracle (z : Call field (kem B))
  /-- The draws of party i in run k, and its share and pair keys if it kept them. -/
  | opens (k : ℕ) (i : Party)
variable {B : Keygen.Hashes}
abbrev Run.Reply : Run B → Type
  | .start _ => Unit
  | .deliver .. => Option Bytes
  | .oracle z => z.Reply
  | .opens .. => Option ((Str32 × (Party → (kem B).Coins)) × Option (Seen × (Party → Bytes)))
abbrev Second (B : Keygen.Hashes) := Prog (Run B ⊕ Whole.Move) (Two Run.Reply Whole.Move.Reply)
/-- An adversary in two stages. The first names a pair by its number. -/
structure Adversary (B : Keygen.Hashes) where
  (σ : Type) (first : Prog (Run B) Run.Reply (ℕ × σ)) (rest : σ → Key → Bool → Second B Output)

/-! ## The game -/

variable (C : Keygen.Linked.Outside B) (D : Whole.Outside) (T : Keygen.Game.Tables B × Whole.Tables) (c : Party) (keys : Identity)
/-- The runs on the code, which read no record. An opening is refused at the instances that shut marks. -/
def runs (shut : ℕ → Party → Prop) : (m : Run B) → Keygen.Bound.World B → world.Prog (m.Reply × Keygen.Bound.World B)
  | .start ρ, w => Keygen.Bound.host c C T.1 (Classical.arbitrary (Prf B)) keys (.start ρ) w
  | .deliver k i z src, w => Keygen.Bound.host c C T.1 (Classical.arbitrary (Prf B)) keys (.deliver k i z src) w
  | .oracle z, w => pure (T.1 z, w)
  | .opens k i, w => if shut k i then pure (none, w) else (fun r => (r.1.map (·, (kept w.plain k i).map fun y =>
      ((bytes y.pk.val, nats y.t0.val, fun p => (nats (y.s1.val[p.val]!).val, nats (y.s2.val[p.val]!).val)),
        fun p => bytes (y.keys.val[p.val]!).val)), r.2)) <$>
      Keygen.Bound.host c C T.1 (Classical.arbitrary (Prf B)) keys (.opens k i) w
/-- The two instances of pair k. -/
def named (k j : ℕ) (i : Party) : Prop := j = pairAt c k i
/-- A win on a pair in J that counts. -/
abbrev Counts (J : Set ℕ) (y : ℕ × Prop) (N : List (Note (kem B))) : Prop := Wins c y N ∧ y.1 ∈ J
/-- A run on the code, and whether the adversary won on a pair in J. A call that did not return is a win. -/
def game (J : Set ℕ) (strong : Bool) (A : Adversary B) : world.Prog Prop := do
  let ((k, x), w) ← A.first.serve (runs C T c keys fun _ _ => False) ⟨[], false⟩
  if ¬ Counts c J (k, True) (w.runs.map (·.note)) then pure (w.broke = true) else
  match kept w.plain (pairAt c k (c + 1)) (c + 1), kept w.plain (pairAt c k (c + 2)) (c + 2) with
  | some u, some v => match the (OneKey c u v) with
    | none => pure True
    | some K => do
      let (o, w, s) ← (A.rest x (K.a, image K.a.2 K.s) true).serve (fun
        | .inl m, s => (fun r => (r.1, r.2, s.2)) <$> runs C T c keys (named c k) m s.1
        | .inr m, s => (fun r => (r.1, s.1, r.2)) <$> Whole.host D T.2 (corrupt c) K m s.2) (w, handOver c u v)
      pure (w.broke = true ∨ wins (corrupt c) K strong o s)
  | some y, none | none, some y => match the (Names y) with
    | none => pure True
    | some key => do
      let (o, w) ← (A.rest x key false).serve (fun
        | .inl m, w => runs C T c keys (named c k) m w
        | .inr m, w => pure (lonely T m, w)) w
      pure (w.broke = true ∨ mldsa.verify.verify_internal .MlDsa65 y.pk.deref o.msg o.sig ≠ ok false)
  | none, none => pure (w.broke = true)
/-- The chance of a win on the code: its mean from above over uniform tables. -/
def chance (J : Set ℕ) (strong : Bool) (A : Adversary B) : ℝ :=
  (⨅ (u : Keygen.Game.Tables B × Whole.Tables → ENNReal) (_ : Measurable u)
    (_ : ∀ T, .ofReal (world.Pr (game C D T c keys J strong A)) ≤ u T),
    ∫⁻ T, u T ∂(Measure.infinitePi fun z => (Call.law z).toMeasure).prod Whole.uniform).toReal

/-! ## The reduction to the model's game -/

abbrev Pairs (B : Keygen.Hashes) (c : Party) := paired field (kem B) padLen c
abbrev Above (B : Keygen.Hashes) := Keygen.Bound.Above B (Raw padLen)
def relay (shut : ℕ → Party → Prop) : (m : Run B) → List Keygen.Game.Note → Above B (m.Reply × List Keygen.Game.Note)
  | .start ρ, N => Keygen.Bound.relay c (.start ρ) N
  | .deliver k i z src, N => Keygen.Bound.relay c (.deliver k i z src) N
  | .oracle z, N => Keygen.Bound.relay c (.oracle z) N
  | .opens k i, N => if shut k i then pure (none, N) else (fun o => (o.map fun y => ((y.1.fresh, y.2), y.1.kept.map fun sh =>
      (((PK.of sh.key.1 sh.key.2).encode, .ofFn fun j => (modq (low sh.key.2) j).val, fun p => if p = i then ([], []) else
        (.ofFn fun j => ((sh.pieces p).1 j).val, .ofFn fun j => ((sh.pieces p).2 j).val)), fun p => str32 (y.1.keys p))), N)) <$>
      Keygen.Bound.askModel (.opens k i)
abbrev Batches (B : Keygen.Hashes) (c : Party) := BothProg (Pairs B c) gfField etaMac (.plain H expandA)
variable (mac : Mac)
/-- The second stage on pair k through the relays, with the books of batches and signing. -/
def second (k : ℕ) (p : Second B Output) (N : List Keygen.Game.Note) (key : Key) (both : Bool) :
    Batches B c (Output × List Keygen.Game.Note × Books) :=
  let R := Two (Pairs B c).RO (BatchReply gfField etaMac (.plain H expandA))
  p.serve (fun
    | .inl m, s => (fun r => (r.1, r.2, s.2)) <$> (relay c (named c k) m s.1).via fun y => call (R := R) (.inl y)
    | .inr m, s => (if both then (fun r => (r.1, s.1, r.2)) <$> Whole.relay (corrupt c) mac key m s.2
        else (·, s) <$> relayAlone c m).via fun y => call (R := R) (.inr y)) (N, Whole.noBooks)
/-- The forger of the model's game. It runs the adversary once. -/
def toBound (A : Adversary B) : Forger (Pairs B c) gfField etaMac (.plain H expandA) where
  σ := ℕ × A.σ × List Keygen.Game.Note
  first := (fun r => (r.1.1, r.1.1, r.1.2, r.2)) <$> A.first.serve (relay c fun _ _ => False) []
  rest x key both := (fun r => (bytes r.1.msg.val, sigOf (bytes r.1.sig.val))) <$>
    second c mac x.1 (A.rest x.2.1 key both) x.2.2 key both
variable (F : Prf B) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded)
abbrev Named (B : Keygen.Hashes) := Nunatak.Engine.Keygen.Bind.Adversary field (kem B) (Raw padLen) (ℕ × Prop)
/-- The chance of an event in the model's key generation, under the crate's bytes and digest. -/
def model (E : ℕ × Prop → List (Note (kem B)) → Prop) (P : Named B) : ℝ :=
  Nunatak.Engine.Keygen.Bind.chance c (Keygen.Game.code g) (padName B) (linkMac B) F expandA
    (byFunction (Keygen.Bound.digest B keys)) E P
/-- The model's run, which gives the pair and whether the forger won there. -/
def forging (strong : Bool) (A : Adversary B) : Named B :=
  letI := EarlyRule.specified
  outside c e e' D.Fw expandA H (crateCode h) strong (toBound c D.O.mac A)
/-- The second stage after both instances kept a share, behind the model's guard. -/
def staged (A : Adversary B) (k : ℕ) (x : (toBound c D.O.mac A).σ) (key : Key) :=
  closed k (second c D.O.mac x.1 (A.rest x.2.1 key true) x.2.2 key true)
/-- The model's run, which gives the pair and whether a MAC of signing was forged there with no slip, no forged body and no fault. -/
def forged (A : Adversary B) : Named B :=
  letI := EarlyRule.specified
  (toBound c D.O.mac A).one >>= fun r => (r.1.1, ·) <$>
    spot (X := Pairs B c) c e e' D.Fw H expandA (crateCode h) (·.2.2.notes.forged = true) r.1.1 (staged D c A r.1.1 r.1.2)
/-- Two instances hashed different bytes to one digest of 64 bytes. -/
def Clash (N : List (Note (kem B))) : Prop := ∃ n ∈ N, ∃ n' ∈ N, ∃ i i', (n.digest i).isSome ∧ (n'.digest i').isSome ∧
  hashed B keys n i ≠ hashed B keys n' i' ∧ read64 (B.sha (hashed B keys n i)) = read64 (B.sha (hashed B keys n' i'))
/-- The terms for the binding in a run P with at most n starts. -/
def binding (n : ℕ) (P : Named B) : ℝ := model c keys F g (fun _ => Clash keys) P + n ^ 2 / 2 ^ 255

/-! ## The claims -/

def Adversary.Short (A : Adversary B) : Prop :=
  ∀ x key both, (A.rest x key both).Calls (Sum.elim (fun _ => false) Whole.Move.calls) (2 ^ 20 - 1)
/-- **A win on the code is a win of the model's game**, in the ordinary and in the strong game, apart from a forged MAC of signing
on a pair that counts, and from a check passed on another instance than the one pair. -/
def Carried : Prop := Words64 → ∀ (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded) (B : Keygen.Hashes) (C : Keygen.Linked.Outside B)
  (D : Whole.Outside) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) K kg (c : Party) (keys : Identity) (J : Set ℕ) (strong : Bool)
  (A : Adversary B), Reads (B := B) D e e' K kg → Keyed keys → A.Short →
  let F := joint padLen K kg
  chance C D c keys J strong A ≤ @Nunatak.Whole.Bound.chance _ _ _ _ _ _ c e e' D.Fw (Keygen.Game.code g) (padName B) (linkMac B) F
      expandA (byFunction (Keygen.Bound.digest B keys)) EarlyRule.specified H (crateCode h) strong J (toBound c D.O.mac A) +
    model c keys F g (fun _ => Unbound c) (forging D c e e' h strong A) + model c keys F g (Counts c J) (forged D c e e' h A)
/-- The first stage starts at most n₁ runs. Over both stages the adversary starts at most n runs and makes at most d deliveries and r calls of key generation's oracles,
and its second stage makes at most m calls of begin and join, b calls of a batch and o calls of the engine's oracles. -/
structure Adversary.Makes (A : Adversary B) (n₁ n d r m b o : ℕ) : Prop where
  starts : A.first.Calls (· matches .start _) n₁
  keys : ∀ key both, let p : Second B Output := do
      let (_, x) ← A.first.via fun y => call (R := Two Run.Reply Whole.Move.Reply) (.inl y)
      A.rest x key both
    p.Calls (· matches .inl (.start _)) n ∧ p.Calls (· matches .inl (.deliver ..)) d ∧ p.Calls (· matches .inl (.oracle _)) r
  batches : ∀ x key both, (A.rest x key both).Calls (Sum.elim (fun _ => false) Whole.Move.starts) m ∧
    (A.rest x key both).Calls (Sum.elim (fun _ => false) Whole.Move.batch) b ∧
    (A.rest x key both).Calls (Sum.elim (fun _ => false) (!·.calls)) o
/-- The forger keeps to the same counts. -/
def Counted : Prop := ∀ (B : Keygen.Hashes) (c : Party) (mac : Mac) (A : Adversary B) (n₁ n d r m b o : ℕ),
  A.Makes n₁ n d r m b o →
  let X := toBound c mac A
  Nunatak.Whole.Bound.Starts c X n₁ n ∧ Nunatak.Whole.Bound.Generates c X d r ∧ X.Counts (2 * b) o ∧
    X.Within (Whole.budget m b o) ∧ X.Requests (64 * m)
/-- The model's forger over links that are bound to their run, for pair k. -/
abbrev atPair (k : ℕ) (A : Adversary B) := onPair c (Keygen.Game.code g) (padName B) (linkMac B) F expandA
  (byFunction (Keygen.Bound.digest B keys)) k (toBound c D.O.mac A)
/-- The terms of key generation at one pair, with KMAC under one key. -/
abbrev oneKey (d r : ℕ) (X : Nunatak.Engine.Keygen.Wire.Adversary field (kem B) (Raw padLen)) : ℝ :=
  oneKeyLoss coefficients kmac c (Keygen.Game.code g) (padName B) (linkMac B) expandA X (d + 2) (r + 301 * d)
open _root_.Nunatak.Engine _root_.Nunatak.Whole.Bytes in
/-- The bounds in the ordinary and the strong game at KMAC: the terms of the model's claim for each pair in J of the first n₁ runs, the
terms for the binding twice, and a last term. -/
def Bounds (J : Set ℕ) (A : Adversary B) (n₁ n d r m b o P : ℕ) (last : ℝ) : Prop :=
  letI := EarlyRule.specified
  let W : Common.World := .plain H expandA
  let (F, N) := (kmacJoint B, 64 * m)
  let B' (k : ℕ) := toOnline W (corrupt c) (sim W (corrupt c) (Wire.seeds D.Fw) (Wire.toLink (corrupt c) (crateCode h) D.Fw
    (bytesAt c (Keygen.Game.code g) (padName B) (linkMac B) F expandA H 0 (atPair D c keys F g k A))))
  let w (T : W.Distinguisher (Vec 6 Fq)) := W.mlwe65 (Ladder.widenM widening T)
  let rare (strong : Bool) (k : ℕ) := N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (expandA rho))) + N / 2 ^ 299 +
    N * (1 / q ^ 9 + 24 / 2 ^ 256) + engineLoss gfField (Whole.budget m b o) (2 * b) o + oneKey c g d r
      (oneRun c e e' D.Fw (Keygen.Game.code g) (padName B) (linkMac B) F expandA H (crateCode h) strong 0 (atPair D c keys F g k A))
  chance C D c keys J false A ≤ ∑ k ∈ pairs J n₁, (W.euf65 true P (toStock W P (B' k)) +
      ∑ τ ∈ range N, (w (detachTest W false (B' k) τ) - w (detachTest W true (B' k) τ) + w (maskTest W P N (B' k) τ)) +
      rare false k) + 2 * binding c keys F g n (forging D c e e' h false A) + last ∧
  chance C D c keys J true A ≤ ∑ k ∈ pairs J n₁, (W.suf65 true P (toStock W P (B' k)) +
      ∑ τ ∈ range N, (w (strongDetachTest W false (B' k) τ) - w (strongDetachTest W true (B' k) τ) +
        w (nearTest W N (B' k) τ) + w (strongMaskTest W P N (B' k) τ)) + N * Nunatak.count + N * P / 2 ^ 25600 +
      rare true k) + 2 * binding c keys F g n (forging D c e e' h true A) + last
/-- **The bounds from key generation on**, with the chance of a forged MAC of signing as the last term. -/
def Secure : Prop := Words64 → ∀ (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded) (B : Keygen.Hashes) (C : Keygen.Linked.Outside B)
  (D : Whole.Outside) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) (c : Party) (keys : Identity) (J : Set ℕ) (A : Adversary B)
  (n₁ n d r m b o P : ℕ), AtKmac B D e e' → Keyed keys → A.Short → A.Makes n₁ n d r m b o → 6 ≤ P →
  Bounds C D c keys e e' h g J A n₁ n d r m b o P (model c keys (kmacJoint B) g (Counts c J) (forged D c e e' h A))

/-! ## The MAC of signing -/

/-- The calls on the runs as the forger for pair k answers them. -/
abbrev front (k : ℕ) := Nunatak.Whole.Bound.front (G := field) (κ := kem B) c (Keygen.Game.code g) (padName B) (linkMac B) F
  expandA (byFunction (Keygen.Bound.digest B keys)) k
/-- **The adversary of key generation for pair k.** It answers whether a MAC of signing was forged on that pair. -/
def forgedPair (k : ℕ) (A : Adversary B) : Nunatak.Engine.Keygen.Wire.Adversary field (kem B) (Raw padLen) :=
  letI := EarlyRule.specified
  let R := Two (Runs B).RO (BatchReply gfField etaMac (.plain H expandA))
  (Prod.fst <$> (spotted (X := Runs B) c e e' D.Fw H expandA (crateCode h) (·.2.2.notes.forged = true) {0} (atPair D c keys F g k A)
    fun y key => Prod.fst <$> (staged D c A y.1.1 y.1.2 key).serve (fun
      | .inl x, s => (front c keys F g k x s).via fun z => call (R := R) (.inl z)
      | .inr x, s => (·, s) <$> call (R := R) (.inr x)) y.2).serve
      (others c (Keygen.Game.code g) (padName B) (linkMac B) F expandA 0) [] : ByteProg field (kem B) padLen Prop)
/-- **The adversary of Statement.Whole for pair k.** A call on the runs goes through relay, the forger for pair k and key generation's
simulator on the key that it is given, and a call of batches or signing is passed on. It makes no call if A names another pair,
or if an instance of the pair kept no share. -/
def onWhole (k : ℕ) (A : Adversary B) : Whole.Adversary Output where
  σ := (bytesAt c (Keygen.Game.code g) (padName B) (linkMac B) F expandA H 0 (atPair D c keys F g k A)).σ
  first := (bytesAt c (Keygen.Game.code g) (padName B) (linkMac B) F expandA H 0 (atPair D c keys F g k A)).first
  rest y :=
    let (key, ((j, (k', x), t), opened), s) := y
    if j = 0 ∧ j ∉ opened ∧ ∀ i ≠ c, (Nunatak.Engine.Keygen.idealShare c (s.2.1.2 0) i).isSome then
      (fun _ => ⟨.new U8, .new U8⟩) <$> (A.rest x.2.1 key true).serve (fun
        | .inl m, u => (fun r => (r.1.1.1, r.1.1.2, r.1.2, r.2)) <$>
            ((((relay c (named c x.1) m u.1).via ((Pairs B c).guard (· = k'))).serve (front c keys F g k) u.2.1).via
              ((Runs B).guard (· = 0))).serve (played c F expandA (X := Runs B)
                (Nunatak.Whole.Bytes.front c (Keygen.Game.code g) (padName B) (linkMac B) F expandA 0) key) u.2.2
        | .inr m, u => (·, u) <$> call (R := Whole.Move.Reply) m) (x.2.2, t, s)
    else pure ⟨.new U8, .new U8⟩
/-- On each path the second stage delivers at most T items of signing. -/
def Carries {β : Type} : Second B β → ℕ → Prop
  | .ret _, _ => True
  | .draw _ k, T => ∀ b, Carries (k b) T
  | .ask (.inl _) k, T => ∀ r, Carries (k r) T
  | .ask (.inr m) k, T => m.items ≤ T ∧ ∀ r, Carries (k r) (T - m.items)
/-- The bound with the MAC as a PRF: for each pair the terms of key generation and of the engine, the MAC's advantage and the
guessed tags, and once the terms for the binding. -/
def linkCost (J : Set ℕ) (A : Adversary B) (loss : Nunatak.Engine.Keygen.Wire.Adversary field (kem B) (Raw padLen) → ℝ)
    (n₁ n m b o T : ℕ) : ℝ :=
  ∑ k ∈ pairs J n₁, (loss (forgedPair D c keys F e e' h g k A) + engineLoss gfField (Whole.budget m b o) (2 * b) o +
    Code.prfAdvantage D.O.mac (Code.teller T (Whole.forger D (corrupt c) h (onWhole D c keys F g k A))) + T / 2 ^ 256) +
  binding c keys F g n (forged D c e e' h A)
/-- **A forged MAC of signing is a win of the forger on some pair**, up to the terms of key generation, of the engine and of the
binding. The forger opens at most b keys and makes at most T tests. -/
def Linked : Prop := ∀ (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded) (B : Keygen.Hashes) (D : Whole.Outside) (F : Prf B)
  (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) (c : Party) (keys : Identity) (J : Set ℕ) (A : Adversary B)
  (n₁ n d r m b o : ℕ), Keyed keys → A.Makes n₁ n d r m b o →
  let loss := terms F c g (d + 2) (r + 301 * d)
  model c keys F g (Counts c J) (forged D c e e' h A) ≤ ∑ k ∈ pairs J n₁, (loss (forgedPair D c keys F e e' h g k A) +
    engineLoss gfField (Whole.budget m b o) (2 * b) o + macWins D.O.mac (Whole.forger D (corrupt c) h (onWhole D c keys F g k A))) +
    binding c keys F g n (forged D c e e' h A) ∧
  ∀ T, (∀ x key, Carries (A.rest x key true) T) →
    model c keys F g (Counts c J) (forged D c e e' h A) ≤ linkCost D c keys F e e' h g J A loss n₁ n m b o T ∧
    ∀ k, Wire.world.Pr ((fun S => b < S.keys.length ∨ T < S.tests) <$>
      Code.macGame D.O.mac (Whole.forger D (corrupt c) h (onWhole D c keys F g k A))) = 0
/-- **The bounds from key generation on**, with that bound as the last term, and its PRF terms of key generation under one key. -/
def SecurePrf : Prop := Words64 → ∀ (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded) (B : Keygen.Hashes) (C : Keygen.Linked.Outside B)
  (D : Whole.Outside) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) (c : Party) (keys : Identity) (J : Set ℕ) (A : Adversary B)
  (n₁ n d r m b o P T : ℕ), AtKmac B D e e' → Keyed keys → A.Short → A.Makes n₁ n d r m b o →
  (∀ x key, Carries (A.rest x key true) T) → 6 ≤ P →
  Bounds C D c keys e e' h g J A n₁ n d r m b o P (linkCost D c keys (kmacJoint B) e e' h g J A (oneKey c g d r) n₁ n m b o T)

end Refine.Nunatak.Joined.Bound
