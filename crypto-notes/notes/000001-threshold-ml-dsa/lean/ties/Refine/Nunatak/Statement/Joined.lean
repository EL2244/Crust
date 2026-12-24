import Refine.Nunatak.Statement.Whole
import Refine.Nunatak.Statement.KeygenGame
import Nunatak.Whole.Bytes.Statement
/-!
# The game on the code from key generation to a signature

The adversary corrupts party c from the start. In its first stage it runs the crate's key generation on bytes, as in
Statement.KeygenGame, in as many runs as it likes, opens the shares and pair keys that honest parties kept in any run, and names
a run that it did not open. If both honest parties kept a share there, each makes its Party by from_share, and the adversary
plays the game of Statement.Whole on them, beside key generation. It wins as it does there, or if the two shares are not of
one key of ML-DSA-65 with one copy of their common pair key. If one party kept a share, no Party is made, and any signature under that
share's public key wins. toJoined runs the adversary once as a forger of Nunatak.Whole.Bytes, so the bounds of the
whole protocol hold for the code, apart from the chance that a MAC of signing passes on bytes for which neither signer made one.

**The outside calls** are those of the two games. One function K stands for KMAC under the pair keys in batches and signing,
and no two keys give the same bytes of a seed at the name 0, which no proof shows of KMAC. The oracles of key generation, of the
engine and of the link are uniform tables, three families apart, and no term pays for keeping them apart. The hedge is ideal, and
fresh strings and the coins of ML-KEM are uniform draws.

**The PRF terms** are for joint K kg. That function is no PRF, since some entries of its answers are fixed, so the terms have
content only through the written solvers, which do not read these entries (FixedUnread). In the crate, K, kg and the 32 bytes that
the hedge reads at the name 0 under the label nonce-hedge are three families of KMAC under one key, apart by labels. No claim
here takes these terms to KMAC. Statement.JoinedKmac does, for the first two families.

**The stock terms** are for ML-DSA-65 with t shown whole, on seeds, keys and nonces that are drawn and not derived, and on
formatted messages. P counts the passes of the stock signer, and FIPS 204's instance has P = 814. Hiding t₀ costs about 2^38
more signatures, a step that is not composed here. Nunatak.Whole.Statement lists the assumptions and the solvers' costs.

**Sizes**, computed from the terms. Take m = b = 2^20, d = 2^30 and as many calls of key generation's oracles as of the
engine's. For one run, the terms of Secure that are numbers sum to 2^-168.5, 2^-104.5 and 2^-40.5 at 2^64, 2^128 and 2^192
calls, led by the keys of hidden seeds, and n runs reach 1 near 2^232.5 / n calls. ML-KEM's rate of failure and the term for the
matrix come on top. There are 3 n N or 4 n N terms of MLWE, with N = 64 m, a loss of 27.6 or 28 bits and log₂ n more. At P = 814
a solver simulates up to 2^27 passes for each attempt. At 2^128 calls and estimated prices these terms reach 1 for one run from m = 1,366 or 1,024 (Witness.Range).

**Limits.** Those of the two games, among them fewer than 2^20 calls on the named key, which by hand allow under 2^18
signatures. Key generation plays the private step advance, with the broadcasts of rounds 0 and 1 authenticated and bound to their
run as an ideal link. That is more than the crate asks of its caller, and the crate's test of a digest does not give this link,
since it pairs an instance with one instance of any run. Over links that authenticate the sender alone, with or without that
test, the adversary can carry broadcasts across two live runs, so that a party shares its key with a party of the other run, and
open that run, and by hand this game is then lost. A game on such links must name a pair of instances, as
Statement.JoinedBound does, at up to n² terms for n. An opening here shows shares and pair keys, and not the draws that the
model's opening shows and its replay of an old run needs (Nunatak.Whole.Bytes.Witness.Replay). One party is always
corrupt, though it may follow the protocol. Batches and signing run on
the named key alone, after it is named, so a forger that uses several keys before it chooses is not covered, and the first
stage calls no table of the engine. Each share makes one Party, once. A party that kept a share alone serves no call, even if
the other keeps one later, where the crate's would show fresh bytes, its tag on a request and its first bodies. That no party
finishes one name twice is a claim of Statement.Whole and Statement.Total, and is not carried here. Statement.JoinedLink bounds
the chance of a forged MAC of signing. Witness/JoinedPlay plays a batch after the hand-over with a corrupt dealer,
and Witness/JoinedWins shows, with stand-ins for ML-KEM and KMAC, a point at which the batch is kept and one at which the game is
won. Witness/JoinedRoom and Witness/JoinedSure add a point at which the model's side is below 1 and one at which the game is won
with chance 1. No witness signs after the hand-over.
-/
noncomputable section
namespace Refine.Nunatak.Joined
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Finset MeasureTheory
open _root_.Nunatak.Engine (B32 PairKey)
open _root_.Nunatak.Engine.Keygen (Call Name KRec Str32 Str64)
open _root_.Nunatak.Whole (Raw Agree BothProg BatchReply corrupt handed rawOf engineLoss)
open _root_.Nunatak.Whole.Bytes (wired RunProg RunReply RunCall Both joint)
open Refine.Nunatak.Keygen (kem field expandA str32)
open Refine.Nunatak.Keygen.Game (Seen padLength padName linkMac)
open Refine.Nunatak.Engine.Exchange (padLen crateCode)
open Refine.Nunatak.Wire (world)
open Refine.Nunatak.Batch (the Books)
open Refine.Nunatak.Code (Output value sigOf wins)
open scoped BigOperators

/-- A call on the runs of key generation. -/
inductive Run (B : Keygen.Hashes)
  | start (roles : Roles)
  | deliver (k : ℕ) (i : Party) (bad : Bytes) (honest : Bool)
  | oracle (z : Call field (kem B))
  /-- The shares and pair keys that the honest parties kept in run k. -/
  | opens (k : ℕ)
variable {B : Keygen.Hashes}
abbrev Run.Reply : Run B → Type
  | .start _ => Unit
  | .deliver .. => Option Bytes
  | .oracle z => z.Reply
  | .opens _ => Party → Option (Seen × (Party → Bytes))
def Run.opened : Run B → List ℕ | .opens j => [j] | _ => []
abbrev Second (B : Keygen.Hashes) := Prog (Run B ⊕ Whole.Move) (Two Run.Reply Whole.Move.Reply)
/-- An adversary in two stages. The second is given the named run's key with t, and whether both honest parties kept a share. -/
structure Adversary (B : Keygen.Hashes) where
  (σ : Type) (first : Prog (Run B) Run.Reply (ℕ × σ)) (rest : σ → Key → Bool → Second B Output)
abbrev Prf (B : Keygen.Hashes) := Str32 → Name → Both padLen padLength × KRec field

/-! ## The game -/

variable (C : Keygen.Game.Outside B) (D : Whole.Outside) (T : Keygen.Game.Tables B × Whole.Tables) (c : Party)
def kept (w : Keygen.Game.World B) (k : ℕ) (i : Party) : Option nunatak.keygen.Share :=
  (w.runs[k]?).bind fun t => match t.phase i with | .kept y => some y | _ => none
/-- The runs on the code, which read no record. An opening is refused in the runs that shut marks. -/
def runs (shut : ℕ → Prop) : (m : Run B) → Keygen.Game.World B → world.Prog (m.Reply × Keygen.Game.World B)
  | .start ρ, w => Keygen.Game.host C T.1 (Classical.arbitrary (Prf B)) c (.start ρ) w
  | .deliver k i bad honest, w => Keygen.Game.host C T.1 (Classical.arbitrary (Prf B)) c (.deliver k i bad honest) w
  | .oracle z, w => pure (T.1 z, w)
  | .opens k, w => pure (fun i => if shut k ∨ i = c then none else (kept w k i).map fun y =>
      ((bytes y.pk.val, nats y.t0.val, fun p => (nats (y.s1.val[p.val]!).val, nats (y.s2.val[p.val]!).val)),
        fun p => bytes (y.keys.val[p.val]!).val), w)
/-- The share y names the public key k. -/
def Names (y : nunatak.keygen.Share) (k : Key) : Prop :=
  k.1.2 = expandA k.1.1 ∧ bytes y.pk.val = (PK.of k.1 k.2).encode ∧ Below q y.t0.val (modq (low k.2))
/-- The share y is party p's part of the key K. -/
def PartOf (K : Keys) (p : Party) (y : nunatak.keygen.Share) : Prop := Names y (K.a, image K.a.2 K.s) ∧
  ∀ J ≠ p, IsPair (y.s1.val[J.val]!).val (y.s2.val[J.val]!).val (K.piece J) ∧ bytes (y.keys.val[J.val]!).val = K.pair J
/-- The key of ML-DSA-65 of which u and v are the honest parties' parts. -/
def OneKey (u v : nunatak.keygen.Share) (K : Keys) : Prop := PartOf K (c + 1) u ∧ PartOf K (c + 2) v ∧
  K.s = Nunatak.Whole.keyOf K.piece ∧ size K.s.1 ≤ 4 ∧ size K.s.2 ≤ 4
/-- The first state of batches and signing: each honest party from its share. -/
def handOver (u v : nunatak.keygen.Share) : Code.State :=
  let made (p : Party) := value (nunatak.party.Party.from_share (if p = c + 1 then u else v))
  ⟨fun p => if p = c then none else (made p).join, fun _ => [], fun _ => [], ⟨[], [], [], []⟩, ⟨[], [], [], []⟩, fun _ => [], [], [],
    [], decide (∃ p, made p = none)⟩
/-- With no party, the oracles answer and no call is played. -/
def lonely : (m : Whole.Move) → m.Reply
  | .begin .. | .ask .. | .deal .. | .dealt .. | .join .. | .exchange .. => none
  | .step m => match m with | .sign .. | .signing .. | .approve .. | .cosign .. | .abandon .. | .discard .. => none
  | .oracle z => T.2.1 z
  | .hash y => T.2.2 y
/-- A run on the code, and whether the adversary won. A call that did not return is a win. -/
def game (strong : Bool) (A : Adversary B) : world.Prog Prop := do
  let ((k, x), w, opened) ← A.first.serve (fun m s => (fun r => (r.1, r.2, m.opened ++ s.2)) <$>
    runs C T c (fun _ => False) m s.1) (⟨[], false⟩, [])
  if k ∈ opened then pure (w.broke = true) else
  match kept w k (c + 1), kept w k (c + 2) with
  | some u, some v => match the (OneKey c u v) with
    | none => pure True
    | some K => do
      let (o, w, s) ← (A.rest x (K.a, image K.a.2 K.s) true).serve (fun
        | .inl m, s => (fun r => (r.1, r.2, s.2)) <$> runs C T c (· = k) m s.1
        | .inr m, s => (fun r => (r.1, s.1, r.2)) <$> Whole.host D T.2 (corrupt c) K m s.2) (w, handOver c u v)
      pure (w.broke = true ∨ wins (corrupt c) K strong o s)
  | some y, none | none, some y => match the (Names y) with
    | none => pure True
    | some key => do
      let (o, w) ← (A.rest x key false).serve (fun | .inl m, w => runs C T c (· = k) m w | .inr m, w => pure (lonely T m, w)) w
      pure (w.broke = true ∨ mldsa.verify.verify_internal .MlDsa65 y.pk.deref o.msg o.sig ≠ ok false)
  | none, none => pure (w.broke = true)
/-- The chance of a win on the code: its mean from above over uniform tables. -/
def chance (strong : Bool) (A : Adversary B) : ℝ :=
  (⨅ (u : Keygen.Game.Tables B × Whole.Tables → ENNReal) (_ : Measurable u)
    (_ : ∀ T, .ofReal (world.Pr (game C D T c strong A)) ≤ u T),
    ∫⁻ T, u T ∂(Measure.infinitePi fun z => (Call.law z).toMeasure).prod Whole.uniform).toReal

/-! ## The reduction to the model's game -/

abbrev Runs (B : Keygen.Hashes) := wired field (kem B) padLen padLength
abbrev Above (B : Keygen.Hashes) := RunProg field (kem B) padLen padLength
def lift {α : Type} (p : Keygen.Game.Above B (Raw padLen) α) : Above B α :=
  p.via fun y => call (R := RunReply field (kem B) padLen padLength) (.inl y)
def relay : (m : Run B) → List Keygen.Game.Note → Above B (m.Reply × List Keygen.Game.Note)
  | .start ρ, N => lift (Keygen.Game.relay c (.start ρ) N)
  | .deliver k i bad honest, N => lift (Keygen.Game.relay c (.deliver k i bad honest) N)
  | .oracle z, N => lift (Keygen.Game.relay c (.oracle z) N)
  | .opens k, N => (fun o => (fun i => if i = c then none else o.bind fun r => (r.party i).kept.map fun sh =>
      (((PK.of sh.key.1 sh.key.2).encode, .ofFn fun j => (modq (low sh.key.2) j).val, fun p => if p = i then ([], []) else
        (.ofFn fun j => ((sh.pieces p).1 j).val, .ofFn fun j => ((sh.pieces p).2 j).val)), fun p => str32 ((r.party i).keys p)), N)) <$>
      call (R := RunReply field (kem B) padLen padLength) (.inr k)
abbrev Batches (B : Keygen.Hashes) := BothProg (Runs B) gfField etaMac (.plain H expandA)
/-- A call of the second stage with no party. -/
def relayAlone : (m : Whole.Move) → Batch.Above m.Reply
  | .oracle z => Prod.fst <$> Whole.relay (corrupt c) (fun _ _ _ => 0) default (.oracle z) Whole.noBooks
  | .hash y => Prod.fst <$> Whole.relay (corrupt c) (fun _ _ _ => 0) default (.hash y) Whole.noBooks
  | .begin .. | .ask .. | .deal .. | .dealt .. | .join .. | .exchange .. => pure none
  | .step m => match m with | .sign .. | .signing .. | .approve .. | .cosign .. | .abandon .. | .discard .. => pure none
variable (mac : Mac)
/-- The second stage through the relays, with the books of batches and signing. -/
def second (p : Second B Output) (N : List Keygen.Game.Note) (key : Key) (both : Bool) : Batches B (Output × List Keygen.Game.Note × Books) :=
  let R := Two (Runs B).RO (BatchReply gfField etaMac (.plain H expandA))
  p.serve (fun
    | .inl m, s => (fun r => (r.1, r.2, s.2)) <$> (relay c m s.1).via fun y => call (R := R) (.inl y)
    | .inr m, s => (if both then (fun r => (r.1, s.1, r.2)) <$> Whole.relay (corrupt c) mac key m s.2
        else (·, s) <$> relayAlone c m).via fun y => call (R := R) (.inr y)) (N, Whole.noBooks)
/-- The forger of the model's game. It runs the adversary once. -/
def toJoined (A : Adversary B) : Nunatak.Whole.Forger (Runs B) gfField etaMac (.plain H expandA) where
  σ := A.σ × List Keygen.Game.Note
  first := (fun r => (r.1.1, r.1.2, r.2)) <$> A.first.serve (relay c) []
  rest x key both := (fun r => (bytes r.1.msg.val, sigOf (bytes r.1.sig.val))) <$> second c mac (A.rest x.1 key both) x.2 key both
variable (F : Prf B) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded)
/-- The model's run, which answers whether a MAC of signing was forged with no slip, no forged body and no fault. -/
def forged (A : Adversary B) : Above B Prop :=
  letI := EarlyRule.specified
  let R := Two (Runs B).RO (BatchReply gfField etaMac (.plain H expandA))
  do
  let ((k, x), opened) ← (toJoined c D.O.mac A).one
  let u ← (Runs B).share k (c + 1)
  let v ← (Runs B).share k (c + 2)
  match u, v with
  | some u, some v =>
    if k ∉ opened ∧ Agree c expandA u v then do
      let ((r, _, slip), fault) ← handed (X := Runs B) c e e' D.Fw H expandA (crateCode h) k u v
        ((second c D.O.mac (A.rest x.1 u.key true) x.2 u.key true).via fun
          | .inl y => ((Runs B).guard (· = k) y).via fun z => call (R := R) (.inl z)
          | .inr y => call (R := R) (.inr y))
      pure (r.2.2.notes.forged = true ∧ ¬ slip ∧ ¬ fault)
    else pure False
  | _, _ => pure False
def forgery (F : Prf B) (c : Party) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded)
    (A : Adversary B) : ℝ :=
  Nunatak.Whole.Bytes.realPr c (Keygen.Game.code g) (padName B) (linkMac B) F expandA (forged D c e e' h A)

/-! ## The claims -/

/-- The outside calls read the records of both games from K and kg, ML-KEM takes its own keys and takes or refuses a key whatever the coins, and no two keys
give one seed's bytes at the name 0. -/
def Reads (K : PairKey → Bytes × ℕ → Fin 256) (kg : PairKey → Str64 → Nunatak.Engine.Keygen.Wire.Link padLength × KRec field) :
    Prop := Keygen.Game.Takes B ∧ Keygen.Game.Expands B (joint padLen K kg) ∧
  D.Fw = Nunatak.Engine.Labels.wireDesign e e' padLen K ∧ Injective fun k => (rawOf padLen K k 0).1
def Adversary.Short (A : Adversary B) : Prop := ∀ x key both, (A.rest x key both).Calls (Sum.elim (fun _ => false) Whole.Move.calls) (2 ^ 20 - 1)
/-- **A win on the code is a win of the model's game**, in the ordinary and in the strong game. -/
def Carried : Prop := Words64 → ∀ (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded) (B : Keygen.Hashes) (C : Keygen.Game.Outside B)
  (D : Whole.Outside) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) K kg (c : Party) (strong : Bool) (A : Adversary B),
  Reads (B := B) D e e' K kg → A.Short →
  chance C D c strong A ≤ @Nunatak.Whole.Bytes.chance _ _ _ _ _ _ c e e' D.Fw (Keygen.Game.code g) (padName B)
    (linkMac B) (joint padLen K kg) expandA EarlyRule.specified H (crateCode h) strong Set.univ (toJoined c D.O.mac A) +
    forgery D (joint padLen K kg) c e e' h g A
/-- The adversary starts at most n runs in its first stage, makes at most d deliveries and r calls of key generation's oracles,
and in its second stage at most m calls of begin and join, b calls of a batch and o calls of the engine's oracles. -/
structure Adversary.Makes (A : Adversary B) (n d r m b o : ℕ) : Prop where
  starts : A.first.Calls (· matches .start _) n
  keys : ∀ key both, let p : Second B Output := do
      let (_, x) ← A.first.via fun y => call (R := Two Run.Reply Whole.Move.Reply) (.inl y)
      A.rest x key both
    p.Calls (· matches .inl (.deliver ..)) d ∧ p.Calls (· matches .inl (.oracle _)) r
  batches : ∀ x key both, (A.rest x key both).Calls (Sum.elim (fun _ => false) Whole.Move.starts) m ∧
    (A.rest x key both).Calls (Sum.elim (fun _ => false) Whole.Move.batch) b ∧
    (A.rest x key both).Calls (Sum.elim (fun _ => false) (!·.calls)) o
/-- The forger keeps to the same counts. -/
def Counted : Prop := ∀ (B : Keygen.Hashes) (c : Party) (mac : Mac) (A : Adversary B) (n d r m b o : ℕ), A.Makes n d r m b o →
  let J := toJoined c mac A
  Nunatak.Whole.Bytes.Starts J n ∧ Nunatak.Whole.Bytes.Generates J d r ∧ J.Counts (2 * b) o ∧
    J.Within (Whole.budget m b o) ∧ J.Requests (64 * m)
/-- The terms of key generation at one run, for d deliveries and r calls of its oracles. -/
abbrev terms (F : Prf B) (c : Party) (g : Keygen.Game.Coded) (d r : ℕ)
    (A : Nunatak.Engine.Keygen.Wire.Adversary field (kem B) (Raw padLen)) : ℝ :=
  Nunatak.Whole.Bytes.keygenLoss c (Keygen.Game.code g) (padName B) (linkMac B) F expandA A d r
open _root_.Nunatak.Engine _root_.Nunatak.Whole.Bytes in
/-- The bounds in the ordinary and the strong game: the terms of the model's claim for each of n runs, with loss for those of key
generation, and a last term. -/
def Bounds (A : Adversary B) (n m b o P : ℕ) (loss : Nunatak.Engine.Keygen.Wire.Adversary field (kem B) (Raw padLen) → ℝ)
    (last : ℝ) : Prop :=
  letI := EarlyRule.specified
  let W : Common.World := .plain H expandA
  let (J, N) := (toJoined c D.O.mac A, 64 * m)
  let B' (j : ℕ) := toOnline W (corrupt c) (sim W (corrupt c) (Wire.seeds D.Fw) (Wire.toLink (corrupt c) (crateCode h) D.Fw
    (bytesAt c (Keygen.Game.code g) (padName B) (linkMac B) F expandA H j J)))
  let w (T : W.Distinguisher (Vec 6 Fq)) := W.mlwe65 (Ladder.widenM widening T)
  let rare (strong : Bool) (j : ℕ) := N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (expandA rho))) + N / 2 ^ 299 +
    N * (1 / q ^ 9 + 24 / 2 ^ 256) + engineLoss gfField (Whole.budget m b o) (2 * b) o +
    loss (oneRun c e e' D.Fw (Keygen.Game.code g) (padName B) (linkMac B) F expandA H (crateCode h) strong j J)
  chance C D c false A ≤ ∑ j ∈ range n, (W.euf65 true P (toStock W P (B' j)) +
      ∑ τ ∈ range N, (w (detachTest W false (B' j) τ) - w (detachTest W true (B' j) τ) + w (maskTest W P N (B' j) τ)) +
      rare false j) + last ∧
  chance C D c true A ≤ ∑ j ∈ range n, (W.suf65 true P (toStock W P (B' j)) +
      ∑ τ ∈ range N, (w (strongDetachTest W false (B' j) τ) - w (strongDetachTest W true (B' j) τ) +
        w (nearTest W N (B' j) τ) + w (strongMaskTest W P N (B' j) τ)) + N * Nunatak.count + N * P / 2 ^ 25600 +
      rare true j) + last
/-- **The bounds from key generation on**, with the chance of a forged MAC of signing as the last term. -/
def Secure : Prop := Words64 → ∀ (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded) (B : Keygen.Hashes) (C : Keygen.Game.Outside B)
  (D : Whole.Outside) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F) K kg (c : Party) (A : Adversary B) (n d r m b o P : ℕ),
  Reads (B := B) D e e' K kg → A.Short → A.Makes n d r m b o → 6 ≤ P →
  let F := joint padLen K kg
  Bounds C D c F e e' h g A n m b o P (terms F c g d r) (forgery D F c e e' h g A)

section Unread
open _root_.Nunatak.Engine.Keygen
variable {G : FieldQ} {κ : Kem} {Yb X : Type} {RX : X → Type} {L : ℕ}
  (φ : Name → (Yb × Wire.Link L) × KRec G → (Yb × Wire.Link L) × KRec G)
/-- φ changes an answer only at the entries that joint fixes. -/
def Spares : Prop := (∀ s r, (φ (.inl s) r).1.1 = r.1.1) ∧ ∀ s r, (φ (.inr s) r).1.2 = r.1.2 ∧ (φ (.inr s) r).2 = r.2
/-- The records that a solver gets from its challenge, changed by φ. -/
def bend {H : Type} : Source G κ (Yb × Wire.Link L) X RX H → Source G κ (Yb × Wire.Link L) X RX H
  | .outer hid => .outer fun s x => φ x <$> hid s x
  | m => m
def bent (m : Mode G κ (Yb × Wire.Link L) X RX) : Mode G κ (Yb × Wire.Link L) X RX := ⟨m.kem, bend φ m.pair, bend φ m.vals⟩
end Unread
open _root_.Nunatak.Engine.Keygen in
/-- **The fixed entries are not read.** Key generation's byte game, which both solvers against the PRF run, is the same program
when the answers of the challenge change at the entries that joint fixes. -/
def FixedUnread : Prop := ∀ (G : FieldQ) (κ : Kem) (Yb X : Type) (RX : X → Type) (L : ℕ) [Fintype Yb] [Nonempty Yb] (C : Wire.Code G L)
  nm Mac F c expandA φ, Spares φ → ∀ (mode : ℕ → Mode G κ (Yb × Wire.Link L) X RX) src A,
  Wire.play C nm Mac F c expandA (fun k => bent φ (mode k)) src A = Wire.play C nm Mac F c expandA mode src A

end Refine.Nunatak.Joined
