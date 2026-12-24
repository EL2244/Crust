import Nunatak.Whole.Bound.Statement
import Nunatak.Engine.Keygen.Statement.Signed
/-! # Nunatak as a whole, with signed broadcasts in key generation

`Whole.Bound` takes the signature on a broadcast of round 1 of key generation as ideal. This file puts the batches and signing on the
keys of `Keygen.Statement.Signed`'s game, in which each honest party signs these broadcasts under a lasting key of a real scheme. So no
link of key generation is ideal here: the forger carries every message, and the honest parties start from each other's public
keys alone. A forgery reduces to the game of `Whole.Bytes`, and so to stock ML-DSA-65, or to a forgery against that scheme.

**The forger.** It is that of `Whole.Bound`, with the asks of `Keygen.Statement.Signed`. It reads the two public keys, may have other
strings signed, among them messages of round 1 for imports and for other groups, names the corrupt party's public key for each instance, and gives an instance in round 2 any message with any
signature. It names a pair: one instance of each honest party, from one run or from two.

**The game** (`chance`) counts a win on a pair in a set `J`. What follows the first stage is `Whole.after` on the pair. A win there
counts (`Wins`) if, at the end, one instance of the pair passed its check and was not opened, no opened instance is paired with it,
and the message on which it passed was forged or was signed by the other instance of the pair (of several runs that had signed it before the check, the
lowest-numbered counts). So a forger that plants a
message of its own under a forged signature, and then signs under the key that the instance keeps, wins (`Witness.plant_wins`).

**The reductions.** `stripped` is a forger of `Whole.Bound` that draws the signing keys and runs both stages over
`Keygen.Signed.layer`. `onPair k` is `Bound.onPair k` on it, a forger of `Whole.Bytes` with one run. `forgeries` holds the two forgers
against the signature scheme, which run all that lies outside key generation, the batches among it. Each runs the forger once.

**The claims.** `Reduces`: a win is a win of `onPair k` for a pair `k` in `J` of the `n₁` runs of the first stage, up to two terms of
EUF-CMA, a collision of the digest and `n² / 2^255` for the `n` runs of both stages. So a forger that fixes its pair ahead pays one term
of one run, and one that chooses pays `n₁²`. `Counts` carries the forger's counts over, and `Signs` counts the calls of the signers. `Rare`
bounds the collision when the digest is a random oracle that reads the keys and the mark of an import. `Realizes` and
`Unforgeable` join these with the bounds of `Whole.Bytes.Kmac`, and `AtKmac` is the second at KMACXOF256. `AtMldsa` gives the terms of the binding when the links sign with ML-DSA-65.

**Assumptions**: those of `Whole.Bound`, and EUF-CMA of the scheme under one key, paid twice for any number of runs and pairs. The
scheme calls no oracle of the game, its verifier draws nothing, and the code of the signed messages is one to one for each sender.
For a random oracle that reads the keys and the mark of an import (`Keygen.Signed.byOracle`) the term of the digest is a number. For
any other digest it is `collides` (`binding`): by reading, the notes hold its two inputs, and no finder is written. ML-DSA-65 on fixed
hash functions, with keys as bytes, is such a scheme, so these two terms are of stock unforgeability, with `t₁` alone in the key. They are not taken further, to MLWE and SelfTargetMSIS, and ML-DSA-87 is not an instance here.

**Cost and sizes.** Those of `Whole.Bound` stand, with one more call of key generation's oracles for each delivery. Each term of
`Whole.Bytes.Kmac` is paid up to `n₁²` times, which is a loss of this proof (`Whole.Signed.Late` pays most of them `n₁` times). At `q = 2^128`, `d = 2^64` and `n = 2^20` the binding costs the two terms of EUF-CMA and less than `2^-214`. `Signs` is to be quoted
beside these terms. By reading, a party signs once in a run, so its count could take the starts in place of the deliveries. No
claim counts steps. The forgers against the scheme run the batches too, and draw whole records of the oracles.

**What is not covered.**

* A leak of a signing key or of a signer's coins, MACs in place of signatures, any guarantee for imports or other groups, and
  the way in which the parties learn each other's public keys.
* Batches and signing between two instances of which neither passed its check on a message of the other or on a forged one.
* All that `Whole.Bound` and `Keygen.Statement.Signed` leave out, but for the ideal signature and the use of the keys abroad. Among it: the link between two honest
  signers in signing is ideal, one key is in use, fresh strings and coins are new uniform draws, the broadcasts travel as values,
  corruption is static, one party is always corrupt, and calls are classical. -/
noncomputable section
namespace Nunatak.Whole.Signed
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine
open Nunatak.Whole.Bytes (Both wired)
open Nunatak.Whole.Bound (pairAt paired pairs BindReply)
open Nunatak.Engine.Keygen.Signed (Scheme Said Plain Note bases layer flat Kept)
open scoped BigOperators
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

section Calls
variable (G : Keygen.FieldQ) (κ : Keygen.Kem) (Γ : Scheme) (L : ℕ)
/-- The calls of key generation's game with signed broadcasts: its oracles and its asks, with bytes as records. -/
abbrev SignCall := Keygen.Call G κ ⊕ Keygen.Signed.Ask G κ Γ (Raw L)
/-- Their answers. -/
abbrev SignReply : SignCall G κ Γ L → Type := Two Keygen.Call.Reply Keygen.Signed.Ask.Reply
variable {G κ Γ L}
/-- One ask of that game. -/
def ask (x : Keygen.Signed.Ask G κ Γ (Raw L)) : Prog (SignCall G κ Γ L) (SignReply G κ Γ L) x.Reply :=
  call (R := SignReply G κ Γ L) (.inr x)
/-- The forger's calls: a read of a share or of a record is refused, since an opening shows more, and every other call is passed
on. -/
def guard : (x : SignCall G κ Γ L) → Prog (SignCall G κ Γ L) (SignReply G κ Γ L) (SignReply G κ Γ L x)
  | .inr (.share ..) => pure none
  | .inr (.batch ..) => pure none
  | x => call x
variable (G κ Γ L) in
/-- The pairs of instances, as the rest of the protocol meets them. The notes of the game, and not this record, keep the
openings. -/
abbrev signed (c : Party) : Runs L := ⟨SignCall G κ Γ L, SignReply G κ Γ L, fun k i => ask (.share (pairAt c k i) i),
  fun k i p s => ask (.batch (pairAt c k i) i p s), fun k i => Option.map Prod.snd <$> ask (.link (pairAt c k i) i),
  fun _ => none, fun _ => guard⟩
end Calls

variable {G : Keygen.FieldQ} {κ : Keygen.Kem} {Γ : Scheme} {F : Field₂} {M : EtaMac} {L L' : ℕ} (c : Party)
  (code : Party → Said κ → Bytes) (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
  (Fw : PairKey → Sid → Wire.Record F M L) (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64)
  (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag) (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (expandA : Rho → Mat)
  (dg : Keygen.Signed.Digest G κ Γ)

/-! ## The game -/
/-- **All that lies outside key generation**: the forger's first stage, then the batches and signing with its second stage. It
gives the pair that the forger named, and whether the forger won there. -/
def outside [EarlyRule] (H : Bytes → Out) (C : Wire.Code F M L) (strong : Bool)
    (B : Forger (signed G κ Γ L c) F M (.plain H expandA)) : Keygen.Signed.Adversary G κ Γ (Raw L) (ℕ × Prop) := do
  let ((k, x), _) ← B.one
  (k, ·) <$> after c e e' Fw H expandA C strong k (B.two k x)
/-- The win counts if one instance of the pair passed its check on a forged message or on one that the other instance signed
(of several runs that had signed it before the check, the lowest-numbered counts), was not opened, and has no opened instance paired with it. -/
def Wins (y : ℕ × Prop) (N : List (Note κ Γ)) : Prop :=
  let run := pairAt c y.1
  y.2 ∧ ∃ i n, N[run i]? = some n ∧ (n.passed i = some (run (Keygen.third i c)) ∨ (n.forged i).isSome) ∧ ¬ n.opened i ∧
    ∀ a n', Keygen.Bind.Paired c (bases N) (run i) i a → N[a]? = some n' → ¬ n'.opened (Keygen.third i c)
/-- **The game of the whole with signed broadcasts**: the chance that the forger wins, ordinary or strong, on a pair in `J`. With `J`
the set of all numbers, every win that `Wins` admits counts. -/
def chance [EarlyRule] (H : Bytes → Out) (C : Wire.Code F M L) (strong : Bool) (J : Set ℕ)
    (B : Forger (signed G κ Γ L c) F M (.plain H expandA)) : ℝ :=
  Keygen.Signed.chance c code D nm Mac prf expandA dg (fun y N => Wins c y N ∧ y.1 ∈ J) (outside c e e' Fw expandA H C strong B)
/-- The chance that an instance in this game holds a digest that another input also has: that of another instance, or one signed for an import or another group. -/
def collides [EarlyRule] (H : Bytes → Out) (C : Wire.Code F M L) (strong : Bool)
    (B : Forger (signed G κ Γ L c) F M (.plain H expandA)) : ℝ :=
  Keygen.Signed.chance c code D nm Mac prf expandA dg (fun _ => Keygen.Signed.Collides)
    (outside c e e' Fw expandA H C strong B)

/-! ## The reductions -/
/-- **The forger of `Whole.Bound`.** It draws the signing keys, runs both stages of `B` over `Keygen.Signed.layer`, and passes the calls
of the batches on. -/
def stripped {W : World} (B : Forger (signed G κ Γ L c) F M W) : Forger (paired G κ L c) F M W where
  σ := (ℕ × B.σ) × (Party → Γ.PK × Γ.SK) × List (Kept κ)
  first := do
    let ks ← Keygen.Signed.keys c
    (fun r => (r.1.1.1, r.1.1, ks, r.2)) <$> B.one.serve (layer c code dg ks) []
  rest y pk both :=
    let R := Two (BindReply G κ L) (BatchReply F M W)
    Prod.fst <$> (B.two y.1.1 y.1.2 pk both).serve (fun
      | .inl x, s => (layer c code dg y.2.1 x s).via fun z => call (R := R) (.inl z)
      | .inr x, s => (·, s) <$> call (R := R) (.inr x)) y.2.2
/-- **The forger of `Whole.Bytes` for pair `k`.** -/
def onPair {W : World} (k : ℕ) (B : Forger (signed G κ Γ L c) F M W) : Forger (wired G κ L L') F M W :=
  Bound.onPair c D nm Mac prf expandA flat k (stripped c code dg B)
/-- The two terms of EUF-CMA, for the forgers that run all that lies outside key generation. -/
def forgeries [Nonempty Γ.Sig] [EarlyRule] (H : Bytes → Out) (C : Wire.Code F M L) (strong : Bool)
    (B : Forger (signed G κ Γ L c) F M (.plain H expandA)) : ℝ :=
  Keygen.Signed.forgeries c code D nm Mac prf expandA dg (outside c e e' Fw expandA H C strong B)
/-- **The terms of the binding**, for `n` runs, `d` deliveries and other asks to sign, and `q` calls of key generation's oracles: the two terms
of EUF-CMA, a collision of the digest, which is a number for a random oracle that reads the keys and the mark of an import, and two equal fresh strings. -/
def binding [Nonempty Γ.Sig] [EarlyRule] (H : Bytes → Out) (C : Wire.Code F M L) (strong : Bool)
    (B : Forger (signed G κ Γ L c) F M (.plain H expandA)) (n d q : ℕ) : ℝ :=
  forgeries c code e e' Fw D nm Mac prf expandA dg H C strong B +
    (if ∃ pt, Injective pt ∧ dg = Keygen.Signed.byOracle pt then (q + 301 * d : ℝ) ^ 2 / 2 ^ 512
      else collides c code e e' Fw D nm Mac prf expandA dg H C strong B) + n ^ 2 / 2 ^ 255
/-- The forger starts at most `n₁` runs in its first stage, and at most `n` over both stages. -/
def Starts {W : World} (B : Forger (signed G κ Γ L c) F M W) (n₁ n : ℕ) : Prop :=
  B.first.Calls (· matches .inr (.start _)) n₁ ∧ B.KeyCalls (· matches .inr (.start _)) n
/-- The forger's counts in key generation, over both stages: at most `d` deliveries and other asks to sign, and `q` calls of its oracles. -/
def Generates {W : World} (B : Forger (signed G κ Γ L c) F M W) (d q : ℕ) : Prop :=
  B.KeyCalls (· matches .inr (.deliver ..) | .inr (.other ..)) d ∧ B.KeyCalls Sum.isLeft q

/-! ## The claims -/
/-- **One pair at a time.** For every digest and set `J` of pairs, a forger that starts at most `n₁` runs in its first stage and `n` in all
wins on `J` at most as often as the sum, over the pairs in `J` of the first `n₁` runs, of the chance that `onPair` wins the game of
`Whole.Bytes` on run 0, plus the two terms of EUF-CMA, the chance of a collision and `n² / 2^255`. It leaves out how small these terms are. -/
def Reduces : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem) (Γ : Scheme)
    [Nonempty Γ.Sig] (F : Field₂) (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L L' : ℕ) (C : Wire.Code F M L)
    (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (Fw : PairKey → Sid → Wire.Record F M L) (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (c : Party)
    (code : Party → Said κ → Bytes) (dg : Keygen.Signed.Digest G κ Γ) (strong : Bool)
    (B : Forger (signed G κ Γ L c) F M (.plain H expandA)) (J : Set ℕ) (n₁ n : ℕ), Plain Γ code → Starts c B n₁ n →
  chance c code e e' Fw D nm Mac prf expandA dg H C strong J B ≤
    ∑ k ∈ pairs J n₁, Bytes.chance c e e' Fw D nm Mac prf expandA H C strong {0} (onPair c code D nm Mac prf expandA dg k B) +
      forgeries c code e e' Fw D nm Mac prf expandA dg H C strong B +
      collides c code e e' Fw D nm Mac prf expandA dg H C strong B + n ^ 2 / 2 ^ 255
/-- **The counts.** If the digest makes at most one call, `onPair` starts at most one run, makes at most `d + 2` deliveries and `302 d` more calls of key
generation's oracles for `d` deliveries and other asks to sign, and no more calls of the batches of any class. It leaves out steps. -/
def Counts : Prop := ∀ (W : World) (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem) (Γ : Scheme) (F : Field₂) (M : EtaMac)
    (L L' : ℕ) (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (c : Party) (code : Party → Said κ → Bytes)
    (dg : Keygen.Signed.Digest G κ Γ) (B : Forger (signed G κ Γ L c) F M W) (k : ℕ),
  (∀ ik ρ hs, (dg ik ρ hs).Calls (fun _ => true) 1) →
  let A := onPair c code D nm Mac prf expandA dg k B
  (∀ d q, Generates c B d q → A.KeyCalls (· matches .inl (.inr (.start _))) 1 ∧ Bytes.Generates A (d + 2) (q + 302 * d)) ∧
    ∀ o m, B.BatchCalls o m → A.BatchCalls o m
/-- **The calls of the signers.** Each forger against the scheme calls its signer at most once for each delivery and each other
ask to sign. -/
def Signs : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem) (Γ : Scheme)
    [Nonempty Γ.Sig] (F : Field₂) (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L L' : ℕ) (C : Wire.Code F M L)
    (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (Fw : PairKey → Sid → Wire.Record F M L) (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (c : Party)
    (code : Party → Said κ → Bytes) (dg : Keygen.Signed.Digest G κ Γ) (strong : Bool)
    (B : Forger (signed G κ Γ L c) F M (.plain H expandA)) (m : ℕ) (j : Party) (pk : Γ.PK),
  B.KeyCalls (· matches .inr (.deliver ..) | .inr (.other ..)) m →
  (Keygen.Signed.toEuf c code D nm Mac prf expandA dg j (outside c e e' Fw expandA H C strong B) pk).Calls Sum.isRight m
/-- **Collisions are rare under a random oracle**: at most `(q + 301 d)² / 2^512` for a forger with at most `d` deliveries and other
asks to sign, and `q` classical calls of key generation's oracles, if the heads of the digests are written one to one. -/
def Rare : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem) (Γ : Scheme)
    (F : Field₂) (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L L' : ℕ) (C : Wire.Code F M L) (D : Keygen.Wire.Code G L')
    (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (Fw : PairKey → Sid → Wire.Record F M L) (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (c : Party)
    (code : Party → Said κ → Bytes) (pt : Keygen.Signed.Head Γ → Keygen.Cts κ) (strong : Bool)
    (B : Forger (signed G κ Γ L c) F M (.plain H expandA)) (d q : ℕ), Plain Γ code → Injective pt → Generates c B d q →
  collides c code e e' Fw D nm Mac prf expandA (Keygen.Signed.byOracle pt) H C strong B ≤ (q + 301 * d) ^ 2 / 2 ^ 512
/-- **The whole with signed broadcasts against ideal key generation and preprocessing.** Take every function in place of KMAC, every
digest of at most one call, the ordinary or the strong game, every set `J` of pairs, and every forger with its counts. It wins on `J` at
most as often as the sum, over the pairs in `J` of the first `n₁` runs, of the bound of `Bytes.Kmac.Realizes` for `onPair` at run 0, plus the
terms of the binding. It leaves out what that claim leaves out. -/
def Realizes : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem) (Γ : Scheme)
    [Nonempty Γ.Sig] (F : Field₂) (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L L' : ℕ) (C : Wire.Code F M L)
    (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (K : PairKey → Bytes × ℕ → Fin 256) (ι : (Fin 11 → Fq) ≃ G.E) (c : Party) (code : Party → Said κ → Bytes)
    (dg : Keygen.Signed.Digest G κ Γ) (strong : Bool) (B : Forger (signed G κ Γ L c) F M (.plain H expandA)) (J : Set ℕ)
    (n₁ n d q m r : ℕ) (b : Budget),
  Plain Γ code → (∀ ik ρ hs, (dg ik ρ hs).Calls (fun _ => true) 1) → Starts c B n₁ n →
  Generates c B d q → B.Counts m r → B.Within b →
  let W : World := .plain H expandA
  let Fw := Labels.wireDesign e e' L K
  let prf := Bytes.joint L K (Bytes.Kmac.design L' ι K)
  let A (k : ℕ) := onPair c code D nm Mac prf expandA dg k B
  let S (k : ℕ) := sim W (corrupt c) (Wire.seeds Fw)
    (Wire.toLink (corrupt c) C Fw (Bytes.bytesAt c D nm Mac prf expandA H 0 (A k)))
  chance c code e e' Fw D nm Mac prf expandA dg H C strong J B ≤
    ∑ k ∈ pairs J n₁, (W.Pr (Protocol.game W M strong (corrupt c) (S k)) + engineLoss F b m r +
      Bytes.Kmac.oneKeyLoss ι K c D nm Mac expandA (Bytes.oneRun c e e' Fw D nm Mac prf expandA H C strong 0 (A k))
        (d + 2) (q + 302 * d)) +
      binding c code e e' Fw D nm Mac prf expandA dg H C strong B n d q
/-- **Unforgeability of the whole with signed broadcasts**, in the ordinary and in the strong game. A forger with at most `N` signing
requests gives, for each pair in `J` of the first `n₁` runs, a forger of stock ML-DSA-65 with `t` given, by a signer of `P` passes. Its
chance on `J` is at most the sum, over these pairs, of the bound of `Bytes.Kmac.Unforgeable` for `onPair` at run 0, plus the terms of the
binding. In the strong game a signature counts as given once its attempt opens and passes. The claim
leaves out what `Realizes` leaves out, and the hiding of `t₀`. -/
def UnforgeableAt (K : PairKey → Bytes × ℕ → Fin 256) : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat)
    (G : Keygen.FieldQ) (κ : Keygen.Kem) (Γ : Scheme) [Nonempty Γ.Sig] (F : Field₂) (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
    (L L' : ℕ) (C : Wire.Code F M L) (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64)
    (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag) (ι : (Fin 11 → Fq) ≃ G.E) (c : Party) (code : Party → Said κ → Bytes)
    (dg : Keygen.Signed.Digest G κ Γ) (B : Forger (signed G κ Γ L c) F M (.plain H expandA)) (J : Set ℕ) (n₁ n d q m r N P : ℕ)
    (b : Budget),
  Plain Γ code → (∀ ik ρ hs, (dg ik ρ hs).Calls (fun _ => true) 1) → Starts c B n₁ n →
  Generates c B d q → B.Counts m r → B.Within b → B.Requests N → 6 ≤ P →
  let W : World := .plain H expandA
  let Fw := Labels.wireDesign e e' L K
  let prf := Bytes.joint L K (Bytes.Kmac.design L' ι K)
  let A (k : ℕ) := onPair c code D nm Mac prf expandA dg k B
  let B' (k : ℕ) := toOnline W (corrupt c)
    (sim W (corrupt c) (Wire.seeds Fw) (Wire.toLink (corrupt c) C Fw (Bytes.bytesAt c D nm Mac prf expandA H 0 (A k))))
  let w (T : W.Distinguisher (Vec 6 Fq)) := W.mlwe65 (Ladder.widenM widening T)
  let rare (strong : Bool) (k : ℕ) := N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (expandA rho))) + N / 2 ^ 299 + N * M.forgery +
    engineLoss F b m r + Bytes.Kmac.oneKeyLoss ι K c D nm Mac expandA
      (Bytes.oneRun c e e' Fw D nm Mac prf expandA H C strong 0 (A k)) (d + 2) (q + 302 * d)
  chance c code e e' Fw D nm Mac prf expandA dg H C false J B ≤
    ∑ k ∈ pairs J n₁, (W.euf65 true P (toStock W P (B' k)) +
      ∑ τ ∈ range N, (w (detachTest W false (B' k) τ) - w (detachTest W true (B' k) τ) + w (maskTest W P N (B' k) τ)) +
      rare false k) + binding c code e e' Fw D nm Mac prf expandA dg H C false B n d q ∧
  chance c code e e' Fw D nm Mac prf expandA dg H C true J B ≤
    ∑ k ∈ pairs J n₁, (W.suf65 true P (toStock W P (B' k)) +
      ∑ τ ∈ range N, (w (strongDetachTest W false (B' k) τ) - w (strongDetachTest W true (B' k) τ) +
        w (nearTest W N (B' k) τ) + w (strongMaskTest W P N (B' k) τ)) + N * Nunatak.count + N * P / 2 ^ 25600 + rare true k) +
      binding c code e e' Fw D nm Mac prf expandA dg H C true B n d q
/-- **These bounds for every function in place of KMAC.** -/
def Unforgeable : Prop := ∀ K, UnforgeableAt K
/-- **These bounds at KMACXOF256**, as `Labels.kmac` gives it. The digests and keyed hashes of the batches and of the proofs stay random
oracles, and the links' MAC, the names of key generation's pads, the digest of a run and the scheme stay as general as above. -/
def AtKmac : Prop := UnforgeableAt Labels.kmac
/-- The key of the seed and the vector `t₁` in `x`, with the matrix that the seed expands to. -/
def expanded (expandA : Rho → Mat) (x : Rho × Vec 6 (Fin 1024)) : PK := ⟨x.1, expandA x.1, x.2⟩
/-- ML-DSA-65 on ideal draws and fixed hash functions, with a signer of `P` passes. A public key is a string of bytes, and key generation
gives the standard's encoding of the seed and `t₁`. The verifier takes the seed and `t₁` that the bytes encode and expands the seed, and it
refuses bytes that encode no key. -/
abbrev mldsa (H : Bytes → Out) (expandA : Rho → Mat) (P : ℕ) : Scheme :=
  let Γ := (World.plain H expandA).mldsa false Stock.key P 55
  { PK := Bytes, SK := Γ.SK, Sig := Sig, sign := Γ.sign
    keygen := (fun k => ((PK.of k.1.1 k.1.2).encode, k.2)) <$> Γ.keygen
    verify k m σ := (partialInv (fun x => (expanded expandA x).encode) k).elim (pure False) fun x =>
      accepts (World.plain H expandA).hash 55 (expanded expandA x) m σ }
instance (H : Bytes → Out) (expandA : Rho → Mat) (P : ℕ) : Nonempty (mldsa H expandA P).Sig := ⟨⟨[], 0, fun _ => false⟩⟩
/-- The forger of the stock game that encodes its challenge key and runs `B` on the bytes. -/
def encoded {H : Bytes → Out} {expandA : Rho → Mat} {P : ℕ} (B : (mldsa H expandA P).Forger (Bytes × Sig)) :
    ((World.plain H expandA).mldsa false Stock.key P 55).Forger (Bytes × Sig) := fun k => B (PK.of k.1 k.2).encode
/-- **The binding at ML-DSA-65.** If the links sign with ML-DSA-65, the code is one to one and the digest is a random oracle that reads
the bytes of the three keys and the mark of an import, the premise on the scheme holds, and the binding costs two terms of ML-DSA-65's
own EUF-CMA and two numbers. The forger of the game names any bytes
as the corrupt party's key and in the lists of other groups. The oracle also reads the roles of an import, which the design's digest
leaves out. No event compares them. -/
def AtMldsa : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem) (P : ℕ)
    (F : Field₂) (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L L' : ℕ) (C : Wire.Code F M L) (D : Keygen.Wire.Code G L')
    (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (Fw : PairKey → Sid → Wire.Record F M L) (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (c : Party)
    (code : Party → Said κ → Bytes) (pt : Bool × (Party → Bytes) → Keygen.Cts κ) (strong : Bool)
    (B : Forger (signed G κ (mldsa H expandA P) L c) F M (.plain H expandA)) (n d q : ℕ), (∀ j, Injective (code j)) → Injective pt →
  let dg := Keygen.Signed.byOracle (Γ := mldsa H expandA P) pt
  let link (j : Party) := (World.plain H expandA).euf65 false P
    (encoded (Keygen.Signed.toEuf c code D nm Mac prf expandA dg j (outside c e e' Fw expandA H C strong B)))
  Plain (mldsa H expandA P) code ∧ binding c code e e' Fw D nm Mac prf expandA dg H C strong B n d q =
    link (c + 1) + link (c + 2) + (q + 301 * d) ^ 2 / 2 ^ 512 + n ^ 2 / 2 ^ 255
end Nunatak.Whole.Signed
