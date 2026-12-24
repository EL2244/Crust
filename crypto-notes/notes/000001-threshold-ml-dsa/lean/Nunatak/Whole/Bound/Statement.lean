import Nunatak.Whole.Bytes.Kmac.Statement
import Nunatak.Engine.Keygen.Statement.Bind
/-! # Nunatak as a whole, with a check that binds a run

`Whole.Bytes` takes the broadcasts of rounds 0 and 1 of key generation as authenticated and bound to their run. A check of a digest
of the run needs less (`Keygen.Statement.Bind`). The broadcasts of round 0 carry no authentication, and those of round 1 are
authenticated by their sender alone. This file puts the batches and signing on the keys of that game, and reduces a forgery to the
game of `Whole.Bytes`, and so to stock ML-DSA-65.

**The forger.** It corrupts one party `c` from the start and runs the network. In its first stage it starts runs, each with one
*instance* of each honest party, and delivers their messages. It may give an instance the broadcasts of any run. It then names a
pair: one instance of each honest party, from one run or from two (`pairAt`). In its second stage it runs batches and signing on
what these two instances hold, as in `Whole.Statement`, and goes on with key generation as it likes. In both stages it may open
any instance.

**The game** (`chance`) counts a win on a pair in a set `J`. What follows the first stage is `Whole.after`: batches and signing if both
instances kept a share, and none if one did. A win there counts (`Wins`) if, at the end, one instance of the pair passed its check on
the digest of the other and was not opened, and no opened instance is paired with it. Two instances are *paired* if they hold the
same roles and heard the same three broadcasts of round 0. So the forger loses if it opens the instance or the one that heard it.
A win still counts if the other instance of the pair was opened after it formed its digest on other broadcasts, and the forger
replays what it sent. With a constant digest a replay of the lower honest party gives the forger a secret key and a win
(`Witness.replay_wins`), and a forger can then pose as party 0 with no opening at all (`Witness.impostor_wins`, if ML-KEM never fails). With a random oracle the
instance that hears the replay reaches its check and does not pass on the replayed digest (`Witness.replay_reaches`, `replay_stops`).

**The reduction** takes one pair at a time and runs the forger once. `onPair k` is a forger of `Whole.Bytes` that starts one run.
It passes the asks of the two instances of pair `k` on to that run, and plays all other instances itself (`Keygen.Bind.others`).

**The claims.** `Reduces`: a win is a win of `onPair k` for a pair `k` in `J` of the `n₁` runs of the first stage, up to a collision of the
digest and `n² / 2^255` for two equal fresh strings in the `n` runs of both stages. So a forger that fixes its pair ahead pays one
term, and one that chooses pays `n₁²` terms. By hand, a forger that uses many keys after all were made and picks its target last
pays `n₁²` terms too: for each pair, name it and open the other instances. It then pays the terms of the binding for each pair, and
the honest parties' calls of the oracles on the opened keys count among its own. `Counts` carries the forger's counts over. `Rare`
bounds the collision when the digest is a random oracle. `Realizes` and `Unforgeable` join these with the bounds of `Whole.Bytes.Kmac`,
whose PRF terms are under one key, and `AtKmac` is the second at KMACXOF256.

**Assumptions**: those of `Whole.Bytes.Kmac`, for the solvers of each pair, and one on the digest, which is any program with at most one
call of the oracles. For the random oracle `Keygen.Bind.byOracle` the term is a number (`binding`). If the digest is SHA3-512,
which the game already takes as a random oracle for the name of a run, this is the form to quote. For a fixed function,
`collides` is the chance that the game itself finds two inputs with one value, and `Keygen.Bind.Finds` (`Keygen.Statement.Order`) gives a
written finder for it. These inputs are values, so a collision is one of a hash on bytes only under a one-to-one coding of the
broadcasts. The term for ML-KEM is written for IND-CCA and is one of IND-CPA,
with replays too (`Keygen.Statement.Passive`).

**Sizes.** Each term of `Whole.Bytes.Kmac` is paid `n₁²` times, where links that are bound to their run pay it `n₁` times. Take the sizes of
`Whole.Bytes` with `2^128` calls and `n = n₁ = 2^20`. The slips then give `2^-25.6` by hand (`Witness.keys_window`), key generation's numbers `2^-79`
(`Witness.slack_pairs`), the PRF terms `2^-54` at the solvers' work of `2^157` bytes if a search for the key is the best attack on KMAC, the
collision less than `2^-255` and the
fresh strings `2^-215` (`Witness.sizes`). The slips reach 1 at about `2^193.6 / n₁²` calls, and at `n₁ = 2^33` for `2^128` calls.
**The terms for the hard problems set the margin.** Take 181 bits for a forgery and for ML-DSA-65's instance of MLWE, with the
advantage linear in the work, which is a heuristic. By hand, the stock forger's terms leave 141 bits, or 106 with the simulator's
factor `2^35`. The `2^105.6` terms of MLWE leave 75 or 40 bits, and 152 or 117 if they are priced at the masks' own distribution. So at
`2^128` calls the bound passes 1 with that factor, from `n₁ = 2^9` on, and it passes 1 at the plain price of MLWE. With neither, these terms
sum to less than `2^-12`, and the stock forger's terms lead (`Witness.leading`).

The square is a loss of this proof, and no attack is known that meets it. By hand, only the two hops on ML-KEM need all pairs,
since the instances that meet form at most `n₁` pairs, and this holds with openings too. `Whole.Late.Statement` bounds the same game
with `n₁` terms for signing, the engine and the stock forger. No claim counts steps. Each solver runs the forger once and the honest
code of all other instances.

**What is not covered.**

* *The authentication of round 1 is ideal.* It is a signature or a MAC that names the sender, on the digest and the ciphertexts
  together, and the caller checks it. No term pays for a forgery here, and its keys do not leak. `Whole.Signed` pays two terms of
  unforgeability under chosen messages for signatures. MACs are left out there, and by hand a key of the honest pair gives up to
  `2 n` tags.
* *The binding rests on new randomness.* Each fresh string and each coin of ML-KEM is a new uniform draw, with no term for the
  streams that give them, and no state is copied or restored.
* *An instance that waits for round 1 stays open to the network.* If it is opened before it forms its digest, the forger can pair
  it with a new instance, and holds the key that this one keeps. The two are paired, so the win does not count. The witnesses
  show this for an opening before round 0 (`Witness.reviver_forges` with `Witness.reviver_uncounted`).
* *One key is in use.* The first stage calls no oracle of the engine, so no earlier key serves a batch before the forger names
  its pair. Batches between two instances of which neither passed its check on the digest of the other are left out too. By
  hand, such instances hold different pair keys unless the forger knows both. A forger that opens one instance of a pair can set
  the public key that the other keeps, so a party may hold two shares under one public key. By hand no forgery follows, since the
  forger can play the planted instance itself.
* Runs of an honest party with other peers or under another number, imports of a key, and their digests.
* All that `Whole.Bytes`, `Whole.Bytes.Kmac` and `Keygen.Statement.Bind` leave out. Among it: the link between two honest signers in signing
  is ideal, corruption is static, one party is always corrupt, and calls are classical. -/
noncomputable section
namespace Nunatak.Whole.Bound
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine
open Nunatak.Whole.Bytes (Both wired)
open scoped BigOperators
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

section Calls
variable (G : Keygen.FieldQ) (κ : Keygen.Kem) (L : ℕ)
/-- The calls of key generation's game with the binding: its oracles and its asks, with bytes as records. -/
abbrev BindCall := Keygen.Call G κ ⊕ Keygen.Bind.Ask G κ (Raw L)
/-- Their answers. -/
abbrev BindReply : BindCall G κ L → Type := Two Keygen.Call.Reply Keygen.Bind.Ask.Reply
variable {G κ L}
/-- One ask of that game. -/
def ask (x : Keygen.Bind.Ask G κ (Raw L)) : Prog (BindCall G κ L) (BindReply G κ L) x.Reply := call (R := BindReply G κ L) (.inr x)
/-- The forger's calls: a read of a share or of a record is refused, since an opening shows more, and every other call is passed
on. -/
def guard : (x : BindCall G κ L) → Prog (BindCall G κ L) (BindReply G κ L) (BindReply G κ L x)
  | .inr (.share ..) => pure none
  | .inr (.batch ..) => pure none
  | x => call x
/-- The pair that the number `k` names: for each honest party, the run of its instance. The numbers below `n²` name the pairs of
the first `n` runs. -/
def pairAt (c : Party) (k : ℕ) : Party → ℕ := Keygen.Bind.pair c k.unpair.1 k.unpair.2
variable (G κ L) in
/-- The pairs of instances, as the rest of the protocol meets them. The notes of the game, and not this record, keep the
openings. -/
abbrev paired (c : Party) : Runs L := ⟨BindCall G κ L, BindReply G κ L, fun k i => ask (.share (pairAt c k i) i),
  fun k i p s => ask (.batch (pairAt c k i) i p s), fun k i => Option.map Prod.snd <$> ask (.link (pairAt c k i) i),
  fun _ => none, fun _ => guard⟩
end Calls

variable {G : Keygen.FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} (c : Party) (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
  (Fw : PairKey → Sid → Wire.Record F M L) (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64)
  (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag) (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (expandA : Rho → Mat)
  (dg : Keygen.Bind.Digest G κ)

/-! ## The game -/
/-- **All that lies outside key generation**: the forger's first stage, then the batches and signing with its second stage. It
gives the pair that the forger named, and whether the forger won there. -/
def outside [EarlyRule] (H : Bytes → Out) (C : Wire.Code F M L) (strong : Bool)
    (B : Forger (paired G κ L c) F M (.plain H expandA)) : Keygen.Bind.Adversary G κ (Raw L) (ℕ × Prop) := do
  let ((k, x), _) ← B.one
  (k, ·) <$> after c e e' Fw H expandA C strong k (B.two k x)
/-- The win counts if one instance of the pair passed its check on the digest of the other and was not opened, and no opened
instance is paired with it. -/
def Wins (y : ℕ × Prop) (N : List (Keygen.Bind.Note κ)) : Prop :=
  let run := pairAt c y.1
  y.2 ∧ ∃ i n, N[run i]? = some n ∧ n.passed i = some (run (Keygen.third i c)) ∧ ¬ n.opened i ∧
    ∀ a n', Keygen.Bind.Paired c N (run i) i a → N[a]? = some n' → ¬ n'.opened (Keygen.third i c)
/-- **The game of the whole with the binding**: the chance that the forger wins, ordinary or strong, on a pair in `J`. With `J` the set
of all numbers, every win that `Wins` admits counts. -/
def chance [EarlyRule] (H : Bytes → Out) (C : Wire.Code F M L) (strong : Bool) (J : Set ℕ)
    (B : Forger (paired G κ L c) F M (.plain H expandA)) : ℝ :=
  Keygen.Bind.chance c D nm Mac prf expandA dg (fun y N => Wins c y N ∧ y.1 ∈ J) (outside c e e' Fw expandA H C strong B)
/-- The chance that two instances in this game hold one digest of different inputs. -/
def collides [EarlyRule] (H : Bytes → Out) (C : Wire.Code F M L) (strong : Bool)
    (B : Forger (paired G κ L c) F M (.plain H expandA)) : ℝ :=
  Keygen.Bind.chance c D nm Mac prf expandA dg (fun _ => Keygen.Bind.Collides) (outside c e e' Fw expandA H C strong B)
/-- **The terms of the binding**, for `n` runs, `d` deliveries and `q` calls of key generation's oracles: a collision of the digest, which is
a number for the random oracle, and two equal fresh strings. -/
def binding [EarlyRule] (H : Bytes → Out) (C : Wire.Code F M L) (strong : Bool)
    (B : Forger (paired G κ L c) F M (.plain H expandA)) (n d q : ℕ) : ℝ :=
  (if dg = Keygen.Bind.byOracle then (q + 301 * d : ℝ) ^ 2 / 2 ^ 512 else collides c e e' Fw D nm Mac prf expandA dg H C strong B) +
    n ^ 2 / 2 ^ 255

/-! ## The reduction -/
/-- What the reduction keeps: the instances that it plays, and the two broadcasts of round 0 of the run below. -/
abbrev Kept (G : Keygen.FieldQ) (κ : Keygen.Kem) (L L' : ℕ) :=
  List (Keygen.Bind.Run G κ (Both L L')) × (Party → Option (Keygen.Bind.Sent G κ))
/-- `Keygen.Bind.others` for pair `k`, over the calls of `Whole.Bytes`. -/
def front (k : ℕ) (x : BindCall G κ L) (s : Kept G κ L L') : Bytes.RunProg G κ L L' (BindReply G κ L x × Kept G κ L L') :=
  (Keygen.Bind.others c D nm Mac prf expandA dg (pairAt c k) x s).via fun y => call (R := Bytes.RunReply G κ L L') (.inl y)
/-- **The forger of `Whole.Bytes` for pair `k`.** It runs both stages of `B` over `front`, and passes the calls of the batches on. It names
run 0 if `B` names pair `k`, and else a run that it never starts. -/
def onPair {W : World} (k : ℕ) (B : Forger (paired G κ L c) F M W) : Forger (wired G κ L L') F M W where
  σ := (ℕ × B.σ) × Kept G κ L L'
  first := (fun r => (if r.1.1.1 = k then 0 else 1, r.1.1, r.2)) <$>
    B.one.serve (front c D nm Mac prf expandA dg k) ([], fun _ => none)
  rest y pk both :=
    let R := Two (Bytes.RunReply G κ L L') (BatchReply F M W)
    Prod.fst <$> (B.two y.1.1 y.1.2 pk both).serve (fun
      | .inl x, s => (front c D nm Mac prf expandA dg k x s).via fun z => call (R := R) (.inl z)
      | .inr x, s => (·, s) <$> call (R := R) (.inr x)) y.2
/-- The forger starts at most `n₁` runs in its first stage, and at most `n` over both stages. -/
def Starts {W : World} (B : Forger (paired G κ L c) F M W) (n₁ n : ℕ) : Prop :=
  B.first.Calls (· matches .inr (.start _)) n₁ ∧ B.KeyCalls (· matches .inr (.start _)) n
/-- The pairs in `J` of the first `n₁` runs. -/
def pairs (J : Set ℕ) (n₁ : ℕ) : Finset ℕ := {k ∈ range (n₁ ^ 2) | k ∈ J}
/-- The forger's counts in key generation, over both stages: at most `d` deliveries and `q` calls of its oracles. -/
def Generates {W : World} (B : Forger (paired G κ L c) F M W) (d q : ℕ) : Prop :=
  B.KeyCalls (· matches .inr (.deliver ..)) d ∧ B.KeyCalls Sum.isLeft q

/-! ## The claims -/
/-- **One pair at a time.** For every digest and set `J` of pairs, a forger that starts at most `n₁` runs in its first stage and `n` in all
wins on `J` at most as often as the sum, over the pairs in `J` of the first `n₁` runs, of the chance that `onPair` wins the game of
`Whole.Bytes` on run 0, plus the chance of a collision and `n² / 2^255`. The claim rests on no assumption, and leaves out how rare a
collision is. -/
def Reduces : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem) (F : Field₂)
    (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L L' : ℕ) (C : Wire.Code F M L) (D : Keygen.Wire.Code G L')
    (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (Fw : PairKey → Sid → Wire.Record F M L) (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (c : Party)
    (dg : Keygen.Bind.Digest G κ) (strong : Bool) (B : Forger (paired G κ L c) F M (.plain H expandA)) (J : Set ℕ) (n₁ n : ℕ),
  Starts c B n₁ n →
  chance c e e' Fw D nm Mac prf expandA dg H C strong J B ≤
    ∑ k ∈ pairs J n₁, Bytes.chance c e e' Fw D nm Mac prf expandA H C strong {0} (onPair c D nm Mac prf expandA dg k B) +
      collides c e e' Fw D nm Mac prf expandA dg H C strong B + n ^ 2 / 2 ^ 255
/-- **The counts.** If the digest makes at most one call, `onPair` starts one run, makes two deliveries more than the forger, at most 301
more calls of key generation's oracles for each delivery, and no more calls of the batches of any class. It leaves out steps. -/
def Counts : Prop := ∀ (W : World) (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem) (F : Field₂) (M : EtaMac) (L L' : ℕ)
    (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (c : Party) (dg : Keygen.Bind.Digest G κ)
    (B : Forger (paired G κ L c) F M W) (k : ℕ), (∀ ρ hs, (dg ρ hs).Calls (fun _ => true) 1) →
  let A := onPair c D nm Mac prf expandA dg k B
  (∀ d q, Generates c B d q → A.KeyCalls (· matches .inl (.inr (.start _))) 1 ∧ Bytes.Generates A (d + 2) (q + 301 * d)) ∧
    ∀ o m, B.BatchCalls o m → A.BatchCalls o m
/-- **Collisions are rare under a random oracle**: at most `(q + 301 d)² / 2^512` for a forger with at most `d` deliveries and `q`
classical calls of key generation's oracles. -/
def Rare : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem) (F : Field₂)
    (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L L' : ℕ) (C : Wire.Code F M L) (D : Keygen.Wire.Code G L')
    (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (Fw : PairKey → Sid → Wire.Record F M L) (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (c : Party)
    (strong : Bool) (B : Forger (paired G κ L c) F M (.plain H expandA)) (d q : ℕ), Generates c B d q →
  collides c e e' Fw D nm Mac prf expandA Keygen.Bind.byOracle H C strong B ≤ (q + 301 * d) ^ 2 / 2 ^ 512
/-- **The whole with the binding against ideal key generation and preprocessing.** Take every function in place of KMAC, every digest
of at most one call, the ordinary or the strong game, every set `J` of pairs, and every forger with its counts. It wins on `J` at most as
often as the sum, over the pairs in `J` of the first `n₁` runs, of the bound of `Bytes.Kmac.Realizes` for `onPair` at run 0, plus the terms
of the binding. It leaves out a forged authentication in round 1, and what that claim leaves out. -/
def Realizes : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem) (F : Field₂)
    (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L L' : ℕ) (C : Wire.Code F M L) (D : Keygen.Wire.Code G L')
    (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (K : PairKey → Bytes × ℕ → Fin 256) (ι : (Fin 11 → Fq) ≃ G.E) (c : Party) (dg : Keygen.Bind.Digest G κ)
    (strong : Bool) (B : Forger (paired G κ L c) F M (.plain H expandA)) (J : Set ℕ) (n₁ n d q m r : ℕ) (b : Budget),
  (∀ ρ hs, (dg ρ hs).Calls (fun _ => true) 1) → Starts c B n₁ n → Generates c B d q → B.Counts m r → B.Within b →
  let W : World := .plain H expandA
  let Fw := Labels.wireDesign e e' L K
  let prf := Bytes.joint L K (Bytes.Kmac.design L' ι K)
  let A (k : ℕ) := onPair c D nm Mac prf expandA dg k B
  let S (k : ℕ) := sim W (corrupt c) (Wire.seeds Fw)
    (Wire.toLink (corrupt c) C Fw (Bytes.bytesAt c D nm Mac prf expandA H 0 (A k)))
  chance c e e' Fw D nm Mac prf expandA dg H C strong J B ≤
    ∑ k ∈ pairs J n₁, (W.Pr (Protocol.game W M strong (corrupt c) (S k)) + engineLoss F b m r +
      Bytes.Kmac.oneKeyLoss ι K c D nm Mac expandA (Bytes.oneRun c e e' Fw D nm Mac prf expandA H C strong 0 (A k))
        (d + 2) (q + 301 * d)) +
      binding c e e' Fw D nm Mac prf expandA dg H C strong B n d q
/-- **Unforgeability of the whole with the binding**, in the ordinary and in the strong game. A forger with at most `N` signing
requests gives, for each pair in `J` of the first `n₁` runs, a forger of stock ML-DSA-65 with `t` given, by a signer of `P` passes. Its
chance on `J` is at most the sum, over these pairs, of the bound of `Bytes.Kmac.Unforgeable` for `onPair` at run 0, plus the terms of the
binding. In the strong game a signature counts as given once its attempt opens and passes. The claim leaves out what `Realizes`
leaves out, and the hiding of `t₀`. -/
def UnforgeableAt (K : PairKey → Bytes × ℕ → Fin 256) : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat)
    (G : Keygen.FieldQ) (κ : Keygen.Kem) (F : Field₂) (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (L L' : ℕ) (C : Wire.Code F M L)
    (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (ι : (Fin 11 → Fq) ≃ G.E) (c : Party) (dg : Keygen.Bind.Digest G κ)
    (B : Forger (paired G κ L c) F M (.plain H expandA)) (J : Set ℕ) (n₁ n d q m r N P : ℕ) (b : Budget),
  (∀ ρ hs, (dg ρ hs).Calls (fun _ => true) 1) → Starts c B n₁ n → Generates c B d q → B.Counts m r → B.Within b →
  B.Requests N → 6 ≤ P →
  let W : World := .plain H expandA
  let Fw := Labels.wireDesign e e' L K
  let prf := Bytes.joint L K (Bytes.Kmac.design L' ι K)
  let A (k : ℕ) := onPair c D nm Mac prf expandA dg k B
  let B' (k : ℕ) := toOnline W (corrupt c)
    (sim W (corrupt c) (Wire.seeds Fw) (Wire.toLink (corrupt c) C Fw (Bytes.bytesAt c D nm Mac prf expandA H 0 (A k))))
  let w (T : W.Distinguisher (Vec 6 Fq)) := W.mlwe65 (Ladder.widenM widening T)
  let rare (strong : Bool) (k : ℕ) := N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (expandA rho))) + N / 2 ^ 299 + N * M.forgery +
    engineLoss F b m r + Bytes.Kmac.oneKeyLoss ι K c D nm Mac expandA
      (Bytes.oneRun c e e' Fw D nm Mac prf expandA H C strong 0 (A k)) (d + 2) (q + 301 * d)
  chance c e e' Fw D nm Mac prf expandA dg H C false J B ≤
    ∑ k ∈ pairs J n₁, (W.euf65 true P (toStock W P (B' k)) +
      ∑ τ ∈ range N, (w (detachTest W false (B' k) τ) - w (detachTest W true (B' k) τ) + w (maskTest W P N (B' k) τ)) +
      rare false k) + binding c e e' Fw D nm Mac prf expandA dg H C false B n d q ∧
  chance c e e' Fw D nm Mac prf expandA dg H C true J B ≤
    ∑ k ∈ pairs J n₁, (W.suf65 true P (toStock W P (B' k)) +
      ∑ τ ∈ range N, (w (strongDetachTest W false (B' k) τ) - w (strongDetachTest W true (B' k) τ) +
        w (nearTest W N (B' k) τ) + w (strongMaskTest W P N (B' k) τ)) + N * Nunatak.count + N * P / 2 ^ 25600 + rare true k) +
      binding c e e' Fw D nm Mac prf expandA dg H C true B n d q
/-- **These bounds for every function in place of KMAC.** -/
def Unforgeable : Prop := ∀ K, UnforgeableAt K
/-- **These bounds at KMACXOF256**, as `Labels.kmac` gives it. The digests and keyed hashes of the batches and of the proofs stay random
oracles, and the links' MAC, the names of key generation's pads and the digest of a run stay as general as above. -/
def AtKmac : Prop := UnforgeableAt Labels.kmac
end Nunatak.Whole.Bound
