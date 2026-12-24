import Nunatak.Whole.Signed.Statement
import Nunatak.Whole.Late.Statement
import Nunatak.Engine.Keygen.Statement.Signed.Order
/-! # Nunatak as a whole, with signed broadcasts, by instances

This file joins two results on one game. `Whole.Signed` puts a real signature on round 1 of key generation, and pays every other term
once for each pair of instances. `Whole.Late` pays the terms of stock ML-DSA-65, of signing and of the engine once for each instance
of one honest party, with an ideal signature. Here the bound has the form of `Whole.Late`, and the game is that of `Whole.Signed` with
a wider win (`later`).

**The wider win** counts also beside an opened instance that is paired with the named one, if that instance formed its digest
while the named one was silent (`Keygen.Statement.Order`). So an opening harms no instance that speaks after the opened one has
answered round 1. `Wider` states the easy side alone: each win of `Whole.Signed` is such a win, so the bounds here hold for both games.
`Back` is the other side: the wider win costs the game of `Whole.Signed` at most the two forgers, a collision and `n² / 2^255` more. By hand
the last term suffices. So the wider win is a reading of the rule on openings, and gives the forger no power. Through `Back` the bounds
of `Whole.Signed` reach the wider win at the binding twice.

**The reductions** are those of `Whole.Late`, run on `Signed.stripped`, the forger that draws the signing keys, with the constant digest
below it. Each runs the forger once.

**The claims.** `Reduces` is `Signed.Reduces` for `Late.onPair`. `Counts` carries the counts over. `Realizes` and `Unforgeable` have at most `n₁` terms for signing and the
engine, at most `n₁²` terms for key generation, and the terms of the binding once (`Signed.binding`): two terms of EUF-CMA, a collision of
the digest and `n² / 2^255`. The wider win costs `n² / 2^255` more. `AtKmac` is the second at KMACXOF256. `Signed.Signs` counts the calls of the two signers, and
`Signed.AtMldsa` gives the binding at ML-DSA-65.

**Assumptions, sizes and limits.** The assumptions are those of `Whole.Signed`. The sizes are those
of `Whole.Late`, with 302 calls in place of 301 for each delivery. So at `2^128` calls and `2^20` runs, under the heuristic prices
given there, the bound passes 1 with the simulator's factor, and also at the plain price of MLWE. With a random oracle as the digest,
the numbers of the binding and the term of the wider win sum to less than `2^-213`. The two terms of EUF-CMA come to `2^-52` at work `2^128` and 181 bits. Their forgers run the batches too, and at that work
of `2^157` bytes the terms are `2^-23`, which leads the `2^-32` of the best case of `Whole.Late`, or `2^-94` for a scheme at 252 bits
(`Witness.later_sizes`). All that
`Whole.Signed` leaves out is left out here too, and no claim counts steps. -/
noncomputable section
namespace Nunatak.Whole.Signed.Late
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine
open Nunatak.Whole.Bytes (Both)
open Nunatak.Whole.Bound (pairs pairAt)
open Nunatak.Whole.Late (atRun firsts)
open Nunatak.Engine.Keygen.Signed (Scheme Said Plain Note bases flat)
open scoped BigOperators
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

variable {G : Keygen.FieldQ} {κ : Keygen.Kem} {Γ : Scheme} {F : Field₂} {M : EtaMac} {L L' : ℕ} (c : Party)
/-- The win of `Signed.Wins`, which counts also beside an opened instance that is paired with the named one, if its digest is older. -/
def WinsLater (y : ℕ × Prop) (past : List (List (Keygen.Bind.Note κ))) (N : List (Note κ Γ)) : Prop :=
  let run := pairAt c y.1
  y.2 ∧ ∃ i n, N[run i]? = some n ∧ (n.passed i = some (run (Keygen.third i c)) ∨ (n.forged i).isSome) ∧ ¬ n.opened i ∧
    ∀ a n', Keygen.Bind.Paired c (bases N) (run i) i a → N[a]? = some n' → n'.opened (Keygen.third i c) →
      Keygen.Bind.Older c past (run i) i a
/-- **The game with the wider win**, on a pair in `J`. -/
def later [EarlyRule] (code : Party → Said κ → Bytes) (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (Fw : PairKey → Sid → Wire.Record F M L)
    (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (expandA : Rho → Mat) (dg : Keygen.Signed.Digest G κ Γ) (H : Bytes → Out)
    (C : Wire.Code F M L) (strong : Bool) (J : Set ℕ) (B : Forger (signed G κ Γ L c) F M (.plain H expandA)) : ℝ :=
  Keygen.Signed.timed c code D nm Mac prf expandA dg (fun y past N => WinsLater c y past N ∧ y.1 ∈ J)
    (outside c e e' Fw expandA H C strong B)

/-- **The win is wider**: the game of `Whole.Signed` is won at most as often. -/
def Wider : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat)
    (G : Keygen.FieldQ) (κ : Keygen.Kem) (Γ : Scheme) (F : Field₂) (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
    (L L' : ℕ) (C : Wire.Code F M L) (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64)
    (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag) (Fw : PairKey → Sid → Wire.Record F M L)
    (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (c : Party) (code : Party → Said κ → Bytes)
    (dg : Keygen.Signed.Digest G κ Γ) (strong : Bool) (B : Forger (signed G κ Γ L c) F M (.plain H expandA)) (J : Set ℕ),
  Plain Γ code → chance c code e e' Fw D nm Mac prf expandA dg H C strong J B ≤ later c code e e' Fw D nm Mac prf expandA dg H C strong J B
/-- **The other side.** The wider win has at most the chance of the win of `Whole.Signed`, the two forgers, a collision and `n² / 2^255`. -/
def Back : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat)
    (G : Keygen.FieldQ) (κ : Keygen.Kem) (Γ : Scheme) [Nonempty Γ.Sig] (F : Field₂) (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
    (L L' : ℕ) (C : Wire.Code F M L) (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64)
    (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag) (Fw : PairKey → Sid → Wire.Record F M L)
    (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (c : Party) (code : Party → Said κ → Bytes)
    (dg : Keygen.Signed.Digest G κ Γ) (strong : Bool) (B : Forger (signed G κ Γ L c) F M (.plain H expandA)) (J : Set ℕ) (n₁ n : ℕ),
  Plain Γ code → Starts c B n₁ n →
  later c code e e' Fw D nm Mac prf expandA dg H C strong J B ≤ chance c code e e' Fw D nm Mac prf expandA dg H C strong J B +
    (forgeries c code e e' Fw D nm Mac prf expandA dg H C strong B + collides c code e e' Fw D nm Mac prf expandA dg H C strong B) +
    n ^ 2 / 2 ^ 255
/-- **One pair at a time**: `Signed.Reduces` for the wider win, and for the forger that names its run only if the pair has met. -/
def Reduces : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat)
    (G : Keygen.FieldQ) (κ : Keygen.Kem) (Γ : Scheme) [Nonempty Γ.Sig] (F : Field₂) (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
    (L L' : ℕ) (C : Wire.Code F M L) (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64)
    (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag) (Fw : PairKey → Sid → Wire.Record F M L)
    (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (c : Party) (code : Party → Said κ → Bytes)
    (dg : Keygen.Signed.Digest G κ Γ) (strong : Bool) (B : Forger (signed G κ Γ L c) F M (.plain H expandA)) (J : Set ℕ) (n₁ n : ℕ),
  Plain Γ code → Starts c B n₁ n →
  later c code e e' Fw D nm Mac prf expandA dg H C strong J B ≤
    ∑ k ∈ pairs J n₁, Bytes.chance c e e' Fw D nm Mac prf expandA H C strong {0}
        (Whole.Late.onPair c D nm Mac prf expandA flat k (stripped c code dg B)) +
      forgeries c code e e' Fw D nm Mac prf expandA dg H C strong B +
      collides c code e e' Fw D nm Mac prf expandA dg H C strong B + n ^ 2 / 2 ^ 255 + n ^ 2 / 2 ^ 255
/-- **The counts.** If the digest makes at most one call, the forger for one pair keeps the counts of `Signed.Counts`, and the forger for
one instance makes no more calls of the batches of any class than the given forger. It leaves out steps. -/
def Counts : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (G : Keygen.FieldQ) (κ : Keygen.Kem) (Γ : Scheme) (F : Field₂) (M : EtaMac)
    (L L' : ℕ) (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
    (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (c : Party) (code : Party → Said κ → Bytes)
    (dg : Keygen.Signed.Digest G κ Γ) (B : Forger (signed G κ Γ L c) F M (.plain H expandA)),
  (∀ ik ρ hs, (dg ik ρ hs).Calls (fun _ => true) 1) →
  (∀ k d q, Generates c B d q →
    Bytes.Generates (Whole.Late.onPair c D nm Mac prf expandA flat k (stripped c code dg B)) (d + 2) (q + 302 * d)) ∧
    (∀ j o m, B.BatchCalls o m → ∀ y, ((atRun c D nm Mac prf expandA flat H j (stripped c code dg B)).rest y).Calls o m) ∧
    ∀ k, let A := Whole.Late.onPair c D nm Mac prf expandA flat k (stripped c code dg B)
      (∀ d q, Generates c B d q → A.KeyCalls (· matches .inl (.inr (.start _))) 1) ∧ ∀ o m, B.BatchCalls o m → A.BatchCalls o m
/-- **The whole with signed broadcasts against ideal key generation and preprocessing, by instances.** The premises are those of
`Signed.Realizes`, and the win is the wider one, which costs `n² / 2^255` once. Each run of party `c + 1` among the pairs in `J` pays the chance of the engine's simulator in
`Statement.Protocol`'s game and the terms of the engine. Each pair pays the terms of key generation, and the binding is paid once. -/
def Realizes : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat)
    (G : Keygen.FieldQ) (κ : Keygen.Kem) (Γ : Scheme) [Nonempty Γ.Sig] (F : Field₂) (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
    (L L' : ℕ) (C : Wire.Code F M L) (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64)
    (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag) (K : PairKey → Bytes × ℕ → Fin 256) (ι : (Fin 11 → Fq) ≃ G.E) (c : Party)
    (code : Party → Said κ → Bytes) (dg : Keygen.Signed.Digest G κ Γ) (strong : Bool)
    (B : Forger (signed G κ Γ L c) F M (.plain H expandA)) (J : Set ℕ) (n₁ n d q m r : ℕ) (b : Budget),
  Plain Γ code → (∀ ik ρ hs, (dg ik ρ hs).Calls (fun _ => true) 1) → Starts c B n₁ n → Generates c B d q → B.Counts m r →
  B.Within b →
  let W : World := .plain H expandA
  let Fw := Labels.wireDesign e e' L K
  let prf := Bytes.joint L K (Bytes.Kmac.design L' ι K)
  let A := stripped c code dg B
  let S (j : ℕ) := sim W (corrupt c) (Wire.seeds Fw) (Wire.toLink (corrupt c) C Fw (atRun c D nm Mac prf expandA flat H j A))
  later c code e e' Fw D nm Mac prf expandA dg H C strong J B ≤
    ∑ j ∈ firsts J n₁, (W.Pr (Protocol.game W M strong (corrupt c) (S j)) + engineLoss F b m r) +
      ∑ k ∈ pairs J n₁, Bytes.Kmac.oneKeyLoss ι K c D nm Mac expandA (Bytes.oneRun c e e' Fw D nm Mac prf expandA H C strong 0
        (Whole.Late.onPair c D nm Mac prf expandA flat k A)) (d + 2) (q + 302 * d) +
      binding c code e e' Fw D nm Mac prf expandA dg H C strong B n d q + n ^ 2 / 2 ^ 255
/-- **Unforgeability of the whole with signed broadcasts, by instances**, in the ordinary and in the strong game. The premises are
those of `Signed.Unforgeable`, and the win is the wider one, which costs `n² / 2^255` once. Each run of party `c + 1` among the pairs in `J` pays a forger of stock ML-DSA-65 with `t`
given, `3N` or `4N` terms of ML-DSA-65's own MLWE instance, the term for the matrix, and the statistical terms of signing and of the
engine. Each pair pays the terms of key generation, and the binding is paid once. -/
def UnforgeableAt (K : PairKey → Bytes × ℕ → Fin 256) : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat)
    (G : Keygen.FieldQ) (κ : Keygen.Kem) (Γ : Scheme) [Nonempty Γ.Sig] (F : Field₂) (M : EtaMac) (e : B32 ≃ F.E) (e' : B32 ≃ M.F)
    (L L' : ℕ) (C : Wire.Code F M L) (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64)
    (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag) (ι : (Fin 11 → Fq) ≃ G.E) (c : Party)
    (code : Party → Said κ → Bytes) (dg : Keygen.Signed.Digest G κ Γ) (B : Forger (signed G κ Γ L c) F M (.plain H expandA))
    (J : Set ℕ) (n₁ n d q m r N P : ℕ) (b : Budget),
  Plain Γ code → (∀ ik ρ hs, (dg ik ρ hs).Calls (fun _ => true) 1) → Starts c B n₁ n → Generates c B d q → B.Counts m r →
  B.Within b → B.Requests N → 6 ≤ P →
  let W : World := .plain H expandA
  let Fw := Labels.wireDesign e e' L K
  let prf := Bytes.joint L K (Bytes.Kmac.design L' ι K)
  let A := stripped c code dg B
  let B' (j : ℕ) := toOnline W (corrupt c)
    (sim W (corrupt c) (Wire.seeds Fw) (Wire.toLink (corrupt c) C Fw (atRun c D nm Mac prf expandA flat H j A)))
  let w (T : W.Distinguisher (Vec 6 Fq)) := W.mlwe65 (Ladder.widenM widening T)
  let rare := N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (expandA rho))) + N / 2 ^ 299 + N * M.forgery + engineLoss F b m r
  let keygen (strong : Bool) := ∑ k ∈ pairs J n₁, Bytes.Kmac.oneKeyLoss ι K c D nm Mac expandA
      (Bytes.oneRun c e e' Fw D nm Mac prf expandA H C strong 0 (Whole.Late.onPair c D nm Mac prf expandA flat k A))
      (d + 2) (q + 302 * d) + binding c code e e' Fw D nm Mac prf expandA dg H C strong B n d q + n ^ 2 / 2 ^ 255
  later c code e e' Fw D nm Mac prf expandA dg H C false J B ≤
    ∑ j ∈ firsts J n₁, (W.euf65 true P (toStock W P (B' j)) +
      ∑ τ ∈ range N, (w (detachTest W false (B' j) τ) - w (detachTest W true (B' j) τ) + w (maskTest W P N (B' j) τ)) + rare) +
      keygen false ∧
  later c code e e' Fw D nm Mac prf expandA dg H C true J B ≤
    ∑ j ∈ firsts J n₁, (W.suf65 true P (toStock W P (B' j)) +
      ∑ τ ∈ range N, (w (strongDetachTest W false (B' j) τ) - w (strongDetachTest W true (B' j) τ) +
        w (nearTest W N (B' j) τ) + w (strongMaskTest W P N (B' j) τ)) + N * Nunatak.count + N * P / 2 ^ 25600 + rare) +
      keygen true
/-- **These bounds for every function in place of KMAC.** -/
def Unforgeable : Prop := ∀ K, UnforgeableAt K
/-- **These bounds at KMACXOF256**, as `Labels.kmac` gives it. -/
def AtKmac : Prop := UnforgeableAt Labels.kmac
end Nunatak.Whole.Signed.Late
