import Quantum.Statement.Model
import Common.LowBits.Statement
/-! # The low part of the public vector, for quantum forgers

The shadow of a quantum forger calls the oracles at every input in each layer. So only a bound that counts no calls carries
over to it, and `ForStockKeys`, `ForAnyMatrix` and `ForAnyKeys` of `Common.LowBits` are such bounds. The reduction asks for
`N` signatures classically, solves for `t₀` and then runs the forger's own circuit, with the same queries and layers.
`ForFixedHash`, `ForTypicalKeys` and `ForRandomOracle` count no calls either, and are not restated here: the first part of
`AnyKeys` covers fixed functions, and `Claim` and `AnyMatrix` cover a random `H` for `814 ≤ L ≤ 2^64`.

The bounds hold for every tree. They speak of a quantum forger with classical signing queries where the tree meets `Usual` at
`Sum.isLeft`, so that its layers call only the oracles, and `Costs` passes that property to the reduction.

The useful size is `N = 2^38`, where the loss for stock keys is under `2^-199` (`Total`). Below about `2^37.5` the bound is
void. `Common/LowBits/Statement` gives the model: ideal draws of keys and nonces, a bound `L` on the signer's loop, and a
solver for six systems of `2^47` inequalities whose time no claim counts. -/
noncomputable section
namespace Quantum.LowBits
open Classical Common Common.LowBits

/-- A quantum forger: it queries the world's oracles in superposition and asks for signatures classically. -/
abbrev QuantumForger (W : World) :=
  Attacker ((Rho × Mat) × Vec 6 Fq) (W.Q ⊕ Bytes) (Two W.R fun _ => Option Sig) (Bytes × Sig)
/-- The quantum forger that probes `N` times, solves for `t₀` and runs `A` on `2^d t₁ + t₀`. -/
def probing (W : World) (pre : Bytes) (S : Solver) (N : ℕ) (A : QuantumForger W) : QuantumForger W :=
  ⟨A.S, A.start, fun k => after (each N fun _ => probe W pre k) fun rows =>
    A.tree (k.1, k.2 + modq (S.solve (List.ofFn rows).reduceOption))⟩
/-- What the reduction costs. Its shadow is the classical reduction. It keeps the queries and layers of `A`, and adds `N`
classical calls of the oracles and `N` signing queries. -/
def Costs (W : World) (pre : Bytes) (S : Solver) (N : ℕ) (A : QuantumForger W) : Prop :=
  let B := probing W pre S N A
  B.shadow = reduce W pre S N A.shadow ∧
  (∀ enc q d h, A.Usual Sum.isLeft enc q d h → B.Usual Sum.isLeft enc q d (N + h)) ∧
  ∀ n, (∀ k, (A.shadow k).Calls Sum.isRight n) → ∀ k, (B.shadow k).Calls Sum.isRight (n + N)
/-- The signing game answers an oracle query by one call below, with no draw and no change of the log. This is what
`Quantum/Statement/Model` asks of a game for the shadow to stand for the quantum forger. -/
def Passes {Q : Type} {R : Q → Type} (Γ : SigScheme Q R) : Prop :=
  ∀ k, Law.Pointwise Sum.isLeft (fun _ => true) 1 (Γ.oracle k)
/-- For stock keys and a uniform matrix, the loss is the classical one. -/
def Claim : Prop :=
  let Lifts (W : World) : Prop := ∀ L, 814 ≤ L → L ≤ 2 ^ 64 → ∀ pre S N (A : QuantumForger W),
    let B := probing W pre S N A
    let loss := 1 / 2 ^ 200 + cone N + N / 2 ^ 512
    (∀ full, Passes (W.mldsa full Stock.key L 55)) ∧ Costs W pre S N A ∧
    W.euf65 true L A.shadow ≤ W.euf65 false L B.shadow + loss ∧ W.suf65 true L A.shadow ≤ W.suf65 false L B.shadow + loss
  Lifts .rom ∧ ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)), Lifts (.romWith ν)
/-- For a random `H` and any distribution of the seed and the matrix, such as a fixed ExpandA on a uniform seed. The share
of unusual keys is a premise on the matrix. -/
def AnyMatrix : Prop := ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (law : PMF (Rho × Mat)) χ L pre S N,
  Short χ → 814 ≤ L → L ≤ 2 ^ 64 → let W : World := { World.romWith ν with matrix := sample law }
  ∀ A : QuantumForger W,
  let B := probing W pre S N A
  let loss := (W.Pr do let a ← W.matrix; let s ← sample χ; pure (Unusual a s)) + 1 / 2 ^ 205 + cone N + N / 2 ^ 512
  (∀ full, Passes (W.mldsa full χ L 55)) ∧ Costs W pre S N A ∧
  (W.mldsa true χ L 55).euf W.env A.shadow ≤ (W.mldsa false χ L 55).euf W.env B.shadow + loss ∧
  (W.mldsa true χ L 55).suf W.env A.shadow ≤ (W.mldsa false χ L 55).suf W.env B.shadow + loss
/-- Fixed functions in place of `H` and ExpandA, beside random oracles `Z` that signer and verifier do not call. A forger
computes the two functions within its own operations, which are not counted, so its queries go to `Z` alone. The probes call no oracle. -/
def fixedWith (H : Bytes → Out) (expandA : Rho → Mat) {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) : World :=
  ⟨Z, V, .random ν, fun x => pure (H x), (fun rho => (rho, expandA rho)) <$> sample (unif Rho)⟩
/-- For seed, matrix and short key drawn together, under fixed functions and under a random `H`. -/
def AnyKeys : Prop := ∀ (κ : PMF ((Rho × Mat) × Pair)) (L : ℕ) pre S N,
  (∀ k ∈ κ.support, size k.2.1 ≤ 4 ∧ size k.2.2 ≤ 4) →
  let Lifts (W : World) (bad : Rho × Mat → Pair → Prop) (ε : ℝ) : Prop := ∀ A : QuantumForger W,
    let B := probing W pre S N A
    let loss := (W.Pr do let k ← sample κ; pure (bad k.1 k.2)) + ε + cone N + N / 2 ^ 512
    (∀ full, Passes (jointly W full κ L)) ∧ Costs W pre S N A ∧
    (jointly W true κ L).euf W.env A.shadow ≤ (jointly W false κ L).euf W.env B.shadow + loss ∧
    (jointly W true κ L).suf W.env A.shadow ≤ (jointly W false κ L).suf W.env B.shadow + loss
  (∀ H expandA (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)), Lifts (fixedWith H expandA ν)
    (fun a s => 1 / 2 < failKey (.plain H expandA) pre L a s ∨ 1 < L * 2 ^ 27 * Regularity.fine a.2) 0) ∧
  (814 ≤ L → L ≤ 2 ^ 64 → Lifts .rom Unusual (1 / 2 ^ 205) ∧
    ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)), Lifts (.romWith ν) Unusual (1 / 2 ^ 205))
/-- Beside fixed functions and a further oracle, some forger makes one query in one layer, and its reduction makes no fewer
queries. With no oracle, as in `World.plain`, a forger that meets any counts meets them with no query. -/
def Counted : Prop := ∀ H expandA,
  (∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (_ : Z) pre S N, ∃ (A : QuantumForger (fixedWith H expandA ν)) (enc : _),
    A.Usual Sum.isLeft enc 1 1 0 ∧ ∀ enc d h, ¬ (probing _ pre S N A).Usual Sum.isLeft enc 0 d h) ∧
  ∀ (A : QuantumForger (.plain H expandA)) enc q d h, A.Usual Sum.isLeft enc q d h → A.Usual Sum.isLeft enc 0 d 0
end Quantum.LowBits
