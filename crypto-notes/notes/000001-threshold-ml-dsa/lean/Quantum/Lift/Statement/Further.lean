import Quantum.Lift.Statement.Ladder
import Common.Ladder.Statement.Plant
import Common.Ladder.Statement.Further
import Common.Ladder.Statement.Loss
import Common.Ladder.Statement.Hint
import Common.Ladder.Statement.Published
/-! # More reductions of the ladder, for quantum adversaries

The bounds of `Common/Ladder` that these reductions serve hold for every program, and so for shadows. This file adds the
counts: each reduction is a circuit with the adversary's `q` queries in `d` layers and a stated number of classical calls.
`o` marks the calls of oracles, `ok` says which routines a slot may run, and `k` bounds the calls for one value of the hash.

Two reductions are not lifted, since they keep tables that fill at calls: `sideOracles`, and `toOne`, whose place `toOneQ` takes.
`atFraction` is a function on exact reals and no program, so no circuit stands for it.
Gates, time and memory are not counted: a reduction for many keys makes and holds all keys and signs with them, and
`toStmsisPlant` and `toMlweAt` make one product by the matrix for each key. Classical calls lie between layers and do not count in `d`. -/
noncomputable section
namespace Quantum
open Classical Common Common.Ladder Function Finset
/-- The reductions that pass all calls on. They serve `Planted`, `PlantedKeys`, `KeyRecovery`, `HiddenLow`, `Convolution`, `Shapes`
and the first clause of `ManyKeys`, where a key generation makes `c` calls. `ManyKeys` and `ManyKeysOpen` ask `c = 0`, so at
`c > 0` the lift of `atKey` serves no stated bound. -/
def FurtherQuantum : Prop :=
  (∀ (W : World) o (q d h k : ℕ), (∀ y, (W.hash y).Calls o k) →
    let Lifted {I J α β : Type} (n : ℕ) (F : (I → W.Prog α) → J → W.Prog β) :=
      ∀ (A : Attacker I W.Q W.R α) ok, A.Meets o ok q d h → Lifts F A o ok q d (h + n)
    (∀ N, Lifted (3 * k) (fun B => uncurry (toStmsisPlant (W := W) (N := N) (curry B))) ∧
      (∀ χ ω τ, Lifted (4 * k) fun B => uncurry (toMlweAt (W := W) (N := N) χ ω (curry B) τ)) ∧
      ∀ good ω, Lifted (4 * k) fun B => uncurry (forgesAny (W := W) (N := N) good ω (curry B))) ∧
    ∀ b, Lifted 0 fun B => uncurry (finds (W := W) b (curry B))) ∧
  (∀ (Z : Type) (V : Z → Type) o (q d h : ℕ) (A : Attacker _ _ _ _) ok, A.Meets o ok q d h → Lifts (highOnly (V := V)) A o ok q d h) ∧
  ∀ (Q : Type) (R : Q → Type) o (q d h : ℕ),
    (∀ (M S T : Type) [Add T] (f : M → S → T) ν (A : Attacker _ Q R Prop) ok, A.Meets o ok q d h →
      Lifts (fun D => uncurry (widen f ν (curry D))) A o ok q d h) ∧
    (∀ k l (A : Attacker _ Q R Prop) ok, A.Meets o ok q d h →
      Lifts (fun D => uncurry (dropRow (k := k) (l := l) (curry D))) A o ok q d h) ∧
    (∀ k l p (A : Attacker _ Q R Prop) ok, A.Meets o ok q d h →
      Lifts (fun D => uncurry (addColumn (k := k) (l := l) p (curry D))) A o ok q d h) ∧
    ∀ (Γ : SigScheme Q R) G (g : Fin G) c (A : Attacker _ Q R _) ok, Γ.keygen.Calls o c → A.Meets o ok q d h →
      Lifts (atKey Γ g) A o ok q d (G * c + h)
/-- Writing matrices into ExpandA adds no query (`EmbedMatrix`, `EmbedMany`). The adversary may get a further input, such as `t`.
Each query is compared with the written seeds. All calls are calls of oracles, so a forger with signing requests does not
fit. ExpandA is one oracle onto whole matrices, and the solver still calls it at other seeds. From SHAKE128 the step is
ExpandA.narrow (Common/Hops/Statement/ShortStream), with routines of two calls and private cells, which is not lifted here. -/
def EmbedQuantum : Prop := ∀ (Z α T : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (q d h : ℕ),
  let Lifted {I : Type} (F : (I → (World.romWith (Seeded.withExpand ν)).Prog α) → I → (World.romWith (Seeded.withExpand ν)).Prog α) :=
    ∀ (A : Attacker I _ (World.romWith (Seeded.withExpand ν)).R α) enc, A.Meets (fun _ => true) (Known (fun _ => true) enc) q d h →
      Lifts F A (fun _ => true) (Known (fun _ => true) enc) q d h
  Lifted (fun B (j : (Rho × Mat) × T) => embed ν j.1 (B j)) ∧
  ∀ G, Lifted fun B (j : (Fin G → Rho × Mat) × T) => (List.ofFn j.1).foldr (embed ν) (B j)
/-- The first step of `Hinting.toStock`. It gives no input where the challenges are too wide. -/
def hintInput (H : Hinting) {W : World} (j : (Rho × Mat) × Vec 6 Fq) :
    W.Prog (Option ((Rho × Mat) × Vec 6 Fq × (Fin H.N → Hint))) := do
  let h ← sample (hintsOf H.N H.noise (← sample H.secret))
  if H.Narrow h then do
    let v ← sample (restAt H.a₁ H.a₂ (← sample (H.centres h)))
    pure (some (j.1, j.2 + image j.1.2 v, h))
  else pure none
/-- Hint-MLWE from MLWE: the first step, and then the adversary's circuit or the output `False`. -/
def HintQuantum : Prop := ∀ (H : Hinting) (W : World) (A : Attacker _ W.Q W.R Prop) o ok q d h, A.Meets o ok q d h →
  let B : Attacker _ W.Q W.R Prop := ⟨A.S, A.start, fun j => after (hintInput H j) fun y => y.elim (.ret False) A.tree⟩
  B.Meets o ok q d h ∧ ∀ j, uncurry (H.toStock (curry A.shadow)) j = B.shadow j
/-- Lifts compose. The circuit of the first reduction is cut on its dead branches, and the second code runs around it. The
second premise asks a lift for every circuit with the counts and carries no count of messages, so it is unmet where the
second reduction's count rests on signing requests, as for `highOnly` and then `StockQuantum`; `StockHiddenQuantum` joins
those two. -/
def Composes : Prop := ∀ (I J K Q G H α β γ : Type) (R : Q → Type) (RG : G → Type) (RH : H → Type)
  (F : (I → Prog Q R α) → J → Prog G RG β) (F' : (J → Prog G RG β) → K → Prog H RH γ) (A : Attacker I Q R α)
  a (ok : Prog G RG A.S.V → Prop) a' (ok' : Prog H RH A.S.V → Prop) q d n n' b,
  Lifts F A a ok q d n → (∀ ψ t, let B : Attacker J G RG β := ⟨A.S, ψ, t⟩; B.Meets a ok q d n → Lifts F' B a' ok' q d n') →
  ∃ (c : Code I R α J RG β) (c' : Code J RG β K RH γ), (∀ p k, F' (F p) k = c'.run (c.run p) k) ∧
    let C := ((A.inside c).trimmed a b n).inside c'
    C.Within a' ok' q d n' ∧ ∀ k, Same (F' (F A.shadow) k) (C.shadow k)

/-! ## Many keys with signing requests -/
section Many
variable {Q : Type} {R : Q → Type} (Γ : SigScheme Q R) {G : ℕ} (g : Fin G)
/-- A program of the scheme, run by a forger. -/
def local' {β : Type} (p : Prog Q R β) : Prog (Q ⊕ Bytes) (Two R fun _ => Option Γ.Sig) β := p.via fun y => call (Sum.inl y)
/-- The code of `atKeyCma`. -/
def cmaCode : Code (Fin G → Γ.PK) (Q := Q ⊕ Fin G × Bytes) (Two R fun _ => Option Γ.Sig) (Fin G × Bytes × Γ.Sig) Γ.PK
    (G := Q ⊕ Bytes) (Two R fun _ => Option Γ.Sig) (Bytes × Γ.Sig) where
  σ := Fin G → Γ.PK × Γ.SK
  first pk := (fun k => (update (fun i => (k i).1) g pk, k)) <$> local' Γ (each G fun _ => Γ.keygen)
  host x k := (·, k) <$> match x with
    | .inl y => call (Sum.inl y)
    | .inr x => if x.1 = g then call (Sum.inr x.2) else local' Γ (Γ.sign (k x.1).2 x.2)
  last r _ := pure r.2
/-- The code of `atKeyOpen`. -/
def openCode : Code (Fin G → Γ.PK) (Q := (Q ⊕ Fin G × Bytes) ⊕ Fin G) (Two (Two R fun _ => Option Γ.Sig) fun _ => Γ.SK)
    (Fin G × Bytes × Γ.Sig) Γ.PK (G := Q ⊕ Bytes) (Two R fun _ => Option Γ.Sig) (Bytes × Γ.Sig) where
  σ := Fin G → Γ.PK × Γ.SK
  first := (cmaCode Γ g).first
  host x k := (·, k) <$> match x with
    | .inl (.inl y) => call (Sum.inl y)
    | .inl (.inr x) => if x.1 = g then call (Sum.inr x.2) else local' Γ (Γ.sign (k x.1).2 x.2)
    | .inr i => pure (k i).2
  last r _ := pure r.2
/-- The reduction `F` is the code `c`. Its circuit is a forger of the usual model with `n` classical calls and `N` signing requests. -/
def Forges {I P α : Type} {RP : P → Type} (F : (I → Prog P RP α) → Γ.Forger (Bytes × Γ.Sig))
    (c : Code I RP α Γ.PK (G := Q ⊕ Bytes) (Two R fun _ => Option Γ.Sig) (Bytes × Γ.Sig)) (A : Attacker I P RP α)
    (enc : (y : Q) → R y → A.S.V) (q d n N : ℕ) : Prop := (∀ p pk, F p pk = c.run p pk) ∧ ∀ b,
  let B := (A.inside c).trimmed Sum.isLeft b n
  B.Usual Sum.isLeft (fun | .inl y => enc y | .inr _ => fun _ => 0) q d n ∧ Sends Sum.isLeft B.shadow N ∧
    ∀ pk, Same (F A.shadow pk) (B.shadow pk)
end Many
/-- A key generation makes `c` calls and a signature `w` calls. `N` counts all messages, also openings and requests at place `g`,
which cost no call. The scheme must read its oracles by calls alone: one that holds the table of the hash meets the
premises at no call, and its circuit then depends on that table. -/
def ManyQuantum : Prop := ∀ (Q : Type) (R : Q → Type) (Γ : SigScheme Q R) (G : ℕ) (g : Fin G) (q d h c w N : ℕ),
  Γ.keygen.Calls (fun _ => true) c → (∀ sk m, (Γ.sign sk m).Calls (fun _ => true) w) →
  (∀ (A : Attacker _ (Q ⊕ Fin G × Bytes) _ _) enc, A.Usual Sum.isLeft enc q d h → Sends Sum.isLeft A.shadow N →
    Forges Γ (atKeyCma Γ g) (cmaCode Γ g) A (fun y => enc (.inl y)) q d (G * c + w * N + h) N) ∧
  ∀ (A : Attacker _ ((Q ⊕ Fin G × Bytes) ⊕ Fin G) _ _) enc, let o := Sum.elim Sum.isLeft fun _ => false
    A.Usual o enc q d h → Sends o A.shadow N →
    Forges Γ (atKeyOpen Γ g) (openCode Γ g) A (fun y => enc (.inl (.inl y))) q d (G * c + w * N + h) N
/-- **From `G` keys of ML-DSA-65 to the lattice problems,** on ideal draws, for a quantum forger that may open keys. Each term is
the bound of `StockQuantum` at the circuit `B g`, which meets that claim's premises, so the solvers keep the forger's queries and
layers. The sum costs `log₂ G` bits on every term. Keys that are derived by the hash are not covered. The solvers live in
`World.romWith ν`, with `t₀` shown and the two-call SelfTargetMSIS. `Quantum.Borrow` takes such solvers to `World.rom`,
for further oracles that are cheaply read from blocks of H, and `ManySize` gives the loss for each key. A forger that comes from code
that programs the hash enters by `Pads`, which states no count of messages. -/
def ManyStockQuantum : Prop := ∀ (Z : Type) (V : Z → Type) [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (L G q d h N : ℕ),
  let W := World.romWith ν; let Γ := W.mldsa true Stock.key L 55; let o := Sum.elim Sum.isLeft fun _ : Fin G => false
  ∀ (A : Attacker (Fin G → Γ.PK) ((W.Q ⊕ Fin G × Bytes) ⊕ Fin G) _ _) enc b, A.Usual o enc q d h → Sends o A.shadow N →
  let n := (2 * L + 2) * N + h; let B g := (A.inside (openCode Γ g)).trimmed Sum.isLeft b n
  let p g := W.mlwe65 (toMlwe W true 55 (toKeyOnly ν L (B g).shadow)) + W.stmsis65 (toStmsis W true (toKeyOnly ν L (B g).shadow))
  (∀ g, Forges Γ (atKeyOpen Γ g) (openCode Γ g) A (fun y => enc (.inl (.inl y))) q d n N) ∧
  openMany Γ W.env false A.shadow ≤ ∑ g, (stockBound (sharp q d n) L N (p g) + 1 / 2 ^ 395) ∧
  openMany Γ W.env true A.shadow ≤
    ∑ g, (stockBound (sharp q d n) L N (p g + W.msis65 (toMsisStrong ν Stock.key L (B g).shadow)) + 1 / 2 ^ 395)
end Quantum
