import Quantum.Lift.Statement.Lift
import Quantum.Lift.Statement.Degree
import Common.Ladder.Statement.Stock
/-! # Further oracles, borrowed from the hash

A reduction that answers quantum queries often reads a private random oracle in superposition. Beside a random oracle H it
can read these values from H: it moves the adversary's calls aside by a one-to-one map, and reads its own values at the
points that this frees. The points that the problem checks stay in place, or move with the solution. This is oracle
cloning by domain separation (Bellare, Davis and Günther, ePrint 2020/241), inside a reduction.

What this gives. SelfTargetMSIS and the forgery games read H in their verdicts, so their solvers hold no oracle of their
own afterwards. The verdicts of MLWE and MSIS do not read H. There the solver's oracles shrink to the one H, and
Statement/Plain prices that last oracle by a PRF. No claim covers a real hash function in place of H.

Limits. The maps name and read run in superposition at each query, and no claim counts their cost. At k = 0 a reading may
be any function, so a use must name cheap maps (Statement/Near has one for residues). One k prices each query, those to H
too, and the depth. Not covered: Hint-MLWE, other shapes and rings, collisions, many keys, a bare μ, KEMs, other
distributions of the matrix, worlds with fixed functions, and tables that live in a reduction's state. -/
noncomputable section
namespace Quantum.Borrow
open Classical Common Common.Ladder Function
variable {X O Z I α β : Type} {V : Z → Type}

/-- Room in an oracle from X to O. The value at a private point z is read from k answers, at points of its own. -/
structure Room (X O Z : Type) (V : Z → Type) where
  (k : ℕ) (move : X → X) (spot : Z × Fin k → X) (read : (z : Z) → (Fin k → O) → V z)
  apart : Injective (Sum.elim move spot)
namespace Room
variable (ρ : Room X O Z V)
/-- The distribution of a private value, if the oracle's values have the distribution κ. -/
def cell (κ : PMF O) (z : Z) : PMF (V z) := ρ.read z <$> each ρ.k fun _ => κ
/-- The answer to a call of either kind. -/
def lend : (c : X ⊕ Z) → Prog X (fun _ => O) (Two (fun _ => O) V c)
  | .inl x => call (ρ.move x)
  | .inr z => ρ.read z <$> each ρ.k fun i => call (ρ.spot (z, i))
/-- The code that answers both kinds of calls from the one oracle, and applies fin to the output. -/
def code (I : Type) (fin : α → β) : Code I (Two (fun _ : X => O) V) α I (fun _ : X => O) β :=
  ⟨Unit, fun i => pure (i, ()), fun c u => (·, u) <$> ρ.lend c, fun a _ => pure (fin a)⟩
end Room
/-- Each program sees two independent random oracles. -/
def Lends : Prop := ∀ (X O Z α : Type) (V : Z → Type) (ρ : Room X O Z V) (κ : PMF O) (p : Prog (X ⊕ Z) (Two (fun _ => O) V) α),
  (Env.random fun _ => κ).law (p.via ρ.lend) = (Env.random fun _ => κ).law (aside (ρ.cell κ) p)
/-- The circuit keeps its slots and layers, and each call becomes at most max 1 k calls. If a private value is one answer,
and one code serves for all answers, no query is added. This is the model of the papers if that code is one to one onto
a subgroup. -/
def Circuit : Prop := ∀ (X O Z I α β : Type) (V : Z → Type) (ρ : Room X O Z V) (fin : α → β)
  (A : Attacker I (X ⊕ Z) (Two (fun _ => O) V) α) (q d h : ℕ), let B := A.inside (ρ.code I fin); let m := max 1 ρ.k
  (∀ p i, (ρ.code I fin).run p i = fin <$> (p i).via ρ.lend) ∧ (∀ j, A.Caps (fun _ => true) j q d h →
    B.Caps (fun _ => true) (j * m) q d (m * h) ∧ ∀ i, Same (fin <$> (A.shadow i).via ρ.lend) (B.shadow i)) ∧
  ∀ enc (code : O → A.S.V), ρ.k = 1 → (∀ x o, enc (.inl x) o = code o) → (∀ z o, enc (.inr z) (ρ.read z fun _ => o) = code o) →
    A.Meets (fun _ => true) (Known (fun _ => true) enc) q d h → let U := B.padded (fun _ => true) fun _ => code
    U.Usual (fun _ => true) (fun _ => code) q d h ∧ ∀ i, SameOnTables (fun _ => true) (B.shadow i) (U.shadow i)

/-! ## The hash of FIPS 204 -/
/-- Strings of n bytes or more get one more byte. -/
def longer (n : ℕ) (x : Bytes) : Bytes := if n ≤ x.length then x ++ [0] else x
/-- Inputs below 2,000 bytes stay. Among them are public keys, challenge seeds and the strings μ ‖ w₁. -/
def inBytes {k : ℕ} (name : Z × Fin k ↪ Bytes) (read : (z : Z) → (Fin k → Out) → V z)
    (apart : Injective (Sum.elim (longer 2000) fun c => name c ++ List.replicate 2000 0 ++ [1])) : Room Bytes Out Z V :=
  ⟨k, longer 2000, fun c => name c ++ List.replicate 2000 0 ++ [1], read, apart⟩
/-- Each one-to-one naming gives such a room. -/
def Spacious : Prop := ∀ (C : Type) (name : C ↪ Bytes),
  Injective (Sum.elim (longer 2000) fun c => name c ++ List.replicate 2000 0 ++ [1])
/-- A forgery moves with its points. The message follows 64 bytes of the key's digest. -/
def moved (a : Bytes × Sig) : Bytes × Sig := (longer 1936 a.1, { a.2 with ct := longer 2000 a.2.ct })
/-- A forger that also asks for signatures, on the moved messages. -/
def lendSigning (ρ : Room Bytes Out Z V) : (c : (Bytes ⊕ Z) ⊕ Bytes) →
    Prog (Bytes ⊕ Bytes) (Two (fun _ => Out) fun _ => Option Sig) (Two (Two (fun _ => Out) V) (fun _ => Option Sig) c)
  | .inl c => (ρ.lend c).via fun x => call (Sum.inl x)
  | .inr m => call (Sum.inr (longer 1936 m))
/-- **Further oracles whose values are functions of k answers of H.** Each advantage beside them is an advantage beside H
alone, for every program. Held (Statement/Chain) says the same of oracles that a solver holds as private ones. -/
def Problems : Prop := ∀ (Z : Type) (V : Z → Type) (k : ℕ) (name : Z × Fin k ↪ Bytes) read apart,
  let ρ : Room Bytes Out Z V := inBytes name read apart; let W := World.romWith (ρ.cell (unif Out))
  (∀ χ D, W.mlwe χ D = World.rom.mlwe χ fun a t => (D a t).via ρ.lend) ∧
  (∀ b₁ b₂ B, W.msis b₁ b₂ B = World.rom.msis b₁ b₂ fun a => (B a).via ρ.lend) ∧
  (∀ b₁ b₂ B, W.stmsis b₁ b₂ B = World.rom.stmsis b₁ b₂ fun a t => (B a t).via ρ.lend) ∧
  (∀ full χ ω (B : KeyOnly W), W.nma full χ ω B = World.rom.nma full χ ω fun a => moved <$> (B a).via ρ.lend) ∧
  ∀ full χ L ω (B : Chosen (V := V)), let B' a := moved <$> (B a).via (lendSigning ρ)
    (W.mldsa full χ L ω).euf W.env B = (World.rom.mldsa full χ L ω).euf World.rom.env B' ∧
    (W.mldsa full χ L ω).suf W.env B = (World.rom.mldsa full χ L ω).suf World.rom.env B'
/-- The circuit of a forger with signing requests, which pass on one for one. -/
def Signing : Prop := ∀ (Z : Type) (V : Z → Type) (ρ : Room Bytes Out Z V)
  (A : Attacker ((Rho × Mat) × Vec 6 Fq) ((Bytes ⊕ Z) ⊕ Bytes) (Two (Two (fun _ => Out) V) fun _ => Option Sig) (Bytes × Sig))
  (j q d h N : ℕ), let m := max 1 ρ.k
  let B := A.inside ⟨Unit, fun i => pure (i, ()), fun c u => (·, u) <$> lendSigning ρ c, fun a _ => pure (moved a)⟩
  A.Caps Sum.isLeft j q d h → B.Caps Sum.isLeft (j * m) q d (m * h) ∧
    (∀ i, Same (moved <$> (A.shadow i).via (lendSigning ρ)) (B.shadow i)) ∧ (Sends Sum.isLeft A.shadow N → Sends Sum.isLeft B.shadow N)
/-- Values that the reading gives only nearly, such as residues from bytes: if the masses of ν' lie within a share δ of those
of ν, a game with n calls of its own around a quantum program changes by at most 2 (2 j q + h + n) δ. This is Tilted.
Statement/Near joins it to the problems. -/
def Nearly : Prop := ∀ (Z I α σ : Type) (V : Z → Type) [∀ z, Fintype (V z)] (ν ν' : (z : Z) → PMF (V z)) (δ : ℝ)
  (A : Attacker I (Bytes ⊕ Z) (Two (fun _ => Out) V) α) (pre : (World.romWith ν).Prog (I × σ))
  (post : α → σ → (World.romWith ν).Prog Prop) (j q d h n₁ n₂ : ℕ), 0 ≤ δ →
  (∀ z v, |(ν' z v).toReal - (ν z v).toReal| ≤ δ * (ν z v).toReal) → A.Caps (fun _ => true) j q d h →
  Law.Calls (fun _ => true) pre n₁ → (∀ a s, Law.Calls (fun _ => true) (post a s) n₂) →
  let game := pre >>= fun y => A.shadow y.1 >>= (post · y.2)
  |(World.romWith ν').Pr game - (World.romWith ν).Pr game| ≤ 2 * (2 * j * q + h + (n₁ + n₂)) * δ
/-- A residue modulo M from a uniform number below N is within the share M/N of uniform. So 256 spare bits for each value
cost 2^-125 at 2^128 queries. -/
def Residues : Prop := (∀ (N M : ℕ) [NeZero N] [NeZero M] (v : Fin M),
    |(((fun x : Fin N => Fin.ofNat M x) <$> unif (Fin N)) v).toReal - (unif (Fin M) v).toReal| ≤ M / N * (unif (Fin M) v).toReal) ∧
  (2 * (2 * 1 * 2 ^ 128 + 2 ^ 100 + 2 ^ 100) * (1 / 2 ^ 256) : ℝ) ≤ 1 / 2 ^ 125
def Claim : Prop := Lends ∧ Circuit ∧ Spacious ∧ Problems ∧ Signing ∧ Nearly ∧ Residues
end Quantum.Borrow
