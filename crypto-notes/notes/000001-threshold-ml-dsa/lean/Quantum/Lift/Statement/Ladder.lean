import Quantum.Lift.Statement.Lift
import Quantum.Lift.Statement.Degree
import Quantum.Lift.Statement.OneOracle
import Common.Ladder.Statement.Convolve
import Common.Ladder.Statement.StockRules
import Quantum.Lift.Statement.Gains
/-! # The ladder for quantum adversaries

The bounds of `Common/Ladder` on key-only forgery, convolution and shifts hold for every program, and so for shadows. What
is left to say is which circuit each reduction makes of a quantum adversary (`Lifts`), with how many queries. `Trims` and
`Pads` bring these circuits to the usual model with the same counts. -/
noncomputable section
namespace Quantum
open Classical Common Common.Ladder Finset Function

/-- The named worlds can answer superposition queries, and there an advantage depends on the behaviour on tables alone. So
the advantage of a reduction on a shadow is that of its circuit, by Born's rule. -/
def Advantages : Prop :=
  (∀ o, Tabled World.rom.env o) ∧ (∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) o, Tabled (World.romWith ν).env o) ∧
  (∀ H expandA o, Tabled (World.plain H expandA).env o) ∧ ∀ (W : World) o, Tabled W.env o →
    (∀ χ D D', (∀ a t, SameOnTables o (D a t) (D' a t)) → W.mlwe χ D = W.mlwe χ D') ∧
    (∀ b₁ b₂ B B', (∀ a t, SameOnTables o (B a t) (B' a t)) → W.stmsis b₁ b₂ B = W.stmsis b₁ b₂ B') ∧
    (∀ b₁ b₂ B B', (∀ a, SameOnTables o (B a) (B' a)) → W.msis b₁ b₂ B = W.msis b₁ b₂ B') ∧
    (∀ full χ ω (B B' : KeyOnly W), (∀ k, SameOnTables o (B k) (B' k)) → W.nma full χ ω B = W.nma full χ ω B') ∧
    (∀ (Γ : SigScheme W.Q W.R) (B B' : Γ.Forger (Bytes × Γ.Sig)), (∀ k, SameOnTables (Sum.elim o fun _ => false) (B k) (B' k)) →
      Γ.euf W.env B = Γ.euf W.env B' ∧ Γ.suf W.env B = Γ.suf W.env B') ∧
    ∀ κ ζ B B', (∀ a t, SameOnTables (fun _ => true) (B a t) (B' a t)) → stmsisOne κ ζ B = stmsisOne κ ζ B'
/-- **Key-only forgery, the worked example.** A quantum forger with `q` queries in `d` layers and `h` classical queries is bounded by
a quantum distinguisher for MLWE and a quantum solver for SelfTargetMSIS. Both run the forger's own circuit once, with the
same queries and layers, and add the verifier's classical calls. There is no loss. -/
def KeyOnlyQuantum : Prop := ∀ (W : World) full (χ : PMF Pair) ω
  (A : Attacker ((Rho × Mat) × Vec 6 Fq) W.Q W.R (Bytes × Sig)) o enc q d h k,
  W.Consistent → (∀ y, (W.hash y).Calls o k) → A.Usual o enc q d h →
  let key (j : (Rho × Mat) × Vec 6 Fq) : W.Prog _ := pure ((j.1, shown full j.2), j)
  let B₁ := A.around key fun r j => accepts W.hash ω (.of j.1 j.2) r.1 r.2
  let B₂ := A.around key fun r j => (fun x => (x.1, x.2.1, r.2.z)) <$> recompute W.hash (.of j.1 j.2) r.1 r.2
  B₁.Usual o enc q d (h + 4 * k) ∧ B₂.Usual o enc q d (h + 3 * k) ∧
  W.nma full χ ω A.shadow ≤ W.mlwe χ (curry B₁.shadow) + W.stmsis65 (curry B₂.shadow)
/-- Each reduction that passes all calls on leaves the layers as they are. `k` bounds the calls for one value of the hash, and
for the matrix. `withRefill` is the step from a hidden `t₀` to a shown one. -/
def PassingQuantum : Prop := ∀ (W : World) o (q d h k : ℕ), (∀ y, (W.hash y).Calls o k) → W.matrix.Calls o k →
  let Lifted {I J α β : Type} (n : ℕ) (F : (I → W.Prog α) → J → W.Prog β) :=
    ∀ (A : Attacker I W.Q W.R α) ok, A.Meets o ok q d h → Lifts F A o ok q d (h + n)
  Lifted 0 (withRefill (W := W)) ∧ (∀ full ω, Lifted (4 * k) (fun B => uncurry (toMlwe W full ω B)) ∧
    Lifted (3 * k) fun B => uncurry (toStmsis W full B)) ∧
  Lifted 0 (toMsis (W := W)) ∧ Lifted (9 * k) (fun B (_ : Unit) => toCollision (W := W) B) ∧
  (∀ ν, Lifted 0 fun D => uncurry (widenM (W := W) ν (curry D))) ∧
  (∀ N χ τ, Lifted 0 fun D => uncurry (atSample (W := W) (N := N) χ (curry D) τ)) ∧
  ∀ N δ, Lifted (3 * k) (fun B => uncurry (toStmsisShift (W := W) (N := N) δ (curry B))) ∧
    ∀ ok ω τ, Lifted (4 * k) fun B => uncurry (toShift (W := W) (N := N) δ ok ω (curry B) τ)
/-- A forger in two stages, as one run with a message: it sends the other parties' part `u` of the key and gets the image of
the honest piece. A quantum forger keeps its state across the message. -/
abbrev Planted (W : World) := Rho × Mat → Prog (W.Q ⊕ Vec 6 Fq) (Two W.R fun _ => Vec 6 Fq) (Bytes × Sig)
/-- Answers the first message `u` by `f u` and keeps `u`. Later messages get 0. -/
def reply {W : World} (f : Vec 6 Fq → Vec 6 Fq) : (x : W.Q ⊕ Vec 6 Fq) → Option (Vec 6 Fq) →
    W.Prog (Two W.R (fun _ => Vec 6 Fq) x × Option (Vec 6 Fq))
  | .inl y, s => (·, s) <$> call y
  | .inr u, none => pure (f u, some u)
  | .inr _, some u => pure (0, some u)
/-- The run in which the honest piece has the image `x`, so that the key is `x + u`. -/
def Planted.run {W : World} (B : Planted W) (ω : ℕ) : W.Distinguisher (Vec 6 Fq) := fun a x => do
  let ((m, s), u) ← (B a).serve (reply fun _ => x) none
  accepts W.hash ω (.of a (x + u.getD 0)) m s
/-- The key-only forger that plants its key `t` as the sum. -/
def Planted.plant {W : World} (B : Planted W) : KeyOnly W := fun k => Prod.fst <$> (B k.1).serve (reply (k.2 - ·)) none
/-- **Planting.** One honest piece hides the key, for every program, and both reductions keep the queries and layers. -/
def PlantingQuantum : Prop := ∀ (W : World) (ω : ℕ),
  (∀ (B : Planted W) χ, (W.Consistent → onReal W χ (B.run ω) ≤ W.mlwe χ (B.run ω) + W.stmsis65 (toStmsis W true B.plant)) ∧
    onReal W χ (B.run ω) = W.nma true Stock.key ω B.plant + W.mlwe χ (B.run ω) - W.mlwe65 (toMlwe W true ω B.plant)) ∧
  ∀ (A : Attacker (Rho × Mat) (W.Q ⊕ Vec 6 Fq) (Two W.R fun _ => Vec 6 Fq) (Bytes × Sig)) o enc q d h k,
    (∀ y, (W.hash y).Calls o k) → A.Usual (Sum.elim o fun _ => false) enc q d h → let ok := Known o fun y => enc (.inl y)
    Lifts (fun B => uncurry (Planted.run B ω)) A o ok q d (h + 4 * k) ∧ Lifts Planted.plant A o ok q d h
/-- **Stock ML-DSA-65 against a quantum forger.** The simulator programs the hash and adds no query, so the key-only forger
and the three solvers keep the forger's queries and layers. Each query is compared with at most `qs` written points. -/
def StockQuantum : Prop := ∀ (Z : Type) (V : Z → Type) [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (L q d h qs : ℕ)
  (A : Attacker ((Rho × Mat) × Vec 6 Fq) ((Bytes ⊕ Z) ⊕ Bytes) (Two (Two (fun _ => Out) V) fun _ => Option Sig) (Bytes × Sig)) enc,
  A.Usual Sum.isLeft enc q d h → Sends Sum.isLeft A.shadow qs →
  let Lifted {J β : Type} (n : ℕ) (F : Chosen (V := V) → J → (World.romWith ν).Prog β) :=
    Lifts F A (fun _ => true) (Known (fun _ => true) fun y => enc (.inl y)) q d ((L + 2) * qs + h + n)
  (Lifted 0 (toKeyOnly ν L) ∧ Lifted 4 (fun B => uncurry (toMlwe _ true 55 (toKeyOnly ν L B))) ∧
    Lifted 3 (fun B => uncurry (toStmsis _ true (toKeyOnly ν L B))) ∧ ∀ χ, Lifted 3 (toMsisStrong ν χ L)) ∧
  let F := toKeyOnly ν L A.shadow; let W := World.romWith ν; let p := W.mlwe65 (toMlwe W true 55 F) + W.stmsis65 (toStmsis W true F)
  W.euf65 true L A.shadow ≤ stockBound (sharp q d h) L qs p + 1 / 2 ^ 395 ∧
  W.suf65 true L A.shadow ≤ stockBound (sharp q d h) L qs (p + W.msis65 (toMsisStrong ν Stock.key L A.shadow)) + 1 / 2 ^ 395
/-- **SelfTargetMSIS with one oracle.** A quantum solver for the standard's form, with two calls of the hash, gives one for the
published form with uniform challenges. The solver's circuit `B` has routines of two calls, and `4 q` queries in `4 d` layers
once they are unrolled. These count calls of its private cells too. The distinguisher against the permutation has
routines of three calls. With `E = id` its term is 0, and the solver then holds a table of `2^384` entries. -/
def OneOracleQuantum : Prop := ∀ (ζ : ℕ) (rank : ℕ → Fin 256 → ℤ) (K : Type) [Fintype K] [Nonempty K] [Nonempty Challenge]
  (E : K → Equiv.Perm Seed) (A : Attacker ((Rho × Mat) × Vec 6 Fq) Bytes (fun _ => Out) World.Target) (q d h : ℕ),
  1 ≤ ζ → Set.BijOn rank (Set.Iio #Ball) Ball → A.Caps (fun _ => true) 1 q d h → let D : ℝ := 2 * q + h + 2
  let A' := A.around (fun i : Mat × Vec 6 Fq => (fun rho => (((rho, i.1), -i.2), ())) <$> sample (unif Rho)) fun a _ => pure a
  let B := ((A'.through ((fips rank).merge named E)).around (fun i => pure (i, i)) fun r i =>
    pure (r.1.1, spread r.1.2.1 - (i.1.app r.1.2.2 + scale r.2 i.2), r.1.2.2, r.2)).inside typed
  let L' := (fips rank).teller named (unif _) (good ζ) uniformBall
  World.rom.stmsis ζ ζ (curry A.shadow) ≤ stmsisOne uniformBall ζ (toOneQ rank E (curry A.shadow)) +
    TwoStep.sprp E (aside L'.ν ((A'.through L').shadow ())) + D / 2 ^ 156 + D ^ 2 / 2 ^ 397 + D ^ 3 / 2 ^ 383 ∧
  stmsisOne uniformBall ζ (toOneQ rank E (curry A.shadow)) = stmsisTyped ζ (fun i => aside (fips rank).cell (B.shadow i)) ∧
  B.Within (fun _ => true) (Law.Plain (fun _ => true) · 2) q d (4 + 2 * h) ∧
  (∀ b, let C := (B.trimmed (fun _ => true) b (4 + 2 * h)).unrolled (fun _ => true) coded 2
    C.Usual (fun _ => true) coded (4 * q) (4 * d) (4 + 2 * h) ∧ ∀ i, SameOnTables (fun _ => true) (B.shadow i) (C.shadow i)) ∧
  (A'.through L').Within (fun _ => true) (Law.Plain (fun _ => true) · 3) q d (6 + 3 * h)
/-- The loss at four sizes of `D`. It does not use the depth, and it is cubic in classical calls too. So the bound is void from
`D = 2^128` on, that is from `q = 2^127` at any depth. With no cap on depth a generic search among the challenges succeeds
near `2^113` queries. The term for the permutation is not part of this loss. A ranking of the challenges exists. -/
def OneOracleSizes : Prop := let loss (D : ℝ) := D / 2 ^ 156 + D ^ 2 / 2 ^ 397 + D ^ 3 / 2 ^ 383
  loss (2 ^ 66) ≤ 1 / 2 ^ 89 ∧ loss (2 ^ 100) ≤ 1 / 2 ^ 55 ∧ loss (2 ^ 114) ≤ 1 / 2 ^ 40 ∧ 1 ≤ loss (2 ^ 128) ∧
  ∃ rank : ℕ → Fin 256 → ℤ, Set.BijOn rank (Set.Iio #Ball) Ball
end Quantum
