import Quantum.Lift.Statement.Ladder
import Quantum.Lift.Statement.Gains
import Common.KeyOnly.Statement.Released
/-! # The recipe for simulated signers, against quantum adversaries

`Common/KeyOnly` bounds forgery against an ideal signer that is simulated from `t` by key-only forgery, from the adversary's
gains alone. Here the gains are those of a quantum adversary, the bound ends in MLWE and SelfTargetMSIS, and the three
reductions lift to circuits with the adversary's own queries and layers. Each query is compared with the written points.
The claims have content only for a simulator that runs fast. The sizes are those of the oracle terms, before the factor `κ`
and the powers of the chain. The matrix is uniform and apart from its seed (`Seeds` lets the seed fix it), and `H` is the only oracle. -/
noncomputable section
namespace Quantum
open Classical Common Common.Ladder Common.KeyOnly Function
/-- The key-only forger `sim` and the two solvers that are built on it lift to `A`, with `q` queries in `d` layers. -/
def SolversQuantum {F : Signer} (A : Attacker Unit (Bytes ⊕ F.Call) (Two (fun _ => Out) F.Reply) (Bytes × Sig))
    (code : Bytes → Out → A.S.V) (q d h : ℕ) (sim : Forger F → KeyOnly .rom) : Prop :=
  let Lifted {β : Type} (n : ℕ) (G : KeyOnly .rom → Public → P β) :=
    Lifts (fun p => G (sim (p ()))) A (fun _ => true) (Known (fun _ => true) code) q d (h + n)
  Lifted 0 id ∧ Lifted 4 (fun B => uncurry (toMlwe .rom true 55 B)) ∧ Lifted 3 fun B => uncurry (toStmsis .rom true B)
/-- The lattice terms for the key-only forger `B`. -/
def lattice (χ : PMF Pair) (B : KeyOnly .rom) : ℝ :=
  World.rom.mlwe χ (toMlwe .rom true 55 B) + World.rom.stmsis65 (toStmsis .rom true B)
/-- **The recipe.** The adversary makes `q` queries in `d` layers and `h` classical queries, and sends at most `N` messages. The writes
cost the root of `s Q ε` twice, where `s` counts all calls of the hash. -/
def RecipeQuantum : Prop := ∀ (F : Signer) (C : Caps) (χ : PMF Pair) good (stages : List Stage) (κ y : ℝ)
  (A : Attacker Unit (Bytes ⊕ F.Call) (Two (fun _ => Out) F.Reply) (Bytes × Sig)) enc (q d h N w : ℕ),
  Light F w → Sends Sum.isLeft A.shadow N → A.Usual Sum.isLeft enc q d h → let B := toNma F (A.shadow ())
  SolversQuantum A (fun x => enc (.inl x)) q d (4 * w * N + h) (toNma F) ∧
  ((∀ s ∈ stages, s.Ok) → Close F C good (chain stages) → 0 ≤ κ → RatioLe (.ofReal κ) F.key (ideal χ) → 0 ≤ C.ε → 0 < y →
    κ * (lattice χ B + (sharp q d h).collide 1 (N * (4 * w) + 3) (1 / 2 ^ 512) + 1 / 2 ^ 512) ≤ y →
    let e : ℝ := (q + ((((C.m + 2) * w + 7) * (N + 2) : ℕ) + h)) * C.Q * C.ε
    √(Pr (game F C (A.shadow ()))) ≤ √(chain stages y + spoilt F good + e) + √e)
/-- The same for the notions that count released signatures. -/
def ReleasedQuantum : Prop := ∀ (F : Signer) (C : Caps) (X : Sparing F) excused (χ : PMF Pair) good (fine : Key → Prop)
  (stages : List Stage) (κ y : ℝ)
  (A : Attacker Unit (Bytes ⊕ F.Call) (Two (fun _ => Out) F.Reply) (Bytes × Sig)) enc (q d h N w : ℕ),
  (∀ k x s, (F.step k x s).Calls (fun _ => true) w) → (∀ k x s, (X.step k x s).Calls (fun _ => true) w) →
  (∀ s o, (X.fix s o).Calls (fun _ => true) w) → Sends Sum.isLeft A.shadow N → A.Usual Sum.isLeft enc q d h →
  let B := toNmaStrict C X (A.shadow ())
  SolversQuantum A (fun x => enc (.inl x)) q d (w * (C.m + w + 3) * N + h) (toNmaStrict C X) ∧
  ((∀ s ∈ stages, s.Ok) → CloseStrict C X excused good (chain stages) → 0 ≤ κ → RatioLe (.ofReal κ) F.key (ideal χ) →
    0 ≤ C.ε → (∀ k x s, fine k → Only C.Fit (X.step k.pub x s)) → 0 < y →
    let e (j : ℕ) : ℝ := (q + (((j * w + 7) * (N + 2) : ℕ) + h)) * C.Q * C.ε
    κ * (√(lattice χ B + ((ideal χ).toOuterMeasure {k | ¬ fine k}).toReal +
      (sharp q d h).collide 1 (N * (w * (C.m + w + 3)) + 3) (1 / 2 ^ 512) + 1 / 2 ^ 512 +
      e (C.m + w + 2)) + √(e (C.m + w + 2))) ^ 2 ≤ y →
    √(Pr (strict F C excused (A.shadow ()))) ≤ √(chain stages y + spoilt F good + e (C.m + 2)) + √(e (C.m + 2)))
/-- The oracle terms at ML-DSA-65's sizes, for `2^128` quantum queries, `2^80` classical calls and `2^74` attempts. A collision of `μ`
costs at most `2^-124` at full depth and `2^-187` at depth `2^64`. The writes cost at most `2^-154` in the root when no
commitment has a chance over `2^-512`. -/
def RecipeSizes : Prop :=
  (sharp (2 ^ 128) (2 ^ 128) (2 ^ 80)).collide 1 (2 ^ 80) (1 / 2 ^ 512) ≤ 1 / 2 ^ 124 ∧
  (sharp (2 ^ 128) (2 ^ 64) (2 ^ 80)).collide 1 (2 ^ 80) (1 / 2 ^ 512) ≤ 1 / 2 ^ 187 ∧
  √((2 ^ 128 + (2 ^ 80 + 2 ^ 80)) * 2 ^ 74 * (1 / 2 ^ 512) : ℝ) ≤ 1 / 2 ^ 154
end Quantum
