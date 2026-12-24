import Graupel.Keygen.Checks.Statement
import Graupel.Statement.Tamper.Game
import Moulin.Statement.Mac
/-! # Graupel's key generation: the ideal engine

Rounds 0 to 22 of key generation run an MPC engine. Here the engine is ideal, in the form that its theorem gives
(MoulinUnaided.Statement.Engine) together with Lemma 1 of proofs/graupel-keygen.md. The adversary names the shares of all holders
but one, the least honest party. The game then draws the secrets, the bare masks, the four coins and the 17 keys, and the
least honest party gets each true value less all named shares. The opened ties are folded into the shares. -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Common
open Moulin (Fp F RowShare)
open Checks (prime primeQ count)

/-! ## The long row -/
/-- The places of the 222,784 secrets: sk, its square, ok, the lock secrets, their products with ok, s and a. -/
inductive Place
  | sk (a : Fin 4) (k : Fin 15360) | square (a : Fin 4) (k : Fin 15360) | ok (k : Fin 15360)
  | lock (j : Fin 5) (n : Fin 960) | product (j : Fin 5) (k : Fin 15360)
  | s1 (i : Fin (5 * 256)) | s2 (i : Fin (6 * 256)) | auto (k : Fin 128)
  deriving Fintype
/-- The 248 claims: on the rows at prime l, on t, and on the shares at prime l of Q. -/
inductive Target | rows (l : Fin 34) (c : Fin (count l)) | key (c : Fin 6) | shares (l : Fin 6) (c : Fin 10)
  deriving Fintype
abbrev Target.p : Target → ℕ | rows l _ => prime l | key _ => q | shares l _ => primeQ l
/-- The 4,364 digit sums. -/
abbrev Digit := (t : Target) × Fin (Nat.clog 3 t.p)
/-- The bare masks: for m, m₂, m₃, the values n and Γ. -/
inductive Bare | mask (i : Fin 28672) | second (r : Fin 512) | third (r : Fin 512) | digit (d : Digit) | gamma (k : Fin 128)
  deriving Fintype
/-- The 256,974 values of the long row. -/
inductive Cell | secret (p : Place) | bit (b : Fin 2) | bare (x : Bare)
  deriving Fintype
/-- A coin is four small rows of three values. -/
abbrev Coin := Fin 4 → Fin 3 → Fp

/-! ## What the engine makes -/
/-- The secrets that the program draws. -/
structure Made where (sk : Parts) (ok : Coefficients) (g : Fin 5 → LockSecret) (s : Pair)
def Made.law : PMF Made := do
  pure ⟨← partsOf sparseTernary, ← coefficientsOf ternary, ← each 5 fun _ => lockSecret, ← Stock.key⟩
/-- The vector Ξ, over the integers. -/
def Made.value (κ : Made) : Place → ℤ
  | .sk a k => κ.sk a k
  | .square a k => invFun RingSk.element (RingSk.element κ.sk ^ 2) a k
  | .ok k => κ.ok k
  | .lock j n => κ.g j ⟨256 * (n / 240) + n % 240, by omega⟩
  | .product j k => invFun RingOk.element (RingOk.element (lockInRows (κ.g j)) * RingOk.element κ.ok) k
  | .s1 i => κ.s.1 i
  | .s2 i => κ.s.2 i
  | .auto k => correlation 1 36 κ.s κ.s (k.castLE (by decide))
/-- The two tested values, over the integers, and their caps. -/
def Made.tested (κ : Made) : Fin 2 → ℤ :=
  ![∑ a, ∑ k, κ.value (.square a k) ^ 2, 171500 * κ.value (.auto 0) + ∑ k with k ≠ 0, κ.value (.auto k) ^ 2]
def cap : Fin 2 → ℕ := ![15000 ^ 2, 82261899999]
/-- The norm bit and the key bit. Each test reads its value modulo the engine's prime. -/
def Made.bit (κ : Made) (b : Fin 2) : Fp := if (κ.tested b : Fp).val ≤ cap b then 1 else 0
/-- The secrets, the bare masks, the four coins, the key of the long row and the keys of the 16 small rows. -/
structure Drawn where (made : Made) (bare : Bare → Fp) (coin : Fin 4 → Coin) (key : F) (keys : Fin 4 → Fin 4 → F)
def Drawn.law : PMF Drawn := do pure ⟨← Made.law, ← unif _, ← unif _, ← unif _, ← unif _⟩
/-- The values of the long row. -/
def Drawn.value (d : Drawn) : Cell → Fp | .secret p => d.made.value p | .bit b => d.made.bit b | .bare x => d.bare x

/-! ## Shares -/
/-- Shares of the values of the long row, of its key and the products with it, and the same for the small rows. -/
abbrev Held := (Cell → Fp) × RowShare Cell × (Fin 4 → Coin) × (Fin 4 → Fin 4 → RowShare (Fin 3))
/-- All shares together. -/
def Drawn.whole (d : Drawn) : Held :=
  (d.value, (d.key, fun c => d.value c • d.key), d.coin, fun k r => (d.keys k r, fun a => d.coin k r a • d.keys k r))
variable (N : ℕ) (C : Finset Party)
/-- The honest parties of the committee, and the least of them. -/
def honest : Finset Party := {j | j.val < N ∧ j ∉ C}
def lead : Party := if h : (honest N C).Nonempty then (honest N C).min' h else 0
/-- The named shares. The entry at none is a term of the coordinator, which no party holds. -/
abbrev Names := Option Party → Held
/-- What party j holds, for the named shares σ and the sum w of all shares. -/
def handed (σ : Names) (w : Held) (j : Party) : Held :=
  if j = lead N C then w - σ none - ∑ i with i.val < N ∧ i ≠ j, σ (some i) else σ (some j)

/-! ## A protocol over the ideal engine -/
/-- The protocol that follows the engine, as code on random oracles Z with a state S. The adversary starts from a value of I
and makes calls Q. enter takes the parties' shares, and last judges the adversary's output. -/
structure Host (α : Type) where
  (S Z Q I : Type) (V : Z → Type) (R : Q → Type) (ν : (z : Z) → PMF (V z))
  (init : Prog Z V (I × S)) (answer : (x : Q) → S → Prog Z V (R x × S))
  (enter : (Party → Held) → S → Prog Z V S) (last : α → S → Prog Z V Prop)
variable {α : Type} (H : Host α)
/-- An adversary makes the protocol's calls, and it names shares. -/
abbrev Host.Adversary := H.I → Prog (H.Q ⊕ Names) (Tamper.Named H.R Names) α
/-- The game's answers. Only the first naming counts. -/
def Host.ideal : (x : H.Q ⊕ Names) → Bool × H.S → Prog H.Z H.V (Tamper.Named H.R Names x × Bool × H.S)
  | .inl x, s => (fun r => (r.1, s.1, r.2)) <$> H.answer x s.2
  | .inr σ, s => if s.1 then pure ((), s) else do
      let d ← sample Drawn.law
      pure ((), true, ← H.enter (handed N C σ d.whole) s.2)
/-- The chance that A wins. -/
def Host.chance (A : H.Adversary) : ℝ := (Env.random H.ν).Pr do
  let y ← H.init
  let r ← (A y.1).serve (H.ideal N C) (false, y.2)
  H.last r.1 r.2.2
end Graupel.Keygen.Whole
