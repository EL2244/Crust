import Quantum.Statement.HashChainRules
import Quantum.Extract.Statement
/-! # Collisions, hash chains and extraction for adversaries with quantum and classical queries

The rules of Quantum.Statement.HashChainRules add classical queries in roots, so their values are cubic in the number of
such queries. Here they add in squares, as in the birthday bound. These values gain where classical queries lead, and
for few such queries the cubic ones are smaller. The player makes c queries in superposition in δ layers over its whole
run, and n classical queries. Hamoudi, Liu and Sinha (arXiv 2211.12954, Theorem 6.1) give the order (n² + n c² + c³) γ
with no constants. Their bound on depth is on circuits between two measurements, and is not the δ of this file. -/
noncomputable section
namespace Quantum.Hybrid
open Classical Common
/-- The factor on γ. The proof follows a database of the at most c + n points that were queried. x is the gain of the
layers, y² sums the chances that a classical query meets an entry, and z² those that it meets an entry that only layers
have read. -/
def factor (c δ n : ℝ) : ℝ :=
  let x := 2 * √(2 * δ * c * (c + n)); let y := √(n * c + n * (n - 1) / 2); let z := √(n * c)
  (x + √(y ^ 2 + 2 * y * (√5 * x + z))) ^ 2
/-- Here c = i q and δ = i d. The calls that answer the adversary's h classical calls count as if they were recorded, with
the relay's own n calls, as in Quantum.Statement.Looks. -/
def CollideHybrid : Prop := ∀ α, Each α fun o p j q d h => ∀ (k n : ℕ) (γ : ℝ), 0 ≤ γ → let i := max (2 * j * k - 1) 0
  Collide.Resists o p k n γ (factor (i * q) (i * d) (n + k * h) * γ)
/-- With no quantum query the factor is the birthday count. It always lies under 4 times the factor of collisionBound with
sqrt n in place of n inside the square. At large counts that simple form is 8 times the factor with no quantum query, 4 times with no classical query, and about
1.4 times at c = n and δ = 1. -/
def Shape : Prop := ∀ (c δ : ℝ) (n : ℕ), 0 ≤ c → 0 ≤ δ →
  factor 0 δ n = n * (n - 1) / 2 ∧ factor c δ n ≤ 4 * (2 * √(2 * δ * c) + √n) ^ 2 * (c + n)
/-- The textbook form, for an algorithm with q quantum queries in d layers and h classical queries. Two more classical
queries check its output. -/
def Collision : Prop := ∀ (X Y : Type) [Fintype Y] [Nonempty Y] (A : Textbook.Alg Unit X Y (X × X)) q d h,
  Textbook.Queries A q d h → let p := Textbook.collision (A.shadow ()); let M : ℝ := Fintype.card Y
  p ≤ factor q d (h + 2) / M ∧ p ≤ 4 * (2 * √(2 * d * q) + √(h + 2)) ^ 2 * (q + h + 2) / M
/-- The value for hash chains. x is the gain of the layers, as in chainBound, and y² sums the chances that a classical
query meets a head or a name of the database, or ends a witness in a part. A witness has at most R + l entries. -/
def chainValue (z : HashChain.Sizes) (ε c δ n m : ℝ) : ℝ :=
  let s := (c + n) * z.γ
  (8 / 3 * (2 * √(δ * c) * (√ε + √(((z.R + z.l) * z.ν + 2) * s))) + 2 * √(z.R + z.l + 3) * √(n * (z.ν + 1) * s + m * ε)) ^ 2
/-- The counts are those of HashChainLooks. chainBound has n² (ν + 1) s where this value has 4 (R + l + 3) n (ν + 1) s, so
this value can be the better one only once n passes 4 (R + l + 3). It pays 4 (R + l + 3) m ε where chainBound pays about m ε. -/
def HashChainHybrid : Prop := ∀ (Q α : Type) (R : Q → Type) (A : Attacker Unit Q R α) o k (q d h : ℕ) (z : HashChain.Sizes)
  (n m : ℕ) (ε : ℝ), A.Meets (fun x => o x && k x) (Marked o k) q d h → 0 ≤ ε → (∀ r < z.R, z.ε r ≤ ε) →
  HashChain.Resists o k (A.shadow ()) z n m (chainValue z ε q d (n + h) (m + h))
/-- Extract.Binding with the classical queries in squares: 2 (4 q + sqrt(5 h))² in place of 8 (q + h)². -/
def BindingHybrid : Prop := ∀ (C T Q Y α σ : Type) (R : Q → Type) (S : Regs) [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]
  (mark : C → Y → T) (t : Extract.Player S C T Y R α) ψ o (j q d h l : ℕ) (γ γ' : ℝ) (host : (x : Q) → σ → PMF (R x × σ)) s,
  mass ψ = 1 → Extract.Fits o j q d h l t → Extract.Rare mark γ → Extract.Apart mark γ' → Still o host →
  Extract.chance host s (fun r => Extract.Missed mark r.1.2.1 r.1.2.2) (Extract.simulated mark (Extract.logged t [] []) ψ) ≤
    2 * (4 * q + √(5 * h)) ^ 2 * ((q + h) * γ' + l * γ)
def Claim : Prop := CollideHybrid ∧ Shape ∧ Collision ∧ HashChainHybrid ∧ BindingHybrid
end Quantum.Hybrid
