import Refine.Glaze.Statement.Game
import Refine.Glaze.Statement.Joined
import Glaze.Game.Statement.Rotation
/-! # The game's numbers, rotation and steering are those of the code -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical
open Common (Bytes Fq q Pad Pair)
open Common.KeyOnly (Public)
open Fips204 (R Rq real sampleInBall)
open Mldsa (read par used)
open _root_.JointTest (Rules cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting

/-- **The rows of Table 1 have the numbers of the game's rows.** -/
def SameRows : Prop := ∀ a, params.ROWS = .ok a → ∀ r ∈ a.val, params.derive r ⦃ d => ∃ ρ ∈ rows,
  (ρ.T, ρ.N, ρ.chain, ρ.K) = (r.signers.val, r.n.val, r.chain.val, r.per_block.val) ∧ r.dev1.val = ρ.dev₁ ∧ r.dev2.val = ρ.dev₂ ∧
  d.m0.val = ρ.m₀ ∧ d.b.val = ρ.b ∧ d.half_b2_units.val = ρ.half ∧ d.level.val = ρ.start ∧ d.window.val = Row.window ∧
  ((d.level.val + d.window.val / 2).toNat + Moulin.P / 2) % Moulin.P = ρ.far ⦄
/-- The rotation r has the signs and vectors of the words ω. -/
def Turns (r : Rot) (ω : Fin 257 → Fin 129 → Spec.Words) : Prop := ∀ t : Fin 257, Spec.sign ω t = r.signs[t.val]! ∧
  r.vectors[t.val]!.length = 257 - t.val ∧
  ∀ n : Fin 257, Spec.mirror ω t n = if t.val ≤ n.val then (r.vectors[t.val]!)[n.val - t.val]! else 0
/-- **Tables exist** at the rotation of the specification: each rotation that the code expands has kept words of the game, and
its matrix is their rounded matrix. -/
def Tables : Prop := ∀ (O : Outside) ρ Δ rules heavy [Kit ⟨ρ, .spec, Δ, rules, heavy⟩],
  (∀ r (w : Twist .spec), Turns r w.word → w.word ∈ Rotation.spec.law.support → Kit.turns (G := ⟨ρ, .spec, Δ, rules, heavy⟩) r w) → (∀ seed, seed.length = 64 → O.expand seed = Rotation.expand O.H seed) →
  (∀ r, O.rounded r = some (Rotation.matrix O.H r)) →
  ∃ T : Table ⟨ρ, .spec, Δ, rules, heavy⟩, ∀ z, Reads O z (T z)
/-- The matrix of transforms A has the coefficients of the game's matrix. -/
def SameMatrix (A : Vector (Vector Rq 5) 6) (k : Public) : Prop := ∀ r s x, (Fips204.intt (A[r])[s])[x] = k.1.2 r s x
/-- **The rules of the specification steer as the code does**, at each hash X, if SampleInBall ends on each commitment hash of mu. -/
def SameSteer : Prop := ∀ (X : Fips204.Xof) (O : Outside) (G : Game) [Kit G] (T : Table G) (k : Public) A t0 (n dev : ℕ) mu w,
  O.shake = X.H → (∀ z, Reads O z (T z)) → G.rules = .spec n dev → SameMatrix A k → dev < 2 ^ 17 →
  (∀ x : Fin (6 * 256), (t0[x.val / 256]! : R)[x.val % 256]! = Common.low k.2 x) →
  O.steer = (Steering.steer (Steering.keyOf .MlDsa65 A t0 dev 8184) · · · X) →
  (∀ j, (sampleInBall (par .MlDsa65) X used (X.h (mu ++ Common.w1Encode (G.rules.high k w j)) 48)).isSome) →
  Agrees O T k mu w n
/-- **The code's nonces have the cells of the game.** -/
def SameCells : Prop := ∀ t A (k : Public) g f j, SameMatrix A k → ∀ y ∈ Nonce.build (l := 5) (k := 6) t A 8184 g f j,
  ∀ w, Flat y.1.y w → y.1.cells = padList (cells (Common.image k.1.2 w))

end Refine.Glaze.Play
