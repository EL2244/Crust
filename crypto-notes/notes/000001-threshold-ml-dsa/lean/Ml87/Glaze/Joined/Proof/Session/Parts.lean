import Ml87.Glaze.Joined.Statement.Session
import Ml87.Glaze.Centred.Game.Proof.Premises.Blocks
-- A copy of `Glaze.Joined.Proof.Session.Parts` at the constants of ML-DSA-87.
/-! # The parts of the proof over the ideal check -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Classical
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting}

/-- A valid signature under the dealt key, on a message that no run of an honest party approved for this key. -/
def plainWin : Goal (scheme Γ) (Forgery (types Γ)) := fun f g => do
  pure ((← accepts (world Γ).hash 75 g.log.pub.1.pk f.msg f.sig) ∧ ∀ i run r, g.log.Started i run (.sign r) → r.share = holding g.log.pub.1 → r.msg ≠ f.msg)
/-- The dealer's check, on a deal with its key. -/
def Passed (Γ : Setting) (d : Deal Γ.ρ × Pair) : Prop := Γ.Δ.pass d.1

/-- **Part F.** The parties of `U` outside `C` may be run by the adversary. -/
def Filled : Prop := Each fun Γ n C U _ A => advantage n C A ≤ (model Γ n.Qa n.Qs).adv (world Γ).env U.1 plainWin (fill (model Γ n.Qa n.Qs) C A)
/-- **Part C.** The calls of the simulator of sessions around the filled adversary. -/
def Calling : Prop := Each fun Γ n C U _ A => ∀ j, (simulate U n.Z j n.Qa n.Qs (fill (model Γ n.Qa n.Qs) C A)).Calls n.calls n.moves
/-- **Part S.** Sessions reduce to the game on blocks. All errors of the hash are paid once. -/
def Reduced : Prop := Each fun Γ n C U j A =>
  let B := fill (model Γ n.Qa n.Qs) C A; let T := Γ.test U n.Z; let δ := given (keyed Γ.ρ) (Passed Γ)
  (model Γ n.Qa n.Qs).adv (world Γ).env U.1 plainWin B ≤
    n.calls ^ 2 / 2 ^ 508 + (Γ.ρ.m + 1 + Γ.ρ.m.choose 2) * n.calls / 2 ^ 256 + n.Qa / (prime : ℝ) ^ 4 +
    T.forgery n.counts δ (simulate U n.Z j n.Qa n.Qs B) + ∑ l ∈ U.1ᶜ, T.reaches n.counts δ T.FailedAtPick (simulate U n.Z l n.Qa n.Qs B)
/-- The simulator's draw for a block, with other heavy draws. -/
abbrev Setting.tiltedBy (Γ : Setting) (U : PieceSet Γ.ρ) (Z : ℝ) (heavy : ℕ → Heavy (Party Γ.ρ) Γ.R) (A : Team Γ) (e : ℕ → Party Γ.ρ → Option Entry) :
    (Fin A.order.K → Option Chal) → PMF ((Party Γ.ρ → Spin Γ.R) × (Fin A.order.K → ℤ)) :=
  tilted A.order.line Z #(A.set \ U.1) A.order.K fun k c => heavy A.order.row (A.set ∩ U.1) (e k) c #(A.set \ U.1)
/-- **Part M.** The joined form meets the premises of the core, with heavy draws that cover the weights. -/
def Premises : Prop := ∀ (Γ : Setting) (n : Numbers) (U : PieceSet Γ.ρ) heavy, Γ.Fits n → (∀ r, Covers (Γ.line r) n.Z 0 (heavy r)) →
  Test.Meets { Γ.test U n.Z with tilted := Γ.tiltedBy U n.Z heavy } (Good Γ) (n.figures Γ.ρ.m) ∧
  (∀ d k, Good Γ d k → ∀ A, ∃ φ : Twist Γ.R → Chal → ℝ≥0∞, ∀ c, Fit c →
    (∀ w x, (Γ.test U n.Z).failing d k A ((Γ.test U n.Z).watched A) w c x ≤ .ofReal es * inside x * φ w c) ∧
    ∀ a < A.order.K, mean (spun (Party Γ.ρ) Γ.R A.order.K) (fun ω => φ ((Γ.test U n.Z).twist A ω a) c) ≤ .ofReal n.fail)
/-- **Part N.** A sampler that leaves a remainder lies near one that covers the weights. -/
def Nearby : Prop := ∀ (Γ : Setting) (n : Numbers) (U : PieceSet Γ.ρ), Γ.Fits n → ∃ heavy, (∀ r, Covers (Γ.line r) n.Z 0 (heavy r)) ∧
  ∀ A e c, statDist (Γ.tiltedBy U n.Z heavy A e c) (Γ.tiltedBy U n.Z Γ.heavy A e c) ≤ A.order.K * n.spill
/-- **Part K.** Few matrices are bad, the rate of the check, and the number of parties that hold a piece. -/
def PairsHidden : Prop := ∀ (Γ : Setting) (n : Numbers) (U : PieceSet Γ.ρ), Γ.Fits n →
  spoilt (given (keyed Γ.ρ) (Passed Γ)) (Good Γ) ≤ 2⁻¹ ^ 290 ∧ ((keyed Γ.ρ).toOuterMeasure {d | Passed Γ d}).toReal * n.R = 1 ∧ #U.1ᶜ = Γ.ρ.m

namespace Order
variable (B : Order Γ) {b b' k k' : ℕ}
theorem number_lt (hb : b < B.blocks) (hk : k < B.K) : B.number b k < B.size :=
  (Nat.add_lt_add_left hk _).trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hb)
theorem number_div (hk : k < B.K) : B.number b k / B.K = b := by
  rw [number, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hk), Nat.div_eq_of_lt hk, Nat.zero_add]
theorem number_mod (hk : k < B.K) : B.number b k % B.K = k := by rw [number, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk]
theorem number_inj (hk : k < B.K) (hk' : k' < B.K) (h : B.number b k = B.number b' k') : b = b' ∧ k = k' :=
  ⟨by rw [← B.number_div (b := b) hk, h, B.number_div hk'], by rw [← B.number_mod (b := b) hk, h, B.number_mod hk']⟩
theorem number_fin_inj {k k' : Fin B.K} (h : B.number b k = B.number b' k') : b = b' ∧ k = k' := (B.number_inj k.2 k'.2 h).imp_right Fin.ext
end Order
theorem place_inj {id id' : Sid} {b b' : ℕ} (h : place id b = place id' b') : id = id' ∧ b = b' :=
  (Nat.pair_eq_pair.1 h).imp_left fun e => finFunctionFinEquiv.injective (Fin.ext e)
/-- The sizes of the lines. -/
theorem lines_sizes : ∀ L ∈ lines, 0 < L.T ∧ L.T ≤ L.T' ∧ L.T' ≤ L.N ∧ L.N ≤ 25 ∧ L.m ≤ 9 ∧ 2 ≤ L.K ∧ L.K ≤ 306 ∧ L.T ≤ L.N := by decide +kernel

end Glaze.Game.Joined
