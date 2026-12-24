import Gyre.Records.Quantum.Statement.Claims
import Common.OracleGames.Main
/-! # Witness: the premises on the three games hold for each classical adversary, at its count of calls -/
noncomputable section
namespace Gyre.Records.Typed.Lifted.Witness
open Common
open Gyre.Engine (Setup)
open Gyre.Keyed (Digest)
variable {p : Setup} {π : Primitives}

/-- An adversary with `Q` calls of the oracle and `a` moves meets the premises at the values of the birthday count. -/
theorem counted (𝒜 : Adversary p π) (Q a : ℕ) (hQ : ∀ k, Law.Calls Sum.isLeft (𝒜 k) Q) (ha : ∀ k, Law.Calls Sum.isRight (𝒜 k) a) :
    let N : ℝ := 2 * Q + 2 * busy p * a
    Meets 𝒜 a (N * (N - 1) / 2 * (1 / 2 ^ 512)) 0 (Q * (1 / 2 ^ 256))
      ((Q + parted p * a) * Late.share p + (2 * (p.f + 1) * (p.T + 1) ^ 2 + 6) * (Q + chained p π * a) ^ 2 * (1 / Fintype.card Digest)) := by
  intro N k
  have c := games.2.2.2.2.2.2.2.2.2.1.2.1 _ _ _ Sum.isLeft (𝒜 k) Q
  have few : Law.Calls (fun x => Sum.isLeft x && hashes x) (𝒜 k) Q := by
    have all {n} {c : Prog _ (Two In.Out fun _ : Move p π => Sent p π) (Digest × Bytes × Sig)} (h : Law.Calls Sum.isLeft c n) {m} (l : n ≤ m) :
        Law.Calls (fun x => Sum.isLeft x && hashes x) c m := by
      induction c generalizing n m with
      | ret => trivial
      | draw q f ih => exact fun b hb => ih b (h b hb) l
      | ask x f ih =>
        have : (x.isLeft && hashes x).toNat ≤ x.isLeft.toNat := by cases x.isLeft <;> cases hashes x <;> simp
        exact ⟨this.trans (h.1.trans l), fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _ |>.trans (Nat.sub_le_sub_left this _))⟩
    exact all (hQ k) le_rfl
  refine ⟨ha k, ?_, ?_, ?_⟩
  · have := (c 2 (2 * busy p * a) (1 / 2 ^ 512) (hQ k)).2.2.2 (by positivity)
    push_cast at this; exact this
  · have := (c 1 0 (1 / 2 ^ 256) (hQ k)).2.1
    rw [Nat.cast_one, Nat.cast_zero, one_mul, add_zero] at this; exact this
  · have := more_games.2.1.2 _ _ _ Sum.isLeft hashes (𝒜 k) (sizes p π) Q (chained p π * a) (parted p * a) (Late.share p) few
      (one_div_nonneg.2 (Nat.cast_nonneg _)) (by unfold Late.share; positivity) fun _ _ => le_rfl
    rw [show (((sizes p π).ν : ℝ) + 1) = 2 * (p.f + 1) * (p.T + 1) ^ 2 + 6 by
      show ((2 * (p.f + 1) * (p.T + 1) ^ 2 + 4 + 1 : ℕ) : ℝ) + 1 = _; push_cast; ring] at this
    push_cast at this; exact this
end Gyre.Records.Typed.Lifted.Witness
