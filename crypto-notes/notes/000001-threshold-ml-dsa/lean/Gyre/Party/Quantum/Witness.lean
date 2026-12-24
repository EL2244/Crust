import Gyre.Party.Quantum.Statement.Claim
import Gyre.Party.Witness.HonestWin
import Common.OracleGames.Main
import Common.Tools.Calls
/-! # Witnesses: the premises hold at 17 of 25, and for each classical adversary at its count of calls -/
noncomputable section
namespace Gyre.Party.Lifted.Witness
open Common Gyre.Engine Gyre.Party.Bridge
open Gyre.Keyed.Typed.Lifted (busy chained parted sizes)

theorem sends {α : Type} {w} {P : Prog Move Move.Reply α} {a F} (ha : P.Calls (fun x => !(x matches .hash _)) a)
    (hF : Frames w P F) : SendsBy w P a F := by
  induction P generalizing a F with
  | ret => trivial
  | draw l k ih => exact fun b _ => ih b (ha b) (hF b)
  | ask x k ih =>
    cases x
    case hash => exact fun r => ih r (ha.2 r) (hF r)
    case deliver => exact ⟨ha.1, hF.1, fun r => ih r (ha.2 r) (hF.2 r)⟩
    all_goals exact ⟨ha.1, fun r => ih r (ha.2 r) (hF r)⟩
/-- An adversary within the counts of the classical claim meets the premises on the games at the values of the birthday count. -/
theorem counted (p : Setup) (κ : Fixed) (𝒜 : Adversary) (Q a F G : ℕ) (h : Bounded 𝒜 Q a F G) :
    let a' := movesOf p a G; let n := own p a F; let N : ℝ := 2 * Q + (2 * busy p * a' + 2 * n)
    Meets p κ 𝒜 a F G (N * (N - 1) / 2 * (1 / 2 ^ 512)) 0 ((Q + n) * (1 / 2 ^ 256)) ((Q + (parted p * a' + n)) * Late.share p +
      ((p.N + 1) ^ 2 + 4) * (Q + (chained p (prims κ) * a' + n)) ^ 2 * (1 / Fintype.card Gyre.Keyed.Digest)) ∧
    Drawn.Hides p 𝒜 a 0 fun i => Q * Drawn.masses p a i := by
  intro a' n N
  have c (k) := games.2.2.2.2.2.2.2.2.2.1.2.1 _ _ _ isHash (𝒜 k) Q
  have one (k μ) := (c k 1 0 μ (h k).1.law).2.1
  simp only [Nat.cast_one, Nat.cast_zero, one_mul, add_zero] at one
  refine ⟨fun k => ⟨⟨sends (h k).2.1 (h k).2.2.1, sends (h k).2.1 (h k).2.2.2⟩, ?_, ?_, ?_⟩, fun k => ⟨(h k).2.1.law, one k _, one k _, one k _⟩⟩
  · have := (c k 2 (2 * busy p * a' + 2 * n) (1 / 2 ^ 512) (h k).1.law).2.2.2 (by positivity)
    push_cast at this; exact this
  · have := (c k 1 n (1 / 2 ^ 256) (h k).1.law).2.1
    rw [Nat.cast_one, one_mul] at this; exact this
  · have := more_games.2.1.2 _ _ _ isHash (fun _ => true) (𝒜 k) (sizes p (prims κ)) Q (chained p (prims κ) * a' + n) (parted p * a' + n) (Late.share p)
      (by simp only [Bool.and_true]; exact (h k).1.law) (one_div_nonneg.2 (Nat.cast_nonneg _)) (by unfold Late.share; positivity) fun _ _ => le_rfl
    rw [show (((sizes p (prims κ)).ν : ℝ) + 1) = (p.N + 1) ^ 2 + 4 by show (((p.N + 1) ^ 2 + 2 + 1 : ℕ) : ℝ) + 1 = _; push_cast; ring] at this
    push_cast at this; exact this
theorem met : Premises false Bridge.Witness.large Party.Witness.toy 6 (2 ^ 40) ∧
    Premises true (Bridge.Witness.wideSetup 25 17 8 (2 ^ 21)) Party.Witness.toy 6 (2 ^ 40) :=
  let ⟨⟨_, _, a, b, c, d, e, _, f, _, _, g⟩, _, _, a', b', c', d', e', _, f', _, _, g'⟩ :=
    Party.Witness.largePremises Bridge.Witness.idle fun _ => by simp [Bridge.Witness.idle, Prog.Calls, Frames, parsed]
  ⟨⟨a, b, c, d, e, f, g⟩, a', b', c', d', e', f', g'⟩
end Gyre.Party.Lifted.Witness
