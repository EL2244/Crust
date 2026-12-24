import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Proof.Box.OneJoinBase
import Rime.Proof.End.Table
import Rime.Proof.Figures.Bridge
import Rime.Proof.KeyGeneration.ShellInvEval
import Rime.Proof.KeyGeneration.ShellRunGo
import Rime.Proof.KeyGeneration.ShellText
import Rime.Witness.Honest.Step
import Rime.Witness.Live.KeyEval
open Rime.Model Rime.Witness.Honest
noncomputable section
namespace Rime.Reasons.Witness.HonestRun
open Classical Finset Function Shared.Games Shared.GamesRime Common
def fours : Pair := (fun _ => 4, fun _ => 4)
theorem kept_zero (m) : Strings.kept 0 m = .replicate 1088 0 := by
  unfold Strings.kept; simp only [Pi.zero_apply]; decide +kernel
theorem bounded_zero : stockPiece 0 = some fours := by
  have z (k : ℕ) : (List.replicate 1088 0).getD k 0 = 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  simp only [stockPiece, kept_zero, List.length_replicate, z]
  rw [if_pos fun _ _ => by decide]; rfl
theorem times_const (c : ℤ) (m) : times (fun _ => c) (conj fun _ => c) m = c * c * times (fun _ => 1) (conj fun _ => 1) m := by
  simp only [times, conj, mul_sum]
  exact sum_congr rfl fun e _ => by split_ifs <;> ring
theorem gram_const (w : ℤ) (m) : gram (fun _ => w * 4, fun _ => w * 16) m = 3152 * (w * w) * times (fun _ => 1) (conj fun _ => 1) m := by
  have a (n) (c : ℤ) (l : Fin n) : part (n := n) (fun _ => c) l = fun _ => c := rfl
  simp only [gram, a, times_const (w * 4), times_const (w * 16), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring
theorem room_small {v u s r Y : ℤ} (u₀ : v = 256 * Y / 2 ^ 48) (u₁ : u = 254 * Y / 2 ^ 48) (y : 10 ^ 10 * 2 ^ 48 ≤ 254 * Y)
    (rest : u ^ 2 ≤ s) (hr : r = 4 * 2 ^ 30 - (49 * v / 2 ^ 10 + 1)) : ¬ 2 * 112896 * s / 2 ^ 20 < r * r := by
  have a : -(43 * u) ≤ 100 * r ∧ 100 * r ≤ 43 * u := by omega
  rw [not_lt, Int.le_ediv_iff_mul_le (by norm_num)]
  nlinarith [sq_le_sq' a.1 a.2]
theorem spread_fails {lam off} {un : Vector ℤ 128} {Y : ℤ} (u₀ : un[0] = 256 * Y / 2 ^ 48) (u₁ : un[(1 : Fin 128)] = 254 * Y / 2 ^ 48)
    (y : 10 ^ 10 * 2 ^ 48 ≤ 254 * Y) : spread lam off un = false := by
  unfold spread
  dsimp only
  generalize logMgf _ = r
  refine Bool.and_eq_false_iff.2 (.inr (decide_eq_false (room_small u₀ u₁ y ?_ rfl)))
  exact single_le_sum (f := fun m : Fin 128 => un[m] ^ 2) (fun _ _ => sq_nonneg _) (mem_erase.2 ⟨by decide, mem_univ _⟩)
theorem wide_fails {nb nom lam off} {w D : ℤ} (d : 0 ≤ D) (le : D ≤ w)
    (big : 10 ^ 10 * 2 ^ 48 ≤ 3152 * 254 * (D * D) * (2 ^ 88 / (nom : ℕ) : ℤ)) :
    keyCheck nb nom lam off (fun _ => w * 4, fun _ => w * 16) = false := by
  have t₀ : times (fun _ => 1) (conj fun _ => 1) ((0 : Fin 128).castLE (by decide)) = 256 := by decide +kernel
  have t₁ : times (fun _ => 1) (conj fun _ => 1) ((1 : Fin 128).castLE (by decide)) = 254 := by decide +kernel
  have c : (0 : ℤ) ≤ 2 ^ 88 / (nom : ℕ) := Int.ediv_nonneg (by norm_num) (Int.natCast_nonneg _)
  unfold keyCheck
  simp only [gram_const]
  generalize (2 ^ 88 / (nom : ℕ) : ℤ) = k at *
  generalize times (fun _ => 1) (conj fun _ => 1) = T at *
  rw [spread_fails (Y := 3152 * (w * w) * k), Bool.and_false]
  · rw [Vector.getElem_ofFn]; exact congrArg (· / 2 ^ 48) ((congrArg (3152 * (w * w) * · * k) t₀).trans (by ring))
  · rw [Fin.getElem_fin, Vector.getElem_ofFn]; exact congrArg (· / 2 ^ 48) ((congrArg (3152 * (w * w) * · * k) t₁).trans (by ring))
  · have := mul_le_mul_of_nonneg_right (mul_self_le_mul_self d le) c
    linarith
theorem rows_wide : ∀ ρ ∈ allowed, ρ.dist = .uniform → 10 ^ 10 * 2 ^ 48 ≤ 3152 * 254 * ((ρ.L : ℤ) * ρ.L) * (2 ^ 88 / (ρ.nom : ℕ) : ℤ) := by
  decide +kernel
theorem share_fours {ρ : Row} {W : World ρ.n} {i} {S : SignerSet (setting ρ W)} (m : i ∈ S.1) :
    ∃ w : ℤ, ρ.L ≤ w ∧ shareOf (fun _ => fours) i S = (fun _ => w * 4, fun _ => w * 16) := by
  refine ⟨(∑ C : PieceSet (setting ρ W), (setting ρ W).weight i S.1 C.1 : ℕ), ?_, ?_⟩
  · refine Nat.cast_le.2 (le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ ⟨S.1.erase i, by rw [card_erase_of_mem m, S.2]⟩)))
    simp [sdiff_erase_self m]
  · rw [shareOf, ← sum_smul]
    generalize ∑ C : PieceSet (setting ρ W), (setting ρ W).weight i S.1 C.1 = w
    ext k <;> simp [scaled, fours]
theorem no_ball : admissible (sampleInBall fun _ => 255) = false := by
  refine Bool.and_eq_false_iff.2 (.inl (Bool.and_eq_false_iff.2 (.inr (decide_eq_false ?_))))
  decide +kernel
theorem no_pick (A t n mu y) : Meet.pickAt (fun _ _ => 255) A t n mu y = none := by
  simp only [Meet.pickAt, steer, Live.Sign.ev_bind, Live.Sign.ev_each, Live.Sign.ev_map, Live.Sign.ev_pure, Live.Sign.ev_call, choose, no_ball]
  rfl
end Rime.Reasons.Witness.HonestRun
