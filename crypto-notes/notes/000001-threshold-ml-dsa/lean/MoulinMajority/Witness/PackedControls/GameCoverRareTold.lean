import MoulinMajority.Witness.PackedControls.GameCoverRarePlan
import MoulinMajority.Witness.PackedControls.GameCoverRealPay
open Moulin
noncomputable section
namespace MoulinMajority.Packed.Ablation.Game.Cover.Rare
open Classical Finset Function Shared.Games Moulin.Proof Common

def sgn (x : Fp) : Fp := x * (sqrtLow (x * x))⁻¹
def nK (k : ℕ) : ℕ := 61952 * tc.attempts + 764 * (k / 2) + (676 + 44 * (k % 2) + 43)

theorem sum_bits_lt (f : ℕ → Bool) : ∀ n, ∑ l ∈ range n, 2 ^ l * (f l).toNat < 2 ^ n
  | 0 => by simp
  | n + 1 => by
    rw [sum_range_succ, pow_succ]
    have := sum_bits_lt f n
    have : (f n).toNat ≤ 1 := Bool.toNat_le _
    have : 2 ^ n * (f n).toNat ≤ 2 ^ n := (Nat.mul_le_mul_left _ this).trans (mul_one _).le
    omega

theorem top_bit {K : ℕ} {E : ℕ → Fp} {i j : ℕ} (h : Moulin.P ≤ numAt K E i j 44) : bitAt K E i (j + 43) = true := by
  by_contra hb
  have hb' : bitAt K E i (j + 43) = false := by simpa using hb
  have hlt : numAt K E i j 44 < 2 ^ 43 := by
    unfold numAt
    rw [sum_range_succ, hb', Bool.toNat_false, mul_zero, add_zero]
    exact sum_bits_lt (fun l => bitAt K E i (j + l)) 43
  have : (2 : ℕ) ^ 43 ≤ Moulin.P := by norm_num [Moulin.P]
  omega

theorem nK_lt {k : ℕ} (hk : k < 8) : nK k < 62716 * tc.attempts := by
  have : tc.attempts = 4 := rfl
  unfold nK; rw [this]; omega

theorem allOne_of {δ : Party Gc → ℕ → Pair} {T : Table Gc} (hun : ¬ Unlucky tc (Vc δ T)) (hno : NoTold δ T) {k : ℕ}
    (hk : k < 8) : sgn (aAt tc (Vc δ T) (aOf tc (nK k)) (sOf tc (nK k))) = 1 := by
  have ht := tcPack
  have hK : tc.attempts = 4 := rfl
  obtain ⟨T17, S, go⟩ := true17 (T := T) (δ := δ) hun
  obtain ⟨-, -, met⟩ := trueRun Gc tc ht (γT T δ) (oT bareCopy T δ) 17 (by omega) T17 hun
  obtain ⟨hR, hM, hG⟩ := (Prog.splits Gc tc ht (γT T δ) _ S).1 (met (by omega))
  obtain ⟨-, htold, hgg, -⟩ := Prog.means Gc tc ht (γT T δ) _ (sizes Gc tc ht) S (kinds Gc tc ht) kron (go 3 (by omega))
    (go 11 (by omega)) hR hM
  have hself : Prog.Keeps tc (Vc δ T) (Vc δ T) := ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  have hgate := (hself.goods (hz := sizes Gc tc ht) (hgg.1 hG)).1 (hgg.1 hG)
  have hτ : k / 2 < tc.attempts := by rw [hK]; omega
  have hsel : selOf (ysOf tc (γT T δ)) (k / 2) = none := by
    by_contra hs
    exact hno ⟨k / 2, hτ, (htold (k / 2)).2 ⟨hτ, Option.ne_none_iff_isSome.1 hs⟩⟩
  have hgood : goodOf (ysOf tc (γT T δ)) k ≠ 1 := by
    intro h1
    have hmem : k ∈ [2 * (k / 2), 2 * (k / 2) + 1] := by
      rcases Nat.mod_two_eq_zero_or_one k with e | e
      · exact List.mem_cons.2 (.inl (by omega))
      · exact List.mem_cons.2 (.inr (List.mem_singleton.2 (by omega)))
    unfold selOf at hsel
    exact (List.find?_eq_none.1 hsel k hmem) (by simpa using h1)
  have hge : Moulin.P ≤ gateVal tc.attempts (signsOf tc (Vc δ T)) k := by
    by_contra hlt
    exact hgood (by rw [hgate k (by rw [hK]; omega), if_pos (by omega)])
  have hbit := top_bit hge
  have hE : signsOf tc (Vc δ T) (nK k) = 1 := by
    have := hbit
    simp only [bitAt, isOne, decide_eq_true_eq] at this
    convert this using 2
    unfold nK; omega
  obtain ⟨he, hs, -⟩ := (Prog.placed Gc tc tcPack (sizes Gc tc tcPack)).1 (nK k) (nK_lt hk)
  have hd := delta_true T17 (by omega) S he hs
  rw [show Vc δ T = values tc (pointsOf tc (oT bareCopy T δ)) from rfl] at hE ⊢
  rw [signsOf, signAt, hd] at hE
  unfold sgn
  exact hE
end MoulinMajority.Packed.Ablation.Game.Cover.Rare
