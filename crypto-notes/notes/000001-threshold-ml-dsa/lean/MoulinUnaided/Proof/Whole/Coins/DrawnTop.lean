import Common.Hops.Proof.Eval
import Common.Hops.Proof.ToolsHold
import Common.Hops.Statement.ShortStream
import Moulin.Proof.Chain.TopJoin
import MoulinUnaided.Proof.Signer.G.TopNum
import MoulinUnaided.Proof.Whole.Coins.ApartNum
import MoulinUnaided.Proof.Whole.Coins.ApartTop
import MoulinUnaided.Whole.Coins.Setting
open Common.ExpandA Common.Hop
noncomputable section
namespace MoulinUnaided.Whole.Draws
open Classical Shared.Games Common Shared.Gauss
set_option exponentiation.threshold 6000
variable {I Q α : Type} {R : Q → Type}

def joined (n d h : ℕ) : ℕ → ℕ → ℝ → ℝ := fun k j μ => (joint n d h).collide (max k 1) j μ
theorem hidden_eq (n d h : ℕ) :
    plusShort ((joint n d h).under (max · 1) 0) = plusShort (Box.mixed n d h (joined n d h)) := by
  funext j x
  simp only [plusShort, Gains.under, joint, Gains.quantum, max_self, mul_zero, add_zero]
theorem joined_le {n d h j : ℕ} (t : Tabled n d h) (hj : j ≤ 2 ^ 120) :
    0 ≤ joined n d h 2 j (1 / 2 ^ 512) ∧ 1.002 * joined n d h 2 j (1 / 2 ^ 512) ≤ 1 / 2 ^ 111 := by
  obtain ⟨hq, hd, hh⟩ := t
  have p : (2 : ℝ) ^ 512 = 2 ^ 256 * 2 ^ 256 := by rw [← pow_add]
  have hq : (n : ℝ) ≤ 2 ^ 180 := by exact_mod_cast hq
  have hd : (d : ℝ) ≤ 2 ^ 32 := by exact_mod_cast hd
  have hh : (h : ℝ) ≤ 2 ^ 180 := by exact_mod_cast hh
  have hj : (j : ℝ) ≤ 2 ^ 120 := by exact_mod_cast hj
  have two : joined n d h 2 j (1 / 2 ^ 512) = Quantum.apart (3 * n) (3 * d) (j + 2 * h) (1 / 2 ^ 512) := by
    simp only [joined, joint]; norm_num
  rw [two]
  refine ⟨Walk.apart_nonneg .., ?_⟩
  have := Quantum.apart_counts (γ := 1 / 2 ^ 512) (A := 9.5 / 2 ^ 60) (B := 1 / 2 ^ 74) (S := 11 / 2 ^ 67)
    (c := 3 * n) (δ := 3 * d) (n := j + 2 * h) (c' := 3 * 2 ^ 180) (δ' := 3 * 2 ^ 32) (n' := 2 ^ 120 + 2 * 2 ^ 180)
    (by positivity) (by positivity) (by positivity) (by positivity) (by gcongr) (by gcongr) (by gcongr)
    (by positivity) (by positivity) (by positivity) (by rw [p]; norm_num) (by rw [p]; norm_num) (by norm_num)
  exact (mul_le_mul_of_nonneg_left this (by norm_num)).trans (by norm_num)
theorem apart_budget {B : Type} [Fintype B] [Nonempty B] (K : ℕ) (o : Q → Bool) (N : ℕ) :
    (apartG I α B R K).Budget (marked o) (onBelow (!o ·)) (fun _ m => m) N N := by
  refine ⟨fun _ => le_rfl, fun x s m hx => ?_, fun _ _ _ => trivial⟩
  rcases x with x | x
  · have e : o x = false := by simpa [marked] using hx
    refine Law.spends_map.2 ⟨?_, fun r => ?_⟩
    · show (!o x).toNat ≤ m + 1
      rw [e]; exact Nat.le_add_left 1 m
    · show m ≤ m + 1 - (!o x).toNat
      rw [e]; exact (Nat.add_sub_cancel m 1).ge
  · exact absurd rfl hx
theorem Setting.behind_meets (pass : Passing) {Γ : Game I R α} (S : Setting Γ) {o : Q → Bool} {F : S.Machine} {n d h M : ℕ}
    (caps : F.Caps (marked o) 1 n d h) (sends : Sends (marked o) F.shadow M) :
    ((joint n d h).under (max · 1) 0).Bounds o (S.behind F) ∧ Sends o (S.behind F) M := by
  obtain ⟨-, ⟨ans, r⟩, s0, -⟩ := pass S.ι S.L I Q α S.B R S.K o
  have p := tools.passes _ _ _ _ _ _ _ _ (apartG I α S.B R S.K) (marked o) o _ (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1
  have w := (tools.owns _ _ _ _ _ _ _ _ (apartG I α S.B R S.K) _ _ F.shadow M sends).1 _ _ (Moulin.Proof.Chain.steps_below s0)
  rw [zero_mul] at w
  exact ⟨p.1 ⟨()⟩ F.shadow _ 0 w (joint_bounds _ _ _ _ _ _ _ _ _ caps),
    p.2.1 F.shadow M ((tools.owns _ _ _ _ _ _ _ _ (apartG I α S.B R S.K) _ _ F.shadow M sends).2.1 _ _ (apart_budget S.K o M))⟩
end MoulinUnaided.Whole.Draws
