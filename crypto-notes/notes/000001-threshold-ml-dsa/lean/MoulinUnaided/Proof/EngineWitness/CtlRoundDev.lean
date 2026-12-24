import MoulinUnaided.Proof.EngineWitness.CtlQuad
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Ctl.Round
open Classical Finset

def off : O := (Γ / 2 - 2 ^ 42) • comb
def rem : O := ((2 ^ 43 : ℤ) : O)
def Sign (γ : O) : Prop := ∀ n, co γ n = 0 ∨ co γ n = 1 ∧ 128 ∣ n ∧ n < 16384

theorem sign_gamma {c : Coin3} (hc : c.2 = fun _ => false) : Sign (challenge c) := by
  intro n
  have h1 := natAbs_co_gamma c n
  have h0 : 0 ≤ co (challenge c) n := by
    rw [co_gamma, hc]
    exact sum_nonneg fun i _ => by split_ifs <;> simp_all
  split_ifs at h1 with hn
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hn
    exact .inr ⟨by omega, ⟨(c.1 (i.castLE (by omega))).val, rfl⟩, gammaPlace_lt c i⟩
  · exact .inl (Int.natAbs_eq_zero.1 h1)
theorem size_sign {γ : O} (h : Sign γ) : size γ ≤ 1 := size_le_iff.2 fun n => by
  rcases h n with e | ⟨e, -⟩ <;> simp [e]
theorem co_mul_int (x : O) (a : ℤ) (n : ℕ) : co (x * (a : O)) n = a * co x n := by
  rw [mul_comm, ← zsmul_eq_mul, co_smul]
theorem size_move {γ : O} (h : Sign γ) : 2 * (size (off + γ * rem - Γ • γ) : ℤ) ≤ Γ - 2 ^ 43 := by
  have key : ∀ n, 2 * ((co (off + γ * rem - Γ • γ) n).natAbs : ℤ) ≤ Γ - 2 ^ 43 := by
    intro n
    rw [co_sub, co_add, off, co_smul, co_comb, rem, co_mul_int, co_smul]
    rcases h n with e | ⟨e, hn⟩ <;> rw [e]
    · split_ifs <;> norm_num
    · rw [if_pos hn]; norm_num
  obtain ⟨n, -, hn⟩ := exists_size (off + γ * rem - Γ • γ)
  rw [hn]; exact key n
theorem size_rem : size rem ≤ 2 ^ 43 := size_le_iff.2 fun n => by
  rw [rem, co_intCast]; split_ifs <;> simp
end MoulinUnaided.Engine.Witness.Ctl.Round
