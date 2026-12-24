import HelpedWhiteout.Witness.ThresholdWin
import HelpedWhiteout.Witness.ThresholdRare
import HelpedWhiteout.Witness.ThresholdSigner
import HelpedWhiteout.Proof.RowsFit
import HelpedWhiteout.Proof.NumbersFigures
/-! # With T corrupt parties the game is lost, and the bounds stay small -/
noncomputable section
namespace HelpedWhiteout.Wit
open Common Common.Hop Classical Finset Function
set_option exponentiation.threshold 600

theorem calls_sign (pk s) : Law.Calls (fun _ => true) (sign pk s) 4 :=
  ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩
attribute [local irreducible] forger size
theorem calls {G : Setting} (c : Move G → Bool) (k : ℕ) {n : ℕ} (h : ∀ y, (c (.ask (.h y))).toNat ≤ k) (l : k * 4 ≤ n) (i) :
    Law.Calls c (forger G i) n := by
  rcases Classical.em (size (rebuilt i.share) ≤ 858) with e | e
  · rw [forger_eq e]; exact Law.calls_mono (calls_via (calls_sign _ _) fun y => calls_call _ ((h y).trans_eq (mul_one k).symm)) l
  · rw [forger, if_neg e]; trivial
theorem sends (G : Setting) : Sends Move.isAsk (forger G) 0 := by
  intro i; exact calls (fun x => !x.isAsk) 0 (fun _ => by simp [Move.isAsk]) le_rfl i
theorem lattice_small {x y : ℝ} (hx : |x| ≤ 1 / 2 ^ 256) (y0 : 0 ≤ y) (hy : y ≤ 1 / 2 ^ 256) :
    Nonces.terms (1 / 2 ^ 220) 8.9 6 0 x y ≤ 1 / 2 ^ 254 := by
  have r1 : Flurry.rounding 0 ≤ 1.000001 := Rows.exp_small (by positivity) (by norm_num)
  have r0 : 0 ≤ Flurry.rounding 0 := (Real.exp_pos _).le
  have s0 : 0 ≤ Flurry.splitting 8.9 6 := (Real.exp_pos _).le
  have s1 := Rows.splitting_le
  have a := (le_abs_self x).trans hx
  simp only [Nonces.terms, Nat.cast_zero, zero_div, Real.exp_zero, zero_mul, zero_add, one_mul]
  calc _ ≤ Flurry.rounding 0 * Flurry.splitting 8.9 6 * (1 / 2 ^ 256 + 1.000001 * (1 / 2 ^ 256)) := by gcongr
    _ ≤ 1.000001 * 1.6094 * (1 / 2 ^ 256 + 1.000001 * (1 / 2 ^ 256)) := by gcongr
    _ ≤ _ := by norm_num
theorem needsThreshold : NeedsThreshold := by
  refine ⟨fun G eS η a1 a2 => ⟨fun ⟨⟨⟨a, b, c⟩, d, e, f⟩, g⟩ => ⟨⟨a, b⟩, c, d, e, f, g⟩,
    fun ⟨⟨a, b⟩, c, d, e, f, g⟩ => ⟨⟨⟨a, b, c⟩, d, e, f⟩, g⟩⟩, fun f most pick => ?_⟩
  intro G 𝒜 n Q
  obtain ⟨⟨⟨-, -, hN⟩, d, k, p⟩, g⟩ := Rows.rowsFit.1 3 2 1 3 most {2} pick (by decide) (by decide) (by decide) (by decide) (by decide)
  have hp : G.p = 2 ^ 18 - 5 := rfl
  have hC : G.C.Nonempty := ⟨(1 : Fin 3), (by decide : (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)))⟩
  have x := mlwe_small (G := G) hN hC (by rw [hp]; norm_num) 8.9 6
  have y := stmsis_small (G := G) hN hC (by rw [hp]; norm_num)
  have l := lattice_small x (Env.pr_nonneg ..) y
  have tw : twinTerm 𝒜 = 0 := if_neg (lt_irrefl 1)
  have hQ : hashes G 4 0 1 = 33 := rfl
  have hn : n = 0 := rfl
  refine ⟨⟨hN, d, k, p, g⟩, sends G, calls _ 1 (fun _ => le_rfl) le_rfl, hQ, hn,
    wins hN (by decide : 0 < 2) (by decide : 2 ≤ #({1, 2} : Finset (Fin 3))) (by rw [hp]; norm_num) rfl, ?_, ?_⟩
  · rw [tw, hn, show Q = 33 from congrArg Nat.cast hQ, Sessions.lattice]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl l) (by positivity))).trans_lt (by norm_num)
  · rw [tw]
    linarith
end HelpedWhiteout.Wit
