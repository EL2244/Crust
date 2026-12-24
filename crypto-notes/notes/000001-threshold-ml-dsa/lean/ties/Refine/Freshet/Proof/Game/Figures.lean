import Refine.Freshet.Proof.Game.Top
import Refine.Freshet.Proof.Game.Rows
import Refine.Freshet.Witness.Calls
/-! # The bound in figures -/
set_option exponentiation.threshold 2000
noncomputable section
namespace Refine.Freshet.Code
open Common _root_.Freshet Finset Spec
open ShortLived (Signer Widths toKey toSis keyFactor endFactor)

theorem short_le {S : Signer} {W : Widths} (hc : S.cap ≤ 1024) (hk : keyFactor S W (1 / 2 ^ 77) ≤ 1.004)
    (he : endFactor S W (1 / 2 ^ 77) ≤ 1.004) {n : ℕ} (hq : n ≤ 2 ^ 129) (B : ShortLived.Adversary S) {εM εS : ℝ} (hM0 : 0 ≤ εM)
    (hS0 : 0 ≤ εS) (hM : World.rom.mlwe65 (toKey W B) ≤ εM) (hS : World.rom.stmsis65 (toSis W B) ≤ εS) :
    Core.shortBound S W (1 / 2 ^ 77) (16 / 2 ^ 1000) n B ≤ 1 / 2 ^ 800 + 1.004 * (εM + εS) := by
  have hq' : (n : ℝ) ≤ 2 ^ 129 := by exact_mod_cast hq
  have hc' : (S.cap : ℝ) ≤ 1024 := by exact_mod_cast hc
  have k0 : 0 ≤ keyFactor S W (1 / 2 ^ 77) := by unfold keyFactor; positivity
  have e0 : 0 ≤ endFactor S W (1 / 2 ^ 77) := mul_nonneg k0 (Real.exp_pos _).le
  have h1 : (S.cap : ℝ) * (n + 9 * S.cap + 12) * (16 / 2 ^ 1000) ≤ 1 / 2 ^ 800 :=
    calc _ ≤ (1024 : ℝ) * (2 ^ 129 + 9 * 1024 + 12) * (16 / 2 ^ 1000) := by gcongr
      _ ≤ _ := by norm_num
  have h2 := (mul_le_mul_of_nonneg_left hM k0).trans (mul_le_mul_of_nonneg_right hk hM0)
  have h3 := (mul_le_mul_of_nonneg_left hS e0).trans (mul_le_mul_of_nonneg_right he hS0)
  unfold Core.shortBound
  linarith
theorem small_le {S : Signer} (hc : S.cap ≤ 1024) {n : ℕ} (hq : n ≤ 2 ^ 129) : Core.small S n ≤ 1 / 2 ^ 239 := by
  have hq' : (n : ℝ) ≤ 2 ^ 129 := by exact_mod_cast hq
  have hc' : (S.cap : ℝ) ≤ 1024 := by exact_mod_cast hc
  unfold Core.small
  calc _ ≤ (16 * (1024 : ℝ) * (2 ^ 129 + 9 * 1024 + 16) + (2 ^ 129 + 9 * 1024 + 16) ^ 2 / 2 ^ 128) / 2 ^ 384 := by gcongr
    _ ≤ _ := by norm_num
theorem lock_le [Lock] (Y : Setting) {Q : ℕ} (h : Q ≤ 2 ^ 200) : Views.lockLoss Y.St Q ≤ Q / 2 ^ 205 := by
  have hQ : (Q : ℝ) ≤ 2 ^ 200 := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have h2 : (Q : ℝ) ^ 2 ≤ Q * 2 ^ 200 := by rw [sq]; gcongr
  have e : (Fintype.card Y.St.F : ℝ) = 8380417 ^ 9 := by
    rw [show Fintype.card Y.St.F = q ^ 9 from fieldExists.2]; norm_num [Common.q]
  unfold Views.lockLoss
  rw [e]
  calc _ ≤ 2 * (Q : ℝ) / 8380417 ^ 9 + Q * 2 ^ 200 / (8380417 ^ 9) ^ 2 + Q / 2 ^ 255 + Q * 2 ^ 200 / 2 ^ 512 := by gcongr
    _ = Q * (2 / 8380417 ^ 9 + 2 ^ 200 / (8380417 ^ 9) ^ 2 + 1 / 2 ^ 255 + 2 ^ 200 / 2 ^ 512) := by ring
    _ ≤ Q * (1 / 2 ^ 205) := by gcongr; norm_num
    _ = Q / 2 ^ 205 := by ring

theorem secureAtRows : SecureAtRows := by
  intro _ Y C A k qH qG qA hw ok hk hc hn w mem span hs hS o₀ εM εS B hM0 hS0 hB
  obtain ⟨cap, fit, near, hb⟩ := hS ▸ row_at mem hs
  obtain ⟨-, q1, q2, -⟩ := Rows.rowsFit_core w mem
  have hL : w.L ≤ 1024 := (by decide : ∀ w ∈ Rows.rows, w.L ≤ 1024) w mem
  have hcap : Y.S.cap ≤ 1024 := by omega
  have hf := ShortLived.Rows.factors Y.S w.widths (by omega) (hS ▸ q1) (hS ▸ q2)
  have e0 : 0 ≤ Rows.imageE ∧ Rows.imageE ≤ 1 / 2 ^ 76 := by unfold Rows.imageE; constructor <;> norm_num
  have n128 := ok.1.2
  have hU : Y.count ≤ 16 := by
    have := ok.2.2.2.2
    unfold keyCount at this
    split_ifs at this with c
    unfold Setting.count
    exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))
  unfold callsAll at hn
  have hq : callsH Y k qH qA + 4 * qA ≤ 2 ^ 129 := by nlinarith [Nat.zero_le (Y.s.n * qA)]
  have hG : Views.gCalls Y.St (callsG Y qG qA) qA ≤ 2 ^ 200 := by
    have : Y.s.n * Y.count ≤ 128 * 16 := Nat.mul_le_mul n128 hU
    have : (2 * Y.s.n + 8) * qA ≤ (2 * Y.s.n + 16) * qA := Nat.mul_le_mul_right _ (by omega)
    show callsG Y qG qA + (2 * Y.s.n + 8) * qA + Y.s.n * Y.count ≤ _
    omega
  refine (secure Y C A k qH qG qA hw ok hk hc w.widths _ _ _ _ o₀ fit e0.1 near (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hs' := small_le hcap hq
  have hl := lock_le Y hG
  set b : ℝ := 1 / 2 ^ 800 + 1.004 * (εM + εS) with hbdef
  have b0 : 0 ≤ b := by positivity
  have hc' : (Y.S.cap : ℝ) ≤ 1024 := by exact_mod_cast hcap
  have hU' : (Y.count : ℝ) ≤ 16 := by exact_mod_cast hU
  have main : ∑ κ ∈ range Y.count, (Core.shortBound Y.S w.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) (callsH Y k qH qA + 4 * qA)
        (Core.embed o₀ (Views.toCore κ (toModel C.base A))) +
      ∑ j ∈ range Y.S.cap, ((1 + Rows.imageE) * Core.shortBound Y.S w.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) (callsH Y k qH qA + 4 * qA)
        (Core.embedAt o₀ j (Views.toCore κ (toModel C.base A))) + 1 / 2 ^ 200) +
      (Y.S.cap + 1) * (Core.overBudget Y.S + Core.small Y.S (callsH Y k qH qA + 4 * qA))) ≤
      16 * (b + 1024 * ((1 + 1 / 2 ^ 76) * b + 1 / 2 ^ 200) + (1024 + 1) * (1 / 2 ^ 160 + 1 / 2 ^ 239)) := by
    refine (sum_le_card_nsmul _ _ (b + 1024 * ((1 + 1 / 2 ^ 76) * b + 1 / 2 ^ 200) + (1024 + 1) * (1 / 2 ^ 160 + 1 / 2 ^ 239))
      fun κ hκ => ?_).trans ?_
    · have hκ := mem_range.1 hκ
      refine add_le_add (add_le_add (short_le hcap hf.1 hf.2 hq _ hM0 hS0 (hB κ hκ none).1 (hB κ hκ none).2) ?_) ?_
      · refine (sum_le_card_nsmul _ _ ((1 + 1 / 2 ^ 76) * b + 1 / 2 ^ 200) fun j _ => ?_).trans ?_
        · have := short_le hcap hf.1 hf.2 hq _ hM0 hS0 (hB κ hκ (some j)).1 (hB κ hκ (some j)).2
          refine add_le_add ((mul_le_mul_of_nonneg_left this (by linarith)).trans ?_) le_rfl
          gcongr; exact e0.2
        · rw [card_range, nsmul_eq_mul]; gcongr
      · exact (mul_le_mul_of_nonneg_left (add_le_add hb hs') (by positivity)).trans (by gcongr)
    · rw [card_range, nsmul_eq_mul]; gcongr
  have hn' : ((callsH Y k qH qA + callsG Y qG qA + (2 * Y.s.n + 16) * qA : ℕ) : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hn
  have l1 : (Y.s.n : ℝ) / 2 ^ 256 ≤ 128 / 2 ^ 256 := by gcongr; exact_mod_cast n128
  have l2 : (((callsH Y k qH qA + callsG Y qG qA + (2 * Y.s.n + 16) * qA : ℕ) : ℝ) + 1) ^ 2 / 2 ^ 512 ≤ (2 ^ 128 + 1) ^ 2 / 2 ^ 512 := by
    gcongr
  have k1 : (16 : ℝ) * (1.004 + 1024 * ((1 + 1 / 2 ^ 76) * 1.004)) ≤ 1.005 * 1025 * 16 := by norm_num
  have k2 : (16 : ℝ) * (1 / 2 ^ 800 + 1024 * ((1 + 1 / 2 ^ 76) * (1 / 2 ^ 800) + 1 / 2 ^ 200) + (1024 + 1) * (1 / 2 ^ 160 + 1 / 2 ^ 239)) +
    128 / 2 ^ 256 + (2 ^ 128 + 1) ^ 2 / 2 ^ 512 ≤ 1 / 2 ^ 145 := by norm_num
  have k3 := mul_le_mul_of_nonneg_right k1 (add_nonneg hM0 hS0)
  unfold loss callsAll
  rw [hbdef] at main
  nlinarith

end Refine.Freshet.Code
