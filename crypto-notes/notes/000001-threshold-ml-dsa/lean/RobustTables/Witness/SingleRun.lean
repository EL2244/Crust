import RobustTables.Witness.SingleRule
import RobustTables.Witness.VerifiedRun

/-! # Signatures but for hints, under the rule with lists of one position

A list with no pick now skips one attempt alone, so the proved share of admitted challenges is enough. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly MoulinTables Finset Function Classical Firm Silent Rows
open MoulinCores (bits)
open scoped ENNReal
variable {p : Profile} {d : MoulinTables.Chains} {X : Firm p}
variable (h : Met p d X) (hf : p.f ≤ 8) {C C' : Finset p.Party} (fine : X.Fine C C' (bits 256)) {Z : X.Cheats} (hZ : EachWord Z (2 ^ 20) (2 ^ 20) (2 ^ 20))
  {Q : ℕ} (msg : Books p → Bytes) {n : ℕ} (hn : n ≤ 2 ^ 30) {ν : Shares → PMF Pair} {key : Key}
include h hf hZ hn in
/-- **The calls under the rule are counted** as under the written one. -/
theorem single_calls (C : Finset p.Party) (Q : ℕ) : (together C Z Q (single X msg) n).Calls (2 ^ 61) (2 ^ 61) (2 ^ 61) :=
  counts_in_numbers C Z Q _ n (by rw [h.ok.holders.1]; omega) hn hZ fun B b a e => ((single_meets h.laid msg).2.2 B b a e).2
include h hf fine hZ hn
/-- **All steps but about one in 36 are lists.** This fails with a chance of at most `2^-61`, under each key that passes its test. -/
theorem single_lists_of (hP : Progress) (cap : 36 * n ≤ Q) (ht : KeyTest key.2) :
    mean (ran C Z C' Q ν key (single X msg) n) (fun B => ind (¬ 35 * n ≤ 36 * B.lists.length + 315)) ≤ .ofReal (bits 61) := by
  have small := (card_le_card fine.sub).trans fine.card.le
  have slip := ((slip_numbers h.laid.field hf (2 ^ 61) (2 ^ 61)).1 (by norm_num)).2.1 le_rfl
  refine ran_rare (fun B => ¬ 35 * n ≤ 36 * B.lists.length + 315) fun H => ?_
  have unsound := (hP p X C C' Z Q _ H ν key _ n _ _ _ fine (single_calls h hf hZ msg hn C Q)).trans (ENNReal.ofReal_le_ofReal slip.le)
  rw [← mean_ind] at unsound
  have steady := ends_holds (P := Steady X Q n) (fun c => session_steady h.laid h.ok msg c Q n) C C' Z H ν ht
  generalize ends C Z C' Q H ν key (single X msg) n = law at unsound steady ⊢
  have : ∀ r ∈ law.support, ¬ 35 * n ≤ 36 * r.1.1.lists.length + 315 → ¬ Sound C (single X msg) H key r.1.1 r.1.2 r.2.1 r.2.2 := fun r hr bad sound => by
    have a := (steady r hr).many cap (enough_active h.ok small sound.blame)
    have b := (steady r hr).left
    have c := sound.events
    omega
  exact (mean_ind_mono _ this).trans unsound
/-- **The mean number of signatures but for hints grows with the number of steps,** with no premise on the share of admitted challenges. -/
theorem single_grow_of (hP : Progress) (hV : VerifiedOften) (hB : FewBlank) (hS : SkippedFew) (cap : 36 * n ≤ Q) (hQ : Q ≤ 2 ^ 65) (ht : KeyTest key.2) (hk : Usable key)
    (near : lowMiss key ≤ 0.03) {F : ℝ} (narrow : X.Capped ν F) (hF : F ^ p.N ≤ 1.001) {t r c : ℝ} (loss : wideLoss p ≤ t) (r0 : 0.0983 ≤ r)
    (hr : r ≤ 0.53 - 1.03 * t) (hc : 430 + 327 * t ≤ c) : ENNReal.ofReal ((r - 0.0983) * (35 / 36) * n - (c + 4)) ≤ mean (ranVerified C Z C' Q ν key (single X msg) n) (·.2) := by
  obtain ⟨sized, audited, one⟩ := single_meets h.laid msg
  have calls := single_calls h hf hZ msg hn C Q
  have all := ran_holds (P := fun B => B.lists.length ≤ n ∧ B.attempts.length ≤ 35) ⟨Nat.zero_le _, Nat.zero_le _⟩
    (fun c => (session_steady h.laid h.ok msg c Q n).mono fun B i => ⟨i.few, i.left⟩) C C' Z ν key
  have main := spent_gives h hf fine hQ hn calls (fun B b a e => (one B b a e).1) hP hV hk near narrow hF (by norm_num) sized audited
    (fun B hB => (all B hB).2.trans (by norm_num)) loss (by linarith) hr hc
  have t0 : 0 ≤ t := le_trans (by norm_num) ((wideLoss_mem p).1.trans loss)
  have r1 : 0 ≤ r := by linarith
  have c0 : 0 ≤ c := by linarith
  have rare := single_lists_of h hf fine hZ msg hn hP cap ht (ν := ν)
  have tidy := Rate.Join.tidy_ran Rate.tidies fine sized (Z := Z) (Q := Q) (ν := ν) (key := key) (n := n)
  have skip := hS p X C C' Z Q ν key _ n 35 1 _ h.ok sized
  have blank := hB p X C C' Z Q _ ν key _ n _ _ _ 35 1 fine calls hk.1 sized
  have top : challengeShare ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [← mean_ind, ENNReal.ofReal_one]; exact mean_le_one _ fun _ => ind_le_one _)
  have share : ((1 : ℕ) : ℝ) * (1 - challengeShare) ^ 16 ≤ 0.0983 := by
    have : (1 - challengeShare) ^ 16 ≤ (1 - 0.135 : ℝ) ^ 16 := pow_le_pow_left₀ (by linarith) (by linarith [MoulinTables.Witness.shares_ge.2]) _
    rw [Nat.cast_one, one_mul]
    exact this.trans (by norm_num)
  dsimp only at main blank
  set μ := ran C Z C' Q ν key (single X msg) n
  have s₁ : 35 * (n : ℝ≥0∞) ≤ 36 * meanCount μ (·.lists.length) + 315 + 35 * .ofReal 0.001 := by
    refine le_trans ?_ (add_le_add_right (mul_le_mul_right ((mul_le_mul_right rare _).trans (tiny hn)) 35) _)
    rw [meanCount, ← mean_mul, ← mean_add_const, ← mean_mul, ← mean_mul, ← mean_add]
    refine le_mean _ fun B _ => ?_
    by_cases g : 35 * n ≤ 36 * B.lists.length + 315
    · exact le_add_right (by exact_mod_cast g)
    · rw [ind_pos g, mul_one]; exact le_add_self
  have s₂ : meanCount μ (·.lists.length) ≤ meanCount μ (·.count Ending.spent) := mean_mono _ fun B hB => Nat.cast_le.2 (given_eq (tidy B hB)).2
  have s₃ : meanCount μ (·.count Ending.skipped) ≤ meanCount μ (·.count Ending.blank) := mean_mono _ fun B hB => Nat.cast_le.2 (by simpa using skip B hB)
  have s₄ : meanCount μ (·.lists.length) ≤ n := mean_le _ fun B hB => Nat.cast_le.2 (all B hB).1
  replace blank := blank.trans (add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal share) _) (ENNReal.ofReal_le_ofReal (cap_drift h.laid.field hf hn)))
  replace main := ((mul_le_mul_right s₂ _).trans main).trans (add_le_add_left (add_le_add_right (s₃.trans blank) _) _)
  generalize meanCount μ (·.lists.length) = L, mean (ranVerified C Z C' Q ν key (single X msg) n) (·.2) = V at *
  cases V with | top => exact le_top | coe V =>
  lift L to NNReal using ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) s₄
  have real {a b : ℝ≥0∞} (hb : b ≠ ⊤) (e : a ≤ b) := ENNReal.toReal_mono hb e
  replace s₁ := real (by finiteness) s₁
  replace main := real (by finiteness) main
  refine ENNReal.ofReal_le_of_le_toReal ?_
  simp (disch := first | finiteness | positivity) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal, ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast] at s₁ main ⊢
  linarith [mul_le_mul_of_nonneg_left (show 35 / 36 * (n : ℝ) - 8.76 ≤ L by linarith) (sub_nonneg.2 r0)]

end RobustTables.Witness
