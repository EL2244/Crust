import Refine.NilasRoot.Proof.Der
import NilasRoot.Proof.X509Time
/-! # The calendar: the two loops count off what the model counts off -/
namespace Refine.NilasRoot
open Aeneas Aeneas.Std Result ControlFlow Common Rust nilas nilas_root
open _root_.NilasRoot.X509 (countOff february monthDays monthDays_pos)

theorem countOff_step {span : ℕ → ℕ} {n c d : ℕ} (pos : 0 < span n) (h : c + span n ≤ d) :
    countOff span n (d - c) = countOff span (n + 1) (d - (c + span n)) := by
  rw [countOff, if_pos ⟨pos, by omega⟩, Nat.sub_sub]
theorem countOff_stop {span : ℕ → ℕ} {n c d : ℕ} (h : d < c + span n) (hc : c ≤ d) : countOff span n (d - c) = (n, d - c) := by
  rw [countOff, if_neg (by omega)]
theorem february_le (y : ℕ) : february y ≤ 29 := by unfold february; split_ifs <;> omega
theorem monthDays_le (y m : ℕ) : monthDays y m ≤ 31 := by
  have := february_le y
  unfold monthDays; split_ifs <;> omega

@[step] theorem leap_spec (y : U64) : x509.leap y ⦃ b => (b = true ↔ 4 ∣ y.val ∧ (100 ∣ y.val → 400 ∣ y.val)) ⦄ := by
  unfold x509.leap
  simp only [core.num.U64.is_multiple_of, UScalar.is_multiple_of, bind_tc_ok]
  split_ifs <;> simp_all [WP.spec_ok] <;> omega
@[step] theorem days_of_year_spec (y : U64) : x509.days_of_year y ⦃ r => r.val = 337 + february y.val ⦄ := by
  unfold x509.days_of_year february
  step as ⟨b, hb⟩
  simp only [← hb]
  split <;> exact (WP.spec_ok _).2 rfl
@[step] theorem days_of_month_spec (y m : U64) : x509.days_of_month y m ⦃ r => r.val = monthDays y.val m.val ⦄ := by
  unfold x509.days_of_month monthDays february
  simp only [UScalar.eq_equiv, UScalar.ofNatCore_val_eq, List.mem_cons, List.not_mem_nil, or_false]
  split
  · step as ⟨b, hb⟩
    split <;> simp_all [WP.spec_ok]
  · split_ifs <;> simp_all [WP.spec_ok]

theorem date_loop0_spec (d : U64) (h : d.val ≤ 2932896) : x509.date_loop0 d 0#u64 1970#u64 ⦃ r =>
    r.1.val ≤ d.val ∧ (r.2.val, d.val - r.1.val) = countOff (337 + february ·) 1970 d.val ⦄ := by
  unfold x509.date_loop0
  apply loop.spec_decr_nat (fun x => d.val - x.1.val) (fun x => x.1.val ≤ d.val ∧ x.2.val ≤ 1970 + x.1.val ∧
    countOff (337 + february ·) x.2.val (d.val - x.1.val) = countOff (337 + february ·) 1970 d.val)
  · rintro ⟨c, y⟩ ⟨a, b, e⟩
    have := february_le y.val
    dsimp only at *
    unfold x509.date_loop0.body
    step*
    · refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [← e, countOff_step (n := y.val) (by omega) (by scalar_tac), year1_post, counted1_post, i2_post]
    · exact ⟨a, by rw [← e, countOff_stop (span := (337 + february ·)) (by scalar_tac) a]⟩
  · simp
theorem date_loop1_spec (d c₀ y : U64) (h : d.val ≤ 2932896) (h₀ : c₀.val ≤ d.val) : x509.date_loop1 d c₀ y 1#u64 ⦃ r =>
    r.1.val ≤ d.val ∧ (r.2.val, d.val - r.1.val) = countOff (monthDays y.val) 1 (d.val - c₀.val) ⦄ := by
  unfold x509.date_loop1
  apply loop.spec_decr_nat (fun x => d.val - x.1.val) (fun x => x.1.val ≤ d.val ∧ x.2.val ≤ 1 + x.1.val ∧
    countOff (monthDays y.val) x.2.val (d.val - x.1.val) = countOff (monthDays y.val) 1 (d.val - c₀.val))
  · rintro ⟨c, m⟩ ⟨a, b, e⟩
    have := monthDays_le y.val m.val
    have pos := monthDays_pos y.val m.val
    dsimp only at *
    unfold x509.date_loop1.body
    step*
    · refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [← e, countOff_step pos (by scalar_tac), month1_post, counted1_post, i2_post]
    · exact ⟨a, by rw [← e, countOff_stop (by scalar_tac) a]⟩
  · simp [h₀]
@[step] theorem date_spec (d : U64) (h : d.val ≤ 2932896) :
    x509.date d ⦃ r => (r.1.val, r.2.1.val, r.2.2.val) = _root_.NilasRoot.X509.date d.val ⦄ := by
  unfold x509.date
  step with date_loop0_spec as ⟨c, y, a, e⟩
  step with date_loop1_spec as ⟨c', m, a', e'⟩
  step*
  simp only [_root_.NilasRoot.X509.date, ← e, ← e', i1_post, i_post]

end Refine.NilasRoot
