import Refine.MoulinMajorityFull.Proof.AuditBase
import Refine.MoulinMajorityFull.Proof.AuditMath
import Rust.MoulinMajorityFull.Funs.Audit
open Common Moulin
noncomputable section
namespace Refine.MoulinMajorityFull.Audit.Test
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Shared.Games Moulin.Proof Finset
open Moulin.Engine (nth)

theorem all_loop (body : Scan.Span → Result (ControlFlow Scan.Span Bool)) (P : ℕ → Prop) (a b : Usize) (hab : a.val ≤ b.val)
    (hs : ∀ (i : Usize) it it', a.val ≤ i.val → i.val < b.val → Scan.nextOf it = ok (some i, it') →
      body it ⦃ r => (P i.val ∧ r = cont it') ∨ (¬ P i.val ∧ r = done false) ⦄)
    (hd : ∀ it it', Scan.nextOf it = ok (none, it') → body it ⦃ r => r = done true ⦄) :
    loop body ⟨a, b⟩ ⦃ r => (r = true ↔ ∀ i, a.val ≤ i → i < b.val → P i) ⦄ := by
  refine loop.spec_decr_nat (fun x => b.val - x.start.val)
    (fun x => x.end = b ∧ a.val ≤ x.start.val ∧ x.start.val ≤ b.val ∧ ∀ i, a.val ≤ i → i < x.start.val → P i) _ _ _ ?_
    ⟨rfl, le_rfl, hab, fun i h1 h2 => absurd h2 (by dsimp only; omega)⟩
  rintro it ⟨h1, h2, h3, h4⟩
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
  rw [h1] at e1 e2
  split at e1
  · obtain ⟨rfl, e1⟩ := e1
    refine spec_mono (hs _ it it' h2 ‹_› e) ?_
    rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · refine ⟨⟨e2, by omega, by omega, fun i g1 g2 => ?_⟩, by omega⟩
      by_cases c : i = it.start.val
      · exact c ▸ p
      · exact h4 i g1 (by omega)
    · exact ⟨fun h => absurd h (by decide), fun h => absurd (h _ h2 ‹_›) p⟩
  · obtain ⟨rfl, -⟩ := e1
    refine spec_mono (hd it it' e) ?_
    rintro _ rfl
    exact ⟨fun _ i g1 g2 => h4 i g1 (by omega), fun _ => rfl⟩

theorem wide_spec {ty : UScalarTy} (x : UScalar ty) (h : x.val < 2 ^ 64) :
    Std.lift (UScalar.hcast .I128 x) ⦃ r => r.val = x.val ⦄ := by
  rw [Std.lift, spec_ok, UScalar.hcast_val_eq, show IScalarTy.I128.numBits = 128 from rfl]
  exact Int.bmod_eq_of_le (by omega) (by omega)
theorem joined (x : field.Fp) (y : field.Fq) (z : ℤ) (hx : IsP x z) (hy : IsQ y z) :
    audit.joined x y ⦃ r => r.val = (z : ZMod (Moulin.P * q)).valMinAbs ⦄ := by
  have hx1 : x.val < 16476570255361 := hx.1
  have hy1 : FqOk y := hy.1
  unfold audit.joined field.Fp.value field.Fq.value
  simp only [P_eq, field.Q, bind_tc_ok]
  step with wide_spec as ⟨i1, h1⟩
  step with wide_spec as ⟨i2, h2⟩
  step as ⟨w, hw⟩
  step with wide_spec as ⟨i4, h4⟩
  step with wide_spec as ⟨i6, h6⟩
  step as ⟨f, f1, f2⟩
  step as ⟨g, g1, g2⟩
  have g3 : g.val < 8380417 := g1
  step with wide_spec as ⟨i9, h9⟩
  have h1 : i1.val = 16476570255361 := h1
  have h2 : i2.val = 8380417 := h2
  have h6 : i6.val = 16476570255361 := h6
  have p : 0 ≤ i6.val * i9.val ∧ i6.val * i9.val ≤ 16476570255361 * 8380417 := by rw [h6, h9]; omega
  step as ⟨i10, h10⟩
  step as ⟨s, hs⟩
  step as ⟨i11, h11⟩
  have ea : x.val = (z : Fp).val := by rw [← hx.2]; exact (ZMod.val_cast_of_lt hx.1).symm
  have eb : g.val = ((z : Fq) - x.val).val := by
    rw [← hy.2, ← f2, show fqLaws.val y = fqOf y from rfl, ← g2]; exact (ZMod.val_cast_of_lt g1).symm
  have j := joined_eq z ea eb
  rw [show ((Moulin.P : ℕ) : ℤ) = 16476570255361 from rfl, show ((q : ℕ) : ℤ) = 8380417 from rfl] at j
  rw [h1, h2] at hw
  rw [hw, show Int.tdiv (16476570255361 * 8380417) 2 = 16476570255361 * 8380417 / 2 by decide] at h11
  rw [h10, h6, h4, h9] at hs
  rw [← j, ← hs, ← h11, ← hw]
  split
  · step as ⟨r, e⟩
    rw [e, if_pos (by scalar_tac)]
  · exact (spec_ok _).2 (if_neg (by scalar_tac)).symm

theorem small (left : I128) (count : Usize) (hl : |left.val| ≤ Moulin.P * q) (hc : count.val ≤ 2816 * 32 * 128) :
    audit.small left count ⦃ b => (b = true ↔ 500 * left.val ^ 2 ≤ 8027 * count.val * Moulin.P ^ 2) ⦄ := by
  have hl' : |left.val| ≤ 2 ^ 68 := hl.trans (by decide)
  unfold audit.small
  have a : (if left < 0#i128 then -. left else ok left : Result I128) ⦃ r => r.val = |left.val| ⦄ := by
    rw [abs_le] at hl'
    split
    · step as ⟨r, e⟩
      rw [e, abs_of_neg (by scalar_tac)]
    · exact (spec_ok _).2 (abs_of_nonneg (by scalar_tac)).symm
  step with a as ⟨l, hl1⟩
  simp only [P_eq, bind_tc_ok]
  step as ⟨s, hs⟩
  have n := abs_nonneg left.val
  have hs : (s.val : ℤ) = |left.val| := by
    rw [hs, IScalar.hcast_val_eq, hl1, show UScalarTy.U128.numBits = 128 from rfl]; omega
  step as ⟨i, hi⟩
  have hi : i.val = 2 ^ 59 := by rw [hi]; simp [U128.size, U128.numBits]
  rw [← small_iff _ _ hc, ← sq_abs, ← hs]
  split
  · have lt : s.val < 2 ^ 59 := by scalar_tac
    have : 500 * s.val * s.val ≤ 500 * 2 ^ 59 * 2 ^ 59 := by gcongr
    step as ⟨i1, h1⟩
    have : i1.val * s.val ≤ U128.max := by rw [h1]; scalar_tac
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    have h3 : i3.val = count.val := by rw [h3]; scalar_tac
    step as ⟨i4, h4⟩
    step as ⟨i6, h6⟩
    have h6 : i6.val = 16476570255361 := by rw [h6]; rfl
    step as ⟨i7, h7⟩
    step as ⟨i9, h9⟩
    have h9 : i9.val = 16476570255361 := by rw [h9]; rfl
    step as ⟨i10, h10⟩
    rw [decide_eq_true_iff, UScalar.le_equiv, h2, h1, h10, h7, h4, h3, h6, h9, and_iff_right (by exact_mod_cast lt),
      show ((Moulin.P : ℕ) : ℤ) = (16476570255361 : ℕ) from rfl]
    norm_cast
    rw [pow_two, pow_two, ← mul_assoc, ← mul_assoc]
  · refine (spec_ok _).2 ⟨fun h => absurd h (by decide), fun h => absurd (by exact_mod_cast h.1 : s.val < 2 ^ 59) (by scalar_tac)⟩
end Refine.MoulinMajorityFull.Audit.Test
