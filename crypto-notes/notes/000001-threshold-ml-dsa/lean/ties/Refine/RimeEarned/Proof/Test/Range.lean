import Refine.RimeEarned.Proof.Test.Words
import Refine.RimeEarned.Proof.Rows
/-! # The range test -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open ControlFlow Basics Signed Fx Rust.Scalar
namespace Exact
omit [rime_earned.Ext] in section
theorem variances : ∀ ρ ∈ rows, (1 ≤ ρ.X1 ∧ ρ.X1 < 2 ^ 26) ∧ 1 ≤ ρ.X2 ∧ ρ.X2 < 2 ^ 26 := by decide +kernel
theorem root_le {R : ℕ} (h : R < 2 ^ 26) : (400 * R - 1).sqrt + 1 ≤ 2 ^ 18 := Nat.sqrt_lt'.2 (by omega)
theorem reach_le (hρ : ρ.Sizes) {R : ℕ} (h : R < 2 ^ 26) : ρ.reach R ≤ 2 ^ 18 * ρ.den ∧ ρ.reach R ≤ 2 ^ 37 := by
  have := hρ.den
  have : ρ.reach R ≤ ρ.den * 2 ^ 18 := Nat.mul_le_mul_left _ (root_le h)
  omega
/-- An or is negative if one of its words is. -/
theorem or_neg (a b : I64) : (a ||| b).val < 0 ↔ a.val < 0 ∨ b.val < 0 := by
  show (a.bv ||| b.bv).toInt < 0 ↔ a.bv.toInt < 0 ∨ b.bv.toInt < 0
  have s (v : BitVec 64) : v.toInt < 0 ↔ v.msb = true := by rw [BitVec.msb_eq_toInt, decide_eq_true_iff]
  rw [s, s, s, BitVec.msb_or, Bool.or_eq_true]
end
theorem reach_spec (h : IsRow x ρ) (r : U64) (hr : 1 ≤ r.val ∧ r.val < 2 ^ 26) : test.reach x r ⦃ b => b.val = ρ.reach r.val ⦄ := by
  have := reach_le h.sizes hr.2
  have := root_le hr.2
  unfold test.reach
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  have e2 : (⟨BitVec.ofNat 64 (Nat.sqrt i1.val)⟩ : U64).val = (400 * r.val - 1).sqrt := by
    show (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, e1, ei, Nat.mod_eq_of_lt (by omega)]
  simp only [core.num.U64.isqrt, bind_tc_ok]
  generalize (⟨BitVec.ofNat 64 (Nat.sqrt i1.val)⟩ : U64) = i2 at e2 ⊢
  step as ⟨i3, e3⟩
  refine spec_bind (den_spec h) fun den hd => ?_
  have e : i3.val * den.val = ρ.reach r.val := by rw [e3, e2, hd, Nat.mul_comm]; rfl
  step as ⟨i5, e5⟩
  rw [UScalar.hcast_val_eq, e5, e]; exact b64 (by rw [abs_lt]; omega)
theorem beyond_spec (v : Slice Long) {n X} (hX : Holds n v.val X) (hb : Within (256 * n) (2 ^ 61) X) (b : I64) (h : |b.val| ≤ 2 ^ 61) :
    test.beyond v b ⦃ r => r.val < 0 ↔ ¬ ∀ p < 256 * n, |X p| ≤ b.val ⦄ := by
  unfold test.beyond test.beyond_loop0
  have la : v.len.val = n := by simpa using hX.1
  refine index_loop _ (fun k (s : I64) => s.val < 0 ↔ ¬ ∀ p < 256 * k, |X p| ≤ b.val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro l it it' s hl e hs
    rw [la] at hl
    simp only [test.beyond_loop0.body, e, bind_tc_ok, test.beyond_loop0_loop0]
    refine spec_bind (Pₘ := fun s : I64 => s.val < 0 ↔ ¬ ∀ p < 256 * (l.val + 1), |X p| ≤ b.val) ?_ fun s' h' => (spec_ok _).2 ⟨_, rfl, h'⟩
    refine index_loop _ (fun k (s : I64) => s.val < 0 ↔ ¬ ∀ p < 256 * l.val + k, |X p| ≤ b.val) _ _ _ _ (by simp) hs ?_ ?_
    · rintro j it it' s hj e hs
      have hj : j.val < 256 := hj
      simp only [test.beyond_loop0_loop0.body, e, bind_tc_ok, lift]
      refine spec_bind (slice_read v l (by rw [hX.1]; omega)) fun a1 e1 => spec_bind (array_index a1 j hj) fun u eu => ?_
      refine spec_bind (slice_read v l (by rw [hX.1]; omega)) fun a2 e2 => spec_bind (array_index a2 j hj) fun w ew => ?_
      have eu : u.val = X (256 * l.val + j.val) := by rw [eu, e1, hX.at hl hj]
      have ew : w.val = X (256 * l.val + j.val) := by rw [ew, e2, hX.at hl hj]
      have := abs_le.1 (hb (256 * l.val + j.val) (by omega))
      rw [abs_le] at h
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [or_neg, or_neg, hs, sub64 _ _ (by rw [abs_lt]; omega), add64 _ _ (by rw [abs_lt]; omega), ← Nat.add_assoc,
        Nat.forall_lt_succ_right, not_and_or, abs_le, eu, ew]
      exact or_congr_right (by omega)
    · rintro it it' s e hs
      simp only [test.beyond_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hs⟩
  · rintro it it' s e hs
    simp only [test.beyond_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, la ▸ hs⟩
theorem in_range_val (h : IsRow x ρ) (v : Slice Long) {X} (hX : Holds (ρ.l + ρ.k) v.val X)
    (hb : Within (256 * (ρ.l + ρ.k)) (2 ^ 61) X) : test.in_range x v ⦃ r => r = true ↔ ρ.InRange X ⦄ := by
  obtain ⟨v1, v2⟩ := variances ρ h.1
  have r1 := reach_le h.sizes v1.2; have r2 := reach_le h.sizes v2.2
  unfold test.in_range
  refine spec_bind (l1_spec h) fun a ha => spec_bind (upTo_spec v hX _ (by omega)) fun one h1 => ?_
  refine spec_bind (l1_spec h) fun a' ha' => spec_bind (from_spec v hX _ (by omega)) fun two h2 => ?_
  rw [ha] at h1
  rw [ha', Nat.add_sub_cancel_left] at h2
  refine spec_bind (reach_spec h _ (h.x1 ▸ v1)) fun b1 e1 => ?_
  rw [h.x1] at e1
  refine spec_bind (beyond_spec one h1 (fun p hp => hb p (by omega)) b1 (by rw [abs_le]; omega)) fun i3 e3 => ?_
  refine spec_bind (reach_spec h _ (h.x2 ▸ v2)) fun b2 e2 => ?_
  rw [h.x2] at e2
  refine spec_bind (beyond_spec two h2 (fun p hp => hb _ (by omega)) b2 (by rw [abs_le]; omega)) fun i5 e5 => ?_
  simp only [lift, bind_tc_ok]
  step as ⟨i7, g⟩
  replace g := g.trans (shr_sign _ (k := 63) rfl)
  step as ⟨i8, g8⟩
  have : i8 = 0#i64 ↔ ¬ (i3 ||| i5).val < 0 := by
    rw [IScalar.eq_equiv, g8, g]; split <;> simp [*]
  rw [decide_eq_true_iff, this, or_neg, e3, e5, e1, e2, not_or, not_not, not_not]; rfl
end Exact
end Refine.RimeEarned
