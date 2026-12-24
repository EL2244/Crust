import Refine.GlazeSamples.Statement.Score
import Refine.GlazeJoined.Proof.Prove.Short
import Refine.GlazeJoined.Proof.Relation.Rows
/-! # The mask y -/
noncomputable section
namespace Refine.GlazeSamples.Score.Sig
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (Flow Runs rounded roundedUp)
open Glaze.Argument (many)
open GlazeJoined (sizes)
open GlazeJoined.Rel (fits valueOf redraw read_part fold_kept valueOf_le runs_map)
open Rust.Scalar
attribute [local irreducible] Glaze.Runs

open GlazeJoined.Prover (signed_loop signed32 signed128 rounded_range rounded_abs shl128 series series_zero series_succ power_eq add128 sub128 add64 sub64 mul64 cast64 cast128 bmod_id bmod_id' and_low' or_zero or_neg not_sign bnd64 larger_spec)
attribute [local irreducible] rounded Mldsa.read

def root0 : ℕ := Nat.sqrt ((sigma ^ 2 - 256).toNat * 2 ^ 192)
theorem root0_le : root0 ≤ 3427648 * 2 ^ 96 := by rw [root0, ← Nat.lt_succ_iff, Nat.sqrt_lt']; simp [sigma]
theorem maskEntry_eq (f : Flow) (i : ℕ) : maskEntry f i =
    Glaze.Normal.standard f i >>= fun p => Glaze.Normal.round (rounded (root0 * p.1) 112) f p.2 := rfl
theorem root0_eq (x : ℕ) (h : x = (sigma ^ 2 - 256).toNat * 2 ^ 64) : Nat.sqrt (x * 2 ^ 128 + 0) = root0 := by
  rw [h, root0, add_zero, mul_assoc, ← pow_add]
attribute [local irreducible] root0 Glaze.Normal.round Glaze.Normal.standard maskEntry
theorem maskEntry_le {f i p} (h : maskEntry f i = some p) : |p.1| ≤ 2 ^ 26 := by
  rw [maskEntry_eq] at h
  obtain ⟨⟨x, j⟩, e1, e2⟩ := Option.bind_eq_some_iff.1 h
  have b := abs_le.1 (Glaze.standard_lt e1).1
  have r := abs_le.1 (Glaze.round_le e2).1
  have q := root0_le
  generalize root0 = s at q r
  have c := abs_le.1 (rounded_abs (x := s * x) (B := 3427648 * 15 * 2 ^ 64) (s := 112) (by omega) (by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul (show (s : ℤ) ≤ 3427648 * 2 ^ 96 by omega) (abs_le.2 b) (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  generalize rounded _ _ = u at c r
  rw [roundedUp] at r
  rw [abs_le]; omega
theorem mask_runs (t : glaze_joined.form.Test) (σ : t.sigma.val = 3427648) {f i} (d) (g : Gives d f i) (r) (hr : Glaze.Normal.IsRounder r) (y : Slice I64) :
    Runs (glaze_joined.short.mask t d r y) (Glaze.Argument.many y.length (maskEntry f) i) fun x p => ints x.2.val = p.1 ∧ Gives x.1 f p.2 := by
  unfold glaze_joined.short.mask
  simp only [lift, bind_tc_ok]
  refine Runs.step ?_
  step as ⟨a, ea⟩
  refine Runs.step ?_
  step as ⟨b, eb⟩
  refine Runs.step ?_
  step as ⟨c, ec⟩
  have vb : (IScalar.hcast .U128 b).val = (sigma ^ 2 - 256).toNat := by
    rw [IScalar.hcast_val_eq, eb, ea, σ]; simp [sigma]
  have vc : c.val = (sigma ^ 2 - 256).toNat * 2 ^ 64 := by rw [ec, vb]; simp [sigma, U128.size, U128.numBits, Nat.shiftLeft_eq]
  refine Runs.step ?_
  step as ⟨s, es⟩
  have vs : s.val = root0 := es.trans (root0_eq _ vc)
  have q : s.val ≤ 3427648 * 2 ^ 96 := vs ▸ root0_le
  clear es vc ec vb
  have vr : (UScalar.hcast .I128 s).val = s.val := by rw [Glaze.Fx.hcastI, Glaze.Fx.bmod128 (by rw [abs_lt]; omega)]
  generalize UScalar.hcast .I128 s = root at vr
  unfold glaze_joined.short.mask_loop
  refine Runs.draws_loop _ (maskEntry f) (fun xs j (s : glaze.draw.Draw × Slice I64) => s.2.length = y.length ∧ (ints s.2.val).take xs.length = xs ∧ Gives s.1 f j)
    _ y.len _ i ⟨rfl, rfl, g⟩ ?_ ?_
  · rintro k it it' ⟨d, z⟩ xs j hk e hx ⟨h1, h2, h3⟩
    simp only [glaze_joined.short.mask_loop.body, e, bind_tc_ok]
    rw [maskEntry_eq]
    refine Runs.bind ((Glaze.standard_runs d h3).also fun y e => (Glaze.standard_lt e).1) ?_
    rintro ⟨x, d1⟩ ⟨X, j1⟩ - ⟨⟨e1, g1⟩, bx⟩
    dsimp only at e1 g1 bx ⊢
    have n1 : glaze.normal.NORMAL_FRAC.val = 80 := by simp [glaze.normal.NORMAL_FRAC]
    have n2 : glaze.fixed.FRAC.val = 64 := by simp [glaze.fixed.FRAC]
    refine Runs.step ?_
    step as ⟨u, eu⟩
    refine Runs.step ?_
    step as ⟨w, ew⟩
    have vw : w.val = 112 := by omega
    have c := abs_le.1 (rounded_abs (x := root.val * x.val) (B := 3427648 * 15 * 2 ^ 64) (s := 112) (by omega) (by
      rw [abs_mul, vr, abs_of_nonneg (by positivity), e1]
      exact (mul_le_mul (show (s.val : ℤ) ≤ 3427648 * 2 ^ 96 by omega) bx (abs_nonneg _) (by norm_num)).trans (by norm_num)))
    refine Runs.step ?_
    step with Glaze.mul_shift_spec root x w (by omega) (by omega) (by rw [vw, abs_lt]; omega) as ⟨m, em⟩
    rw [vw] at em
    have run := Glaze.round_runs r d1 m hr (by rw [abs_lt]; omega) g1
    rw [em, vr, vs, e1] at run
    rw [← Option.map_id' (x := Glaze.Normal.round _ f j1)]
    refine Runs.map run ?_
    rintro ⟨v, d2⟩ p - ⟨e2, g2⟩
    have hz : k.val < z.val.length := by simp only [Slice.length, Slice.len_val] at h1 hk; omega
    step as ⟨z', ez⟩
    refine ⟨_, rfl, by rw [ez]; simpa using h1, ?_, g2⟩
    rw [ez, List.length_append, List.length_singleton, List.take_add_one, hx, ← h2, hx, ← e2]
    simp [ints, List.take_set_of_le, List.map_set, hz]
  · rintro it it' ⟨d, z⟩ xs j e hx ⟨h1, h2, h3⟩
    simp only [glaze_joined.short.mask_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, h3⟩
    rw [← h2, List.take_of_length_le (by simp only [Slice.length, Slice.len_val] at h1 hx; simp; omega)]


end Refine.GlazeSamples.Score.Sig
