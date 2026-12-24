import Refine.MoulinMajorityFull.Proof.AuditRowsSum
import Refine.MoulinMajorityFull.Proof.FieldKpAt
import Refine.MoulinMajorityFull.Proof.PackedCheckFirst
import Refine.MoulinMajorityFull.Proof.PackedCheckOmega
import Refine.MoulinMajorityFull.Proof.PackedCheckWeightsCode
import Rust.MoulinMajorityFull.Funs.PackedClaims
open MoulinMajority.Check moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset

theorem run_len {k c : ℕ} {ρ σ : MoulinMajority.Check.Kp} (V : View) : (Run.of k c ρ σ V).x.length = (Run.of k c ρ σ V).y.length := by
  unfold Run.of
  rw [fold_x, fold_y, List.length_append, List.length_append, List.length_flatMap, List.length_flatMap]
  simp only [Run.init, List.length_nil, List.length_map, zero_add]
  exact sum_zipIdx_fst _ fun y : Cl => y.pairs.length

theorem tail_loop {mixes : secret.Secret (alloc.vec.Vec field.Kp)} {c : Usize} {M : ℕ → MoulinMajority.Check.Kp}
    (hm : Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from mixes).val c.val M)
    {x : secret.Secret (alloc.vec.Vec field.Kp)} {y : secret.Secret (alloc.vec.Vec field.Fp)} {nx ny : ℕ} {FX : ℕ → MoulinMajority.Check.Kp}
    {FY : ℕ → Moulin.Fp} (hx : Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from x).val nx FX)
    (hy : Check.Tab Check.IsP (show alloc.vec.Vec field.Fp from y).val ny FY)
    (hFX : ∀ i < c.val, FX (nx + i) = M i) (hFY : ∀ i < c.val, FY (ny + i) = 0) (hb : nx + c.val < 2 ^ 31)
    (hb' : ny + c.val < 2 ^ 31) :
    packed.claims.first_part_loop1 ⟨0#usize, c⟩ x y mixes ⦃ o =>
      Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from o.1).val (nx + c.val) FX ∧
      Check.Tab Check.IsP (show alloc.vec.Vec field.Fp from o.2).val (ny + c.val) FY ⦄ := by
  unfold packed.claims.first_part_loop1
  have hbig := Audit.usize_big
  have z := fp_zero
  refine Check.span_loop _ (fun j (st : secret.Secret (alloc.vec.Vec field.Kp) × secret.Secret (alloc.vec.Vec field.Fp)) =>
      Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from st.1).val (nx + j) FX ∧
      Check.Tab Check.IsP (show alloc.vec.Vec field.Fp from st.2).val (ny + j) FY) _ _ _ _ (by scalar_tac) ⟨hx, hy⟩ ?_ ?_
  · rintro i it it' ⟨xa, ya⟩ - hlt e1 ⟨h1, h2⟩
    have h1l : xa.val.length = nx + i.val := h1.len
    have h2l : ya.val.length = ny + i.val := h2.len
    simp only [packed.claims.first_part_loop1.body, e1, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref]
    step with tab_vec_usize mixes i hm hlt as ⟨f, hf⟩
    step with Audit.secret_push _ xa f (by omega) as ⟨x1, ex1⟩
    step with Audit.secret_push _ ya field.Fp.ZERO (by omega) as ⟨y1, ey1⟩
    refine ⟨(x1, y1), rfl, ?_, ?_⟩
    · show Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from x1).val (nx + (i.val + 1)) FX
      rw [ex1, ← Nat.add_assoc]
      exact h1.push ⟨hf.1, by rw [hf.2, hFX _ hlt]⟩
    · show Check.Tab Check.IsP (show alloc.vec.Vec field.Fp from y1).val (ny + (i.val + 1)) FY
      rw [ey1, ← Nat.add_assoc]
      exact h2.push ⟨z.1, by rw [z.2, hFY _ hlt]⟩
  · rintro it it' ⟨xa, ya⟩ e1 ⟨h1, h2⟩
    simp only [packed.claims.first_part_loop1.body, e1, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
end Refine.MoulinMajorityFull.Packed
