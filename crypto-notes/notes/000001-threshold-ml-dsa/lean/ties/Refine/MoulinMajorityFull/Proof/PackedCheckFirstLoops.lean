import Refine.MoulinMajorityFull.Proof.AuditRowsSum
import Refine.MoulinMajorityFull.Proof.FieldKpAt
import Refine.MoulinMajorityFull.Proof.PackedCheckFirstCode
import Rust.MoulinMajorityFull.Funs.PackedClaims
open Moulin MoulinMajority.Check moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset

variable {Self : Type} {I : packed.claims.Reveals Self} {s : Self} {V : View}

def PairsPost (V : View) (sh : ℕ) (nx ny : ℕ) (FX : ℕ → MoulinMajority.Check.Kp) (FY : ℕ → Moulin.Fp)
    (r : secret.Secret (alloc.vec.Vec field.Kp) × secret.Secret (alloc.vec.Vec field.Fp)) : Prop :=
  Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from r.1).val (nx + V.pairs sh) FX ∧
    Check.Tab Check.IsP (show alloc.vec.Vec field.Fp from r.2).val (ny + V.pairs sh) FY

theorem pairs_loop0 (hS : ShowsLaw I s V) {weight : field.Kp} {w : MoulinMajority.Check.Kp} (hw : Check.Is4 weight w) {sh i pairs : Usize}
    (hsh : sh.val < V.shows) (hi : i.val < V.values sh.val) (hp : pairs.val = V.pairs sh.val)
    {x : secret.Secret (alloc.vec.Vec field.Kp)} {y : secret.Secret (alloc.vec.Vec field.Fp)} {nx ny : ℕ} {FX : ℕ → MoulinMajority.Check.Kp}
    {FY : ℕ → Moulin.Fp} (hx : Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from x).val nx FX)
    (hy : Check.Tab Check.IsP (show alloc.vec.Vec field.Fp from y).val ny FY)
    (hFX : ∀ p < V.pairs sh.val, FX (nx + p) = V.pair sh.val p 0 i.val • w)
    (hFY : ∀ p < V.pairs sh.val, FY (ny + p) = V.pair sh.val p 1 i.val) (hb : nx + V.pairs sh.val < 2 ^ 32)
    (hb' : ny + V.pairs sh.val < 2 ^ 32) :
    packed.claims.first_part_loop0_loop1_loop0 I ⟨0#usize, pairs⟩ s x y weight sh i ⦃ PairsPost V sh.val nx ny FX FY ⦄ := by
  unfold packed.claims.first_part_loop0_loop1_loop0
  have hbig := Audit.usize_big
  refine Check.span_loop _ (fun j (st : secret.Secret (alloc.vec.Vec field.Kp) × secret.Secret (alloc.vec.Vec field.Fp)) =>
      Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from st.1).val (nx + j) FX ∧
      Check.Tab Check.IsP (show alloc.vec.Vec field.Fp from st.2).val (ny + j) FY) _ _ _ _ (by scalar_tac)
    ⟨hx, hy⟩ ?_ ?_
  · rintro p it it' ⟨xa, ya⟩ - hlt e1 ⟨h1, h2⟩
    have hpl : p.val < V.pairs sh.val := by omega
    have h1l : xa.val.length = nx + p.val := h1.len
    have h2l : ya.val.length = ny + p.val := h2.len
    simp only [packed.claims.first_part_loop0_loop1_loop0.body, e1, bind_tc_ok]
    step with hS.pair sh p 0#usize i hsh hpl (by decide) hi as ⟨f, hf⟩
    step as ⟨f1, hf1, ef1⟩
    step with Audit.secret_push _ xa f1 (by omega) as ⟨x1, ex1⟩
    step with hS.pair sh p 1#usize i hsh hpl (by decide) hi as ⟨f2, hf2⟩
    step with Audit.secret_push _ ya f2 (by omega) as ⟨y1, ey1⟩
    refine ⟨(x1, y1), rfl, ?_, ?_⟩
    · show Check.Tab Check.Is4 (show alloc.vec.Vec field.Kp from x1).val (nx + (p.val + 1)) FX
      rw [ex1, ← Nat.add_assoc]
      exact h1.push ⟨hf1, by rw [ef1, hf.2, hFX _ hpl, hw.2]⟩
    · show Check.Tab Check.IsP (show alloc.vec.Vec field.Fp from y1).val (ny + (p.val + 1)) FY
      rw [ey1, ← Nat.add_assoc]
      exact h2.push ⟨hf2.1, by rw [hf2.2, hFY _ hpl]⟩
  · rintro it it' ⟨xa, ya⟩ e1 ⟨h1, h2⟩
    simp only [packed.claims.first_part_loop0_loop1_loop0.body, e1, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [← hp]; exact h1, by rw [← hp]; exact h2⟩
theorem loop1_eq (it : core.ops.range.Range Usize) (x : secret.Secret (alloc.vec.Vec field.Kp))
    (y : secret.Secret (alloc.vec.Vec field.Fp)) (weight : field.Kp) (sh i : Usize) :
    packed.claims.first_part_loop0_loop1_loop1 I it s x y weight sh i = packed.claims.first_part_loop0_loop1_loop0 I it s x y weight sh i := by
  unfold packed.claims.first_part_loop0_loop1_loop1 packed.claims.first_part_loop0_loop1_loop0
  rfl
theorem loop2_eq (it : core.ops.range.Range Usize) (x : secret.Secret (alloc.vec.Vec field.Kp))
    (y : secret.Secret (alloc.vec.Vec field.Fp)) (weight : field.Kp) (sh i : Usize) :
    packed.claims.first_part_loop0_loop1_loop2 I it s x y weight sh i = packed.claims.first_part_loop0_loop1_loop0 I it s x y weight sh i := by
  unfold packed.claims.first_part_loop0_loop1_loop2 packed.claims.first_part_loop0_loop1_loop0
  rfl
theorem loop3_eq (it : core.ops.range.Range Usize) (x : secret.Secret (alloc.vec.Vec field.Kp))
    (y : secret.Secret (alloc.vec.Vec field.Fp)) (weight : field.Kp) (sh i : Usize) :
    packed.claims.first_part_loop0_loop1_loop3 I it s x y weight sh i = packed.claims.first_part_loop0_loop1_loop0 I it s x y weight sh i := by
  unfold packed.claims.first_part_loop0_loop1_loop3 packed.claims.first_part_loop0_loop1_loop0
  rfl
theorem loop4_eq (it : core.ops.range.Range Usize) (x : secret.Secret (alloc.vec.Vec field.Kp))
    (y : secret.Secret (alloc.vec.Vec field.Fp)) (weight : field.Kp) (sh i : Usize) :
    packed.claims.first_part_loop0_loop1_loop4 I it s x y weight sh i = packed.claims.first_part_loop0_loop1_loop0 I it s x y weight sh i := by
  unfold packed.claims.first_part_loop0_loop1_loop4 packed.claims.first_part_loop0_loop1_loop0
  rfl
end Refine.MoulinMajorityFull.Packed
