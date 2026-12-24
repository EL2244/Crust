import Refine.PingoHelped.Proof.Record
import Refine.PingoHelped.Proof.Dealt.Own.Shaping
import Refine.PingoHelped.Proof.Dealt.Own.Shape
/-! # The share and the shape of a piece on dealt masks -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open Refine.Mldsa (Took)
open Refine.Pingo (branch_ok branch_err residual_err)
open Finset
namespace Sd'
open Refine.Pingo.Sto
/-- t holds the first part of the share and the shape of the rest in A, with this kappa. -/
def IsTurn (k : Keyed) (A : ℕ) (t : key.Turn) (κ : Fin 128 → ℤ) : Prop := t.share.length = 5 ∧ AllRed t.share.val 5 ∧
  Refine.Pingo.flat t.share.val = (1024 : Fq)⁻¹ • Common.modq (k.share A).1 ∧ IntsAre t.shape.kappa.val (Relation.whole κ) ∧
  (∀ i, |κ i| ≤ 2 ^ 18) ∧ IsShape t.shape (Dealt.shaping k.x.line) (shapeOf (Dealt.shaping k.x.line) 1024 (k.rest A) κ)

theorem turn_spec (hw : Words64) (k : Keyed) (g : key.Group) (hp : IsPlan g.plan k.x) (hv : k.x.Valid) (ho : k.x.line ∈ dealtLines) (A : ℕ)
    (a b : Slice (Std.Array I64 256#usize)) (h1 : IsLong a.val (Pieces.coeff (k.share A))) (h2 : IsLong b.val (k.rest A))
    (h3 : ∀ j t, |Pieces.coeff (k.share A) j t| < 2 ^ 49) : key.Turn.new g a b ⦃ r => match checked (Dealt.shaping k.x.line) 1024 (k.rest A) with
      | .ok κ => ∃ t, r = .Ok t ∧ IsTurn k A t κ
      | .error _ => r = .Err .Own ⦄ := by
  have sc : k.x.line.scale = 1024 := (by decide +kernel : ∀ l ∈ dealtLines, l.scale = 1024) _ ho
  have s0 : 2 ≤ (k.x.line.scale : ℤ) := by omega
  have s1 : (k.x.line.scale : ℤ) ≤ 65536 := by omega
  have cl (j : Fin 11) (t : Fin 256) : (cell a.val j t).val = Pieces.coeff (k.share A) j t := by
    have := List.getElem_of_eq (h1.2 j) (i := t.val) (by rw [ints, List.length_map, (a.val[j.val]!).property]; exact t.2)
    rw [cell, getElem!_pos _ t.val (by rw [(a.val[j.val]!).property]; exact t.2)]
    simpa only [ints, List.getElem_map, List.getElem_ofFn] using this
  unfold key.Turn.new
  simp only [rows.Plan.impl.row, Refine.Pingo.Dr.L_eq, bind_tc_ok, lift]
  step with (listed hw _ _ hp hv).2.2.2.2.2.2.2.2.2.2.2.2.2.2 as ⟨D, eD⟩
  have vD : ((IScalar.hcast .U32 D).val : ℤ) = k.x.line.scale := by
    rw [IScalar.hcast_val_eq, eD]; simp only [UScalarTy.numBits]; omega
  step with inverse_spec (IScalar.hcast .U32 D) (by unfold Common.q; omega) (by omega) as ⟨w, w1, w2⟩
  rw [show (IScalar.hcast .U32 D).val = k.x.line.scale by exact_mod_cast vD] at w2
  step with Far.shaping_row hw ho hp.1 as ⟨d, hd⟩
  obtain rfl : D = 1024#i64 := IScalar.eq_of_val_eq (by rw [eD, sc]; rfl)
  step with Far.shapes hw d _ ho hd (k.rest A) b h2.1 h2.2 as ⟨r, hr⟩
  rw [sc] at w2
  generalize hc : checked (Dealt.shaping k.x.line) 1024 (k.rest A) = c at hr
  rcases r with s | e <;> rcases c with e' | κ
  · exact hr.elim
  rotate_left
  · simp only [core.result.Result.map_err, key.Turn.new.closure.Insts.CoreOpsFunctionFnOnceTupleKeyCheckAbort.call_once, bind_tc_ok, branch_err, residual_err]
    exact (spec_ok _).2 rfl
  · exact hr.elim
  have eκ : ∀ i, |κ i| ≤ 2 ^ 18 := (@Far.Sh.checked_ok ⟨1024, by decide, by decide⟩ _ _ _ hc).2.2.1
  simp only [core.result.Result.map_err, bind_tc_ok, branch_ok]
  step with grid_spec (inst := core.clone.CloneU32) (fun _ => rfl) 0#u32 5#usize as ⟨v, lv, _⟩
  let P (j i : ℕ) (y : U32) : Prop := y.val < Common.q ∧ (y.val : Fq) = (1024 : Fq)⁻¹ * ((cell a.val j i).val : ℤ)
  have l1 := h1.1
  have loop : key.Turn.new_loop0 ⟨0#usize, 5#usize⟩ a w v ⦃ v => v.val.length = 5 ∧ ∀ j < 5, ∀ i < 256, P j i (cell v.val j i) ⦄ := by
    unfold key.Turn.new_loop0
    refine index_loop _ (fun n (v : alloc.vec.Vec Mldsa.Poly) => v.val.length = 5 ∧ ∀ j < n, ∀ i < 256, P j i (cell v.val j i)) _ _ _ _ (by simp) ⟨lv, nofun⟩ ?_ ?_
    · rintro j it it' v hj e ⟨q1, q2⟩
      have hj' : j.val < 5 := hj
      simp only [key.Turn.new_loop0.body, e, bind_tc_ok]
      unfold key.Turn.new_loop0_loop0
      refine spec_bind (index_loop _ (fun n (v : alloc.vec.Vec Mldsa.Poly) => v.val.length = 5 ∧ ∀ l, ∀ i < 256, l < j.val ∨ l = j.val ∧ i < n → P l i (cell v.val l i))
        (fun v => v.val.length = 5 ∧ ∀ l < j.val + 1, ∀ i < 256, P l i (cell v.val l i)) _ _ _ (by simp) ⟨q1, fun l i hi c => q2 l (by simpa using c) i hi⟩ ?_ ?_)
        fun r h => (spec_ok _).2 ⟨_, rfl, h⟩
      · rintro i it it' v hi e ⟨q1, q2⟩
        have hi' : i.val < 256 := hi
        simp only [key.Turn.new_loop0_loop0.body, e, bind_tc_ok, alloc.vec.Vec.index_mut_slice_index]
        step with sget a j (by omega) as ⟨c, ec⟩
        step with aget c i hi as ⟨x, ex⟩
        have vx : x = cell a.val j.val i.val := by rw [ex, ec]; rfl
        step with Mldsa.reduce_signed_spec x (by
          have := h3 ⟨j.val, by omega⟩ ⟨i.val, hi'⟩; rw [← cl, ← vx, abs_lt] at this; omega) as ⟨y, y2⟩
        have y1 : y.val < Common.q := by unfold Common.q at *; omega
        step with Mldsa.mul_spec y w y1 w1 as ⟨u, u1, u2⟩
        step with umut v j (by omega) as ⟨b, back, eb, eback⟩
        step as ⟨b', eb'⟩
        refine ⟨_, rfl, by simpa [eback] using q1, fun l t ht c => ?_⟩
        rw [eback, eb', eb, cell_set _ _ _ (by omega) hi']
        split
        · next q =>
          obtain ⟨rfl, rfl⟩ := q
          refine ⟨u1, ?_⟩
          rw [u2, w2, ← vx, mul_comm, ← Int.cast_natCast y.val, y2]
          congr 1; exact ZMod.intCast_mod _ _
        · exact q2 l t ht (by omega)
      · rintro it it' v e ⟨q1, q2⟩
        simp only [key.Turn.new_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, q1, fun l hl i hi => q2 l i hi (by have : i < (256#usize).val := hi; omega)⟩
    · rintro it it' v e q
      simp only [key.Turn.new_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, q⟩
  step with loop as ⟨v', q1, q2⟩
  refine ⟨_, rfl, q1, ⟨q1.ge, fun j hj i hi => (q2 j hj i hi).1⟩, funext fun c => ?_, hr.1, eκ, hr.2⟩
  have := c.2
  refine (q2 (c.val / 256) (by omega) (c.val % 256) (by omega)).2.trans ?_
  rw [cl ⟨c.val / 256, by omega⟩ ⟨c.val % 256, by omega⟩, Pieces.coeff, dif_pos (by show _ / 256 < 5; omega)]
  simp only [Nat.div_add_mod]; rfl

end Sd'

end Refine.PingoHelped
