import Refine.MoulinMajorityFull.Proof.PackedProgSendLandFields
import Refine.MoulinMajorityFull.Proof.PackedProgSendLandRoots
open Common Moulin
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V V' : Dealt} {vq : ℕ → Fq} {cov : ℕ → Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c c' : packed.program.Packed} {to_s to_w clear : Slice field.Fp}
  {reads : Slice (alloc.vec.Vec field.Fp)} {c0 : packed.program.Packed} {ms0 : Prog}
  {r : packed.program.Packed} {p : program.Program} {vals : List field.Fp}
  {latV : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)}
  {clV rdV : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)}
  {x : alloc.vec.Vec (Usize × packed.reveal.Reveal × packed.program.Ends)} {i2 : Usize}
  {v5 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))}

theorem pointsAt_has {m : Prog} {v : Wv} {k : ℕ} {g : ℕ → Fp} (hf : m.follows = false) (h : m.Has v k fun _ i => g i)
    (hw : ¬ m.Waits v) (ys : ℕ → Fp) : m.pointsAt ys v = (List.range k).map g := by
  simp only [Prog.pointsAt, hf, Bool.false_eq_true, if_false, Wv.all, List.map_map]
  rw [h.len]
  refine List.map_congr_left fun i hi => ?_
  have hi' := List.mem_range.1 hi
  have hnw : m.wait (v.get m.lists i) = false := by
    by_contra hc; exact hw ⟨i, by rw [h.len]; exact hi', by simpa using hc⟩
  simp only [Function.comp_apply, hnw, Bool.false_eq_true, if_false]
  exact (h.val i hi').2 _
theorem pointsAt_follows {m : Prog} (hf : m.follows = true) (ys : ℕ → Fp) (v : Wv) : m.pointsAt ys v = [] := by
  simp [Prog.pointsAt, hf]

theorem LandCtx.outAt
    (ctx : LandCtx t seat keeps V V' vq cov γ n mw ms c c' to_s to_w clear reads c0 ms0 r p vals latV clV rdV x i2 v5)
    {j : ℕ} (hj : j < c.in_transit.val.length) :
    OutAt t seat to_s.val to_w.val clear.val c.in_transit (laterOf latV) (mw.land (vals.map fpOf)) ms
      { c with wide := p, in_transit := x, places := i2, clear := clV, reads := rdV, outputs := v5 } r c.outputs.val.length j ∧
    ((laterOf latV).getD j (.Receives, 0, 0, 0)) = latEntry t.slots (landFold c to_s.val clear.val (reads.val.map (·.val)) j) j
      ((c.in_transit.val[j]).1.val, (c.in_transit.val[j]).2.1.covers.val.length, (c.in_transit.val[j]).2.2) ∧
    c.outputs.val.length = c0.reveals.val.length ∧
    ({ c with wide := p, in_transit := x, places := i2, clear := clV, reads := rdV, outputs := v5 } :
      packed.program.Packed).outputs.val.getD (c.outputs.val.length + j) default = default := by
  have I := ctx.hI0
  obtain ⟨hlen, hent⟩ := later_len_ent ctx.kk0 ctx.lat
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hco, -⟩ := ctx.fields
  have hcl : c.outputs.val.length = c0.reveals.val.length := by rw [hco]; exact I.outputs.1
  refine ⟨ctx.later.outputs.2.2 j (by rw [hlen]; exact hj), hent j hj, hcl, ?_⟩
  show (v5.val).getD _ default = default
  rw [ctx.v5_eq, List.getD_append_right _ _ _ _ (by omega)]
  simp [List.getD_eq_getElem?_getD]
  rw [List.getElem?_replicate]
  split_ifs <;> rfl
end Refine.MoulinMajorityFull.Packed
