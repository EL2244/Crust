import Sylvanite.Proof.Leak.Bound.Hints
import Sylvanite.TCB.Traces.Reduce
import Meta.Instrument
/-! The loops over a stream in code/reduce. -/
open sylvanite_core Aeneas Aeneas.Std Result
namespace Sylvanite.Leak.Bound
variable [Wt] [H : Hasher] {d : HDict H} (hb : HB H d)
include hb

theorem Hint.sylvanite_reduce.publish.complete (x : xof.Stream) (out : alloc.vec.Vec U64) (hp : x.p.val ≤ 68) :
    B (_root_.sylvanite_reduce.publish.complete x out) (Of.sylvanite_reduce.publish.complete.tr d x out)
      (fun r => r.1.p.val ≤ 68 ∧ r.2.val.length ≤ out.val.length + 16)
      ⟨1219, 8 * out.val.length + 128, 4, num(4 * digestBytes + 96)⟩ := by
  refine A.toB (Z := 8 * out.val.length + 128) ?_
  unfold _root_.sylvanite_reduce.publish.complete Of.sylvanite_reduce.publish.complete.tr _root_.sylvanite_reduce.publish.complete_loop Of.sylvanite_reduce.publish.complete_loop.tr
  refine A.loop (fun y k s => y.1.p.val ≤ 68 ∧ out.val.length ≤ y.2.val.length ∧
    y.2.val.length ≤ (out.val.length + 16) / 17 * 17 ∧
    y.1.p.val + 68 * k + out.val.length = x.p.val + y.2.val.length ∧
    s + 12 * out.val.length ≤ 12 * y.2.val.length) ?_ (by dsimp only; omega)
  rintro ⟨y, o⟩ k s ⟨h1, h2, h3, h4, h6⟩
  dsimp only at *; unfold _root_.sylvanite_reduce.publish.complete_loop.body Of.sylvanite_reduce.publish.complete_loop.body.tr
  refine A.step (LV.HMod.hMod _ _) (W.see _).cst1 fun m ⟨e, _⟩ => ?_
  have e : m.val = o.val.length % 17 := e
  refine A.ite (fun g => A.arm ?_) fun g => A.arm (A.ok ?_)
  · have g : ¬ m.val = 0 := bne_val g
    refine A.bindCall (word hb (by omega) y h1) ?_
    rintro ⟨w, y1⟩ k1 s1 e1
    refine A.step (LV.alloc.vec.Vec.push (All.top _) trivial) (W.cstA (by omega)) fun _ e2 => A.ok ?_
    have h7 : o.val.length < (out.val.length + 16) / 17 * 17 :=
      lt_of_le_of_ne h3 fun h => g (by rw [e, h, Nat.mul_mod_left])
    simp only [Nx] at *; omega
  · simp only [Nx, Cost.Le, cst]; omega

theorem Hint.sylvanite_reduce.publish.replace_loop (q) (a : Slice U64) (mask) (x : xof.Stream) (out : alloc.vec.Vec U64)
    (i t : Usize) (hp : x.p.val ≤ 68) (ho : out.val.length ≤ 0) (hi : i.val ≤ 0) (ht : t.val ≤ 0) :
    B (_root_.sylvanite_reduce.publish.replace_loop q a mask x out i t)
      (Of.sylvanite_reduce.publish.replace_loop.tr d q a mask x out i t)
      (fun r => r.1.p.val ≤ 68 ∧ r.2.val.length ≤ 256 * a.val.length)
      ⟨4864 * a.val.length + 1024 * (64 * a.val.length / 17) + 1028, 2048 * a.val.length + num(digestBytes + 24),
        4 * (64 * a.val.length / 17) + 4, num(4 * digestBytes + 96) * (64 * a.val.length / 17) + num(4 * digestBytes + 96)⟩ := by
  have hT := tries (Z := num(digestBytes + 24)) hb le_rfl
  refine A.toB (Z := 2048 * a.val.length + num(digestBytes + 24)) ?_
  unfold _root_.sylvanite_reduce.publish.replace_loop Of.sylvanite_reduce.publish.replace_loop.tr
  refine A.loop (fun y k s => y.1.p.val ≤ 68 ∧ y.2.1.val.length ≤ 256 * y.2.2.1.val + y.2.2.2.val ∧
    256 * y.2.2.1.val + y.2.2.2.val ≤ 256 * a.val.length ∧ y.1.p.val + 68 * k = x.p.val + y.2.1.val.length ∧
    s ≤ 19 * y.2.1.val.length) ?_ (by dsimp only; omega)
  rintro ⟨y, o, j, u⟩ k s ⟨h1, h2, h3, h4, h5⟩
  dsimp only at *; unfold _root_.sylvanite_reduce.publish.replace_loop.body Of.sylvanite_reduce.publish.replace_loop.body.tr
  refine A.ite (fun g => A.arm (A.step (R := fun r => r = transcript.TRIES) (fun _ h => (Result.ok_injective h).symm)
    W.op.cst1 ?_)) fun g => A.arm (A.ok ?_)
  · rintro _ rfl
    have g : j.val < a.val.length := g
    refine A.ite (fun g' => A.arm ?_) fun g => A.arm (A.ok ?_)
    · have g' : u.val < 256 := hT ▸ g'
      refine A.bindCall (word hb (by omega) y h1) ?_
      rintro ⟨w, y1⟩ k1 s1 e1
      refine A.step (V.any _) W.op.cst1 fun _ _ => A.ite (fun _ => A.arm ?_) fun _ => A.arm ?_
      · refine A.step (V.any _) W.op.cst1 fun _ _ => A.step (V.any _) (W.see _).cst1 fun _ _ =>
          A.step (V.any _) W.op.cst1 fun _ _ =>
          A.step (LV.alloc.vec.Vec.push (All.top _) trivial) (W.cstA (by omega)) fun _ e2 =>
          A.step (LV.HAdd.hAdd _ _) W.op.cst1 fun _ e3 => A.ok ?_
        simp only [Nx] at *; scalar_tac
      · refine A.step (LV.alloc.vec.Vec.push (All.top _) trivial) (W.cstA (by omega)) fun _ e2 =>
          A.step (LV.HAdd.hAdd _ _) W.op.cst1 fun _ e3 => A.ok ?_
        simp only [Nx] at *; scalar_tac
    · simp only [Nx, Cost.Le, cst]; omega
  · simp only [Nx, Cost.Le, cst]; omega

end Sylvanite.Leak.Bound
