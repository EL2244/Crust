import Meta.BoundWalk
import Sylvanite.Proof.Leak.Bound.Amort
import Sylvanite.TCB.Traces.Core
import Meta.Instrument
/-! Amortised bounds for the consumers of a stream: one refill for 68 words. -/
open sylvanite_core Aeneas Aeneas.Std Result
namespace Sylvanite.Leak.Bound

bound_theorem refill : ∀ [Wt] [H : Hasher] (d : HDict H) (_hb : HB H d) x,
  B (xof.Stream.refill x) (Of.sylvanite_core.xof.Stream.refill.tr d x) _ ⟨1024, num(digestBytes + 24), 4, num(4 * digestBytes + 96)⟩

variable [Wt] {Z : ℕ}

theorem copy_words (out i buf p) (n : Usize) : A Z (xof.copy_words out i buf p n) (Of.sylvanite_core.xof.copy_words.tr out i buf p n)
    fun r k s => r.val.length = out.val.length ∧ k = 0 ∧ s ≤ 7 * n.val + 2 := by
  unfold xof.copy_words Of.sylvanite_core.xof.copy_words.tr xof.copy_words_loop Of.sylvanite_core.xof.copy_words_loop.tr
  refine A.loop (fun x k s => x.1.val.length = out.val.length ∧ k = 0 ∧ s ≤ 7 * x.2.val ∧ x.2.val ≤ n.val) ?_ (by simp)
  rintro ⟨o, j⟩ k s ⟨h1, h2, h3, h4⟩
  dsimp only; unfold xof.copy_words_loop.body Of.sylvanite_core.xof.copy_words_loop.body.tr
  refine A.ite (fun g => A.arm ?_) fun g => A.arm (A.ok ?_)
  · refine A.step (V.any _) W.op.cst1 fun _ _ => A.step (V.any _) (W.see _).cst1 fun _ _ =>
      A.step (V.any _) W.op.cst1 fun _ _ => A.step (LV.Slice.update _ (All.top _) trivial) (W.see _).cst1 fun _ e =>
      A.step (LV.HAdd.hAdd _ _) W.op.cst1 fun _ e' => A.ok ?_
    simp only [Nx] at *; scalar_tac
  · simp only [Nx] at *; omega

variable [H : Hasher] {d : HDict H} (hb : HB H d) (hZ : num(digestBytes + 24) ≤ Z)
include hb hZ

theorem topUp (x : xof.Stream) (hp : x.p.val ≤ 68) :
    A Z (if x.p = 68#usize then x.refill else ok x)
      (if x.p = 68#usize then Tr.arm 0 (Tr.call (Of.sylvanite_core.xof.Stream.refill.tr d x)) else Tr.arm 1 [Ev.op])
      fun y k s => y.p.val + 68 * k = x.p.val ∧ y.p.val < 68 ∧ s ≤ 3 := by
  refine A.ite (fun g => A.arm (A.call fun y e => ?_)) fun g => A.arm (A.ok ?_)
  · obtain ⟨p, w⟩ := refill d hb x y e
    have p : y.p.val = 0 := p
    exact ⟨1, 0, by scalar_tac, w.le (by simp [Cost.Le, cst, hZ])⟩
  · scalar_tac

theorem word (x : xof.Stream) (hp : x.p.val ≤ 68) :
    A Z (xof.Stream.Insts.Sylvanite_coreXofXof.word x) (Of.sylvanite_core.xof.Stream.Insts.Sylvanite_coreXofXof.word.tr d x)
      fun r k s => r.2.p.val + 68 * k = x.p.val + 1 ∧ r.2.p.val ≤ 68 ∧ s ≤ 6 := by
  refine A.bind (topUp hb hZ x hp) fun y k s h => A.step (V.any _) (W.see _).cst1 fun _ _ =>
    A.step (LV.HAdd.hAdd _ _) W.op.cst1 fun _ e => A.ok ?_
  scalar_tac

theorem fill (x : xof.Stream) (out : Slice U64) (hp : x.p.val ≤ 68) :
    A Z (xof.Stream.Insts.Sylvanite_coreXofXof.fill x out) (Of.sylvanite_core.xof.Stream.Insts.Sylvanite_coreXofXof.fill.tr d x out)
      fun r k s => r.1.p.val ≤ 68 ∧ r.2.val.length = out.val.length ∧
        68 * k ≤ out.val.length + 68 ∧ s ≤ 7 * out.val.length + 16 * k + 18 := by
  unfold xof.Stream.Insts.Sylvanite_coreXofXof.fill Of.sylvanite_core.xof.Stream.Insts.Sylvanite_coreXofXof.fill.tr xof.Stream.Insts.Sylvanite_coreXofXof.fill_loop Of.sylvanite_core.xof.Stream.Insts.Sylvanite_coreXofXof.fill_loop.tr
  refine A.loop (fun y k s => y.1.p.val ≤ 68 ∧ y.2.1.val.length = out.val.length ∧
    y.1.p.val + 68 * k = x.p.val + y.2.2.val ∧ y.2.2.val ≤ out.val.length ∧
    ((s = 0 ∧ k = 0 ∧ y.2.2.val = 0) ∨ (s ≤ 7 * y.2.2.val + 16 * k + 16 ∧ (y.1.p.val = 68 ∨ y.2.2.val = out.val.length)))) ?_ (by simpa)
  rintro ⟨y, o, j⟩ k s ⟨h1, h2, h3, h4, h5⟩
  dsimp only; unfold xof.Stream.Insts.Sylvanite_coreXofXof.fill_loop.body Of.sylvanite_core.xof.Stream.Insts.Sylvanite_coreXofXof.fill_loop.body.tr
  refine A.ite (fun g => A.arm ?_) fun g => A.arm (A.ok ?_)
  · refine A.bind (topUp hb hZ y h1) fun y1 k1 s1 h => A.step (LV.HSub.hSub _ _) W.op.cst1 fun l e1 =>
      A.step (LV.HSub.hSub _ _) W.op.cst1 fun v e2 =>
      A.bind (P := fun n k s => n.val = min l.val v.val ∧ k = 0 ∧ s = 2)
        (A.ite (fun _ => A.arm (A.ok (by scalar_tac))) fun _ => A.arm (A.ok (by scalar_tac))) fun n _ _ e3 =>
      A.bindCall (copy_words _ _ _ _ _) fun _ _ _ e4 =>
      A.step (LV.HAdd.hAdd _ _) W.op.cst1 fun _ e5 => A.step (LV.HAdd.hAdd _ _) W.op.cst1 fun _ e6 => A.ok ?_
    simp only [Nx] at *; scalar_tac
  · simp only [Nx] at *; omega

omit hZ in
theorem Hint.sylvanite_core.xof.Stream.Insts.Sylvanite_coreXofXof.fill (x : xof.Stream) (out : Slice U64) (hp : x.p.val ≤ 68) :
    B (_root_.sylvanite_core.xof.Stream.Insts.Sylvanite_coreXofXof.fill x out) (Of.sylvanite_core.xof.Stream.Insts.Sylvanite_coreXofXof.fill.tr d x out)
      (fun r => r.1.p.val ≤ 68 ∧ r.2.val.length = out.val.length)
      ⟨7 * out.val.length + 1040 * (out.val.length / 68) + 1058, num(digestBytes + 24), 4 * (out.val.length / 68) + 4,
        num(4 * digestBytes + 96) * (out.val.length / 68) + num(4 * digestBytes + 96)⟩ :=
  ((Bound.fill hb le_rfl x out hp).mono fun r k s h => by simp only [Cost.Le, cst]; omega).toB

theorem tries : transcript.TRIES.val = 256 := by unfold transcript.TRIES; rfl

theorem uniform (x : xof.Stream) (q bits) (hp : x.p.val ≤ 68) :
    A Z (transcript.uniform xof.Stream.Insts.Sylvanite_coreXofXof x q bits) (Of.sylvanite_core.transcript.uniform.tr xof.Stream.Insts.Sylvanite_coreXofXof (fun a => Tr.call (Of.sylvanite_core.xof.Stream.Insts.Sylvanite_coreXofXof.word.tr d a), fun a b => Tr.call (Of.sylvanite_core.xof.Stream.Insts.Sylvanite_coreXofXof.fill.tr d a b), ()) x q bits)
      fun r k s => r.2.p.val ≤ 68 ∧ r.2.p.val + 68 * k ≤ x.p.val + 256 ∧ s ≤ 3588 := by
  have ht := tries hb hZ
  unfold transcript.uniform Of.sylvanite_core.transcript.uniform.tr transcript.uniform_loop Of.sylvanite_core.transcript.uniform_loop.tr
  refine A.step (V.any _) (W.see _).cst1 fun _ _ => A.step (V.any _) W.op.cst1 fun mask _ => ?_
  refine A.loop (fun y k s => y.1.p.val ≤ 68 ∧ y.1.p.val + 68 * k ≤ x.p.val + y.2.2.val ∧ y.2.2.val ≤ 256 ∧
    s ≤ 14 * y.2.2.val) ?_ (by simpa)
  rintro ⟨y, o, j⟩ k s ⟨h1, h2, h3, h4⟩
  dsimp only; unfold transcript.uniform_loop.body Of.sylvanite_core.transcript.uniform_loop.body.tr
  refine A.ite (fun g => A.arm ?_) fun g => A.arm (A.ok ?_)
  · refine A.bind (P := fun r k s => r.2.p.val + 68 * k = y.p.val + 1 ∧ r.2.p.val ≤ 68 ∧ s ≤ 8)
      (A.call ((word hb hZ y h1).mono fun _ _ _ h => by omega)) ?_
    rintro ⟨w, y1⟩ k1 s1 e
    refine A.step (V.any _) W.op.cst1 fun _ _ => A.step (V.any _) (W.pub _).cst1 fun _ _ =>
      A.ite (fun _ => A.arm (A.ok ?_)) fun _ => A.arm (A.step (LV.HAdd.hAdd _ _) W.op.cst1 fun _ e1 => A.ok ?_)
    all_goals simp only [Nx] at *; scalar_tac
  · simp only [Nx] at *; omega

theorem uniform_fill (x : xof.Stream) (q bits) (out : Slice U64) (hp : x.p.val ≤ 68) :
    A Z (transcript.uniform_fill xof.Stream.Insts.Sylvanite_coreXofXof x q bits out) (Of.sylvanite_core.transcript.uniform_fill.tr xof.Stream.Insts.Sylvanite_coreXofXof (fun a => Tr.call (Of.sylvanite_core.xof.Stream.Insts.Sylvanite_coreXofXof.word.tr d a), fun a b => Tr.call (Of.sylvanite_core.xof.Stream.Insts.Sylvanite_coreXofXof.fill.tr d a b), ()) x q bits out)
      fun r k s => r.2.1.p.val ≤ 68 ∧ r.2.2.val.length = out.val.length ∧
        68 * k ≤ 256 * out.val.length + 68 ∧ s ≤ 3595 * out.val.length + 2 := by
  unfold transcript.uniform_fill Of.sylvanite_core.transcript.uniform_fill.tr transcript.uniform_fill_loop Of.sylvanite_core.transcript.uniform_fill_loop.tr
  refine A.loop (fun y k s => y.1.p.val ≤ 68 ∧ y.2.1.val.length = out.val.length ∧
    y.1.p.val + 68 * k ≤ x.p.val + 256 * y.2.2.2.val ∧ y.2.2.2.val ≤ out.val.length ∧ s ≤ 3595 * y.2.2.2.val) ?_ (by simpa)
  rintro ⟨y, o, b, j⟩ k s ⟨h1, h2, h3, h4, h5⟩
  dsimp only; unfold transcript.uniform_fill_loop.body Of.sylvanite_core.transcript.uniform_fill_loop.body.tr
  refine A.ite (fun g => A.arm ?_) fun g => A.arm (A.ok ?_)
  · refine A.bindCall (uniform hb hZ y q bits h1) ?_
    rintro ⟨_ | v, y1⟩ k1 s1 e
    · refine A.arm (A.ok ?_)
      simp only [Nx] at *; scalar_tac
    · refine A.arm (A.step (LV.Slice.update _ (All.top _) trivial) (W.see _).cst1 fun _ e1 =>
        A.step (LV.HAdd.hAdd _ _) W.op.cst1 fun _ e2 => A.ok ?_)
      simp only [Nx] at *; scalar_tac
  · simp only [Nx] at *; omega

omit hZ in
theorem Hint.sylvanite_core.transcript.uniform_fill (x : xof.Stream) (q bits) (out : Slice U64) (hp : x.p.val ≤ 68) :
    B (_root_.sylvanite_core.transcript.uniform_fill _root_.sylvanite_core.xof.Stream.Insts.Sylvanite_coreXofXof x q bits out)
      (Of.sylvanite_core.transcript.uniform_fill.tr _root_.sylvanite_core.xof.Stream.Insts.Sylvanite_coreXofXof (fun a => Tr.call (Of.sylvanite_core.xof.Stream.Insts.Sylvanite_coreXofXof.word.tr d a), fun a b => Tr.call (Of.sylvanite_core.xof.Stream.Insts.Sylvanite_coreXofXof.fill.tr d a b), ()) x q bits out)
      (fun r => r.2.1.p.val ≤ 68 ∧ r.2.2.val.length = out.val.length)
      ⟨3595 * out.val.length + 1024 * (64 * out.val.length / 17) + 1026, num(digestBytes + 24), 4 * (64 * out.val.length / 17) + 4,
        num(4 * digestBytes + 96) * (64 * out.val.length / 17) + num(4 * digestBytes + 96)⟩ :=
  ((Bound.uniform_fill hb le_rfl x q bits out hp).mono fun r k s h => by simp only [Cost.Le, cst]; omega).toB

omit hb hZ H in
theorem contains (v x) : A Z (transcript.contains v x) (Of.sylvanite_core.transcript.contains.tr v x)
    fun _ k s => k = 0 ∧ s ≤ 6 * v.val.length + 2 := by
  unfold transcript.contains Of.sylvanite_core.transcript.contains.tr transcript.contains_loop Of.sylvanite_core.transcript.contains_loop.tr
  refine A.loop (fun y k s => k = 0 ∧ s ≤ 6 * y.2.val ∧ y.2.val ≤ v.val.length) ?_ (by simp)
  rintro ⟨o, j⟩ k s ⟨h1, h2, h3⟩
  dsimp only; unfold transcript.contains_loop.body Of.sylvanite_core.transcript.contains_loop.body.tr
  refine A.ite (fun g => A.arm ?_) fun g => A.arm (A.ok ?_)
  · refine A.step (V.any _) (W.see _).cst1 fun _ _ => A.bind (P := fun _ k s => k = 0 ∧ s = 2)
      (A.ite (fun _ => A.arm (A.ok (by simp))) fun _ => A.arm (A.ok (by simp))) fun _ _ _ e =>
      A.step (LV.HAdd.hAdd _ _) W.op.cst1 fun _ e' => A.ok ?_
    simp only [Nx] at *; scalar_tac
  · simp only [Nx] at *; omega

omit hb hZ H in
theorem insert_sorted (v x) (hz : (v.val.length + 1) * 8 ≤ Z) :
    A Z (transcript.insert_sorted v x) (Of.sylvanite_core.transcript.insert_sorted.tr v x)
      fun r k s => r.val.length = v.val.length + 1 ∧ k = 0 ∧ s ≤ 7 * v.val.length + 8 := by
  unfold transcript.insert_sorted Of.sylvanite_core.transcript.insert_sorted.tr transcript.insert_sorted_loop Of.sylvanite_core.transcript.insert_sorted_loop.tr
  refine A.step (LV.alloc.vec.Vec.push (All.top _) trivial) (W.cstA hz) fun v1 e => A.bind
    (P := fun r k s => r.1.val.length = v1.val.length ∧ k = 0 ∧ s ≤ 7 * v.val.length + 5) ?_ ?_
  · refine A.loop (fun y k s => y.1.val.length = v1.val.length ∧ k = 0 ∧ s + 7 * y.2.val ≤ 7 * v.val.length) ?_ (by simp)
    rintro ⟨o, j⟩ k s ⟨h1, h2, h3⟩
    dsimp only; unfold transcript.insert_sorted_loop.body Of.sylvanite_core.transcript.insert_sorted_loop.body.tr
    refine A.ite (fun g => A.arm ?_) fun g => A.arm (A.ok ?_)
    · refine A.step (LV.HSub.hSub _ _) W.op.cst1 fun _ e1 => A.step (V.any _) (W.see _).cst1 fun _ _ =>
        A.ite (fun _ => A.arm (A.step (V.any _) (W.see _).cst1 fun a _ =>
          A.step (LV.alloc.vec.Vec.index_mut.usize _ (All.top _)) (W.see _).cst1 ?_)) fun _ => A.arm (A.ok ?_)
      · rintro ⟨_, f⟩ ⟨-, e2⟩
        have := (e2 _ (fun _ h => h) a trivial).2
        refine A.ok ?_
        simp only [Nx] at *; scalar_tac
      · simp only [Nx] at *; omega
    · simp only [Nx] at *; omega
  · rintro ⟨v2, j⟩ k s h
    refine A.step (LV.alloc.vec.Vec.index_mut.usize _ (All.top _)) (W.see _).cst1 ?_
    rintro ⟨_, f⟩ ⟨-, e2⟩
    have := (e2 _ (fun _ h => h) x trivial).2
    refine A.ok ?_
    simp only at *; omega

theorem fresh (x : xof.Stream) (logn v) (hp : x.p.val ≤ 68) :
    A Z (transcript.fresh xof.Stream.Insts.Sylvanite_coreXofXof x logn v) (Of.sylvanite_core.transcript.fresh.tr xof.Stream.Insts.Sylvanite_coreXofXof (fun a => Tr.call (Of.sylvanite_core.xof.Stream.Insts.Sylvanite_coreXofXof.word.tr d a), fun a b => Tr.call (Of.sylvanite_core.xof.Stream.Insts.Sylvanite_coreXofXof.fill.tr d a b), ()) x logn v)
      fun r k s => r.2.p.val ≤ 68 ∧ r.2.p.val + 68 * k ≤ x.p.val + 256 ∧ s ≤ 1536 * v.val.length + 4868 := by
  have ht := tries hb hZ
  unfold transcript.fresh Of.sylvanite_core.transcript.fresh.tr transcript.fresh_loop Of.sylvanite_core.transcript.fresh_loop.tr
  refine A.step (V.any _) (W.see _).cst1 fun _ _ => A.step (V.any _) W.op.cst1 fun mask _ => ?_
  refine A.loop (fun y k s => y.1.p.val ≤ 68 ∧ y.1.p.val + 68 * k ≤ x.p.val + y.2.2.val ∧ y.2.2.val ≤ 256 ∧
    s ≤ y.2.2.val * (6 * v.val.length + 19)) ?_ (by simpa)
  rintro ⟨y, o, j⟩ k s ⟨h1, h2, h3, h4⟩
  dsimp only at *; unfold transcript.fresh_loop.body Of.sylvanite_core.transcript.fresh_loop.body.tr
  refine A.ite (fun g => A.arm ?_) fun g => A.arm (A.ok ?_)
  · refine A.bind (P := fun r k s => r.2.p.val + 68 * k = y.p.val + 1 ∧ r.2.p.val ≤ 68 ∧ s ≤ 8)
      (A.call ((word hb hZ y h1).mono fun _ _ _ h => by omega)) ?_
    rintro ⟨w, y1⟩ k1 s1 e
    have hj : j.val + 1 ≤ 256 := by scalar_tac
    have := Nat.mul_le_mul_right (6 * v.val.length + 19) hj
    rw [Nat.succ_mul] at this
    refine A.step (V.any _) W.op.cst1 fun _ _ => A.step (V.any _) (W.pub _).cst1 fun _ _ =>
      A.step (V.any _) W.op.cst1 fun _ _ => A.bindCall (contains _ _) fun _ _ _ e0 =>
      A.ite (fun _ => A.arm (A.step (LV.HAdd.hAdd _ _) W.op.cst1 fun t e1 => A.ok ?_)) fun _ => A.arm (A.ok ?_)
    · have e1 : t.val = j.val + 1 := e1
      simp only [Nx, e1]; rw [Nat.add_mul j.val 1, Nat.one_mul]; dsimp only at *; omega
    · simp only [Nx, ht] at *; omega
  · have := Nat.mul_le_mul_right (6 * v.val.length + 19) h3
    simp only [Nx] at *; omega

theorem positions (x : xof.Stream) (logn) (l : Usize) (hp : x.p.val ≤ 68) (hz : 8 * l.val ≤ Z) :
    A Z (transcript.positions xof.Stream.Insts.Sylvanite_coreXofXof x logn l) (Of.sylvanite_core.transcript.positions.tr xof.Stream.Insts.Sylvanite_coreXofXof (fun a => Tr.call (Of.sylvanite_core.xof.Stream.Insts.Sylvanite_coreXofXof.word.tr d a), fun a b => Tr.call (Of.sylvanite_core.xof.Stream.Insts.Sylvanite_coreXofXof.fill.tr d a b), ()) x logn l)
      fun r k s => r.2.p.val ≤ 68 ∧ OptP (fun v => v.val.length ≤ l.val) r.1 ∧
        68 * k ≤ 256 * l.val + 68 ∧ s ≤ l.val * (1543 * l.val + 4884) + 4 := by
  unfold transcript.positions Of.sylvanite_core.transcript.positions.tr transcript.positions_loop Of.sylvanite_core.transcript.positions_loop.tr
  refine A.bind (P := fun r k s => r.1.p.val ≤ 68 ∧ r.2.1.val.length ≤ l.val ∧
    68 * k ≤ 256 * l.val + 68 ∧ s ≤ l.val * (1543 * l.val + 4884) + 2) ?_ ?_
  · refine A.loop (fun y k s => y.1.p.val ≤ 68 ∧ y.2.1.val.length ≤ y.2.2.2.val ∧
      y.1.p.val + 68 * k ≤ x.p.val + 256 * y.2.2.2.val ∧ y.2.2.2.val ≤ l.val ∧
      s ≤ y.2.2.2.val * (1543 * l.val + 4884)) ?_ (by simpa)
    rintro ⟨y, v, b, j⟩ k s ⟨h1, h2, h3, h4, h5⟩
    dsimp only at *; unfold transcript.positions_loop.body Of.sylvanite_core.transcript.positions_loop.body.tr
    refine A.ite (fun g => A.arm ?_) fun g => A.arm (A.ok ?_)
    · have hj : j.val + 1 ≤ l.val := by scalar_tac
      have := Nat.mul_le_mul_right (1543 * l.val + 4884) hj
      rw [Nat.succ_mul] at this
      refine A.bindCall (fresh hb hZ y logn v h1) ?_
      rintro ⟨_ | c, y1⟩ k1 s1 e
      · refine A.arm (A.ok ?_)
        simp only [Nx] at *; omega
      · refine A.arm (A.bindCall (insert_sorted v c (by omega)) fun _ _ _ e1 =>
          A.step (LV.HAdd.hAdd _ _) W.op.cst1 fun t e2 => A.ok ?_)
        have e2 : t.val = j.val + 1 := e2
        simp only [Nx, e2]; rw [Nat.add_mul j.val 1, Nat.one_mul]; dsimp only at *; omega
    · have := Nat.mul_le_mul_right (1543 * l.val + 4884) h4
      simp only [Nx] at *; omega
  · rintro ⟨y, v, b⟩ k s h
    refine A.ite (fun _ => A.arm (A.ok ?_)) fun _ => A.arm (A.ok ?_) <;> simp only [OptP, true_and] at * <;> omega

omit hZ in
theorem Hint.sylvanite_core.transcript.positions (x : xof.Stream) (logn) (l : Usize) (hp : x.p.val ≤ 68) :
    B (_root_.sylvanite_core.transcript.positions _root_.sylvanite_core.xof.Stream.Insts.Sylvanite_coreXofXof x logn l)
      (Of.sylvanite_core.transcript.positions.tr _root_.sylvanite_core.xof.Stream.Insts.Sylvanite_coreXofXof (fun a => Tr.call (Of.sylvanite_core.xof.Stream.Insts.Sylvanite_coreXofXof.word.tr d a), fun a b => Tr.call (Of.sylvanite_core.xof.Stream.Insts.Sylvanite_coreXofXof.fill.tr d a b), ()) x logn l)
      (fun r => r.2.p.val ≤ 68 ∧ OptP (fun v => v.val.length ≤ l.val) r.1)
      ⟨l.val * (1543 * l.val + 4884) + 1024 * (64 * l.val / 17) + 1028, 8 * l.val + num(digestBytes + 24), 4 * (64 * l.val / 17) + 4,
        num(4 * digestBytes + 96) * (64 * l.val / 17) + num(4 * digestBytes + 96)⟩ :=
  ((Bound.positions (Z := 8 * l.val + num(digestBytes + 24)) hb (by omega) x logn l hp (by omega)).mono fun r k s h => by
    simp only [Cost.Le, cst]; exact ⟨⟨h.1, h.2.1⟩, by omega⟩).toB

end Sylvanite.Leak.Bound
