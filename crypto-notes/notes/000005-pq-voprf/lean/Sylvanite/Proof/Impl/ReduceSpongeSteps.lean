import Sylvanite.Proof.Impl.ReduceSponge
import Sylvanite.Proof.Impl.ReduceTrieSteps
/-! The steps of the simulator code are linear in the depth limit. -/
open Aeneas Aeneas.Std Result sylvanite_reduce
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Sylvanite.Cost.Sim
open Impl Impl.Trie Impl.Table Leak

abbrev Big : ℕ := 8 * Usize.max + 512

theorem push_steps {T sz} (h : sz ≤ 8) (v : alloc.vec.Vec T) (x) :
    Sm Big (Prim.alloc.vec.Vec.push sz v x) 1 :=
  .alloc ((Nat.mul_le_mul_left _ h).trans (by have := v.property; unfold Big; omega))

theorem extend_steps {T sz} (h : sz ≤ 8) (c) (s : Slice T) : Sm Big
    (Prim.alloc.vec.Vec.extend_from_slice sz c (fun _ => [.op]) (alloc.vec.Vec.new T) s) (1 + s.length) :=
  ((Sm.alloc ((Nat.mul_le_mul_left _ h).trans (by have := s.property; simp [Big]; omega))).append
    (Sm.flatMap fun _ _ => .op)).mono (by simp)

theorem key_steps (w : Slice U64) (h : 8 * w.length ≤ Usize.max) :
    Sm Big (Of.sylvanite_reduce.sponge.key.tr w) (27 * w.length + 29) := by
  unfold Of.sylvanite_reduce.sponge.key.tr Of.sylvanite_core.pack.words_to_bytes.tr
    Of.sylvanite_core.pack.words_to_bytes_loop.tr
  refine (Sm.loop' (c := 27) (fun p => w.length - p.2.val) (fun p => p.1.val.length = 8 * p.2.val)
    ?_ ?_ (by simp)).call.mono (by simp; omega)
  · rintro ⟨o, i⟩
    unfold Of.sylvanite_core.pack.words_to_bytes_loop.body.tr
    apply Sm.mono
    case h => repeat' first | exact Sm.op | exact Sm.see _ | exact push_steps (by decide) .. | (with_reducible first | apply Sm.arm | apply Sm.call | apply Sm.pre | apply Sm.ite' | apply Sm.seq | apply Sm.uncurry) | intro _ _ | dsimp only
    decide
  · rintro ⟨o, i⟩ h
    dsimp only at h ⊢
    unfold sylvanite_core.pack.words_to_bytes_loop.body
    dsimp only
    split
    · step* <;> simp_all <;> scalar_tac
    · simp

theorem unpad_steps (b : Slice U8) (hb : 136 ≤ b.length) :
    Sm Big (Of.sylvanite_reduce.sponge.unpad.tr b) (b.length + 1000) := by
  have tail : ∀ j : Usize, j.val ≤ b.length → Sm Big (Tr.seq (Prim.core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeUsizeSlice U8) b ⟨0#usize, j⟩) (core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeUsizeSlice U8) b ⟨0#usize, j⟩) fun s =>
      Tr.seq (Prim.alloc.vec.Vec.extend_from_slice 1 core.clone.CloneU8 (fun _ => [.op])
        (alloc.vec.Vec.new U8) s) (alloc.vec.Vec.extend_from_slice core.clone.CloneU8
        (alloc.vec.Vec.new U8) s) fun _ => [.op]) (b.length + 3) := fun j hj => by
    refine ((Sm.see _).seq (m := b.length + 2) fun s e => ?_).mono (by omega)
    have : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) b
      ⟨0#usize, j⟩ ⦃ s => s.length ≤ b.length ⦄ := by step*
    have := of_spec this e
    exact ((extend_steps (by decide) _ s).seq fun _ _ => .op).mono (by omega)
  unfold Of.sylvanite_reduce.sponge.unpad.tr
  refine (Sm.op.seq (m := b.length + 999) fun j e => ?_).mono (by omega)
  have hj : j.val = b.length - 1 := of_spec (P := fun j => j.val = b.length - 1) (by step*) e
  refine ((Sm.see _).seq (m := b.length + 998) fun i _ => .ite (fun _ => ?_) fun _ => ?_).mono (by omega)
  · refine (Sm.arm _ (Sm.op.seq (m := b.length + 990) fun j1 e => ?_)).mono (by omega)
    have h1 : j1.val = b.length - 2 := of_spec (P := fun j => j.val = b.length - 2) (by step*) e
    have inv : ∀ r : Usize, r.val < b.length → sponge.unpad_loop.body b b.len r ⦃ o =>
        (∀ y, o = .cont y → y.val < b.length ∧ y.val + 136 - b.length < r.val + 136 - b.length) ∧
        ∀ y, o = .done y → y.val < b.length ⦄ := fun r hr => by
      unfold sponge.unpad_loop.body
      step*
      all_goals simp; scalar_tac
    have lp : Sm Big (Of.sylvanite_reduce.sponge.unpad_loop.tr b b.len j1) (137 * 7) := by
      unfold Of.sylvanite_reduce.sponge.unpad_loop.tr
      refine (Sm.loop' (c := 7) (fun r => r.val + 136 - b.length) (fun r => r.val < b.length) ?_
        (fun r hr => WP.spec_mono (inv r hr) fun _ h => h.1) (by omega)).mono (by omega)
      intro r
      unfold Of.sylvanite_reduce.sponge.unpad_loop.body.tr
      apply Sm.mono
      case h => repeat' first | exact Sm.op | exact Sm.see _ | exact push_steps (by decide) .. | (with_reducible first | apply Sm.arm | apply Sm.call | apply Sm.pre | apply Sm.ite' | apply Sm.seq | apply Sm.uncurry) | intro _ _ | dsimp only
      decide
    refine (lp.seq (m := b.length + 5) fun j2 e => ?_).mono (by omega)
    have h2 : j2.val < b.length := of_spec (P := fun j => j.val < b.length)
      (Std.loop.spec_decr_nat (fun r => r.val + 136 - b.length) (fun r => r.val < b.length) _ _ j1
        (fun r hr => WP.spec_mono (inv r hr) fun o h => by
          cases o; exacts [h.1 _ rfl, h.2 _ rfl]) (by omega)) e
    exact ((Sm.see _).seq (m := b.length + 4) fun _ _ => .ite
      (fun _ => (Sm.arm _ (tail j2 h2.le)).mono (by omega))
      fun _ => (Sm.arm _ .op).mono (by omega)).mono (by omega)
  · exact (Sm.arm _ (.ite (n := b.length + 4) (fun _ => (Sm.arm _ (tail j (by omega))).mono (by omega))
      fun _ => (Sm.arm _ .op).mono (by omega))).mono (by omega)

theorem longer_steps (n : sponge.Node) (x) (h : n.path.length + 17 ≤ Usize.max) :
    Sm Big (Of.sylvanite_reduce.sponge.longer.tr n x) (n.path.length + 127) := by
  have ld : n.path.deref.length = n.path.val.length := congrArg List.length (dval _)
  unfold Of.sylvanite_reduce.sponge.longer.tr Of.sylvanite_reduce.sponge.longer_loop.tr
  refine ((extend_steps le_rfl _ _).seq (m := 126) fun p e => ?_).mono (by scalar_tac)
  have hp := of_spec (extend_u64 n.path.deref) e
  replace hp := congrArg List.length hp
  refine (Sm.loop' (c := 7) (fun p => 17 - p.2.val)
    (fun q => q.1.val.length = n.path.val.length + q.2.val) ?_ ?_ (by scalar_tac)).mono (by simp)
  · rintro ⟨o, i⟩
    unfold Of.sylvanite_reduce.sponge.longer_loop.body.tr
    apply Sm.mono
    case h => repeat' first | exact Sm.op | exact Sm.see _ | exact push_steps (by decide) .. | (with_reducible first | apply Sm.arm | apply Sm.call | apply Sm.pre | apply Sm.ite' | apply Sm.seq | apply Sm.uncurry) | intro _ _ | dsimp only
    decide
  · rintro ⟨o, i⟩ h
    dsimp only at h ⊢
    unfold sponge.longer_loop.body
    split
    · step*; simp_all; scalar_tac
    · simp

theorem whole_len {x : Arr} {s} (e : Std.lift x.to_slice = ok s) : s.length = 25 := by
  cases Result.ok_injective e; simp
theorem cap_len {x : Arr} {s} (e : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeUsizeSlice U64)) x ⟨17#usize, 25#usize⟩ = ok s) : s.length = 8 :=
  of_spec (P := fun s => s.length = 8) (by step*) e
theorem key_len {w : Slice U64} {k} (h : 8 * w.length ≤ Usize.max) (e : sponge.key w = ok k) :
    k.length = 8 * w.length ∧ k.deref.length = 8 * w.length :=
  ⟨(of_spec (key_spec w h) e).2, (congrArg List.length (dval k)).trans (of_spec (key_spec w h) e).2⟩

theorem grow_steps (s p y) : Sm Big (Of.sylvanite_reduce.sponge.grow.tr s p y) 33000 := by
  unfold Of.sylvanite_reduce.sponge.grow.tr
  refine .ite (fun _ => (Sm.arm _ ((Sm.see _).seq (m := 32900) fun w e => ?_)).mono (by decide))
    fun _ => (Sm.arm _ .op).mono (by decide)
  have := cap_len e
  refine ((key_steps w (by scalar_tac)).call.seq (m := 32500) fun k e => ?_).mono (by omega)
  have := key_len (by scalar_tac) e
  exact (((set_steps ..).widen (Nat.le_add_left ..)).call.seq fun _ _ => .op).mono (by omega)

theorem start_steps (d) : Sm Big (Of.sylvanite_reduce.sponge.start.tr d) 34000 := by
  have rep : Sm Big (Prim.Array.repeat 25#usize 0#u64) 25 :=
    ⟨by decide, fun e he => by rw [List.eq_of_mem_replicate he]; trivial⟩
  unfold Of.sylvanite_reduce.sponge.start.tr
  apply Sm.mono
  case h => repeat' first | exact Sm.op | exact grow_steps .. | exact (Sm.alloc (A := 512) (by decide)).widen (Nat.le_add_left ..) | exact rep | (with_reducible first | apply Sm.call | apply Sm.pre | apply Sm.seq) | intro _ _ | dsimp only
  decide

theorem record_steps (s x y) : Sm Big (Of.sylvanite_reduce.sponge.record.tr s x y) 204000 := by
  unfold Of.sylvanite_reduce.sponge.record.tr
  refine (Sm.op.seq (m := 203000) fun w e => ?_).mono (by decide)
  have := whole_len e
  refine ((key_steps w (by scalar_tac)).call.seq (m := 202000) fun k e => ?_).mono (by omega)
  have := key_len (by scalar_tac) e
  refine (((set_steps ..).widen (Nat.le_add_left ..)).call.seq (m := 101500) fun _ _ => ?_).mono (by omega)
  refine (Sm.op.seq (m := 101400) fun w e => ?_).mono (by decide)
  have := whole_len e
  refine ((key_steps w (by scalar_tac)).call.seq (m := 100500) fun k e => ?_).mono (by omega)
  have := key_len (by scalar_tac) e
  exact (((set_steps ..).widen (Nat.le_add_left ..)).call.seq fun _ _ => .op).mono (by omega)

theorem extend_steps' (s x y p) : Sm Big (Of.sylvanite_reduce.sponge.extend.tr s x y p) 238000 := by
  unfold Of.sylvanite_reduce.sponge.extend.tr
  exact ((record_steps ..).call.seq fun _ _ => (grow_steps ..).call).mono (by decide)

theorem back_steps (s y) : Sm Big (Of.sylvanite_reduce.sponge.back.tr s y) 41000 := by
  unfold Of.sylvanite_reduce.sponge.back.tr
  refine (Sm.op.seq (m := 40900) fun w e => ?_).mono (by decide)
  have := whole_len e
  refine ((key_steps w (by scalar_tac)).call.seq (m := 40000) fun k e => ?_).mono (by omega)
  have := key_len (by scalar_tac) e
  refine (((get_steps ..).widen (Nat.le_add_left ..)).call.seq (m := 2) fun o _ => ?_).mono (by omega)
  cases o <;> exact Sm.arm _ .op

theorem probe_steps {l s t} (h : Rep l s t) (hl : 136 * l ≤ Usize.max) (x) :
    Sm Big (Of.sylvanite_reduce.sponge.probe.tr s x) (55000 + 612 * l) := by
  unfold Of.sylvanite_reduce.sponge.probe.tr
  refine (Sm.op.seq (m := 54900 + 612 * l) fun w e => ?_).mono (by omega)
  have := whole_len e
  refine ((key_steps w (by scalar_tac)).call.seq (m := 54000 + 612 * l) fun k e => ?_).mono (by omega)
  have := key_len (by scalar_tac) e
  refine (((get_steps ..).widen (Nat.le_add_left ..)).call.seq (m := 14500 + 612 * l) fun o _ => ?_).mono (by omega)
  rcases o with _ | y
  swap; · exact (Sm.arm _ .op).mono (by omega)
  refine (Sm.arm _ ((Sm.see _).seq (m := 14400 + 612 * l) fun w e => ?_)).mono (by omega)
  have := cap_len e
  have hw : w.val = x.val.slice 17 25 := of_spec (P := fun s => s.val = x.val.slice 17 25) (by step*) e
  refine ((key_steps w (by scalar_tac)).call.seq (m := 14000 + 612 * l) fun k e => ?_).mono (by omega)
  have := key_len (by scalar_tac) e
  have hk := (of_spec (key_spec w (by scalar_tac)) e).1
  refine (((get_steps ..).widen (Nat.le_add_left ..)).call.seq (m := 1300 + 612 * l) fun o e => ?_).mono (by omega)
  rcases o with _ | n
  · exact (Sm.arm _ .op).mono (by omega)
  have g := h.nodes (ofArr x).2
  have e' := of_spec (getB _ _) e
  rw [dval, hk, hw, wordsV_cap] at e'
  rw [← e'] at g
  generalize f : t.nodes.find? _ = on at g
  cases g; rename_i m g
  have d : m.path.length < l := (of_decide_eq_true (List.find?_some (p := near l _) f)).2
  have ln : n.path.val.length = 17 * m.path.length := by
    simpa [wordsV, length_flat] using congrArg List.length g.1
  refine (Sm.arm _ ((longer_steps n x (by scalar_tac)).call.seq (m := 1100 + 595 * l)
    fun p e => ?_)).mono (by scalar_tac)
  have lp : p.deref.length = n.path.val.length + 17 := by
    have := of_spec (longer_spec n x (by scalar_tac)) e
    simpa [wordsV] using congrArg List.length this
  refine ((key_steps _ (by scalar_tac)).call.seq (m := 1010 + 136 * l) fun v e => ?_).mono (by omega)
  have := key_len (by scalar_tac) e
  exact ((unpad_steps _ (by omega)).call.seq fun _ _ => .op).mono (by omega)

end Sylvanite.Cost.Sim
