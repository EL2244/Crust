import Sylvanite.Proof.Impl.ReduceTable
import Sylvanite.Proof.Impl.ReduceTrieSteps
/-! The steps of the table code are linear in the length of the string. -/
open Aeneas Aeneas.Std Result sylvanite_reduce sylvanite_core
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Sylvanite.Impl.Table
open Leak Trie

/-- No bound on allocations is meant here. -/
abbrev big : ℕ := 2 * Usize.max + 512

theorem push_steps (v : alloc.vec.Vec U8) (x) : Sm big (Prim.alloc.vec.Vec.push 1 v x) 1 :=
  .alloc (by unfold big; scalar_tac)

theorem extend_steps (v : alloc.vec.Vec U8) (s : Slice U8) : Sm big
    (Prim.alloc.vec.Vec.extend_from_slice 1 core.clone.CloneU8 (fun _ => [.op]) v s) (s.length + 1) :=
  (Sm.append (.alloc (by unfold big; scalar_tac)) (.flatMap fun _ _ => .op)).mono (by simp; omega)

theorem bytes_steps (w : Slice U64) (out : alloc.vec.Vec U8) (h : out.length + 8 * w.length ≤ Usize.max) :
    Sm big (Of.sylvanite_core.pack.words_to_bytes.tr w out) (27 * w.length + 27) := by
  have k := Pack.words_to_bytes_spec w out h
  unfold pack.words_to_bytes pack.words_to_bytes_loop at k
  unfold Of.sylvanite_core.pack.words_to_bytes.tr Of.sylvanite_core.pack.words_to_bytes_loop.tr
  refine (Sm.loop (c := 27) (fun p => w.length - p.2.val) (fun _ => True) k ?_ ?_ trivial).mono
    (by simp; omega)
  · rintro ⟨o, i⟩
    unfold Of.sylvanite_core.pack.words_to_bytes_loop.body.tr
    apply Sm.mono
    case h => repeat' first | exact Sm.op | exact Sm.see _ | exact push_steps .. | (with_reducible first | apply Sm.arm | apply Sm.call | apply Sm.pre | apply Sm.ite' | apply Sm.seq | apply Sm.uncurry) | intro _ _ | dsimp only
    decide
  · rintro ⟨o, i⟩ y - e
    dsimp only at e
    unfold pack.words_to_bytes_loop.body at e
    dsimp only at e
    split at e
    · iterate 24 obtain ⟨_, -, e⟩ := bind_eq_ok e
      obtain ⟨j, hj, e⟩ := bind_eq_ok e
      have := of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)) hj
      obtain ⟨⟩ := Result.ok_injective e
      exact ⟨trivial, by scalar_tac⟩
    · obtain ⟨⟩ := Result.ok_injective e

theorem lift_ok {α} {x a : α} (e : lift x = ok a) : a = x := (Result.ok_injective e).symm

theorem word_steps (x : U64) : Sm big (Of.sylvanite_reduce.table.word.tr x) 57 := by
  unfold Of.sylvanite_reduce.table.word.tr
  refine (Sm.op.seq (m := 56) fun s e => ?_)
  obtain rfl := lift_ok e
  exact (bytes_steps _ _ (by simp; scalar_tac)).call.mono (by simp)

theorem public_key_steps (b : Slice U8) : Sm big (Of.sylvanite_reduce.table.public_key.tr b) (b.length + 2) := by
  unfold Of.sylvanite_reduce.table.public_key.tr
  exact ((push_steps ..).seq fun _ _ => extend_steps ..).mono (by omega)

theorem private_key_steps (x) (b : Slice U8) : Sm big (Of.sylvanite_reduce.table.private_key.tr x b) (b.length + 59) := by
  unfold Of.sylvanite_reduce.table.private_key.tr
  refine ((push_steps ..).seq fun k hk => Sm.op.seq (m := b.length + 57) fun s e => ?_).mono (by omega)
  obtain rfl := lift_ok e
  have := of_spec (alloc.vec.Vec.push_spec _ _ (by simp; scalar_tac)) hk
  exact ((bytes_steps _ _ (by simp [this]; scalar_tac)).call.seq fun _ _ => extend_steps ..).mono
    (by simp; omega)

theorem get' {V} (t : trie.Trie V) (k) : Sm big (Of.sylvanite_reduce.trie.get.tr t k) (195 * k.length + 76) :=
  (get_steps t k).widen (by simp)
theorem set' {V} (t : trie.Trie V) (k v) :
    Sm big (Of.sylvanite_reduce.trie.set.tr t k v) (501 * k.length + 139) := (set_steps t k v).widen (by simp)

theorem live_steps (T k) : Sm big (Of.sylvanite_reduce.table.live.tr T k) (195 * k.length + 1778) := by
  unfold Of.sylvanite_reduce.table.live.tr
  refine ((get' ..).call.seq (m := 1700) fun o _ => ?_).mono (by omega)
  rcases o with _ | ⟨i, a⟩
  · exact (Sm.arm _ .op).mono (by omega)
  · refine (Sm.arm _ ((word_steps i).call.seq (m := 1640) fun v e => ?_)).mono (by omega)
    have := (of_spec (word_spec i) e).2
    refine ((get' ..).call.seq (m := 2) fun o _ => ?_).mono (by simp [Slice.length]; scalar_tac)
    cases o <;> exact Sm.arm _ .op

theorem answer_steps (T k p f) : Sm big (Of.sylvanite_reduce.table.answer.tr T k p f) (696 * k.length + 1923) := by
  unfold Of.sylvanite_reduce.table.answer.tr
  refine ((live_steps ..).call.seq (m := 501 * k.length + 143) fun o _ => ?_).mono
    (by simp [Slice.length]; scalar_tac)
  cases o
  · exact (Sm.arm _ ((set' ..).call.seq fun _ _ => .op)).mono (by omega)
  · exact (Sm.arm _ .op).mono (by omega)

theorem hash_steps (T) (b : Slice U8) (f) (h : b.length < 2 ^ 31) :
    (Of.sylvanite_reduce.table.hash.tr T b f).length ≤ 697 * b.length + 2625 := by
  unfold Of.sylvanite_reduce.table.hash.tr
  refine (((public_key_steps b).call.seq (m := 696 * b.length + 2621) fun k e => ?_).mono (by omega)).1
  have := (of_spec (public_key_spec b h) e).2
  exact (answer_steps ..).call.mono (by omega)

theorem private_steps (T) (b : Slice U8) (f) (h : b.length < 2 ^ 31) :
    (Of.sylvanite_reduce.table.private.tr T b f).length ≤ 697 * b.length + 8250 := by
  unfold Of.sylvanite_reduce.table.private.tr
  refine (((private_key_steps _ b).call.seq (m := 696 * b.length + 8189) fun k e => ?_).mono (by omega)).1
  have := (of_spec (private_key_spec _ b h) e).2
  exact (answer_steps ..).call.mono (by omega)

theorem put_steps (T) (b : Slice U8) (f) (h : b.length < 2 ^ 31) :
    (Of.sylvanite_reduce.table.put.tr T b f).length ≤ 502 * b.length + 647 := by
  unfold Of.sylvanite_reduce.table.put.tr
  refine (((public_key_steps b).call.seq (m := 501 * b.length + 643) fun k e => ?_).mono (by omega)).1
  have := (of_spec (public_key_spec b h) e).2
  exact ((set' ..).call.seq fun _ _ => .op).mono (by omega)

theorem mark_steps (T) : (Of.sylvanite_reduce.table.mark.tr T).length ≤ 2 := by
  unfold Of.sylvanite_reduce.table.mark.tr
  exact (Sm.op.seq (A := 0) fun _ _ => .op).1

theorem undo_steps (T) : (Of.sylvanite_reduce.table.undo.tr T).length ≤ 4210 := by
  unfold Of.sylvanite_reduce.table.undo.tr
  refine (((word_steps _).call.seq (m := 4151) fun k e => ?_).mono (by omega)).1
  have := (of_spec (word_spec _) e).2
  exact ((set' ..).call.seq fun _ _ => Sm.op.seq fun _ _ => .op).mono (by omega)

theorem is_public_steps (b) : (Of.sylvanite_reduce.publish.is_public.tr b).length ≤ 9 := by
  refine (?_ : Sm 0 _ _).1
  unfold Of.sylvanite_reduce.publish.is_public.tr
  apply Sm.mono
  case h => repeat' first | exact Sm.op | exact Sm.see _ | (with_reducible first | apply Sm.arm | apply Sm.call | apply Sm.pre | apply Sm.ite' | apply Sm.seq | apply Sm.uncurry) | intro _ _ | dsimp only
  decide

end Sylvanite.Impl.Table
