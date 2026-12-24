import Rust.Std.Spec
import Refine.Nunatak.Proof.Signer.Methods
import Refine.Nunatak.Proof.Signer.Shape
import Refine.Nunatak.Proof.Wipe
/-! # The bytes that Signer::write forms -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open nunatak (Abort)
variable {S : Setup} {I : In} {P : Got} {st st' : St} {x : nunatak.engine.Signer}
open nunatak.engine

theorem bytes_append (a b : List U8) : bytes (a ++ b) = bytes a ++ bytes b := List.map_append
theorem bytes_length (a : List U8) : (bytes a).length = a.length := List.length_map _
theorem words_out (mine : alloc.vec.Vec (alloc.vec.Vec U64)) (i : Usize) (hi : i.val < mine.val.length) (n : Usize)
    (hn : n.val = mine.val[i.val].val.length) (z : alloc.vec.Vec U8) (room : z.val.length + 8 * n.val ≤ Usize.max) :
    Signer.write_loop2_loop0 ⟨0#usize, n⟩ mine z i ⦃ z' => z'.val.length = z.val.length + 8 * n.val ∧
      bytes z'.val = bytes z.val ++ mine.val[i.val].val.flatMap fun w => le 8 w.val ⦄ := by
  unfold Signer.write_loop2_loop0
  refine range_loop _ n.val (fun j (s : alloc.vec.Vec U8) => s.val.length = z.val.length + 8 * j ∧
    bytes s.val = bytes z.val ++ (mine.val[i.val].val.take j).flatMap fun w => le 8 w.val) _ _ _ rfl (Nat.zero_le _)
    ⟨rfl, by simp⟩ ?_ ?_
  · rintro j it it' s hj next ⟨a, b⟩
    simp only [Signer.write_loop2_loop0.body, next, bind_tc_ok, uncurry]
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    simp only [Std.lift, bind_tc_ok]
    step as ⟨s', hs⟩
    refine ⟨_, rfl, by simp [hs, a]; omega, ?_⟩
    rw [hs, bytes_append, b, List.take_succ_eq_append_getElem (by omega), List.flatMap_append, List.append_assoc]
    simp only [List.flatMap_singleton, List.append_cancel_left_eq, hw, hv, Array.val_to_slice, u64_to_le]
  · rintro it s next ⟨a, b⟩
    simp only [Signer.write_loop2_loop0.body, next, bind_tc_ok, uncurry]
    exact (WP.spec_ok _).2 ⟨_, rfl, a, by rw [b, hn, List.take_length]⟩
theorem halves_out (mine : alloc.vec.Vec (alloc.vec.Vec U64)) (n : Usize) (hn : n.val = mine.val.length)
    (short : ∀ v ∈ mine.val, v.val.length ≤ 2 ^ 11) (z : alloc.vec.Vec U8) (room : z.val.length + 2 ^ 14 * n.val ≤ Usize.max) :
    Signer.write_loop2 ⟨0#usize, n⟩ mine z ⦃ z' => z'.val.length ≤ z.val.length + 2 ^ 14 * n.val ∧
      bytes z'.val = bytes z.val ++ mine.val.flatMap fun v => v.val.flatMap fun w => le 8 w.val ⦄ := by
  unfold Signer.write_loop2
  refine range_loop _ n.val (fun j (s : alloc.vec.Vec U8) => s.val.length ≤ z.val.length + 2 ^ 14 * j ∧
    bytes s.val = bytes z.val ++ (mine.val.take j).flatMap fun v => v.val.flatMap fun w => le 8 w.val) _ _ _ rfl (Nat.zero_le _)
    ⟨le_rfl, by simp⟩ ?_ ?_
  · rintro j it it' s hj next ⟨a, b⟩
    simp only [Signer.write_loop2.body, next, bind_tc_ok, uncurry]
    step as ⟨v, hv⟩
    have l := short v (hv ▸ List.getElem_mem _)
    refine WP.spec_bind (words_out mine j (by omega) v.len (by simp [hv]) s (by simp; omega)) fun s' ⟨c, d⟩ => ?_
    refine (WP.spec_ok _).2 ⟨_, rfl, by simp at c; omega, ?_⟩
    rw [d, b, List.take_succ_eq_append_getElem (by omega), List.flatMap_append, List.append_assoc, List.flatMap_singleton]
  · rintro it s next ⟨a, b⟩
    simp only [Signer.write_loop2.body, next, bind_tc_ok, uncurry]
    exact (WP.spec_ok _).2 ⟨_, rfl, a, by rw [b, hn, List.take_length]⟩
theorem room_spec (W : Words64) (mine : Slice (alloc.vec.Vec U64)) (few : mine.val.length ≤ 64)
    (short : ∀ v ∈ mine.val, v.val.length ≤ 2 ^ 11) (sizes : x.level_sizes.val.length = 5 ∧ ∀ n ∈ x.level_sizes.val, n.val ≤ 2 ^ 20) :
    Signer.room x mine ⦃ _ => True ⦄ := by
  have := room64 W
  have loop (a : Usize) (ha : a.val ≤ 2 ^ 10) : Signer.room_loop ⟨0#usize, mine.len⟩ mine a ⦃ r => r.val ≤ 2 ^ 21 ⦄ := by
    unfold Signer.room_loop
    refine range_loop _ mine.val.length (fun j (s : Usize) => s.val ≤ 2 ^ 10 + 2 ^ 14 * j) _ _ _ rfl (Nat.zero_le _) ha ?_ ?_
    · rintro j it it' s hj next h
      simp only [Signer.room_loop.body, next, bind_tc_ok, uncurry]
      step as ⟨v, hv⟩
      have l := short v (hv ▸ List.getElem_mem _)
      step as ⟨i, hi⟩
      step as ⟨k, hk⟩
      exact ⟨_, rfl, by simp at hi hk; omega⟩
    · rintro it s next h
      simp only [Signer.room_loop.body, next, bind_tc_ok, uncurry]
      exact (WP.spec_ok _).2 ⟨_, rfl, by omega⟩
  unfold Signer.room
  simp only [FIELD]
  step as ⟨a₁, h₁⟩; step as ⟨a₂, h₂⟩; step as ⟨a₃, h₃⟩; step as ⟨a₄, h₄⟩; step as ⟨a₅, h₅⟩; step as ⟨a₆, h₆⟩
  refine WP.spec_bind (loop a₆ (by omega)) fun r hr => ?_
  split
  · rename_i e
    have e' : x.levels_sent.val < 5 := by simp only [nunatak.params.LEVELS] at e; scalar_tac
    step as ⟨n, hn⟩
    have := sizes.2 n (hn ▸ List.getElem_mem _)
    step
  · exact (WP.spec_ok _).2 trivial
variable [nunatak.Ext] (W : Words64) (R : Serves S I) (M : Methods S I P) (f : Fixed S I P x)
include W R M f
theorem seal_spec (b b' : Bool) (z : alloc.vec.Vec U8) (mine) (ht : x.transcript.val.length < 2 ^ 39) (hz : z.val.length < 2 ^ 39)
    (hn : x.count_sent.val < 2 ^ 20) : sealBody x b b' z mine ⦃ r x' _ => ∃ y v n, r = .Ok y ∧
      bytes y.val = wrap S I I.me x.count_sent.val (bytes x.transcript.val) (bytes z.val) ∧ y.val.length = z.val.length + 32 ∧
      v.val = x.transcript.val ++ z.val ∧ n.val = x.count_sent.val + 1 ∧
      x' = { x with peer_ok := b, transcript := v, count_sent := n, ended := b' } ⦄ := by
  have := room64 W
  unfold sealBody
  refine WP.spec_bind (R.padName _ _) fun nm hnm => ?_
  refine WP.spec_bind (M.append _ _ (by omega) (by simp; omega)) fun v hv => ?_
  refine WP.spec_bind (M.key x f) fun k hk => ?_
  step as ⟨a, ha⟩
  refine WP.spec_bind (M.label "body" (by simp) _ I.me f.me) fun l hl => ?_
  refine WP.spec_bind (R.mac _ _ _) fun t ht' => ?_
  step as ⟨s, hs⟩
  have ls : s.val.length = 32 := by simp [hs]
  step as ⟨y, hy⟩
  refine WP.spec_bind (M.label "pad" (by simp) _ I.me f.me) fun l' hl' => ?_
  simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry]
  refine WP.spec_bind (M.pad _ _ _ _ I.me _ f.common (by simpa using hl')) fun u hu => ?_
  step as ⟨n, hn'⟩
  have e : bytes y.val = bytes z.val ++ bodyMac S I I.me (bytes x.transcript.val) (bytes z.val) := by
    rw [hy, hs, bodyMac, ← hk, ← hl]
    simp only [Array.val_to_slice, bytes_append, ht', deref_val, hv, ha]
  have ly : y.val.length = z.val.length + 32 := by simp [hy, ls]
  have e' : bytes u.val = wrap S I I.me x.count_sent.val (bytes x.transcript.val) (bytes z.val) := by
    rw [hu, wrap, padOf, ← f.sid, bytes_length, ← ly, ← e]
    rw [deref_val] at hnm
    rw [← hnm]; rfl
  refine ⟨_, v, n, rfl, e', ?_, by simpa using hv, hn', rfl⟩
  have := congrArg List.length hu
  have lu : u.val.length = y.slice.val.length := by simpa [bytes_length, xorWith, Mldsa.read] using this
  exact lu.trans ly
/-- The flag of the end that write sets. -/
def endsAt (x : nunatak.engine.Signer) : Bool :=
  !x.ended && decide (x.levels_sent.val = 5) && decide (x.peer_levels.val = 5) && x.peer_ok && x.swapped
theorem after_spec (first : Bool) (z : alloc.vec.Vec U8) (mine) (ht : x.transcript.val.length < 2 ^ 38)
    (hz : z.val.length < 2 ^ 38) (hn : x.count_sent.val < 2 ^ 20) : afterProofs x first z mine ⦃ r x' _ =>
      ∃ w : alloc.vec.Vec U8, bytes w.val = bytes z.val ++ flag (endsAt x) ++ (if endsAt x then .ofFn (S.mac
        (b32Bytes (I.seedC I.sid).exchangeMac) (labelOf "end" I.me) (bytes x.transcript.val ++ bytes z.val ++ [1])) else []) ∧
      if w.val.length = 5 ∧ first = false then r = .Ok w ∧ x' = { x with ended := x.ended || endsAt x }
      else ∃ y v n, r = .Ok y ∧ bytes y.val = wrap S I I.me x.count_sent.val (bytes x.transcript.val) (bytes w.val) ∧
        y.val.length = w.val.length + 32 ∧ v.val = x.transcript.val ++ w.val ∧ n.val = x.count_sent.val + 1 ∧
        x' = { x with transcript := v, count_sent := n, ended := x.ended || endsAt x } ⦄ := by
  have := room64 W
  have five : nunatak.params.LEVELS = 5#usize := by simp [nunatak.params.LEVELS]
  have last (w : alloc.vec.Vec U8) (e : Bool) (lw : w.val.length < 2 ^ 39) : (if w.len = 5#usize then
      if first then sealBody x x.peer_ok e w mine else ok (.Ok w, { x with peer_ok := x.peer_ok, ended := e }, mine)
      else sealBody x x.peer_ok e w mine) ⦃ r x' _ => if w.val.length = 5 ∧ first = false then r = .Ok w ∧ x' = { x with ended := e }
      else ∃ y v n, r = .Ok y ∧ bytes y.val = wrap S I I.me x.count_sent.val (bytes x.transcript.val) (bytes w.val) ∧
        y.val.length = w.val.length + 32 ∧ v.val = x.transcript.val ++ w.val ∧ n.val = x.count_sent.val + 1 ∧
        x' = { x with transcript := v, count_sent := n, ended := e } ⦄ := by
    have s := seal_spec W R M f x.peer_ok e w mine (by omega) lw hn
    split
    · rename_i a
      cases first
      · exact (WP.spec_ok _).2 (by simp only [WP.uncurry']; rw [if_pos ⟨by scalar_tac, trivial⟩]; simp)
      · exact WP.spec_mono s fun ⟨_, _, _⟩ h => by simp only [WP.uncurry'] at h ⊢; rw [if_neg (by simp)]; exact h
    · rename_i a
      exact WP.spec_mono s fun ⟨_, _, _⟩ h => by
        simp only [WP.uncurry'] at h ⊢; rw [if_neg fun z => a (by have := z.1; scalar_tac)]; exact h
  unfold afterProofs
  refine WP.spec_bind (Pₘ := fun r => r = (x.peer_ok, x.ended, z, endsAt x)) ?_ fun r hr => ?_
  · unfold endsAt
    rw [five]
    cases x.ended <;> cases x.peer_ok <;> simp <;> split_ifs <;> simp_all [UScalar.eq_equiv]
  subst hr
  simp only [uncurry]
  step as ⟨i, hi⟩
  step as ⟨z₁, h₁⟩
  have e₁ : bytes z₁.val = bytes z.val ++ flag (endsAt x) := by
    rw [h₁, bytes_append]; congr 1; cases h : endsAt x <;> simp [h] at hi <;> simp [bytes, flag, hi, Fin.ext_iff]
  have l₁ : z₁.val.length = z.val.length + 1 := by simp [h₁]
  cases h : endsAt x
  · simp only [Bool.false_eq_true, if_false, bind_tc_ok, uncurry, Bool.or_false, List.append_nil]
    exact WP.spec_mono (last z₁ _ (by omega)) fun ⟨_, _, _⟩ k => ⟨z₁, h ▸ e₁, k⟩
  simp only [if_true, bind_assoc_eq, Bool.or_true]
  refine WP.spec_bind (M.joined _ _ (by simp; omega)) fun v hv => ?_
  step as ⟨d, hd⟩
  refine WP.spec_bind (M.key x f) fun k hk => ?_
  step as ⟨a, ha⟩
  refine WP.spec_bind (M.label "end" (by simp) _ I.me f.me) fun l hl => ?_
  step as ⟨d', hd'⟩
  refine WP.spec_bind (R.mac _ _ _) fun t ht' => ?_
  step as ⟨s, hs⟩
  have ls : s.val.length = 32 := by simp [hs]
  step as ⟨y, hy⟩
  refine WP.spec_mono (last y _ (by simp [hy, ls]; omega)) fun ⟨_, _, _⟩ k => ⟨y, ?_, k⟩
  rw [h] at e₁
  rw [hy, bytes_append, e₁, hs, ← hk, ← hl]
  simp only [Array.val_to_slice, ht', ha, deref_val, hd', hd, hv, bytes_append, e₁, List.append_assoc]
  rfl

end Refine.Nunatak.Engine.Exchange
