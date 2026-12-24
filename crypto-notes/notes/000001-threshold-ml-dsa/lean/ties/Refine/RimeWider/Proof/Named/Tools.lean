import Refine.RimeWider.Proof.Desk.Tools
import Refine.RimeWider.Proof.Dealer.Keys
/-! # Heads, and values without them -/
noncomputable section
namespace Refine.RimeWider.Heads
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open Desks (firstN firstN_succ firstN_all blame_cases valueOf_get owned_get owned_length signer_get need_pos need_neg ok_bind err_bind)
open Dealer (slice_to slice_from vec_from)

theorem HEAD_val : named.HEAD = 19#usize := by unfold named.HEAD; rfl
theorem LONG_val : named.LONG_HEAD = 67#usize := by unfold named.LONG_HEAD; rfl
theorem COMMIT_val : named.COMMIT = 1#u8 := by unfold named.COMMIT; rfl
theorem REVEAL_val : named.REVEAL = 2#u8 := by unfold named.REVEAL; rfl
theorem FLAG_val : named.FLAG = 3#u8 := by unfold named.FLAG; rfl
theorem RESPOND_val : named.RESPOND = 4#u8 := by unfold named.RESPOND; rfl
/-- The two lengths of what a head holds after the step and the sender. -/
class Small (n : Usize) : Prop where le : n.val ≤ 64
instance : Small 16#usize := ⟨by decide⟩
instance : Small 64#usize := ⟨by decide⟩
theorem head_len (s j : ℕ) (x : Bytes) : (head s j x).length = 3 + x.length := by simp [head]; omega
theorem head_size (s j : ℕ) {n : Usize} (a : Array U8 n) : (head s j (bytes a.val)).length = 3 + n.val := by
  rw [head_len, bytes_length]; simp
theorem head_length (s j : ℕ) (a : Array U8 16#usize) : (head s j (bytes a.val)).length = 19 := head_size s j a
theorem long_length (s j : ℕ) (a : Array U8 64#usize) : (head s j (bytes a.val)).length = 67 := head_size s j a
theorem front_spec (d : Array U8 64#usize) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeToUsizeSlice U8)) d ⟨16#usize⟩ ⦃ s => s.val = d.val.take 16 ⦄ := by
  simp only [core.array.Array.index, core.ops.index.IndexSlice]
  exact spec_mono (slice_to d.to_slice 16#usize (by simp)) fun s es => by rw [es, to_slice_val]; rfl
theorem head_spec (s : U8) (j : U16) {n : Usize} [k : Small n] (nm : Array U8 n) :
    named.head s j nm.to_slice ⦃ (Same · (head s.val j.val (bytes nm.val))) ⦄ := by
  have big := usize_big
  have k := k.le
  unfold named.head
  step as ⟨o, eo⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (extend_spec _ _ (by simp [eo]; omega)) fun o1 e1 => spec_mono (extend_spec _ _ (by simp [e1, eo]; omega)) fun o2 e2 => ?_
  rw [Same, e2, e1, eo, bytes_append, bytes_append, to_slice_val, to_slice_val, u16_to_le, head, le_one]
  rfl
theorem headed_spec (s : U8) (j : U16) {n : Usize} [k : Small n] (nm : Array U8 n) (body : alloc.vec.Vec U8) {m : Bytes}
    (e : Same body m) (h : m.length < 2 ^ 31) :
    named.headed s j nm.to_slice body.deref ⦃ (Same · (head s.val j.val (bytes nm.val) ++ m)) ⦄ := by
  have big := usize_big
  have k' := k.le
  unfold named.headed
  refine spec_bind (head_spec s j nm) fun o eo => ?_
  have l1 := Dealer.same_length eo
  have l2 := Dealer.same_length e
  rw [head_size] at l1
  refine spec_mono (extend_spec _ _ (by rw [deref_val]; omega)) fun v ev => ?_
  rw [Same, ev, bytes_append, deref_val, eo, e]
theorem sent_spec (s : U8) (j : U16) {n : Usize} [Small n] (nm : Array U8 n) (body : alloc.vec.Vec U8) {m : Bytes}
    (e : Same body m) (h : m.length < 2 ^ 31) :
    named.sent s j nm.to_slice body ⦃ (Same · (head s.val j.val (bytes nm.val) ++ m)) ⦄ := by
  simp only [named.sent, wipe.Wiped.new, bind_tc_ok]
  exact headed_spec s j nm body e h
theorem begins_spec (m : Slice U8) (v : alloc.vec.Vec U8) {h : Bytes} (e : Same v h) :
    named.begins m v.deref ⦃ b => b = true ↔ h <+: bytes m.val ⦄ := by
  have l : h.length = v.deref.len.val := by rw [← Dealer.same_length e]; simp
  unfold named.begins
  dsimp only
  split <;> rename_i c
  · refine spec_bind (slice_to m _ (by scalar_tac)) fun s es => ?_
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice.index, bind_tc_ok]
    rw [slice_eq, spec_ok, decide_eq_true_eq, ← bytes_inj, es, deref_val, e, bytes_take, List.prefix_iff_eq_take, l, eq_comm]
  · exact (spec_ok _).2 ⟨nofun, fun k => absurd k.length_le (by rw [l, bytes_length]; scalar_tac)⟩
/-- What follows a head. -/
theorem after_spec (b : Slice U8) {h : Bytes} (n : Usize) (l : h.length = n.val) (p : h <+: bytes b.val) : core.slice.index.Slice.index
    (core.slice.index.SliceIndexRangeFromUsizeSlice U8) b ⟨n⟩ ⦃ s => bytes s.val = (bytes b.val).drop h.length ⦄ := by
  refine spec_mono (slice_from b _ ?_) fun s es => by rw [es, bytes_drop, l]
  have := p.length_le
  rwa [l, bytes_length] at this
theorem rest_spec (b : Slice U8) {h : Bytes} (l : h.length = 19) (p : h <+: bytes b.val) : core.slice.index.Slice.index
    (core.slice.index.SliceIndexRangeFromUsizeSlice U8) b ⟨named.HEAD⟩ ⦃ s => bytes s.val = (bytes b.val).drop h.length ⦄ :=
  after_spec b _ (by rw [l, HEAD_val]; rfl) p
theorem later_spec (b : Slice U8) {h : Bytes} (l : h.length = 67) (p : h <+: bytes b.val) : core.slice.index.Slice.index
    (core.slice.index.SliceIndexRangeFromUsizeSlice U8) b ⟨named.LONG_HEAD⟩ ⦃ s => bytes s.val = (bytes b.val).drop h.length ⦄ :=
  after_spec b _ (by rw [l, LONG_val]; rfl) p

theorem lists_spec (b : Slice U8) (n : Usize) (i : U16) (d : Array U8 64#usize) (hn : n.val ≤ 64) : named.lists b n i d ⦃ c =>
    let S := setOf (num (bytes b.val) 19 8); let m := (members S).idxOf i.val
    c = true ↔ 27 + 64 * n.val ≤ (bytes b.val).length ∧ i.val ∈ S ∧ m < n.val ∧ part (bytes b.val) (27 + 64 * m) 64 = bytes d.val ⦄ := by
  have big := usize_big
  unfold named.lists
  rw [HEAD_val, bytes_length]
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  split <;> rename_i c
  · exact (spec_ok _).2 ⟨nofun, fun k => absurd k.1 (by scalar_tac)⟩
  have long : 27 + 64 * n.val ≤ b.val.length := by scalar_tac
  simp only [lift, bind_tc_ok, Array.to_slice_mut, and_iff_right long]
  step as ⟨i4, e4⟩
  refine spec_bind (AllLive.Tie.slice_range b _ i4 (by simp; omega) (by omega)) fun s es => ?_
  have es : s.val = (b.val.drop 19).take 8 := by rw [es, show i4.val - (19#usize).val = 8 by simp; omega]; rfl
  have ls : s.val.length = 8 := by rw [es, List.length_take, List.length_drop]; omega
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ s (by simp [ls])) fun t et => ?_
  subst et
  generalize hw : Array.from_slice (Array.repeat 8#usize 0#u8) t = w
  have ew : (core.num.U64.from_le_bytes w).val = num (bytes b.val) 19 8 := by
    rw [u64_from_le, ← hw, Array.from_slice_val _ _ (by simp [ls]), es, bytes_take, bytes_drop]; rfl
  generalize core.num.U64.from_le_bytes w = S at ew
  rw [← ew]
  refine spec_bind (place_spec S i) fun p ep => spec_bind (has_spec S i) fun h eh => ?_
  split <;> rename_i k
  swap
  · exact (spec_ok _).2 ⟨nofun, fun x => absurd (eh.2 x.1) k⟩
  have mem := eh.1 k
  rw [← idxOf_members mem] at ep
  rw [← ep, and_iff_right mem]
  split <;> rename_i k'
  · exact (spec_ok _).2 ⟨nofun, fun x => absurd x.1 (by scalar_tac)⟩
  have pn : p.val < n.val := by scalar_tac
  rw [and_iff_right pn]
  step as ⟨j1, a1⟩
  step as ⟨j2, a2⟩
  step as ⟨j3, a3⟩
  step as ⟨j4, a4⟩
  refine spec_bind (AllLive.Tie.slice_range b j3 j4 (by omega) (by omega)) fun s' es' => ?_
  simp only [AllLive.Tie.array_full, bind_tc_ok, slice_eq, spec_ok]
  refine decide_eq_true_iff.trans ?_
  rw [← bytes_inj, es', to_slice_val, bytes_take, bytes_drop,
    show j4.val - j3.val = 64 by omega, show j3.val = 27 + 64 * p.val by omega]
  rfl

theorem bodies_spec (st : U8) (signers : Slice U16) {n : Usize} [small : Small n] (nm : Array U8 n) (vs : Values) {S : Parties}
    (hs : nats signers.val = members S) (h0 : 0 ∉ members S) (hl : vs.val.length = (members S).length) :
    named.bodies st signers nm.to_slice vs ⦃ (Gives (owned ·.val = ·) · (bodiesOf st.val S (bytes nm.val) (owned vs.val))) ⦄ := by
  have ls : signers.val.length = (members S).length := by rw [← nats_length, hs]
  have big := usize_big
  have sm := small.le
  have ln : (bytes nm.val).length = n.val := by rw [bytes_length]; simp
  have all : named.all_begin st signers nm.to_slice vs
      ⦃ b => b = true ↔ ∀ j ∈ members S, head st.val j (bytes nm.val) <+: valueOf S (owned vs.val) j ⦄ := by
    unfold named.all_begin named.all_begin_loop
    refine spec_mono (all_loop _ (fun m => head st.val (members S)[m]! (bytes nm.val) <+: (owned vs.val)[m]!) _ _ _ (by simp)
      ?_ ?_) fun b hb => ?_
    · intro m it it' f _ hm e
      have hm : m.val < vs.val.length := by simpa using hm
      unfold named.all_begin_loop.body
      simp only [e, bind_tc_ok]
      step as ⟨v, hv⟩
      step as ⟨i, hi⟩
      refine spec_bind (head_spec _ _ _) fun o eo => spec_bind (begins_spec _ o eo) fun b hb => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [Bool.and_eq_true, hb, deref_val, owned_get _ hm, hv, hi, signer_get hs (by omega) (by omega), getElem!_pos (members S) _ (by omega)]
    · intro it it' f e
      simp only [named.all_begin_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 rfl
    · rw [hb]
      refine ⟨fun k j hj => ?_, fun k => ⟨rfl, fun m _ hm => ?_⟩⟩
      · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hj
        have := k.2 m (by simp) (by simpa [hl] using hm)
        rwa [getElem!_pos (members S) m hm, ← valueOf_get S _ hm] at this
      · have hm : m < (members S).length := by simpa [hl] using hm
        rw [getElem!_pos (members S) m hm, ← valueOf_get S _ hm]; exact k _ (List.getElem_mem hm)
  have bare (len : Usize) : named.bare signers vs len
      ⦃ j => j.val = ((members S).find? fun i => (valueOf S (owned vs.val) i).length = len.val).getD 0 ⦄ := by
    unfold named.bare named.bare_loop
    refine index_loop _ (fun n (f : U16) => f.val = firstN (members S) (fun i => (valueOf S (owned vs.val) i).length = len.val) n)
      _ _ _ _ (by simp) rfl ?_ ?_
    · intro j it it' f hj e hf
      have hj : j.val < vs.val.length := by simpa using hj
      have hm : j.val < (members S).length := hl ▸ hj
      unfold named.bare_loop.body
      simp only [e, bind_tc_ok, uncurry_apply_pair]
      rw [firstN_succ h0 _ hm, ← hf, valueOf_get S _ hm, owned_get _ hj, bytes_length]
      split <;> rename_i c
      · step as ⟨v, hv⟩
        rw [← hv]
        split <;> rename_i d
        · step as ⟨f', hf'⟩
          exact ⟨_, rfl, by rw [if_pos (by scalar_tac), if_pos (by scalar_tac), hf', signer_get hs (by omega) hm]⟩
        · exact (spec_ok _).2 ⟨_, rfl, by rw [if_pos (by scalar_tac), if_neg (by scalar_tac)]; scalar_tac⟩
      · exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (by scalar_tac)]⟩
    · intro it it' f e hf
      unfold named.bare_loop.body
      simp only [e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by rw [hf, firstN_all _ _ (by simp [hl])]⟩
  unfold named.bodies bodiesOf
  refine spec_bind all fun b hb => ?_
  split <;> rename_i c
  swap
  · rw [need_neg (mt hb.2 c), err_bind]; exact (spec_ok _).2 rfl
  have heads := hb.1 c
  rw [need_pos heads, ok_bind, ln]
  refine spec_bind (Pₘ := fun p : Usize => p.val = 3 + n.val) (spec_mono (Usize.add_spec (by simp; omega)) fun p ep => by simpa using ep)
    fun len el => ?_
  rw [← el]
  refine spec_bind (bare len) fun j hj => ?_
  rcases blame_cases (P := fun i => (valueOf S (owned vs.val) i).length ≠ len.val) h0 (by simp) hj with ⟨a, e, -⟩ | ⟨a, e⟩
  swap
  · rw [if_pos (by scalar_tac), e, err_bind]; exact (spec_ok _).2 (by rw [Gives, why, hj])
  rw [if_neg (by scalar_tac), e, ok_bind]
  unfold named.bodies_loop
  refine spec_bind (index_loop _ (fun n (o : alloc.vec.Vec (alloc.vec.Vec U8)) => owned o.val = ((owned vs.val).take n).map (·.drop len.val))
    (fun o : alloc.vec.Vec (alloc.vec.Vec U8) => owned o.val = (owned vs.val).map (·.drop len.val)) _ _ _ (by simp) (by simp [owned]) ?_ ?_) fun o ho => (spec_ok _).2 ho
  · intro m it it' o hm e ho
    have hm : m.val < vs.val.length := by simpa using hm
    have hm' : m.val < (members S).length := hl ▸ hm
    have lo : o.val.length = m.val := by
      rw [← owned_length, ho, List.length_map, List.length_take, owned_length]; omega
    have long := (heads _ (List.getElem_mem hm')).length_le
    rw [head_size, ← el, valueOf_get S _ hm', owned_get _ hm, bytes_length] at long
    unfold named.bodies_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨v, hv⟩
    refine spec_bind (vec_from v _ (by rw [hv]; exact long)) fun s es => spec_bind (to_vec_spec s) fun w ew => ?_
    step as ⟨o', eo⟩
    refine ⟨_, rfl, ?_⟩
    rw [eo, List.take_succ_eq_append_getElem (by rw [owned_length]; exact hm), List.map_append, ← ho, ← getElem!_pos, owned_get _ hm]
    simp [owned, ew, es, hv, bytes_drop]
  · intro it it' o e ho
    simp only [named.bodies_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [ho, List.take_of_length_le (by simp [owned_length])]⟩
theorem bodies_length {st : ℕ} {S : Parties} {x : Bytes} {v w : List Bytes} (h : bodiesOf st S x v = .ok w) : w.length = v.length := by
  unfold bodiesOf at h
  cases e : need (∀ j ∈ members S, head st j x <+: valueOf S v j) .nobody <;> rw [e] at h
  · cases h
  cases e' : blame (members S) fun j => (valueOf S v j).length ≠ 3 + x.length <;> rw [ok_bind, e'] at h
  · cases h
  · cases h; simp
end Refine.RimeWider.Heads
