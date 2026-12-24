import Refine.MoulinUnaided.Proof.Program.Grow
import Refine.MoulinUnaided.Proof.Program.Maps
import Refine.MoulinUnaided.Proof.Loops
/-! # src/program.rs: stored numbers and lists of wires -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
variable [X : Ext] {R : Run} {p : program.Program} {ws : program.Wires} {n : ℕ} {x : ℕ → Fp} {A B : ℕ → Val}

/-- There is room for c more. -/
abbrev Room (p : program.Program) (c : ℕ) : Prop := size p + c < 2 ^ 31

theorem store_spec (g : Good R p) {s : Slice U64} (hs : Fps s.val n x) (room : Room p n) :
    p.store s ⦃ r => Quiet R p r.2 n ∧ Holds r.2 r.1 n x ⦄ := by
  have big : p.stored.val.length + n < 2 ^ 31 := by unfold Room size at room; omega
  have e : (UScalar.cast .U32 p.stored.len).val = p.stored.val.length := by rw [cast32 (by simp; omega)]; simp
  unfold program.Program.store
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (extend_spec' _ (fun _ => rfl) p.stored s (by have := hs.1; scalar_tac)) fun v hv => spec.ret ?_
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · refine (grows p (s := v) List.prefix_rfl List.prefix_rfl List.prefix_rfl List.prefix_rfl (hv ▸ List.prefix_append _ _)
      fun y hy => ?_).quiet g ?_ room
    · rcases List.mem_append.1 (hv ▸ hy) with h | h
      · exact g.stored y h
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
        have := hs.2 i (hs.1 ▸ hi); rw [getElem!_pos s.val i hi] at this; exact word_lt this
    · simp only [size, hv, List.length_append, hs.1]; omega
  · simp only [e, hv, List.length_append, hs.1]; omega
  · intro i hi
    have hl := hs.1
    simp only [e, hv]
    rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by omega), ← getElem!_pos s.val _ (by omega),
      Nat.add_sub_cancel_left]
    exact fp_word (hs.2 i hi)

theorem list_loop_spec {l : Slice U32} {b : ℕ} (hl : ∀ w ∈ l.val, w.val < b) (room : b + l.val.length < 2 ^ 32) :
    program.Program.list_loop ⟨0#usize, l.len⟩ l 0#u32 true ⦃ r => (∀ i < l.val.length, l.val[i]!.val ≤ r.1.val) ∧
      (r.2 = true → ∀ i < l.val.length, l.val[i]!.val = l.val[0]!.val + i) ⦄ := by
  unfold program.Program.list_loop
  refine index_loop _ (fun k (s : U32 × Bool) => (∀ i < k, l.val[i]!.val ≤ s.1.val) ∧
    (s.2 = true → ∀ i < k, l.val[i]!.val = l.val[0]!.val + i)) _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨t, u⟩ hi e ⟨h1, h2⟩
    have hi : i.val < l.val.length := by simpa using hi
    have ei := getElem!_pos l.val i.val hi
    have e0 := getElem!_pos l.val 0 (by omega)
    have ix : Slice.index_usize l i = ok l.val[i.val] := by
      obtain ⟨y, e1, e2⟩ := spec_imp_exists (Slice.index_usize_spec l i hi); rw [e1, e2]
    have i0 : Slice.index_usize l 0#usize = ok (l.val[0]'(by omega)) := by
      obtain ⟨y, e1, e2⟩ := spec_imp_exists (Slice.index_usize_spec l 0#usize (by simp; omega)); rw [e1, e2]; rfl
    have b0 := hl _ (List.getElem_mem (show 0 < l.val.length by omega))
    have c := cast32 (x := i) (by omega)
    simp only [program.Program.list_loop.body, e, bind_tc_ok]
    refine spec_bind (Slice.index_usize_spec l i hi) ?_
    rintro _ rfl
    simp only [ix, i0, bind_tc_ok, Std.lift]
    have top (t' : U32) (ht : t.val ≤ t'.val) (hv : l.val[i.val].val ≤ t'.val) : ∀ j < i.val + 1, l.val[j]!.val ≤ t'.val := fun j hj => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · exact (h1 j h).trans ht
      · rw [ei]; exact hv
    have rest (t' : U32) (ht : ∀ j < i.val + 1, l.val[j]!.val ≤ t'.val) :
        (do let i2 ← l.val[0] + UScalar.cast .U32 i
            if (l.val[i.val] != i2) = true then ok (ControlFlow.cont (it', t', false)) else ok (ControlFlow.cont (it', t', u)) :
          Result (ControlFlow (Span × U32 × Bool) (U32 × Bool))) ⦃ r => ∃ s', r = .cont (it', s') ∧
            (∀ j < i.val + 1, l.val[j]!.val ≤ s'.1.val) ∧ (s'.2 = true → ∀ j < i.val + 1, l.val[j]!.val = l.val[0]!.val + j) ⦄ := by
      refine spec_bind (U32.add_spec ?_) fun a ha => ?_
      · rw [c]; scalar_tac
      split
      · exact spec.ret ⟨_, rfl, ht, nofun⟩
      · rename_i ne
        have eq : l.val[i.val].val = a.val := by simpa using ne
        refine spec.ret ⟨_, rfl, ht, fun hu j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
        · exact h2 hu j h
        · rw [ei, e0, eq, ha, c]
    split
    · rename_i gt; rw [bind_tc_ok]; exact rest _ (top _ (le_of_lt gt) le_rfl)
    · rename_i gt; rw [bind_tc_ok]; exact rest _ (top _ le_rfl (not_lt.1 gt))
  · rintro it it' ⟨t, u⟩ e h
    simp only [program.Program.list_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, by simpa using h⟩

theorem list_spec (g : Good R p) {l : Slice U32} (hl : ∀ w ∈ l.val, w.val < p.wires.val) (room : Room p (l.val.length + 1)) :
    p.list l ⦃ r => Quiet R p r.2 (l.val.length + 1) ∧ At r.2 r.1 l.val.length fun i => l.val[i]!.val ⦄ := by
  have big : p.wires.val + p.lists.val.length + p.greatest.val.length + l.val.length + 1 < 2 ^ 31 := by
    unfold Room size at room; omega
  have mem (i) (hi : i < l.val.length) : l.val[i]!.val < p.wires.val := by
    rw [getElem!_pos l.val i hi]; exact hl _ (List.getElem_mem hi)
  unfold program.Program.list
  refine spec_bind (list_loop_spec hl (by omega)) ?_
  rintro ⟨t, u⟩ ⟨h1, h2⟩
  have listed : (do
      let at' ← Std.lift (UScalar.cast .U32 p.lists.len)
      let v ← alloc.vec.Vec.extend_from_slice program.Wire.Insts.CoreCloneClone p.lists l
      let v1 ← p.greatest.push t
      let i3 ← Std.lift (UScalar.cast .U32 l.len)
      let i5 ← Std.lift (UScalar.cast .U32 v1.len)
      ok (({ «at» := at', len := i3, step := 1#u32, listed := i5 } : program.Wires), { p with lists := v, greatest := v1 })) ⦃ r =>
      Quiet R p r.2 (l.val.length + 1) ∧ At r.2 r.1 l.val.length fun i => l.val[i]!.val ⦄ := by
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (extend_spec' _ (fun _ => rfl) p.lists l (by scalar_tac)) fun v hv => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun v1 h3 => ?_
    have e1 : (UScalar.cast .U32 p.lists.len).val = p.lists.val.length := by rw [cast32 (by simp; omega)]; simp
    have e2 : (UScalar.cast .U32 l.len).val = l.val.length := by rw [cast32 (by simp; omega)]; simp
    have e3 : (UScalar.cast .U32 v1.len).val = p.greatest.val.length + 1 := by rw [cast32 (by simp [h3]; omega)]; simp [h3]
    have key (i) (hi : i < l.val.length) : wireAt { p with lists := v, greatest := v1 }
        ⟨UScalar.cast .U32 p.lists.len, UScalar.cast .U32 l.len, 1#u32, UScalar.cast .U32 v1.len⟩ i = l.val[i]!.val := by
      simp only [wireAt, e3, e1, hv, Nat.succ_ne_zero, if_false]
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by omega), ← getElem!_pos l.val _ (by omega),
        Nat.add_sub_cancel_left]
    refine spec.ret ?_
    dsimp only
    refine ⟨(grows p (l := v) (g := v1) List.prefix_rfl List.prefix_rfl (hv ▸ List.prefix_append _ _) (h3 ▸ List.prefix_append _ _)
      List.prefix_rfl g.stored).quiet g ?_ room,
      ⟨fun i hi => ?_, fun h => absurd (e3 ▸ h) (Nat.succ_ne_zero _), fun _ => ⟨?_, ?_, fun i hi => ?_⟩, fun _ => rfl⟩,
      e2, key⟩
    · simp only [size, hv, h3, List.length_append, List.length_singleton]; omega
    · rw [key i (e2 ▸ hi)]; exact mem i (e2 ▸ hi)
    · simp only [e3, h3, List.length_append, List.length_singleton]; omega
    · simp only [e1, e2, hv, List.length_append]; omega
    · rw [key i (e2 ▸ hi)]
      simp only [e3, h3, Nat.add_sub_cancel]
      rw [getElem!_pos (p.greatest.val ++ [t]) _ (by simp)]; simpa using h1 i (e2 ▸ hi)
  simp only [Std.uncurry_apply_pair]
  split
  · rename_i hu
    step as ⟨b, hb⟩
    split
    · exact listed
    · rename_i ne
      have pos : 0 < l.val.length := by
        rcases hv : l.val with _ | _
        · exact absurd (by simp [hb, hv]) ne
        · simp
      refine spec_bind (Slice.index_usize_spec l 0#usize (by simpa using pos)) fun w hw => ?_
      have e0 : w = l.val[0]! := by rw [hw, getElem!_pos l.val 0 pos]; rfl
      have last := mem (l.val.length - 1) (by omega)
      rw [h2 hu _ (by omega), ← e0] at last
      refine spec_bind (run_spec g.toFormed (len := l.len) (by simp; omega)) fun r hr => spec.ret
        ⟨(Step.refl g).weaken (Nat.zero_le _) le_rfl, (show l.len.val = l.val.length by simp) ▸ hr.congr fun i hi => by rw [e0, h2 hu i (by simpa using hi)]⟩
  · exact listed

theorem stride_spec (g : Good R p) (h : Valid p ws) {first step count : Usize}
    (hi : 0 < count.val → first.val + step.val * (count.val - 1) < ws.len.val) (room : Room p (count.val + 1)) :
    p.stride ws first step count ⦃ r => Quiet R p r.2 (count.val + 1) ∧
      At r.2 r.1 count.val fun i => wireAt p ws (first.val + step.val * i) ⦄ := by
  have inside (i) (hl : i < count.val) : first.val + step.val * i < ws.len.val :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _) (hi (by omega))
  have b32 : ws.len.val < 2 ^ 32 := by scalar_tac
  unfold program.Program.stride program.Program.stride_loop
  refine spec_bind (push_loop (fun (w : U32) (a : ℕ) => w.val = a ∧ w.val < p.wires.val) (fun v : alloc.vec.Vec U32 => v.val)
    (fun i : Fin count.val => wireAt p ws (first.val + step.val * i)) _ rfl rfl (fun i it it' s lt e hs => ?_)
    fun it it' s e => ?_) fun v hv => ?_
  · have := inside i lt
    simp only [program.Program.stride_loop.body, e, bind_tc_ok]
    refine spec_bind (Usize.mul_spec ?_) fun a ha => ?_
    · scalar_tac
    refine spec_bind (Usize.add_spec ?_) fun b hb => ?_
    · scalar_tac
    refine spec_bind (at_spec g.toFormed h (by omega)) fun w hw => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun s' h' => spec.ret ⟨s', w, rfl, h', ?_⟩
    rw [← ha, ← hb]; exact hw
  · simp only [program.Program.stride_loop.body, e, bind_tc_ok]; rfl
  · have len : v.deref.val.length = count.val := by simpa using hv.1
    refine spec_mono (list_spec g (l := v.deref) (fun w hw => ?_) (len ▸ room)) fun r hr => ?_
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (deref_val v ▸ hw)
      exact (hv.at (hv.1 ▸ hi)).2
    · rw [len] at hr
      exact ⟨hr.1, hr.2.congr fun i hi => by rw [deref_val]; exact (hv.2 ⟨i, hi⟩ hi).1⟩

/-- The wires of a vector. -/
def wiresOf (p : program.Program) (ws : program.Wires) : List ℕ := (List.range ws.len.val).map (wireAt p ws)
theorem concat_spec (g : Good R p) {parts : Slice program.Wires} (h : ∀ ws ∈ parts.val, Valid p ws)
    (hn : (parts.val.flatMap (wiresOf p)).length = n) (room : Room p (n + 1)) :
    p.concat parts ⦃ r => Quiet R p r.2 (n + 1) ∧ At r.2 r.1 n fun i => (parts.val.flatMap (wiresOf p))[i]! ⦄ := by
  have small : n < 2 ^ 31 := by unfold Room at room; omega
  have part (k) : ((parts.val.take k).flatMap (wiresOf p)).length ≤ n :=
    hn ▸ ((List.take_sublist k _).flatMap _).length_le
  unfold program.Program.concat program.Program.concat_loop0
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec U32) => nats v.val = (parts.val.take k).flatMap (wiresOf p))
    (fun v => nats v.val = parts.val.flatMap (wiresOf p)) _ _ _ (by simp) (by simp [nats]) ?_ ?_) fun v hv => ?_
  · intro k it it' s hk e hs
    have hk : k.val < parts.val.length := by simpa using hk
    have va := h _ (List.getElem_mem hk)
    have next : (parts.val.take (k.val + 1)).flatMap (wiresOf p) =
        (parts.val.take k.val).flatMap (wiresOf p) ++ wiresOf p parts.val[k.val] := by
      rw [List.take_succ_eq_append_getElem hk, List.flatMap_append]; simp
    have bound := part (k.val + 1)
    rw [next, List.length_append, ← hs] at bound
    simp only [wiresOf, nats, List.length_map, List.length_range] at bound
    simp only [program.Program.concat_loop0.body, e, bind_tc_ok]
    refine spec_bind (Slice.index_usize_spec parts k hk) ?_
    rintro _ rfl
    refine spec_bind (len_spec _) fun m hm => ?_
    unfold program.Program.concat_loop0_loop0
    refine spec_bind (index_loop _ (fun i (v : alloc.vec.Vec U32) =>
        nats v.val = nats s.val ++ (List.range i).map (wireAt p parts.val[k.val]))
      (fun v => nats v.val = nats s.val ++ wiresOf p parts.val[k.val]) _ _ _ (by simp) (by simp) ?_ ?_)
      fun v hv => spec.ret ⟨v, rfl, by rw [hv, hs, next]⟩
    · intro i jt jt' t hi e' ht
      simp only [program.Program.concat_loop0_loop0.body, e', bind_tc_ok]
      refine spec_bind (Slice.index_usize_spec parts k hk) ?_
      rintro _ rfl
      refine spec_bind (at_spec g.toFormed va (hm ▸ hi)) fun w hw => ?_
      have tl := congrArg List.length ht
      simp only [nats, List.length_map, List.length_append, List.length_range] at tl
      refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun t' h' => spec.ret ⟨t', rfl, ?_⟩
      rw [List.range_succ, List.map_append, ← List.append_assoc, ← ht, h']; simp [nats, hw.1]
    · intro jt jt' t e' ht
      simp only [program.Program.concat_loop0_loop0.body, e', bind_tc_ok]
      exact spec.ret ⟨t, rfl, by rw [ht, hm, wiresOf]⟩
  · intro it it' s e hs
    simp only [program.Program.concat_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨s, rfl, by simpa using hs⟩
  · have len : v.deref.val.length = n := by rw [← hn, ← hv]; simp [nats]
    refine spec_mono (list_spec g (l := v.deref) (fun w hw => ?_) (len ▸ room)) fun r hr => ?_
    · have : w.val ∈ parts.val.flatMap (wiresOf p) := hv ▸ List.mem_map_of_mem (by simpa using hw)
      obtain ⟨ws, h1, h2⟩ := List.mem_flatMap.1 this
      obtain ⟨i, hi, e⟩ := List.mem_map.1 h2
      exact e ▸ (h ws h1).below i (List.mem_range.1 hi)
    · rw [len] at hr
      refine ⟨hr.1, hr.2.congr fun i hi => ?_⟩
      have : i < v.val.length := by simpa [← len] using hi
      rw [← hv, getElem!_pos _ i (len ▸ hi), getElem!_pos _ i (by simpa [nats] using this)]; simp [nats]
end Refine.MoulinUnaided.Prog
