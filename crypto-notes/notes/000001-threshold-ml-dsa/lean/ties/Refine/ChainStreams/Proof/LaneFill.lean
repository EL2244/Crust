import Refine.ChainStreams.Proof.Stream
/-! # A lane fills its window -/
namespace Refine.ChainStreams
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_prepared Spec
open alloc.collections.btree.map
variable {B : ℕ}

/-- The reading of a mark. -/
abbrev toMark (x : Usize × U32 × U64) : ℕ × ℕ × ℕ := (x.1.val, x.2.1.val, x.2.2.val)
theorem toLane_streams (l : streams.Lane) : (toLane l).streams = read toName toStream l.streams := rfl
theorem toLane_stale (l : streams.Lane) : (toLane l).stale = read toName toMark l.stale := rfl
theorem big (w : Words64) : Usize.max = 2 ^ 64 - 1 := w

theorem lane_new : streams.Lane.new ⦃ l => toLane l = {} ⦄ := by
  unfold streams.Lane.new
  simp [BTreeMapKVGlobal.new, streams.WAIT, toLane]

theorem lane_flying (w : Words64) (l : streams.Lane) :
    streams.Lane.flying l ⦃ r => r.val = min (toLane l).flying (2 ^ 64 - 1) ⦄ := by
  have first : streams.Lane.flying_loop0 ⟨l.streams.items⟩ 0#usize ⦃ r =>
      r.val = min (l.streams.items.map fun x => (toStream x.2).flying).sum (2 ^ 64 - 1) ⦄ := by
    unfold streams.Lane.flying_loop0
    refine iter_loop _ (fun m (x : Usize) => x.val ≤ 2 ^ 64 - 1 ∧ min (x.val + (m.map fun x => (toStream x.2).flying).sum) (2 ^ 64 - 1) =
      min (l.streams.items.map fun x => (toStream x.2).flying).sum (2 ^ 64 - 1)) _ _ _ (by simp) ?_ ?_
    · rintro ⟨a, s⟩ m x ⟨h1, h2⟩
      simp only [streams.Lane.flying_loop0.body, next_cons, bind_tc_ok, uncurry_apply_pair]
      obtain ⟨i, e, hi⟩ := spec_imp_exists (stream_flying s)
      simp only [e, bind_tc_ok, lift, spec_ok]
      refine ⟨_, rfl, ?_⟩
      rw [usize_sat_add w, hi, ← h2]
      simp only [List.map_cons, List.sum_cons]
      omega
    · rintro x ⟨h1, h2⟩
      simp only [streams.Lane.flying_loop0.body, next_nil, bind_tc_ok, uncurry_apply_pair, spec_ok]
      refine ⟨_, rfl, ?_⟩
      rw [← h2]; simp only [List.map_nil, List.sum_nil]; omega
  have second (x0 : Usize) (h0 : x0.val ≤ 2 ^ 64 - 1) : streams.Lane.flying_loop1 ⟨l.stale.items⟩ x0 ⦃ r =>
      r.val = min (x0.val + (l.stale.items.map fun x => x.2.1.val).sum) (2 ^ 64 - 1) ⦄ := by
    unfold streams.Lane.flying_loop1
    refine iter_loop _ (fun m (x : Usize) => x.val ≤ 2 ^ 64 - 1 ∧ min (x.val + (m.map fun x => x.2.1.val).sum) (2 ^ 64 - 1) =
      min (x0.val + (l.stale.items.map fun x => x.2.1.val).sum) (2 ^ 64 - 1)) _ _ _ ⟨h0, rfl⟩ ?_ ?_
    · rintro ⟨a, s, t, u⟩ m x ⟨h1, h2⟩
      simp only [streams.Lane.flying_loop1.body, next_cons, bind_tc_ok, uncurry_apply_pair, lift, spec_ok]
      refine ⟨_, rfl, ?_⟩
      rw [usize_sat_add w, ← h2]
      simp only [List.map_cons, List.sum_cons]
      omega
    · rintro x ⟨h1, h2⟩
      simp only [streams.Lane.flying_loop1.body, next_nil, bind_tc_ok, uncurry_apply_pair, spec_ok]
      refine ⟨_, rfl, ?_⟩
      rw [← h2]; simp only [List.map_nil, List.sum_nil]; omega
  unfold streams.Lane.flying
  simp only [BTreeMap.iter, bind_tc_ok]
  obtain ⟨x, e, hx⟩ := spec_imp_exists first
  simp only [e, bind_tc_ok]
  refine spec_mono (second x (by omega)) fun r hr => ?_
  have sums : (toLane l).flying =
      (l.streams.items.map fun x => (toStream x.2).flying).sum + (l.stale.items.map fun x => x.2.1.val).sum := by
    simp only [Lane.flying, toLane, read, List.map_map]; rfl
  rw [hr, hx, sums]
  omega

/-- The reading of an entry of the list that is sorted. -/
def toTurn (x : (U64 × U32) × RName) : (ℕ ×ₗ ℕ) ×ₗ Name := toLex (toLex (x.1.1.val, x.1.2.val), toName x.2)
theorem reads_turn : Reads (Pair.Insts.CoreCmpOrd (Pair.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdU32) nameOrd) toTurn :=
  reads_pair (reads_pair reads_u64 reads_u32) reads_name

theorem lane_waiting (w : Words64) (l : streams.Lane) (hn : l.streams.items.length < 2 ^ 62) :
    streams.Lane.waiting l ⦃ r => r.val.map (toName ·.2) = (toLane l).waiting ⦄ := by
  let pick (m : List (RName × streams.Stream)) : List ((U64 × U32) × RName) :=
    (m.filter fun x => (toStream x.2).waiting).map fun x => ((x.2.order, x.2.misses), x.1)
  have first : streams.Lane.waiting_loop ⟨l.streams.items⟩ (alloc.vec.Vec.new _) ⦃ r => r.val = pick l.streams.items ⦄ := by
    unfold streams.Lane.waiting_loop
    refine iter_loop _ (fun m (x : alloc.vec.Vec ((U64 × U32) × RName)) =>
      x.val ++ pick m = pick l.streams.items ∧ x.val.length + m.length ≤ l.streams.items.length) _ _ _ (by simp) ?_ ?_
    · rintro ⟨a, s⟩ m x ⟨h1, h2⟩
      simp only [streams.Lane.waiting_loop.body, next_cons, bind_tc_ok, uncurry_apply_pair]
      obtain ⟨b, e, hb⟩ := spec_imp_exists (stream_waiting s)
      simp only [e, bind_tc_ok]
      simp only [List.length_cons] at h2
      have := big w
      cases b with
      | true =>
        simp only [if_true]
        step as ⟨v, hv⟩
        refine ⟨_, rfl, ?_, by simp [hv]; omega⟩
        rw [← h1, hv]; simp [pick, ← hb]
      | false =>
        simp only [Bool.false_eq_true, if_false, spec_ok]
        refine ⟨_, rfl, ?_, by omega⟩
        rw [← h1]; simp [pick, ← hb]
    · rintro x ⟨h1, h2⟩
      simp only [streams.Lane.waiting_loop.body, next_nil, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by simpa [pick] using h1⟩
  unfold streams.Lane.waiting
  simp only [BTreeMap.iter, bind_tc_ok]
  obtain ⟨x, e, hx⟩ := spec_imp_exists first
  simp only [e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  obtain ⟨s, e', hs⟩ := spec_imp_exists (sort_spec reads_turn x.slice)
  simp only [e', bind_tc_ok, spec_ok]
  have hx' : x.slice.val = pick l.streams.items := hx
  have : (s.val.map toTurn).map (fun y => (ofLex y).2) = s.val.map (toName ·.2) := by simp [toTurn]
  show s.val.map (toName ·.2) = _
  rw [← this, hs, hx', Lane.waiting]
  congr 2
  simp [pick, toLane, read, List.filter_map, Function.comp_def, toTurn, toStream]

/-- What a lane's ask gives, with the lane after it. -/
def LaneAsks (l : Lane) (n : Name) (now room again : ℕ) (r : Option (RAsked × Usize × Usize) × streams.Lane) : Prop :=
  match (look l.streams n).bind (·.ask now room again) with
  | none => r.1 = none ∧ toLane r.2 = l
  | some x => ∃ y, r.1 = some y ∧ x.2 = (toAsked y.1, y.2.1.val, y.2.2.val) ∧ toLane r.2 = { l with streams := put l.streams n x.1 }

theorem lane_ask (w : Words64) (hB : B < 2 ^ 32) (l : streams.Lane) (n : RName) (now : U64) (room again : Usize)
    (h : Rises (toLane l).streams) (hs : ∀ s ∈ look (toLane l).streams (toName n), s.Good B ∧ s.waiting)
    (hr : room.val ≤ 255 * chunk) (ha : again.val < 2 ^ 40) :
    streams.Lane.ask l n now room again ⦃ r => LaneAsks (toLane l) (toName n) now.val room.val again.val r ⦄ := by
  unfold streams.Lane.ask
  obtain ⟨back, e, h0, h1⟩ := get_mut_eq core.core.clone.CloneGlobal nameOrd reads_name h n
  simp only [e, bind_tc_ok, uncurry_apply_pair]
  have look_eq : look (toLane l).streams (toName n) = (found toName l.streams n).map toStream := look_read n
  unfold LaneAsks
  cases hf : found toName l.streams n with
  | none => simp [look_eq, hf, h0]
  | some s =>
    rw [hf] at look_eq h1
    have := hs (toStream s) (by simp [look_eq])
    obtain ⟨⟨o, s'⟩, e', h'⟩ := spec_imp_exists (stream_ask w hB s now room again this.1 this.2 hr ha)
    simp only [e', bind_tc_ok, uncurry_apply_pair, spec_ok, look_eq, Option.map_some, Option.bind_some]
    unfold Asks at h'
    have back_eq := h1 s' rfl
    split at h'
    · rename_i hx
      simp only [hx]
      refine ⟨h'.1, ?_⟩
      have same : toStream s' = toStream s := h'.2
      simp only [toLane, back_eq, same]
      congr 1
      exact put_same h (by simpa using look_eq)
    · rename_i x hx
      obtain ⟨y, h2, h3⟩ := h'
      simp only [hx]
      refine ⟨y, h2, by rw [h3], ?_⟩
      simp only [toLane, back_eq, h3]

theorem lane_fill (w : Words64) (hB : B < 2 ^ 32) (l : streams.Lane) (now : U64) (window again : Usize)
    (h : (toLane l).Good B now.val) (hn : l.streams.items.length < 2 ^ 62) (hw : window.val ≤ 255 * chunk)
    (ha : again.val < 2 ^ 40) :
    streams.Lane.fill l now window again ⦃ r => toLane r.2 = ((toLane l).fill now.val window.val again.val).1 ∧
      Says r.1 ((toLane l).fill now.val window.val again.val).2 ⦄ := by
  unfold streams.Lane.fill
  obtain ⟨f, e, hf⟩ := spec_imp_exists (lane_flying w l)
  obtain ⟨W, e', hW⟩ := spec_imp_exists (lane_waiting w l hn)
  simp only [e, e', bind_tc_ok, lift]
  have hroom : (core.num.Usize.saturating_sub window f).val = window.val - (toLane l).flying := by
    rw [usize_sat_sub, hf]; simp only [chunk] at hw; omega
  obtain ⟨nodup, hlen, hmem⟩ := Lane.waiting_spec h.streams.1
  have hWl : W.val.length < 2 ^ 62 := by
    have := congrArg List.length hW
    simp only [List.length_map] at this
    rw [toLane_streams, length_read] at hlen; omega
  generalize hfin : (toLane l).fill now.val window.val again.val = fin
  unfold streams.Lane.fill_loop
  refine loop.spec_decr_nat (fun z => W.val.length - z.2.2.2.2.val)
    (fun (z : streams.Lane × Usize × Usize × alloc.vec.Vec streams.Message × Usize) =>
      let names := (W.val.drop z.2.2.2.2.val).map (toName ·.2)
      z.2.2.2.2.val ≤ W.val.length ∧ z.2.2.2.1.val.length ≤ z.2.2.2.2.val ∧ z.2.1.val < 2 ^ 40 ∧ z.2.2.1.val ≤ 255 * chunk ∧
      Rises (toLane z.1).streams ∧ names.Nodup ∧ (∀ n ∈ names, ∀ s ∈ look (toLane z.1).streams n, s.Good B ∧ s.waiting) ∧
      ∃ msgs, Says z.2.2.2.1 msgs ∧ (Lane.askAll now.val names (toLane z.1) z.2.2.1.val z.2.1.val).1 = fin.1 ∧
        msgs ++ (Lane.askAll now.val names (toLane z.1) z.2.2.1.val z.2.1.val).2 = fin.2) _ _ _ ?_ ?_
  · rintro ⟨x, ag, room, out, i⟩ ⟨h1, h2, h3, h4, h5, h6, h7, msgs, h8, h9, h10⟩
    dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    simp only [streams.Lane.fill_loop.body]
    by_cases hi : i < alloc.vec.Vec.len W
    · have hi' : i.val < W.val.length := by scalar_tac
      rw [if_pos hi]
      step as ⟨k, n, hk⟩
      have hd : (W.val.drop i.val).map (toName ·.2) = toName n :: (W.val.drop (i.val + 1)).map (toName ·.2) := by
        rw [List.drop_eq_getElem_cons hi', List.map_cons, ← hk]
      rw [hd] at h6 h7 h9 h10
      obtain ⟨⟨o, x'⟩, ea, hA⟩ := spec_imp_exists (lane_ask w hB x n now room ag h5 (h7 _ (by simp)) h4 h3)
      simp only [ea, bind_tc_ok, uncurry_apply_pair]
      unfold LaneAsks at hA
      rw [Lane.askAll] at h9 h10
      split at hA
      · rename_i hx
        obtain ⟨rfl, hA⟩ := hA
        dsimp only at hA
        simp only [hx] at h9 h10
        simp only [spec_ok, alloc.vec.Vec.len_val, alloc.vec.Vec.length, List.drop_length, List.map_nil, Lane.askAll, hA]
        refine ⟨le_rfl, by omega, h3, h4, h5, List.nodup_nil, by simp, ⟨msgs, h8, h9, h10⟩, by omega⟩
      · rename_i y hx
        obtain ⟨⟨⟨a1, a2, a3⟩, rl, al⟩, rfl, hy, hA⟩ := hA
        dsimp only at hA hy
        obtain ⟨s', a, room', again'⟩ := y
        simp only [Prod.mk.injEq] at hy
        obtain ⟨rfl, rfl, rfl⟩ := hy
        simp only [hx] at h9 h10
        obtain ⟨s, hs, hask⟩ := Option.bind_eq_some_iff.1 hx
        have hg := h7 _ (List.mem_cons_self ..) s hs
        obtain ⟨g1, -, -, -, g5, g6, -⟩ := Stream.ask_good hg.1 hg.2 h4 hask
        have := big w
        simp only [uncurry_apply_pair]
        step as ⟨out', ho⟩
        step as ⟨j, hj⟩
        have hl : toLane { x' with heard := now } = { toLane x with streams := put (toLane x).streams (toName n) s', heard := now.val } := by
          have := hA
          simp only [toLane, Lane.mk.injEq] at this ⊢
          exact ⟨this.1, this.2.1, trivial, this.2.2.2⟩
        simp only [hj, hl]
        refine ⟨by omega, by simp [ho]; omega, by omega, by omega, h5.put _ _, (List.nodup_cons.1 h6).2, ?_,
          ⟨msgs ++ [.want (toName n) (toAsked (a1, a2, a3))], ?_, h9, by simpa using h10⟩, by omega⟩
        · intro m hm t ht
          have ne : m ≠ toName n := fun c => (List.nodup_cons.1 h6).1 (c ▸ hm)
          rw [look_put, if_neg ne] at ht
          exact h7 m (List.mem_cons_of_mem _ hm) t ht
        · unfold Says at h8 ⊢
          simp [ho, h8, toMessage]
    · have hi' : i.val = W.val.length := by scalar_tac
      rw [if_neg hi]
      simp only [hi', List.drop_length, List.map_nil, Lane.askAll, List.append_nil] at h9 h10
      simp only [spec_ok]
      exact ⟨h9, h10 ▸ h8⟩
  · have z : (0#usize : Usize).val = 0 := rfl
    simp only [z, List.drop_zero, hW, hroom]
    refine ⟨by omega, by simp, ha, by omega, h.streams.1, nodup, ?_, [], Says.nil, by rw [← hfin]; rfl, by rw [← hfin]; rfl⟩
    intro n hn s hs
    obtain ⟨s', e1, e2⟩ := (hmem n).1 hn
    have : s = s' := by simpa [e1] using hs.symm
    subst this
    exact ⟨h.streams.2 _ (mem_of_look e1), e2⟩

end Refine.ChainStreams
