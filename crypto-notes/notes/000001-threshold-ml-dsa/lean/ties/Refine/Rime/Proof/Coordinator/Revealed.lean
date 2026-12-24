import Refine.Rime.Proof.Coordinator.Commit
/-! # coordinator.rs: the Reveal values, the seeds and two counts -/
noncomputable section
namespace Rime.Tie.Coord
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime Rime.Encoding Sess
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}
variable {y : group.Group} {g : Group (G φ κ)} {x : coordinator.Session} {t : Desk φ κ}

theorem commit_head (gid : Dig) (j : Fin ρ.n) (s : Seed) (n : ℕ) :
    (first (O.shake256 (inputMasked (W' := φ.world κ) pre (.commit gid j s))) (64 + n)).take 64 = (hs O (.commit gid j s)).1.bytes :=
  cut_take _ (by omega)
theorem opens_any [rime.Ext] (hX : Computes φ O) (hy : Keyed O y g) (h : IsDesk O g x t) (s1 : 1 ≤ t.stage) {L : ℕ}
    (len : coordinator.Session.reveal_len x ⦃ r => r.val = L ⦄) (hL : 48 ≤ L) (m : Usize)
    (hm : m.val < (listOf t.S.1).length) (b : Slice U8) : coordinator.Session.opens x y m b ⦃ r =>
      if b.val.length = L ∧ (hs O (.commit g.gid (listOf t.S.1)[m.val] (fix 48 (bytes b.val)))).1 = t.cm (listOf t.S.1)[m.val] then
        ∃ p, r = .Ok p ∧ bytes p.val = first (O.shake256 (inputMasked (W' := φ.world κ) pre
          (.commit g.gid (listOf t.S.1)[m.val] (fix 48 (bytes b.val))))) (64 + 1920 * ρ.K)
      else r = .Err (.Party x.members.val[m.val]!) ⦄ := by
  obtain ⟨t2, tn, n5, -, k256, -⟩ := sizes ρ hy.row.mem
  obtain ⟨c1, -, c3, c4⟩ := h.commits s1
  have := big
  have lm := parties_len h.members
  have hm' : m.val < ρ.t := count t.S ▸ hm
  have l1 : x.cms.val.length = 64 * ρ.t := by rw [of_bytes c1, members_eq, row_length, count]
  unfold coordinator.Session.opens
  refine spec_bind (vec_index _ m (by omega)) fun i hi => spec_bind len fun n hn => ?_
  by_cases c : b.val.length = L
  swap
  · rw [if_pos (by scalar_tac), spec_ok, if_neg (fun a => c a.1), hi]
  rw [if_neg (by scalar_tac)]
  refine spec_bind (vec_index _ m (by omega)) fun i3 hi3 => ?_
  step as ⟨sd, hsd, _⟩
  have hsd : bytes sd.val = B.bytes (fix 48 (bytes b.val)) := by
    rw [bytes_fix _ (by simpa using c ▸ hL), hsd]; simp [List.slice, bytes_take]
  refine spec_bind (opened_spec hX hy (hi3 ▸ party_at h.members hm) sd hsd) fun st hst => ?_
  have ls : st.val.length = 64 + 1920 * ρ.K := by rw [of_bytes hst, first_length]
  step as ⟨s1, hs1, _⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨s2, hs2, _⟩
  refine spec_bind (same_spec s1 s2) fun q hq => ?_
  have e : s1.val = s2.val ↔ (hs O (.commit g.gid (listOf t.S.1)[m.val] (fix 48 (bytes b.val)))).1 = t.cm (listOf t.S.1)[m.val] := by
    rw [← Rust.bytes_inj, ← inj_B, ← commit_head (O := O) _ _ _ (1920 * ρ.K), ← hst,
      ← row_slot (listOf t.S.1) t.cm (List.getElem?_eq_getElem hm), ← members_eq, ← c1, hs1, hs2]
    simp [List.slice, bytes_take, bytes_drop, hi4, hi5, hi6]
  by_cases q' : s1.val = s2.val
  swap
  · rw [hq, if_neg (by simpa using q'), spec_ok, if_neg (fun a => q' (e.2 a.2)), hi]
  rw [hq, if_pos (by simpa using q'), bits_at hy.row, bind_tc_ok]
  refine spec_bind (vec_index _ m (by omega)) fun v hv => ?_
  have lv : v.val.length = 6 * ρ.K := hv ▸ (c4 _ hm).1
  have cl : alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize core.clone.CloneI32) v ⦃ w => w.val = v.val ⦄ :=
    Steer.copy_spec core.clone.CloneI32 (fun _ => rfl) v.slice
  refine spec_bind cl fun high hh => ?_
  step as ⟨s3, hs3, l3⟩
  refine spec_bind (pack_take_spec s3 _ _ (by simp) (by simp [hh, lv, l3, ls]; omega)) fun v1 ⟨a1, _⟩ => ?_
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (pack_add_wrapped_spec _ _ high.slice _ (by simp) ((congrArg List.length (deref_val v1)).trans (a1.trans (vec_len_val high)))) fun s6 ⟨b1, b2⟩ =>
    spec_bind (pack_below_spec _ _) fun z hz => ?_
  rw [hz, if_pos (decide_eq_true fun i hi => ?_), spec_ok, if_pos ⟨c, e.1 q'⟩]
  · exact ⟨_, rfl, hst⟩
  · rw [deref_val]
    have hi : i < 256 * high.slice.length := by simpa [← b1] using hi
    show coef s6.val i < 1024
    rw [b2 i hi]
    exact Int.emod_lt_of_pos _ (by simp)
theorem free_len [Free] (hr : ρ ∈ served) (h : IsDesk O g x t) : coordinator.Session.reveal_len x ⦃ r => r.val = 48 ⦄ := by
  obtain ⟨t2, tn, n5, -⟩ := sizes ρ hr
  have := big
  have lm := parties_len h.members
  unfold coordinator.Session.reveal_len
  rw [h.free]
  refine spec_bind (Usize.sub_spec (by simp; omega)) fun a ha => spec_bind (Usize.mul_spec (by simp at ha ⊢; omega)) fun c _ => ?_
  simp only [Std.lift, bind_tc_ok, core.convert.num.FromUsizeBool.from, Bool.false_eq_true, if_false]
  refine spec_bind (Usize.mul_spec (by simp)) fun d hd => spec_mono (Usize.add_spec (by simp [hd]; omega)) fun r hr => by simp [hr, hd]
theorem opens_spec [Free] [rime.Ext] (hX : Computes φ O) (hy : Keyed O y g) (h : IsDesk O g x t) (s1 : 1 ≤ t.stage) (m : Usize)
    (hm : m.val < (listOf t.S.1).length) (b : Slice U8) : coordinator.Session.opens x y m b ⦃ r =>
      if b.val.length = 48 ∧ (hs O (.commit g.gid (listOf t.S.1)[m.val] (fix 48 (bytes b.val)))).1 = t.cm (listOf t.S.1)[m.val] then
        ∃ p, r = .Ok p ∧ bytes p.val = first (O.shake256 (inputMasked (W' := φ.world κ) pre
          (.commit g.gid (listOf t.S.1)[m.val] (fix 48 (bytes b.val))))) (64 + 1920 * ρ.K)
      else r = .Err (.Party x.members.val[m.val]!) ⦄ :=
  opens_any hX hy h s1 (free_len hy.row.mem h) le_rfl m hm b
theorem pads_any [rime.Ext] (hX : Computes φ O) (hy : Keyed O y g) (h : IsDesk O g x t) (s1 : 1 ≤ t.stage) {L : ℕ}
    (len : coordinator.Session.reveal_len x ⦃ r => r.val = L ⦄) (hL : 48 ≤ L) (v : Slice (alloc.vec.Vec U8))
    (hv : v.val.length = ρ.t) : let sd (j : Fin ρ.n) : Seed := fix 48 (entry v.val (listOf t.S.1) j)
    coordinator.Session.pads x y v ⦃ r => ∃ fine w, Verdict ρ.t (fun m => ∀ hm : m < (listOf t.S.1).length,
      (entry v.val (listOf t.S.1) (listOf t.S.1)[m]).length = L ∧
        (hs O (.commit g.gid (listOf t.S.1)[m] (sd (listOf t.S.1)[m]))).1 = t.cm (listOf t.S.1)[m])
      (fun m => .Party x.members.val[m]!) fine w ∧ if fine then ∃ p, r = .Ok p ∧ ArePads g O p.val (listOf t.S.1) sd else r = .Err w ⦄ := by
  intro sd
  unfold coordinator.Session.pads coordinator.Session.pads_loop
  refine spec_bind (try_loop _ _ (fun m => ∀ hm : m < (listOf t.S.1).length, (entry v.val (listOf t.S.1) (listOf t.S.1)[m]).length = L ∧
      (hs O (.commit g.gid (listOf t.S.1)[m] (sd (listOf t.S.1)[m]))).1 = t.cm (listOf t.S.1)[m]) (fun m => .Party x.members.val[m]!)
    (fun i (p : alloc.vec.Vec (alloc.vec.Vec U8)) => Kept (fun m a => ∀ hm : m < (listOf t.S.1).length, bytes a.val = first (O.shake256
      (inputMasked (W' := φ.world κ) pre (.commit g.gid (listOf t.S.1)[m] (sd (listOf t.S.1)[m])))) (64 + 1920 * ρ.K)) i p.val)
    _ _ (by simp [Kept]) ?_ ?_ ?_) ?_
  · intro i it it' s w hi e hs
    have hi : i.val < v.val.length := by simpa using hi
    have hm : i.val < (listOf t.S.1).length := by rw [count, ← hv]; exact hi
    unfold coordinator.Session.pads_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok, if_true]
    refine spec_bind (slice_index _ i hi) fun a ha => spec_bind (opens_any hX hy h s1 len hL i hm _) fun r hr => ?_
    rw [deref_val, ha, ← Rust.bytes_length, ← entry_at hv hm] at hr
    split_ifs at hr with c
    · obtain ⟨p, rfl, hp⟩ := hr
      exact spec_bind (alloc.vec.Vec.push_spec _ _ (by rw [hs.1]; scalar_tac)) fun s' h' => (spec_ok _).2
        (.inl ⟨fun _ => c, _, rfl, h' ▸ hs.push fun _ => hp⟩)
    · subst hr; exact (spec_ok _).2 (.inr ⟨fun a => c (a hm), _, rfl⟩)
  · intro i it it' s w e
    unfold coordinator.Session.pads_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  · rintro it it' ⟨s, f, w⟩ e
    unfold coordinator.Session.pads_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
  · rintro ⟨s, f, w⟩ ⟨a, b⟩
    have e : (Slice.len v).val = ρ.t := by simpa using hv
    rw [e] at a b
    cases f
    · exact (spec_ok _).2 ⟨_, w, a, by simp⟩
    · exact (spec_ok _).2 ⟨_, w, a, (if_pos rfl).mpr ⟨_, rfl, map_eq (b rfl).1 fun m hm => (b rfl).2 m (count t.S ▸ hm) hm⟩⟩
theorem pads_spec [Free] [rime.Ext] (hX : Computes φ O) (hy : Keyed O y g) (h : IsDesk O g x t) (s1 : 1 ≤ t.stage) (v : Slice (alloc.vec.Vec U8))
    (hv : v.val.length = ρ.t) : let sd (j : Fin ρ.n) : Seed := fix 48 (entry v.val (listOf t.S.1) j)
    coordinator.Session.pads x y v ⦃ r => ∃ fine w, Verdict ρ.t (fun m => ∀ hm : m < (listOf t.S.1).length,
      (entry v.val (listOf t.S.1) (listOf t.S.1)[m]).length = 48 ∧
        (hs O (.commit g.gid (listOf t.S.1)[m] (sd (listOf t.S.1)[m]))).1 = t.cm (listOf t.S.1)[m])
      (fun m => .Party x.members.val[m]!) fine w ∧ if fine then ∃ p, r = .Ok p ∧ ArePads g O p.val (listOf t.S.1) sd else r = .Err w ⦄ :=
  pads_any hX hy h s1 (free_len hy.row.mem h) le_rfl v hv
theorem seeds_of_spec (v : Slice (alloc.vec.Vec U8)) (hn : v.val.length ≤ 5) (h : ∀ m < v.val.length, (v.val[m]!).val.length = 48) :
    coordinator.seeds_of v ⦃ r => bytes r.val = (List.range v.val.length).flatMap (fun m => bytes (v.val[m]!).val) ∧
      r.val.length = 48 * v.val.length ⦄ := by
  have := big
  unfold coordinator.seeds_of coordinator.seeds_of_loop
  refine index_loop _ (fun i (s : alloc.vec.Vec U8) => bytes s.val = (List.range i).flatMap (fun m => bytes (v.val[m]!).val) ∧
    s.val.length = 48 * i) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    have hi : i.val < v.val.length := by simpa using hi
    unfold coordinator.seeds_of_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    refine spec_bind (slice_index _ i hi) fun a ha => ?_
    have la : a.val.length = 48 := ha ▸ h _ hi
    step as ⟨p, hp, _⟩
    have hp : p.val = a.val := by rw [hp]; simp [List.slice, ← la]
    refine spec_bind (extend_spec _ _ (by rw [hp]; omega)) fun s' h' => (spec_ok _).2 ⟨_, rfl, ?_, by simp [h', hp, h2, la]; omega⟩
    rw [h', bytes_append, h1, hp, ha, List.range_succ, List.flatMap_append]; simp
  · rintro it it' s e hs
    unfold coordinator.seeds_of_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hs⟩
/-- A loop that counts the turns at which p holds. -/
theorem count_loop {K : ℕ} (n : Usize) (hn : n.val = K) (body : Span × U64 → Result (ControlFlow (Span × U64) U64))
    (p : Fin K → Prop) [DecidablePred p] (hs : ∀ (i : Usize) it it' (c : U64) (hi : i.val < K), nextOf it = ok (some i, it') → c.val ≤ i.val →
      body (it, c) ⦃ r => ∃ c' : U64, r = cont (it', c') ∧ c'.val = c.val + if p ⟨i.val, hi⟩ then 1 else 0 ⦄)
    (hd : ∀ it it' c, nextOf it = ok (none, it') → body (it, c) = ok (done c)) :
    loop body (⟨0#usize, n⟩, 0#u64) ⦃ r => r.val = (Finset.univ.filter p).card ⦄ := by
  refine index_loop body (fun i c => c.val ≤ i ∧ c.val = ∑ k ∈ Finset.range i, if h : k < K then (if p ⟨k, h⟩ then 1 else 0) else 0)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' c hi e ⟨h1, h2⟩
    refine spec_mono (hs i it it' c (hn ▸ hi) e h1) ?_
    rintro _ ⟨c', rfl, h⟩
    exact ⟨_, rfl, by split_ifs at h <;> omega, by rw [Finset.sum_range_succ, dif_pos (hn ▸ hi), ← h2, h]⟩
  · rintro it it' c e ⟨-, h⟩
    rw [hd it it' c e]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h, hn, Finset.card_filter, Finset.sum_range]
    simp
theorem bump (c : U64) (h : c.val ≤ 256) (b : Bool) :
    (c + core.convert.num.FromU64Bool.from b : Result U64) ⦃ r => r.val = c.val + if b then 1 else 0 ⦄ := by
  cases b <;> exact spec_mono (U64.add_spec (by simp [core.convert.num.FromU64Bool.from]; scalar_tac)) fun r hr => by
    simp [hr, core.convert.num.FromU64Bool.from]
theorem count_picks_spec (hK : ρ.K ≤ 256) {picks : Slice (Option rime.steer.Pick)} {mu W p} (h : ArePicks g picks.val mu W p) :
    coordinator.count_picks picks ⦃ r => r.val = (Finset.univ.filter fun k => (p k).isSome).card ⦄ := by
  unfold coordinator.count_picks coordinator.count_picks_loop
  refine count_loop (Slice.len picks) (by simpa using h.1) _ _ ?_ ?_
  · intro i it it' c hi e hc
    unfold coordinator.count_picks_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok, Std.lift]
    refine spec_bind (slice_index _ i (h.1 ▸ hi)) fun o ho => spec_bind (bump c (by omega) _) fun c' h' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h', core.option.Option.is_some, ho, ← h.isSome ⟨_, hi⟩]
  · intro it it' c e
    unfold coordinator.count_picks_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp
end Rime.Tie.Coord
