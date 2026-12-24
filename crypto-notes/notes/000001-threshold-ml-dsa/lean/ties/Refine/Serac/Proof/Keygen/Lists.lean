import Refine.Serac.Proof.Keygen.Trees
/-! # Calls that gather vectors and compute on lists -/
noncomputable section
namespace Refine.Serac.Proof.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Wire Public)
open Refine.Serac.Keygen Turn
open Refine.NunatakCores.Keygen (wd wd_set vq_polys red_of_wd polys le_wide)
open Refine.Mldsa (vq AllRed)
variable {r : run.Run}

theorem consts : keygen.program.DIGITS.val = 49 ∧ keygen.program.TOP_DIGITS.val = 9 ∧ keygen.program.CANDIDATES.val = 12 ∧
    keygen.program.TOP.val = 329 ∧ nunatak_cores.key.SLOTS.val = 256 ∧ serac.seed_engine.roots.SPARES.val = 8 := by
  simp [keygen.program.DIGITS, keygen.program.TOP_DIGITS, keygen.program.CANDIDATES, keygen.program.TOP, nunatak_cores.key.SLOTS,
    serac.seed_engine.roots.SPARES]
theorem new_val (T : Type) (n : Usize) : (alloc.vec.Vec.with_capacity T n).val = [] := rfl

theorem runs_p_spec (runs : Slice (Wire × Wire × Public)) {a b c} (ha : Cat (fun x => run.Run.wide r x.1) runs.val a)
    (hb : Cat (fun x => run.Run.wide r x.2.1) runs.val b) (hc : Cat (fun x => run.Run.public_wide r x.2.2) runs.val c)
    (h : a.length ≤ 4096 ∧ b.length ≤ 4096 ∧ c.length ≤ 4096) : keygen.runs_p r runs ⦃ x y z => x.val.val = a ∧ y.val.val = b ∧ z.val = c ⦄ := by
  have := @usize_big; have := consts; have := nonce_val
  unfold keygen.runs_p keygen.runs_p_loop
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  simp only [znew, bind_tc_ok]
  refine index_loop _ (fun k (s : zeroize.Zeroizing (alloc.vec.Vec U64) × zeroize.Zeroizing (alloc.vec.Vec U64) × alloc.vec.Vec U64) =>
    Left _ runs.val a k s.1.val.val ∧ Left _ runs.val b k s.2.1.val.val ∧ Left _ runs.val c k s.2.2.val) _ _ _ _ (by simp)
    ⟨ha.left, hb.left, hc.left⟩ ?_ ?_
  · rintro k it it' ⟨x, y, z⟩ hk e ⟨I1, I2, I3⟩
    have hk : k.val < runs.val.length := by simpa using hk
    obtain ⟨s1, a1, a2, a3, -⟩ := I1.next hk
    obtain ⟨s2, b1, b2, b3, -⟩ := I2.next hk
    obtain ⟨s3, c1, c2, c3, -⟩ := I3.next hk
    dsimp only at a3 b3 c3
    simp only [keygen.runs_p_loop.body, e, bind_tc_ok, Std.uncurry, zmut, slice_at runs k hk, a1, b1, c1]
    refine spec_bind (extend_spec' _ (fun _ => rfl) _ s1 (by omega)) fun u1 e1 => spec_bind (extend_spec' _ (fun _ => rfl) _ s2 (by omega))
      fun u2 e2 => spec_bind (extend_spec' _ (fun _ => rfl) _ s3 (by omega)) fun u3 e3 => (spec_ok _).2 ⟨_, rfl, e1 ▸ a2, e2 ▸ b2, e3 ▸ c2⟩
  · rintro it it' ⟨x, y, z⟩ e ⟨I1, I2, I3⟩
    simp only [keygen.runs_p_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, I1.done, I2.done, I3.done⟩
theorem runs_q_spec (runs : Slice (Wire × Wire × Public)) {a b c} (ha : Cat (fun x => run.Run.residues r x.1) runs.val a)
    (hb : Cat (fun x => run.Run.residues r x.2.1) runs.val b) (hc : Cat (fun x => run.Run.public_residues r x.2.2) runs.val c)
    (h : a.length ≤ 4096 ∧ b.length ≤ 4096 ∧ c.length ≤ 4096) : keygen.runs_q r runs ⦃ x y z => x.val.val = a ∧ y.val.val = b ∧ z.val = c ⦄ := by
  have := @usize_big; have := consts; have := core_val
  unfold keygen.runs_q keygen.runs_q_loop
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  simp only [znew, bind_tc_ok]
  refine index_loop _ (fun k (s : zeroize.Zeroizing (alloc.vec.Vec U32) × zeroize.Zeroizing (alloc.vec.Vec U32) × alloc.vec.Vec U32) =>
    Left _ runs.val a k s.1.val.val ∧ Left _ runs.val b k s.2.1.val.val ∧ Left _ runs.val c k s.2.2.val) _ _ _ _ (by simp)
    ⟨ha.left, hb.left, hc.left⟩ ?_ ?_
  · rintro k it it' ⟨x, y, z⟩ hk e ⟨I1, I2, I3⟩
    have hk : k.val < runs.val.length := by simpa using hk
    obtain ⟨s1, a1, a2, a3, -⟩ := I1.next hk
    obtain ⟨s2, b1, b2, b3, -⟩ := I2.next hk
    obtain ⟨s3, c1, c2, c3, -⟩ := I3.next hk
    dsimp only at a3 b3 c3
    simp only [keygen.runs_q_loop.body, e, bind_tc_ok, Std.uncurry, zmut, slice_at runs k hk, a1, b1, c1]
    refine spec_bind (extend_spec' _ (fun _ => rfl) _ s1 (by omega)) fun u1 e1 => spec_bind (extend_spec' _ (fun _ => rfl) _ s2 (by omega))
      fun u2 e2 => spec_bind (extend_spec' _ (fun _ => rfl) _ s3 (by omega)) fun u3 e3 => (spec_ok _).2 ⟨_, rfl, e1 ▸ a2, e2 ▸ b2, e3 ▸ c2⟩
  · rintro it it' ⟨x, y, z⟩ e ⟨I1, I2, I3⟩
    simp only [keygen.runs_q_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, I1.done, I2.done, I3.done⟩
theorem all_tags_spec (l : keygen.program.Layout) {a b c} (ha : Cat (fun x => run.Run.f r x.1) l.tags.val a)
    (hb : Cat (fun x => run.Run.k r x.2) l.tags.val b) (hc : Cat (run.Run.f r) l.sigmas.val c) (hl : l.sigmas.val.length = l.tags.val.length)
    (hn : l.tags.val.length ≤ 32) (h : a.length ≤ 8192 ∧ b.length ≤ 8192 ∧ c.length ≤ 8192) :
    keygen.all_tags r l ⦃ x z => x.1.val = a ∧ x.2.val = b ∧ z.val = c ⦄ := by
  have := @usize_big; have := consts; have := Keys.words_val
  unfold keygen.all_tags
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  refine spec_bind (Pₘ := fun x => x.1.val = a ∧ x.2.1.val = b ∧ x.2.2.val = c) ?_ fun ⟨_, _, _⟩ h => (spec_ok _).2 h
  unfold keygen.all_tags_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec seed_engine.fq.F × alloc.vec.Vec seed_engine.k.K × alloc.vec.Vec seed_engine.fq.F) =>
    Left _ l.tags.val a k s.1.val ∧ Left _ l.tags.val b k s.2.1.val ∧ Left _ l.sigmas.val c k s.2.2.val) _ _ _ _ (by simp)
    ⟨ha.left, hb.left, hc.left⟩ ?_ ?_
  · rintro k it it' ⟨x, y, z⟩ hk e ⟨I1, I2, I3⟩
    have hk : k.val < l.tags.val.length := by simpa using hk
    obtain ⟨s1, a1, a2, a3, -⟩ := I1.next hk
    obtain ⟨s2, b1, b2, b3, -⟩ := I2.next hk
    obtain ⟨s3, c1, c2, c3, -⟩ := I3.next (hl ▸ hk)
    dsimp only at a3 b3 c3
    simp only [keygen.all_tags_loop.body, e, bind_tc_ok, Std.uncurry, vec_at l.tags k hk, vec_at l.sigmas k (hl ▸ hk), a1, b1, c1]
    refine spec_bind (extend_spec' _ (fun _ => rfl) _ s1 (by omega)) fun u1 e1 => spec_bind (extend_spec' _ (fun _ => rfl) _ s2 (by omega))
      fun u2 e2 => spec_bind (extend_spec' _ (fun _ => rfl) _ s3 (by omega)) fun u3 e3 => (spec_ok _).2 ⟨_, rfl, e1 ▸ a2, e2 ▸ b2, e3 ▸ c2⟩
  · rintro it it' ⟨x, y, z⟩ e ⟨I1, I2, I3⟩
    simp only [keygen.all_tags_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, I1.done, I2.done, Left.done (by rw [hl]; exact I3)⟩
theorem replies_spec (runs : Slice (Wire × Public)) {a} (ha : Cat (fun x => run.Run.public_residues r x.2) runs.val a) (h : a.length ≤ 4096) :
    keygen.replies r runs ⦃ x => x.val = a ⦄ := by
  have := @usize_big
  unfold keygen.replies keygen.replies_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec U32) => Left _ runs.val a k s.val) _ _ _ _ (by simp) ha.left ?_ ?_
  · rintro k it it' x hk e I
    have hk : k.val < runs.val.length := by simpa using hk
    obtain ⟨s1, a1, a2, a3, -⟩ := I.next hk
    simp only [keygen.replies_loop.body, e, bind_tc_ok, Std.uncurry, slice_at runs k hk, a1]
    exact spec_bind (extend_spec' _ (fun _ => rfl) _ s1 (by omega)) fun u1 e1 => (spec_ok _).2 ⟨_, rfl, e1 ▸ a2⟩
  · rintro it it' x e I
    simp only [keygen.replies_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, I.done⟩

/-- The integer in [-4, P - 4) of a word under P. -/
def lifts (x : U64) : ℤ := MoulinCores.unwrapped (resP x)
theorem lifts_eq {x : U64} (h : x.val < wideP) : lifts x = if x.val < wideP - 4 then (x.val : ℤ) else x.val - wideP := by
  have e : (resP x + 4).val = (x.val + 4) % wideP := by
    rw [resP, show (x.val : Fp) + 4 = ((x.val + 4 : ℕ) : Fp) by push_cast; rfl, ZMod.val_natCast]
  have : lifts x = ((resP x + 4).val : ℤ) - 4 := rfl
  rw [this, e, wideP_eq] at *
  split <;> omega
theorem unwrapped_spec (x : U64) (h : x.val < wideP) : keygen.unwrapped x ⦃ y => y.val = lifts x ⦄ := by
  obtain ⟨p, e, hp⟩ := P_eq
  rw [lifts_eq h]
  rw [wideP_eq] at h hp ⊢
  have cast (y : U64) (h : y.val < 2 ^ 49) : (UScalar.hcast .I64 y).val = y.val := by
    rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
  unfold keygen.unwrapped
  simp only [e, bind_tc_ok, lift]
  step as ⟨i, hi⟩
  split
  · rw [if_pos (by scalar_tac), spec_ok, cast x (by omega)]
  · have a := cast x (by omega)
    have b := cast p (by omega)
    step as ⟨j, hj⟩
    rw [if_neg (by scalar_tac), hj, a, b, hp]
theorem lifted_spec (places : Slice (Wire × Public)) {a} (ha : Cat (fun x => run.Run.public_wide r x.2) places.val a) (h : a.length ≤ 4096)
    (ra : RedP a) : keygen.lifted r places ⦃ x => x.val.map (·.val) = a.map lifts ⦄ := by
  have := @usize_big
  unfold keygen.lifted keygen.lifted_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec I64) => ∃ v, Left _ places.val a k v ∧ s.val.map (·.val) = v.map lifts) _ _ _ _ (by simp)
    ⟨[], ha.left, rfl⟩ ?_ ?_
  · rintro k it it' x hk e ⟨v, I, J⟩
    have hk : k.val < places.val.length := by simpa using hk
    obtain ⟨s, a1, a2, a3, a4⟩ := I.next hk
    have lx : x.val.length = v.length := by simpa using congrArg List.length J
    simp only [keygen.lifted_loop0.body, e, bind_tc_ok, Std.uncurry, slice_at places k hk, a1]
    refine spec_bind (Pₘ := fun y => y.val.map (·.val) = (v ++ s.val).map lifts) ?_ fun y hy => (spec_ok _).2 ⟨_, rfl, _, a2, hy⟩
    unfold keygen.lifted_loop0_loop0
    refine index_loop _ (fun k (y : alloc.vec.Vec I64) => y.val.map (·.val) = (v ++ s.val.take k).map lifts) _ _ _ _ (by simp) (by simpa using J) ?_ ?_
    · intro i it it' y hi e I
      have hi : i.val < s.val.length := by simpa using hi
      have ly : y.val.length = v.length + i.val := by simpa [hi.le] using congrArg List.length I
      simp only [keygen.lifted_loop0_loop0.body, e, bind_tc_ok, Std.uncurry, slice_at s i hi]
      refine spec_bind (unwrapped_spec _ (ra _ (a4 _ (List.getElem_mem hi)))) fun u hu => ?_
      step as ⟨y', hy⟩
      exact ⟨_, rfl, by
        rw [hy, List.map_append, I, List.take_add_one, List.getElem?_eq_getElem hi, ← List.append_assoc, List.map_append (l₂ := Option.toList _)]
        exact congrArg _ (congrArg (fun x => [x]) hu)⟩
    · intro it it' y e I
      simp only [keygen.lifted_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by simpa using I⟩
  · rintro it it' x e ⟨v, I, J⟩
    simp only [keygen.lifted_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, I.done ▸ J⟩

/-- A loop that writes place i of a vector of words at turn i. -/
theorem fillP (body : Span × alloc.vec.Vec U64 → Result (ControlFlow (Span × alloc.vec.Vec U64) (alloc.vec.Vec U64))) (y : List Fp) (n : Usize)
    (s : alloc.vec.Vec U64) (hn : n.val = y.length) (hs : s.val.length = y.length)
    (st : ∀ (i : Usize) it it' (x : alloc.vec.Vec U64), i.val < y.length → x.val.length = y.length → nextOf it = ok (some i, it') →
      body (it, x) ⦃ u => ∃ v, IsP v y[i.val]! ∧ u = .cont (it', x.set i v) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (.done x)) : loop body (⟨0#usize, n⟩, s) ⦃ x => HoldsP x.val y ⦄ := by
  refine index_loop _ (fun k (x : alloc.vec.Vec U64) => x.val.length = y.length ∧ ∀ i < k, IsP x.val[i]! y[i]!) _ _ _ _ (by simp)
    ⟨hs, by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨I, J⟩
    refine spec_mono (st i it it' x (hn ▸ hi) I e) ?_
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨_, rfl, by simp [I], fun j hj => ?_⟩
    rw [alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · subst ‹j = _›; exact hv
    · exact J j (by omega)
  · rintro it it' x e ⟨I, J⟩
    rw [hd it it' x e]
    exact (spec_ok _).2 ⟨_, rfl, holdsP_of I (hn ▸ J)⟩
theorem added_spec (a b : Slice U64) (i n : Usize) {x y : List Fp} (ha : HoldsP a.val x) (hb : HoldsP b.val y) (hl : x.length = y.length)
    (h : i.val + n.val ≤ x.length) : keygen.added a b i n ⦃ v => HoldsP v.val (((List.zipWith (· + ·) x y).drop i.val).take n.val) ⦄ := by
  have la := ha.length; have lb := hb.length; have := a.property
  unfold keygen.added keygen.added_loop
  refine spec_bind (zeros_spec _) fun v hv => fillP _ _ _ _ (by simp; omega) (by simp [hv]; omega) ?_ ?_
  · intro k it it' v hk hv e
    simp only [List.length_take, List.length_drop, List.length_zipWith] at hk hv
    simp only [keygen.added_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨j, hj⟩
    step as ⟨u, hu⟩
    step as ⟨j', hj'⟩
    step as ⟨u', hu'⟩
    refine spec_bind (addP' (hu ▸ ha.at _) (hu' ▸ hb.at _)) fun w hw => ?_
    step as ⟨_, back, _, hb⟩
    refine ⟨w, ?_, by rw [hb]⟩
    rw [hj', ← hj] at hw
    rwa [getElem!_pos _ _ (by simp; omega), List.getElem_take, List.getElem_drop, List.getElem_zipWith, ← getElem!_pos x _ (by omega),
      ← getElem!_pos y _ (by omega), ← hj]
  · intro it it' x e
    simp only [keygen.added_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
theorem paired_spec (t : zeroize.Zeroizing (alloc.vec.Vec U64)) (s : alloc.vec.Vec U64) {y : List Fp} (ht : HoldsP t.val.val y) (hy : y.length = 2560)
    (hs : s.val.length = 1280) : keygen.Keygen.first_part_loop0 ⟨0#usize, profile.NONCE⟩ t s ⦃ v => HoldsP v.val (paired 1280 y) ⦄ := by
  have := nonce_val; have := ht.length; have := @usize_big
  unfold keygen.Keygen.first_part_loop0
  refine fillP _ _ _ _ (by simpa [paired]) (by simpa [paired]) ?_ ?_
  · intro k it it' v hk hv e
    simp only [paired, List.length_map, List.length_range] at hk hv
    simp only [keygen.Keygen.first_part_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, zread]
    step as ⟨u, hu⟩
    step as ⟨j, hj⟩
    step as ⟨u', hu'⟩
    have b := hu' ▸ ht.at (i := j.val) (by omega)
    refine spec_bind (mulP' (by have := b.1; rw [wideP_eq] at this; scalar_tac)) fun w hw => spec_bind (addP' (hu ▸ ht.at _) hw) fun z hz => ?_
    step as ⟨_, back, _, hb⟩
    refine ⟨z, ?_, by rw [hb]⟩
    rw [paired, get_map_range _ hk, show 1280 + k.val = j.val by omega, ← b.2]
    exact hz
  · intro it it' x e
    simp only [keygen.Keygen.first_part_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
theorem picked_spec (under : Slice U64) {y : List Fp} (h : HoldsP under.val y) (hy : y.length = 12) :
    keygen.picked under ⦃ v => nats v.val = (List.range 12).filter (y[·]! = 1) ⦄ := by
  have cs := consts; have := h.length; have := @usize_big
  unfold keygen.picked keygen.picked_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec Usize) => nats v.val = (List.range k).filter (y[·]! = 1)) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' v hi e I
    have lv : v.val.length ≤ i.val := by
      rw [← nats_length, I]; exact (List.length_filter_le ..).trans (by simp)
    simp only [keygen.picked_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨u, hu⟩
    have b := hu ▸ h.at (i := i.val) (by omega)
    have one : u = 1#u64 ↔ y[i.val]! = 1 := ⟨fun c => by rw [← b.2, c, isP_one.2], fun c => UScalar.eq_of_val_eq (by rw [b.val, isP_one.val, c])⟩
    rw [List.range_succ, List.filter_append, ← I]
    split
    · step as ⟨v', hv⟩
      exact ⟨_, rfl, by rw [hv, List.filter_cons_of_pos (by simpa using one.1 ‹_›)]; simp [nats]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by rw [List.filter_cons_of_neg (by simpa using mt one.2 ‹_›)]; simp⟩
  · intro it it' v e I
    simp only [keygen.picked_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [cs.2.2.1] at I⟩

end Refine.Serac.Proof.Keygen
