import Refine.GlazeJoined.Proof.Pool.Settle
/-! # The reply to Link, the ready pool and a new member -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeJoined.Pooled.Sn
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust moulin_mpc glaze_joined
open Refine.MoulinUnaided.Wire (Wide asks ok_bind err_bind check_eq same_spec vec_at vec_clone Ends)
open Refine.Glaze (F Four cshake stream digest two eight four fp fourOf strs text Runs Canon Holds drawF draws)
open Refine.Mldsa (read Gives)
attribute [local irreducible] Glaze.Runs

variable [X : glaze_joined.Ext] (w : Wide) {a : Ask} (ok' : Sane a) {x : listing.Lister} {m : Member}
/-- The state of the loop over the verified places, after the verdicts t. -/
def Checked (a : Ask) (m : Member) (x : listing.Lister) (places : List ℕ) (N : alloc.vec.Vec (alloc.vec.Vec U8)) (T : alloc.vec.Vec Fours) (hold : Bool)
    (t : List (Option Four)) : Prop :=
  (hold = true ↔ (t.mapM id).isSome) ∧ T.val.length = a.set.length ∧ Quads T.val ∧ N.val.length = a.set.length ∧
  (∀ p < a.set.length, text N.val[p]! = if p ∈ places.take t.length then ((cut a.entry a.set.length m.list)[p]!).take (a.L.block.hash * a.blocks) else []) ∧
  ∀ u ∈ t.mapM id, T.val.map fourOf = (places.zip u).foldl (fun t y => t.set y.1 y.2) m.pool.ties
include w ok'
theorem settle_runs (h : AtSettle a x m) (y : Slice glaze_proof.field.Fp) (hy : Words y.val) (en : Slice U8) :
    Runs (x.settle y en) (m.settle cshake a (y.val.map fp) (bytes en.val)).run fun r z => Ends (fun _ m' => AtReady a r.2 m' ∧ m'.key = m.key) r.1 z := by
  have big : Usize.max = 2 ^ 64 - 1 := w
  obtain ⟨h, h1, h3, h4⟩ := h
  have s := h.base.setting; have seat := h.base.seat; have := ok'.proof; have := ok'.few; have := ok'.T; have ls := s.len
  have et : a.tied = 22 + a.L.keyProof := rfl
  have room : a.set.length * a.tied ≤ 128 * 2 ^ 21 := Nat.mul_le_mul ok'.few.2 (by omega)
  have pl := h.pool
  simp only [readyOf, Ready.mk.injEq] at pl
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19⟩ := pl
  have le : m.pool.e.length = x.pool.e.val.length := by rw [← f10, List.length_map]
  unfold listing.Lister.settle Member.settle
  simp only [take_eq x h.turn, asks, bind_tc_ok, Std.uncurry_apply_pair]
  refine Runs.step (spec_mono (tied_spec w ok' s) fun td htd => ?_)
  refine Runs.step (spec_mono (P₀ := fun b : Bool => b = true ↔ y.val.length = x.pool.e.val.length ∧ en.val.length = a.set.length * a.tied) ?_ fun b hb => ?_)
  · split
    · rename_i c
      exact spec_bind (Usize.mul_spec (by simp [ls, htd]; omega)) fun u hu => (spec_ok _).2 (by
        rw [decide_eq_true_iff, UScalar.eq_equiv, hu, and_iff_right (by simpa using congrArg (·.val) c)]; simp [ls, htd])
    · rename_i c
      exact (spec_ok _).2 ⟨nofun, fun q => absurd (UScalar.eq_of_val_eq (by simpa using q.1)) c⟩
  simp only [demand, MoulinUnaided.Wire.check, List.length_map, bytes_length, le]
  cases b <;> simp only [check_is, asks, bind_tc_ok, if_true, if_false]
  · rw [if_neg fun q => absurd (hb.2 q) nofun, go_err]; exact Runs.ok rfl
  obtain ⟨c1, c2⟩ := hb.1 rfl
  rw [if_pos ⟨c1, c2⟩, go_ok, go_opt]
  refine Runs.step (spec_mono (verified_spec _ _ _ (by simp [ls, s.T]; omega)) fun pv hpv => ?_)
  simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, ls, s.T, h.base.place] at hpv
  generalize ev : verified (m.place a) a.set.length a.T = places at hpv ⊢
  have lp : pv.val.length = places.length := by rw [← hpv]; simp [nats]
  have inside (i : ℕ) (hi : i < places.length) : (pv.val[i]!).val = places[i]! ∧ places[i]! < a.set.length := by
    refine ⟨by simp [← hpv, nats, lp ▸ hi], verified_lt (place := m.place a) (T := a.T) (by omega) ?_⟩
    rw [ev, getElem!_pos places i hi]; exact List.getElem_mem hi
  have each : places = (List.range' 0 places.length).map (places[·]!) := List.ext_getElem (by simp) fun i h _ => by simp [h]
  let F (N : alloc.vec.Vec (alloc.vec.Vec U8)) (T : alloc.vec.Vec Fours) (hold : Bool) := (x.setting, x.place, listing.Turn.Over, x.kappa, x.coins, x.secret,
    x.key_seed, x.early, x.roots, x.entry, x.list, x.digest, x.pool.sid, x.pool.last, x.pool.toss, x.pool.set, x.pool.party, x.pool.group, x.pool.«name»,
    x.pool.blocks, x.pool.per_block, x.pool.e, x.pool.mu, x.pool.own_links, x.pool.links, N, T, x.pool.seeds, x.pool.caps, x.pool.leaves, x.pool.nu,
    x.pool.early, x.pool.roots, x.pool.halves, hold)
  refine Runs.bind (Q := fun r t => t.length = places.length ∧ ∃ N T hold, r = F N T hold ∧ Checked a m x places N T hold t) ?_ ?_
  · conv => arg 2; rw [each, List.mapM_map]
    unfold listing.Lister.settle_loop0
    refine runs_each _ _ (fun r t => ∃ N T hold, r = F N T hold ∧ Checked a m x places N T hold t) _ 0#usize pv.len _ (by simp [lp]) _
      ⟨_, _, _, rfl, by simp, h.base.kept.ties, h.base.kept.tied, h.base.kept.nodes, fun p hp => ?_, fun u hu => by cases hu; simpa using f15⟩ ?_ ?_
    · have := congrArg (·[p]!) f14
      simpa [owned, hp, h.base.kept.nodes, text] using this
    · rintro i it it' _ t hi ht e ⟨N, T, hold, rfl, k1, k2, k3, k4, k5, k6⟩
      have hi : i.val = t.length := by simpa using hi
      obtain ⟨ep, hp⟩ := inside i (by omega)
      have r2 : a.tied * (places[i.val]! + 1) ≤ a.set.length * a.tied := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hp
      rw [mul_add] at r2
      simp only [listing.Lister.settle_loop0.body, F, e, bind_tc_ok, Std.uncurry_apply_pair, vec_at pv (i := i) (by omega), Function.comp]
      generalize pv.val[i.val]! = p at ep ⊢
      rw [← ep] at r2 hp ⊢
      have one : (1#usize).val = 1 := rfl
      refine Runs.step (spec_mono (Usize.mul_spec (by rw [htd]; omega)) fun i5 h5 => Runs.step (spec_mono (Usize.add_spec (by simp; omega)) fun i6 h6 =>
        Runs.step (spec_mono (Usize.mul_spec (by rw [htd, h6, mul_add, one]; omega)) fun i7 h7 => ?_)))
      rw [htd] at h5; rw [htd, h6, mul_add, one] at h7
      refine Runs.step (spec_mono (piece (by simp only [Slice.length]; omega)) fun u ⟨hu, lu⟩ => ?_)
      rw [show i7.val - i5.val = a.tied by omega] at hu lu
      rw [cut_at _ _ _ hp, ← h5, ← hu, ← Option.map_id' (x := m.accepts ..)]
      refine Runs.map (accepts_runs w ok' (x := { x with turn := .Over, pool := { x.pool with nodes := N, ties := T } }) s ⟨h3, h4⟩ hp ⟨f1, f3⟩ k2 u lu) ?_
      rintro ⟨b, _⟩ z - ⟨q1, T', rfl, q2, q3⟩
      dsimp only [Std.uncurry_apply_pair] at q1 q2 q3 ⊢
      refine spec_bind (nodes_spec w ok' (m := m) s ⟨h3, h4⟩ hp) fun v ⟨hv, _⟩ => ?_
      rw [lend N (i := p) (by omega), bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, N.set p v, T', hold && b, rfl, ?_, ?_, ?_, by simp [k4], fun j hj => ?_, fun u hu => ?_⟩
      · rw [all_snoc, Bool.and_eq_true, k1, q1]; cases t.mapM id <;> cases z <;> simp
      · rcases q2 with rfl | ⟨_, _, rfl⟩ <;> simp [k2]
      · rcases q2 with rfl | ⟨c, hc, rfl⟩
        · exact k3
        · intro v hv
          simp only [alloc.vec.Vec.set_val_eq] at hv
          exact (List.mem_or_eq_of_mem_set hv).elim (k3 v) fun q => q ▸ hc
      · rw [alloc.vec.Vec.set_val_eq, bang_set _ _ _ _ (by omega), List.length_append, List.length_singleton, List.take_succ_eq_append_getElem ht,
          ← getElem!_pos places _ ht, ← hi, ← ep]
        split_ifs with c c' c'
        · rw [hv, c]
        · exact absurd (by simp [c]) c'
        · rw [k5 j hj, if_pos (by simpa [c, hi] using c')]
        · rw [k5 j hj, if_neg (by simpa [c, hi] using c')]
      · rw [all_snoc, Option.mem_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
        obtain ⟨u', hu', hz⟩ := hu
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hz
        obtain ⟨c, rfl, rfl⟩ := q3 v hv
        rw [zip_snoc _ _ _ (by rw [all_length hu']; exact ht), List.foldl_append, ← k6 u' hu', all_length hu', ← hi, ← ep]
        simp [List.map_set]
    · rintro it it' _ t e ht ⟨N, T, hold, rfl, k⟩
      simp only [listing.Lister.settle_loop0.body, F, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, ht, N, T, hold, rfl, k⟩
  rintro _ t - ⟨lt, N, T, hold, rfl, k1, k2, k3, k4, k5, k6⟩
  simp only [F, Std.uncurry_apply_pair]
  rcases e : t.mapM id with _ | ties <;> rw [e] at k1 <;> cases hold <;> simp only [Option.isSome_none, Option.isSome_some, reduceCtorEq, iff_true, iff_false, not_true] at k1 <;>
    simp only [asks, bind_tc_ok, if_true, if_false]
  · exact Runs.ok rfl
  refine Runs.some (spec_bind (nodes_spec w ok' (m := m) s ⟨h3, h4⟩ seat) fun v ⟨hv, lv⟩ => ?_)
  rw [lend N (i := x.place) (by omega)]
  simp only [bind_tc_ok, Std.uncurry_apply_pair, s.tossed, Bool.false_eq_true, if_false]
  refine spec_bind (Usize.div_spec _ (by simp)) fun q hq => spec_bind (links_spec w ok' y ⟨c1.trans h.full.e, hy⟩ q (by simp [hq, c1, h.full.e]) _ h.links)
    fun lk ⟨l1, l2⟩ => (spec_ok _).2 ?_
  rw [lt, List.take_length] at k5
  have nodes (p : ℕ) (hp : p < a.set.length) : text (N.val.set x.place.val v)[p]! =
      if p = m.place a ∨ p ∈ places then ((cut a.entry a.set.length m.list)[p]!).take (a.L.block.hash * a.blocks) else [] := by
    rw [bang_set _ _ _ _ (by omega), ← h.base.place]
    split_ifs with c c' c'
    · rw [hv, c]
    · exact absurd (.inl c) c'
    · rw [k5 p hp, if_pos (c'.resolve_left c)]
    · rw [k5 p hp, if_neg fun z => c' (.inr z)]
  refine ⟨⟨{ h.base with kept := { h.base.kept with nodes := by simp [k4], ties := k2, links := l1, tied := k3 } }, { h.full with }, rfl, ?_, h1,
    by simpa using congrArg List.length l2, fun l hl => ?_⟩, rfl⟩
  · simp only [readyOf, Ready.mk.injEq]
    refine ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, l2, List.ext_getElem (by simp [owned, k4, cut]) fun p p1 p2 => ?_, k6 _ e, f16, f17, f18, f19⟩
    have hp : p < a.set.length := by simpa [cut] using p2
    have := nodes p hp
    rw [getElem!_pos (N.val.set _ _) _ (by simp; omega), getElem!_pos (cut ..) _ (by simpa [cut])] at this
    simp only [owned, alloc.vec.Vec.set_val_eq, List.getElem_map, List.getElem_mapIdx]; exact this
  · have hl : l ∈ places := ev ▸ hl
    have lt : l < a.set.length := verified_lt (place := m.place a) (T := a.T) (by omega) (ev ▸ hl)
    have := congrArg List.length (nodes l lt)
    have r2 : a.entry * (l + 1) ≤ a.set.length * a.entry := by rw [mul_comm]; exact Nat.mul_le_mul_right _ lt
    have le : a.L.block.hash * a.blocks ≤ a.entry := by unfold Ask.entry; omega
    rw [if_pos (.inr hl), cut_at _ _ _ lt, text, bytes_length, List.length_take, List.length_take, List.length_drop, h4] at this
    rw [mul_add] at r2
    simp only [alloc.vec.Vec.set_val_eq]; omega
theorem empty_spec {s : listing.Setting} (h : SettingIs a s) {p : Usize} (hp : p.val < a.set.length) : pool.Ready.empty s p ⦃ r => Kept a a.set[p.val]! r ∧
    readyOf r = ⟨zeros 64, zeros 64, zeros 64, a.set, a.set[p.val]!, a.group, a.sn, a.blocks, a.per, [], [], [], [], .replicate a.set.length [], a.set.map 0,
      strs r.seeds.val, [], [], 0⟩ ∧ r.caps.val = [] ∧ r.leaves.val = [] ∧ r.own_links.val = [] ∧ r.links.val = [] ⦄ := by
  have z : bytes (Array.repeat 64#usize 0#u8).val = zeros 64 := by decide
  have z4 : Words (Array.repeat 4#usize glaze_proof.field.Fp.ZERO).val ∧ fourOf (Array.repeat 4#usize glaze_proof.field.Fp.ZERO) = 0 :=
    ⟨fun y hy => List.eq_of_mem_replicate (Array.repeat_val .. ▸ hy) ▸ Glaze.zero_canon, funext fun j => by rw [four_at]; fin_cases j <;> exact Glaze.zero_fp⟩
  have arr {T N} (i : core.clone.Clone T) (hi : ∀ y, i.clone y = ok y) (x : Std.Array T N) : core.array.CloneArray.clone i x = ok x := by
    obtain ⟨y, e, h⟩ := spec_imp_exists (core.array.CloneArray.clone_spec i x fun _ _ => hi _)
    rw [e, ← h]
  unfold pool.Ready.empty
  rw [vec_clone _ _ fun _ => rfl, bind_tc_ok, vec_at _ (by rw [h.len]; exact hp), bind_tc_ok]
  refine spec_bind (quartets_spec w ok' h) fun _ _ => spec_bind (quartets_spec w ok' h) fun _ _ =>
    spec_bind (alloc.vec.from_elem_spec _ _ _ (Rust.vec_clone _)) fun v3 h3 => spec_bind (alloc.vec.from_elem_spec _ _ _ (arr _ (fun _ => rfl) _)) fun v4 h4 =>
    spec_bind (alloc.vec.from_elem_spec _ _ _ (arr _ (fun _ => rfl) _)) fun v5 h5 => spec_bind (alloc.vec.from_elem_spec _ _ _ (Rust.vec_clone _)) fun v8 h8 =>
    (spec_ok _).2 ⟨⟨h.set, h.at hp, h.blocks, by simp [h5.1, h.blocks], by simp [h3.1, h.len], by simp [h4.1, h.len], ⟨z, rfl, fun y hy => ?_⟩, nofun, z4.1, nofun,
      nofun, nofun, fun y hy => ?_⟩, ?_, rfl, rfl, rfl, rfl⟩
  · rw [h8.1] at hy; rw [List.eq_of_mem_replicate hy]; rfl
  · rw [h4.1] at hy; exact List.eq_of_mem_replicate hy ▸ z4.1
  · simp only [readyOf, z, h.set, h.at hp, h.group, h.sn, h.blocks, h.per, h3.1, h4.1, z4.2, owned, List.map_replicate, alloc.vec.Vec.len_val,
      alloc.vec.Vec.length, h.len]
    rw [show a.set.map (0 : ℕ → Four) = .replicate a.set.length 0 from List.map_const']; rfl
theorem ready_spec (h : AtReady a x m) (d : Digest) : x.ready d ⦃ r => ∃ p, r.1 = .Ok p ∧ Gave a p { m.pool with last := bytes d.val } ⦄ := by
  obtain ⟨h, f, t, e, lo, ll, ln⟩ := h
  have k := h.kept
  have ls : x.pool.set.val.length = a.set.length := by rw [← k.set]; simp [nats]
  unfold listing.Lister.ready
  simp only [take_eq x t, asks, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (empty_spec w ok' h.setting h.seat) fun _ _ => (spec_ok _).2 ⟨_, rfl, by rw [← e]; rfl, k.other, fun Γ e1 e2 e3 => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact ⟨k.blocks ▸ ok'.blocks, k.seeds.trans k.blocks.symm, f.caps.trans k.blocks.symm, f.leaves.1.trans k.blocks.symm⟩
  · rw [e1, e2]; exact f.leaves.2
  · have : (x.pool.blocks.val * Γ.per + 3) / 4 = a.quartets := by rw [e2, k.blocks]; rfl
    exact ⟨this ▸ f.e, this ▸ f.mu, this ▸ lo, this ▸ ll⟩
  · refine ⟨k.nodes.trans ls.symm, k.ties.trans ls.symm, fun l hl => ?_⟩
    rw [e1]
    refine (ln l ?_).trans (by rw [← k.blocks])
    simpa only [core.mem.replace, k.set, k.party, e3, alloc.vec.Vec.length, ls, Member.place] using hl
  · intro y hy
    simp only [core.mem.replace, List.mem_append, List.mem_flatMap, List.mem_cons] at hy
    rcases hy with c | ⟨t, (((rfl | c) | c) | c) | c, hy⟩
    exacts [k.e y c, k.nu y hy, k.mu t c y hy, k.own t c y hy, k.links t c y hy, k.tied t c y hy]

end Refine.GlazeJoined.Pooled.Sn
