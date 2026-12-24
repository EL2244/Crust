import Refine.GlazeJoined.Proof.Pool.Entry
import Refine.MoulinUnaided.Proof.StoredCom
/-! # Link in src/listing.rs -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeJoined.Pooled.Sn
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust moulin_mpc glaze_joined
open Refine.MoulinUnaided.Wire (Wide asks ok_bind err_bind check_eq same_spec vec_at vec_clone Ends)
open Refine.Glaze (F Four cshake stream digest two eight four fp fourOf strs text Runs Canon Holds drawF draws)
open Refine.Mldsa (read Gives)
attribute [local irreducible] Glaze.Runs

theorem four_at (t : Fours) (j : Fin 4) : fourOf t j = fp t.val[j.val]! := by
  rw [fourOf, four, getElem!_pos (t.val.map fp) _ (by simp), getElem!_pos t.val _ (by simp), List.getElem_map]
theorem words_at {l : List glaze_proof.field.Fp} (h : Words l) {i : ℕ} (hi : i < l.length) : Canon l[i]! := by
  rw [getElem!_pos l i hi]; exact h _ (List.getElem_mem hi)
theorem words_four {t : Fours} (h : ∀ j < 4, Canon t.val[j]!) : Words t.val := fun y hy => by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  rw [← getElem!_pos t.val j hj]; exact h j (by simpa using hj)
variable [X : glaze_joined.Ext]
theorem link_spec (e : Slice glaze_proof.field.Fp) (he : e.val.length = 4 ∧ Words e.val) (mu : Fours) (hm : Words mu.val) (lam : Columns) (hl : Quads lam.val) :
    listing.link e mu lam ⦃ r => Words r.val ∧ fourOf r = fun j => fourOf mu j + ∑ p ∈ Finset.range 4, (lam.val.map fourOf)[p]! j * fp e.val[p]! ⦄ := by
  unfold listing.link listing.link_loop0
  refine index_loop _ (fun k (o : Fours) => ∀ j < 4, Canon o.val[j]! ∧ fp o.val[j]! = fp mu.val[j]! + ∑ p ∈ Finset.range k, fp (lam.val[p]!).val[j]! * fp e.val[p]!)
    _ _ _ _ (by simp) (fun j hj => ⟨words_at hm (by simpa), by simp⟩) ?_ ?_
  · intro p it it' o hp e' h
    have hp : p.val < 4 := hp
    simp only [listing.link_loop0.body, e', bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Pₘ := fun r : Fours => ∀ j < 4, Canon r.val[j]! ∧ fp r.val[j]! = fp o.val[j]! + fp (lam.val[p.val]!).val[j]! * fp e.val[p.val]!) ?_
      fun r hr => (spec_ok _).2 ⟨_, rfl, fun j hj => ⟨(hr j hj).1, by rw [(hr j hj).2, (h j hj).2, Finset.sum_range_succ, add_assoc]⟩⟩
    unfold listing.link_loop0_loop0
    refine index_loop _ (fun k (r : Fours) => ∀ j < 4, Canon r.val[j]! ∧ fp r.val[j]! = fp o.val[j]! +
      if j < k then fp (lam.val[p.val]!).val[j]! * fp e.val[p.val]! else 0) _ _ _ _ (by simp) (fun j hj => ⟨(h j hj).1, by simp⟩) ?_ ?_
    · intro j it it' r hj e'' q
      have hj : j.val < 4 := hj
      simp only [listing.link_loop0_loop0.body, e'', bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨b, bk, hb, hback⟩; step as ⟨u, hu⟩; step as ⟨v, hv⟩; step as ⟨y, hy⟩
      have cu : Words u.val := hl _ (hu ▸ List.getElem_mem _)
      have e1 : v = (lam.val[p.val]!).val[j.val]! := by rw [hv, hu, getElem!_pos lam.val _ (by simpa), getElem!_pos _ j.val (by simpa)]
      have e2 : y = e.val[p.val]! := by rw [hy, getElem!_pos e.val _ (by omega)]
      have old := q j.val hj
      rw [getElem!_pos r.val _ (by simpa), ← hb, if_neg (lt_irrefl _), add_zero] at old
      refine spec_bind (Glaze.mul_spec _ _ (cu _ (hv ▸ List.getElem_mem _)) (he.2 _ (hy ▸ List.getElem_mem _))) fun m hm' =>
        spec_bind (Glaze.add_assign_spec _ _ old.1 hm'.1) fun z hz => (spec_ok _).2 ⟨_, rfl, fun i hi => ?_⟩
      rw [hback, Array.set_val_eq, bang_set _ _ _ _ (by simpa)]
      split_ifs with c c' c'
      · exact ⟨hz.1, by rw [hz.2, hm'.2, old.2, c, e1, e2]⟩
      · omega
      · have := q i hi; rwa [if_pos (by omega)] at this
      · have := q i hi; rwa [if_neg (by omega)] at this
    · intro it it' r e'' q
      simp only [listing.link_loop0_loop0.body, e'', bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, fun j hj => by have := q j hj; rwa [if_pos (by simpa)] at this⟩
  · intro it it' o e' h
    simp only [listing.link_loop0.body, e', bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, words_four fun j hj => (h j hj).1, funext fun j => ?_⟩
    rw [four_at, (h j j.isLt).2, four_at]
    refine congrArg _ (Finset.sum_congr rfl fun p hp => ?_)
    have := Finset.mem_range.1 hp
    rw [getElem!_pos (lam.val.map fourOf) _ (by simpa), List.getElem_map, four_at, getElem!_pos lam.val _ (by simpa)]
variable (w : Wide) {a : Ask} (ok' : Sane a) {x : listing.Lister} {m : Member}
include w ok'
theorem toss_seed_spec {s} (h : SettingIs a s) (sid dg : Digest) (list y : Slice U8) (hl : list.length = a.set.length * a.entry) :
    listing.toss_seed s sid dg list y ⦃ r => let n := a.set.length
      Ends (fun v z => bytes v.val = z) r (do
        demand .Form ((bytes y.val).length = n * a.secret)
        demand .Opening (∀ p < n, tossCommit cshake (bytes sid.val) a.set[p]! (cut a.secret n (bytes y.val))[p]! = (cut a.entry n (bytes list.val))[p]!.drop (a.entry - 64))
        pure (digest cshake "glaze-joined/toss" [a.group, a.sn, bytes dg.val, bytes y.val])) ⦄ := by
  have big : Usize.max = 2 ^ 64 - 1 := w
  have := ok'.entry; have := ok'.few; have := ok'.secret; have ls := h.len
  have room : a.set.length * a.entry ≤ 128 * 2 ^ 23 := Nat.mul_le_mul ok'.few.2 ok'.entry.2
  have room' : a.set.length * a.secret ≤ 128 * 64 := Nat.mul_le_mul ok'.few.2 ok'.secret
  have e64 : 64 ≤ a.entry := by unfold Ask.entry; omega
  unfold listing.toss_seed
  refine spec_bind (entry_spec w ok' h) fun en hen => spec_bind (Usize.mul_spec (by simp [ls, hen]; omega)) fun t ht => ?_
  rw [if_pos (UScalar.eq_of_val_eq (by simp [ht, ls, hen, ← hl]))]
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ y.length = a.set.length * a.secret) (spec_bind (Usize.mul_spec (by simp [ls, h.secret]; omega))
    fun u hu => (spec_ok _).2 (by rw [decide_eq_true_iff, UScalar.eq_equiv, hu]; simp [ls, h.secret])) fun b hb => ?_
  cases b <;> simp only [check_is, asks, bind_tc_ok, if_true, if_false, demand, MoulinUnaided.Wire.check, bytes_length]
  · rw [if_neg fun q => absurd (hb.2 q) nofun]; exact (spec_ok _).2 rfl
  have c := hb.1 rfl
  rw [if_pos c, ok_bind]
  unfold listing.toss_seed_loop
  refine spec_bind (MoulinUnaided.Wire.every_loop _ (fun p => tossCommit cshake (bytes sid.val) a.set[p]! (cut a.secret a.set.length (bytes y.val))[p]! =
    (cut a.entry a.set.length (bytes list.val))[p]!.drop (a.entry - 64)) _ _ (fun p it it' b hp e => ?_) fun it it' b e => ?_) fun b hb => ?_
  · have hp : p.val < a.set.length := by simpa [ls] using hp
    have r1 : a.secret * (p.val + 1) ≤ a.set.length * a.secret := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hp
    have r2 : a.entry * (p.val + 1) ≤ a.set.length * a.entry := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hp
    rw [mul_add] at r1 r2
    simp only [listing.toss_seed_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, vec_at s.set (i := p) (by omega), Std.lift]
    obtain ⟨j, ej, hj⟩ := spec_imp_exists (Usize.add_spec (x := p) (y := 1#usize) (by simp; omega))
    obtain ⟨k, ek, hk⟩ := spec_imp_exists (Usize.mul_spec (x := en) (y := j) (by simp [hen, hj, mul_add]; omega))
    simp only [hen, hj, mul_add] at hk
    simp only [ej, ek, bind_tc_ok]
    refine spec_bind (Usize.mul_spec (by rw [h.secret]; omega)) fun i2 h2 => spec_bind (Usize.mul_spec (by simp [h.secret, hj, mul_add]; omega)) fun i4 h4 => ?_
    simp only [h.secret, hj, mul_add] at h2 h4
    refine spec_bind (piece (by simp at h4; omega)) fun u ⟨hu, lu⟩ => spec_bind (commitment_spec sid _ u (by simp at h4; omega)) fun d hd => ?_
    refine spec_bind (Usize.sub_spec (by simp at hk ⊢; omega)) fun i7 ⟨h7, _⟩ => spec_bind (piece (by simp at hk h7; omega)) fun v ⟨hv, _⟩ =>
      spec_bind (same_spec _ _) fun z hz => (spec_ok _).2 ⟨z, rfl, ?_⟩
    simp at h4 hk h7
    rw [hz, ← bytes_inj, to_slice_val, hd, hv, hu, h.at hp, cut_at _ _ _ hp, cut_at _ _ _ hp, List.drop_take, List.drop_drop, h2,
      show i4.val - a.secret * p.val = a.secret by omega, show k.val - i7.val = a.entry - (a.entry - 64) by omega,
      show i7.val = a.entry * p.val + (a.entry - 64) by omega]
  · simp only [listing.toss_seed_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
  simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, ls, true_and] at hb
  cases b <;> simp only [asks, bind_tc_ok, if_true, if_false, Std.lift]
  · rw [if_neg fun q => absurd (hb.2 q) nofun]; exact (spec_ok _).2 rfl
  rw [if_pos (hb.1 rfl)]
  refine spec_bind (long_spec (named _ (by simp)) _ (by have : y.val.length = _ := c; simp; omega)) fun r hr => (spec_ok _).2 ?_
  show bytes r.val = _
  simpa only [parts, to_slice_val, Array.make, List.map_cons, List.map_nil, Array.from_val, h.group, h.sn] using hr
theorem shares_spec (h : AtLink a x m) (lam : Columns) (hl : Quads lam.val) (v : alloc.vec.Vec glaze_proof.field.Fp) (hv : v.val = []) :
    listing.Lister.link_loop ⟨0#usize, x.pool.mu.len⟩ x.pool.e x.pool.mu x.pool.own_links lam v ⦃ r => Quads r.1.val ∧ r.2.val = r.1.val.flatMap (·.val) ∧
      r.1.val.map fourOf = m.pool.mu.mapIdx fun g u j => u j + ∑ p ∈ Finset.range 4, (lam.val.map fourOf)[p]! j * m.pool.e.getD (4 * g + p) 0 ⦄ := by
  have big : Usize.max = 2 ^ 64 - 1 := w
  obtain ⟨h, h1, -⟩ := h
  have := ok'.quartets; have le := h.full.e; have lm := h.full.mu
  have e1 : m.pool.e = x.pool.e.val.map fp := (congrArg Ready.e h.pool).symm
  have e2 : m.pool.mu = x.pool.mu.val.map fourOf := (congrArg Ready.mu h.pool).symm
  unfold listing.Lister.link_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec Fours × alloc.vec.Vec _) => Quads r.1.val ∧ r.2.val = r.1.val.flatMap (·.val) ∧ r.2.val.length = 4 * k ∧
    r.1.val.map fourOf = (m.pool.mu.mapIdx fun g u j => u j + ∑ p ∈ Finset.range 4, (lam.val.map fourOf)[p]! j * m.pool.e.getD (4 * g + p) 0).take k)
    _ _ _ _ (by simp) ⟨by simp [h1, Quads], by simp [h1, hv], by simp [hv], by simp [h1]⟩ ?_ ?_
  · rintro g it it' ⟨o, s⟩ hg e ⟨p1, p2, p3, p4⟩
    have hg : g.val < a.quartets := by simpa [lm] using hg
    dsimp only at p1 p2 p3 p4
    have lo : o.val.length = g.val := by have := congrArg List.length p4; simp [e2, lm] at this; omega
    simp only [listing.Lister.link_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, vec_at x.pool.mu (i := g) (by omega), Std.lift]
    step as ⟨i, hi⟩; step as ⟨i1, hi1⟩; step as ⟨i2, hi2⟩; step as ⟨u, hu, lu⟩
    have wu : Words u.val := fun y hy => h.base.kept.e y (by rw [hu] at hy; exact List.mem_of_mem_drop (List.mem_of_mem_take hy))
    refine spec_bind (link_spec u ⟨by simp only [Slice.length] at lu; omega, wu⟩ _ (h.base.kept.mu _ (by rw [getElem!_pos x.pool.mu.val _ (by omega)]; exact List.getElem_mem _))
      lam hl) fun t ht => ?_
    simp only [ct.open, bind_tc_ok]
    refine spec_bind (alloc.vec.Vec.push_spec o t (by omega)) fun o' ho' => spec_bind (extend_spec' _ (fun _ => rfl) s _ (by simp; omega)) fun s' hs' =>
      (spec_ok _).2 ⟨_, rfl, fun y hy => ?_, by simp [ho', hs', p2], by simp [hs', p3]; omega, ?_⟩
    · rw [ho'] at hy; exact (List.mem_append.1 hy).elim (p1 y) fun q => List.mem_singleton.1 q ▸ ht.1
    · rw [ho', List.map_append, p4, List.take_succ_eq_append_getElem (by simp [e2]; omega), List.map_singleton, ht.2, List.getElem_mapIdx]
      congr 2; funext j
      refine congrArg₂ (· + ·) (congrFun (by rw [getElem!_pos x.pool.mu.val _ (by omega), ← List.getElem_map fourOf (h := by simp; omega)]; exact List.getElem_of_eq e2.symm _) j) (Finset.sum_congr (M := F) rfl fun p hp => congrArg _ ?_)
      have := Finset.mem_range.1 hp
      rw [e1, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, getElem!_pos u.val _ (by simp only [Slice.length] at lu; omega)]
      simp [hu, List.slice, hi]
  · rintro it it' ⟨o, s⟩ e ⟨p1, p2, p3, p4⟩
    simp only [listing.Lister.link_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, p1, p2, by rwa [List.take_of_length_le (by simp [e2])] at p4⟩
/-- What Link gives: the seed with its columns, the shares and the entry. -/
def Linked (a : Ask) (m : Member) (x : listing.Lister) (v : Digest × alloc.vec.Vec glaze_proof.field.Fp × alloc.vec.Vec U8) (z : Member × List F × Bytes) : Prop :=
  (∃ lam, lambda cshake (bytes v.1.val) = some lam ∧ z.2.1 = lam.flatMap List.ofFn) ∧ Holds v.2.1.val (z.1.pool.own.flatMap List.ofFn) ∧
  v.2.1.val.length = 4 * a.quartets ∧ text v.2.2 = z.2.2 ∧ z.2.2.length = a.tied ∧ AtSettle a x z.1 ∧ z.1.key = m.key
theorem link_runs (h : AtLink a x m) (y : Slice U8) : Runs (x.link y) (m.link cshake a (bytes y.val)).run fun r z => Ends (Linked a m r.2) r.1 z := by
  have big : Usize.max = 2 ^ 64 - 1 := w
  have sh := shares_spec w ok' h
  obtain ⟨h, h1, h2, h3, h4, h5⟩ := h
  have s := h.base.setting; have ep := h.base.kept.party; have := ok'.proof; have seat := h.base.seat
  have es : m.pool.sid = bytes x.pool.sid.val := (congrArg Ready.sid h.pool).symm
  have en : m.pool.nu = fourOf x.pool.nu := (congrArg Ready.nu h.pool).symm
  unfold listing.Lister.link Member.link
  simp only [take_eq x h.turn, asks, bind_tc_ok, Std.uncurry_apply_pair]
  refine Runs.step (spec_mono (toss_seed_spec w ok' s x.pool.sid x.digest (alloc.vec.Vec.deref x.list) y (by rw [← h4, ← h3]; simp [text])) fun r hr => ?_)
  simp only [deref_val, show bytes x.list.val = m.list from h3, h5, ← es] at hr
  simp only [demand, MoulinUnaided.Wire.check] at hr ⊢
  split_ifs at hr ⊢ with c1 c2 c2
  rotate_left
  · obtain rfl : r = .Err .Opening := by cases r <;> simp only [Ends, ok_bind, err_bind] at hr; rw [hr]
    simp only [asks, bind_tc_ok, go_ok, go_err]; exact Runs.ok rfl
  · obtain rfl : r = .Err .Form := by cases r <;> simp only [Ends, ok_bind, err_bind] at hr; rw [hr]
    simp only [asks, bind_tc_ok, go_ok, go_err]; exact Runs.ok rfl
  · obtain rfl : r = .Err .Form := by cases r <;> simp only [Ends, ok_bind, err_bind] at hr; rw [hr]
    simp only [asks, bind_tc_ok, go_ok, go_err]; exact Runs.ok rfl
  obtain ⟨seed, rfl, hsd⟩ : ∃ v, r = .Ok v ∧ bytes v.val = digest cshake "glaze-joined/toss" [a.group, a.sn, m.dg, bytes y.val] := by
    cases r
    exacts [⟨_, rfl, hr⟩, hr.elim]
  simp only [asks, bind_tc_ok, go_ok, go_opt, ← hsd]
  refine Runs.bind (lambda_runs (w64 w) seed) fun lam l el ⟨l1, l2⟩ => ?_
  have ql : Quads lam.val := fun t ht z hz => l2 z (List.mem_flatMap.2 ⟨t, ht, hz⟩)
  refine Runs.step (spec_mono (sh lam ql _ rfl) fun ⟨own, sv⟩ ⟨o1, o2, o3⟩ => ?_)
  dsimp only at o1 o2 o3
  have up := upsilon_runs (w64 w) seed x.pool.party
  rw [ep] at up
  refine Runs.bind up fun U U' _ ⟨u1, u2⟩ => ?_
  subst u1 l1
  refine Runs.step (spec_mono ((keyBlocks (w64 w) a.L U u2).1 ⟨x.setting.layout, Array.repeat 70#usize 0#u8, x.key_seed, x.kappa, x.pool.nu⟩
    ⟨s.layout, h.base.kept.nu⟩).2.1 fun t ⟨t1, t2⟩ => ?_)
  simp only [blockOf, h.base.kappa, ← en] at t2
  simp only [ct.open, bind_tc_ok]
  refine Runs.step (spec_mono (context_spec _ _ _) fun ctx hc => Runs.step (spec_mono (key_binding_spec _ _ t t1) fun bd hbd => ?_))
  have pr := ((keyBlocks (w64 w) a.L U u2).1 ⟨x.setting.layout, ctx, x.key_seed, x.kappa, x.pool.nu⟩ ⟨s.layout, h.base.kept.nu⟩).2.2 bd
  simp only [blockOf, hc, key_block, ep, h2, h.base.kappa, ← en, ← es, hbd, t2] at pr
  refine Runs.bind pr fun pf z ez hz => ?_
  obtain ⟨k0, ek0⟩ := zeroed x.key_seed
  simp only [ek0, bind_tc_ok]
  refine Runs.step (spec_mono (write_four_spec t t1) fun e ⟨e1, e2⟩ => ?_)
  subst hz
  cases pf with
  | Err f =>
    simp only [core.result.Result.map_err, listing.Lister.link.closure.Insts.CoreOpsFunctionFnOnceTupleFailAbort.call_once, asks, bind_tc_ok]
    exact Runs.ok rfl
  | Ok π =>
  have lπ : π.val.length = a.L.keyProof := by simpa [text] using (lengths cshake a.L _ s.layout.known).2.2 _ _ _ ez
  simp only [core.result.Result.map_err, asks, bind_tc_ok, lend x.pool.ties (i := x.place) (by rw [h.base.kept.ties]; exact seat), Std.uncurry_apply_pair]
  refine Runs.some (spec_bind (extend_spec e _ (by simp [e2, lπ]; omega)) fun e' he' => (spec_ok _).2 ?_)
  have lo : own.val.length = a.quartets := by
    have := congrArg List.length o3
    rw [List.length_map, List.length_mapIdx, ← show x.pool.mu.val.map fourOf = m.pool.mu from congrArg Ready.mu h.pool, List.length_map, h.full.mu] at this
    exact this
  have te : text e' = packF (List.ofFn (tie m.kappa m.pool.nu (rowsOf U))) ++ text π := by rw [← t2, ← e1]; simp [text, he']
  refine ⟨⟨_, el, rfl⟩, ⟨o2 ▸ o1.words, ?_⟩, ?_, te, ?_, ⟨⟨{ h.base with kept := { h.base.kept with own := o1, ties := by simp [h.base.kept.ties], tied := ?_ } },
    { h.full with }, rfl, ?_, h.links⟩, lo, h3, h4⟩, rfl⟩
  · dsimp only
    rw [← o3, o2, List.flatMap_map, List.map_flatMap]
    exact List.flatMap_congr fun t ht => (holds_four (o1 t ht)).2
  · dsimp only
    rw [o2, ← lo, List.length_flatMap]; simp [mul_comm]
  · have := congrArg List.length te
    dsimp only
    rw [← this, text, bytes_length, he']; simp [e2, lπ, Ask.tied]
  · intro v hv
    simp only [alloc.vec.Vec.set_val_eq] at hv
    rcases List.mem_or_eq_of_mem_set hv with c | rfl
    exacts [h.base.kept.tied v c, t1]
  · have pl := h.pool
    simp only [readyOf, Ready.mk.injEq] at pl ⊢
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19⟩ := pl
    exact ⟨f1, f2, trivial, f4, f5, f6, f7, f8, f9, f10, f11, o3, f13, f14, by rw [alloc.vec.Vec.set_val_eq, List.map_set, f15, t2, h.base.place], f16, f17, f18, f19⟩

end Refine.GlazeJoined.Pooled.Sn
