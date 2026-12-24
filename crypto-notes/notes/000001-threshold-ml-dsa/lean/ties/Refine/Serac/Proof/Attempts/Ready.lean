import Refine.Serac.Proof.Attempts.Pass
/-! # The attempts of a signer, and the pass -/
noncomputable section
namespace Refine.Serac.Proof.Att
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open seed_engine (Abort run.Run store.Data)
open seed_engine.program (Plan Program Wire Public Place)
open Refine.SeedEngine.Batch (listed lanesOf Planes)
open Refine.SeedEngine.Batch.Build (word vec word_val word_eq word_of_val)
open Refine.NunatakCores (lists keeps runs placesIn groupsIn block deg pairs spread Cores)
open Refine.NunatakCores.Proof (mem_listed listed_length inSlot_length inSlot_nodup mem_inSlot)
open Refine.NunatakCores.Prep (toSlot fromSlot placed originsOf HoldsQ HoldsN HoldPlanes chunk rankOf Void)
open nunatak_cores.layout (Origin Fresh Slot)
open serac.attempts (Layout)
open Refine.Serac.Attempts
set_option maxRecDepth 8000
instance : Inhabited Attempt := ⟨⟨False, [], [], [], [], 0⟩⟩
variable {p : profile.Profile} {r r' : run.Run} {sh : key.Share} {b : attempts.Batch} {y : State}

theorem reads_both (n x z) : Reads (both n x z) :=
  (reads_overF _).then fun _ => (reads_overK _).then fun _ => (reads_need _).then fun _ => reads_pure _
theorem both_some {n x z v} (h : both n x z r = some (.ok v, r')) : ∃ u w, x.1 = .F u ∧ z.1 = .K w ∧ u.val.length = n ∧ w.val.length = n ∧
    ∀ k (a : k < u.val.length) (c : k < w.val.length), IsTag (u.val[k], w.val[k]) v[k]! ∧ v[k]? = some v[k]! := by
  obtain ⟨a, f1, h⟩ := (reads_overF _).bind h
  obtain ⟨c, f2, h⟩ := (reads_overK _).bind h
  obtain ⟨⟨l1, l2⟩, h⟩ := need_bind h
  cases pure_some h
  obtain ⟨u, g1, -, -, g2, rfl⟩ := overF_some f1
  obtain ⟨w, g3, -, -, rfl⟩ := overK_some f2
  simp only [elsF, elsK, List.length_map] at l1 l2
  refine ⟨u, w, g1, g3, l1, l2, fun k a c => ?_⟩
  have lt : k < ((elsF u.val).zip (elsK w.val)).length := by simp [elsF, elsK]; omega
  rw [getElem!_pos _ k lt]
  exact ⟨⟨⟨g2 _ (List.getElem_mem a), by simp [elsF]⟩, by simp [elsK]⟩, List.getElem?_eq_getElem lt⟩
theorem masks_spec (tags : Slice nunatak_cores.layout.Tags) (k : Usize) {n out} (hk : k.val < n) (hl : tags.val.length ≤ 32)
    (e : tags.val.mapM (fun t => (do both n (← Turn.point t.residues.2) (← Turn.point t.bits.2) : Turn _)) r = some (.ok out, r')) :
    attempts.masks r tags k ⦃ v => List.Forall₂ IsTag v.val (out.map (·[k.val]!)) ⦄ := by
  have all := mapM_reads (fun _ _ => (reads_point _).then fun _ => (reads_point _).then fun _ => reads_both _ _ _) e
  have lo := all.length_eq
  unfold attempts.masks attempts.masks_loop
  refine index_loop _ (fun i (v : alloc.vec.Vec _) => List.Forall₂ IsTag v.val ((out.map (·[k.val]!)).take i)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' v hi en hv
    have hi' : i.val < tags.val.length := by simpa using hi
    have one := List.forall₂_iff_get.1 all |>.2 _ hi' (by omega)
    obtain ⟨x, f1, one⟩ := (reads_point _).bind one
    obtain ⟨z, f2, one⟩ := (reads_point _).bind one
    obtain ⟨u, w, g1, g2, l1, l2, g3⟩ := both_some one
    have lv : v.val.length ≤ i.val := hv.length_eq ▸ List.length_take_le ..
    simp only [List.get_eq_getElem] at f1 f2 g3
    simp only [attempts.masks_loop.body, en, bind_tc_ok]
    step as ⟨t, ht⟩
    rw [← ht] at f1 f2
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := t
    simp only [Std.uncurry_apply_pair, f_eq f1 g1, bind_tc_ok]
    have : k.val < u.deref.val.length := by rw [deref_val]; omega
    step as ⟨f, hf⟩
    step as ⟨t, ht'⟩
    rw [← ht] at ht'
    subst ht'
    simp only [Std.uncurry_apply_pair, k_eq f2 g2, bind_tc_ok]
    have : k.val < w.deref.val.length := by rw [deref_val]; omega
    step as ⟨c, hc⟩
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, hv' ▸ forall₂_snoc hv (by simp; omega) ?_⟩
    simpa [hf, hc] using (g3 k.val (by omega) (by omega)).1
  · intro it it' v en hv
    simp only [attempts.masks_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lo])] at hv⟩
theorem shown_spec (tags : Slice nunatak_cores.layout.Tags) (k j : Usize) {n out} (hk : k.val < n) (hj : tags.val ≠ [] → j.val < tags.val.length)
    (e : tags.val[j.val]?.toList.mapM (fun t => (do both n (← Turn.replied t.residues.1) (← Turn.replied t.bits.1) : Turn _)) r = some (.ok out, r')) :
    attempts.shown r tags k j ⦃ v => IsTag v (out.flatten[k.val]?.getD 0) ⦄ := by
  have all := mapM_reads (fun _ _ => (reads_replied _).then fun _ => (reads_replied _).then fun _ => reads_both _ _ _) e
  unfold attempts.shown
  step as ⟨c, hc⟩
  split
  · have : tags.val = [] := by simp_all
    simp only [this, List.getElem?_nil, Option.toList_none, List.forall₂_nil_left_iff] at all
    subst all
    exact .ret ⟨isF_zero, elK_zero⟩
  · have lt := hj fun z => by simp_all
    rw [List.getElem?_eq_getElem lt, Option.toList_some] at all
    obtain ⟨o, _, one, none', rfl⟩ := List.forall₂_cons_left_iff.1 all
    cases none'
    obtain ⟨x, f1, one⟩ := (reads_replied _).bind one
    obtain ⟨z, f2, one⟩ := (reads_replied _).bind one
    obtain ⟨u, w, g1, g2, l1, l2, g3⟩ := both_some one
    step as ⟨t, ht⟩
    rw [← ht] at f1 f2
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := t
    simp only [Std.uncurry_apply_pair]
    step with private_f_eq f1 g1 as ⟨s, hs⟩
    have : k.val < s.val.length := by rw [hs]; omega
    step as ⟨f, hf⟩
    step as ⟨t, ht'⟩
    rw [← ht] at ht'
    subst ht'
    simp only [Std.uncurry_apply_pair]
    step with private_k_eq f2 g2 as ⟨s', hs'⟩
    have : k.val < s'.val.length := by rw [hs']; omega
    step as ⟨c', hc'⟩
    obtain ⟨g4, g5⟩ := g3 k.val (by omega) (by omega)
    rw [List.flatten_singleton, g5, Option.getD_some, hf, hc']
    simp only [hs, hs']
    exact g4

/-- What the machine reads for attempt k at signer number j. -/
def readyAt (sh : key.Share) (L : Layout) (b : State) (j k : ℕ) : Turn Attempt := do
  let p := sh.group.profile
  let n := b.count p
  let w ← (List.range 4).mapM fun e => byPlaces sh L (stages p) (k * stages p) b.carried.length (·.w.val[e]!)
  let (listed, J) := (← Turn.clear (← Turn.told L.difference.2.2), ← reply sh L n)
  let masks ← L.tags.val.mapM fun t => do both n (← Turn.point t.residues.2) (← Turn.point t.bits.2)
  let own ← L.tags.val[j]?.toList.mapM fun t => do both n (← Turn.replied t.residues.1) (← Turn.replied t.bits.1)
  Turn.need (listed.length = n * T p ∧ b.y.length = n * 1280)
  pure (⟨Void (listed.map Bool.toNat) (T p) n k, chunk J 1536 k, w, chunk b.y 1280 k, masks.map (·[k]!), own.flatten[k]?.getD 0⟩ : Attempt)
theorem reads_reply (L n) : Reads (reply sh L n) :=
  (reads_told _).then fun _ => (reads_residues _).then fun _ => (reads_need _).then fun _ => reads_pure _
theorem reads_masks (n) (l : List nunatak_cores.layout.Tags) : Reads (l.mapM fun t => (do both n (← Turn.point t.residues.2) (← Turn.point t.bits.2) : Turn _)) :=
  Reads.mapM fun _ _ => (reads_point _).then fun _ => (reads_point _).then fun _ => reads_both _ _ _
theorem reads_own (n) (l : List nunatak_cores.layout.Tags) : Reads (l.mapM fun t => (do both n (← Turn.replied t.residues.1) (← Turn.replied t.bits.1) : Turn _)) :=
  Reads.mapM fun _ _ => (reads_replied _).then fun _ => (reads_replied _).then fun _ => reads_both _ _ _
theorem reads_readyAt (L j k) : Reads (readyAt sh L y j k) :=
  (Reads.mapM fun _ _ => reads_byPlaces _ _ _ _).then fun _ => (reads_told _).then fun _ => (reads_clear _).then fun _ => (reads_reply _ _).then fun _ =>
    (reads_masks _ _).then fun _ => (reads_own _ _).then fun _ => (reads_need _).then fun _ => reads_pure _
def IsReady (p : profile.Profile) (x : attempts.Attempt) (z : Attempt) : Prop := IsAttempt (deg p.cores) x z ∧ FitAttempt p x
/-- A digit of W. -/
def IsDigit (m : ℕ) (a : alloc.vec.Vec U64) (x : List K) : Prop := x.length = 1536 ∧ Planes m m x.length a.val x
theorem digits_spec (W : Words64) (hp : Row sh.group.profile) {l L} (S : Shaped sh.group.profile l L) (k : Usize)
    (hk : k.val < l.length / stages sh.group.profile) {w : List (List K)} (lw : w.length = 4) (ew : ∀ e < 4, byPlaces sh L (stages sh.group.profile)
      (k.val * stages sh.group.profile) l.length (·.w.val[e]!) r = some (.ok w[e]!, r)) :
    attempts.Batch.attempt_loop ⟨0#usize, 4#usize⟩ sh.group.profile k L r (alloc.vec.Vec.new _) ⦃ v =>
      v.1 = sh.group.profile ∧ v.2.1 = L ∧ List.Forall₂ (IsDigit (deg sh.group.profile.cores)) v.2.2.val w ⦄ := by
  unfold attempts.Batch.attempt_loop
  refine index_loop _ (fun i (v : alloc.vec.Vec _) => List.Forall₂ (IsDigit (deg sh.group.profile.cores)) v.val (w.take i)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' v hi en hv
    have hi' : i.val < 4 := hi
    have lv : v.val.length ≤ i.val := hv.length_eq ▸ List.length_take_le ..
    simp only [attempts.Batch.attempt_loop.body, en, bind_tc_ok]
    step with digit_spec W hp S k i hk hi' (ew i.val hi') as ⟨x, h1, h2⟩
    rw [getElem!_pos w _ (by omega)] at h1 h2
    have one : IsDigit _ x _ := ⟨h2, h1⟩
    clear h1 h2 ew
    step as ⟨v', hv'⟩
    exact ⟨_, rfl, hv' ▸ forall₂_snoc hv (by omega) one⟩
  · intro it it' v en hv
    simp only [attempts.Batch.attempt_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, by rwa [List.take_of_length_le (by simp [lw])] at hv⟩
set_option maxHeartbeats 800000 in
theorem attempt_spec (W : Words64) (F : FitShare sh) (P : Prepares sh b y) (k j : Usize) (hk : k.val < y.count sh.group.profile)
    (hj : j.val < T sh.group.profile) {a} (e : readyAt sh b.layout y j.val k.val b.run = some (.ok a, r')) :
    attempts.Batch.attempt b sh.group.profile k j ⦃ x => IsReady sh.group.profile x a ⦄ := by
  have hp := F.group.row
  have S := P.layout.1
  obtain ⟨w, e1, e⟩ := (Reads.mapM fun _ _ => reads_byPlaces _ _ _ _).bind e
  obtain ⟨d1, e2, e⟩ := (reads_told _).bind e
  obtain ⟨ls, e3, e⟩ := (reads_clear _).bind e
  obtain ⟨J, e4, e⟩ := (reads_reply _ _).bind e
  obtain ⟨masks, e5, e⟩ := (reads_masks _ _).bind e
  obtain ⟨own, e6, e⟩ := (reads_own _ _).bind e
  obtain ⟨⟨n1, n2⟩, e⟩ := need_bind e
  cases pure_some e
  obtain ⟨d2, e7, e4⟩ := (reads_told _).bind e4
  obtain ⟨J', e8, e4⟩ := (reads_residues _).bind e4
  obtain ⟨⟨n3, n4⟩, e4⟩ := need_bind e4
  cases pure_some e4
  obtain ⟨u1, g1, g2, -, rfl⟩ := clear_some e3
  obtain ⟨u2, g3, -, -, g4, rfl⟩ := residues_some e8
  obtain ⟨lw, ew⟩ := range_reads (fun _ => reads_byPlaces _ _ _ _) e1
  obtain ⟨lf, -, n128, -⟩ := Shaped.count hp S
  have z := hp.fields; have zs := hp.sizes; have C := core_val; have N := nonce_val; have lt := S.tags
  have l5 := (mapM_reads (fun _ _ => (reads_point _).then fun _ => (reads_point _).then fun _ => reads_both _ _ _) e5).length_eq
  have m5 := masks_spec b.layout.tags.deref k hk (by rw [deref_val, lt]; split <;> omega) (by rw [deref_val]; exact e5)
  have m6 := shown_spec b.layout.tags.deref k j hk (by
    rw [deref_val]; intro g; have := List.length_pos_iff.2 g; rw [lt] at this ⊢; split at this <;> simp_all) (by rw [deref_val]; exact e6)
  have m1 := digits_spec W hp S k hk lw ew
  clear e e1 e3 e4 e5 e6 e8 ew
  obtain ⟨y1, y2⟩ := P.noise.1
  simp only [List.length_map, List.length_range] at n1 n3
  rw [← y2, nats_length] at n2
  have ln : b.layout.from.len.val = y.count sh.group.profile := by simpa [State.count] using lf
  rw [← State.count] at n128
  unfold attempts.Batch.attempt
  refine spec_bind m1 ?_
  rintro ⟨_, L, v⟩ ⟨rfl, eL, hv⟩
  obtain rfl : b.layout = L := eL.symm
  obtain ⟨d0, da, db, ed⟩ : ∃ a c d, b.layout.difference = (a, c, d) := ⟨_, _, _, rfl⟩
  simp only [ed] at e2 e7
  simp only [Std.uncurry_apply_pair, ed, public_bits_eq e2 g1, public_residues_eq e7 g3, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  step with void_spec u1.deref sh.group.profile.t b.layout.from.len k (by rw [deref_val, g2, n1, ln]) (by omega) (by omega) (by omega) as ⟨vo, hvo⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  rw [C] at h1 h3
  have : i3.val ≤ u2.deref.val.length := by rw [deref_val]; omega
  step as ⟨s2, hs2⟩
  step as ⟨v1, hv1⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  rw [N] at h4 h6
  step as ⟨s3, hs3⟩
  step as ⟨v2, hv2⟩
  step with m5 as ⟨v3, hv3⟩
  step with m6 as ⟨sw, hsw⟩
  have ed1 : v1.val = chunk u2.val 1536 k.val := by rw [← run_of _ h1 (h2 ▸ h3), ← deref_val u2, ← hs2, hv1]; rfl
  have ey : v2.val = chunk b.y.val.val 1280 k.val := by rw [← run_of _ h4 (h5 ▸ h6), ← hs3, hv2]; rfl
  have val (x) (hx : x ∈ u2.val) : (res x).val = x.val := by rw [res, ZMod.val_natCast, Nat.mod_eq_of_lt (g4 x hx)]
  have ry : Red v2.val := fun x hx => y1 x (mem_chunk (ey ▸ hx))
  refine ⟨⟨by rw [hvo, n1, void_iff _ hk, ln, deref_val], ?_, hv.imp fun _ _ h => h.2, ⟨ry, by rw [ey, nats, map_chunk, ← nats, y2]⟩, hv3, hsw⟩,
    by rw [ed1, chunk_length (by omega)], fun x hx => ?_, ⟨hv.length_eq.trans lw, fun x hx => ?_⟩, ⟨by rw [ey, chunk_length (by omega)], ry⟩,
    ⟨?_, fun x hx => ?_⟩, hsw.1.1⟩
  · rw [ed1, nats, map_chunk]
    exact congrArg (chunk · 1536 k.val) ((List.map_congr_left fun x hx => (val x hx).symm).trans List.map_map.symm)
  · have m := mem_chunk (ed1 ▸ hx)
    exact val x m ▸ n4 _ (List.mem_map_of_mem m)
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨a, c⟩ := List.forall₂_iff_get.1 hv |>.2 i hi (hv.length_eq ▸ hi)
    exact c.1.trans (by rw [a])
  · rw [hv3.length_eq, List.length_map, ← l5, lt]; rfl
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact (List.forall₂_iff_get.1 hv3 |>.2 i hi (hv3.length_eq ▸ hi)).1.1
theorem attempts_spec (W : Words64) (F : FitShare sh) (P : Prepares sh b y) {out}
    (e : (rankOf b.layout.signers.val sh.me.val).toList.mapM (fun j => (List.range (y.count sh.group.profile)).mapM (readyAt sh b.layout y j)) b.run =
      some (.ok out, r')) : attempts.Batch.attempts b sh.group.profile ⦃ v => List.Forall₂ (IsReady sh.group.profile) v.val out.flatten ⦄ := by
  have hp := F.group.row
  have all := mapM_reads (fun _ _ => Reads.mapM fun _ _ => reads_readyAt _ _ _) e
  obtain ⟨lf, -, n128, -⟩ := Shaped.count hp P.layout.1
  have rk := P.layout.2
  unfold attempts.Batch.attempts
  cases er : b.rank with
  | none =>
    rw [← rk, er] at all
    cases all
    exact .ret .nil
  | some j =>
    rw [er] at rk
    rw [← rk] at all
    obtain ⟨o, _, one, none', rfl⟩ := List.forall₂_cons_left_iff.1 all
    cases none'
    obtain ⟨lo, eo⟩ := range_reads (fun _ => reads_readyAt _ _ _) one
    have z := hp.sizes; have := F.me
    have hj := (rank_lt P.layout.1.order.1 (by omega) rk.symm).1
    have ln : b.layout.from.len.val = y.count sh.group.profile := by simpa [State.count] using lf
    rw [← State.count] at n128
    unfold attempts.Batch.attempts_loop
    rw [List.flatten_singleton]
    refine index_loop _ (fun i (v : alloc.vec.Vec _) => List.Forall₂ (IsReady sh.group.profile) v.val (o.take i)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' v hi en hv
      have lv : v.val.length ≤ i.val := hv.length_eq ▸ List.length_take_le ..
      simp only [attempts.Batch.attempts_loop.body, en, bind_tc_ok, ← er]
      step with attempt_spec W F P i j (by omega) hj (eo i.val (by omega)) as ⟨x, hx⟩
      step as ⟨v', hv'⟩
      rw [getElem!_pos o _ (by omega)] at hx
      exact ⟨_, rfl, hv' ▸ forall₂_snoc hv (by omega) hx⟩
    · intro it it' v en hv
      simp only [attempts.Batch.attempts_loop.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by omega)] at hv⟩
theorem forall₂_mem {α β : Type} {R : α → β → Prop} {a : List α} {d : List β} (h : List.Forall₂ R a d) : ∀ x ∈ a, ∃ z ∈ d, R x z := fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact ⟨_, List.getElem_mem _, List.forall₂_iff_get.1 h |>.2 i hi (h.length_eq ▸ hi)⟩
/-- **Pass.** -/
theorem finish_spec [X : serac.Ext] (W : Words64) (F : FitShare sh) (P : Prepares sh b y) (reply : Slice U8) {a}
    (e : pass (made sh b.layout y) b.run reply = .ok (some a)) : attempts.Batch.finish b sh reply ⦃ r => Matches (fun u v => u.digest = v.1 ∧
      List.Forall₂ (IsNew sh.group.profile) u.blocks.val v.2.1 ∧ List.Forall₂ (IsReady sh.group.profile) u.attempts.val v.2.2) r a ⦄ := by
  obtain ⟨⟨o, r₁⟩, e1, e2⟩ := NunatakCores.Proof.bind_ok e
  unfold attempts.Batch.finish
  rw [e1]
  cases o with
  | Err x =>
    obtain rfl : .error x = a := by simpa using Result.ok_injective e2
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from, Matches,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Ok d =>
    obtain ⟨z, e3, rfl⟩ := Option.map_eq_some_iff.1 (Result.ok_injective e2)
    obtain ⟨new, f1, e3⟩ := (Reads.mapM fun _ _ => (Reads.mapM fun _ _ => reads_byPlaces _ _ _ _).then fun _ => reads_pure _).bind e3
    obtain ⟨ready, f2, e3⟩ := (Reads.mapM fun _ _ => Reads.mapM fun _ _ => reads_readyAt _ _ _).bind e3
    cases pure_some e3
    have P' : Prepares sh { b with run := r₁ } y := ⟨P.layout, P.core, P.bits, P.noise⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Std.uncurry_apply_pair]
    step with blocks_spec W F P' f1 as ⟨v, hv⟩
    step with attempts_spec W F P' f2 as ⟨v', hv'⟩
    exact ⟨rfl, hv, hv'⟩

end Refine.Serac.Proof.Att
