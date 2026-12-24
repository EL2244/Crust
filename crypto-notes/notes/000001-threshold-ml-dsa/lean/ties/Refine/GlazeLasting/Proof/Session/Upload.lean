import Refine.GlazeLasting.Proof.Session.Sample
import Refine.GlazeLasting.Proof.Session.Commit
/-! # Upload -/
noncomputable section
namespace Refine.GlazeLasting.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Glaze (Runs Words64)
open Refine.MoulinUnaided (secret_new secret_deref secret_push)
open MoulinUnaided.Engine (push_val)
open MoulinUnaided.Ring (big)
open Draws (chain near)

variable [X : glaze_lasting.Ext] [Arith.Laws]
omit X in
theorem weights_loop {p π} (hp : PairsIs p π) (n : Usize) (hn : n.val = π.set.length) :
    session.Session.upload_loop0 ⟨0#usize, n⟩ p.set (alloc.vec.Vec.with_capacity zq.Zq n) ⦃ v => AreZ v.val ((List.range π.set.length).map (lagrange π.set · 0)) ⦄ := by
  have q := PairsIs.at hp; have few := hp.2.2.2.1
  unfold session.Session.upload_loop0
  refine index_loop _ (fun k (v : alloc.vec.Vec zq.Zq) => AreZ v.val ((List.range k).map (lagrange π.set · 0))) _ _ _ _ (by simp)
    (by simp [alloc.vec.Vec.with_capacity, AreZ]) ?_ ?_
  · intro i it it' v hi e h
    have lv : v.val.length = i.val := by simpa using h.length
    simp only [session.Session.upload_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Arith.Laws.lagrange _ i 0#i64 (by simp; omega) (fun j hj => ?_) (by simp)) fun z hz => spec_bind (push_val _ _ (by omega)) fun w hw =>
      (spec_ok _).2 ⟨_, rfl, ?_⟩
    · exact (hp.2.2.1 j.val (by rw [← q.1]; exact List.mem_map_of_mem (by rwa [deref_val] at hj))).trans (by norm_num)
    · rw [hw, List.range_succ, List.map_append]; exact h.push (by simpa [q.1] using hz)
  · intro it it' v e h
    simp only [session.Session.upload_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ h⟩
variable [Streams.Laws] [Streams.Wide]
theorem lane_masks {d key} (hk : DrawsIs d key) (groups lanes : Usize) (hg : groups.val ≤ 64) (hl : lanes.val ≤ 5) (v : alloc.vec.Vec zq.Zq) (hv : v.val = []) :
    session.Session.upload_loop1 ⟨0#usize, groups⟩ lanes d v ⦃ r => r.val.length = lanes.val * groups.val ∧ AreZ r.val
      ((List.range groups.val).flatMap fun g => (chain key "g" g 39 (208 * 2 ^ 99) lanes.val).map fun x => ((near x 0 : ℤ) : ZQ)) ⦄ := by
  have := big_size
  unfold session.Session.upload_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec zq.Zq) => r.val.length = lanes.val * k ∧ AreZ r.val
    ((List.range k).flatMap fun g => (chain key "g" g 39 (208 * 2 ^ 99) lanes.val).map fun x => ((near x 0 : ℤ) : ZQ))) _ _ _ _ (by simp) (by simp [hv, AreZ]) ?_ ?_
  · rintro j it it' m hj e ⟨h1, h2⟩
    have most : lanes.val * j.val ≤ 5 * 64 := Nat.mul_le_mul hl (by omega)
    simp only [session.Session.upload_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind lane_spec fun ch hch => spec_bind (Streams.Wide.chain (n := 39) (last := 208 * 2 ^ 99) j _ hk (spells _ (by simp))
      ⟨hch.1, by simpa using hch.2, by omega, by norm_num⟩ (by omega)) fun g ⟨hg, sg⟩ => ?_
    have lg : g.val.length = lanes.val := by simpa [chain_length] using congrArg List.length hg
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← hg]
    generalize List.flatMap _ _ = V at h2 ⊢
    unfold session.Session.upload_loop1_loop0
    refine spec_bind (Pₘ := fun r : alloc.vec.Vec zq.Zq => AreZ r.val (V ++ (g.val.map big).map fun x => ((near x 0 : ℤ) : ZQ)))
      (index_loop _ (fun k (r : alloc.vec.Vec zq.Zq) => AreZ r.val (V ++ ((g.val.take k).map big).map fun x => ((near x 0 : ℤ) : ZQ))) _ _ _ _ (by simp) (by simpa using h2) ?_ ?_)
      fun r hr => (spec_ok _).2 ⟨_, rfl, by rw [hr.length, Nat.mul_succ, ← h1, h2.length]; simp [lg], hr⟩
    · intro i it it' r hi e hr
      have lr : r.val.length = m.val.length + i.val := by rw [hr.length, h2.length]; simp; omega
      simp only [session.Session.upload_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref]
      step as ⟨a, ha⟩
      refine spec_bind (Streams.Laws.near a MoulinUnaided.fp_zero ((sg a (ha ▸ List.getElem_mem _)).trans_lt (chain_sizes.2.2.2.trans (by norm_num)))) fun b hb =>
        spec_bind (Arith.Laws.from_big b) fun z hz => spec_bind (secret_push _ r z (by omega)) fun r' h' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [h', List.take_succ_eq_append_getElem (by omega), List.map_append, List.map_append, ← List.append_assoc, ← ha]
      exact hr.push (hz.congr (by rw [hb]))
    · intro it it' r e hr
      simp only [session.Session.upload_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le lg.le] at hr⟩
  · intro it it' v e h
    simp only [session.Session.upload_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

variable (w : Words64) {R T} [Code.Laws] [Ring.Slots] [Ring.Laws R] [Ring.Drawn] [Trees.Laws] [Trees.Expands T] [Store.Laws]
include w
theorem upload_law {L l a π} (p) (sid dg : Std.Array U8 64#usize) {d key} (hl : IsLoaded L l) (hp : PairsIs a π) (hk : DrawsIs d key) :
    Runs (session.Session.upload L a p sid dg d) (upload R T l π (planOf p) (bytes sid.val) (bytes dg.val) key).run fun r y =>
      Alike (fun x y => SessionIs x.1 y.2 ∧ Sends y.2 .upload x.2 y.1 ∧ y.2.pairs = π ∧ y.2.plan = planOf p ∧ y.2.load = l.load ∧
        y.2.stage = 1 ∧ y.2.spent = 0 ∧ l.store.party = π.party) r y := by
  have q := PairsIs.at hp; have := big_size; have := degree_val; have := most_parties_val; have := masks_val
  unfold session.Session.upload upload
  refine Runs.step (spec_mono (Streams.Laws.len hp) fun n hn => Runs.step ?_)
  refine spec_mono (P₀ := fun b : Bool => b = true ↔ l.store.T ≤ π.set.length ∧ π.set.length ≤ 32) ?_ fun sized hsz => ?_
  · rw [← hl.store.numbers.2, ← hn]; split <;> simp only [spec_ok, decide_eq_true_eq] <;> scalar_tac
  refine Runs.step (spec_mono (fits_spec p) fun b hb => Runs.step ?_)
  refine spec_mono (P₀ := fun c : Bool => c = true ↔ (planOf p).Fits ∧ l.store.T ≤ π.set.length ∧ π.set.length ≤ 32 ∧ π.party = l.store.party) ?_ fun c hc => ?_
  · rw [← hb, ← and_assoc (a := l.store.T ≤ _), ← hsz]
    split_ifs with c1 c2
    · exact spec_bind (Streams.Laws.own hp) fun i hi => (spec_ok _).2 (by
        rw [← hi, ← hl.store.numbers.1, decide_eq_true_eq]; exact ⟨fun e => ⟨c1, c2, congrArg _ e⟩, fun e => UScalar.eq_of_val_eq e.2.2⟩)
    · simp [c2]
    · simp [c1]
  refine gate (check_alike _ _ hc) (fun e _ => by simp [residual_err, Alike]) fun _ _ ok _ => ?_
  obtain ⟨fp, least, most, own⟩ := need_ok ok
  have two : 2 ≤ π.set.length := hl.store.fine.counts.1.trans least
  have sm := fp.small; have sz := sizes fp
  refine Runs.step (spec_mono (Store.Laws.loadName hl) fun ld hld => ?_)
  refine gate (spec_mono (Store.Laws.admits ld _ hl) fun _ h => alike_of (by rwa [deref_val, q.1, hld] at h)) (fun e _ => by simp [residual_err, Alike]) fun _ _ adm _ => ?_
  have inside := (admits_inside adm).2
  refine Runs.step (spec_mono (weights_loop hp n hn) fun ws hws => Runs.step (spec_mono (pads_spec fp) fun pc hpc => Runs.step ?_))
  have mp : n.val * pc.val ≤ 32 * 641 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨m, hm⟩
  refine Runs.step (spec_mono (alloc.vec.from_elem_spec _ _ _ rfl) fun zs ⟨hzs, _⟩ => ?_)
  simp only [secret_new, secret_mut, lift, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.deref_mut, go_opt]
  refine Runs.bind (pad_one hp (spells _ (by simp)) sid zs.slice (v := .replicate (π.set.length * (planOf p).pads) 0)
    (by rw [← hn, ← hpc, ← hm]; rw [show zs.slice.val = _ from hzs]; exact AreZ.replicate isZ_zero _) (by simp [← hn, ← hpc]; omega)) fun pads D _ ⟨hD, lD⟩ => Runs.step ?_
  have ml : p.lanes.val * p.groups.val ≤ 320 := sm.2.1
  step as ⟨mc, hmc⟩
  refine Runs.step (spec_mono (lane_masks hk _ _ sz.2.1 sz.1 _ (by simp [alloc.vec.Vec.with_capacity])) fun masks ⟨lmk, hmk⟩ => ?_)
  refine Runs.step (spec_mono (Store.Laws.name hl) fun nm hnm => Runs.step ?_)
  step as ⟨cnt, hcnt⟩
  have hcnt : cnt.val = (planOf p).n / 256 := by simpa [planOf, Plan.n] using hcnt
  refine Runs.step (spec_mono (Store.Laws.form hl) ?_)
  rintro _ rfl
  refine Runs.step (spec_mono (rank_spec _) fun rk hrk => ?_)
  have hrk : rk.val = 32 := by rw [hrk, late_eq]; rfl
  have few := fp.2.2.1; have dv := fp.2.1
  rw [← hnm, ← hcnt, ← hrk]
  refine Runs.bind (Ring.Drawn.new nm sid cnt rk (by omega) (by omega) (by omega)) fun V A _ ⟨hV, lA⟩ => ?_
  rw [hrk] at hV ⊢
  refine Runs.step (spec_mono projection_spec fun ch hch => Runs.step (spec_mono (Streams.Wide.chain (n := 23) (last := 185 * 2 ^ 56) 0#usize _ hk (spells _ (by simp))
    ⟨hch.1, by simpa using hch.2, by omega, by norm_num⟩ (by omega)) fun y ⟨hy, sy⟩ => ?_))
  rw [masks_val] at hy
  refine Runs.step (spec_mono (Store.Laws.name hl) fun nm' hnm' => Runs.step (spec_mono (Store.Laws.loadName hl) fun ld' hld' => ?_))
  refine Runs.step (spec_mono (alloc.vec.from_elem_spec _ _ _ rfl) fun ph0 ⟨hph0, _⟩ => ?_)
  refine Runs.bind (sample_spec w hl hp fp hV (by dsimp only; omega) hws (by simp) (by simp [hph0, planOf, Plan.n]) hk) ?_
  rintro ⟨out, s1⟩ P _ ⟨ho, K, ph, sl, rfl, hK, lK, hph, sph, hsl⟩
  simp only [Std.uncurry_apply_pair]
  dsimp only at ho hK lK hph sph hsl ⊢
  rw [hnm]
  generalize hσ : Sess.mk .. = σ
  have eπ : σ.pairs = π := hσ ▸ rfl
  have ep : σ.plan = planOf p := hσ ▸ rfl
  have es : σ.size = π.set.length := by rw [Sess.size, eπ]
  have pl : σ.pairs.place < σ.size := by rw [es, eπ]; exact hp.2.2.2.2.1
  have cn := others_count pl
  have lm : σ.masks.length = σ.plan.lanes * σ.plan.groups := by rw [ep, ← hσ]; exact hmk.length.symm.trans lmk
  have lp : σ.pads.length = σ.size * σ.plan.pads := by rw [es, ep, ← hσ]; simpa using lD
  have ly : σ.y.length = 48 := by rw [← hσ]; exact chain_length ..
  refine Runs.some (spec_bind (commit_spec (σ := σ) (T := T) w dg (eπ ▸ hp) ep.symm (ep ▸ fp) (by omega) (hσ ▸ ⟨hnm', rfl⟩) (hσ ▸ hmk) (hσ ▸ by simpa using hD) lm lp
    (hσ ▸ hy) ly (show (alloc.vec.Vec.with_capacity columns.Fresh n).val = [] by simp [alloc.vec.Vec.with_capacity]) hl (eπ ▸ inside) (eπ ▸ own.symm)) ?_)
  rintro ⟨out2, s2⟩ ⟨ho2, F, rfl, hF, lF⟩
  subst hσ
  dsimp only at ho2 hF lF ⊢
  refine (spec_ok _).2 ⟨⟨hp, rfl, ⟨hnm', rfl, show bytes (Array.repeat 64#usize 0#u8).val = GlazeJoined.zeros 64 by decide +kernel⟩, ⟨hld', rfl, rfl⟩, .some hk, hV, ⟨hws, hK, .nil, .nil, hmk, by simpa using hD⟩,
    ⟨hph, hy, rfl⟩, ⟨hsl, rfl⟩, .none, .none, hF, show List.Forall₂ _ (alloc.vec.Vec.with_capacity columns.Keys n).val [] by simp [alloc.vec.Vec.with_capacity],
    show ((Array.repeat 2#usize 0#u64).val[0]!.val = 0 ↔ false = false) ∧ ((Array.repeat 2#usize 0#u64).val[1]!.val = 0 ↔ false = false) by simp, ?_⟩, ⟨?_, fun ps hs => ?_⟩, rfl, rfl, rfl, rfl, rfl, own.symm⟩
  · refine ⟨fp, ⟨two, most⟩, by dsimp only; omega, ⟨by simp [Sess.size], lK, by simp [Ring.slotsOf_length, Ring.each_length], lm, lp⟩,
      ⟨by simp only [List.length_map]; exact cn, ?_⟩, by simp, fun _ => ⟨by simp only [Ring.each_length], sph, nofun⟩, ?_, nofun, fun _ => rfl, nofun⟩
    · exact List.forall_mem_map.2 fun x hx => ⟨(lF x hx).1, (lF x hx).2.1⟩
    · rw [if_pos (by simp)]
      refine ⟨rfl, ly, fun x hx => ?_⟩
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (show x ∈ y.val.map big from hy.symm ▸ hx); exact (sy z hz).trans_lt chain_sizes.2.1
  · simp only [alloc.slice.Slice.into_vec, owned, Array.val_to_slice, Array.make_val, List.map_cons, List.map_nil]
    exact congrArg₂ (fun a b => [a, b]) ho ho2
  · have pp : π.place < ps.signers.length := hs.symm ▸ pl
    simp only [Plan.fields, List.map_cons, List.map_nil, sent_plain pp (.inl rfl), sent_handed pp, pack_length, Ring.each_length, flat_length fun x hx => (lF x hx).2.2,
      List.length_map, MoulinUnaided.Wire.Form.len]
    rw [hs]; exact congrArg (fun k => [_, k * _]) (Nat.eq_sub_of_add_eq cn)

end Refine.GlazeLasting.Session
