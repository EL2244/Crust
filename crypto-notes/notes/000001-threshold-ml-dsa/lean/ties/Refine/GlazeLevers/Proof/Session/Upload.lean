import Refine.GlazeLevers.Proof.Session.Commit
import Refine.GlazeLevers.Proof.Session.Sample
import Refine.GlazeLevers.Proof.Session.Pads
/-! # Upload -/
noncomputable section
namespace Refine.GlazeLevers.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open glaze_lasting (error.Abort zq.Zq)
open Glaze (Runs Words64)
open GlazeLasting hiding degree_val Sess Plan Loaded Step Move Early SessionIs Goes Sends EarlyIs planOf moveOf IsLoaded IsWrite IsVectors Store IsStore
open GlazeLasting.Session hiding Fns Laws Base Claim Small text deref_val others_at others_count partners_at others_spec partners_spec admitted_spec passed_spec admits_inside turn_gate stopped went ended upload uploaded toward_spec
open GlazeLevers.Sums
open GlazeSamples (Loaded Macs IsLoaded IsWrite modQ onQ Bigs spanned Wide.Laws Packed.Laws Beside.Laws Load.Laws Tags.Laws Tags.Joins Inner.Laws Inner.Columns)
open GlazeSamples.Session (committed context packed holds_map short_of serves_of within_self own_rank error_spec tossed_val)
open Refine.MoulinUnaided (secret_new secret_deref secret_push secret_extend Word)
open Refine.MoulinUnaided.Engine (push_loop set_loop push_val)
open MoulinUnaided.Ring (big)
open GlazeLasting.Draws (chain near)
open moulin_mpc.ring.int192 (I192)
set_option linter.unusedSectionVars false

variable [X : glaze_lasting_levers.Ext] [Class.Laws] [Wide.Laws] [Packed.Laws] [Streams.Wide]
variable [Arith.Laws] [Streams.Laws] [Beside.Laws] [Load.Laws] [Tags.Laws modQ onQ IsZ] [Tags.Joins] [Inner.Laws] [Inner.Columns] {s : session.Session} {σ : Sess}
theorem commit_spec (w : Words64) {L l d key} (dg : Std.Array U8 64#usize) (hk : DrawsIs d key) (hp : PairsIs s.pairs σ.pairs) (hq : planOf s.plan = σ.plan)
    (fp : σ.plan.groups ≤ 64) (two : 2 ≤ σ.size) (hs : bytes s.sid.val = σ.sid) (hh : List.Forall₂ (fun (v : alloc.vec.Vec _) x => AreZ v.val x) s.held.val σ.held)
    (lh : σ.held.length = σ.others.length ∧ ∀ x ∈ σ.held, x.length = σ.plan.rows + σ.plan.handed) (none : s.tags.val = []) (hl : IsLoaded L l)
    (inside : ∀ j ∈ σ.pairs.set, j < l.store.n) (own : l.store.party = σ.pairs.party) :
    Runs (s.commit L dg d) (GlazeSamples.Inner.public (σ.label l σ.pairs.party) 39 [(0, σ.plan.rows + σ.others.length * σ.plan.handed)]) fun r V =>
      let listed := committed l V key 0 0 σ.plan.rows σ.held[0]!
      let made := (List.range σ.others.length).map (hand σ l V key (context (bytes dg.val) (packed listed)) listed)
      bytes r.1.1.val = packed listed ∧ r.1.1.val.length = (148 * σ.plan.rows + 7) / 8 ∧ bytes r.1.2.val = made.flatMap (·.2) ∧ r.1.2.val.length < 2 ^ 22 ∧
        ∃ T, r.2 = { s with tags := T } ∧ List.Forall₂ (MacsIs (σ.plan.rows + σ.plan.handed)) T.val (made.map (·.1)) := by
  have := big_size; have small := sess_small σ; have := Wide.Laws.onQ; have W := wide_of w; unfold MoulinUnaided.Wire.Wide at W
  have pl : σ.pairs.place < σ.size := hp.2.2.2.2.1; have few : σ.size ≤ 32 := hp.2.2.2.1; have cn := others_count pl; have q := Session.PairsIs.at hp
  have hh' : σ.plan.handed ≤ 648 := by unfold Plan.handed; omega
  have most (k) (hk : k ≤ σ.others.length) : k * σ.plan.handed ≤ σ.others.length * σ.plan.handed ∧ σ.others.length * σ.plan.handed ≤ 32 * 648 :=
    ⟨Nat.mul_le_mul_right _ hk, Nat.mul_le_mul (by omega) hh'⟩
  have lH := hh.length_eq
  have held (k) (hk : k < s.held.val.length) : AreZ s.held.val[k].val σ.held[k]! ∧ s.held.val[k].val.length = σ.plan.rows + σ.plan.handed := by
    have := forall₂_at hh hk
    exact ⟨this, this.length.trans (lh.2 _ (by rw [getElem!_pos σ.held k (by omega)]; exact List.getElem_mem _))⟩
  unfold session.Session.commit
  refine Runs.step (spec_mono (others_spec hp) fun o ho => Runs.step (spec_mono (handed_spec s.plan (by rw [← hq] at fp; exact fp)) fun h eh => ?_))
  rw [hq] at eh
  have lo := Session.nats_length ho
  refine Runs.step (spec_mono (Streams.Laws.own hp) fun me hme => Runs.step (spec_mono (label_fields s L me hs hl) fun label hlab => ?_))
  refine Runs.step (spec_mono (rows_spec s.plan) fun rw' er => ?_)
  rw [hq] at er
  refine Runs.step (spec_mono (Load.Laws.form hl) ?_)
  rintro _ rfl
  refine Runs.step (spec_mono own_rank fun rk hrk => Runs.step ?_)
  have := most _ le_rfl
  have : o.len.val * h.val = σ.others.length * σ.plan.handed := by simp [lo, eh]
  step as ⟨a, ha⟩
  refine Runs.step ?_; step as ⟨n, hn⟩
  have hn : n.val = σ.plan.rows + σ.others.length * σ.plan.handed := by omega
  have sm : GlazeSamples.Inner.Small [(0, σ.plan.rows + σ.others.length * σ.plan.handed)] := ⟨by simp, by simp [GlazeSamples.Inner.places]; omega, by simp; omega⟩
  have un := Inner.Laws.new label rk 0#usize n (by omega) (by omega) (hn ▸ sm)
  rw [hlab, hrk, hme, hn] at un
  refine runs_last un fun pub V _ hV => spec_bind (Inner.Laws.all hV) fun p hp' => ?_
  simp only [lift, bind_tc_ok, secret_deref]
  have eP : GlazeSamples.Inner.spans (Array.to_slice (Array.make 1#usize [p])).val = [(0, σ.plan.rows + σ.others.length * σ.plan.handed)] := by simpa [GlazeSamples.Inner.spans] using hp'
  have os := hV.2 (Array.to_slice (Array.make 1#usize [p])) L.store.own.deref 1 _ (by rw [eP]; exact within_self sm)
    (short_of (by simpa using hl.store.own) hl.store.fine.own.1 (by norm_num) fun a m => by have := hl.store.fine.own.2 a m; omega)
  rw [eP, show (GlazeSamples.Inner.places [(0, σ.plan.rows + σ.others.length * σ.plan.handed)]).length = n.val by simp [GlazeSamples.Inner.places, hn], Nat.one_mul] at os
  refine spec_bind os fun ov ⟨lov, hov⟩ => ?_
  have val (i) (hi : i < n.val) : big ov.val[i]! = GlazeSamples.Inner.value V 39 (l.store.own[·]!) i := by
    rw [getElem!_pos ov.val i (by omega), hov i (by omega)]
    simp [GlazeSamples.Inner.table, GlazeSamples.Inner.places, ← hn, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, hi]
  refine spec_bind error_spec fun ch hch => spec_bind (commits (l := l) (V := V) (first := 0) hk 0#usize _ (by omega) hch) fun noise hc => ?_
  step as ⟨s2, e2, l2⟩; step as ⟨s3, e3⟩
  have h0 := held 0 (by omega); rw [← e3] at h0
  step as ⟨s4, e4, l4⟩
  refine spec_bind (hc s2 s4 σ.held[0]! (by simpa using l2) (by simpa using l4) (fun i hi => ?_) fun i hi => ?_) fun first ⟨f1, f2, f3, f4⟩ => ?_
  · rw [Nat.zero_add, ← val i (by omega), e2]; simp [List.slice, hi]
  · have := h0.1.get! (i := i) (by omega); rw [e4]; simpa [List.slice, hi] using this
  rw [er] at f1 f2 f3 f4
  generalize hC : committed l V key (0#usize).val 0 σ.plan.rows σ.held[0]! = C at f1 f2 f3 f4
  have hC : committed l V key 0 0 σ.plan.rows σ.held[0]! = C := hC
  have lC : C.length = σ.plan.rows := by simp [← hC, committed]
  simp only [ct.open_slice, bind_tc_ok, hC]
  refine spec_bind (Packed.Laws.pack modQ onQ IsZ _ _ _ (deref_val _ ▸ f1) f2 (by have := congrArg List.length f1; simp [lC] at this; simp [this]; omega) (by simp)) fun ls hls => ?_
  have hls : bytes ls.val = packed C := hls
  have ll : ls.val.length = (148 * σ.plan.rows + 7) / 8 := by rw [← bytes_length, hls]; simp [packed, GlazeSamples.Packed.samples, lC]
  refine spec_bind (context_spec dg _ (by simp [ll]; omega)) fun cx hcx => ?_
  rw [deref_val, hls] at hcx
  rw [← hcx]
  refine spec_bind (hand_loop w hk hp fp held (lH.trans lh.1) none hl inside own o ho h rw' eh er hV ov (lov.trans hn) (hn ▸ val) first.rests f3 f4 lC cx) ?_
  rintro ⟨_, T, out⟩ ⟨rfl, g1, g2, g3⟩
  exact (spec_ok _).2 ⟨hls, ll, g1, g2.trans_lt (by norm_num), T, rfl, g3⟩

theorem upload_law (w : Words64) [Ring.Laws] {L l a π} (p : session.Plan) (sid dg : Std.Array U8 64#usize) {d key} (hl : IsLoaded L l) (hp : PairsIs a π)
    (hk : DrawsIs d key) (h1 : p.samples.val < 2 ^ 32) (h2 : p.products.length < 2 ^ 32) : Runs (session.Session.upload L a p sid dg d) (upload l π (planOf p) (bytes sid.val) (bytes dg.val) key).run fun r y =>
      Alike (fun x y => SessionIs x.1 y.2 ∧ (bytes x.2.1.val, bytes x.2.2.1.val, bytes x.2.2.2.val) = y.1 ∧ y.1.1.length = (148 * y.2.plan.rows + 7) / 8 ∧
        y.1.2.1.length = y.2.plan.sentSamples ∧ y.1.2.2.length < 2 ^ 22 ∧ y.2.pairs = π ∧
        y.2.plan = planOf p ∧ y.2.load = l.load ∧ y.2.stage = 1 ∧ y.2.spent = 0 ∧ l.store.party = π.party) r y := by
  have q := Session.PairsIs.at hp; have := big_size; have := degree_val
  have : glaze_lasting_samples.params.MOST_PARTIES.val = 32 := by simp [glaze_lasting_samples.params.MOST_PARTIES]
  unfold session.Session.upload session.Session.begun session.Session.sent upload
  simp only [LawfulMonad.bind_assoc, weights_eq]
  refine Runs.step (spec_mono (Streams.Laws.len hp) fun n hn => Runs.step (spec_mono (class_spec _) fun cs hcs => Runs.step ?_))
  refine spec_mono (P₀ := fun b : Bool => b = true ↔ l.store.T ≤ π.set.length ∧ π.set.length ≤ 32) ?_ fun sized hsz => ?_
  · rw [← hl.store.numbers.2, ← hn]; split <;> simp only [spec_ok, decide_eq_true_eq] <;> scalar_tac
  refine Runs.step (spec_mono (fits_spec w p h1 h2) fun b hb => Runs.step ?_)
  refine spec_mono (P₀ := fun c : Bool => c = true ↔ (planOf p).Fits ∧ l.store.T ≤ π.set.length ∧ π.set.length ≤ 32 ∧ π.party = l.store.party) ?_ fun c hc => ?_
  · rw [← hb, ← and_assoc (a := l.store.T ≤ _), ← hsz]
    split_ifs with c1 c2
    · exact spec_bind (Streams.Laws.own hp) fun i hi => (spec_ok _).2 (by
        rw [← hi, ← hl.store.numbers.1, decide_eq_true_eq]; exact ⟨fun e => ⟨c1, c2, congrArg _ e⟩, fun e => UScalar.eq_of_val_eq e.2.2⟩)
    · simp [c2]
    · simp [c1]
  refine gate (check_alike _ _ hc) (fun e _ => by simp [residual_err, branch_err, Alike]) fun _ _ ok _ => ?_
  obtain ⟨fp, least, most, own⟩ := Session.need_ok ok
  have two : 2 ≤ π.set.length := hl.store.fine.counts.1.trans least
  have gs := fp.2.2.2.1; have fs := fits_small fp; have ks := kind_small p.class
  simp only [LawfulMonad.bind_assoc]
  refine Runs.step (spec_mono (Load.Laws.loadName hl) fun ld hld => ?_)
  refine gate (spec_mono (Load.Laws.admits ld _ hl) fun _ h => alike_of (by rwa [deref_val, q.1, hld] at h)) (fun e _ => by simp [residual_err, branch_err, Alike]) fun _ _ adm _ => ?_
  have inside := (admits_inside adm).2
  simp only [LawfulMonad.bind_assoc]
  refine Runs.step (spec_mono (weights_loop hp n hn) fun ws hws => Runs.step (spec_mono (pads_spec p gs) fun pc hpc => Runs.step ?_))
  have mp : n.val * pc.val ≤ 32 * 646 := Nat.mul_le_mul (by omega) (by rw [hpc, Plan.pads]; omega)
  step as ⟨m, hm⟩
  refine Runs.step (spec_mono (alloc.vec.from_elem_spec _ _ _ rfl) fun zs ⟨hzs, _⟩ => ?_)
  simp only [secret_new, secret_mut, lift, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.deref_mut, go_opt, LawfulMonad.bind_assoc]
  refine Runs.step (spec_mono (pads_spec p gs) fun each he => ?_)
  refine pads_then hp sid each gs he zs.slice (by rw [show zs.slice.val = _ from hzs, List.length_replicate, hm, hn, hpc]) fun pads D hD lD => ?_
  refine Runs.step (spec_mono (Load.Laws.name hl) fun nm hnm => ?_)
  refine Runs.step (spec_mono (Load.Laws.form hl) ?_)
  rintro _ rfl
  refine Runs.step (spec_mono (P₀ := fun r : Usize => r.val = 32) (by simp [glaze_lasting_samples.params.Form.impl.rank, GlazeSamples.Load.form_eq]) fun rk hrk => ?_)
  have es' : p.samples.val = (planOf p).samples := rfl
  rw [← hnm, ← hrk]
  refine Runs.bind (Ring.Laws.new nm sid p.class p.samples rk (by omega) (by omega)) fun V A _ ⟨hV, lA⟩ => ?_
  rw [hrk] at hV ⊢
  refine Runs.step (spec_mono (Streams.Wide.chain 0#usize _ hk (spells _ (by simp)) hcs.2.2.2.2.1 (by have := hcs.1; omega)) fun y ⟨hy, sy⟩ => ?_)
  rw [hcs.1] at hy
  refine Runs.step (spec_mono (Load.Laws.loadName hl) fun ld' hld' => Runs.step (spec_mono (Usize.mul_spec (by rw [degree_val]; omega)) fun nn hnn =>
    Runs.step (spec_mono (alloc.vec.from_elem_spec _ _ _ rfl) fun ph0 ⟨hph0, _⟩ => ?_)))
  generalize hσ : Sess.mk π _ _ _ _ _ _ _ _ _ [] _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = σ
  have eπ : σ.pairs = π := hσ ▸ rfl
  have ep : σ.plan = planOf p := hσ ▸ rfl
  have es : σ.size = π.set.length := by rw [Sess.size, eπ]
  have pl : σ.pairs.place < σ.size := by rw [es, eπ]; exact hp.2.2.2.2.1
  have cn := others_count pl
  have lp : σ.pads.length = σ.size * σ.plan.pads := by rw [es, ep, ← hσ]; exact lD
  have ly : σ.y.length = σ.plan.rows := by rw [← hσ]; exact chain_length ..
  rw [show σ.others.mapM (values σ key) = (List.range σ.others.length).mapM fun k => values σ key σ.others[k]! from by
    conv_lhs => rw [show σ.others = (List.range σ.others.length).map (σ.others[·]!) from List.ext_getElem (by simp) fun k a _ => by simp [a], List.mapM_map]
    rfl]
  refine Runs.bind (hold_spec (σ := σ) hk (eπ ▸ hp) ep.symm (ep ▸ gs) (hσ ▸ by simpa using hD) lp (hσ ▸ hy) ly (with_capacity_val n)) ?_
  rintro _ H _ ⟨hv, rfl, hH, lH⟩
  simp only [branch_ok, bind_tc_ok, LawfulMonad.bind_assoc]
  refine Runs.bind (sample_spec w hl hp fp hV (by dsimp only; omega) hws (by simp) (by simp [hph0, hnn, degree_val, planOf, Plan.n]) hk) ?_
  rintro ⟨out, s1⟩ P _ ⟨ho, K, ph, sl, rfl, hK, lK, hph, sph, hsl⟩
  simp only [Std.uncurry_apply_pair, LawfulMonad.bind_assoc]
  dsimp only at ho hK lK hph sph hsl ⊢
  subst hσ
  generalize hτ : Sess.mk π _ _ _ _ _ _ _ _ _ (List.map _ (GlazeLasting.Ring.backward _)) _ _ _ _ _ _ _ _ _ _ _ [] _ _ _ = τ
  have ⟨t1, t2, t3, t4⟩ : τ.pairs = π ∧ τ.plan = planOf p ∧ τ.sid = bytes sid.val ∧ τ.held = H := hτ ▸ ⟨rfl, rfl, rfl, rfl⟩
  have t5 : τ.others = (List.range π.set.length).erase π.place := by rw [Sess.others, Sess.size, t1]
  rw [← t2, ← t1, ← t4]
  refine Runs.bind (commit_spec (σ := τ) w dg hk (t1 ▸ hp) t2.symm (t2 ▸ gs) (by rw [Sess.size, t1]; exact two) t3.symm (t4 ▸ hH) (by rw [t4, t5, t2]; exact lH)
    (with_capacity_val n) hl (t1 ▸ inside) (t1 ▸ own.symm)) ?_
  subst hτ
  rintro ⟨⟨listed, beside⟩, _⟩ U _ ⟨g1, g0, g2, g3, T, rfl, hT⟩
  dsimp only at g0 g1 g2 g3 hT
  simp only [Std.uncurry_apply_pair, bind_tc_ok]
  refine Runs.some ((spec_ok _).2 ⟨⟨hp, rfl, ⟨rfl, show bytes (Array.repeat 64#usize 0#u8).val = GlazeJoined.zeros 64 by decide +kernel⟩, ⟨hld', rfl, rfl⟩, .some hk, hV,
    ⟨hws, hK, .nil, .nil, by simpa using hD⟩, ⟨hph, hy, rfl⟩, ⟨hsl, rfl⟩, .none, .none, hH, ⟨hT, with_capacity_val n ▸ .nil⟩,
    show ((Array.repeat 2#usize 0#u64).val[0]!.val = 0 ↔ false = false) ∧ ((Array.repeat 2#usize 0#u64).val[1]!.val = 0 ↔ false = false) by simp, ?_⟩,
    by rw [g1, g2, ho]; rfl, by rw [← g1, bytes_length]; exact g0, ?_, by rw [← g2, bytes_length]; exact g3, rfl, rfl, rfl, rfl, rfl, own.symm⟩)
  · refine ⟨fp, ⟨two, most⟩, by dsimp only; omega, ⟨by simp [Sess.size], lK, by simp [GlazeLasting.Ring.slotsOf_length, GlazeLasting.Ring.each_length], lp⟩, ⟨lH.1 ▸ cn, lH.2⟩,
      ⟨by simp only [List.length_map, List.length_range]; exact cn, ?_⟩, by simp, fun _ => ⟨by simp only [GlazeLasting.Ring.each_length], sph, nofun⟩, ?_, nofun, fun _ => rfl, nofun, nofun⟩
    · simp [hand, Macs.of]
    · rw [if_pos (by simp)]
      refine ⟨rfl, ly, fun x hx => ?_⟩
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (show x ∈ y.val.map big from hy.symm ▸ hx); exact (sy z hz).trans_lt (kind_sizes p.class).2.1
  · simp only [pack_length, GlazeLasting.Ring.each_length, Plan.sentSamples, Plan.n, mul_assoc]; omega

end Refine.GlazeLevers.Session
