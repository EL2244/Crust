import Refine.GlazeLevers.Proof.Session.Hold
import Refine.GlazeLevers.Proof.Session.Uploaded
/-! # The samples, counters and tags toward each partner -/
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

variable [X : glaze_lasting_levers.Ext] [Wide.Laws] [Packed.Laws] [Streams.Wide]
/-- Commit on count places from first on, with its noise. -/
theorem commits {l : Loaded} {V d key} (hk : DrawsIs d key) (number count : Usize) (few : count.val ≤ 648) {first} {ch} (hch : IsChain ch 6 70400) :
    d.chain (Rust.toStr "er") number ch count ⦃ noise => ∀ (own : Slice I192) (x : Slice zq.Zq) (w : List ZQ), own.val.length = count.val → x.val.length = count.val →
      (∀ i < count.val, big own.val[i]! = GlazeSamples.Inner.value V 39 (l.store.own[·]!) (first + i)) → (∀ i < count.val, IsZ x.val[i]! w[i]!) →
      glaze_lasting_samples.samples.commit modQ own x noise.deref ⦃ r => let c := committed l V key number.val first count.val w
        GlazeSamples.Packed.Hold r.samples.val (c.map (·.1.toNat)) ∧ (∀ y ∈ c.map (·.1.toNat), y < 2 ^ 148) ∧ Bigs r.rests.val (c.map (·.2)) ∧ ∀ y ∈ c, |y.2| < 2 ^ 150 ⦄ ⦄ := by
  have := Wide.Laws.onQ
  refine spec_mono (Streams.Wide.chain number count hk (words "er" (by simp)) hch (by omega)) fun noise ⟨hn, sn⟩ own x w lo lx ho hx => ?_
  refine spec_mono (Packed.Laws.commit modQ onQ IsZ own _ x _ _ ((List.range count.val).map (w[·]!)) (map_of_get lo ho) (by rw [deref_val]; exact hn) (AreZ.of_fun lx hx)
    (by simp) (by simp [chain_length]) fun y hy => ?_) fun r hr => ?_
  · rcases List.mem_append.1 hy with m | m
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 m; exact GlazeSamples.Session.value_lt ..
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (hn ▸ m); exact (sn z hz).trans_lt (by decide +kernel)
  have e : ((List.range ((List.range count.val).map (w[·]!)).length).map fun i => GlazeSamples.Packed.committed onQ
      ((List.range count.val).map fun i => GlazeSamples.Inner.value V 39 (l.store.own[·]!) (first + i))[i]! ((List.range count.val).map (w[·]!))[i]! (chain key "er" number.val 6 70400 count.val)[i]!) =
      committed l V key number.val first count.val w := by
    rw [committed, List.length_map, List.length_range]
    exact List.map_congr_left fun i hi => by simp [List.mem_range.1 hi]
  dsimp only at hr ⊢
  rw [e] at hr
  have fit : ∀ y ∈ committed l V key number.val first count.val w, 0 ≤ y.1 ∧ y.1 < 2 ^ 148 ∧ -2 ^ 27 ≤ y.2 ∧ y.2 < 2 ^ 27 :=
    List.forall_mem_map.2 fun i _ => GlazeSamples.Packed.Own.fitting onQ (.inr rfl) ..
  refine ⟨hr.1.trans ?_, List.forall_mem_map.2 fun y m => by have := fit y m; omega, hr.2, fun y m => by have := fit y m; rw [abs_lt]; omega⟩
  rw [List.map_map]; exact List.map_congr_left fun y m => by have := fit y m; simp only [Function.comp]; omega

variable [Arith.Laws] [Streams.Laws] [Beside.Laws] [Load.Laws] [Tags.Laws modQ onQ IsZ] [Tags.Joins] [Inner.Laws] [Inner.Columns] {s : session.Session} {σ : Sess}
theorem hand_loop (w : Words64) {L l d key V} (hk : DrawsIs d key) (hp : PairsIs s.pairs σ.pairs) (fp : σ.plan.groups ≤ 64)
    (held : ∀ k (hk : k < s.held.val.length), AreZ s.held.val[k].val σ.held[k]! ∧ s.held.val[k].val.length = σ.plan.rows + σ.plan.handed) (lH : s.held.val.length = σ.others.length)
    (none : s.tags.val = []) (hl : IsLoaded L l) (inside : ∀ j ∈ σ.pairs.set, j < l.store.n) (own : l.store.party = σ.pairs.party) (o : alloc.vec.Vec Usize)
    (ho : nats o.val = σ.others) (h rw' : Usize) (eh : h.val = σ.plan.handed) (er : rw'.val = σ.plan.rows) {pub} (hV : GlazeSamples.Inner.IsPublic pub 39 [(0, σ.plan.rows + σ.others.length * σ.plan.handed)] V)
    (ov : alloc.vec.Vec I192) (lov : ov.val.length = σ.plan.rows + σ.others.length * σ.plan.handed)
    (val : ∀ i < σ.plan.rows + σ.others.length * σ.plan.handed, big ov.val[i]! = GlazeSamples.Inner.value V 39 (l.store.own[·]!) i) (rests : alloc.vec.Vec I192) {C : List (ℤ × ℤ)}
    (f3 : Bigs rests.val (C.map (·.2))) (f4 : ∀ y ∈ C, |y.2| < 2 ^ 150) (lC : C.length = σ.plan.rows) (cx : Std.Array U8 64#usize) :
    session.Session.commit_loop ⟨0#usize, o.len⟩ s.pairs s.held s.tags L.store.form L.store.key L.store.party L.store.threshold L.store.name L.store.sid L.store.share
      L.store.own L.store.provers L.store.verifiers L.store.own_key L.hat L.marks L.owed L.keys L.load d o h rw' pub ov rests cx (alloc.vec.Vec.new U8) ⦃ r =>
      let made := (List.range σ.others.length).map (hand σ l V key (bytes cx.val) C)
      r.1 = s.pairs ∧ bytes r.2.2.val = made.flatMap (·.2) ∧ r.2.2.val.length ≤ 32000 * 32 ∧ List.Forall₂ (MacsIs (σ.plan.rows + σ.plan.handed)) r.2.1.val (made.map (·.1)) ⦄ := by
  have small := sess_small σ; have := Wide.Laws.onQ; have W := wide_of w; unfold MoulinUnaided.Wire.Wide at W
  have pl : σ.pairs.place < σ.size := hp.2.2.2.2.1; have few : σ.size ≤ 32 := hp.2.2.2.1; have cn := others_count pl; have q := (Session.PairsIs.at hp).2.2
  have hh' : σ.plan.handed ≤ 648 := by unfold Plan.handed; omega
  have most (k) (hk : k ≤ σ.others.length) : k * σ.plan.handed ≤ σ.others.length * σ.plan.handed ∧ σ.others.length * σ.plan.handed ≤ 32 * 648 :=
    ⟨Nat.mul_le_mul_right _ hk, Nat.mul_le_mul (by omega) hh'⟩
  have lo := Session.nats_length ho
  unfold session.Session.commit_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec session.Macs × alloc.vec.Vec U8) => let made := (List.range k).map (hand σ l V key (bytes cx.val) C)
      bytes r.2.val = made.flatMap (·.2) ∧ r.2.val.length ≤ 32000 * k ∧ List.Forall₂ (MacsIs (σ.plan.rows + σ.plan.handed)) r.1.val (made.map (·.1)))
    _ _ _ _ (by simp) (by simp [none]) ?_ ?_
  · rintro k it it' ⟨T, out⟩ hk' e ⟨g1, g2, g3⟩
    have hk' : k.val < σ.others.length := by simpa [lo] using hk'
    have oa := others_at hk'; have m1 := most (k.val + 1) hk'; rw [Nat.succ_mul] at m1
    have lT : T.val.length = k.val := by simpa using g3.length_eq
    unfold Sess.size at oa
    dsimp only at g1 g2 g3
    simp only [session.Session.commit_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref, secret_new, lift, ct.open_slice]
    step as ⟨j, hj⟩
    have ej : j.val = σ.others[k.val]! := hj ▸ nats_get ho _
    step as ⟨pt, hpt⟩
    have ept : pt.val = σ.pairs.set[σ.others[k.val]!]! := by rw [hpt, Session.PairsIs.get hp, ej]
    have p32 : pt.val < 32 := hp.2.2.1 _ (by rw [ept, getElem!_pos σ.pairs.set _ oa.1]; exact List.getElem_mem _)
    have : k.val * h.val = k.val * σ.plan.handed := by rw [eh]
    step as ⟨b, hb⟩; step as ⟨at', hat⟩; step as ⟨nb, hnb⟩
    refine spec_bind error_spec fun ch hch => spec_bind (commits (l := l) (V := V) (first := at'.val) hk nb h (by omega) hch) fun noise hc => ?_
    step as ⟨to', hto⟩; step as ⟨s4, e4, l4⟩; step as ⟨s5, e5⟩
    have hk5 := held k.val (by omega); rw [← e5] at hk5
    step as ⟨s6, e6, l6⟩
    refine spec_bind (hc s4 s6 (σ.held[k.val]!.drop σ.plan.rows) (by simp at l4; omega) (by simp at l6; omega) (fun i hi => ?_) fun i hi => ?_) fun sent ⟨c1, c2, c3, c4⟩ => ?_
    · rw [← val _ (by omega), e4]; simp [List.slice, show i < to'.val - at'.val by omega]
    · rw [e6, er]; exact (hk5.1.drop σ.plan.rows).get! (by simp; omega)
    rw [hnb, eh, show at'.val = σ.plan.rows + k.val * σ.plan.handed by omega, ept, ← partners_at hk'] at c1 c2 c3 c4
    generalize hD : committed l V key _ _ _ _ = D at c1 c2 c3 c4
    have lD : D.length = σ.plan.handed := by simp [← hD, committed]
    have r1 : rests.val.length = σ.plan.rows := by simpa [lC] using congrArg List.length f3
    have r2 : sent.rests.val.length = σ.plan.handed := by simpa [lD] using congrArg List.length c3
    step as ⟨cap, _⟩
    refine spec_bind (secret_extend _ (fun _ => rfl) _ _ (by simp [alloc.vec.Vec.with_capacity, r1]; omega)) fun a1 ea1 =>
      spec_bind (secret_extend _ (fun _ => rfl) a1 _ (by simp [ea1, alloc.vec.Vec.with_capacity]; omega)) fun a2 ea2 => ?_
    have rs : a2.val.map big = (C ++ D).map (·.2) := by
      simp only [ea2, ea1, with_capacity_val, List.nil_append, deref_val, List.map_append]; rw [show rests.val.map big = _ from f3, show sent.rests.val.map big = _ from c3]
    refine spec_bind (toward_part hl hp inside own oa.1 oa.2 pt ept) fun ⟨tw, _⟩ ⟨htw, _, tok, _⟩ => ?_
    simp only [Std.uncurry_apply_pair]
    generalize hP : Array.to_slice (Array.make 2#usize [(⟨0#usize, rw'⟩ : glaze_lasting_samples.inner.Part), ⟨at', h⟩]) = ps
    have eP : GlazeSamples.Inner.spans ps.val = σ.parts k.val := by rw [← hP]; simp [GlazeSamples.Inner.spans, Sess.parts, er, eh]; omega
    have tg := Inner.Columns.tags modQ onQ IsZ (rs := fun i => (C ++ D)[i]!.2) tw.long.deref ps a2.deref pt hV
      (by
        rw [eP]
        refine ⟨parts_small fp (by omega), fun v hv => serves_of List.mem_cons_self ?_⟩
        simp only [GlazeSamples.Inner.places, Sess.parts, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_range'_1] at hv
        show 0 ≤ v ∧ v < 0 + _; omega)
      (short_of (by simpa using htw.1) (m := 20) tok.1 (by norm_num) tok.2.1) hk (words "dt" (by simp)) (by omega)
    rw [eP, parts_length] at tg
    have lCD : (C ++ D).length = σ.plan.rows + σ.plan.handed := by simp [lC, lD]
    refine spec_bind (tg ⟨by simpa [lC, lD] using congrArg List.length rs, fun i hi => ?_⟩ fun i hi => ?_) fun ⟨ct, tb⟩ ⟨t1, t2⟩ => ?_
    · have hi : i < a2.val.length := by simpa using hi
      have lx : i < (C ++ D).length := by rwa [← List.length_map (f := (·.2)), ← rs, List.length_map]
      have := get_of_map rs hi
      rw [getElem!_pos (List.map _ _) i (by simpa using lx), List.getElem_map, ← getElem!_pos (C ++ D) i lx] at this
      simpa only [deref_val] using this
    · exact List.forall_mem_append.2 ⟨f4, c4⟩ _ (by rw [getElem!_pos (C ++ D) i (by omega)]; exact List.getElem_mem _)
    dsimp only at t1 t2
    have lc : ct.val.length ≤ 600 := by rw [← List.length_map (f := UScalar.val), show ct.val.map _ = _ from t1, GlazeSamples.Tags.counters, flat_length (n := (σ.plan.rows + σ.plan.handed + 27) / 28) (by simp), List.length_range]; omega
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (Packed.Laws.pack modQ onQ IsZ _ _ _ (deref_val _ ▸ c1) c2 (by have := congrArg List.length c1; simp [lD] at this; simp [this]; omega) (by simp)) fun m0 hm0 => ?_
    have hm0 : bytes m0.val = packed D := hm0
    have l0 : m0.val.length ≤ 12000 := by rw [← bytes_length, hm0]; simp [packed, GlazeSamples.Packed.samples, lD]; omega
    refine spec_bind (Packed.Laws.write ct m0 (by simp; omega) (by simp; omega)) fun m1' hm1 => ?_
    have l1 : m1'.val.length ≤ 31300 := by
      have := GlazeSamples.Packed.Unary.span_le ct.val
      rw [← bytes_length, hm1, List.length_append, bytes_length]; simp [GlazeSamples.Packed.counters]; omega
    step as ⟨j', hj'⟩
    obtain rfl : j' = j := hj'.trans hj.symm
    refine spec_bind (Streams.Laws.hand j' _ _ _ _ hp (by omega) (by simp) (by simp; omega) (by simp)) fun tgd htg => ?_
    have htg : bytes tgd.val = σ.pairs.hand σ.others[k.val]! 1 (bytes cx.val) (bytes m1'.val) := by
      simpa [Glaze.text, ej, session.UPLOAD] using htg
    have l2 : tgd.val.length ≤ 31332 := by rw [← bytes_length, htg, hand_length, bytes_length]; omega
    refine spec_bind (Beside.Laws.put _ out (by simp; omega)) fun out' ho' => spec_bind (macs_spec t2 (by omega)) fun mc hmc => spec_bind (push_val _ _ (by omega)) fun T' hT =>
      (spec_ok _).2 ⟨_, rfl, ?_⟩
    have lo' : out'.val.length ≤ 32000 * (k.val + 1) := by rw [← bytes_length, ho']; simp [Glaze.two]; omega
    rw [ept, ← partners_at hk'] at t1 hmc
    dsimp only
    rw [List.range_succ, List.map_append, List.flatMap_append, List.map_append, ← g1, hT]
    refine ⟨?_, lo', List.rel_append g3 (.cons (by simpa only [hand, hD] using hmc) .nil)⟩
    rw [ho', List.append_assoc, deref_val, show tgd.deref.length = (bytes tgd.val).length by simp, htg, hm1, hm0, t1]
    simp only [List.map_singleton, List.flatMap_singleton, hand, hD]
  · rintro it it' ⟨T, out⟩ e ⟨g1, g2, g3⟩
    simp only [session.Session.commit_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [show o.len.val = σ.others.length by simpa using lo] at g1 g2 g3
    exact (spec_ok _).2 ⟨_, rfl, rfl, g1, g2.trans (by omega), g3⟩

end Refine.GlazeLevers.Session
