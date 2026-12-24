import Refine.GlazeLasting.Proof.Session.Gate
import Refine.GlazeLasting.Proof.Use.Trees
/-! # The fresh rows and the cover toward each member -/
noncomputable section
namespace Refine.GlazeLasting.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Glaze (Words64)
open Refine.MoulinUnaided (secret_new secret_deref secret_push secret_extend)
open MoulinUnaided.Ring (big)

variable [Arith.Laws] [X : glaze_lasting.Ext]
theorem masks_loop (y : alloc.vec.Vec moulin_mpc.ring.int192.I192) (hy : y.val.length = 48) (v : alloc.vec.Vec zq.Zq) (hv : v.val = []) :
    session.Session.commit_loop0_loop0 ⟨0#usize, params.MASKS⟩ y v ⦃ r => AreZ r.val ((y.val.map big).map Int.cast) ⦄ := by
  unfold session.Session.commit_loop0_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec zq.Zq) => AreZ r.val (((y.val.take k).map big).map Int.cast)) _ _ _ _ (by simp) (by simp [hv, AreZ.empty]) ?_ ?_
  · intro i it it' r hi e hr
    rw [masks_val] at hi
    have lr : r.val.length = i.val := by rw [hr.length]; simp; omega
    have := big_size
    simp only [session.Session.commit_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref]
    step as ⟨a, ha⟩
    step as ⟨z, hz⟩
    step with secret_push _ r z (by omega) as ⟨r', h'⟩
    refine ⟨_, rfl, ?_⟩
    rw [h', List.take_succ_eq_append_getElem (by omega), List.map_append, List.map_append, ← ha]
    exact hr.push hz
  · intro it it' r e hr
    simp only [session.Session.commit_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [masks_val, List.take_of_length_le hy.le] at hr⟩

variable {s : session.Session} {σ : Sess}
theorem held_loop (hq : planOf s.plan = σ.plan) (hf : σ.plan.Fits) (hs : σ.size ≤ 32) (hd : AreZ s.pads.val σ.pads) (ld : σ.pads.length = σ.size * σ.plan.pads)
    (hm : AreZ s.masks.val σ.masks) (lm : σ.masks.length = σ.plan.lanes * σ.plan.groups) (j : Usize) (hj : j.val < σ.size) (F) (v : alloc.vec.Vec zq.Zq) {V}
    (hv : AreZ v.val V) (lv : V.length = 48) : session.Session.commit_loop0_loop1 ⟨0#usize, s.plan.groups⟩ s.pairs s.plan.opened s.plan.groups s.plan.lanes s.store
      s.load s.sid s.tossed s.stage s.draws s.vectors s.weights s.keyed s.rest s.ct s.phase s.slots s.squares s.y s.z s.matrix s.early s.masks s.pads F s.keys
      s.verdict s.spent j v ⦃ r => AreZ r.val (V ++ (List.range σ.plan.groups).flatMap (σ.held j.val)) ∧ r.val.length = σ.plan.first σ.plan.groups ⦄ := by
  have eg : s.plan.groups.val = σ.plan.groups := congrArg Plan.groups hq
  have sm := hf.small
  unfold session.Session.commit_loop0_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec zq.Zq) => AreZ r.val (V ++ (List.range k).flatMap (σ.held j.val)) ∧ r.val.length = σ.plan.first k) _ _ _ _ (by simp)
    ⟨by simpa using hv, by rw [hv.length, lv]; simp [Plan.first]⟩ ?_ ?_
  · rintro g it it' r hg e ⟨h1, h2⟩
    have b : σ.plan.lanes * g.val ≤ σ.plan.lanes * σ.plan.groups := Nat.mul_le_mul_left _ (by omega)
    have := big_size
    have e2 : r.val.length = 48 + 2 * (σ.plan.lanes * g.val) := by rw [h2, Plan.first]; ring
    simp only [session.Session.commit_loop0_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref]
    refine spec_bind (held_spec (s := { s with fresh := F }) hq hf hs hd ld j g hj (by omega) hm lm) fun w ⟨hw, lw⟩ => ?_
    refine spec_bind (secret_extend _ (fun _ => rfl) r _ (by rw [deref_val]; omega)) fun r' h' => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [h', deref_val, List.range_succ, List.flatMap_append, ← List.append_assoc, List.flatMap_singleton]; exact h1.append hw
    · rw [h', deref_val, List.length_append, e2, lw, Plan.first]; ring
  · rintro it it' r e h
    simp only [session.Session.commit_loop0_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, eg ▸ h⟩

theorem commit_spec (w : Words64) {T} [Streams.Laws] [Code.Laws] [Trees.Laws] [Trees.Expands T] [Store.Laws] {L l} (dg : Std.Array U8 64#usize)
    (hp : PairsIs s.pairs σ.pairs) (hq : planOf s.plan = σ.plan) (hf : σ.plan.Fits) (hs : σ.size ≤ 32)
    (names : bytes s.store.val = σ.store ∧ bytes s.sid.val = σ.sid) (hm : AreZ s.masks.val σ.masks) (hd : AreZ s.pads.val σ.pads)
    (lm : σ.masks.length = σ.plan.lanes * σ.plan.groups) (ld : σ.pads.length = σ.size * σ.plan.pads) (hy : s.y.val.map big = σ.y) (ly : σ.y.length = 48)
    (none : s.fresh.val = []) (hl : IsLoaded L l) (inside : ∀ j ∈ σ.pairs.set, j < l.store.n) (own : l.store.party = σ.pairs.party) :
    s.commit L dg ⦃ r => let made := σ.others.map (commit T σ l (bytes dg.val))
      bytes r.1.val = made.flatMap (·.2) ∧ ∃ F, r.2 = { s with fresh := F } ∧ List.Forall₂ Trees.IsFresh F.val (made.map (·.1)) ∧
        ∀ x ∈ made, x.1.values.length = σ.plan.places ∧ x.1.tags.length = σ.plan.places ∧ x.2.length = (132 * (31 * σ.plan.rows + 9) + 7) / 8 + 32 ⦄ := by
  have f : (planOf s.plan).Fits := hq ▸ hf
  have sm := hf.small
  have pl : σ.pairs.place < σ.size := hp.2.2.2.2.1
  have cnt := others_count pl
  have q := PairsIs.at hp
  have W := wide_of w; unfold MoulinUnaided.Wire.Wide at W
  unfold session.Session.commit
  refine spec_bind (others_spec hp) fun oth ho => spec_bind (rows_spec f) fun rows hr => ?_
  rw [hq] at hr
  have lo := nats_length ho
  refine spec_bind (Pₘ := fun (r : pairs.Pairs × session.Plan × alloc.vec.Vec columns.Fresh × alloc.vec.Vec U8) => r.1 = s.pairs ∧ r.2.1 = s.plan ∧
    let made := σ.others.map (commit T σ l (bytes dg.val))
    bytes r.2.2.2.val = made.flatMap (·.2) ∧ List.Forall₂ Trees.IsFresh r.2.2.1.val (made.map (·.1)) ∧
      ∀ x ∈ made, x.1.values.length = σ.plan.places ∧ x.1.tags.length = σ.plan.places ∧ x.2.length = (132 * (31 * σ.plan.rows + 9) + 7) / 8 + 32) ?_ ?_
  swap
  · rintro ⟨_, _, F, out⟩ ⟨rfl, rfl, h1, h2, h3⟩
    exact (spec_ok _).2 ⟨h1, F, rfl, h2, h3⟩
  unfold session.Session.commit_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec columns.Fresh × alloc.vec.Vec U8) =>
    let made := (σ.others.take k).map (commit T σ l (bytes dg.val))
    bytes r.2.val = made.flatMap (·.2) ∧ List.Forall₂ Trees.IsFresh r.1.val (made.map (·.1)) ∧
      ∀ x ∈ made, x.1.values.length = σ.plan.places ∧ x.1.tags.length = σ.plan.places ∧ x.2.length = (132 * (31 * σ.plan.rows + 9) + 7) / 8 + 32)
    _ _ _ _ (by simp) ⟨by simp, by simp [none], by simp⟩ ?_ ?_
  · rintro k it it' ⟨F, out⟩ hk e ⟨h1, h2, h3⟩
    have hk : k.val < σ.others.length := by simpa [← lo] using hk
    dsimp only at h1 h2 h3
    obtain ⟨a1, a2⟩ := others_at pl hk
    have lF : F.val.length = k.val := by rw [h2.length_eq]; simp; omega
    have lout : out.val.length ≤ 32 * 30000 := by
      rw [← bytes_length, h1, flat_length fun x hx => (h3 x hx).2.2]
      exact Nat.mul_le_mul (by simp; omega) (by omega)
    have := width_val; have := columns_val
    simp only [session.Session.commit_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref, secret_new, lift]
    step as ⟨j, hj⟩
    have ej : j.val = σ.others[k.val]! := hj ▸ nats_get ho (by omega)
    rw [← ej] at a1 a2
    step with Streams.Laws.own hp as ⟨me, hme⟩
    step as ⟨i2, _⟩
    step with masks_loop s.y (by rw [← ly, ← hy, List.length_map]) _ (with_capacity_val _) as ⟨v1, hv1⟩
    rw [hy] at hv1
    step with held_loop hq hf hs hd ld hm lm j a1 F v1 hv1 (by simpa using ly) as ⟨v2, hv2, lv2⟩
    have ls : j.val < s.pairs.set.val.length := by rw [q.2.2]; exact a1
    step as ⟨i3, h3'⟩
    have e3 : i3.val = σ.pairs.set[j.val]! := h3' ▸ PairsIs.get hp ls
    step with Trees.Laws.session as ⟨label, hlab⟩
    rw [names.1, names.2, hme, e3] at hlab
    step as ⟨i4, h4⟩
    have e4 : i4.val = σ.pairs.set[j.val]! := h4 ▸ PairsIs.get hp ls
    refine spec_bind (toward_part hl hp inside own a1 a2 i4 e4) ?_
    rintro ⟨pr, ve⟩ ⟨hpr, -⟩
    rw [e4] at hpr
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (places_spec f) fun n hn => ?_
    rw [hq] at hn
    refine spec_bind (Trees.Expands.drawn _ _ _ _ n hpr hlab (by omega)) fun fr ⟨d1, d2, d3⟩ => ?_
    rw [hn] at d1 d2 d3
    step as ⟨i6, _⟩
    step as ⟨i7, _⟩
    step as ⟨i8, _⟩
    have lV := hv2.length
    have enc : (Code.encode (σ.y.map Int.cast ++ (List.range σ.plan.groups).flatMap (σ.held j.val))).length = σ.plan.rows := by
      rw [Code.encode_length, ← lV, lv2]; rfl
    refine spec_bind (Code.Laws.encode _ _ (by rw [deref_val]; exact hv2) (by omega)) fun t ht => ?_
    refine spec_bind (Trees.Laws.putRows _ _ 0#usize _ _ _ [] d1 ht (by rw [enc, d2]; simp; omega) (by simp [AreZ.empty]) (by rw [enc]; simp; omega)) ?_
    rintro ⟨fr1, df1⟩ ⟨p1, p2⟩
    have lv := Trees.putRows_values _ (a := 0) (by rw [enc, d2]; omega)
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (pads_spec f) fun i9 h9 => ?_
    rw [hq] at h9
    have b : σ.plan.pads * (j.val + 1) ≤ σ.plan.pads * σ.size := Nat.mul_le_mul_left _ a1
    have c : σ.plan.pads * σ.size ≤ 641 * 32 := Nat.mul_le_mul (by omega) hs
    have lp := hd.length
    rw [Nat.mul_succ] at b; rw [Nat.mul_comm] at ld
    step as ⟨i10, h10⟩
    rw [h9] at h10
    step as ⟨z, hz⟩
    have hz : IsZ z σ.pads[σ.plan.pads * j.val]! := by rw [hz, ← h10]; exact hd.get (by omega)
    refine spec_bind (Trees.Laws.putCover _ _ rows _ _ _ _ p1 (by rw [hr]; exact sm.2.2.2.2.2.1.trans_eq (lv.trans d2).symm) hz p2 (by simp [enc]; omega)) ?_
    rintro ⟨fr2, df2⟩ ⟨c1, c2⟩
    rw [hr] at c1 c2
    have l2 : df2.val.length = 31 * σ.plan.rows + 9 := by rw [c2.length]; simp [enc]
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (Arith.Laws.pack _ _ (by rw [deref_val]; exact c2) (by simp; omega)) fun bs hb => ?_
    have lb : bs.val.length = (132 * (31 * σ.plan.rows + 9) + 7) / 8 := by rw [← bytes_length, hb]; simp [enc]
    refine spec_bind (Streams.Laws.hand j _ _ _ out hp a1 (by simp) (by simp; omega) (by simp; omega)) fun out' ho' => ?_
    step as ⟨F', hF⟩
    have one : session.UPLOAD.val = 1 := by simp [session.UPLOAD]
    have next : (σ.others.take (k.val + 1)).map (commit T σ l (bytes dg.val)) =
        (σ.others.take k.val).map (commit T σ l (bytes dg.val)) ++ [commit T σ l (bytes dg.val) j.val] := by
      rw [List.take_succ_eq_append_getElem hk, List.map_append, ej, getElem!_pos σ.others _ hk]; rfl
    have sent : bytes bs.val = packZ _ := hb.trans (List.nil_append _)
    refine ⟨_, rfl, ?_⟩
    dsimp only
    rw [next, List.flatMap_append, List.map_append, ← h1, hF, List.flatMap_singleton]
    refine ⟨ho'.trans ?_, List.rel_append h2 (.cons c1 .nil), fun x hx => ?_⟩
    · rw [one, deref_val, sent, to_slice_val]; rfl
    · rcases List.mem_append.1 hx with m | m
      · exact h3 x m
      · rw [List.mem_singleton.1 m]
        refine ⟨(Trees.putCover_values ..).trans (lv.trans d2), d3, ?_⟩
        rw [← lb, ← bytes_length, sent]; exact hand_length ..
  · rintro it it' ⟨F, out⟩ e h
    simp only [session.Session.commit_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [List.take_of_length_le (by simp [lo])] at h
    exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, h⟩
end Refine.GlazeLasting.Session
