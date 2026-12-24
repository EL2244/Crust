import Refine.GlazeLevers.Proof.Check.Call
import Refine.GlazeLasting.Proof.Session.Gate
/-! # The call Check -/
noncomputable section
namespace Refine.GlazeLevers.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical Finset
open glaze_lasting (zq.Zq error.Abort)
open Glaze (F Runs)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)
open Moulin (secret_deref secret_deref_mut secret_new)
open GlazeSamples (Loaded IsLoaded IsWrite IsToward IsOn Load.Laws Packed.Laws Tags.Joins hashed dot)
open GlazeSamples.Check (Call Read Tested lane_step lane_end powers_of toward_spec hashed_length)
open GlazeLasting (ZQ IsZ AreZ Alike PairsIs outcome need due packZ isZ_zero check_eq need_then need_ok need_pos need_neg branch_ok branch_err residual_err others_mem others_length)
open GlazeLasting.Check (Claim ClaimsAre Few PowersAre timesX joined inner lanes weights target context held_iff held_length held_get held_set rel_get rel_push
  range_map_succ vec_at vec_mut vec_at' vec_mut' slice_at range_set range_at set_z zclone to_vec_of take_succ! nats_at deref_z or_zero gate alike_of check_alike go_opt)

theorem hand_length (σ L c keyed g k) : (hand σ L c keyed g k).length = 179 := by
  simp [hand, GlazeLasting.Session.hand_length, hashed_length]
theorem array_at {s σ} (h : SessionIs s σ) {v : alloc.vec.Vec Usize} (hv : nats v.val = σ.others) (k : Usize) (hk : k.val < σ.others.length)
    (lt : σ.others[k.val]! < σ.size) : ∃ o j, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) v k = ok o ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) s.pairs.set o = ok j ∧ o.val = σ.others[k.val]! ∧ j.val = σ.pairs.set[σ.others[k.val]!]! := by
  have lv : k.val < v.val.length := by rw [← nats_length, hv]; exact hk
  have eo := nats_at hv lv
  have q := GlazeLasting.Session.PairsIs.at h.pairs
  have ls : v.val[k.val].val < s.pairs.set.val.length := by rw [eo, q.2.2]; exact lt
  exact ⟨_, _, vec_at v k lv, vec_at _ _ ls, eo, by rw [nats_at q.1 ls, eo]⟩

variable [Ext] [GlazeLasting.Arith.Laws] [Class.Laws] [B : Session.Base]
theorem omega_loop {s σ} (h : SessionIs s σ) (g : Usize) (hg : g.val < σ.plan.groups) {n c C} (hc : CallIs n c C) (keyed : alloc.vec.Vec zq.Zq) {K} (hK : AreZ keyed.val K)
    (lK : K.length = 5) (k : Usize) (hk : k.val + 1 < σ.size) :
    check.Session.check_loop0_loop0 ⟨0#usize, session.LANES⟩ s.pairs.set s.pairs.place s.pairs.keys s.plan s.load s.sid s.weighed s.stage s.draws s.vectors
      s.weights s.keyed s.rest s.ct s.phase s.slots s.products s.y s.z s.matrix s.early s.pads s.held s.tags s.keys s.verdict s.spent g c keyed k
      (Array.repeat 5#usize zq.Zq.ZERO) ⦃ r => r.1 = c ∧ AreZ r.2.val ((List.range 5).map fun l => joined C.beta (ofGroup σ g.val σ.held[k.val]!) l - K[l]!) ⦄ := by
  have five := lanes_val; have := hK.length
  have hp := (powers_of hc.beta.2).1 hc.beta.1
  have lb := hc.beta.2
  have lh := h.held.length_eq; have fh := h.fine.held
  have hk' : k.val < s.held.val.length := by omega
  have q := rel_get h.held hk'
  have lq := fh.2 σ.held[k.val]! (by rw [getElem!_pos σ.held _ (by omega)]; exact List.getElem_mem _)
  unfold check.Session.check_loop0_loop0
  refine index_loop _ (fun i (r : Std.Array zq.Zq 5#usize) => AreZ r.val ((List.range 5).map fun l =>
    if l < i then joined C.beta (ofGroup σ g.val σ.held[k.val]!) l - K[l]! else 0)) _ _ _ _ (by simp)
    ?_ ?_ ?_
  · exact (AreZ.replicate isZ_zero 5).congr (by simp [List.range_succ])
  · intro i it it' y hi e t
    simp only [check.Session.check_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, vec_at s.held k hk', secret_deref, joined_eq, vec_at keyed i (by omega)]
    refine spec_bind (of_group_spec _ _ h.plan (deref_z q) lq g hg h.fine.plan.2.2.2.1) fun x hx => ?_
    refine spec_bind (GlazeLasting.Check.joined_spec _ (by simpa using hp) x hx (by rw [group_length lq hg, lb]) i (by omega)) fun z hz => ?_
    refine spec_bind (GlazeLasting.Arith.Laws.sub hz (hK.get (by omega))) fun o ho => ?_
    step as ⟨a, ha⟩
    refine ⟨_, rfl, ?_⟩
    rw [ha, Array.set_val_eq]
    exact (t.set ho _).congr (lane_step (fun l => joined C.beta (ofGroup σ g.val σ.held[k.val]!) l - K[l]!) ..)
  · intro it it' y e t
    simp only [check.Session.check_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, rfl, t.congr (by rw [five]; exact lane_end ..)⟩

variable [GlazeLasting.Streams.Laws] [Load.Laws]
theorem hands_loop (big : 2 ^ 61 ≤ Usize.max) {s σ L l} (h : SessionIs s σ) (hl : IsLoaded L l) (on : σ.On l) (ad : σ.admitted l = .ok ()) (g : Usize)
    (hg : g.val < σ.plan.groups) {c C} (hc : CallIs σ.size c C) (keyed : alloc.vec.Vec zq.Zq) {K} (hK : AreZ keyed.val K) (lK : K.length = 5)
    (v : alloc.vec.Vec Usize) (hv : nats v.val = σ.others) {w} (hw : IsZ w σ.weights[σ.pairs.place]!) :
    check.Session.check_loop0 ⟨0#usize, alloc.vec.Vec.len v⟩ s.pairs.set s.pairs.place s.pairs.keys s.plan s.load s.sid s.weighed s.stage s.draws s.vectors
      s.weights s.keyed s.rest s.ct s.phase s.slots s.products s.y s.z s.matrix s.early s.pads s.held s.tags s.keys s.verdict s.spent L g c.context c keyed v w
      (alloc.vec.Vec.new U8) ⦃ r => r.1 = c ∧ bytes r.2.val = (List.range σ.others.length).flatMap (hand σ l C K g.val) ⦄ := by
  have lo : σ.others.length + 1 = σ.size := others_length h.pairs.2.2.2.2.1
  have lv : v.val.length = σ.others.length := by rw [← hv, nats_length]
  have most := h.fine.size.2
  have lt := h.macs.1.length_eq; have ft := h.fine.tags
  unfold check.Session.check_loop0
  refine index_loop _ (fun i (r : check.Call × alloc.vec.Vec U8) => r.1 = c ∧ bytes r.2.val = (List.range i).flatMap (hand σ l C K g.val)) _ _ _ _ (by simp)
    ⟨rfl, rfl⟩ ?_ ?_
  · rintro k it it' ⟨_, out⟩ hk e ⟨rfl, I⟩
    have hk : k.val < σ.others.length := by simpa [lv] using hk
    dsimp only at I
    have lout : out.val.length = k.val * 179 := by
      rw [← bytes_length, I, GlazeLasting.Session.flat_length fun x _ => hand_length σ l C K g.val x, List.length_range]
    obtain ⟨p1, p2, p3, p4⟩ := partner_of h hl on ad hk
    obtain ⟨o, j, e1, e2, eo, ej⟩ := array_at h hv k hk p1
    have kt : k.val < s.tags.val.length := by omega
    have q := rel_get h.macs.1 kt
    have lq := (ft.2 σ.tags[k.val]! (by rw [getElem!_pos σ.tags _ (by omega)]; exact List.getElem_mem _)).1
    simp only [check.Session.check_loop0.body, e, bind_tc_ok, uncurry_apply_pair, e1, e2]
    refine spec_bind (omega_loop h g hg hc keyed hK lK k (by omega)) ?_
    rintro ⟨_, sent⟩ ⟨rfl, hs⟩
    simp only [uncurry_apply_pair, vec_at s.tags k kt, secret_deref, bind_tc_ok, lift]
    refine spec_bind (of_group_spec _ _ h.plan (deref_z q.2) lq g hg h.fine.plan.2.2.2.1) fun tags ht => ?_
    refine spec_bind (toward_spec hl j (ej ▸ p2) (ej ▸ p3)) ?_
    rintro ⟨t, _⟩ ⟨a1, -, a2, -⟩
    simp only [uncurry_apply_pair]
    refine spec_bind (sums_spec hc tags ht (group_length lq hg) hw _ (deref_z a1.2) a2.2.2) fun sums hsums => spec_bind bytes_size fun n _ => ?_
    refine spec_bind (GlazeLasting.Arith.Laws.pack _ _ (by rw [to_slice_val]; exact hs) (by simp; omega)) fun m hm => ?_
    rw [show bytes (alloc.vec.Vec.with_capacity U8 n).val = [] from rfl, List.nil_append] at hm
    have lm : m.val.length = 83 := by rw [← bytes_length, hm]; simp
    refine spec_bind (GlazeLasting.Streams.Laws.own h.pairs) fun me hme => ?_
    refine spec_bind (B.hashed _ me j _ _ (deref_z hsums) (by simp; omega) (by simp [GlazeSamples.Check.Call.sums])) fun a ha => ?_
    refine spec_bind (extend_spec _ _ (by simp; omega)) fun m2 hm2 => ?_
    refine spec_bind (GlazeLasting.Streams.Laws.hand o _ _ _ out h.pairs (eo ▸ p1) (by simp) (by simp [hm2]; omega) (by simp; omega)) fun out' ho => ?_
    refine (spec_ok _).2 ⟨_, rfl, rfl, ho.trans ?_⟩
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← I, step_val, deref_val, hm2, bytes_append, to_slice_val, to_slice_val, ha, deref_val, hm,
      hc.cx, hme, eo, ej, ← p4]
    rfl
  · rintro it it' ⟨_, out⟩ e ⟨rfl, I⟩
    simp only [check.Session.check_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, rfl, by rw [← lv, ← vec_len_val]; exact I⟩

variable [Ring.Laws]
theorem run_spec (big : 2 ^ 61 ≤ Usize.max) {s σ L l} (g : Usize) (x : Slice glaze_lasting.check.Claim) {X} (vw : Std.Array U8 64#usize) (h : SessionIs s σ)
    (hl : IsLoaded L l) (on : σ.On l) (hx : ClaimsAre x.val X) (few : Few X) :
    Runs (check.Session.check s L g x vw) (run σ l g.val X (bytes vw.val)).run fun r y =>
      Alike (fun a b => CallIs σ.size a.1 b.1.1 ∧ bytes a.2.val = b.1.2 ∧ b.1.2.length = (σ.size - 1) * 179 ∧ SessionIs r.2 b.2 ∧ Keeps σ b.2) r.1 y ∧
        ∀ e, y = .error e → r.2 = s := by
  have en : (alloc.vec.Vec.len s.slots).val = σ.plan.n := by rw [vec_len_val, held_length h.slots.1, h.fine.lasting.2.2.1]
  have ep : s.pairs.place.val = σ.pairs.place := by rw [h.pairs.1]
  have lo : σ.others.length + 1 = σ.size := others_length h.pairs.2.2.2.2.1
  unfold check.Session.check run
  refine .step (spec_mono (B.ready h) fun b hb => .step (spec_mono (?_ : _ ⦃ b1 => b1 = true ↔ σ.stage = 8 ∧ g.val < σ.plan.groups ∧ ¬ σ.spent.testBit g.val ⦄) fun b1 hb1 => ?_))
  · split
    · next c => exact spec_mono (unspent_spec h g) fun r hr => by rw [hr, and_iff_right (hb.1 c)]
    · next c => exact (spec_ok _).2 (by simp only [Bool.false_eq_true, false_iff]; exact fun d => c (hb.2 d.1))
  refine gate (check_alike _ _ hb1) (fun e => by simp [residual_err, Alike]) fun _ _ ok _ => ?_
  obtain ⟨st, hg, -⟩ := need_ok.1 ok
  refine gate (spec_mono (B.admitted h hl) fun _ => alike_of) (fun e => by simp [residual_err, Alike]) fun _ _ ad _ => ?_
  simp only [secret_deref, bind_tc_ok, context_eq]
  refine .step (spec_mono (GlazeLasting.Check.context_spec big vw g _ x hx few) fun o ho => ?_)
  rw [en] at ho
  refine gate (Q := fun a b => bytes a.val = b ∧ ∀ a ∈ X, ∀ t ∈ a.terms, t.1 < σ.plan.n) ?_ (fun e => by simp [residual_err, Alike]) ?_
  · cases o with
    | none => simp [← ho, core.option.Option.ok_or, due, Alike]
    | some a =>
      have fit : ∀ a ∈ X, ∀ t ∈ a.terms, t.1 < σ.plan.n := by
        unfold context at ho; split at ho
        · next c => exact fun a m => (c.2 a m).2
        · cases ho
      simpa [← ho, core.option.Option.ok_or, due, Alike] using fit
  rintro cx _ - ⟨rfl, fit⟩
  have := h.fine.plan.2.2.2.1
  refine .step ?_
  step as ⟨i, hi⟩
  have h' : SessionIs { s with spent := s.spent ||| i } { σ with spent := σ.spent ||| 2 ^ g.val } :=
    { h with
      numbers := ⟨h.numbers.1, h.numbers.2.1, by
        have : 2 ^ g.val < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
        simp only [UScalar.val_or, hi, h.numbers.2.2, Nat.one_shiftLeft, U64.size, U64.numBits, UScalarTy.numBits]
        rw [Nat.mod_eq_of_lt this]⟩
      fine := { h.fine with } }
  simp only [lift, bind_tc_ok, go_opt]
  refine .bind (call_spec h' (by simp [st]) g hg cx x hx fit) ?_
  rintro ⟨c, k⟩ ⟨C, keyed⟩ - ⟨hc, ec, hk, lk⟩
  dsimp only at hc ec hk lk
  subst ec
  simp only [uncurry_apply_pair]
  refine .some (spec_bind (B.others h') fun v hv => ?_)
  obtain ⟨w, i3, hw⟩ := weight_at h s.pairs.place (ep ▸ h.pairs.2.2.2.2.1)
  rw [ep] at hw
  rw [alloc.vec.Vec.index_slice_index] at i3
  simp only [i3, bind_tc_ok]
  refine spec_bind (hands_loop big h' hl on ad g hg hc k hk lk v hv hw) ?_
  rintro ⟨_, out⟩ ⟨rfl, g2⟩
  simp only [uncurry_apply_pair]
  refine spec_bind (Sums.first_spec _ g (by omega)) fun a ha => ?_
  step as ⟨n, hn⟩
  refine spec_bind (Sums.first_spec _ n (by omega)) fun z hz => ?_
  rw [hn] at hz
  replace ha : a.val = σ.plan.first g.val := h.plan ▸ ha
  replace hz : z.val = σ.plan.first (g.val + 1) := h.plan ▸ hz
  refine spec_bind (B.erase g.val a z h' (by simp [st]) hg ha hz) fun t ht => ?_
  rw [ha, hz] at ht
  simp only [ct.open_slice, bind_tc_ok]
  refine (spec_ok _).2 ⟨⟨hc, g2, ?_, ht, rfl, rfl, rfl, rfl, rfl, rfl⟩, nofun⟩
  dsimp only
  rw [GlazeLasting.Session.flat_length fun x _ => hand_length σ l C keyed g.val x, List.length_range]; congr 1; omega

end Refine.GlazeLevers.Check
