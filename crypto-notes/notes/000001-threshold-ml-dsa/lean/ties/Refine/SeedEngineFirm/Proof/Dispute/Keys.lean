import Refine.SeedEngineFirm.Proof.Dispute.Shared
import Refine.SeedEngine.Proof.Name
/-! # The keys on a vector, and their values under a lane -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

variable {a : answer.Own T} {o : Own R}

theorem padded_spec (P : Plan) (p i : Usize) : answer.padded P p i ⦃ r => (r = true ↔ Padded P p.val i.val) ⦄ := by
  unfold answer.padded Padded
  dsimp only
  split
  · next c =>
    have c : p.val < P.steps.val.length := by simpa using c
    refine spec_bind (step_at _ c) fun s e => ?_
    subst e
    split
    · next d =>
      have d : i.val < (step P p.val).count.val := d
      refine spec_bind (step_at _ c) fun s e => ?_
      subst e
      cases (step P p.val).kind <;> simp [c, d]
    · next d => exact (spec_ok _).2 ⟨by simp, fun k => (d k.2.1).elim⟩
  · next c => exact (spec_ok _).2 ⟨by simp, fun k => (c (by simpa using k.1)).elim⟩
theorem inside_iff (x y : U32) : x &&& ~~~y = 0#u32 ↔ x.val &&& y.val = x.val := by
  have hy : y.val < 2 ^ 32 := by scalar_tac
  have hx : x.val < 2 ^ 32 := by scalar_tac
  have : (~~~y).val = 2 ^ 32 - (y.val + 1) := by
    have : (~~~y).val = 2 ^ 32 - 1 - y.val := BitVec.toNat_not
    omega
  rw [UScalar.eq_equiv, UScalar.val_and, this]
  refine ⟨fun h => Nat.eq_of_testBit_eq fun j => ?_, fun h => Nat.eq_of_testBit_eq fun j => ?_⟩
  all_goals
    have h := congrArg (·.testBit j) h
    have big : 32 ≤ j → x.val.testBit j = false := fun c => Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by norm_num) c))
    simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_succ hy, show (0#u32).val = 0 from rfl, Nat.zero_testBit] at h ⊢
    by_cases c : j < 32
    · cases e : x.val.testBit j <;> cases e' : y.val.testBit j <;> simp_all
    · simp [big (by omega)]
theorem own_keyed_spec {a l} (h : IsLoad a l) (covers : Slice U32) (B : U32) : answer.keyed a covers B ⦃ r =>
    (r = true ↔ if l.Packed then B.val ∈ nats covers.val else (members B.val).card = 2 ∧ B.val &&& l.senders = B.val) ⦄ := by
  have es : a.senders.val = l.senders := by rw [h.2]
  unfold answer.keyed
  refine spec_bind (packed_spec h) fun p ep => ?_
  split
  · next c =>
    rw [if_pos (ep.1 c), contains_eq core.cmp.PartialEqU32 (fun x y => by simp [core.cmp.impls.PartialEqU32.eq])]
    simp only [spec_ok, decide_eq_true_eq]
    exact ⟨List.mem_map_of_mem, fun k => let ⟨_, m, e⟩ := List.mem_map.1 k; UScalar.eq_of_val_eq e ▸ m⟩
  · next c =>
    rw [if_neg (mt ep.2 c)]
    refine spec_bind (count_members_spec B) fun n en => ?_
    split
    · next d => simp only [lift, bind_tc_ok, spec_ok, decide_eq_true_eq, inside_iff, es, ← en, d, true_and, show (2#u32).val = 2 from rfl]
    · next d => exact (spec_ok _).2 ⟨by simp, fun k => (d (UScalar.eq_of_val_eq (en.trans k.1))).elim⟩
theorem quarrel_spec (W : Words64) (hu : Sees u b) (h : Facts b u.views.val.length) (covers : Slice U32) (a : Array Usize 3#usize)
    (ha : ∀ n ∈ a.val, n.val < 2 ^ 32) : answer.quarrel u covers a ⦃ r =>
      r.map siteIn = quarrel b.P b.rid b.views (nats covers.val) (nats a.val)[0]! (nats a.val)[1]! (nats a.val)[2]! ⦄ := by
  unfold answer.quarrel quarrel
  step as ⟨p, ep⟩
  step as ⟨i, ei⟩
  step as ⟨B, eB⟩
  have lt := ha B (eB ▸ List.getElem_mem _)
  rw [nats_get (by simp), nats_get (by simp), nats_get (by simp), ← ep, ← ei, ← eB, hu.1]
  refine spec_bind (padded_spec _ p i) fun t et => ?_
  split
  swap
  · next c => exact (spec_ok _).2 (by rw [if_neg (mt et.2 c)]; rfl)
  rename_i c
  replace c := et.1 c
  obtain ⟨r1, r2⟩ := round_facts h c.1
  have := h.plan.2.2.2.2.1
  rw [if_pos c]
  refine spec_bind (carrier_spec W h p c.1) fun r er => ?_
  generalize hc : carrier b.P p.val = k at er
  rcases er with @⟨y, k, ey⟩ | _
  swap
  · simp
  have load := ey.load
  have spot := fun B => spot_of W h hc ey i B c
  obtain ⟨ls, j, f⟩ := y
  have e32 : (UScalar.cast .U32 B).val = B.val := by simp only [UScalar.cast_val_eq, UScalarTy.numBits]; omega
  simp only [branch_some, bind_tc_ok, lift, uncurry_apply_pair, Option.bind_some]
  refine spec_bind load fun l el => spec_bind (own_keyed_spec el covers _) fun d ed => spec_bind (spot _) fun s es => ?_
  refine spec_bind (step_at _ c.1) fun st e => ?_
  subst e
  step as ⟨n, en⟩
  step as ⟨g, eg⟩
  rw [e32] at ed es
  split
  · next q =>
    rw [if_pos (ed.1 q), spec_ok, Option.map_some, siteIn]
    obtain ⟨e1, e2, e3, e4⟩ := es
    simp only [e1, e2, e3, e4, e32, hu.2.1, siteOf]
    rw [← en, ← hu.2.2.1 _ (by omega), Slots.view, eg, getElem!_pos _ _ (by simp; omega), List.getElem_map]
  · next q => exact (spec_ok _).2 (by rw [if_neg (mt ed.2 q)]; rfl)

theorem others_of {β : Type} (U : U32) (me : Usize) (h : me.val < 32) {f : alloc.vec.Vec Usize → Result β} {post}
    (hf : ∀ l, nats l.val = (listed U.val).erase me.val → f l ⦃ post ⦄) :
    (do let i ← 1#u32 <<< me; let i1 ← lift (~~~ i); let i2 ← lift (U &&& i1); let l ← program.members i2; f l) ⦃ post ⦄ := by
  step as ⟨i, ei⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (members_spec _) fun l el => hf l (el.trans ?_)
  have m := without_eq (U := U) (c := U &&& ~~~i) h ei rfl rfl
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun _ _ _ _ a c => absurd a c.not_gt) (listed_sorted _) ((listed_sorted _).sublist List.erase_sublist)
    ((List.perm_ext_iff_of_nodup (listed_nodup _) ((listed_nodup _).erase _)).2 fun j => ?_)
  rw [(listed_nodup _).mem_erase_iff, mem_listed, mem_listed, ← mem_members, m, Finset.mem_erase, mem_members]
/-- The sets with a key on a vector, each with its key. -/
def keysOn (o : Own R) (l : Load) : List (ℕ × Bytes) :=
  if l.Packed then o.covers else ((listed l.senders).erase o.me).map fun l => (2 ^ o.me + 2 ^ l, o.pairs l)
theorem covers_le {P : Plan} (B : ℕ) : (crewSets P.terms B).length ≤ 2 ^ 32 := by
  unfold crewSets
  dsimp only
  split
  · rw [List.length_map]
    refine (List.length_filter_le ..).trans ?_
    rw [List.length_range]
    exact Nat.pow_le_pow_right (by norm_num) ((Nat.mod_le ..).trans (members_le _))
  · simp
theorem keys_spec (h : Mine C I u v a o) {x l} (hx : IsLoad x l) (hs : ∀ j, l.senders.testBit j → j < v.P.terms.n.val) :
    answer.Own.keys I a x ⦃ k s => k.val.length = s.val.length ∧ s.val.length ≤ 2 ^ 32 ∧ (nats s.val).zip (keyList k) = keysOn o l ⦄ := by
  have M := umax h.words
  obtain ⟨m1, -, m3⟩ := h.number
  have es : x.senders.val = l.senders := by rw [hx.2]
  unfold answer.Own.keys keysOn
  refine spec_bind (packed_spec hx) fun p ep => ?_
  split
  · next c =>
    rw [if_pos (ep.1 c), vecClone_eq _ array_clone, vecClone_eq _ fun _ => rfl]
    simp only [bind_tc_ok, spec_ok]
    exact ⟨h.own.covers.2.1, by rw [← nats_length, h.own.covers.1]; exact (List.length_filter_le ..).trans (covers_le _), h.own.covers.2.2⟩
  rename_i c
  rw [if_neg (mt ep.2 c)]
  refine others_of _ _ (by omega) fun L eL => ?_
  rw [es, m1] at eL
  have few : ((listed l.senders).erase o.me).length ≤ 32 := List.erase_sublist.length_le.trans (listed_le _)
  unfold answer.Own.keys_loop
  refine Batch.Proof.list_loop ((listed l.senders).erase o.me) _ (fun p (s : alloc.vec.Vec (Array U8 32#usize) × alloc.vec.Vec U32) =>
    keyList s.1 = p.map o.pairs ∧ nats s.2.val = p.map (2 ^ o.me + 2 ^ ·)) _ _ _ (len_nats eL) ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨k, s⟩ hi e ⟨g1, g2⟩ -
    obtain ⟨ne, m⟩ := (listed_nodup _).mem_erase_iff.1 (List.getElem_mem hi)
    rw [mem_listed] at m
    have l1 : k.val.length ≤ 32 := by have := congrArg List.length g1; simp [keyList] at this; omega
    have l2 : s.val.length ≤ 32 := by have := congrArg List.length g2; simp at this; omega
    simp only [answer.Own.keys_loop.body, e, bind_tc_ok]
    refine spec_bind (nats_at eL i hi) fun j ej => spec_bind (key_at h j (ej ▸ hs _ m.2)) fun y ey => ?_
    step as ⟨k', ek⟩
    obtain ⟨j', e', ej'⟩ := spec_imp_exists (nats_at eL i hi)
    simp only [show L.index_usize i = _ from e', bind_tc_ok]
    refine pair_of _ _ (by omega) (by omega) (by omega) fun B eB => ?_
    step as ⟨s', es⟩
    exact ⟨_, rfl, by rw [keyList, ek, List.map_append, List.map_append, ← g1, ← ej, List.map_singleton, List.map_singleton, ey]; rfl,
      by rw [es, nats_append, g2, List.map_append, ← ej', ← m1, List.map_singleton, ← eB]; rfl⟩
  · rintro it it' ⟨k, s⟩ e ⟨g1, g2⟩
    simp only [answer.Own.keys_loop.body, e, bind_tc_ok]
    have l1 := congrArg List.length g1
    have l2 := congrArg List.length g2
    simp only [keyList, List.length_map, nats_length] at l1 l2
    exact (spec_ok _).2 ⟨_, rfl, by omega, by omega, by rw [g1, g2, List.zip_map']⟩
theorem spots_spec (W : Words64) {len} (h : Facts b len) {p c x} (hc : carrier b.P p = some c) (hx : IsCarrier x c) (i : Usize) (hi : Padded b.P p i.val)
    (s : Slice U32) (hs : s.val.length < 2 ^ 40) : answer.spots b.P x i s ⦃ r =>
      List.Forall₂ IsSpot r.val ((nats s.val).map (siteOf b.P b.rid b.views p c i.val)) ⦄ := by
  have M := umax W
  unfold answer.spots answer.spots_loop
  refine Batch.Proof.list_loop s.val _ (fun l (r : alloc.vec.Vec asks.Spot) =>
    List.Forall₂ IsSpot r.val ((nats l).map (siteOf b.P b.rid b.views p c i.val))) _ _ _ (by simp) .nil ?_ ?_
  · rintro k it it' r hk e g -
    have : r.val.length ≤ s.val.length := by have := g.length_eq; simp at this; omega
    simp only [answer.spots_loop.body, e, bind_tc_ok]
    step as ⟨B, eB⟩
    refine spec_bind (spot_of W h hc hx i B hi) fun t et => ?_
    step as ⟨r', er⟩
    exact ⟨_, rfl, by rw [er, nats_append, List.map_append, ← eB]; exact List.rel_append g (.cons et .nil)⟩
  · rintro it it' r e g
    simp only [answer.spots_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩
theorem vec_range {α : Type} (l : alloc.vec.Vec α) (a z : Usize) (h : a.val ≤ z.val) (hz : z.val ≤ l.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice α) l ⟨a, z⟩ ⦃ s => s.val = range' l.val a.val z.val ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨a, z⟩ l.slice h hz) fun _ e => e.1
theorem zip_range' {α β : Type} (l : List α) (m : List β) (a z : ℕ) : range' (l.zip m) a z = (range' l a z).zip (range' m a z) := by
  simp only [range', List.zip, List.drop_zipWith, List.take_zipWith]
/-- The values of all keys, four at a time. -/
theorem values_loop (W : Words64) {len} (h : Facts b len) {p c x} (hc : carrier b.P p = some c) (hx : IsCarrier x c) (i : Usize) (hi : Padded b.P p i.val)
    (k : alloc.vec.Vec (Array U8 32#usize)) (s : alloc.vec.Vec U32) (hk : k.val.length = s.val.length) (hs : s.val.length ≤ 2 ^ 32) (L : firm.pads.Label)
    (hL : L.«class» = classAt (step b.P p).ring ∧ L.round = (step b.P p).round ∧ bytes L.view.val = b.views ((step b.P p).round.val - 1))
    (n : Usize) (hn : n.val = upto s.val.length 4) (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 50) :
    answer.Own.pads_loop0 ⟨0#usize, n⟩ b.P i x.1 x.2.1 x.2.2 out k s L ⦃ r => bytes r.val = bytes out.val ++
      ((nats s.val).zip (keyList k)).flatMap fun a => spotValue (bytes L.setup.val) a.2 (siteOf b.P b.rid b.views p c i.val a.1) ⦄ := by
  have M := umax W
  have four : lanes.LANES.val = 4 := by simp [lanes.LANES]
  have bd := fun B => h.sites p i.val B hi c hc
  have kind : ∀ B, (siteOf b.P b.rid b.views p c i.val B).kind = L.«class» := fun _ =>
    (congrArg classAt (carrier_facts h hi.1 hc).2.2.1).trans hL.1.symm
  have room := le_mul_upto s.val.length (show 0 < 4 by omega)
  have room' := mul_upto_lt s.val.length (show 0 < 4 by omega)
  unfold answer.Own.pads_loop0
  refine index_loop _ (fun j (r : alloc.vec.Vec U8) => r.val.length ≤ out.val.length + j * 5888 ∧ bytes r.val = bytes out.val ++
    (range' ((nats s.val).zip (keyList k)) 0 (min s.val.length (4 * j))).flatMap fun a =>
      spotValue (bytes L.setup.val) a.2 (siteOf b.P b.rid b.views p c i.val a.1)) _ _ _ _ (by simp) ⟨by simp, by simp [range'_nil]⟩ ?_ ?_
  · rintro j it it' r hj e ⟨g1, g2⟩
    simp only [answer.Own.pads_loop0.body, e, bind_tc_ok]
    step as ⟨f, ef⟩
    step as ⟨t, et⟩
    rw [four] at ef et
    refine spec_bind (Pₘ := fun z => z.val = min s.val.length (4 * (j.val + 1))) ?_ fun z ez => ?_
    · split
      · simp only [spec_ok]; scalar_tac
      · step; scalar_tac
    have q1 : f.val ≤ z.val := by omega
    refine spec_bind (vec_range s f z q1 (by omega)) fun s1 e1 => ?_
    have l1 : s1.val.length ≤ 4 := by rw [e1, range'_length _ (by omega)]; omega
    refine spec_bind (spots_spec W h hc hx i hi s1 (by omega)) fun sp es => ?_
    refine spec_bind (vec_range k f z q1 (by omega)) fun k1 e2 => ?_
    refine spec_bind (vec_range s f z q1 (by omega)) fun s2 e3 => ?_
    refine spec_bind (values_spec W L k1 s2 sp.deref _ r (by rw [deref_val]; exact es) (by simp [e1, e2, range', hk])
      (by rw [e3, ← e1, List.map_map]; exact (List.map_id _).symm) (by simp [cap_eq]; omega) (by omega) (kind 0 ▸ (bd 0).1) fun t m => ?_) fun r' er => ?_
    · obtain ⟨B, -, rfl⟩ := List.mem_map.1 m
      exact ⟨bd B, kind B, by rw [hL.2.1]; rfl, hL.2.2.symm⟩
    have new : (k1.val.zip ((nats s1.val).map (siteOf b.P b.rid b.views p c i.val))).flatMap (fun a => spotValue (bytes L.setup.val) (bytes a.1.val) a.2) =
        (range' ((nats s.val).zip (keyList k)) f.val z.val).flatMap fun a => spotValue (bytes L.setup.val) a.2 (siteOf b.P b.rid b.views p c i.val a.1) := by
      rw [zip_range', ← List.zip_swap, List.flatMap_map, e1, e2]
      simp only [range', keyList, nats, ← List.map_drop, ← List.map_take, List.map_map, List.zip_map_left, List.zip_map_right, List.flatMap_map]
      rfl
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · have := List.sum_le_card_nsmul ((k1.val.zip ((nats s1.val).map (siteOf b.P b.rid b.views p c i.val))).map fun a =>
        (spotValue (bytes L.setup.val) (bytes a.1.val) a.2).length) 1472 fun y m => by
          obtain ⟨⟨x, y⟩, m', rfl⟩ := List.mem_map.1 m
          obtain ⟨B, -, e⟩ := List.mem_map.1 (List.of_mem_zip m').2
          rw [spotValue_length, ← e]; exact (bd B).inside.2
      rw [← bytes_length, er, List.length_append, bytes_length, List.length_flatMap]
      simp only [List.length_map, List.length_zip, nats_length, smul_eq_mul] at this
      omega
    · rw [er, g2, new, List.append_assoc, ← List.flatMap_append, show min s.val.length (4 * j.val) = f.val by omega, ← ez,
        ← range'_append _ (Nat.zero_le _) q1]
  · rintro it it' r e ⟨-, g⟩
    simp only [answer.Own.pads_loop0.body, e, bind_tc_ok]
    rw [min_eq_left (by omega), show s.val.length = ((nats s.val).zip (keyList k)).length by simp [keyList, hk], range'_all] at g
    exact (spec_ok _).2 ⟨_, rfl, g⟩

end Refine.SeedEngineFirm.Dispute
