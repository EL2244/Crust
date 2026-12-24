import Refine.SeedEngine.Statement.SlotsHanded
import Refine.SeedEngine.Proof.Honest.WideBase
import Refine.SeedEngine.Proof.Run.Blinded
/-! # A target in checks that fold on slots -/
noncomputable section
namespace Refine.SeedEngine.Batch.Slots.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {r : run.Run} {ring : Ring} {f : Folds}

theorem deref' {T : Type} (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
/-- A loop that adds w times lane i of b to lane i of a. -/
theorem lanes {T R : Type} [CommRing R] (el : T → R) (good : T → Prop) (a : alloc.vec.Vec T) (b : List T) (w : R)
    (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T))) (hb : b.length = a.val.length)
    (hs : ∀ (i : Usize) it it' (s : alloc.vec.Vec T) (h : i.val < s.val.length) (h' : i.val < b.length), nextOf it = ok (some i, it') → good s.val[i.val] →
      body (it, s) ⦃ o => ∃ y, o = .cont (it', s.set i y) ∧ good y ∧ el y = el s.val[i.val] + w * el b[i.val] ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → body (it, s) = ok (.done s)) (ha : ∀ u ∈ a.val, good u) :
    loop body (⟨0#usize, a.len⟩, a) ⦃ s => s.val.length = a.val.length ∧ (∀ u ∈ s.val, good u) ∧
      s.val.map el = List.zipWith (· + ·) (a.val.map el) ((b.map el).map (w * ·)) ⦄ := by
  refine index_loop _ (fun k (s : alloc.vec.Vec T) => s.val.length = a.val.length ∧ (∀ u ∈ s.val, good u) ∧
    ∀ i (h : i < s.val.length) (h1 : i < a.val.length) (h2 : i < b.length), el s.val[i] = el a.val[i] + if i < k then w * el b[i] else 0)
    _ _ _ _ (by simp) ⟨rfl, ha, by simp⟩ ?_ ?_
  · rintro i it it' s hi e ⟨l, g, v⟩
    have hi : i.val < a.val.length := by simpa using hi
    refine spec_mono (hs i it it' s (by omega) (by omega) e (g _ (List.getElem_mem _))) ?_
    rintro _ ⟨y, rfl, gy, ey⟩
    refine ⟨_, rfl, by simp [l], fun u hu => ?_, fun j h h1 h2 => ?_⟩
    · rcases List.mem_or_eq_of_mem_set (by simpa using hu) with c | rfl
      exacts [g u c, gy]
    · simp only [alloc.vec.Vec.set_val_eq, List.getElem_set]
      split <;> rename_i c
      · subst c
        rw [ey, v _ (by omega) hi h2, if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _), add_zero]
      · rw [v j (by omega) h1 h2]
        exact congrArg _ (if_congr (by omega) rfl rfl)
  · rintro it it' s e ⟨l, g, v⟩
    rw [hd it it' s e]
    refine (spec_ok _).2 ⟨_, rfl, l, g, List.ext_getElem (by simp [l, hb]) fun i h1 h2 => ?_⟩
    simp only [List.length_map] at h1
    simp only [List.getElem_map, List.getElem_zipWith]
    rw [v i h1 (by omega) (by omega), if_pos (by simpa [← l] using h1)]

theorem zeros_spec (h : SlotRing ring) (P : Plan) (c : Usize) : run.spread.Run.zeros ring c ⦃ Holds P ring c.val (.zero ring c.val) ⦄ := by
  rcases h with rfl | rfl | ⟨n, rfl, n1, n2⟩ <;> unfold run.spread.Run.zeros
  · exact spec_bind (fromElem_spec _ _ rfl c) fun v hv => (spec_ok _).2 ⟨⟨rfl, by simp [hv], by simp [hv, elsK]⟩, nofun⟩
  · refine spec_bind (fromElem_spec _ _ rfl c) fun v hv => (spec_ok _).2 ⟨⟨rfl, by simp [hv], fun a ha => ?_, by simp [hv, elsF, isF_zero.2]⟩, nofun⟩
    rw [hv] at ha
    exact List.eq_of_mem_replicate ha ▸ isF_zero.1
  · refine spec_bind (fromElem_spec _ _ rfl c) fun v hv => (spec_ok _).2
      ⟨⟨⟨n, rfl, rfl, n1, n2⟩, by simp [hv], fun a ha => ?_, by simp [hv, (Polys.lam_zero n.val).2]⟩, nofun⟩
    rw [hv] at ha
    exact List.eq_of_mem_replicate ha ▸ (Polys.lam_zero n.val).1

/-- The weight at slot 0 is a unit of the Galois ring. -/
theorem unit_first {t : keys.Terms} (h : Valid t) (n : ℕ) {U j : ℕ} (hU : U < 2 ^ t.n.val) (hj : j < t.n.val) :
    IsUnit (weight (pointG (degreeOf t) n) (inG _ n 0) U j) := by
  have hm := (degree_of h).1
  have hd := (degree_of h).2
  have sl : 1 ≤ t.slots.val := (Words.Rings.valid_bounds h).2.1
  refine IsUnit.prod_iff.2 fun l hl => ?_
  obtain ⟨ne, hl⟩ := Finset.mem_erase.1 hl
  have := Finset.mem_range.1 (members_subset hU hl)
  exact (unit_inG hm (by omega) (by omega) (by omega)).mul (isUnit_ringInverse.2 (unit_inG hm (by omega) (by omega) (by omega)))

theorem add_spec (S : Sited r ring) {c sum x a b} (panel : U32) (s : Usize) (div : Bool) (hU : panel.val < 2 ^ r.plan.terms.n.val)
    (hs : s.val < r.plan.terms.slots.val) (A : Holds r.plan ring c a sum) (B : Holds r.plan ring c b x) :
    run.spread.Run.add_at r sum x (panel, s) div ring ⦃ Holds r.plan ring c
      (a.add (b.scale ((if div then ratio else weightsAt) r.plan.terms panel.val r.me.val s.val))) ⦄ := by
  have V := S.terms
  have bd := Words.Rings.valid_bounds V
  have fit := points_fit V
  have me := S.me
  have hm := (degree_of V).1
  unfold run.spread.Run.add_at
  dsimp only
  rcases S.kind with rfl | rfl | ⟨n, rfl, n1, n2⟩
  · obtain ⟨u, rfl, rfl, lu⟩ := A.1.k A.2
    obtain ⟨v, rfl, rfl, lv⟩ := B.1.k B.2
    refine spec_bind (slot_spec _ s V hs) fun p hp => ?_
    refine spec_bind (lagrange_atE_spec _ r.small panel r.me p S.small hp fit hU me (by omega)) fun w hw => ?_
    refine spec_bind (Pₘ := fun y => IsE (deg r.plan) y ((if div then ratio else weightsAt) r.plan.terms panel.val r.me.val s.val).k) ?_ fun y hy => ?_
    · cases div
      · exact (spec_ok _).2 hw
      · refine spec_bind (lagrangeE_spec _ r.small panel r.me S.small fit hU me (by omega)) fun z hz => ?_
        exact spec_bind (inverseE_spec _ z S.small hz) fun z' hz' => mulE_spec _ w z' S.small hw hz'
    refine spec_bind (lanes elK (fun _ => True) u v.val _ _ (lv.trans lu.symm) (fun i it it' t h h' e _ => ?_) (fun it it' t e => ?_) fun _ _ => trivial)
      fun z ⟨z1, _, z3⟩ => (spec_ok _).2 ⟨⟨rfl, z1.trans lu, z3⟩, nofun⟩
    · simp only [run.spread.Run.add_at_loop0.body, e, bind_tc_ok, store.Data.k]
      step as ⟨k1, h1⟩
      refine spec_bind (Slice.index_usize_spec v.deref i (by simpa [deref'])) fun k2 h2 => ?_
      have e2 : k2 = v.val[i.val] := by simpa [deref'] using h2
      refine spec_bind (embedK_spec _ y S.small hy) fun k3 h3 => ?_
      refine spec_bind (timesK_spec k2 k3) fun k4 h4 => spec_bind (plusK_spec k1 k4) fun k5 h5 => ?_
      step as ⟨_, back, _, eb⟩
      exact ⟨k5, by rw [eb], by rw [h5, h4, h3, h1, e2, mul_comm]⟩
    · simp [run.spread.Run.add_at_loop0.body, e]
  · obtain ⟨u, rfl, rfl, lu, ru⟩ := A.1.f A.2
    obtain ⟨v, rfl, rfl, lv, rv⟩ := B.1.f B.2
    refine spec_bind (slot_spec _ s V hs) fun p _ => ?_
    refine spec_bind (lagrange_atQ_spec panel r.me s (by omega) (by omega)) fun w hw => ?_
    refine spec_bind (Pₘ := fun y => IsQ y ((if div then ratio else weightsAt) r.plan.terms panel.val r.me.val s.val).q) ?_ fun y hy => ?_
    · cases div
      · exact (spec_ok _).2 hw
      · refine spec_bind (lagrange_atQ_spec panel r.me 0#usize (by omega) (by simp)) fun z hz => ?_
        refine spec_bind (inverseQ_spec z hz.1) fun z' hz' => ?_
        rw [hz.2] at hz'
        exact mulQ_spec w z' hw hz'
    refine spec_bind (lanes elF (fun a => Red a.val) u v.val _ _ (lv.trans lu.symm) (fun i it it' t h h' e g => ?_) (fun it it' t e => ?_) ru)
      fun z ⟨z1, z2, z3⟩ => (spec_ok _).2 ⟨⟨rfl, z1.trans lu, z2, z3⟩, nofun⟩
    · simp only [run.spread.Run.add_at_loop1.body, e, bind_tc_ok, store.Data.f]
      step as ⟨k1, h1⟩
      refine spec_bind (Slice.index_usize_spec v.deref i (by simpa [deref'])) fun k2 h2 => ?_
      have e2 : k2 = v.val[i.val] := by simpa [deref'] using h2
      refine spec_bind (scaleF_spec k2 y (e2 ▸ rv _ (List.getElem_mem _)) hy.1) fun k4 h4 => ?_
      refine spec_bind (plusF_spec k1 k4 (h1 ▸ g) h4.1) fun k5 h5 => ?_
      step as ⟨_, back, _, eb⟩
      exact ⟨k5, by rw [eb], h5.1, by rw [h5.2, h4.2, hy.2, h1, e2, mul_comm]⟩
    · simp [run.spread.Run.add_at_loop1.body, e]
  · obtain ⟨u, rfl, rfl, -, lu, ru⟩ := A.1.lam A.2
    obtain ⟨v, rfl, rfl, -, lv, rv⟩ := B.1.lam B.2
    refine spec_bind (Words.Rings.slot_val _ s V hs) fun p hp => ?_
    refine spec_bind (Words.Rings.g_lagrange S.small panel r.me p fit hU (hp ▸ Words.Rings.slotNum_lt V hs) me (by omega)) fun w hw => ?_
    simp only [bind_tc_ok]
    refine spec_bind (Pₘ := fun y => intoL (deg r.plan) n.val (elG _ _ y) =
      ((if div then ratio else weightsAt) r.plan.terms panel.val r.me.val s.val).l n.val) ?_ fun y hy => ?_
    · unfold deg at hw ⊢
      have one : embedL hm n1 (elG _ _ w) = weightZ r.plan.terms n.val panel.val r.me.val s.val := by
        rw [hw n.val (by omega), hp]; exact Verdict.weight_slot V n1 hU me _
      cases div
      · exact (spec_ok _).2 (by rw [← embedL_eq hm n1]; exact one)
      · refine spec_bind (Words.Rings.g_lagrange S.small panel r.me 0#u8 fit hU (by simp) me (by omega)) fun z hz => ?_
        refine spec_bind (Words.Rings.g_inverse S.small hz) fun z' hz' => spec_mono (Words.Rings.g_mul S.small hw hz') fun y hy => ?_
        have zero := Verdict.weight_slot V n1 hU me 0
        have unit := unit_first V n.val hU me
        rw [show Words.Rings.slotNum r.plan.terms 0 = 0 from rfl] at zero
        unfold deg at hy
        rw [hw n.val (by omega)] at one
        rw [← embedL_eq hm n1, hy n.val (by omega), map_mul, one]
        show _ = _ * Ring.inverse (weightZ r.plan.terms n.val panel.val r.me.val 0)
        rw [← zero]
        exact congrArg _ (inverse_eq (by rw [← map_mul]; erw [Ring.mul_inverse_cancel _ unit, map_one])).symm
    refine spec_bind (Polys.lam_embed hm _ y n n1 (by omega) (by rw [deref']; exact S.powers n rfl)) fun y' hy' => ?_
    have ey := hy'.2.trans hy
    refine spec_bind (lanes (elL n.val) (fun a => Under n.val a.val) u v.val (elL n.val y') _ (lv.trans lu.symm) (fun i it it' t h h' e g => ?_) (fun it it' t e => ?_) ru)
      fun z ⟨z1, z2, z3⟩ => (spec_ok _).2 ⟨⟨⟨n, rfl, rfl, n1, n2⟩, z1.trans lu, z2, by rw [z3, map_readAt_self, ey]⟩, nofun⟩
    · simp only [run.spread.Run.add_at_loop2.body, e, bind_tc_ok, store.Data.l]
      step as ⟨k1, h1⟩
      refine spec_bind (Slice.index_usize_spec v.deref i (by simpa [deref'])) fun k2 h2 => ?_
      have e2 : k2 = v.val[i.val] := by simpa [deref'] using h2
      refine spec_bind (Polys.lam_times k2 y' n (by omega)) fun k4 h4 => spec_bind (Polys.lam_plus k1 k4 n (by omega)) fun k5 h5 => ?_
      step as ⟨_, back, _, eb⟩
      exact ⟨k5, by rw [eb], h5.1, by rw [h5.2, h4.2, h1, e2, mul_comm]⟩
    · simp [run.spread.Run.add_at_loop2.body, e]
theorem addsAt_holds : AddsAt := fun r _ S => ⟨zeros_spec S.kind r.plan, fun _ _ _ _ _ panel s div => add_spec S panel s div⟩

theorem alone_at (k : Usize) (h : k.val < f.by_slot.val.length) : f.by_slot.index_usize k ⦃ a => a = alone f k.val ∧ a ∈ f.by_slot.val ⦄ :=
  spec_mono (cell_spec _ _ h) fun a (e : a = f.by_slot.val[k.val]!) => ⟨e, by rw [e]; rw [getElem!_pos f.by_slot.val _ h]; exact List.getElem_mem h⟩
theorem slot_of_spec (h : SlotsOk r.plan f) {a} (ha : a ∈ f.by_slot.val) :
    run.spread.Run.slot_of r a ⦃ s => s = (step r.plan a.opens.val).slot ∧ s.val < r.plan.terms.slots.val ⦄ := by
  unfold run.spread.Run.slot_of
  exact spec_bind (step_at a.opens (h.opens a ha).1) fun s e => (spec_ok _).2 (by rw [e]; exact ⟨rfl, (h.opens a ha).2.2.2.1⟩)
theorem at_bind {T β : Type} {v : alloc.vec.Vec T} {i : Usize} {a : T} (h : v.val[i.val]? = some a) {g : T → Result β} {post}
    (k : g a ⦃ post ⦄) : (do let b ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i; g b) ⦃ post ⦄ := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 h
  exact spec_bind (alloc.vec.Vec.index_usize_spec v i lt) fun b hb => (hb.trans e) ▸ k

theorem over_spec (W : Words64) (S : Sited r f.ring) (h : SlotsOk r.plan f) (i l : Usize) {c G} (hf : r.plan.folds.val[i.val]? = some f)
    (hc : r.claims.val[i.val]? = some c) (hl : l.val < f.levels.val.length) (hG : ∀ k : Usize, k.val < f.by_slot.val.length →
      check.Claim.values_in c k r.plan f r.store l ⦃ Holds r.plan f.ring (2 * Check.blocks f l.val - 2) (G k.val) ⦄) :
    run.spread.Run.over_slots r i l ⦃ Holds r.plan f.ring (2 * Check.blocks f l.val - 2) (overSlots r.plan f r.me.val l.val G) ⦄ := by
  have := umax W
  have := cap_eq
  rw [h.levels.1] at hl
  obtain ⟨b1, b2, -⟩ := h.levels.2 l.val hl
  unfold run.spread.Run.over_slots
  refine at_bind hf ?_
  step as ⟨b, hb⟩
  have eb : b.val = Check.blocks f l.val := by simp [Check.blocks, nats, hl, hb]
  step as ⟨b2, hb2⟩
  step as ⟨b3, hb3⟩
  refine spec_bind (zeros_spec S.kind r.plan b3) fun z hz => ?_
  rw [show b3.val = 2 * Check.blocks f l.val - 2 by omega] at hz
  unfold run.spread.Run.over_slots_loop
  refine index_loop _ (fun k d => Holds r.plan f.ring (2 * Check.blocks f l.val - 2) ((List.range k).foldl (init := .zero f.ring (2 * Check.blocks f l.val - 2))
    fun sum k => sum.add ((G k).scale (ratio r.plan.terms r.plan.parties.wide.val r.me.val (slotOf r.plan f k)))) d) _ _ _ _ (by simp) hz ?_ ?_
  · intro k it it' d hk e I
    have hk : k.val < f.by_slot.val.length := by simpa using hk
    simp only [run.spread.Run.over_slots_loop.body, e, bind_tc_ok]
    refine at_bind hc ?_
    refine spec_bind (hG k hk) fun v hv => spec_bind (alone_at k hk) fun a ha => spec_bind (slot_of_spec h ha.2) fun s hs => ?_
    refine spec_bind (add_spec S _ s true h.panels.2 hs.2 I hv) fun d' hd => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.range_succ, List.foldl_append]
    simpa only [List.foldl_cons, List.foldl_nil, slotOf, ← ha.1, ← hs.1, if_true] using hd
  · intro it it' d e I
    simp only [run.spread.Run.over_slots_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

theorem handsIn_holds : HandsIn := by
  intro W r x i f c G X hf hc S h St le lt hG hX
  have := umax W
  have := cap_eq
  have bd := Words.Rings.valid_bounds S.terms
  have me := S.me
  unfold run.spread.Run.hand_slots handIn
  step as ⟨l, hl⟩
  refine at_bind hf ?_
  rw [← hl]
  generalize hv : (if l.val < f.levels.val.length ∧ r.plan.parties.wide.val.testBit r.me.val then
    update x.handed (nats f.levels.val)[l.val]! (overSlots r.plan f r.me.val l.val G) else x.handed) = v
  refine spec_bind (Pₘ := fun s => Stands r.plan s { x with handed := v }) ?_ fun s Ss => ?_
  · split <;> rename_i d
    swap
    · exact (spec_ok _).2 (by rwa [← hv, if_neg fun g => d (by simpa using g.1)])
    have d : l.val < f.levels.val.length := by simpa using d
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have k := bit_one ha hb
    split <;> rename_i g
    swap
    · exact (spec_ok _).2 (by rwa [← hv, if_neg fun g' => g (UScalar.eq_of_val_eq (by simp [k, g'.2]))])
    have g : r.plan.parties.wide.val.testBit r.me.val = true := by
      cases g' : r.plan.parties.wide.val.testBit r.me.val <;> simp_all
    refine spec_bind (over_spec W S h i l hf hc d fun k => hG l k hl d) fun sum hsum => at_bind hf ?_
    step as ⟨p, hp⟩
    obtain ⟨-, -, g1, g2, g3⟩ := h.levels.2 l.val (h.levels.1 ▸ d)
    have ep : (nats f.levels.val)[l.val]! = p.val := by rw [getElem!_pos _ _ (by simpa using d), hp]; simp [nats]
    rw [ep] at g1 g2 g3
    have lh := St.handed.1
    step as ⟨_, back, _, eb⟩
    rw [← hv, if_pos ⟨d, g⟩, ep, eb]
    exact St.set_handed (by rw [g2, g3]; exact hsum.1) (by simp)
  refine at_bind hf ?_
  refine spec_bind (Pₘ := fun s => Stands r.plan s { x with handed := (List.range f.by_slot.val.length).foldl (fun h k =>
    if Due r.plan f r.me.val r.done.val k then update h (alone f k).opens.val (X k) else h) v }) ?_ fun s' hs => (spec_ok _).2 ⟨rfl, hs⟩
  unfold run.spread.Run.hand_slots_loop
  refine index_loop _ (fun k s => Stands r.plan s { x with handed := (List.range k).foldl (fun h k =>
    if Due r.plan f r.me.val r.done.val k then update h (alone f k).opens.val (X k) else h) v }) _ _ _ _ (by simp) Ss ?_ ?_
  · intro k it it' s hk e I
    have hk : k.val < f.by_slot.val.length := by simpa using hk
    simp only [run.spread.Run.hand_slots_loop.body, e, bind_tc_ok, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine at_bind hf ?_
    refine spec_bind (alone_at k hk) ?_
    rintro _ ⟨rfl, mem⟩
    obtain ⟨o1, o2, o3, -⟩ := h.opens _ mem
    refine spec_bind (round_spec r.plan _ o1) fun a ha => ?_
    step as ⟨b, hb⟩
    split <;> rename_i d
    swap
    · exact (spec_ok _).2 ⟨_, rfl, by rwa [if_neg fun g => d (UScalar.eq_of_val_eq (by rw [ha, hb]; exact g.1))]⟩
    refine spec_bind (step_at _ o1) ?_
    rintro _ rfl
    step as ⟨a1, ha1⟩
    step as ⟨b1, hb1⟩
    have bit := bit_one ha1 hb1
    split <;> rename_i g
    swap
    · exact (spec_ok _).2 ⟨_, rfl, by rwa [if_neg fun g' => g (UScalar.eq_of_val_eq (by simp [bit, show _ = true from g'.2]))]⟩
    have due : Due r.plan f r.me.val r.done.val k.val := ⟨by rw [← ha, d, hb], by
      unfold Sends; cases g' : (step r.plan (alone f k.val).opens.val).senders.val.testBit r.me.val <;> simp_all⟩
    refine at_bind hc ?_
    refine spec_bind (hX k hk due) fun y hy => ?_
    have lh := I.handed.1
    step as ⟨_, back, _, eb⟩
    refine ⟨_, rfl, ?_⟩
    rw [if_pos due, eb]
    exact I.set_handed (by rw [o2, o3]; exact hy.1) (by simp)
  · intro it it' s e I
    simp only [run.spread.Run.hand_slots_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

theorem both_spec {T R : Type} [CommRing R] (el : T → R) (good : T → Prop) (times plus : T → T → Result T)
    (ht : ∀ a b, good a → good b → times a b ⦃ z => good z ∧ el z = el a * el b ⦄)
    (hp : ∀ a b, good a → good b → plus a b ⦃ z => good z ∧ el z = el a + el b ⦄) (wrap : alloc.vec.Vec T → store.Data)
    (t own all : alloc.vec.Vec T) (k rank : Usize) (hk : 2 * k.val + 1 < t.val.length) (h1 : rank.val < own.val.length)
    (h2 : rank.val < all.val.length) (g0 : ∀ a ∈ t.val, good a) (g1 : ∀ a ∈ own.val, good a) (g2 : ∀ a ∈ all.val, good a) :
    (do let i ← 2#usize * k
        let u ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) t.deref { start := i }
        let a ← Slice.index_usize own.deref rank
        let b ← Slice.index_usize u 0#usize
        let c ← times a b
        let a' ← Slice.index_usize all.deref rank
        let b' ← Slice.index_usize u 1#usize
        let c' ← times a' b'
        let z ← plus c c'
        let y ← lift (Std.Array.to_slice (Array.make 1#usize [z] : Array T 1#usize))
        ok (wrap (alloc.slice.Slice.into_vec y))) ⦃ d => ∃ u z, d = wrap u ∧ u.val = [z] ∧ good z ∧
      el z = (own.val.map el).getD rank.val 0 * (t.val.map el).getD (2 * k.val) 0 + (all.val.map el).getD rank.val 0 * (t.val.map el).getD (2 * k.val + 1) 0 ⦄ := by
  have := t.property
  have lt : t.deref.val.length = t.val.length := by rw [deref']
  step as ⟨i, hi⟩
  step as ⟨u, hu, lu⟩
  rw [deref'] at hu
  have lu : u.val.length = t.val.length - i.val := by rw [hu, List.length_drop]
  refine spec_bind (Slice.index_usize_spec own.deref rank (by simpa [deref'])) fun a ha => ?_
  refine spec_bind (Slice.index_usize_spec u 0#usize (by simp; omega)) fun b hb => ?_
  have ea : a = own.val[rank.val] := by simpa [deref'] using ha
  have eb : b = t.val[2 * k.val] := by simp [hb, hu, hi]
  refine spec_bind (ht a b (ea ▸ g1 _ (List.getElem_mem _)) (eb ▸ g0 _ (List.getElem_mem _))) fun c hc => ?_
  refine spec_bind (Slice.index_usize_spec all.deref rank (by simpa [deref'])) fun a' ha' => ?_
  refine spec_bind (Slice.index_usize_spec u 1#usize (by simp; omega)) fun b' hb' => ?_
  have ea' : a' = all.val[rank.val] := by simpa [deref'] using ha'
  have eb' : b' = t.val[2 * k.val + 1] := by simp [hb', hu, hi]
  refine spec_bind (ht a' b' (ea' ▸ g2 _ (List.getElem_mem _)) (eb' ▸ g0 _ (List.getElem_mem _))) fun c' hc' => ?_
  refine spec_bind (hp c c' hc.1 hc'.1) fun z hz => ?_
  simp only [lift, bind_tc_ok]
  refine (spec_ok _).2 ⟨_, z, rfl, by simp [alloc.slice.Slice.into_vec, Array.make], hz.1, ?_⟩
  rw [hz.2, hc.2, hc'.2, ea, eb, ea', eb']
  simp [h1, h2, hk, show 2 * k.val < t.val.length by omega]

/-- The sum over the first m claims. -/
def upTo (P : Plan) (f : Folds) (j : ℕ) (x : ℕ → Vec) (t : Vec) (rank m : ℕ) : Vec :=
  let sum {R : Type} [CommRing R] (read : Vec → List R) (weight : Weights → R) : List R :=
    [∑ k ∈ Finset.range m, weight (weightsAt P.terms (preparers P) j (slotOf P f k)) *
      ((read (x (alone f k).blinds.val)).getD rank 0 * (read t).getD (2 * k) 0 +
        (read (x (alone f k).common.val)).getD rank 0 * (read t).getD (2 * k + 1) 0)]
  match f.ring with
  | .K => .k (sum Vec.ks (·.k))
  | .L n => .two n.val (sum (Vec.ls n.val) (·.l n.val))
  | _ => .f (sum Vec.fs fun w => inF w.q)

theorem sum_spec (S : Sited r f.ring) (h : SlotsOk r.plan f) {x t d z} (rank : Usize) (St : Stands r.plan r.store x)
    (there : ∀ a ∈ f.by_slot.val, (x.points a.blinds.val).There ∧ (x.points a.common.val).There)
    (T : Holds r.plan f.ring (2 * f.by_slot.val.length) t d) (hr : rank.val < (allTargets r.plan).length)
    (hz : Holds r.plan f.ring 1 (.zero f.ring 1) z) : run.spread.Run.blinded_slots_loop ⟨0#usize, f.by_slot.len⟩ r f.ring f.by_slot d rank z ⦃
      Holds r.plan f.ring 1 (blinded r.plan f r.me.val x.points t rank.val) ⦄ := by
  unfold run.spread.Run.blinded_slots_loop
  refine index_loop _ (fun m s => Holds r.plan f.ring 1 (upTo r.plan f r.me.val x.points t rank.val m) s) _ _ _ _ (by simp) ?_ ?_ ?_
  · rcases S.kind with e | e | ⟨n, e, -⟩ <;> simpa [upTo, e, Vec.zero] using hz
  · intro k it it' s hk e I
    have hk : k.val < f.by_slot.val.length := by simpa using hk
    simp only [run.spread.Run.blinded_slots_loop.body, e, bind_tc_ok]
    refine spec_bind (alone_at k hk) ?_
    rintro _ ⟨rfl, mem⟩
    obtain ⟨⟨b1, b2, b3⟩, c1, c2, c3⟩ := h.blinds _ mem
    refine spec_bind (point_is St _ b1) fun own ho => spec_bind (point_is St _ c1) fun all ha => ?_
    rw [b2, b3] at ho
    rw [c2, c3] at ha
    obtain ⟨t1, t2⟩ := there _ mem
    refine spec_bind (Pₘ := fun y => ∃ v, Holds r.plan f.ring 1 v y ∧ (upTo r.plan f r.me.val x.points t rank.val k.val).add
      (v.scale (weightsAt r.plan.terms (preparers r.plan) r.me.val (slotOf r.plan f k.val))) = upTo r.plan f r.me.val x.points t rank.val (k.val + 1)) ?_ ?_
    · have T1 := T.1
      rcases S.kind with c | c | ⟨n, c, n1, n2⟩ <;> rw [c] at ho ha T1 <;> simp only [upTo, c, Holds]
      · obtain ⟨o, rfl, eo, lo⟩ := ho.k t1
        obtain ⟨a, rfl, ea, la⟩ := ha.k t2
        obtain ⟨u, rfl, rfl, lu⟩ := T1.k T.2
        simp only [store.Data.k, bind_tc_ok]
        refine spec_mono (both_spec elK (fun _ => True) _ _ (fun a b _ _ => spec_mono (timesK_spec a b) fun _ h => ⟨trivial, h⟩)
          (fun a b _ _ => spec_mono (plusK_spec a b) fun _ h => ⟨trivial, h⟩) .K u o a k rank (by omega) (by omega) (by omega)
          (fun _ _ => trivial) (fun _ _ => trivial) fun _ _ => trivial) ?_
        rintro _ ⟨v, y, rfl, ev, -, ey⟩
        refine ⟨.k [elK y], ⟨⟨rfl, by simp [ev], by simp [ev, elsK]⟩, nofun⟩, ?_⟩
        simp only [Vec.add, Vec.scale, List.map_singleton, List.zipWith_cons_cons, List.zipWith_nil_left, Finset.sum_range_succ, ey, eo, ea, Vec.ks, elsK]
      · obtain ⟨o, rfl, eo, lo, ro⟩ := ho.f t1
        obtain ⟨a, rfl, ea, la, ra⟩ := ha.f t2
        obtain ⟨u, rfl, rfl, lu, ru⟩ := T1.f T.2
        simp only [store.Data.f, bind_tc_ok]
        refine spec_mono (both_spec elF (fun a => Red a.val) _ _ timesF_spec plusF_spec .F u o a k rank (by omega) (by omega) (by omega) ru ro ra) ?_
        rintro _ ⟨v, y, rfl, ev, gy, ey⟩
        refine ⟨.f [elF y], ⟨⟨rfl, by simp [ev], by simpa [ev, RedF] using gy, by simp [ev, elsF]⟩, nofun⟩, ?_⟩
        simp only [Vec.add, Vec.scale, List.map_singleton, List.zipWith_cons_cons, List.zipWith_nil_left, Finset.sum_range_succ, ey, eo, ea, Vec.fs, elsF]
      · obtain ⟨o, rfl, eo, -, lo, ro⟩ := ho.lam t1
        obtain ⟨a, rfl, ea, -, la, ra⟩ := ha.lam t2
        obtain ⟨u, rfl, rfl, -, lu, ru⟩ := T1.lam T.2
        simp only [store.Data.l, bind_tc_ok]
        refine spec_mono (both_spec (elL n.val) (fun a => Under n.val a.val) (lam.Lam.times · · n) (lam.Lam.plus · · n)
          (fun a b _ _ => Polys.lam_times a b n (by omega)) (fun a b _ _ => Polys.lam_plus a b n (by omega)) .L u o a k rank (by omega) (by omega)
          (by omega) ru ro ra) ?_
        rintro _ ⟨v, y, rfl, ev, gy, ey⟩
        refine ⟨.two n.val [elL n.val y], ⟨⟨⟨n, rfl, rfl, n1, n2⟩, by simp [ev], by simpa [ev] using gy, by simp [ev]⟩, nofun⟩, ?_⟩
        simp only [Vec.add, Vec.scale, List.map_singleton, List.zipWith_cons_cons, List.zipWith_nil_left, Finset.sum_range_succ, ey, eo, ea,
          Vec.ls_two, readAt_self]
    rintro y ⟨v, hv, ev⟩
    refine spec_bind (slot_of_spec h mem) fun s' hs => ?_
    refine spec_bind (add_spec S _ s' false h.panels.1 hs.2 I hv) fun d' hd => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [← ev]
    simpa only [slotOf, ← hs.1, Bool.false_eq_true, if_false, preparers] using hd
  · intro it it' s e I
    simp only [run.spread.Run.blinded_slots_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

theorem blinds_holds : Blinds := by
  intro W r f S h
  have um := umax W
  refine ⟨fun i c d hf hc hl e => ?_, fun x t d rank w St there T hr => ?_⟩
  · have key : run.Run.weighed r i ⦃ y => y = d ⦄ := by
      unfold run.Run.weighed
      refine spec_bind (Pₘ := fun y => y = d) ?_ ?_
      · unfold run.Run.tested
        refine at_bind hf ?_
        refine at_bind hc ?_
        rw [e, hl]
        have z := h.count.2.2.2
        simp only [bind_tc_ok]
        step as ⟨n, hn⟩
        have hn : n.val = 1 := by simpa [z] using hn
        step as ⟨short, hb⟩
        step as ⟨u, _⟩
        step as ⟨v, _⟩
        step as ⟨i4, hi4⟩
        have hi4 : i4.val = if short then 1 else 0 := by cases short <;> simp_all
        have : i4.val < 2 := by split at hi4 <;> omega
        step as ⟨w, _⟩
        step as ⟨b, hh⟩
        subst hh
        step as ⟨o, ho⟩
        have ho : o.val = 1 := by simpa using ho
        step as ⟨m, hm⟩
      · rintro _ rfl
        refine at_bind hf ?_
        simp [alloc.vec.Vec.is_empty, h.count.2.2.2]
    obtain ⟨_, e', rfl⟩ := spec_imp_exists key
    exact e'
  · have : rank.val < 32 := hr.trans_le ((List.length_filter_le ..).trans (by simp))
    have := h.count.2.2.1
    unfold run.Run.blinded
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    rw [if_neg (by simpa [hb] using h.count.1)]
    unfold run.spread.Run.blinded_slots
    refine spec_bind (zeros_spec S.kind r.plan 1#usize) fun z hz => spec_bind (sum_spec S h rank St there T hr hz) fun s hs => ?_
    generalize blinded r.plan f r.me.val x.points t rank.val = y at hs
    have H := hs.1
    rcases S.kind with c | c | ⟨n, c, n1, n2⟩ <;> rw [c] at H ⊢ <;> dsimp only
    · obtain ⟨u, rfl, rfl, lu⟩ := H.k hs.2
      obtain ⟨q, eq⟩ := List.length_eq_one_iff.1 lu
      simp only [store.Data.k, bind_tc_ok]
      refine spec_bind (Slice.index_usize_spec u.deref 0#usize (by simp [lu])) fun p hp => ?_
      have ep : p = q := by simpa [deref', eq] using hp
      step with encodeK_spec p (.with_capacity U8 32#usize) (by simp [um]) as ⟨o, ho⟩
      exact Terms.isPart_k (by simp [elsK, lu]) (by simp [ho, elsK, eq, ep])
    · obtain ⟨u, rfl, rfl, lu, ru⟩ := H.f hs.2
      obtain ⟨q, eq⟩ := List.length_eq_one_iff.1 lu
      simp only [store.Data.f, bind_tc_ok, lift]
      refine spec_bind (Slice.index_usize_spec u.deref 0#usize (by simp [lu])) fun p hp => ?_
      have ep : p = q := by simpa [deref', eq] using hp
      step with toVec_spec core.clone.CloneU32 (fun _ => rfl) as ⟨o, ho⟩
      exact Terms.isPart_f lu ru (by simp [ho, eq, ep])
    · obtain ⟨u, rfl, rfl, -, lu, ru⟩ := H.lam hs.2
      obtain ⟨q, eq⟩ := List.length_eq_one_iff.1 lu
      simp only [store.Data.l, bind_tc_ok, lift]
      refine spec_bind (Slice.index_usize_spec u.deref 0#usize (by simp [lu])) fun p hp => ?_
      have ep : p = q := by simpa [deref', eq] using hp
      step with toVec_spec core.clone.CloneU64 (fun _ => rfl) as ⟨o, ho⟩
      refine Terms.isPart_l (by simp [lu]) n1 n2 ?_
      rw [eq, List.map_singleton, List.flatMap_singleton, Words.Rings.coords_elL n1 ⟨ru q (by simp [eq]), rfl⟩, ho, ep]; simp

theorem onClaims_of (C : Check.Slots.Spread) : OnClaims := by
  intro W r x i f c all P l hf hc S h ok St le lt H
  obtain ⟨-, -, law⟩ := C W
  obtain ⟨-, mid, fin⟩ := law P f ok r.store x St
  have la : all.length = f.by_slot.val.length := H.choose_spec.2.2.1
  refine ⟨fun G => handsIn_holds W r x i f c _ _ hf hc S h St le lt (fun l' k e hl hk => ?_) fun k hk due => ?_, fun last nl rank w hr T => ?_⟩
  · rw [h.levels.1] at hl
    rw [show l = l'.val from e.symm] at G H ⊢
    rw [min_eq_left hl.le] at H
    have ek : all[k.val]? = some all[k.val] := List.getElem?_eq_getElem (by omega)
    refine spec_mono ((mid l' c all hl H G).2.1 k _ ek) fun d hd => ?_
    rw [ek]
    exact ⟨hd, by cases all[k.val] <;> exact nofun⟩
  · have := (h.opens (alone f k.val) (by rw [alone, getElem!_pos f.by_slot.val _ hk]; exact List.getElem_mem hk)).2.2.2.2
    have e := due.1
    rw [min_eq_right (show f.blocks.val.length ≤ r.done.val - r.plan.weighed.val by change r.plan.weighed.val + _ < (step r.plan _).round.val at this; change r.plan.weighed.val ≤ _ at le; omega)] at H
    have ek : all[k.val]? = some all[k.val] := List.getElem?_eq_getElem (by omega)
    refine spec_mono ((fin c all H).2.1 k _ ek) fun d hd => ?_
    rw [ek]
    exact ⟨hd, by cases all[k.val] <;> exact nofun⟩
  · rw [min_eq_right last] at H
    obtain ⟨d, e, hd⟩ := spec_imp_exists ((fin c all H).2.2 fun a ha => (T a ha).1)
    rw [(blinds_holds W r f S h).1 i c d hf hc nl e, bind_tc_ok]
    refine (blinds_holds W r f S h).2 x _ d rank w St (fun a ha => (T a ha).2) ⟨hd, ?_⟩ hr
    unfold Check.Slots.tested
    split <;> exact nofun

theorem unit_weight {R : Type} [CommRing R] {x : ℕ → R} {a : R} {U j n : ℕ} (hU : U < 2 ^ n) (hj : j < n)
    (h1 : ∀ l < n, IsUnit (a - x l)) (h2 : ∀ l < n, j ≠ l → IsUnit (x j - x l)) : IsUnit (weight x a U j) := by
  refine IsUnit.prod_iff.2 fun l hl => ?_
  obtain ⟨ne, hl⟩ := Finset.mem_erase.1 hl
  have := Finset.mem_range.1 (members_subset hU hl)
  exact (h1 l this).mul (isUnit_ringInverse.2 (h2 l this ne.symm))
theorem cancel {R : Type} [CommRing R] {a : R} (h : IsUnit a) (b : R) : a * (b * Ring.inverse a) = b := by
  rw [mul_left_comm, Ring.mul_inverse_cancel _ h, mul_one]
theorem divides_holds : Divides := fun t U j s V hU hj => by
  have z : 0 < t.slots.val := V.2.2.2.2.1
  exact ⟨cancel (unit_weight hU hj (fun l hl => slotE_apart V z hl) fun l hl ne => apartE V hj hl ne) _,
    cancel (unit_weight hU hj (fun l hl => slotQ_apart V z hl) fun l hl ne => apartQ V hj hl ne) _,
    fun n p => cancel (unit_weight hU hj (fun l hl => Wide.slotZ_apart V p z hl) fun l hl ne => Wide.apartZ V p hj hl ne) _⟩

end Refine.SeedEngine.Batch.Slots.Proof
