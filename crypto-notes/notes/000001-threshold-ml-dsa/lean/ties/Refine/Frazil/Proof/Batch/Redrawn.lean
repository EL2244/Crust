import Refine.Frazil.Proof.Batch.Summed
import Refine.Frazil.Proof.Batch.Work
/-! # The nonces that are due under (D) or (A) -/
noncomputable section
namespace Refine.Frazil.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.batch (Lift Nonces Layout)
open seed_engine.run (Run)
open Refine.Frazil.Proof
open Refine.Frazil.Script renaming vec → toVec
variable {p : Profile} {o : Order} {L : Layout} {r : Run}

theorem Like.levered {r r' : Run} (h : Like r r') {x : Nonces × ℕ} {a : ℕ} (hl : ∀ y ∈ ofNonces x.1 a, Drawn' r y) (n i) :
    levered p o r' n x a i = levered p o r n x a i := by
  have top : ((ofNonces x.1 a).mapIdx fun c l => 2 ^ min c 1 * Batch.lifted r' (deg p) n (places a * tries p o x.2) l i) =
      (ofNonces x.1 a).mapIdx fun c l => 2 ^ min c 1 * Batch.lifted r (deg p) n (places a * tries p o x.2) l i :=
    List.ext_getElem (by simp) fun k _ _ => by simp only [List.getElem_mapIdx]; rw [h.lifted (hl _ (List.getElem_mem _))]
  simp only [Batch.levered, addedAt, top, h.publics, h.rest.1, h.rest.2.1, h.binary fun y hy => hl y (List.mem_of_mem_take hy),
    h.binary fun y hy => hl y (List.mem_of_mem_drop hy)]

variable [X : Ext]
theorem form_levered_spec (B : batch.Batch) (me s : Usize) (row : Loose p) (hr : Redraws p) (ho : Admits p o) (hme : me.val < p.n.val) (hm : r.me = me)
    (hB : B.layout = L) (hO : B.order = o) (hL : Laid p o L r.plan) (hT : Took p o L r) (hl : Like r B.run) (hs : s.val < L.nonces.val.length)
    (due : (L.nonces.val[s.val], s.val) ∈ dueNonces L r) (hx : B.x.val.val.length < 2 ^ 31) :
    batch.levers.Batch.form_levered B p me s ⦃ res B' => let x := (L.nonces.val[s.val], s.val)
      if OddAt r x then res = .Err .Test ∧ B' = B else res = .Ok () ∧ Like r B'.run ∧
        B' = { B with run := give B.run (both p o r x), x := ⟨toVec (B.x.val.val ++ [kept p o r x])⟩ } ⦄ := by
  subst hB hO
  have hh := held_facts p B.order
  have big := big
  have dg := row.deg_le
  have a128 := ho.1
  obtain ⟨s1, s2, s3⟩ := slot_facts row (hL.shaped.slots.1 ▸ hs)
  change 0 < tries p B.order s.val at s2
  change tries p B.order s.val ≤ _ at s3
  obtain ⟨gx, -, gm⟩ := hL.nonces _ (zip_mem hs)
  have mem := List.getElem_mem hs
  have drawn {a} (ha : a < 2) x (hx : x ∈ ofNonces B.layout.nonces.val[s.val] a) : Drawn' r x := (hL.lifts x (mem_nonces mem ha hx)).1
  have now : (node r.plan B.layout.nonces.val[s.val].x.val).ready = r.done := by simpa [dueNonces] using (List.mem_filter.1 due).2
  have mt : deg p * tries p B.order s.val ≤ 8 * 128 := Nat.mul_le_mul (by omega) (by omega)
  have part (a : Usize) (ha : a.val < 2) (z : Slice U64) (lz : z.val.length = deg p * (places a.val * tries p B.order s.val))
      (hz : ∀ m n count i, laneG m n count z.val i = 0) : batch.levers.form B.run p (me, s) (B.layout.nonces.val[s.val], a) z ⦃ res out =>
        out.val.length = deg p * (places a.val * tries p B.order s.val) ∧ if OddIn r (ofNonces B.layout.nonces.val[s.val] a.val) then res = .Err .Test else
          res = .Ok () ∧ ∀ n, 1 ≤ n → n ≤ 64 → ∀ i < places a.val * tries p B.order s.val,
            laneG (deg p) n (places a.val * tries p B.order s.val) out.val i = levered p B.order r n (B.layout.nonces.val[s.val], s.val) a.val i ⦄ := by
    have sh := hL.shaped.added _ mem a.val ha
    refine spec_mono (form_spec (o := B.order) B.run row.toTabled me s a _ z hme (hl.rest.2.1.trans hm) s1 ha rfl
      (Nat.mul_pos (by unfold places; split <;> omega) s2) ?_ (fun x hx => hl.holds (drawn ha x hx) (hT.nonces _ due _ ha x hx))
      (hl.publics ▸ (hT.added _ due _ ha).1) (hl.rest.1 ▸ hm ▸ (hT.added _ due _ ha).2) lz) ?_
    · split_ifs at sh with c
      · rw [if_neg fun e => by have := sh.1; rw [e, List.length_nil] at this; omega]; exact sh
      · have := hL.shaped.nonces _ mem c
        rw [if_pos sh.1]
        interval_cases a.val
        exacts [this.1, this.2]
    · rintro ⟨res, out⟩ ⟨lo, h⟩
      refine ⟨lo, ?_⟩
      simp only [hl.odd] at h
      split_ifs at h ⊢
      · exact h
      · exact ⟨h.1, fun n n1 hn i hi => by rw [h.2 n n1 hn i hi, hz, zero_add, hl.levered (drawn ha)]⟩
  unfold batch.levers.Batch.form_levered Run.impl.plan
  simp only [bind_tc_ok, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Std.lift, alloc.vec.Vec.deref_mut, core.mem.take,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default, pulls_shared]
  step with small_on row.toTabled as ⟨sm, hsm⟩
  have em := hsm.2.1
  step as ⟨n, en⟩
  subst en
  step with count_spec B.run.plan _ (by rw [hl.plan]; exact (given_lt gm).1) as ⟨c, hc⟩
  have hc : c.val = 256 * tries p B.order s.val := by rw [hc, hl.plan]; exact (given_lt gm).2
  step as ⟨t, ht⟩
  have ht : t.val = tries p B.order s.val := by omega
  refine spec_bind (Usize.mul_spec (x := sm.m) (y := t) (by rw [em, ht]; omega)) fun runs hrun => ?_
  rw [em, ht] at hrun
  step with places_spec 0#usize (by simp) as ⟨a, ha⟩
  have ha : a.val = 1280 := ha
  step as ⟨la, hla⟩
  step with zeros_spec as ⟨z0, lz0, hz0⟩
  step with places_spec 1#usize (by simp) as ⟨b, hb⟩
  have hb : b.val = 1536 := hb
  step as ⟨lb, hlb⟩
  step with zeros_spec as ⟨z1, lz1, hz1⟩
  step with part 0#usize (by simp) z0.slice (by show z0.val.length = deg p * (1280 * _); rw [lz0, hla, hrun, ha]; ring) hz0 as ⟨r0, y0, ly0, hy0⟩
  by_cases o0 : OddIn r (ofNonces B.layout.nonces.val[s.val] 0)
  · obtain rfl := (if_pos o0).mp hy0
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on, spec_ok]
    exact (if_pos ((odd_append ..).2 (.inl o0))).mpr ⟨rfl, rfl⟩
  obtain ⟨rfl, k0⟩ := (if_neg o0).mp hy0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step with part 1#usize (by simp) z1.slice (by show z1.val.length = deg p * (1536 * _); rw [lz1, hlb, hrun, hb]; ring) hz1 as ⟨r1, y1, ly1, hy1⟩
  by_cases o1 : OddIn r (ofNonces B.layout.nonces.val[s.val] 1)
  · obtain rfl := (if_pos o1).mp hy1
    simp only [bind_tc_ok, passed_on, spec_ok]
    exact (if_pos ((odd_append ..).2 (.inr o1))).mpr ⟨rfl, rfl⟩
  obtain ⟨rfl, k1⟩ := (if_neg o1).mp hy1
  simp only [bind_tc_ok]
  let Holds' (a : ℕ) (v : alloc.vec.Vec U64) := v.val.length = deg p * (places a * tries p B.order s.val) ∧ ∀ n, 1 ≤ n → n ≤ 64 →
    ∀ i < places a * tries p B.order s.val, laneG (deg p) n (places a * tries p B.order s.val) v.val i = nonce p B.order r n (B.layout.nonces.val[s.val], s.val) a i
  refine spec_bind (Pₘ := fun y => y.1 = B.order ∧ Holds' 0 y.2.1.val ∧ Holds' 1 y.2.2.val) ?_ ?_
  · have same (c : ¬ (Pulls p 0 ∧ ¬ B.order.short)) : Holds' 0 ⟨y0⟩ ∧ Holds' 1 ⟨y1⟩ :=
      ⟨⟨ly0, fun n n1 hn i hi => by rw [nonce, if_pos hr, laneOf, if_neg c]; exact k0 n n1 hn i hi⟩,
        ly1, fun n n1 hn i hi => by rw [nonce, if_pos hr, laneOf, if_neg c]; exact k1 n n1 hn i hi⟩
    have within {count} (h64 : count % 64 = 0) : ∀ i < count, count / 64 * (i % 64) + i / 64 < count := fun i hi => by
      have : count / 64 * (i % 64) ≤ count / 64 * 63 := Nat.mul_le_mul_left _ (by omega)
      omega
    split
    · split
      · simp only [bind_tc_ok, Std.uncurry_apply_pair]
        exact (spec_ok _).2 ⟨by rw [← ‹B.order.short = true›], same (by simp [*])⟩
      · have c : Pulls p 0 ∧ ¬ B.order.short := ⟨of_decide_eq_true ‹_›, ‹_›⟩
        have c0 : places 0 * tries p B.order s.val % 64 = 0 := by show 1280 * _ % 64 = 0; omega
        have c1 : places 1 * tries p B.order s.val % 64 = 0 := by show 1536 * _ % 64 = 0; omega
        simp only [bind_assoc_eq]
        refine spec_bind (show rule.GROUPS ⦃ _ => True ⦄ by unfold rule.GROUPS; step*) fun _ _ => ?_
        simp only [holds_eq, bind_tc_ok, if_true, bind_assoc_eq]
        step with by_group_spec (m := deg p) (alloc.vec.Vec.deref ⟨y0⟩) sm.m ⟨em, by omega⟩ (by rw [dval]; exact ly0) c0 as ⟨g0, l0, h0⟩
        step with by_group_spec (m := deg p) (alloc.vec.Vec.deref ⟨y1⟩) sm.m ⟨em, by omega⟩ (by rw [dval]; exact ly1) c1 as ⟨g1, l1, h1⟩
        refine ⟨by rw [← show B.order.short = false by simpa using c.2], ⟨l0, fun n n1 hn i hi => ?_⟩, l1, fun n n1 hn i hi => ?_⟩
        · rw [h0 n i hi, dval, nonce, if_pos hr, laneOf, if_pos c]; exact k0 n n1 hn _ (within c0 i hi)
        · rw [h1 n i hi, dval, nonce, if_pos hr, laneOf, if_pos c]; exact k1 n n1 hn _ (within c1 i hi)
    · exact (spec_ok _).2 ⟨rfl, same (by simp_all)⟩
  rintro ⟨_, ⟨x0⟩, ⟨x1⟩⟩ ⟨rfl, ⟨lx0, e0⟩, lx1, e1⟩
  step with joined_spec (m := deg p) (count := tries p B.order s.val) x0.deref x1.deref runs ⟨hrun, by omega⟩ (by rw [dval]; exact lx0)
    (by rw [dval]; exact lx1) as ⟨w, lw, hw⟩
  step with give_wide_spec B.run _ w (hl.plan ▸ gx) (hl.stage ▸ hT.ready.1) (by rw [hl.done, hl.plan, now])
    (by rw [hl.small, hT.ready.2, lw]) (hl.plan ▸ held_ring hL) (by omega) (by rw [hl.room, hT.room.1]; exact (given_lt gx).1) as ⟨r2, h2⟩
  step as ⟨x', hx'⟩
  rw [if_neg (fun h => ((odd_append ..).1 h).elim o0 o1)]
  have eb : (B.layout.nonces.val[s.val].x, (nats w.val).map (· % 2 ^ heldAt p B.order (ringBits p 0))) = both p B.order r (B.layout.nonces.val[s.val], s.val) := by
    rw [both, planes_of row.degree.1 hh.1 lw fun k hk => ?_]
    rw [hw _ (by omega) k hk]
    simp only [dval]
    have hq : k / 2816 < tries p B.order s.val := by omega
    split
    · exact e0 _ hh.1 (by omega) _ (by show _ < 1280 * _; omega)
    · exact congrArg _ (e1 _ hh.1 (by omega) _ (by show _ < 1536 * _; omega))
  refine ⟨h2 ▸ hl.give gx _, ?_⟩
  rw [h2, eb, toVec_of hx', kept, words_of (v := x0) (planes_full row.degree.1 lx0 (e0 64 (by omega) le_rfl)),
    words_of (v := x1) (planes_full row.degree.1 lx1 (e1 64 (by omega) le_rfl))]

theorem levered_spec (B : batch.Batch) (me : Usize) (row : Loose p) (hr : Redraws p) (ho : Admits p B.order) (hme : me.val < p.n.val) (hm : r.me = me)
    (hL : Laid p B.order B.layout r.plan) (hT : Took p B.order B.layout r) (hl : Like r B.run) (hx : B.x.val.val.length < 2 ^ 30) :
    batch.levers.Batch.levered B p me ⦃ res B' => AfterNonces p B.order r B (dueNonces B.layout r) res B' ⦄ := by
  unfold batch.levers.Batch.levered batch.levers.Batch.levered_loop
  refine index_loop _ (fun k (s : batch.Batch × _) => AfterNonces p B.order r B
    ((B.layout.nonces.val.zipIdx.take k).filter fun x => (node r.plan x.1.x.val).ready = r.done) s.2 s.1) _ _ _ _ (by simp)
    ⟨hl, by simp, by simp⟩ ?_ ?_
  · rintro s it it' ⟨B', res⟩ hs e h
    dsimp only at h
    have hs : s.val < B.layout.nonces.val.length := by simpa using hs
    have eL : B'.layout = B.layout ∧ B'.order = B.order := by rw [h.2.1]; exact ⟨rfl, rfl⟩
    simp only [batch.levers.Batch.levered_loop.body, e, bind_tc_ok, Run.impl.done, Run.impl.plan]
    by_cases odd : ∃ x ∈ (B.layout.nonces.val.zipIdx.take s.val).filter fun x => (node r.plan x.1.x.val).ready = r.done, OddAt r x
    · obtain rfl : res = .Err .Test := (if_pos odd).mp h.2.2
      simp only [core.result.Result.is_ok, bind_tc_ok, Bool.false_eq_true, if_false]
      exact (spec_ok _).2 ⟨_, rfl, h.refused hs odd⟩
    obtain rfl : res = .Ok () := ((if_neg odd).mp h.2.2).1
    simp only [core.result.Result.is_ok, bind_tc_ok, if_true]
    step as ⟨n, en⟩
    have en : n = B.layout.nonces.val[s.val] := by simp only [en, eL.1]
    obtain ⟨gx, -, -⟩ := hL.nonces _ (zip_mem hs)
    step with ready_spec B'.run.plan n.x (by rw [h.1.plan, en]; exact (given_lt gx).1) as ⟨t, ht⟩
    rw [h.1.plan, en] at ht
    rw [h.1.done, ht]
    by_cases due : (node r.plan B.layout.nonces.val[s.val].x.val).ready = r.done
    · rw [if_pos due.symm]
      step with form_levered_spec B' me s row hr ho hme hm eL.1 eL.2 hL hT h.1 hs (List.mem_filter.2 ⟨zip_mem hs, decide_eq_true due⟩)
        (h.short hL ho odd hx) as ⟨res, B2, h2⟩
      exact ⟨_, rfl, h.formed hL ho hs odd hx due h2⟩
    · rw [if_neg (Ne.symm due)]
      exact (spec_ok _).2 ⟨_, rfl, h.later hs due⟩
  · rintro it it' ⟨B', res⟩ e h
    simp only [batch.levers.Batch.levered_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩

end Refine.Frazil.Batch
