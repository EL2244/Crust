import Refine.OutsideTables.Statement.Batch
import Refine.Frazil.Proof.Batch
/-! # The points of nonces and of covered values -/
noncomputable section
namespace Refine.OutsideTables.Proof.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.batch (Lift Nonces Kits Layout)
open outside_tables.key (Share)
open seed_engine.program (Plan Wire Public)
open seed_engine.run (Run)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (Source Loose Admits Sized planes places deg ringBits madeKits inSlot)
open Refine.Frazil.Proof hiding rows_holds numbers_holds orders_holds
open Refine.Frazil.Batch hiding worked Drawn IsMade Starts Steps Finishes form_nonces_spec cover_spec nonces_spec kits_spec AfterNonces AfterKits begin_spec keys_loop rest_spec all_odd_spec attempt_spec kit_spec kit_loop_spec made_spec attempts_loop kits_loop
open Refine.Frazil.Script renaming vec → toVec
set_option linter.unusedSimpArgs false
variable {p : Profile} {o : Order} {L : Layout} {r : Run}

/-- The planes of r and of the scaled masks have the lengths of their slots. -/
def Planed (p : Profile) (o : Order) (d : draw.Drawn) : Prop :=
  (∀ s < p.slots.val, s < d.r.val.length ∧ (d.r.val[s]!).val.length = deg p * (256 * tries p o s)) ∧
  ∀ s < p.slots.val, s < d.scaled.val.length ∧ (d.scaled.val[s]!).val.length = deg p * kitsIn p o s

/-- The batch as one of Frazil. -/
def asBatch (B : batch.Batch) : frazil.batch.Batch := ⟨B.run, B.layout, inner B.order, asDrawn B.drawn, B.x, ⟨toVec []⟩, B.without⟩
theorem minus_eq : @batch.minus = @frazil.batch.minus := rfl
theorem joined_eq : @batch.joined = @frazil.batch.joined := rfl
theorem part_eq : @batch.part = @frazil.batch.part := rfl
theorem point_eq : @batch.point = @frazil.batch.point := rfl
theorem add_scaled_eq : @batch.add_scaled = @frazil.batch.add_scaled := rfl
theorem add_place_eq : batch.add_place = frazil.batch.add_place := rfl
theorem add_number_eq : batch.add_number = frazil.batch.add_number := rfl
theorem all_odd_spec (B : batch.Batch) (h : ∀ l ∈ allLifts B.layout, ∀ s ∈ l.square, s.val < B.run.store.publics.val.length) :
    batch.Batch.odd B ⦃ b => (b = true ↔ OddIn B.run (allLifts B.layout)) ⦄ :=
  Frazil.Batch.all_odd_spec (asBatch B) h
variable [X : Ext]

theorem form_nonces_spec (B : batch.Batch) (s m : Usize) (row : Loose p) (plain : ¬ Frazil.Redraws p) (ho : Admits p o) (hm : m.val = deg p) (hB : B.layout = L)
    (hL : Laid p o L r.plan) (hT : Took p o L r) (hl : Like r B.run) (hs : s.val < L.nonces.val.length)
    (due : (L.nonces.val[s.val], s.val) ∈ dueNonces L r) (hx : B.x.val.val.length < 2 ^ 31) :
    batch.Batch.form_nonces B s m ⦃ res B' => let x := (L.nonces.val[s.val], s.val)
      if OddAt r x then res = .Err .Test ∧ B' = B else res = .Ok () ∧ Like r B'.run ∧
        B' = { B with run := give B.run (both p o r x), x := ⟨toVec (B.x.val.val ++ [kept p o r x])⟩ } ⦄ := by
  subst hB
  have hh := held_facts p o
  have big := big
  have dg := row.deg_le
  have a128 := ho.1
  obtain ⟨s1, s2, s3⟩ := slot_facts row (hL.shaped.slots.1 ▸ hs)
  change 0 < tries p o s.val at s2
  change tries p o s.val ≤ _ at s3
  obtain ⟨gx, -, gm⟩ := hL.nonces _ (zip_mem hs)
  have mem := List.getElem_mem hs
  obtain ⟨l0, l1⟩ := hL.shaped.nonces _ mem fun c => plain (.inr c.1)
  have drawn {a} (ha : a < 2) x (hx : x ∈ ofNonces B.layout.nonces.val[s.val] a) : Drawn' r x := (hL.lifts x (mem_nonces mem ha hx)).1
  have holds {a} (ha : a < 2) x hx := hl.holds (drawn ha x hx) (hT.nonces _ due a ha x hx)
  have now : (node r.plan B.layout.nonces.val[s.val].x.val).ready = r.done := by simpa [dueNonces] using (List.mem_filter.1 due).2
  have mt : m.val * tries p o s.val ≤ 8 * 128 := Nat.mul_le_mul (by omega) (by omega)
  unfold batch.Batch.form_nonces Run.impl.plan
  simp only [add_place_eq, joined_eq, bind_tc_ok, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Std.lift, alloc.vec.Vec.deref_mut, core.mem.take,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default]
  step as ⟨n, en⟩
  step with count_spec B.run.plan n.minus (by rw [hl.plan, en]; exact (given_lt gm).1) as ⟨c, hc⟩
  have hc : c.val = 256 * tries p o s.val := by rw [hc, hl.plan, en]; exact (given_lt gm).2
  step as ⟨t, ht⟩
  have ht : t.val = tries p o s.val := by omega
  step as ⟨runs, hr⟩
  rw [ht] at hr
  step with places_spec 0#usize (by simp) as ⟨a, ha⟩
  have ha : a.val = 1280 := ha
  step as ⟨la, hla⟩
  step with zeros_spec as ⟨z0, lz0, hz0⟩
  step with places_spec 1#usize (by simp) as ⟨b, hb⟩
  have hb : b.val = 1536 := hb
  step as ⟨lb, hlb⟩
  step with zeros_spec as ⟨z1, lz1, hz1⟩
  step as ⟨n1, en1⟩
  step with lifts_at n1 0#usize (by simp) as ⟨v0, hv0⟩
  have hv0 : v0.deref.val = ofNonces B.layout.nonces.val[s.val] 0 := en1 ▸ hv0
  step with add_place_spec (m := deg p) (count := places 0 * tries p o s.val) B.run v0.deref z0.slice row.degree.1
    (Nat.mul_pos (by decide) s2) (by rw [hv0, l0]; omega) (hv0 ▸ holds (by omega))
    (by show z0.val.length = deg p * (1280 * _); rw [lz0, hla, hr, ha, hm]; ring) as ⟨r0, x0, lx0, hx0⟩
  rw [hv0, hl.odd] at hx0
  by_cases o0 : OddIn r (ofNonces B.layout.nonces.val[s.val] 0)
  · rw [if_pos o0] at hx0
    subst hx0
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on, spec_ok]
    exact (if_pos ((odd_append ..).2 (.inl o0))).mpr ⟨rfl, rfl⟩
  rw [if_neg o0] at hx0
  obtain ⟨rfl, hx0⟩ := hx0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step as ⟨n2, en2⟩
  step with lifts_at n2 1#usize (by simp) as ⟨v1, hv1⟩
  have hv1 : v1.deref.val = ofNonces B.layout.nonces.val[s.val] 1 := en2 ▸ hv1
  step with add_place_spec (m := deg p) (count := places 1 * tries p o s.val) B.run v1.deref z1.slice row.degree.1
    (Nat.mul_pos (by decide) s2) (by rw [hv1, l1]; omega) (hv1 ▸ holds (by omega))
    (by show z1.val.length = deg p * (1536 * _); rw [lz1, hlb, hr, hb, hm]; ring) as ⟨r1, x1, lx1, hx1⟩
  rw [hv1, hl.odd] at hx1
  by_cases o1 : OddIn r (ofNonces B.layout.nonces.val[s.val] 1)
  · rw [if_pos o1] at hx1
    subst hx1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on, spec_ok]
    exact (if_pos ((odd_append ..).2 (.inr o1))).mpr ⟨rfl, rfl⟩
  rw [if_neg o1] at hx1
  obtain ⟨rfl, hx1⟩ := hx1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  have e0 n (h1 : 1 ≤ n) (h2 : n ≤ 64) i (hi : i < places 0 * tries p o s.val) : laneG (deg p) n (places 0 * tries p o s.val) x0.val i =
      nonce p o r n (B.layout.nonces.val[s.val], s.val) 0 i := by
    rw [nonce, if_neg plain, hx0 n h1 h2 i hi, hl.signed (drawn (by omega))]; exact (congrArg (· + _) (hz0 ..)).trans (zero_add _)
  have e1 n (h1 : 1 ≤ n) (h2 : n ≤ 64) i (hi : i < places 1 * tries p o s.val) : laneG (deg p) n (places 1 * tries p o s.val) x1.val i =
      nonce p o r n (B.layout.nonces.val[s.val], s.val) 1 i := by
    rw [nonce, if_neg plain, hx1 n h1 h2 i hi, hl.signed (drawn (by omega))]; exact (congrArg (· + _) (hz1 ..)).trans (zero_add _)
  step as ⟨n3, en3⟩
  step with joined_spec (m := deg p) (count := tries p o s.val) (alloc.vec.Vec.deref ⟨x0⟩) (alloc.vec.Vec.deref ⟨x1⟩) runs
    ⟨by rw [hr, hm], by omega⟩ (by rw [dval]; exact lx0) (by rw [dval]; exact lx1) as ⟨w, lw, hw⟩
  step with give_wide_spec B.run n3.x w (hl.plan ▸ en3 ▸ gx) (hl.stage ▸ hT.ready.1) (by rw [hl.done, hl.plan, en3, now])
    (by rw [hl.small, hT.ready.2, lw]) (hl.plan ▸ held_ring hL) (by omega)
    (by rw [hl.room, hT.room.1, en3]; exact (given_lt gx).1) as ⟨r2, h2⟩
  step as ⟨x', hx'⟩
  rw [if_neg (fun h => ((odd_append ..).1 h).elim o0 o1)]
  have eb : (n3.x, (nats w.val).map (· % 2 ^ heldAt p o (ringBits p 0))) = both p o r (B.layout.nonces.val[s.val], s.val) := by
    rw [en3, both, planes_of row.degree.1 hh.1 lw fun k hk => ?_]
    rw [hw _ (by omega) k hk]
    simp only [dval]
    have hq : k / 2816 < tries p o s.val := by omega
    split
    · exact e0 _ hh.1 (by omega) _ (by show _ < 1280 * _; omega)
    · exact congrArg _ (e1 _ hh.1 (by omega) _ (by show _ < 1536 * _; omega))
  refine ⟨h2 ▸ hl.give (en3 ▸ gx) _, ?_⟩
  rw [h2, eb, toVec_of hx', kept, words_of (v := ⟨x0⟩) (planes_full row.degree.1 lx0 (e0 64 (by omega) le_rfl)),
    words_of (v := ⟨x1⟩) (planes_full row.degree.1 lx1 (e1 64 (by omega) le_rfl))]

theorem cover_spec (B : batch.Batch) (s : Usize) (row : Loose p) (hB : B.layout = L) 
    (hd : Planed p o B.drawn) (hL : Laid p o L r.plan) (hT : Took p o L r) (hl : Like r B.run) (hs : s.val < L.kits.val.length)
    (due : (L.kits.val[s.val], s.val) ∈ dueKits L r) :
    batch.Batch.cover B s ⦃ res B' => let x := (L.kits.val[s.val], s.val)
      if OddIn r (ofKits x.1) then res = .Err .Test ∧ B' = B else res = .Ok () ∧ Like r B'.run ∧
        B' = { B with run := give B.run (covered p o (asDrawn B.drawn) r x) } ⦄ := by
  subst hB
  obtain ⟨s1, s2, s3⟩ := slot_facts row (hL.shaped.slots.2.1 ▸ hs)
  change 0 < kitsIn p o s.val at s2
  have gc := hL.kits _ (zip_mem hs)
  have mem := List.getElem_mem hs
  obtain ⟨l0, l1, -⟩ := hL.shaped.kits _ mem
  have drawn x (hx : x ∈ ofKits B.layout.kits.val[s.val]) : Drawn' r x := (hL.lifts x (mem_kits mem hx)).1
  have holds x hx := hl.holds (drawn x hx) (hT.kits _ due x hx)
  have now : (node r.plan B.layout.kits.val[s.val].covered.val).ready = r.done := by simpa [dueKits] using (List.mem_filter.1 due).2
  obtain ⟨lr, lr'⟩ := hd.2 _ s1
  have held : Plan.held B.run.plan 22#usize ⦃ x => x.val = 22 ⦄ := by
    have e := hL.held 22#usize
    have : 0 < madeKits p o := by have := hL.shaped.slots.2.1; omega
    rw [heldAt, if_pos this] at e
    rw [hl.plan]
    simpa using e
  unfold batch.Batch.cover
  simp only [add_number_eq, minus_eq, bind_tc_ok, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, Std.lift,
    alloc.vec.Vec.deref_mut, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default]
  step as ⟨v, ev⟩
  have ev : v = B.drawn.scaled.val[s.val]! := by rw [ev, getElem!_pos]
  step with minus_spec (m := deg p) (count := kitsIn p o s.val) v.deref (by rw [dval, ev]; exact lr') as ⟨w, lw, hw⟩
  simp only [dval] at hw
  step as ⟨k, ek⟩
  step with add_number_spec (m := deg p) (count := kitsIn p o s.val) B.run k.circle.deref 1#u64 w.slice row.degree.1 s2
    (by rw [dval, ek, l0]; omega) (by rw [dval, ek]; exact fun x hx => holds x (List.mem_append_left _ hx)) lw as ⟨r0, x0, lx0, hx0⟩
  rw [dval, ek, hl.odd] at hx0
  by_cases o0 : OddIn r B.layout.kits.val[s.val].circle.val
  · rw [if_pos o0] at hx0
    subst hx0
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on, spec_ok]
    exact (if_pos ((odd_append ..).2 (.inl o0))).mpr ⟨rfl, rfl⟩
  rw [if_neg o0] at hx0
  obtain ⟨rfl, hx0⟩ := hx0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step as ⟨k1, ek1⟩
  step with add_number_spec (m := deg p) (count := kitsIn p o s.val) B.run k1.low.deref core.num.U64.MAX x0 row.degree.1 s2
    (by rw [dval, ek1]; omega) (by rw [dval, ek1]; exact fun x hx => holds x (List.mem_append_right _ hx)) lx0 as ⟨r1, x1, lx1, hx1⟩
  rw [dval, ek1, hl.odd] at hx1
  by_cases o1 : OddIn r B.layout.kits.val[s.val].low.val
  · rw [if_pos o1] at hx1
    subst hx1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on, spec_ok]
    exact (if_pos ((odd_append ..).2 (.inr o1))).mpr ⟨rfl, rfl⟩
  rw [if_neg o1] at hx1
  obtain ⟨rfl, hx1⟩ := hx1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step as ⟨k2, ek2⟩
  step with give_wide_spec B.run k2.covered ⟨x1⟩ (hl.plan ▸ ek2 ▸ gc) (hl.stage ▸ hT.ready.1) (by rw [hl.done, hl.plan, ek2, now])
    (by rw [hl.small, hT.ready.2]; exact lx1) held (by omega) (by rw [hl.room, hT.room.1, ek2]; exact (given_lt gc).1) as ⟨r2, h2⟩
  refine (if_neg fun h => ((odd_append ..).1 h).elim o0 o1).mpr ⟨h2 ▸ hl.give (ek2 ▸ gc) _, ?_⟩
  have most : ((U64.rMax : ℕ) : GR (deg p) 22) = -1 := by
    have z : (2 : GR (deg p) 22) ^ 64 = 0 := SeedEngine.Proof.two_pow_G _ (by omega)
    rw [show U64.rMax = 2 ^ 64 - 1 from rfl, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, z]
    simp
  rw [h2, ek2, covered, planes_of (v := (⟨x1⟩ : alloc.vec.Vec U64).val) row.degree.1 (by omega) lx1 fun i hi => ?_]
  refine (hx1 22 (by omega) (by omega) i hi).trans ?_
  rw [hx0 22 (by omega) (by omega) i hi, most, hl.binary fun x hx => drawn x (List.mem_append_left _ hx),
    hl.binary fun x hx => drawn x (List.mem_append_right _ hx), show laneG _ 22 _ w.slice.val i = _ from hw 22 (by omega) i hi, ev]
  simp only [Nat.cast_one, asDrawn]
  ring

end Refine.OutsideTables.Proof.Batch
