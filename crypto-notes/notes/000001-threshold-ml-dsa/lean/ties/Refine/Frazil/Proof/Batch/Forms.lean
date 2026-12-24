import Refine.Frazil.Proof.Batch.Begin
import Refine.Frazil.Proof.Batch.Lifted
/-! # The nonces and the kits of one slot -/
noncomputable section
namespace Refine.Frazil.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order Made)
open frazil.key (Share)
open frazil.batch (Lift Nonces Kits Layout)
open seed_engine.program (Plan Wire Public)
open seed_engine.run (Run)
open seed_engine.store (Data)
open Refine.Frazil.Script (word)
open Refine.SeedEngine.Large (P)
open _root_.MoulinTables.Two (near)
open Refine.Frazil.Proof
open Refine.Frazil.Script renaming vec → toVec
variable {p : Profile} {o : Order} {L : Layout} {r : Run}

theorem mem_nonces {l : Nonces} (h : l ∈ L.nonces.val) {a : ℕ} (ha : a < 2) {x : Lift} (hx : x ∈ ofNonces l a) : x ∈ allLifts L := by
  refine List.mem_append_left _ (List.mem_flatMap.2 ⟨l, h, ?_⟩)
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  exacts [List.mem_append_left _ hx, List.mem_append_right _ hx]
theorem mem_kits {l : Kits} (h : l ∈ L.kits.val) {x : Lift} (hx : x ∈ ofKits l) : x ∈ allLifts L :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨l, h, hx⟩)
theorem given_lt {G : Plan} {w ring c} (h : Given G w ring c) : w.val < G.nodes.val.length ∧ (node G w.val).count.val = c := by
  obtain ⟨x, hx, -, -, e⟩ := h
  obtain ⟨lt, ex⟩ := List.getElem?_eq_some_iff.1 hx
  exact ⟨lt, by rw [node, getElem!_pos G.nodes.val _ lt, ex, e]⟩
theorem count_spec (G : Plan) (w : Wire) (h : w.val < G.nodes.val.length) : Plan.count G w ⦃ x => x = (node G w.val).count ⦄ := by
  unfold Plan.count
  step as ⟨x, hx⟩
  rw [hx, node, getElem!_pos G.nodes.val _ h]
theorem ready_spec (G : Plan) (w : Wire) (h : w.val < G.nodes.val.length) : Plan.ready G w ⦃ x => x = (node G w.val).ready ⦄ := by
  unfold Plan.ready
  step as ⟨x, hx⟩
  rw [hx, node, getElem!_pos G.nodes.val _ h]
theorem lifts_at (l : Nonces) (a : Usize) (ha : a.val < 2) : Array.index_usize l.lifts a ⦃ v => v.deref.val = ofNonces l a.val ⦄ := by
  step as ⟨v, hv⟩
  rw [dval, hv, ofNonces, getElem!_pos]
/-- The points of both parts of a slot. -/
def kept (p : Profile) (o : Order) (r : Run) (x : Nonces × ℕ) : Array (alloc.vec.Vec U64) 2#usize :=
  let part (a : ℕ) := words (planes (places a * tries p o x.2) (nonce p o r 64 x a))
  .make 2#usize [part 0, part 1]
abbrev OddAt (r : Run) (x : Nonces × ℕ) : Prop := OddIn r (ofNonces x.1 0 ++ ofNonces x.1 1)

variable [X : Ext]
theorem form_nonces_spec (B : batch.Batch) (s m : Usize) (row : Loose p) (hr : ¬ Redraws p) (ho : Admits p o) (hm : m.val = deg p) (hB : B.layout = L)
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
  obtain ⟨l0, l1⟩ := hL.shaped.nonces _ mem fun c => hr (.inr c.1)
  have drawn {a} (ha : a < 2) x (hx : x ∈ ofNonces B.layout.nonces.val[s.val] a) : Drawn' r x := (hL.lifts x (mem_nonces mem ha hx)).1
  have holds {a} (ha : a < 2) x hx := hl.holds (drawn ha x hx) (hT.nonces _ due a ha x hx)
  have now : (node r.plan B.layout.nonces.val[s.val].x.val).ready = r.done := by simpa [dueNonces] using (List.mem_filter.1 due).2
  have mt : m.val * tries p o s.val ≤ 8 * 128 := Nat.mul_le_mul (by omega) (by omega)
  unfold batch.Batch.form_nonces Run.impl.plan
  simp only [bind_tc_ok, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Std.lift, alloc.vec.Vec.deref_mut, core.mem.take,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default]
  step as ⟨n, en⟩
  step with count_spec B.run.plan n.minus (by rw [hl.plan, en]; exact (given_lt gm).1) as ⟨c, hc⟩
  have hc : c.val = 256 * tries p o s.val := by rw [hc, hl.plan, en]; exact (given_lt gm).2
  step as ⟨t, ht⟩
  have ht : t.val = tries p o s.val := by omega
  step as ⟨runs, hrun⟩
  rw [ht] at hrun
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
    (by show z0.val.length = deg p * (1280 * _); rw [lz0, hla, hrun, ha, hm]; ring) as ⟨r0, x0, lx0, hx0⟩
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
    (by show z1.val.length = deg p * (1536 * _); rw [lz1, hlb, hrun, hb, hm]; ring) as ⟨r1, x1, lx1, hx1⟩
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
    rw [hx0 n h1 h2 i hi, hl.signed (drawn (by omega)), nonce, if_neg hr]; exact (congrArg (· + _) (hz0 ..)).trans (zero_add _)
  have e1 n (h1 : 1 ≤ n) (h2 : n ≤ 64) i (hi : i < places 1 * tries p o s.val) : laneG (deg p) n (places 1 * tries p o s.val) x1.val i =
      nonce p o r n (B.layout.nonces.val[s.val], s.val) 1 i := by
    rw [hx1 n h1 h2 i hi, hl.signed (drawn (by omega)), nonce, if_neg hr]; exact (congrArg (· + _) (hz1 ..)).trans (zero_add _)
  step as ⟨n3, en3⟩
  step with joined_spec (m := deg p) (count := tries p o s.val) (alloc.vec.Vec.deref ⟨x0⟩) (alloc.vec.Vec.deref ⟨x1⟩) runs
    ⟨by rw [hrun, hm], by omega⟩ (by rw [dval]; exact lx0) (by rw [dval]; exact lx1) as ⟨w, lw, hw⟩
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

theorem cover_spec (B : batch.Batch) (s : Usize) (row : Loose p) (hB : B.layout = L) {σ : Source} (hσ : σ.deg = deg p)
    (hd : σ.Drew p o B.drawn) (hL : Laid p o L r.plan) (hT : Took p o L r) (hl : Like r B.run) (hs : s.val < L.kits.val.length)
    (due : (L.kits.val[s.val], s.val) ∈ dueKits L r) :
    batch.Batch.cover B s ⦃ res B' => let x := (L.kits.val[s.val], s.val)
      if OddIn r (ofKits x.1) then res = .Err .Test ∧ B' = B else res = .Ok () ∧ Like r B'.run ∧
        B' = { B with run := give B.run (covered p o B.drawn r x) } ⦄ := by
  subst hB
  obtain ⟨s1, s2, s3⟩ := slot_facts row (hL.shaped.slots.2.1 ▸ hs)
  change 0 < kitsIn p o s.val at s2
  have gc := hL.kits _ (zip_mem hs)
  have mem := List.getElem_mem hs
  obtain ⟨l0, l1, -⟩ := hL.shaped.kits _ mem
  have drawn x (hx : x ∈ ofKits B.layout.kits.val[s.val]) : Drawn' r x := (hL.lifts x (mem_kits mem hx)).1
  have holds x hx := hl.holds (drawn x hx) (hT.kits _ due x hx)
  have now : (node r.plan B.layout.kits.val[s.val].covered.val).ready = r.done := by simpa [dueKits] using (List.mem_filter.1 due).2
  obtain ⟨lr, lr'⟩ := rows_length hσ hd.scaled s1
  have held : Plan.held B.run.plan 22#usize ⦃ x => x.val = 22 ⦄ := by
    have e := hL.held 22#usize
    have : 0 < madeKits p o := by have := hL.shaped.slots.2.1; omega
    rw [heldAt, if_pos this] at e
    rw [hl.plan]
    simpa using e
  unfold batch.Batch.cover
  simp only [bind_tc_ok, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, Std.lift,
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
  simp only [Nat.cast_one]
  ring

end Refine.Frazil.Batch
