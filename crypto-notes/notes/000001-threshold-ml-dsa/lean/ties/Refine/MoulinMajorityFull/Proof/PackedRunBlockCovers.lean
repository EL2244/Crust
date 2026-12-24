import Refine.MoulinMajorityFull.Proof.CircuitBase
import Refine.MoulinMajorityFull.Proof.PackedDeal
import Rust.MoulinMajorityFull.Funs.Batch
open MoulinMajority.Packed
open Rust moulin_majority_full.hadamard
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority
open Classical
variable {G : Setup} {t : MoulinMajority.Task G}

theorem cast32 (x : Usize) (h : x.val < 2 ^ 32) : (UScalar.cast .U32 x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
theorem usize_room : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac

theorem upto_spec (count : Usize) : packed.prepare.upto count ⦃ v => nats v.val = List.range count.val ⦄ := by
  unfold packed.prepare.upto packed.prepare.upto_loop
  refine Circ.span_loop _ (fun p (v : alloc.vec.Vec Usize) => nats v.val = List.range p) _ _ _ _ (by simp)
    (by simp [nats, alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro p it it' v _ hp e I
    have l : v.val.length = p.val := by simpa using congrArg List.length I
    simp only [packed.prepare.upto_loop.body, e, bind_tc_ok]
    step as ⟨w, ew⟩
    exact ⟨_, rfl, by rw [ew, nats_append, I, List.range_succ]; rfl⟩
  · intro it it' v e I
    simp only [packed.prepare.upto_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

def coversOf (a e : ℕ) (l : List ℕ) : List ℕ := (List.range (e * l.length)).map fun j => a + e * l.getD (j / e) 0 + j % e

theorem coversOf_snoc (a e : ℕ) (l : List ℕ) (x : ℕ) :
    coversOf a e (l ++ [x]) = coversOf a e l ++ (List.range e).map fun v => a + e * x + v := by
  unfold coversOf
  rw [List.length_append, List.length_singleton, Nat.mul_succ, List.range_add, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun j hj => ?_
    have hj := List.mem_range.1 hj
    rw [List.getD_append _ _ _ _ (Nat.div_lt_of_lt_mul hj)]
  · refine List.map_congr_left fun v hv => ?_
    have hv := List.mem_range.1 hv
    have he : 0 < e := by omega
    simp only [Function.comp, Nat.mul_add_div he, Nat.div_eq_of_lt hv, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
    simp

theorem cx_covers_spec (L : packed.program.Layout) (c : Usize) (live : Slice Usize) {a : ℕ} (ha : L.width.val * L.mixing.val = a)
    (ha' : a < 2 ^ 30) (hc : c.val ≤ 128) (hl : live.val.length ≤ 64) (hx : ∀ x ∈ live.val, x.val < 64) :
    packed.prepare.cx_covers L c live ⦃ v => nats v.val = coversOf a (11 * c.val) (nats live.val) ⦄ := by
  have big := usize_room
  unfold packed.prepare.cx_covers packed.prepare.cx_covers_loop0
  have : 11 * c.val * live.val.length ≤ 11 * 128 * 64 := Nat.mul_le_mul (by omega) hl
  step as ⟨e, he⟩
  step as ⟨n, hn⟩
  · simp only [Slice.len_val, Slice.length, he]; omega
  refine Circ.span_loop _ (fun p (z : packed.program.Layout × alloc.vec.Vec U32) => z.1 = L ∧
    nats z.2.val = coversOf a (11 * c.val) (nats (live.val.take p))) _ _ _ _ (by simp)
    ⟨rfl, by simp [nats, coversOf, alloc.vec.Vec.with_capacity]⟩ ?_ ?_
  · rintro p it it' ⟨L', v⟩ _ hp eq ⟨rfl, I⟩
    have hp : p.val < live.val.length := by simpa using hp
    have hlen : v.val.length ≤ 11 * 128 * 64 := by
      have := congrArg List.length I
      simp only [nats_length, coversOf, List.length_map, List.length_range, List.length_take] at this
      rw [this]; exact Nat.mul_le_mul (by omega) (by omega)
    have hxp := hx _ (List.getElem_mem hp)
    simp only [packed.prepare.cx_covers_loop0.body, eq, bind_tc_ok, packed.prepare.cx_covers_loop0_loop0]
    step as ⟨e', he'⟩
    refine spec_bind (Circ.span_loop _ (fun q (w : alloc.vec.Vec U32) => nats w.val = nats v.val ++
      (List.range q).map fun j => a + 11 * c.val * live.val[p.val].val + j)
      (fun z : packed.program.Layout × alloc.vec.Vec U32 => z.1 = L' ∧ nats z.2.val = nats v.val ++
        (List.range (11 * c.val)).map fun j => a + 11 * c.val * live.val[p.val].val + j) _ _ _ (by simp) (by simp) ?_ ?_) ?_
    · intro q jt jt' w _ hq eq' J
      have hw : w.val.length = v.val.length + q.val := by simpa using congrArg List.length J
      have hm : 11 * c.val * live.val[p.val].val ≤ 11 * 128 * 64 := Nat.mul_le_mul (by omega) hxp.le
      simp only [packed.prepare.cx_covers_loop0_loop0.body, eq', bind_tc_ok]
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      step as ⟨i4, h4⟩
      · rw [h2, h3]; exact hm.trans (by omega)
      have h4' : i4.val = 11 * c.val * live.val[p.val].val := by rw [h4, h2, h3]
      step as ⟨i5, h5⟩
      step as ⟨i6, h6⟩
      simp only [Std.lift, bind_tc_ok]
      step as ⟨w', hw'⟩
      refine ⟨_, rfl, ?_⟩
      rw [hw', nats_append, J, List.range_succ, List.map_append, List.append_assoc]
      simp only [nats, List.map_cons, List.map_nil]
      have ha2 : L'.width.val * L'.mixing.val = a := ha
      have h1' : i1.val = a := h1.trans ha2
      rw [cast32 _ (by omega), h6, h5, h1', h4']
    · intro jt jt' w eq' J
      simp only [packed.prepare.cx_covers_loop0_loop0.body, eq', bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, he' ▸ J⟩
    · rintro ⟨L2, w⟩ ⟨rfl, J⟩
      refine (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
      rw [J, I, List.take_add_one, List.getElem?_eq_getElem hp, nats_append]
      exact (coversOf_snoc ..).symm
  · rintro it it' ⟨L', v⟩ eq ⟨rfl, I⟩
    simp only [packed.prepare.cx_covers_loop0.body, eq, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using I⟩

theorem mixing_places_spec (ht : Ok t) {L : packed.program.Layout} (hL : L.width.val = Packed.width t) (c b : Usize)
    (hc : c.val = polysPerUnit t) (hb : b.val < t.attempts / 4) :
    packed.prepare.mixing_places L c b ⦃ v => nats v.val =
      (List.range (44 * polysPerUnit t)).map fun j => mixAt t (44 * polysPerUnit t * b.val + j) ⦄ := by
  have big := usize_room
  have F := ht.facts
  have hc1 := F.c_le
  have hK := F.K32
  have hP : PALEY.val = 44 := by unfold PALEY; rfl
  have hcb : 44 * polysPerUnit t * b.val ≤ 44 * 128 * 8 := Nat.mul_le_mul (by omega) (by omega)
  have hbk : 44 * polysPerUnit t * (b.val + 1) ≤ polysPerUnit t * 11 * t.attempts := by
    have : 4 * (b.val + 1) ≤ t.attempts := by omega
    nlinarith
  unfold packed.prepare.mixing_places packed.prepare.mixing_places_loop
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  rw [hP, hc] at hi1
  refine Circ.span_loop _ (fun p (v : alloc.vec.Vec U32) => nats v.val =
    (List.range p).map fun j => mixAt t (44 * polysPerUnit t * b.val + j)) _ _ _ _ (by simp)
    (by simp [nats, alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro p it it' v _ hp e I
    have l : v.val.length = p.val := by simpa using congrArg List.length I
    simp only [packed.prepare.mixing_places_loop.body, e, bind_tc_ok]
    step as ⟨j0, h0⟩
    rw [hP, hc] at h0
    step as ⟨j1, h1⟩
    rw [h0] at h1
    step as ⟨j2, h2⟩
    have hlt : j2.val < polysPerUnit t * 11 * t.attempts := by rw [Nat.mul_add, Nat.mul_one] at hbk; omega
    refine spec_bind (Packed.mixing_at_spec ht L.width c j2 hL hc hlt) fun j3 h3 => ?_
    have hm : mixAt t j2.val < 2 ^ 32 := by
      have hw := F.width_le
      have e1 : polysPerUnit t * (j2.val / polysPerUnit t / Packed.width t) ≤ j2.val :=
        (Nat.mul_le_mul_left _ (Nat.div_le_self _ _)).trans (Nat.mul_div_le _ _)
      have e2 : j2.val % polysPerUnit t < polysPerUnit t := Nat.mod_lt _ (by have := F.c_pos; omega)
      have e3 : j2.val / polysPerUnit t % Packed.width t < Packed.width t := Nat.mod_lt _ (by omega)
      have e4 : Packed.width t * (polysPerUnit t * (j2.val / polysPerUnit t / Packed.width t) + j2.val % polysPerUnit t) ≤ 128 * 60000 :=
        Nat.mul_le_mul hw.2.1 (by omega)
      unfold mixAt; dsimp only; omega
    simp only [Std.lift, bind_tc_ok]
    step as ⟨w, ew⟩
    refine ⟨_, rfl, ?_⟩
    rw [ew, nats_append, I, List.range_succ, List.map_append]
    simp only [nats, List.map_cons, List.map_nil]
    rw [cast32 _ (by omega), h3, h2, h1]
  · intro it it' v e I
    simp only [packed.prepare.mixing_places_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hi1 ▸ I⟩

theorem not_live_spec (live : Slice Usize) (count : Usize) :
    packed.prepare.not_live live count ⦃ v => nats v.val = (List.range count.val).filter (· ∉ nats live.val) ⦄ := by
  unfold packed.prepare.not_live packed.prepare.not_live_loop0
  refine Circ.span_loop _ (fun p (v : alloc.vec.Vec Usize) => nats v.val = (List.range p).filter (· ∉ nats live.val)) _ _ _ _
    (by simp) (by simp [nats, alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro p it it' v _ hp e I
    have l : v.val.length ≤ p.val := by
      rw [← nats_length, I]; exact (List.length_filter_le ..).trans (by simp)
    simp only [packed.prepare.not_live_loop0.body, e, bind_tc_ok, packed.prepare.not_live_loop0_loop0]
    refine spec_bind (Circ.span_loop _ (fun q (b : Bool) => b = true ↔ p.val ∈ nats (live.val.take q))
      (fun b : Bool => b = true ↔ p.val ∈ nats live.val) _ _ _ (by simp) (by simp [nats]) ?_ ?_) ?_
    · intro q jt jt' b _ hq e' J
      have hq : q.val < live.val.length := by simpa using hq
      have hs : nats (live.val.take (q.val + 1)) = nats (live.val.take q.val) ++ [live.val[q.val].val] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hq, nats_append]; rfl
      simp only [packed.prepare.not_live_loop0_loop0.body, e', bind_tc_ok]
      split
      · next hb => exact (spec_ok _).2 ⟨_, rfl, by rw [hs]; simp [J.1 hb]⟩
      · next hb =>
        step as ⟨x, hx⟩
        refine ⟨_, rfl, ?_⟩
        rw [hs, List.mem_append, ← J, hx]
        simp only [hb, false_or, decide_eq_true_eq, List.mem_singleton, Bool.false_eq_true]
        exact ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h.symm⟩
    · intro jt jt' b e' J
      simp only [packed.prepare.not_live_loop0_loop0.body, e', bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using J⟩
    · intro b hb
      split
      · next h => exact (spec_ok _).2 ⟨_, rfl, by rw [I, List.range_succ, List.filter_append]; simp [hb.1 h]⟩
      · next h =>
        step as ⟨w, ew⟩
        exact ⟨_, rfl, by rw [ew, nats_append, I, List.range_succ, List.filter_append]; simp only [List.filter_cons, mt hb.2 h, not_false_eq_true, decide_true, if_true]; rfl⟩
  · intro it it' v e I
    simp only [packed.prepare.not_live_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩
end Refine.MoulinMajorityFull.PackedRun
