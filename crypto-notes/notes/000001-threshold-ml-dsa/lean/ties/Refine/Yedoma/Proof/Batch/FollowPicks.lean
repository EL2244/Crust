import Refine.Yedoma.Proof.Batch.Ops
/-! # The code follows the step that picks digits, and reads one digit -/
namespace Refine.Yedoma.Proof.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Points Refine.Yedoma.Play
open Common (q)
variable [X : Engine]

omit X in
theorem small_of {o : Order} (h : o.Formed) : o.Small := by
  have := h.counts
  simp only [Order.Small, lanes]; omega
/-- Slot number i of the code, and its form. -/
theorem Is.slot {c : batch.Batch} {b : Mind} (h : Is c b) {i : ℕ} (hi : i < c.layout.slots.val.length) :
    (Slot.of c.layout.slots.val[i].2).Formed (.of c.layout.profile) := by
  have := (h.formed.2.2 (c.layout.slots.val[i].1.val, .of c.layout.slots.val[i].2)
    (by rw [h.fields.2.2.1]; exact List.mem_map_of_mem (List.getElem_mem hi))).1
  rwa [show b.layout.profile = _ from h.fields.1] at this

variable (B : Below) {c : batch.Batch} {b : Mind} {r : X.Run} (h : Is c b)
include B h
theorem picked_follows (s : X.Run) {i : ℕ} (hi : i < c.layout.slots.val.length) {P}
    (e : (Slot.of c.layout.slots.val[i].2).picked b.p b.o (replies s) = some P) :
    layout.Slot.picked seed_engine.run.Run.Insts.YedomaSignShown c.layout.slots.val[i].2 c.layout.profile c.layout.order s
      ⦃ a => a.val.map (natLists ·.val) = P ⦄ := by
  obtain ⟨hp, ho, -⟩ := h.fields
  rw [hp, ho] at e
  exact (((B.replies B.words).2.2.2.2.2 _ _ s).1 _ _ _ (hp ▸ h.formed.1) (ho ▸ small_of h.formed.2.1) (h.slot hi)).2 P e

theorem picks_follows (e : b.picks c.run = some ((), r)) : batch.Batch.picks c ⦃ c' => c' = { c with run := r } ⦄ := by
  have hs := h.fields.2.2.1
  have big := usize_big
  unfold Mind.picks at e
  rw [forM_as_fold, hs] at e
  unfold batch.Batch.picks batch.Batch.picks_loop
  refine list_follows _ _ _ (fun _ x _ s => x = { c with run := s }) _ _ _ _ (by simp [slotsOf]) e rfl ?_ ?_
  · rintro i it it' x _ s _ s' - hi en rfl hi' e
    simp only [Nat.sub_zero, show (0#usize : Usize).val = 0 from rfl, slotsOf, List.length_map, List.getElem_map] at e hi'
    simp only [run_bind, run_may] at e
    obtain ⟨_, _, e1, P, _, ⟨e2, e3⟩, e⟩ := e
    obtain ⟨rfl, rfl⟩ := of_shown e1
    subst e3
    have hl : c.layout.slots.val[i.val].2.sorts.val.length ≤ 3 := by simpa [Slot.of] using (h.slot hi').lots.1
    simp only [batch.Batch.picks_loop.body, en, bind_tc_ok, uncurry_apply_pair, batch.Batch.picks_in]
    step as ⟨sl, hsl⟩
    obtain ⟨n, l⟩ := sl
    obtain rfl : l = c.layout.slots.val[i.val].2 := by rw [← hsl]
    simp only [uncurry_apply_pair]
    step with picked_follows B h _ hi' e2 as ⟨pk, hpk⟩
    step as ⟨m, hm⟩
    rw [forM_as_fold] at e
    apply spec_bind (Pₘ := fun x => x = s')
    · unfold batch.Batch.picks_in_loop
      refine range_follows _ _ (fun k x _ s => x.1 = s ∧ ∀ j, k ≤ j →
        (x.2.val.map (natLists ·.val))[j / 2]?.bind (·[j % 2]?) = P[j / 2]?.bind (·[j % 2]?)) _ _ _ (by simp [hm, Slot.of]) e
        ⟨rfl, fun _ _ => by rw [hpk]⟩ ?_ ?_
      · rintro g it it' ⟨s, pk⟩ _ _ _ t hg en ⟨rfl, hJ⟩ e
        simp only [run_bind, run_entry] at e
        obtain ⟨_, _, ⟨h1, e1⟩, _, _, ⟨h2, e2⟩, _, _, ⟨h3, e3⟩, _, _, ⟨h4, e4⟩, _, t', e5, e6⟩ := e
        cases e1; cases e2; cases e3; cases e4
        have hg' := hJ g.val le_rfl
        simp only [List.getElem?_eq_getElem h3, Option.bind_some, List.getElem?_eq_getElem h4, List.getElem?_map,
          Option.bind_eq_some_iff, Option.map_eq_some_iff] at hg'
        obtain ⟨_, ⟨a, ha, rfl⟩, hv⟩ := hg'
        simp only [natLists, List.getElem?_map, Option.map_eq_some_iff] at hv
        obtain ⟨v, hv, ev⟩ := hv
        obtain ⟨h5, ha⟩ := List.getElem?_eq_some_iff.1 ha
        obtain ⟨h6, hv⟩ := List.getElem?_eq_some_iff.1 hv
        simp only [Slot.of, Lot.of, List.length_map, List.getElem_map, Digits.of, ← ev] at h1 h2 e5 e6
        simp only [batch.Batch.picks_in_loop.body, en, bind_tc_ok, uncurry_apply_pair]
        step as ⟨i1, hi1⟩
        step as ⟨x, hx⟩
        step as ⟨i2, hi2⟩
        simp only [← hi1, ← hi2, ← hx] at h2 e5 e6
        step as ⟨z, hz⟩
        step as ⟨i3, hi3⟩
        step as ⟨a', back, ha', hback⟩
        step as ⟨i4, hi4⟩
        step as ⟨v', back', hv', hback'⟩
        obtain rfl : a' = a := by rw [ha', ← ha]; simp only [hi3]
        obtain rfl : v' = v := by rw [hv', ← hv]; simp only [hi4]
        simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok,
          uncurry_apply_pair]
        obtain ⟨e6, hlen⟩ := of_givePicks e6
        step with have_spec B.words (alloc.vec.Vec.deref v') (by simpa using hlen) as ⟨w, hw⟩
        rw [deref_val] at hw
        rw [← hw, ← hz] at e5
        rw [← hz] at e6
        simp only [yedoma.seed_engine.run.Run.give_public, of_givePublic e5, yedoma.seed_engine.run.Run.give_picks, e6, bind_tc_ok, spec_ok]
        refine ⟨_, rfl, rfl, fun j hj => ?_⟩
        rw [← hJ j (by omega)]
        simp only [hback, hback', alloc.vec.Vec.set_val_eq, List.getElem?_map, List.getElem?_set, hi3]
        split
        · next hc =>
          rw [← hc, List.getElem?_eq_getElem h5, ha]
          simp only [Option.map_some, Option.bind_some, natLists, Array.set_val_eq, List.getElem?_map, List.getElem?_set, hi4]
          rw [if_neg (by omega)]
        · rfl
      · rintro it it' ⟨s, pk⟩ en ⟨rfl, -⟩
        simp [batch.Batch.picks_in_loop.body, en]
    · rintro _ rfl
      simp
  · rintro it it' x en rfl
    simp [batch.Batch.picks_loop.body, en]

omit B h in
theorem powersAt_code {i : ℕ} {s t : X.Run} {w n} (hp : b.layout.powers = c.layout.powers.val.map (columnsOf ·.val))
    (e : b.powersAt i s = some ((w, n), t)) : t = s ∧ ∃ a ∈ c.layout.powers.val[i / 3]?, ∃ v ∈ a.val[i % 3]?, v.val = w ∧
      batch.lanes_of s (alloc.vec.Vec.deref v) ⦃ k => k.val = n ⦄ := by
  simp only [Mind.powersAt, run_bind, run_entry, hp, run_pure, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨_, s, ⟨h1, rfl, rfl⟩, _, s, ⟨h2, rfl, rfl⟩, n, t, e, ⟨rfl, rfl⟩, rfl⟩ := e
  simp only [List.length_map, List.getElem_map, columnsOf] at h1 h2 e ⊢
  generalize hv : c.layout.powers.val[i / 3].val[i % 3] = v at e
  have key : t = s ∧ batch.lanes_of s (alloc.vec.Vec.deref v) ⦃ k => k.val = n ⦄ := by
    unfold batch.lanes_of
    rcases hl : v.val with _ | ⟨w, rest⟩
    · rw [hl] at e
      cases e
      exact ⟨rfl, by simp [core.slice.Slice.is_empty, hl]⟩
    · rw [hl] at e
      obtain ⟨rfl, P, k, eP, ek, rfl, -⟩ := of_count e
      refine ⟨rfl, ?_⟩
      step as ⟨z, hz⟩
      rw [if_neg (by simp [hz, hl])]
      simp only [yedoma.seed_engine.run.Run.impl.plan, eP, bind_tc_ok]
      step with Slice.index_usize_spec (alloc.vec.Vec.deref v) 0#usize (by simp [hl]) as ⟨w', hw'⟩
      obtain rfl : w' = w := by simp [hw', hl]
      simp [yedoma.seed_engine.program.Plan.count, ek]
  exact ⟨key.1, _, List.getElem?_eq_getElem h1, v, hv ▸ List.getElem?_eq_getElem h2, hv ▸ rfl, key.2⟩

omit X B h in
theorem or_digits {a d k : ℕ} (hd : d < 2 ^ (6 - k)) (hk : k ≤ 6) : a * 64 ||| d * 2 ^ k = 64 * a + 2 ^ k * d ∧ 2 ^ k * d < 64 := by
  have : 2 ^ k * d < 2 ^ 6 := by
    calc 2 ^ k * d < 2 ^ k * 2 ^ (6 - k) := Nat.mul_lt_mul_of_pos_left hd (by positivity)
      _ = 2 ^ 6 := by rw [← pow_add]; congr 1; omega
  refine ⟨?_, this⟩
  rw [mul_comm d, mul_comm 64, show a * 64 = a <<< 6 by rw [Nat.shiftLeft_eq], Nat.shiftLeft_add_eq_or_of_lt this]

/-- The place and the opened part of one digit. -/
theorem digit_follows (i g side lane line : Usize) (hi : i.val < c.layout.slots.val.length) {x z u v place}
    (hx : (Slot.of c.layout.slots.val[i.val].2).lots[g.val]? = some x) (hz : x.digits[side.val]? = some z)
    (hu : Pieces.number (replies c.run) (Slot.of c.layout.slots.val[i.val].2).digitTop line.val = some u)
    (hv : Pieces.number (replies c.run) z.rest lane.val = some v) (hp : z.place[lane.val]? = some place)
    (h1 : (Slot.of c.layout.slots.val[i.val].2).digitTop.length ≤ 4) (h2 : 4 ≤ z.bits) (h3 : z.bits + z.rest.length ≤ 6) (h4 : lane.val < lanes) :
    batch.Batch.digit c (i, g, side) lane line ⦃ k p o => k.val = b.vectorOf x z lane.val ∧ p.val = place ∧
      o.val = 64 * u + 2 ^ z.bits * v ∧ o.val < 1024 ⦄ := by
  obtain ⟨ep, eo, -⟩ := h.fields
  have F := (h.slot hi).lots.2 x (List.mem_of_getElem? hx)
  have V := h.formed.1
  have big := usize_big
  simp only [Slot.of, List.getElem?_map, Option.map_eq_some_iff] at hx hu h1
  obtain ⟨x, hx, rfl⟩ := hx
  simp only [Lot.of, List.getElem?_map, Option.map_eq_some_iff] at hz F
  obtain ⟨z, hz, rfl⟩ := hz
  simp only [Digits.of, nats, List.getElem?_map, Option.map_eq_some_iff] at hp hv h2 h3
  obtain ⟨p, hp, rfl⟩ := hp
  obtain ⟨a1, hx⟩ := List.getElem?_eq_some_iff.1 hx
  obtain ⟨a2, hz⟩ := List.getElem?_eq_some_iff.1 hz
  obtain ⟨a3, hp⟩ := List.getElem?_eq_some_iff.1 hp
  have N := (B.pieces B.words).2.2.2 _ seed_engine.run.Run.Insts.YedomaSignShown c.run
  have S : batch.Batch.sort c i g ⦃ y => y = x ⦄ := by
    unfold batch.Batch.sort
    step as ⟨n, l, hsl⟩
    obtain rfl : l = c.layout.slots.val[i.val].2 := by rw [← hsl]
    step as ⟨x', hx'⟩
    rw [hx', hx]
  unfold batch.Batch.digit
  simp only [uncurry_apply_pair]
  step as ⟨n, l, hsl⟩
  obtain rfl : l = c.layout.slots.val[i.val].2 := by rw [← hsl]
  step with S as ⟨x', hx'⟩
  subst x'
  step as ⟨z', hz'⟩
  obtain rfl : z' = z := by rw [hz', hz]
  step with N (alloc.vec.Vec.deref _) line u (by rw [deref_val]; exact hu) as ⟨u', hu', hu2⟩
  have hu3 : u < 16 := hu2.trans_le (Nat.pow_le_pow_right (by decide) (by simpa using h1) |>.trans (by norm_num))
  step as ⟨top, htop⟩
  step with N (alloc.vec.Vec.deref _) lane v (by rw [deref_val]; exact hv) as ⟨v', hv', hv2⟩
  have hv3 : v < 2 ^ (6 - z'.bits.val) := hv2.trans_le (Nat.pow_le_pow_right (by decide) (by simp; omega))
  obtain ⟨o1, o2⟩ := or_digits (a := u) hv3 (by omega)
  step as ⟨w, hw⟩
  step as ⟨o, ho⟩
  step with ((B.replies B.words).2.2.2.2.1 x (by omega)).2 _ _ lane (by rw [← ep]; exact V) (by rw [← eo]; exact small_of h.formed.2.1) F.1 (by omega) h4 as ⟨s, hs⟩
  have hs' : s.val < 32 := by
    have := V.packs; have := V.sizes
    rw [hs, Lot.shortSlot, Profile.shortSlot, ← ep]
    exact (Nat.mod_lt _ (by simp only [Mind.p]; omega)).trans_le (by simp only [Mind.p]; omega)
  step as ⟨k1, hk1⟩
  step as ⟨k2, hk2⟩
  step as ⟨k3, hk3⟩
  step as ⟨p', hp'⟩
  have e1 : top.val = u * 64 := by
    rw [htop, hu', Nat.shiftLeft_eq, U32.size, U32.numBits]; exact Nat.mod_eq_of_lt (by simp; omega)
  have e2 : w.val = v * 2 ^ z'.bits.val := by
    rw [hw, hv', Nat.shiftLeft_eq, U32.size, U32.numBits]; exact Nat.mod_eq_of_lt (by simp; nlinarith)
  have e3 : o.val = 64 * u + 2 ^ z'.bits.val * v := by rw [ho, UScalar.val_or, e1, e2, o1]
  refine ⟨?_, by rw [hp', hp], e3, by omega⟩
  simp only [Mind.vectorOf, ep, eo, ← hs, Digits.of]
  omega

end Refine.Yedoma.Proof.Batch
