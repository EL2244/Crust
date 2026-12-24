import Refine.StatelessKeygen.Proof.Coord.ReadsAsk
import Refine.StatelessKeygen.Proof.Coord.Seal
import Refine.StatelessKeygen.Proof.Coord.Stamps
/-! # The deliveries and the stored bytes of the coordinator -/
noncomputable section
namespace Refine.StatelessKeygen.Coord
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless keygen.coordinator Aeneas.Std.WP ControlFlow
open Refine.Stateless (Words64 str8 ascii)
variable [Outside]

theorem grows {f x} (hf : Puts f x) (w : Words64) {n : ℕ} (hx : x.length ≤ n) (o : alloc.vec.Vec U8) (ho : o.val.length + n < 2 ^ 60) :
    f o ⦃ r => r.val.length ≤ o.val.length + n ⦄ :=
  spec_mono (hf o (by rw [big64 w]; omega)) fun r e => by rw [length_of e]; omega
abbrev RustItems := Std.Array (Std.Array (alloc.vec.Vec (keygen.seeds.Header × keygen.seeds.Item)) 4#usize) 4#usize

variable (w : Words64)
include w

theorem disk_hellos (d : Dealt) (h : ∀ x ∈ d.hellos.val, ∀ y ∈ x, (toHello y).Fits) (o : alloc.vec.Vec U8) (ho : o.val.length < 2 ^ 10) :
    stored.Coordinator.disk_loop0 ⟨0#usize, params.PARTIES⟩ d o ⦃ d' r => d' = d ∧ r.val.length < 2 ^ 16 ⦄ := by
  unfold stored.Coordinator.disk_loop0
  have := big64 w
  refine turns _ (fun k r => r.val.length ≤ 2 ^ 10 + 9584 * k) _ _ _ _ four_le (by simp; omega) ?_ ?_
  · intro k it it' r hk e hr
    have hk := lt_four hk
    simp only [stored.Coordinator.disk_loop0.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    step as ⟨b⟩
    step as ⟨r1, e1⟩
    step as ⟨y, ey⟩
    have l1 : r1.val.length = r.val.length + 1 := by simp [e1]
    cases y with
    | none => simp; omega
    | some g =>
      step with grows (hello_puts g) w (h _ (at_mem ey) g rfl).length_le r1 (by omega) as ⟨r2, l2⟩
      linarith
  · intro it it' r e hr
    try rw [parties] at hr
    simp only [stored.Coordinator.disk_loop0.body, e, bind_tc_ok]
    step*
theorem disk_forwards_to (a : Std.Array (alloc.vec.Vec keygen.seeds.Forward) 4#usize) (j : Usize) (hj : j.val < 4) (v)
    (ev : v = a.val[j.val]'(by simpa using hj)) (h : v.val.length < 2 ^ 32 ∧ ∀ x ∈ v.val, (toForward x).Fits)
    (o : alloc.vec.Vec U8) (ho : o.val.length < 2 ^ 50) :
    stored.Coordinator.disk_loop1_loop0 ⟨0#usize, v.len⟩ a o j ⦃ r => r.val.length + 1 ≤ o.val.length + 2 ^ 45 ⦄ := by
  unfold stored.Coordinator.disk_loop1_loop0
  refine turns _ (fun k r => r.val.length ≤ o.val.length + 5267 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' r hk e hr
    have hk : k.val < v.val.length := by simpa using hk
    simp only [stored.Coordinator.disk_loop1_loop0.body, e, bind_tc_ok]
    step as ⟨u, eu⟩
    obtain rfl : v = u := by rw [ev, eu]
    step as ⟨f, ef⟩
    step with grows (forward_puts f) w (forward_le (h.2 f (ef ▸ List.getElem_mem _))) r (by omega) as ⟨r2, l2⟩
    linarith
  · intro it it' r e hr
    try rw [parties] at hr
    simp only [stored.Coordinator.disk_loop1_loop0.body, e, bind_tc_ok]
    step*
theorem disk_forwards (a : Std.Array (alloc.vec.Vec keygen.seeds.Forward) 4#usize)
    (h : ∀ v ∈ a.val, v.val.length < 2 ^ 32 ∧ ∀ x ∈ v.val, (toForward x).Fits) (o : alloc.vec.Vec U8) (ho : o.val.length < 2 ^ 20) :
    stored.Coordinator.disk_loop1 ⟨0#usize, params.PARTIES⟩ a o ⦃ r => r.val.length < 2 ^ 48 ⦄ := by
  unfold stored.Coordinator.disk_loop1
  have := big64 w
  refine turns _ (fun k r => r.val.length ≤ 2 ^ 20 + 2 ^ 45 * k) _ _ _ _ four_le (by simp; omega) ?_ ?_
  · intro k it it' r hk e hr
    have hk := lt_four hk
    simp only [stored.Coordinator.disk_loop1.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    step as ⟨b⟩
    step as ⟨r1, e1⟩
    step as ⟨v, ev⟩
    have l1 : r1.val.length = r.val.length + 1 := by simp [e1]
    step with disk_forwards_to w a k hk v ev (h v (at_mem ev)) r1 (by omega) as ⟨r2, l2⟩
    omega
  · intro it it' r e hr
    try rw [parties] at hr
    simp only [stored.Coordinator.disk_loop1.body, e, bind_tc_ok]
    step*
theorem disk_items_to (a : RustItems) (i j : Usize) (hi : i.val < 4) (hj : j.val < 4) (u v)
    (eu : u = a.val[i.val]'(by simpa using hi)) (ev : v = u.val[j.val]'(by simpa using hj))
    (h : v.val.length < 2 ^ 32 ∧ ∀ x ∈ v.val, (toHeader x.1).Fits ∧ (toItem x.2).Fits)
    (o : alloc.vec.Vec U8) (ho : o.val.length < 2 ^ 52) :
    stored.Coordinator.disk_loop2_loop0_loop0 ⟨0#usize, v.len⟩ a o i j ⦃ r => r.val.length + 1 ≤ o.val.length + 2 ^ 45 ⦄ := by
  unfold stored.Coordinator.disk_loop2_loop0_loop0
  refine turns _ (fun k r => r.val.length ≤ o.val.length + 5653 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' r hk e hr
    have hk : k.val < v.val.length := by simpa using hk
    have := h.2 _ (List.getElem_mem hk)
    simp only [stored.Coordinator.disk_loop2_loop0_loop0.body, e, bind_tc_ok, array_at a i (by simpa using hi), ← eu,
      array_at u j (by simpa using hj), ← ev]
    step as ⟨g, x, ep⟩
    rw [← ep] at this
    step with grows (header_puts g) w (header_le this.1) r (by omega) as ⟨r1, l1⟩
    step as ⟨g', x', ep'⟩
    obtain ⟨-, rfl⟩ : g = g' ∧ x = x' := by simpa using ep.trans ep'.symm
    step with grows (item_puts x) w (item_le this.2) r1 (by omega) as ⟨r2, l2⟩
    linarith
  · intro it it' r e hr
    try rw [parties] at hr
    simp only [stored.Coordinator.disk_loop2_loop0_loop0.body, e, bind_tc_ok]
    step*
theorem disk_dealer {B : ℕ} (hB : B < 2 ^ 32) (d : Dealt) (h : GoodDealt B d) (i : Usize) (hi : i.val < 4) (o : alloc.vec.Vec U8)
    (ho : o.val.length < 2 ^ 51) : stored.Coordinator.disk_loop2_loop0 ⟨0#usize, params.PARTIES⟩ d o i ⦃ d' r =>
      d' = d ∧ r.val.length ≤ o.val.length + 2 ^ 47 ⦄ := by
  unfold stored.Coordinator.disk_loop2_loop0
  have := big64 w
  refine turns _ (fun k r => r.val.length ≤ o.val.length + 2 ^ 45 * k) _ _ _ _ four_le (by simp) ?_ ?_
  · intro k it it' r hk e hr
    have hk := lt_four hk
    simp only [stored.Coordinator.disk_loop2_loop0.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    step as ⟨y, ey⟩
    step as ⟨b⟩
    step as ⟨r1, e1⟩
    step as ⟨u, eu⟩
    step as ⟨v, ev⟩
    have l1 : r1.val.length = r.val.length + 1 := by simp [e1]
    have g := h.items u (at_mem eu) v (at_mem ev)
    step with disk_items_to w d.items i k hi hk u v eu ev ⟨by omega, g.2⟩ r1 (by omega) as ⟨r2, l2⟩
    omega
  · intro it it' r e hr
    try rw [parties] at hr
    simp only [stored.Coordinator.disk_loop2_loop0.body, e, bind_tc_ok]
    step*
theorem disk_dealers {B : ℕ} (hB : B < 2 ^ 32) (d : Dealt) (h : GoodDealt B d) (o : alloc.vec.Vec U8) (ho : o.val.length < 2 ^ 48) :
    stored.Coordinator.disk_loop2 ⟨0#usize, params.PARTIES⟩ d o ⦃ r => r.val.length < 2 ^ 50 ⦄ := by
  unfold stored.Coordinator.disk_loop2
  refine turns _ (fun k (y : Dealt × alloc.vec.Vec U8) => y.1 = d ∧ y.2.val.length ≤ 2 ^ 48 + 2 ^ 47 * k) _ _ _ _ four_le
    ⟨rfl, by simp; omega⟩ ?_ ?_
  · rintro k it it' ⟨d', r⟩ hk e ⟨rfl, hr⟩
    have hk := lt_four hk
    dsimp only at hr
    simp only [stored.Coordinator.disk_loop2.body, e, bind_tc_ok]
    step with disk_dealer w hB _ h k hk r (by omega) as ⟨d2, r2, e2, l2⟩
    exact ⟨e2, by linarith⟩
  · rintro it it' ⟨d', r⟩ e ⟨-, hr⟩
    rw [parties] at hr
    dsimp only at hr
    simp only [stored.Coordinator.disk_loop2.body, e, bind_tc_ok]
    step*
omit w in
theorem disk_loops : stored.Coordinator.disk_loop3 = stored.Coordinator.disk_loop2 := rfl

variable {C : Calls} (law : Laws C) {B : ℕ} (hB : B < 2 ^ 32) (c : Coordinator) (h : Shape B c)
include hB h

include law
theorem deliveries_spec (hb : B < 2 ^ 30) (hc : c.stamps.count.val < 2 ^ 30) : ending.Coordinator.deliveries c ⦃ l c' =>
    c' = { c with stamps := c'.stamps } ∧ Stamped C (∃ d : Delivery, · = d.bytes) c l.val c' ∧
    (∀ x ∈ l.val, x.1.val < 4 ∧ c.ending.due.val[x.1.val]! = true ∧ Short x.2.val ∧
      (c'.stamps.awaited.val[x.1.val]!).map (bytes ·.val) = some (C.names (bytes c.pi.val) x.1.val (bytes x.2.val))) ∧
    (∀ j < 4, j ∉ l.val.map (·.1.val) → c'.stamps.awaited.val[j]! = c.stamps.awaited.val[j]!) ∧ l.val.length ≤ 4 ⦄ := by
  unfold ending.Coordinator.deliveries ending.Coordinator.deliveries_loop0
  have := big64 w
  step with first_signatures_spec _ _ h.circuit.finals as ⟨s, hs⟩
  obtain ⟨hn, hg⟩ := h.ending.given
  let P (k : ℕ) (y : Stamps × alloc.vec.Vec (Usize × alloc.vec.Vec U8)) : Prop :=
    Row C (∃ d : Delivery, · = d.bytes) c.stamps (bytes c.pi.val) y.2.val y.1 ∧
    (∀ x ∈ y.2.val, x.1.val < k ∧ c.ending.due.val[x.1.val]! = true ∧ Short x.2.val ∧
      (y.1.awaited.val[x.1.val]!).map (bytes ·.val) = some (C.names (bytes c.pi.val) x.1.val (bytes x.2.val))) ∧
    (∀ j < 4, j ∉ y.2.val.map (·.1.val) → y.1.awaited.val[j]! = c.stamps.awaited.val[j]!) ∧ y.2.val.length ≤ k
  refine spec_bind (Pₘ := fun y => y.1 = c.ending ∧ P 4 y.2) ?_ ?_
  swap
  · rintro ⟨_, t, l⟩ ⟨rfl, hp⟩
    exact (spec_ok _).2 ⟨rfl, hp⟩
  refine turns _ P _ _ _ _ four_le ⟨.nil, by simp, fun _ _ _ => rfl, by simp⟩ ?_ ?_
  · rintro k it it' ⟨t, l⟩ hk e ⟨row, hl, ho, ll⟩
    have hk := lt_four hk
    dsimp only at row hl ho ll
    have inner : ending.Coordinator.deliveries_loop0_loop0 ⟨0#usize, c.ending.given.len⟩ c.ending.given k (alloc.vec.Vec.new _) ⦃ g =>
        g.val.length ≤ B ∧ ∀ x ∈ g.val, (toGiven x).Fits ⦄ := by
      unfold ending.Coordinator.deliveries_loop0_loop0
      refine turns _ (fun n g => g.val.length ≤ n ∧ ∀ x ∈ g.val, (toGiven x).Fits) _ _ _ _ (by simp) (by simp) ?_ ?_
      · intro n it it' g hn' e hg'
        have hn' : n.val < c.ending.given.val.length := by simpa using hn'
        have := hg _ (List.getElem_mem hn')
        simp only [ending.Coordinator.deliveries_loop0_loop0.body, e, bind_tc_ok]
        step*
        simp_all; grind
      · intro it it' g e hg'
        simp only [ending.Coordinator.deliveries_loop0_loop0.body, e, bind_tc_ok]
        step*
    simp only [ending.Coordinator.deliveries_loop0.body, e, bind_tc_ok]
    step as ⟨b, eb⟩
    split
    swap
    · exact (spec_ok _).2 ⟨rfl, row, fun x hx => ⟨(hl x hx).1.trans (Nat.lt_succ_self _), (hl x hx).2⟩, ho, ll.trans (Nat.le_succ _)⟩
    have due : c.ending.due.val[k.val]! = true := by rw [getElem!_pos _ _ (by simpa using hk), ← eb]; assumption
    step with inner as ⟨g, gn, gf⟩
    step as ⟨v, ev⟩
    subst ev
    step as ⟨last⟩
    have := hs.length_le
    have := counted_le (l := g.val.map toGiven) (f := Given.bytes) (n := 131080) (m := 2 ^ 30) (by simp; omega) fun x hx => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      exact (gf a ha).length_le
    have short : (toDelivery ⟨v, g, last⟩).bytes.length + 33 < 2 ^ 48 := by
      simp only [toDelivery, Delivery.bytes, List.length_append, bit, le_length]; omega
    step with delivery_encode ⟨v, g, last⟩ (by omega) as ⟨x, ex⟩
    have lx : x.val.length + 33 < 2 ^ 48 := by rw [← bytes_length, ex]; exact short
    refine spec_bind (put_spec law w t c.pi x.deref (by rw [deref_val]; omega) (by rw [row.2.1]; omega)) ?_
    rintro ⟨y, t1⟩ ⟨ey, f1, a1, n1⟩
    rw [deref_val, ex] at ey
    have ly : y.val.length < 2 ^ 48 := by rw [← bytes_length, ey, stamped_length, stamp_length]; omega
    simp only [Std.uncurry_apply_pair]
    step with answers_spec law w c.pi k hk y.deref (by rwa [deref_val]) as ⟨d, ed⟩
    step as ⟨a2, e2⟩
    step as ⟨l', el⟩
    have old (j : ℕ) (n : k.val ≠ j) : a2.val[j]! = t.awaited.val[j]! := by
      rw [e2, a1]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne n]
    simp only [P, el]
    refine ⟨row.push ⟨_, rfl⟩ k ey f1 n1, fun z hz => (List.mem_append.1 hz).elim (fun hz => ?_) fun hz => ?_, fun j hj n => ?_,
      by simp; omega⟩
    · obtain ⟨z1, z2, z4, z3⟩ := hl z hz
      exact ⟨by omega, z2, z4, by rw [old _ (by omega)]; exact z3⟩
    · obtain rfl : z = (k, y) := by simpa using hz
      refine ⟨by simp, due, ly, ?_⟩
      rw [deref_val] at ed
      simp [e2, hk, Calls.names, ed]
    · rw [List.map_append, List.mem_append, not_or] at n
      rw [old j (by simpa [eq_comm] using n.2), ho j hj n.1]
  · rintro it it' ⟨t, l⟩ e hp
    rw [parties] at hp
    simp only [ending.Coordinator.deliveries_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, hp⟩
theorem disk_spec : stored.Coordinator.disk c ⦃ x => Sealed C (bytes c.key.val) (bytes x.val) ⦄ := by
  unfold stored.Coordinator.disk
  have := big64 w
  have last (o : alloc.vec.Vec U8) (ho : o.val.length < 2 ^ 50) : (do
      let digest ← stored.disk_digest c.key.deref o.deref
      let s4 ← lift digest.to_slice
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 o s4) ⦃ x => Sealed C (bytes c.key.val) (bytes x.val) ⦄ := by
    step with disk_digest_spec law w c.key.deref o.deref (by simp [h.key]) (by simpa using ho) as ⟨d, ed⟩
    step as ⟨s, es⟩
    step as ⟨x, ex⟩
    have l : (bytes o.val ++ bytes d.val).length - 64 = (bytes o.val).length := by simp
    rw [Sealed, Calls.seal, ex, bytes_append, es, to_slice_val, l, List.drop_left, List.take_left, ed, deref_val, deref_val]
  have rules := law.rules
  step with rules as ⟨i, _⟩
  step as ⟨a, _⟩
  step as ⟨s, es⟩
  step as ⟨o, eo⟩
  step as ⟨s1, es1⟩
  step as ⟨o1, eo1⟩
  step with disk_hellos w c.dealt h.dealt.hellos o1 (by simp [eo1, eo, es, es1]) as ⟨d, o2, ed, l2⟩
  subst ed
  have kept : (if c.chosen.bound then ok true else ok c.chosen.certificate.isSome : Result Bool) ⦃ _ => True ⦄ := by
    split <;> simp
  step with kept as ⟨k⟩
  step as ⟨b⟩
  step as ⟨o3, e3⟩
  have l3 : o3.val.length = o2.val.length + 1 := by simp [e3]
  split
  · step with grows (list_puts _) w (list_le h.chosen.list) o3 (by omega) as ⟨o4, l4⟩
    step with grows (maybe_certificate_puts c.chosen.certificate) w (flagged_le (n := 18502) fun x hx => by
      obtain ⟨a, ha, rfl⟩ := Option.mem_map.1 hx
      exact (h.chosen.certificate a ha).length_le) o4 (by omega) as ⟨o5, l5⟩
    step with first_signatures_spec _ _ h.chosen.signed.2 as ⟨v, hv⟩
    step with grows (sigs_puts v) w hv.length_le o5 (by omega) as ⟨o6, l6⟩
    step with disk_forwards w _ (fun v hv => ⟨(h.chosen.forwards v hv).1.trans_lt hB, (h.chosen.forwards v hv).2⟩) o6 (by omega)
      as ⟨o7, l7⟩
    step with disk_dealers w hB _ h.dealt o7 l7 as ⟨o8, l8⟩
    exact last o8 l8
  · rw [disk_loops]
    step with disk_dealers w hB _ h.dealt o3 (by omega) as ⟨o8, l8⟩
    exact last o8 l8

end Refine.StatelessKeygen.Coord
