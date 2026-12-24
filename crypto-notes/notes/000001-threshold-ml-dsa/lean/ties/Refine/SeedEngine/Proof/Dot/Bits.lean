import Refine.SeedEngine.Proof.Dot.Image
import Refine.SeedEngine.Proof.Plan.Planes
/-! # The points of a dot on bits -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Dots
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof Finset
open seed_engine.program hiding Ring Unit
open Terms

variable {m : ℕ} {d : Dot}

theorem sideBit_bit (l w v n i b c o) : ∃ t, sideBit l w v n i b c o = bitK t := by
  unfold sideBit
  cases entryOf v (64 * w / n) i b
  exacts [⟨false, by simp⟩, ⟨_, rfl⟩]

/-- The planes of a side give its lanes. -/
theorem side_lane {l x} (p : Planes m m x.length l x) (v : View) {n : ℕ} (hn : n ∣ x.length) (i b : ℕ) {o} (ho : o < n) :
    ∑ c ∈ range m, sideBit l ((x.length + 63) / 64) v n i b c o * zeta m ^ c = sideLane x v n i b o := by
  have le : x.length / n ≤ 64 * ((x.length + 63) / 64) / n := Nat.div_le_div_right (by omega)
  unfold sideBit sideLane
  cases q : entryOf v (64 * ((x.length + 63) / 64) / n) i b with
  | none =>
    have : entryOf v (x.length / n) i b = none := by
      unfold entryOf at q ⊢
      simp only [ite_eq_right_iff, reduceCtorEq, imp_false] at q ⊢
      omega
    simp [this]
  | some e =>
    have fits := (plane_le (w := n) (entryOf_lt q)).trans (Nat.div_mul_le_self _ _)
    refine (p.lane_getD (i := e * n + o) (by omega)).trans ?_
    unfold entryOf at q ⊢
    simp only at q ⊢
    split at q
    · cases q
      split
      · rfl
      · have := Nat.mul_le_mul_right n (show x.length / n ≤ (v.start.val + i * v.row.val + b * v.step.val).toNat by omega)
        rw [Nat.div_mul_cancel hn] at this
        exact List.getD_eq_default _ _ (by omega)
    · cases q

theorem dot_getD {R : Type} [CommRing R] (x y : List R) (i : ℕ) : (dotLanes d x y).getD i 0 =
    if i < d.rows.val * d.cols.val * d.outer.val then
      dotLane d x y (i / d.outer.val / d.cols.val) (i / d.outer.val % d.cols.val) (i % d.outer.val) else 0 := by
  unfold dotLanes
  split <;> simp [List.getD_eq_getElem?_getD, *]

theorem pr_pair (hm : Degree m) {L h} (hr : IsRow m h L) {α β : ℕ → K} (ha : ∀ a, ∃ t, α a = bitK t) (hb : ∀ a, ∃ t, β a = bitK t) :
    ∑ a ∈ range m, α a * ∑ c ∈ range m, bitK (h.val.testBit (a + c)) * β c =
      bitK (pr m (L * ((∑ a ∈ range m, α a * zeta m ^ a) * ∑ c ∈ range m, β c * zeta m ^ c))) := by
  choose f hf using ha
  choose g hg using hb
  have hL : Lies m L := hr.1
  have z := fun c => (Lies.zeta hm).pow hm c
  have e : L * ((∑ a ∈ range m, α a * zeta m ^ a) * ∑ c ∈ range m, β c * zeta m ^ c) =
      ∑ a ∈ range m, ∑ c ∈ range m, bitK (f a) * (bitK (g c) * (L * zeta m ^ (a + c))) := by
    rw [sum_mul_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by rw [hf, hg]; ring
  have l := fun a c => (Lies.bit hm (f a)).mul hm ((Lies.bit hm (g c)).mul hm (hL.mul hm (z (a + c))))
  rw [e, pr_sum hm fun a _ => .sum fun b _ => l a b]
  refine sum_congr rfl fun a ha => ?_
  rw [pr_sum hm fun b _ => l a b, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [hr.2 (a + b) (by have := mem_range.1 ha; have := mem_range.1 hb; omega), pr_mul_bit hm, pr_mul_bit hm, bitK_and, bitK_and, hf, hg]
  ring

theorem lies_planes (hm : Degree m) {α : ℕ → K} (ha : ∀ a, ∃ t, α a = bitK t) : Lies m (∑ a ∈ range m, α a * zeta m ^ a) :=
  .sum fun a _ => by obtain ⟨t, e⟩ := ha a; rw [e]; exact (Lies.bit hm t).mul hm ((Lies.zeta hm).pow hm a)

variable {l l' : List U64} {x y : List K}
theorem meets_row (hm : Degree m) (ho : 1 ≤ d.outer.val) (p : Planes m m x.length l x) (q : Planes m m y.length l' y)
    (hx : d.outer.val ∣ x.length) (hy : d.outer.val ∣ y.length) {L h} (hr : IsRow m h L) (i : ℕ) :
    meets m d (sideBit l ((x.length + 63) / 64) d.left d.outer.val) (turn m h (sideBit l' ((y.length + 63) / 64) d.right d.outer.val)) i =
      bitK (pr m (L * (dotLanes d x y).getD i 0)) := by
  have hL : Lies m L := hr.1
  have o := Nat.mod_lt i ho
  rw [dot_getD, meets]
  split
  · simp only [dotLane, ← side_lane p _ hx _ _ o, ← side_lane q _ hy _ _ o]
    rw [mul_sum, pr_sum hm fun b _ => hL.mul hm ((lies_planes hm fun _ => sideBit_bit ..).mul hm (lies_planes hm fun _ => sideBit_bit ..))]
    exact sum_congr rfl fun b _ => pr_pair hm hr (fun _ => sideBit_bit ..) fun _ => sideBit_bit ..
  · rw [mul_zero, pr_zero hm, bitK_false]

theorem meets_all (ho : 1 ≤ d.outer.val) (p : Planes m m x.length l x) (q : Planes m m y.length l' y)
    (hx : d.outer.val ∣ x.length) (hy : d.outer.val ∣ y.length) {h : ℕ → U32}
    (hh : ∀ j < 2 * m - 1, ∑ k ∈ range m, bitK ((h k).val.testBit j) * zeta m ^ k = zeta m ^ j) (i : ℕ) :
    ∑ k ∈ range m, meets m d (sideBit l ((x.length + 63) / 64) d.left d.outer.val)
      (turn m (h k) (sideBit l' ((y.length + 63) / 64) d.right d.outer.val)) i * zeta m ^ k = (dotLanes d x y).getD i 0 := by
  have o := Nat.mod_lt i ho
  rw [dot_getD]
  unfold meets
  split
  · simp only [dotLane, ← side_lane p _ hx _ _ o, ← side_lane q _ hy _ _ o, turn, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun a ha => ?_
    rw [sum_comm]
    refine sum_congr rfl fun c hc => ?_
    have := hh (a + c) (by have := mem_range.1 ha; have := mem_range.1 hc; omega)
    rw [pow_add] at this
    rw [mul_mul_mul_comm, ← this, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  · simp

theorem mark_spec (maps : Array U32 8#usize) (n k : Usize) (power : U8) (hn : n.val ≤ 8) (hk : k.val < 32) :
    terms.dot.mark maps n k power ⦃ r => ∀ c < n.val, ∀ j, (r.val[c]!).val.testBit j =
      ((maps.val[c]!).val.testBit j || (j == k.val && power.val.testBit c)) ⦄ := by
  unfold terms.dot.mark terms.dot.mark_loop
  refine spec_mono (write_loop (·.val) _ (fun c (v : U32) => ∀ j, v.val.testBit j =
    ((maps.val[c]!).val.testBit j || (j == k.val && power.val.testBit c))) _ maps (by simpa) ?_ ?_) fun r p => p.2.1
  · rintro c it it' s hc e l p
    simp only [terms.dot.mark_loop.body, e, bind_tc_ok]
    have : s.val.length = 8 := by simp
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨o, ho⟩
    step as ⟨z, hz⟩
    step as ⟨s', hs⟩
    refine ⟨_, z, rfl, by simp [hs], fun j => ?_⟩
    have hb : b.val = power.val >>> c.val := by rw [hb, ← ha]; simp
    have hu : u.val = (power.val.testBit c.val).toNat := by
      rw [hu, UScalar.val_and, hb, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]; exact Nat.and_one_is_mod _
    rw [← p, getElem!_pos s.val _ (by omega), ← ho, hz, UScalar.val_or, Nat.testBit_or, hv, hu, U32.size_eq,
      show (4294967296 : ℕ) = 2 ^ 32 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_bool_toNat]
    congr 1
    by_cases g : j = k.val
    · simp [g, hk]
    · have : (decide (j ≥ k.val) && decide (j - k.val = 0)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [← Bool.and_assoc (decide (j ≥ _)), this]; simp [g]
  · rintro it it' s e
    simp [terms.dot.mark_loop.body, e]

theorem maps_spec (e : small.Small) (he : IsSmall e m) (n : Usize) (hn : n.val = 2 * m - 1) :
    terms.dot.points_loop ⟨0#usize, n⟩ e.m e.low (Array.repeat 8#usize 0#u32) 1#u8 ⦃ r =>
      ∀ j < 2 * m - 1, ∑ k ∈ range m, bitK ((r.val[k]!).val.testBit j) * zeta m ^ k = zeta m ^ j ⦄ := by
  unfold terms.dot.points_loop
  have hm := he.1
  have := hm.bounds
  refine index_loop _ (fun k (s : Array U32 8#usize × U8) => IsE m s.2 (zeta m ^ k) ∧
    (∀ j < k, ∑ c ∈ range m, bitK ((s.1.val[c]!).val.testBit j) * zeta m ^ c = zeta m ^ j) ∧
    ∀ c < m, ∀ j, k ≤ j → (s.1.val[c]!).val.testBit j = false) _ _ _ _ (by simp)
    ⟨⟨Nat.one_lt_two_pow (by omega), (digits_one _).trans (pow_zero _).symm⟩, by simp, fun c hc j _ => by
      rw [Array.repeat_val, getElem!_pos _ _ (by simp; omega), List.getElem_replicate]; simp⟩ ?_ ?_
  · rintro k it it' ⟨maps, power⟩ hk ek ⟨p1, p2, p3⟩
    dsimp only at p1 p2 p3
    simp only [terms.dot.points_loop.body, ek, bind_tc_ok]
    refine spec_bind (mark_spec maps e.m k power (by rw [he.2.1]; omega) (by omega)) fun r hr => ?_
    rw [he.2.1] at hr
    refine spec_bind ((inE_holds.2 e m he).2.1 power _ p1).1 fun power' hp => spec_ok _ |>.2 ⟨_, rfl, by rwa [pow_succ'], fun j hj => ?_,
      fun c hc j hj => by dsimp only; rw [hr c hc, p3 c hc j (by omega)]; simp; omega⟩
    dsimp only
    by_cases g : j = k.val
    · rw [sum_congr rfl fun c hc => by rw [hr c (mem_range.1 hc), p3 c (mem_range.1 hc) j (by omega), g, beq_self_eq_true, Bool.true_and,
        Bool.false_or], g, ← p1.2, inE, digits_eq _ p1.1]
      rfl
    · rw [← p2 j (by omega)]
      exact sum_congr rfl fun c hc => by rw [hr c (mem_range.1 hc), beq_eq_false_iff_ne.2 g, Bool.false_and, Bool.or_false]
  · rintro it it' ⟨maps, power⟩ ek h
    simp only [terms.dot.points_loop.body, ek, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hn ▸ h.2.1⟩

theorem dotsBits_holds : DotsBits := by
  rintro W e m s d x y he hd ⟨cx, l, hl, p⟩ ⟨cy, l', hr, q⟩ hx hy z w
  have hm := he.1
  have := hm.bounds
  have em := he.2.1
  have lanes := hd.lanes
  have big := umax W
  have lz : z.length = d.rows.val * d.cols.val * d.outer.val := by simp [z, dotLanes]
  rw [cap_eq] at cx cy lanes
  have raw := fun maps out => bits_raw W s d e.m maps out (w := w) (by omega) (by omega) hd hl hr (em ▸ p.1) (em ▸ q.1) (by omega) (by omega)
    (by omega) (by omega)
  rw [em] at raw
  refine ⟨fun out ho => ?_, fun maps L out hL ne _ ho => ?_⟩
  · unfold terms.dot.points
    step as ⟨i, hi⟩
    step as ⟨n, hn⟩
    refine spec_bind (maps_spec e he n (by omega)) fun maps hmaps => ?_
    step as ⟨t, g1, g2⟩
    have lt : t.val.length = m := by have : t.val.length = _ := g2; omega
    refine spec_mono (raw t out (by omega) (lt ▸ ho)) fun r ⟨a, b⟩ => ?_
    rw [lt] at a b
    refine Planes.of_lanes hm a rfl fun i hi => ?_
    rw [← meets_all hd.sizes.1.1 p q hx hy (h := fun k => maps.val[k]!) hmaps i]
    refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.1 hk
    have : t.val[k]! = maps.val[k]! := by rw [g1]; simp [List.slice, em, hk]
    rw [← this, ← b k hk i hi]; rfl
  · have ll := hL.length_eq
    have pos := List.length_pos_of_ne_nil ne
    refine spec_mono (raw maps out (by omega) (ll ▸ ho)) fun r ⟨a, b⟩ => ⟨ll ▸ a, fun k hk i hi => bitK_inj ?_⟩
    rw [b k (by omega) i hi]
    refine meets_row hm hd.sizes.1.1 p q hx hy ?_ i
    rw [getElem!_pos maps.val k (by omega), List.getD_eq_getElem _ _ hk]
    exact hL.get (by omega) hk

end Refine.SeedEngine.Batch.Proof.Dots
