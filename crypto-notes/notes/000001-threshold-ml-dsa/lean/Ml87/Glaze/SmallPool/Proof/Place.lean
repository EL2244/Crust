import Ml87.Glaze.SmallPool.Proof.Counts
import Ml87.Glaze.SmallPool.Statement.Lemmas
-- At the constants of ML-DSA-87.
/-! # Lemma S2: pairs and places -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares
open Function
open Finset hiding image
open Moulin (Fp)
variable {r : Request} {x : Shape}

/-! ## Pairs -/
theorem mem_pairs {p : ℕ × ℕ} : p ∈ x.pairs r ↔ (p.1 < x.cts r ∧ p.2 = p.1) ∨ ∃ z ∈ [4, 3, 2], ∃ g < x.count z, ∃ q ∈ crosses z, p = (x.first z + z * g + q.1, x.first z + z * g + q.2) := by
  simp only [Shape.pairs, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap]
  exact or_congr ⟨fun ⟨_, h, e⟩ => e ▸ ⟨h, rfl⟩, fun h => ⟨_, h.1, Prod.ext rfl h.2.symm⟩⟩
    ⟨fun ⟨z, a, g, b, q, c, e⟩ => ⟨z, a, g, b, q, c, e.symm⟩, fun ⟨z, a, g, b, q, c, e⟩ => ⟨z, a, g, b, q, c, e.symm⟩⟩
theorem cross_lt : ∀ z ∈ [4, 3, 2], ∀ q ∈ crosses z, q.1 < q.2 ∧ q.2 < z := by decide
theorem groups_le : 4 * x.g₄ + 3 * x.g₃ + 2 * x.g₂ ≤ x.cts r := le_max_right ..
theorem group_lt {z g e} (hz : z ∈ [4, 3, 2]) (hg : g < x.count z) (he : e < z) : x.first z + z * g + e < 4 * x.g₄ + 3 * x.g₃ + 2 * x.g₂ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl <;> simp [Shape.first, Shape.count] at hg ⊢ <;> omega
theorem group_inj {z g e z' g' e'} (hz : z ∈ [4, 3, 2]) (hg : g < x.count z) (he : e < z) (hz' : z' ∈ [4, 3, 2]) (hg' : g' < x.count z') (he' : e' < z')
    (h : x.first z + z * g + e = x.first z' + z' * g' + e') : z = z' ∧ g = g' ∧ e = e' := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hz'
  rcases hz with rfl | rfl | rfl <;> rcases hz' with rfl | rfl | rfl <;> simp [Shape.first, Shape.count] at hg hg' h ⊢ <;> omega
theorem pairs_lt {p : ℕ × ℕ} (h : p ∈ x.pairs r) : p.1 ≤ p.2 ∧ p.2 < x.cts r := by
  rcases mem_pairs.1 h with ⟨a, b⟩ | ⟨z, hz, g, hg, q, hq, rfl⟩
  · omega
  · have := cross_lt z hz q hq
    exact ⟨by simp only; omega, (group_lt hz hg this.2).trans_le groups_le⟩
theorem nodup_pairs : (x.pairs r).Nodup := by
  refine List.Nodup.append (List.nodup_range.map fun _ _ e => (Prod.ext_iff.1 e).1) ?_ fun p hp hp' => ?_
  · refine List.nodup_flatMap.2 ⟨fun z hz => List.nodup_flatMap.2 ⟨fun g _ => ((by decide : ∀ z ∈ [4, 3, 2], (crosses z).Nodup) z hz).map fun p q e => ?_,
      List.nodup_range.pairwise_of_forall_ne fun g hg g' hg' ne p hp hp' => ne ?_⟩, (by decide : [4, 3, 2].Nodup).pairwise_of_forall_ne fun z hz z' hz' ne p hp hp' => ne ?_⟩
    · simpa only [Prod.ext_iff, add_right_inj] using e
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨q', hq', e⟩ := List.mem_map.1 hp'
      exact (group_inj hz (List.mem_range.1 hg) (cross_lt z hz q hq).2 hz (List.mem_range.1 hg') (cross_lt z hz q' hq').2 (Prod.ext_iff.1 e).2.symm).2.1
    · obtain ⟨g, hg, hp⟩ := List.mem_flatMap.1 hp
      obtain ⟨g', hg', hp'⟩ := List.mem_flatMap.1 hp'
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨q', hq', e⟩ := List.mem_map.1 hp'
      exact (group_inj hz (List.mem_range.1 hg) (cross_lt z hz q hq).2 hz' (List.mem_range.1 hg') (cross_lt z' hz' q' hq').2 (Prod.ext_iff.1 e).2.symm).1
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
    obtain ⟨z, hz, hp⟩ := List.mem_flatMap.1 hp'
    obtain ⟨g, -, hp⟩ := List.mem_flatMap.1 hp
    obtain ⟨q, hq, e⟩ := List.mem_map.1 hp
    have := (cross_lt z hz q hq).1
    simp only [Prod.mk.injEq] at e; omega
/-- The pairs of one group, from its first ciphertext. -/
def inner (z : ℕ) : List (ℕ × ℕ) := (List.range z).map (fun i => (i, i)) ++ crosses z
theorem count_nodup {l : List (ℕ × ℕ)} (h : l.Nodup) (a) : l.count a = if a ∈ l then 1 else 0 := by
  split_ifs with c; exacts [List.count_eq_one_of_mem h c, List.count_eq_zero_of_not_mem c]
theorem entries_eq (i j) : entries (x.pairs r) i j = (if (i, j) ∈ x.pairs r then 1 else 0) + if (j, i) ∈ x.pairs r then 1 else 0 := by
  simp only [entries, count_nodup nodup_pairs]
/-- A row in a group reads this group alone. -/
theorem entries_group {z g e} (hz : z ∈ [4, 3, 2]) (hg : g < x.count z) (he : e < z) (j) :
    entries (x.pairs r) (x.first z + z * g + e) j = ∑ e' ∈ range z, if j = x.first z + z * g + e' then entries (inner z) e e' else 0 := by
  have lt := (group_lt hz hg he).trans_le (groups_le (r := r))
  have key {a b} (ha : a < z) (hb : b < z) : (x.first z + z * g + a, x.first z + z * g + b) ∈ x.pairs r ↔ (a, b) ∈ inner z := by
    simp only [mem_pairs, inner, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq, add_right_inj]
    refine or_congr ⟨fun h => ⟨a, ha, rfl, h.2.symm⟩, fun ⟨_, _, c, d⟩ => ⟨(group_lt hz hg ha).trans_le groups_le, d.symm.trans c⟩⟩ ⟨fun ⟨z', hz', g', hg', q, hq, c, d⟩ => ?_, fun h => ⟨z, hz, g, hg, _, h, rfl, rfl⟩⟩
    have := cross_lt z' hz' q hq
    obtain ⟨rfl, rfl, rfl⟩ := group_inj hz hg ha hz' hg' (this.1.trans this.2) c
    rwa [show b = q.2 by omega]
  have nd : (inner z).Nodup := (by decide : ∀ z ∈ [4, 3, 2], (inner z).Nodup) z hz
  by_cases h : ∃ e' < z, j = x.first z + z * g + e'
  · obtain ⟨e', he', rfl⟩ := h
    rw [sum_eq_single_of_mem e' (mem_range.2 he') fun b _ ne => if_neg (by omega), if_pos rfl, entries_eq]
    simp only [key he he', key he' he, entries, count_nodup nd]
  · rw [sum_eq_zero fun b hb => if_neg fun q => h ⟨b, mem_range.1 hb, q⟩, entries_eq, if_neg, if_neg, add_zero] <;> intro q <;> rcases mem_pairs.1 q with ⟨-, b⟩ | ⟨z', hz', g', hg', p, hp, c⟩
    · exact h ⟨e, he, b.symm⟩
    · have := cross_lt z' hz' p hp
      obtain ⟨rfl, rfl, -⟩ := group_inj hz hg he hz' hg' this.2 (Prod.ext_iff.1 c).2
      exact h ⟨_, this.1.trans this.2, (Prod.ext_iff.1 c).1⟩
    · exact h ⟨e, he, b⟩
    · have := cross_lt z' hz' p hp
      obtain ⟨rfl, rfl, -⟩ := group_inj hz hg he hz' hg' (this.1.trans this.2) (Prod.ext_iff.1 c).1
      exact h ⟨_, this.2, (Prod.ext_iff.1 c).2⟩
theorem entries_single {i} (h : ¬ ∃ z ∈ [4, 3, 2], ∃ g < x.count z, ∃ e < z, i = x.first z + z * g + e) (j) : entries (x.pairs r) i j ≤ if j = i then 2 else 0 := by
  rw [entries_eq]
  by_cases e : j = i
  · rw [if_pos e]; split_ifs <;> omega
  rw [if_neg e, if_neg, if_neg] <;> intro q <;> rcases mem_pairs.1 q with ⟨-, b⟩ | ⟨z, hz, g, hg, p, hp, c⟩
  exacts [e b.symm, h ⟨z, hz, g, hg, _, (cross_lt z hz p hp).2, (Prod.ext_iff.1 c).2⟩, e b, h ⟨z, hz, g, hg, _, (cross_lt z hz p hp).1.trans (cross_lt z hz p hp).2, (Prod.ext_iff.1 c).1⟩]
theorem sum_group {z g e} (hz : z ∈ [4, 3, 2]) (hg : g < x.count z) (he : e < z) (f : ℕ → ℕ) :
    ∑ j ∈ range (x.cts r), entries (x.pairs r) (x.first z + z * g + e) j * f j = ∑ e' ∈ range z, entries (inner z) e e' * f (x.first z + z * g + e') := by
  simp only [entries_group hz hg he, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  rw [sum_eq_single_of_mem _ (mem_range.2 ((group_lt hz hg (mem_range.1 hb)).trans_le groups_le)) fun j _ ne => by rw [if_neg ne, zero_mul], if_pos rfl]
theorem sum_single {i} (h : ¬ ∃ z ∈ [4, 3, 2], ∃ g < x.count z, ∃ e < z, i = x.first z + z * g + e) (f : ℕ → ℕ) : ∑ j ∈ range (x.cts r), entries (x.pairs r) i j * f j ≤ 2 * f i := by
  refine (sum_le_sum fun j _ => Nat.mul_le_mul_right (f j) (entries_single h j)).trans ?_
  simp only [ite_mul, zero_mul, sum_ite_eq']; split_ifs <;> omega
/-- Rows of `B` sum to at most 5, and rows of `B²` to at most 23. -/
theorem rows_le (i) : ∑ j ∈ range (x.cts r), entries (x.pairs r) i j ≤ 5 ∧ rowSum (x.pairs r) (x.cts r) i ≤ 23 := by
  simp only [rowSum, ← mul_sum]
  by_cases h : ∃ z ∈ [4, 3, 2], ∃ g < x.count z, ∃ e < z, i = x.first z + z * g + e
  · obtain ⟨z, hz, g, hg, e, he, rfl⟩ := h
    have one {e} (he : e < z) := sum_group (r := r) hz hg he fun _ => 1
    simp only [mul_one] at one
    rw [one he, sum_group hz hg he, sum_congr rfl fun b hb => congrArg (entries (inner z) e b * ·) (one (mem_range.1 hb))]
    exact (by decide : ∀ z ∈ [4, 3, 2], ∀ e < z, ∑ b ∈ range z, entries (inner z) e b ≤ 5 ∧ ∑ b ∈ range z, entries (inner z) e b * ∑ c ∈ range z, entries (inner z) b c ≤ 23) z hz e he
  · have one := sum_single (r := r) h fun _ => 1
    simp only [mul_one] at one
    exact ⟨by omega, (sum_single h _).trans (by omega)⟩
theorem caps : Caps := fun _ _ => ⟨nodup_pairs, fun _ => pairs_lt, fun i => (rows_le i).2⟩

/-! ## Units -/
/-- A seat: the size of the group, the slot number and the ciphertext. -/
def InGroup (x : Shape) (y : ℕ × ℕ × ℕ) : Prop := y.1 ∈ [4, 3, 2] ∧ y.2.1 < 16384 * x.count y.1 ∧ y.2.2 < y.1
theorem seat_div (z q e) : x.seat z q e / 16384 = x.first z + z * (q / 16384) + e ∧ x.seat z q e % 16384 = q % 16384 := by unfold Shape.seat; omega
theorem InGroup.group {y} (h : InGroup x y) : y.2.1 / 16384 < x.count y.1 := by have := h.2.1; omega
theorem seat_inj {y y'} (h : InGroup x y) (h' : InGroup x y') (e : x.seat y.1 y.2.1 y.2.2 = x.seat y'.1 y'.2.1 y'.2.2) : y = y' := by
  have a := seat_div (x := x) y.1 y.2.1 y.2.2; have b := seat_div (x := x) y'.1 y'.2.1 y'.2.2
  obtain ⟨c, d, f⟩ := group_inj h.1 h.group h.2.2 h'.1 h'.group h'.2.2 (by omega)
  exact Prod.ext c (Prod.ext (by omega) f)
/-- The seats of steps 2 and 3. -/
def threeAt (x : Shape) (r : Request) (i e : ℕ) : ℕ × ℕ × ℕ := if i < 16384 * x.g₃ then (3, i, e) else (4, x.u₄ r + (i - 16384 * x.g₃), e)
def twoAt (x : Shape) (r : Request) (i e : ℕ) : ℕ × ℕ × ℕ := let j := i - 16384 * x.g₂; let left := 16384 * x.g₃ - x.u₃ r
  if i < 16384 * x.g₂ then (2, i, e) else if j < left then (3, x.u₃ r + j, e) else (4, x.u₄ r + (x.u₃ r - 16384 * x.g₃) + (j - left) / 2, (j - left) % 2 + 2 * e)
/-- A source in a unit: the size of the unit, its number among the units of this size, and the number of the source in it. -/
def member (x : Shape) (r : Request) (k i : ℕ) : Option (ℕ × ℕ × ℕ) :=
  if r.n + 3 ≤ i then (if x.h then some (3 + r.w.toNat, k, i - r.n - 3) else none)
  else if r.n ≤ i then (if x.l then some (3, (if x.h ∧ ¬ r.w then r.A else 0) + k, i - r.n) else none)
  else if x.c ∧ i < 2 then some (2, k, i) else if x.c ∧ half r.n ≤ i ∧ i < half r.n + 2 then some (2, r.A + k, i - half r.n) else none
def seatFor (x : Shape) (r : Request) (y : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := if y.1 = 4 then y else if y.1 = 3 then threeAt x r y.2.1 y.2.2 else twoAt x r y.2.1 y.2.2
def Counted (x : Shape) (r : Request) (y : ℕ × ℕ × ℕ) : Prop := y.2.2 < y.1 ∧ (y.1 = 4 ∧ y.2.1 < x.u₄ r ∨ y.1 = 3 ∧ y.2.1 < x.u₃ r ∨ y.1 = 2 ∧ y.2.1 < x.u₂ r)
def placeFor (x : Shape) (r : Request) (y : ℕ × ℕ × ℕ) : ℕ := x.seat (seatFor x r y).1 (seatFor x r y).2.1 (seatFor x r y).2.2
theorem unit_eq (k i) : x.unit r k i = (member x r k i).map (placeFor x r) := by
  simp only [Shape.unit, member]
  cases hw : r.w <;> split_ifs <;> first | rfl | contradiction | skip
  all_goals simp only [Option.map_some, placeFor, seatFor, Shape.three, Shape.two, threeAt, twoAt, Bool.toNat_false, Bool.toNat_true, add_zero, Nat.reduceEqDiff, if_true, if_false]
  all_goals split_ifs <;> rfl
theorem unit_none (k i) : x.unit r k i = none ↔ x.unit r 0 i = none := by
  simp only [Shape.unit]; split_ifs <;> simp
theorem member_counted {k i y} (hk : k < r.A) (hi : i < sources r.n r.w) (h : member x r k i = some y) : Counted x r y := by
  simp only [member, sources] at h hi
  simp only [Counted, Shape.u₄, Shape.u₃, Shape.u₂]
  cases hw : r.w <;> split_ifs at h <;> cases h <;> simp_all <;> omega
theorem member_inj (n4 : 4 ≤ r.n) {k i k' i' y} (hk : k < r.A) (hk' : k' < r.A) (h : member x r k i = some y) (h' : member x r k' i' = some y) : k = k' ∧ i = i' := by
  have H : 2 ≤ half r.n := by unfold half; omega
  simp only [member] at h h'
  cases hw : r.w <;> split_ifs at h <;> cases h <;> split_ifs at h' <;> simp_all <;> omega
theorem Counted.seated (ok : x.Accepted r) {y} (h : Counted x r y) : InGroup x (seatFor x r y) := by
  obtain ⟨-, -, -, -, -, -, u⟩ := ok
  obtain ⟨z, i, e⟩ := y
  obtain ⟨a, ⟨rfl, b⟩ | ⟨rfl, b⟩ | ⟨rfl, b⟩⟩ := h <;> simp only [seatFor, threeAt, twoAt, Nat.reduceEqDiff, if_true, if_false] at a b ⊢ <;> (try split_ifs) <;>
    simp [InGroup, Shape.count] <;> omega
theorem seatFor_inj {y y'} (h : Counted x r y) (h' : Counted x r y') (e : seatFor x r y = seatFor x r y') : y = y' := by
  obtain ⟨z, i, a⟩ := y; obtain ⟨z', i', a'⟩ := y'
  obtain ⟨c, ⟨rfl, b⟩ | ⟨rfl, b⟩ | ⟨rfl, b⟩⟩ := h <;> obtain ⟨c', ⟨rfl, b'⟩ | ⟨rfl, b'⟩ | ⟨rfl, b'⟩⟩ := h' <;>
    simp only [seatFor, threeAt, twoAt, Nat.reduceEqDiff, if_true, if_false] at c b c' b' e <;> (try split_ifs at e) <;> simp only [Prod.mk.injEq, Nat.reduceEqDiff, false_and, true_and] at e ⊢ <;> omega
/-- Two sources of one unit lie in one slot, on a cross of their group. -/
theorem seatFor_cross (ok : x.Accepted r) {z i a b} (h : Counted x r (z, i, a)) (h' : Counted x r (z, i, b)) (hab : (a, b) ∈ crosses z) :
    (placeFor x r (z, i, a) / 16384, placeFor x r (z, i, b) / 16384) ∈ x.pairs r ∧ placeFor x r (z, i, a) % 16384 = placeFor x r (z, i, b) % 16384 := by
  have s := h.seated ok
  have key : (seatFor x r (z, i, b)).1 = (seatFor x r (z, i, a)).1 ∧ (seatFor x r (z, i, b)).2.1 = (seatFor x r (z, i, a)).2.1 ∧
      ((seatFor x r (z, i, a)).2.2, (seatFor x r (z, i, b)).2.2) ∈ crosses (seatFor x r (z, i, a)).1 := by
    obtain ⟨-, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := h <;> simp only [seatFor, threeAt, twoAt, Nat.reduceEqDiff, if_true, if_false] <;> (try split_ifs) <;>
      simp [crosses, twos] at hab ⊢ <;> omega
  simp only [placeFor, seat_div, key.1, key.2.1, and_true]
  exact mem_pairs.2 (.inr ⟨_, s.1, _, s.group, _, key.2.2, rfl⟩)

/-! ## The other values -/
/-- A unit took the place. -/
def Taken (x : Shape) (r : Request) (p : ℕ) : Prop := ∃ k < r.A, ∃ i < sources r.n r.w, x.unit r k i = some p
theorem mem_free {p} : p ∈ x.free r ↔ p < 16384 * x.cts r ∧ ¬ Taken x r p := by simp only [Shape.free, List.mem_filter, List.mem_range, decide_eq_true_eq, Taken]
theorem nodup_free : (x.free r).Nodup := List.nodup_range.filter _
theorem nodup_others : (x.others r).Nodup := by
  refine List.Nodup.append (List.Nodup.append ((List.nodup_range.filter _).map fun _ _ e => Value.source.inj e) (List.nodup_range.map fun _ _ e => Value.mask.inj e) ?_) (List.nodup_singleton _) ?_ <;>
    simp [List.disjoint_left]
  rintro _ _ _ _ rfl _ _ ⟨⟩
theorem room_free : r.A * (x.others r).length ≤ (x.free r).length := by
  classical
  let U := (range (sources r.n r.w)).filter fun i => ¬ x.unit r 0 i = none
  have a : (x.others r).length + #U = slots r.n r.w x := by
    have := card_filter_add_card_filter_not (s := range (sources r.n r.w)) fun i => x.unit r 0 i = none
    have e : ((List.range (sources r.n r.w)).filter (x.unit r 0 · = none)).length = #((range (sources r.n r.w)).filter fun i => x.unit r 0 i = none) := rfl
    simp only [Shape.others, List.length_append, List.length_map, List.length_range, List.length_singleton, slots, e, card_range, U] at this ⊢
    omega
  have b : #((range (16384 * x.cts r)).filter (Taken x r)) ≤ r.A * #U := by
    rw [← card_range r.A, ← card_product]
    refine card_le_card_of_surjOn (fun y => (x.unit r y.1 y.2).getD 0) fun p hp => ?_
    obtain ⟨k, hk, i, hi, e⟩ := (mem_filter.1 hp).2
    exact ⟨(k, i), mem_coe.2 (mem_product.2 ⟨mem_range.2 hk, mem_filter.2 ⟨mem_range.2 hi, fun q => by rw [(unit_none k i).2 q] at e; cases e⟩⟩), by simp only [e, Option.getD_some]⟩
  have c : (x.free r).length = #((range (16384 * x.cts r)).filter fun p => ¬ Taken x r p) := by
    rw [← List.toFinset_card_of_nodup nodup_free]; exact congrArg card (Finset.ext fun p => by simp [mem_free])
  have d := card_filter_add_card_filter_not (s := range (16384 * x.cts r)) (Taken x r)
  have e : (r.A * slots r.n r.w x + 16383) / 16384 ≤ x.cts r := le_max_left ..
  rw [card_range] at d
  rw [← a, mul_add] at e
  omega
/-- A value lies in a unit, or at its number among the free places. -/
theorem place_cases {k a} (hk : k < r.A) (ha : Has r.n r.w x a) : (∃ i y, a = source i ∧ member x r k i = some y ∧ x.place r k a = placeFor x r y) ∨
    ∃ j < (x.others r).length, (x.others r)[j]? = some a ∧ (x.free r)[k * (x.others r).length + j]? = some (x.place r k a) := by
  have other (m : a ∈ x.others r) (e : x.place r k a = (x.free r).getD (k * (x.others r).length + (x.others r).idxOf a) 0) :
      ∃ j < (x.others r).length, (x.others r)[j]? = some a ∧ (x.free r)[k * (x.others r).length + j]? = some (x.place r k a) := by
    have lt := List.idxOf_lt_length_of_mem m
    have : k * (x.others r).length + (x.others r).idxOf a < (x.free r).length := by
      have := Nat.mul_le_mul_right (x.others r).length (Nat.succ_le_of_lt hk)
      have := room_free (x := x) (r := r); rw [Nat.succ_mul] at *; omega
    exact ⟨_, lt, by rw [List.getElem?_eq_getElem lt, List.getElem_idxOf], by rw [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; rfl⟩
  rcases a with i | m | _
  · rcases e : member x r k i with _ | y
    · have n : x.unit r k i = none := by rw [unit_eq, e]; rfl
      exact .inr (other (by simpa [Shape.others, (unit_none k i).1 n, Has] using ha) (by simp only [Shape.place, n, Option.getD_none]))
    · exact .inl ⟨i, y, rfl, e, by simp only [Shape.place, unit_eq, e, Option.map_some, Option.getD_some]⟩
  · exact .inr (other (by simpa [Shape.others, Has] using ha) rfl)
  · exact .inr (other (by simp [Shape.others]) rfl)
theorem place_lt (ok : x.Accepted r) {k a} (hk : k < r.A) (ha : Has r.n r.w x a) : x.place r k a < 16384 * x.cts r := by
  rcases place_cases hk ha with ⟨i, y, rfl, m, e⟩ | ⟨j, -, -, e⟩
  · have s := (member_counted hk ha m).seated ok
    have := (group_lt s.1 s.group s.2.2).trans_le (groups_le (r := r))
    rw [e, placeFor, Shape.seat]; omega
  · exact (mem_free.1 (List.mem_of_getElem? e)).1
theorem place_inj (ok : x.Accepted r) {k k' a b} (hk : k < r.A) (hk' : k' < r.A) (ha : Has r.n r.w x a) (hb : Has r.n r.w x b) (e : x.place r k a = x.place r k' b) : k = k' ∧ a = b := by
  have clash {k k' i y b} (hk : k < r.A) (ha : Has r.n r.w x (source i)) (m : member x r k i = some y) {j} (f : (x.free r)[j]? = some (x.place r k' b)) : placeFor x r y ≠ x.place r k' b :=
    fun q => (mem_free.1 (List.mem_of_getElem? f)).2 ⟨k, hk, i, ha, by rw [unit_eq, m, ← q]; rfl⟩
  rcases place_cases hk ha with ⟨i, y, rfl, m, p⟩ | ⟨j, lt, o, f⟩ <;> rcases place_cases hk' hb with ⟨i', y', rfl, m', p'⟩ | ⟨j', lt', o', f'⟩
  · have c := member_counted hk ha m; have c' := member_counted hk' hb m'
    obtain rfl := seatFor_inj c c' (seat_inj (c.seated ok) (c'.seated ok) (p.symm.trans (e.trans p')))
    exact (member_inj ok.2.1 hk hk' m m').imp_right (congrArg _)
  · exact absurd (p.symm.trans e) (clash hk ha m f')
  · exact absurd (p'.symm.trans e.symm) (clash hk' hb m' f)
  · have i := (List.getElem?_inj (List.getElem?_eq_some_iff.1 f).1 nodup_free).1 (f.trans (e ▸ f'.symm))
    obtain rfl : j = j' := by simpa only [Nat.mul_add_mod', Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt lt'] using congrArg (· % (x.others r).length) i
    exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt lt) (Nat.add_right_cancel i), Option.some.inj (o.symm.trans o')⟩
theorem spot_val (ok : x.Accepted r) {k a} (hk : k < r.A) (ha : Has r.n r.w x a) : (x.spot r k a).1.val = x.place r k a / 16384 ∧ x.place r k a / 16384 < x.cts r := by
  have := place_lt ok hk ha; have := ok.2.2.2.2.1
  exact ⟨Nat.mod_eq_of_lt (by omega), by omega⟩
theorem spot_inj (ok : x.Accepted r) {k k' a b} (hk : k < r.A) (hk' : k' < r.A) (ha : Has r.n r.w x a) (hb : Has r.n r.w x b) (e : x.spot r k a = x.spot r k' b) : k = k' ∧ a = b := by
  have c := (spot_val ok hk ha).1; have d := (spot_val ok hk' hb).1
  have f : x.place r k a % 16384 = x.place r k' b % 16384 := congrArg (·.2.val) e
  rw [e] at c
  exact place_inj ok hk hk' ha hb (by omega)
theorem distinct : Distinct := fun _ _ ok => ⟨fun _ hk _ => place_lt ok hk, fun _ hk _ hk' _ _ => spot_inj ok hk hk'⟩

/-! ## Products -/
/-- Two values whose product has a cell: a value with itself, or two sources under Cross. -/
def Paired (r : Request) (x : Shape) (a b : Value) : Prop := Has r.n r.w x a ∧ b = a ∨ ∃ u i j, (u, [i, j]) ∈ born r.n r.w x ∧ a = source i ∧ b = source j
theorem Reads.paired {a b} (h : Reads r.n r.w x a b) : Paired r x a b := h.imp_left fun ⟨_, hm, e, e'⟩ => ⟨e ▸ hm, e'⟩
/-- Two sources under Cross lie in one unit, on a cross. -/
theorem born_cross (n4 : 4 ≤ r.n) {u i j} (h : (u, [i, j]) ∈ born r.n r.w x) (k) : i < j ∧ j < sources r.n r.w ∧
    ∃ z q a b, member x r k i = some (z, q, a) ∧ member x r k j = some (z, q, b) ∧ (a, b) ∈ crosses z := by
  simp only [born, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, List.mem_ite_nil_right] at h
  rcases h with ((((⟨a, ha, -, e⟩ | h) | ⟨_, _, _, e⟩) | ⟨_, _, _, e⟩) | ⟨c, p, hp, -, e⟩) | ⟨c, p, hp, -, e⟩
  · split_ifs at e with c
    swap; · cases e
    obtain ⟨rfl, rfl⟩ : a - 1 = i ∧ a = j := by simpa using e
    have H : 2 ≤ half r.n ∧ half r.n + 2 ≤ r.n := by unfold half; omega
    refine ⟨by omega, by unfold sources; omega, ?_⟩
    rcases c.2 with rfl | rfl
    · exact ⟨2, k, 0, 1, by simp [member, c.1]; omega, by simp [member, c.1]; omega, by decide⟩
    · refine ⟨2, r.A + k, 0, 1, ?_, ?_, by decide⟩ <;> rw [member, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨c.1, by omega, by omega⟩] <;> simp
  · simp at h
  · cases e
  · cases e
  · obtain ⟨rfl, rfl⟩ : r.n + p.1 = i ∧ r.n + p.2 = j := by simpa using e
    have := cross_lt 3 (by decide) p hp
    refine ⟨by omega, by unfold sources; omega, 3, (if x.h ∧ ¬ r.w then r.A else 0) + k, p.1, p.2, ?_, ?_, hp⟩ <;> rw [member, if_neg (by omega), if_pos (by omega), if_pos c] <;> simp
  · obtain ⟨rfl, rfl⟩ : r.n + 3 + p.1 = i ∧ r.n + 3 + p.2 = j := by simpa using e
    have := cross_lt (3 + r.w.toNat) (by cases r.w <;> decide) p hp
    refine ⟨by omega, by unfold sources; omega, 3 + r.w.toNat, k, p.1, p.2, ?_, ?_, hp⟩ <;> rw [member, if_pos (by omega), if_pos c] <;> simp <;> omega
theorem Paired.has (ok : x.Accepted r) {a b} (h : Paired r x a b) : Has r.n r.w x a ∧ Has r.n r.w x b := by
  obtain ⟨h, rfl⟩ | ⟨u, i, j, h, rfl, rfl⟩ := h
  · exact ⟨h, h⟩
  · have := born_cross ok.2.1 h 0
    exact ⟨this.1.trans this.2.1, this.2.1⟩
theorem place_pair (ok : x.Accepted r) {k a b} (hk : k < r.A) (h : Paired r x a b) :
    (x.place r k a / 16384, x.place r k b / 16384) ∈ x.pairs r ∧ x.place r k a % 16384 = x.place r k b % 16384 := by
  obtain ⟨h, rfl⟩ | ⟨u, i, j, h, rfl, rfl⟩ := h
  · exact ⟨mem_pairs.2 (.inl ⟨(spot_val ok hk h).2, rfl⟩), rfl⟩
  · obtain ⟨lt, hj, z, q, a, b, m, m', c⟩ := born_cross ok.2.1 h k
    simp only [Shape.place, unit_eq, m, m', Option.map_some, Option.getD_some]
    exact seatFor_cross ok (member_counted hk (lt.trans hj) m) (member_counted hk hj m') c
theorem product_exact (ok : x.Accepted r) (G) {k a b} (hk : k < r.A) (h : Paired r x a b) : (x.product r k a b).1.val < (x.pairs r).length ∧
    ∀ val, ((onSquares r x).layout True G).exact val (.inr (x.product r k a b)) = val (x.spot r k a) * val (x.spot r k b) := by
  obtain ⟨m, s⟩ := place_pair ok hk h
  have l := List.idxOf_lt_length_of_mem m
  have v : (x.product r k a b).1.val = (x.pairs r).idxOf (x.place r k a / 16384, x.place r k b / 16384) := Nat.mod_eq_of_lt (l.trans_le ok.2.2.2.2.2.1)
  refine ⟨v.trans_lt l, fun val => ?_⟩
  have g : ((onSquares r x).layout True G).pairs.getD (x.product r k a b).1 0 = ((x.spot r k a).1, (x.spot r k b).1) := by
    simp only [Pool.layout, if_true, onSquares]
    rw [v, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem l, List.getElem_idxOf]
    rfl
  have s' : (x.spot r k a).2 = (x.spot r k b).2 := Fin.ext s
  show val ((((onSquares r x).layout True G).pairs.getD (x.product r k a b).1 0).1, (x.spot r k a).2) *
    val ((((onSquares r x).layout True G).pairs.getD (x.product r k a b).1 0).2, (x.spot r k a).2) = _
  rw [g]
  exact congrArg (fun c => val (x.spot r k a) * val ((x.spot r k b).1, c)) s'
theorem products : Products := fun _ _ G ok _ hk _ _ h => product_exact ok G hk (h.elim Reads.paired fun ⟨_, hi, e, e'⟩ => .inl ⟨e ▸ hi, e'⟩)
/-- The cell of a square holds no other product. -/
theorem product_inj (ok : x.Accepted r) {k k' a b c} (hk : k < r.A) (hk' : k' < r.A) (h : Paired r x a b) (hc : Has r.n r.w x c) (e : x.product r k a b = x.product r k' c c) :
    k = k' ∧ a = c ∧ b = c := by
  have eq (val : Spot → Fp) : val (x.spot r k' c) * val (x.spot r k' c) = val (x.spot r k a) * val (x.spot r k b) := by
    rw [← (product_exact ok ⟨0, 0, 0, 0, 0, ∅, 0, 0, 0⟩ hk h).2, e, (product_exact ok _ hk' (.inl ⟨hc, rfl⟩)).2]
  have := eq (Pi.single (x.spot r k' c) 1)
  simp only [Pi.single_apply, if_true, mul_one] at this
  split_ifs at this with p q
  · exact ⟨(spot_inj ok hk hk' (h.has ok).1 hc p).1, (spot_inj ok hk hk' (h.has ok).1 hc p).2, (spot_inj ok hk hk' (h.has ok).2 hc q).2⟩
  all_goals simp at this

end Glaze.Game.Joined.OnEngine.Squares
