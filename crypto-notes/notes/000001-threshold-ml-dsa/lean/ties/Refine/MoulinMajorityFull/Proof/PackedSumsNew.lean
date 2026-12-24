import Refine.MoulinMajorityFull.Proof.PackedSumsCalls
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full

theorem range_map_set (N k : ℕ) (f : ℕ → Bool) :
    ((List.range N).map f).set k true = (List.range N).map (fun x => f x || decide (x = k)) := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_set, List.getElem_map, List.getElem_range]
    by_cases h : k = n
    · subst h; simp
    · simp [h, Ne.symm h]

def marked (seats : List U8) (tells : List U8) (r key s x : ℕ) : Bool :=
  decide (x / r = key ∧ ∃ t < s, ∃ h : t < tells.length, seats.idxOf tells[t] = x % r)

theorem marked_succ (seats tells : List U8) (r key s : ℕ) (hs : s < tells.length) (hp : seats.idxOf tells[s] < r) (y : ℕ) :
    marked seats tells r key (s + 1) y = (marked seats tells r key s y || decide (y = key * r + seats.idxOf tells[s])) := by
  unfold marked
  rw [← Bool.decide_or, decide_eq_decide]
  have hr : 0 < r := by omega
  constructor
  · rintro ⟨h1, t, ht, htl, e⟩
    by_cases hts : t < s
    · exact Or.inl ⟨h1, t, hts, htl, e⟩
    · have : t = s := by omega
      subst this
      right
      rw [← h1, e]; exact (Nat.div_add_mod' y r).symm
  · rintro (⟨h1, t, ht, htl, e⟩ | e)
    · exact ⟨h1, t, by omega, htl, e⟩
    · refine ⟨?_, s, by omega, hs, ?_⟩
      · rw [e, Nat.add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hp, Nat.zero_add]
      · rw [e, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]

theorem sums_new_inner_spec (seats : Slice U8) (hs : seats.val.Nodup) (d r g0 i : Usize) (hr : r.val = seats.val.length)
    (hi : i.val < d.val) (hg : g0.val < r.val) (hmax : r.val * d.val * r.val ≤ Usize.max)
    (tells : alloc.vec.Vec U8) (hsub : ∀ x ∈ tells.val, x ∈ seats.val) (A : ℕ → Bool) (it : core.ops.range.Range Usize)
    (v : alloc.vec.Vec Bool) (h1 : it.start.val ≤ tells.val.length) (h2 : it.end.val = tells.val.length)
    (h3 : v.val = (List.range (r.val * d.val * r.val)).map
      (fun x => A x || marked seats.val tells.val r.val (d.val * g0.val + i.val) it.start.val x)) :
    packed.sums.Layout.new_loop0_loop0_loop0 it seats d r v g0 i tells ⦃ v' => v'.val =
      (List.range (r.val * d.val * r.val)).map
        (fun x => A x || marked seats.val tells.val r.val (d.val * g0.val + i.val) tells.val.length x) ⦄ := by
  unfold packed.sums.Layout.new_loop0_loop0_loop0
  refine loop.spec_decr_nat (fun x => tells.val.length - x.1.start.val)
    (fun x => x.1.start.val ≤ tells.val.length ∧ x.1.end.val = tells.val.length ∧
      x.2.val = (List.range (r.val * d.val * r.val)).map
        (fun y => A y || marked seats.val tells.val r.val (d.val * g0.val + i.val) x.1.start.val y)) _ _ _ ?_ ⟨h1, h2, h3⟩
  rintro ⟨it', w⟩ ⟨a1, a2, a3⟩
  unfold packed.sums.Layout.new_loop0_loop0_loop0.body
  dsimp only at *
  by_cases hlt : it'.start.val < it'.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec it' hlt as ⟨o, it'', ho, hs', he⟩
    subst ho
    simp only []
    have hl : it'.start.val < tells.val.length := by omega
    have hmem : tells.val[it'.start.val] ∈ seats.val := hsub _ (List.getElem_mem hl)
    have hpl : seats.val.idxOf tells.val[it'.start.val] < r.val := by rw [hr]; exact List.idxOf_lt_length_iff.2 hmem
    have hd0 : d.val * g0.val + i.val < d.val * r.val := by nlinarith
    have b1 : d.val * g0.val ≤ Usize.max := by nlinarith
    have b2 : d.val * g0.val + i.val ≤ Usize.max := by nlinarith
    have b3 : (d.val * g0.val + i.val) * r.val + r.val ≤ r.val * d.val * r.val := by nlinarith
    have b4 : (d.val * g0.val + i.val) * r.val ≤ Usize.max := by nlinarith
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step with sums_place_spec seats hs i4 as ⟨i5, hi5⟩
    have hi5' : i5.val = seats.val.idxOf tells.val[it'.start.val] := by rw [hi5, hi4, if_pos hmem]
    have b5 : i3.val + i5.val < r.val * d.val * r.val := by rw [hi5', hi3, hi2, hi1]; omega
    step as ⟨i6, hi6⟩
    step as ⟨old, back, hold, hback⟩
    · have e := congrArg List.length a3
      simp only [List.length_map, List.length_range] at e
      simp only [alloc.vec.Vec.length]; omega
    refine ⟨by omega, by rw [he]; omega, ?_, by omega⟩
    rw [hback, alloc.vec.Vec.set_val_eq, a3, range_map_set, hs']
    congr 1; funext x
    rw [marked_succ _ _ _ _ _ hl hpl, Bool.or_assoc, hi6, hi5', hi3, hi2, hi1]
  · step with core.iter.range.IteratorRange.next_Usize_none_spec it' (by omega) as ⟨o, it'', ho, hr'⟩
    subst ho
    simp only [spec_ok]
    rw [a3, show it'.start.val = tells.val.length by omega]

def cell (seats dealers : List U8) (dg : ℕ) (x : ℕ) : Bool :=
  let r := seats.length; let d := dealers.length
  decide (seats.getD (x % r) 0#u8 ∈ toldB seats dg (x / r / d) (dealers.getD (x / r % d) 0#u8))

theorem toldB_sub (seats : List U8) (dg g : ℕ) (d : U8) : ∀ x ∈ toldB seats dg g d, x ∈ seats := by
  intro x hx
  unfold toldB at hx
  dsimp only at hx
  have hO : ∀ y ∈ (seats.rotate g).take (seats.length - dg - 1), y ∈ seats := fun y hy =>
    List.mem_rotate.1 (List.mem_of_mem_take hy)
  split_ifs at hx with h1 h2
  · exact hO x (List.mem_of_mem_filter hx)
  · exact hO x (List.mem_of_mem_drop hx)
  · exact hO x hx

theorem marked_full (seats tells : List U8) (hs : seats.Nodup) (hsub : ∀ x ∈ tells, x ∈ seats) (r key x : ℕ)
    (hr : r = seats.length) (hx : x % r < r) :
    marked seats tells r key tells.length x = decide (x / r = key ∧ seats.getD (x % r) 0#u8 ∈ tells) := by
  unfold marked
  rw [decide_eq_decide]
  apply and_congr_right; intro _
  have hget : seats.getD (x % r) 0#u8 = seats[x % r]'(by omega) := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show x % r < seats.length by omega)]
  rw [hget]
  constructor
  · rintro ⟨t, ht, htl, e⟩
    have hm := hsub _ (List.getElem_mem htl)
    have : seats[x % r]'(by omega) = tells[t] := by
      have := List.getElem_idxOf (List.idxOf_lt_length_iff.2 hm)
      simp only [e] at this
      exact this
    rw [this]; exact List.getElem_mem htl
  · intro hm
    obtain ⟨t, htl, e⟩ := List.getElem_of_mem hm
    refine ⟨t, htl, htl, ?_⟩
    rw [e]
    have := List.get_idxOf hs ⟨x % r, by omega⟩
    simpa [List.get_eq_getElem] using this

theorem div_mod_of_key {d g0 i y : ℕ} (hi : i < d) (hy : y = d * g0 + i) : y / d = g0 ∧ y % d = i := by
  subst hy
  have hd : 0 < d := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hi, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

theorem sums_new_middle_spec (dealers seats : Slice U8) (hs : seats.val.Nodup) (degree d r g0 : Usize)
    (hd : d.val = dealers.val.length) (hr : r.val = seats.val.length) (hg : g0.val < r.val)
    (hmax : r.val * d.val * r.val ≤ Usize.max) (hdeg : degree.val + 1 ≤ Usize.max) (hgs : g0.val + seats.val.length ≤ Usize.max)
    (A : ℕ → Bool) (it : core.ops.range.Range Usize) (v : alloc.vec.Vec Bool) (h1 : it.start.val ≤ d.val) (h2 : it.end = d)
    (h3 : v.val = (List.range (r.val * d.val * r.val)).map (fun x => A x ||
      (decide (d.val * g0.val ≤ x / r.val ∧ x / r.val < d.val * g0.val + it.start.val) && cell seats.val dealers.val degree.val x))) :
    packed.sums.Layout.new_loop0_loop0 it dealers seats degree d r v g0 ⦃ v' => v'.val =
      (List.range (r.val * d.val * r.val)).map (fun x => A x ||
        (decide (d.val * g0.val ≤ x / r.val ∧ x / r.val < d.val * g0.val + d.val) && cell seats.val dealers.val degree.val x)) ⦄ := by
  unfold packed.sums.Layout.new_loop0_loop0
  refine loop.spec_decr_nat (fun x => d.val - x.1.start.val)
    (fun x => x.1.start.val ≤ d.val ∧ x.1.end = d ∧ x.2.val = (List.range (r.val * d.val * r.val)).map (fun y => A y ||
      (decide (d.val * g0.val ≤ y / r.val ∧ y / r.val < d.val * g0.val + x.1.start.val) &&
        cell seats.val dealers.val degree.val y))) _ _ _ ?_ ⟨h1, h2, h3⟩
  rintro ⟨it', w⟩ ⟨a1, a2, a3⟩
  unfold packed.sums.Layout.new_loop0_loop0.body
  dsimp only at *
  by_cases hl : it'.start.val < it'.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec it' hl as ⟨o, it'', ho, hs', he⟩
    subst ho
    simp only []
    have hi : it'.start.val < d.val := by rw [a2] at hl; exact hl
    step as ⟨dl, hdl⟩
    step with sums_told_spec seats degree dl g0 hdeg hgs as ⟨tells, htells⟩
    have hsub : ∀ x ∈ tells.val, x ∈ seats.val := by rw [htells]; exact toldB_sub _ _ _ _
    step with sums_new_inner_spec seats hs d r g0 it'.start hr hi hg hmax tells hsub
      (fun x => A x || (decide (d.val * g0.val ≤ x / r.val ∧ x / r.val < d.val * g0.val + it'.start.val) &&
        cell seats.val dealers.val degree.val x)) { start := 0#usize, «end» := alloc.vec.Vec.len tells } w
        (by simp) (by simp) (by rw [a3]; congr 1; funext x; simp [marked]) as ⟨w', hw'⟩
    refine ⟨by omega, by rw [he, a2], ?_, by omega⟩
    rw [hw', hs']
    congr 1; funext x
    have hr0 : 0 < r.val := by omega
    rw [marked_full seats.val tells.val hs hsub r.val _ x hr (Nat.mod_lt _ hr0)]
    by_cases hk : x / r.val = d.val * g0.val + it'.start.val
    · obtain ⟨hq, hm⟩ := div_mod_of_key hi hk
      have hc : cell seats.val dealers.val degree.val x = decide (seats.val.getD (x % r.val) 0#u8 ∈ tells.val) := by
        unfold cell
        simp only [← hr, ← hd, hq, hm, htells, hdl, List.getD_eq_getElem _ _ (show it'.start.val < dealers.val.length by omega)]
      rw [hc]
      simp [hk]
    · have e : (x / r.val < d.val * g0.val + (it'.start.val + 1)) ↔ (x / r.val < d.val * g0.val + it'.start.val) := by omega
      simp [hk, e]
  · step with core.iter.range.IteratorRange.next_Usize_none_spec it' (by omega) as ⟨o, it'', ho, hr'⟩
    subst ho
    simp only [spec_ok]
    rw [a3, show it'.start.val = d.val by rw [a2] at hl; omega]

theorem sums_new_outer_spec (dealers seats : Slice U8) (hs : seats.val.Nodup) (degree d r : Usize)
    (hd : d.val = dealers.val.length) (hr : r.val = seats.val.length)
    (hmax : r.val * d.val * r.val ≤ Usize.max) (hdeg : degree.val + 1 ≤ Usize.max) (hgs : 2 * seats.val.length ≤ Usize.max)
    (it : core.ops.range.Range Usize) (v : alloc.vec.Vec Bool) (h1 : it.start.val ≤ r.val) (h2 : it.end = r)
    (h3 : v.val = (List.range (r.val * d.val * r.val)).map (fun x =>
      decide (x / r.val < d.val * it.start.val) && cell seats.val dealers.val degree.val x)) :
    packed.sums.Layout.new_loop0 it dealers seats degree d r v ⦃ v' => v'.val =
      (List.range (r.val * d.val * r.val)).map (cell seats.val dealers.val degree.val) ⦄ := by
  unfold packed.sums.Layout.new_loop0
  refine loop.spec_decr_nat (fun x => r.val - x.1.start.val)
    (fun x => x.1.start.val ≤ r.val ∧ x.1.end = r ∧ x.2.val = (List.range (r.val * d.val * r.val)).map (fun y =>
      decide (y / r.val < d.val * x.1.start.val) && cell seats.val dealers.val degree.val y)) _ _ _ ?_ ⟨h1, h2, h3⟩
  rintro ⟨it', w⟩ ⟨a1, a2, a3⟩
  unfold packed.sums.Layout.new_loop0.body
  dsimp only at *
  by_cases hl : it'.start.val < it'.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec it' hl as ⟨o, it'', ho, hs', he⟩
    subst ho
    simp only []
    have hg : it'.start.val < r.val := by rw [a2] at hl; exact hl
    step with sums_new_middle_spec dealers seats hs degree d r it'.start hd hr hg hmax hdeg (by omega)
      (fun x => decide (x / r.val < d.val * it'.start.val) && cell seats.val dealers.val degree.val x)
      { start := 0#usize, «end» := d } w (by simp) rfl
      (by rw [a3]; congr 1; funext x; simp) as ⟨w', hw'⟩
    refine ⟨by omega, by rw [he, a2], ?_, by omega⟩
    rw [hw', hs']
    congr 1; funext x
    have e : x / r.val < d.val * (it'.start.val + 1) ↔ x / r.val < d.val * it'.start.val ∨
        (d.val * it'.start.val ≤ x / r.val ∧ x / r.val < d.val * it'.start.val + d.val) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    by_cases h0 : x / r.val < d.val * it'.start.val
    · have : x / r.val < d.val * (it'.start.val + 1) := e.2 (Or.inl h0)
      simp [h0, this]
    · by_cases h4 : d.val * it'.start.val ≤ x / r.val ∧ x / r.val < d.val * it'.start.val + d.val
      · have : x / r.val < d.val * (it'.start.val + 1) := e.2 (Or.inr h4)
        simp [h0, h4, this]
      · have : ¬ x / r.val < d.val * (it'.start.val + 1) := fun h => (e.1 h).elim h0 h4
        simp [h0, h4, this]
  · step with core.iter.range.IteratorRange.next_Usize_none_spec it' (by omega) as ⟨o, it'', ho, hr'⟩
    subst ho
    simp only [spec_ok]
    rw [a3, show it'.start.val = r.val by rw [a2] at hl; omega]
    apply List.map_congr_left
    intro x hx
    rw [List.mem_range] at hx
    have hr0 : 0 < r.val := by
      rcases Nat.eq_zero_or_pos r.val with h | h
      · simp [h] at hx
      · exact h
    have : x / r.val < d.val * r.val := by
      rw [Nat.div_lt_iff_lt_mul hr0]; calc x < r.val * d.val * r.val := hx
        _ = d.val * r.val * r.val := by ring
    simp [this]
end Refine.MoulinMajorityFull.Packed
