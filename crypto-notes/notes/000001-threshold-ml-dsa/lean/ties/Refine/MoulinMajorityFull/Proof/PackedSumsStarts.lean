import Refine.MoulinMajorityFull.Proof.PackedSumsCalls
open MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full

theorem layout_turns_of (lay : packed.sums.Layout) {r wd ct : ℕ} (hs : lay.parties.val.length = r) (hw : lay.width.val = wd)
    (hc : lay.count.val = ct) (hr : 0 < r) (g0 : Usize) :
    lay.turns g0 ⦃ x => x.val = turnsN r (dealingsN wd ct) g0.val ⦄ := by
  unfold packed.sums.Layout.turns
  have hD : lay.dealings ⦃ x => x.val = dealingsN wd ct ⦄ := by
    unfold packed.sums.Layout.dealings
    split
    · rename_i hz
      have : wd = 0 := by rw [← hw, hz]; rfl
      simp [dealingsN, this]
    · rename_i hz
      have hw0 : 0 < lay.width.val := by
        have : lay.width.val ≠ 0 := fun e => hz (UScalar.eq_of_val_eq (by simpa using e))
        omega
      step with Check.div_ceil_spec lay.count lay.width hw0 as ⟨q, hq⟩
      rw [hq, hc, hw]
      simp [dealingsN, show wd ≠ 0 by rw [← hw]; omega]
  step with hD as ⟨D, hD'⟩
  split
  · simp [turnsN, show dealingsN wd ct ≤ g0.val by scalar_tac]
  · step as ⟨i, hi⟩
    have hr' : 0 < (alloc.vec.Vec.len lay.parties).val := by simp [hs]; exact hr
    step with Check.div_ceil_spec i (alloc.vec.Vec.len lay.parties) hr' as ⟨q, hq⟩
    rw [hq, hi]
    simp [turnsN, hs, show ¬ dealingsN wd ct ≤ g0.val by scalar_tac, hD']

theorem usize64 (hw : System.Platform.numBits = 64) : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, hw]

theorem sums_starts_inner_spec (hw64 : System.Platform.numBits = 64) (degree width count d r : Usize)
    (v v1 : alloc.vec.Vec U8) (v2 : alloc.vec.Vec Bool) (v3 : alloc.vec.Vec Usize) (i j : Usize)
    (hr : v1.val.length = r.val) (hr0 : 0 < r.val) (hi : i.val < d.val) (hj : j.val < r.val) (f : ℕ → Bool)
    (hv2 : v2.val = (List.range (r.val * d.val * r.val)).map f) (hsm : r.val ≤ 128 ∧ d.val ≤ 128)
    (base : ℕ) (hbase : base ≤ 2 ^ 62) (hD : dealingsN width.val count.val ≤ 2 ^ 39)
    (it : core.ops.range.Range Usize) (total : Usize) (h1 : it.start.val ≤ r.val) (h2 : it.end = r)
    (h3 : total.val = base + ((List.range it.start.val).map (fun g0 => if f ((d.val * g0 + i.val) * r.val + j.val) then
      turnsN r.val (dealingsN width.val count.val) g0 else 0)).sum) :
    packed.sums.Layout.new_loop1_loop0_loop0 it degree width count d r v v1 v2 v3 total i j ⦃ t => t.val =
      base + ((List.range r.val).map (fun g0 => if f ((d.val * g0 + i.val) * r.val + j.val) then
        turnsN r.val (dealingsN width.val count.val) g0 else 0)).sum ⦄ := by
  have hmx := usize64 hw64
  have hturn : ∀ g0, turnsN r.val (dealingsN width.val count.val) g0 ≤ 2 ^ 40 := by
    intro g0; unfold turnsN; split_ifs
    · omega
    · simp only [ceilDiv]
      exact (Nat.div_le_self _ _).trans (by omega)
  have hsum : ∀ n, ((List.range n).map (fun g0 => if f ((d.val * g0 + i.val) * r.val + j.val) then
      turnsN r.val (dealingsN width.val count.val) g0 else 0)).sum ≤ n * 2 ^ 40 := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      have : (if f ((d.val * n + i.val) * r.val + j.val) then turnsN r.val (dealingsN width.val count.val) n else 0) ≤ 2 ^ 40 := by
        split_ifs; exact hturn n; omega
      nlinarith
  unfold packed.sums.Layout.new_loop1_loop0_loop0
  refine loop.spec_decr_nat (fun x => r.val - x.1.start.val)
    (fun x => x.1.start.val ≤ r.val ∧ x.1.end = r ∧ x.2.val = base + ((List.range x.1.start.val).map (fun g0 =>
      if f ((d.val * g0 + i.val) * r.val + j.val) then turnsN r.val (dealingsN width.val count.val) g0 else 0)).sum)
    _ _ _ ?_ ⟨h1, h2, h3⟩
  rintro ⟨it', tot⟩ ⟨a1, a2, a3⟩
  unfold packed.sums.Layout.new_loop1_loop0_loop0.body
  dsimp only at *
  by_cases hl : it'.start.val < it'.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec it' hl as ⟨o, it'', ho, hs', he⟩
    subst ho
    simp only []
    have hg : it'.start.val < r.val := by rw [a2] at hl; exact hl
    have b1 : (d.val * it'.start.val + i.val) * r.val + j.val < r.val * d.val * r.val := by
      have : d.val * it'.start.val + i.val < d.val * r.val := by nlinarith
      nlinarith
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have hi4' : i4.val = (d.val * it'.start.val + i.val) * r.val + j.val := by rw [hi4, hi3, hi2, hi1]
    step as ⟨b, hb⟩
    · have e := congrArg List.length hv2; simp only [List.length_map, List.length_range] at e
      simp only [alloc.vec.Vec.length]; omega
    have hb' : b = f ((d.val * it'.start.val + i.val) * r.val + j.val) := by
      simp only [hb, hv2, List.getElem_map, List.getElem_range, hi4']
    have hnb := hsum it'.start.val
    have hr' : List.range (it'.start.val + 1) = List.range it'.start.val ++ [it'.start.val] := List.range_succ
    split
    · rename_i hbt
      have hT := layout_turns_of ({ dealers := v, parties := v1, degree := degree, width := width, count := count, telling := v2, starts := v3 } : packed.sums.Layout) hr rfl rfl hr0 it'.start
      step with hT as ⟨tt, htt⟩
      step as ⟨tot', ht'⟩
      refine ⟨by omega, by rw [he, a2], ?_, by omega⟩
      rw [ht', a3, htt, hs', hr', List.map_append, List.sum_append]
      simp [← hb', hbt]; ring
    · rename_i hbt
      simp only [spec_ok]
      refine ⟨by omega, by rw [he, a2], ?_, by omega⟩
      rw [a3, hs', hr', List.map_append, List.sum_append]
      have : f ((d.val * it'.start.val + i.val) * r.val + j.val) = false := by rw [← hb']; simpa using hbt
      simp [this]
  · step with core.iter.range.IteratorRange.next_Usize_none_spec it' (by omega) as ⟨o, it'', ho, hr'⟩
    subst ho
    simp only [spec_ok]
    rw [a3, show it'.start.val = r.val by rw [a2] at hl; omega]

def tellsF (f : ℕ → Bool) (r d D a b : ℕ) : ℕ :=
  ((List.range r).map (fun g0 => if f ((d * g0 + a) * r + b) then turnsN r D g0 else 0)).sum

theorem tellsF_le (f : ℕ → Bool) (r d D a b : ℕ) (hD : D ≤ 2 ^ 39) (hr : 0 < r) (hr2 : r ≤ 128) : tellsF f r d D a b ≤ r * 2 ^ 40 := by
  unfold tellsF
  have h : ∀ g0, (if f ((d * g0 + a) * r + b) then turnsN r D g0 else 0) ≤ 2 ^ 40 := by
    intro g0; split_ifs
    · unfold turnsN; split_ifs
      · omega
      · simp only [ceilDiv]; exact (Nat.div_le_self _ _).trans (by omega)
    · omega
  have := List.sum_le_card_nsmul ((List.range r).map (fun g0 => if f ((d * g0 + a) * r + b) then turnsN r D g0 else 0))
    (2 ^ 40) (by intro x hx; obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx; exact h g)
  simpa using this

theorem sums_starts_middle_spec (hw64 : System.Platform.numBits = 64) (degree width count d r : Usize)
    (v v1 : alloc.vec.Vec U8) (v2 : alloc.vec.Vec Bool) (i : Usize)
    (hr : v1.val.length = r.val) (hr0 : 0 < r.val) (hi : i.val < d.val) (f : ℕ → Bool)
    (hv2 : v2.val = (List.range (r.val * d.val * r.val)).map f) (hsm : r.val ≤ 128 ∧ d.val ≤ 128)
    (hD : dealingsN width.val count.val ≤ 2 ^ 39) (base : ℕ) (hbase : base ≤ 2 ^ 61) (P : List ℕ)
    (it : core.ops.range.Range Usize) (v3 : alloc.vec.Vec Usize) (total : Usize) (h1 : it.start.val ≤ r.val) (h2 : it.end = r)
    (h3 : v3.val.map (·.val) = P ++ (List.range it.start.val).map (fun b =>
      base + ((List.range b).map (tellsF f r.val d.val (dealingsN width.val count.val) i.val)).sum))
    (h4 : total.val = base + ((List.range it.start.val).map (tellsF f r.val d.val (dealingsN width.val count.val) i.val)).sum)
    (hP : P.length + r.val + 1 ≤ 2 ^ 32) :
    packed.sums.Layout.new_loop1_loop0 it degree width count d r v v1 v2 v3 total i ⦃ res =>
      res.1.val.map (·.val) = P ++ (List.range r.val).map (fun b =>
        base + ((List.range b).map (tellsF f r.val d.val (dealingsN width.val count.val) i.val)).sum) ∧
      res.2.val = base + ((List.range r.val).map (tellsF f r.val d.val (dealingsN width.val count.val) i.val)).sum ⦄ := by
  have hmx := usize64 hw64
  set T := tellsF f r.val d.val (dealingsN width.val count.val) i.val with hTdef
  have hTle : ∀ b, T b ≤ r.val * 2 ^ 40 := fun b => tellsF_le f _ _ _ _ _ hD hr0 hsm.1
  have hsum : ∀ n, ((List.range n).map T).sum ≤ n * (r.val * 2 ^ 40) := by
    intro n
    have := List.sum_le_card_nsmul ((List.range n).map T) (r.val * 2 ^ 40) (by
      intro x hx; obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx; exact hTle g)
    simpa using this
  unfold packed.sums.Layout.new_loop1_loop0
  refine loop.spec_decr_nat (fun x => r.val - x.1.start.val)
    (fun x => x.1.start.val ≤ r.val ∧ x.1.end = r ∧
      x.2.1.val.map (·.val) = P ++ (List.range x.1.start.val).map (fun b => base + ((List.range b).map T).sum) ∧
      x.2.2.val = base + ((List.range x.1.start.val).map T).sum) _ _ _ ?_ ⟨h1, h2, h3, h4⟩
  rintro ⟨it', w, tot⟩ ⟨a1, a2, a3, a4⟩
  unfold packed.sums.Layout.new_loop1_loop0.body
  dsimp only at *
  by_cases hl : it'.start.val < it'.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec it' hl as ⟨o, it'', ho, hs', he⟩
    subst ho
    simp only []
    have hj : it'.start.val < r.val := by rw [a2] at hl; exact hl
    have hr' : List.range (it'.start.val + 1) = List.range it'.start.val ++ [it'.start.val] := List.range_succ
    have hnb := hsum it'.start.val
    step as ⟨w', hw'⟩
    · have e := congrArg List.length a3
      simp only [List.length_map, List.length_append, List.length_range] at e
      (try rw [hmx]); omega
    have hb : base + ((List.range it'.start.val).map T).sum ≤ 2 ^ 62 := by
      have : it'.start.val * (r.val * 2 ^ 40) ≤ 128 * (128 * 2 ^ 40) := by nlinarith
      omega
    step with sums_starts_inner_spec hw64 degree width count d r v v1 v2 w' i it'.start hr hr0 hi hj f hv2 hsm
      (base + ((List.range it'.start.val).map T).sum) hb hD { start := 0#usize, «end» := r } tot (by simp) rfl
      (by rw [a4]; simp) as ⟨tot', ht'⟩
    refine ⟨by omega, by rw [he, a2], ?_, ?_, by omega⟩
    · rw [hw', List.map_append, a3, hs', hr', List.map_append, List.append_assoc]
      simp only [List.map_cons, List.map_nil, a4]
    · rw [ht', hs', hr', List.map_append, List.sum_append]
      simp [hTdef, tellsF]; ring
  · step with core.iter.range.IteratorRange.next_Usize_none_spec it' (by omega) as ⟨o, it'', ho, hr'⟩
    subst ho
    have : it'.start.val = r.val := by rw [a2] at hl; omega
    rw [this] at a3 a4
    exact ⟨a3, a4⟩
end Refine.MoulinMajorityFull.Packed
