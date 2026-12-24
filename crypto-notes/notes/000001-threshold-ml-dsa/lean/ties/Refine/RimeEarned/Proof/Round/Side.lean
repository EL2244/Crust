import Refine.RimeEarned.Proof.Round.Words
/-! # The weights on one side of a centre -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar rime_earned rime_earned.capped RimeCapped Fips204 Finset ControlFlow
set_option linter.unusedSectionVars false
namespace Fx

theorem steps64 : ByOne core.iter.range.StepU64 := core.iter.range.IteratorRange.next_U64_spec
/-- The weight and the ratio before point i. -/
def walk (Γ : Grid) (Tm g1 g2 w a cx i : ℕ) : ℕ × ℕ :=
  (List.range i).foldl (fun (y : ℕ × ℕ) (i : ℕ) => (mul y.1 y.2, mul y.2 (if cx = i + 2 then g1 else if cx = i + 1 then g2 else Γ.gam)))
    (if cx = 0 then (mul w Tm, mul a Γ.lam) else if cx = 1 then (w, mul a Tm) else (w, a))
theorem side_eq (Γ : Grid) (Tm g1 g2 w a cx : ℕ) :
    Γ.side Tm g1 g2 w a cx = (List.range Γ.h).map fun i => (walk Γ Tm g1 g2 w a cx i).1 >>> 31 := rfl
theorem walk_succ (Γ : Grid) (Tm g1 g2 w a cx i : ℕ) : walk Γ Tm g1 g2 w a cx (i + 1) =
    (mul (walk Γ Tm g1 g2 w a cx i).1 (walk Γ Tm g1 g2 w a cx i).2,
      mul (walk Γ Tm g1 g2 w a cx i).2 (if cx = i + 2 then g1 else if cx = i + 1 then g2 else Γ.gam)) := by
  simp only [walk, List.range_succ, List.foldl_concat]
/-- The number of partial sums of f from S on that do not pass U. -/
def under (U S : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ j ∈ range n, if S + ∑ l ∈ range (j + 1), f l ≤ U then 1 else 0
theorem sum_take (f : ℕ → ℕ) {h j : ℕ} (hj : j ≤ h) : (((List.range h).map f).take j).sum = ∑ l ∈ range j, f l := by
  rw [← List.map_take, List.take_range, min_eq_left hj]; rfl
theorem count_split (U h : ℕ) (f g : ℕ → ℕ) :
    #{i ∈ range (2 * h) | (((List.range h).map f ++ (List.range h).map g).take (i + 1)).sum ≤ U} =
      under U 0 f h + under U (∑ l ∈ range h, f l) g h := by
  rw [Finset.card_filter, two_mul, Finset.sum_range_add, under, under]
  congr 1 <;> refine Finset.sum_congr rfl fun j hj => ?_ <;> rw [Finset.mem_range] at hj
  · rw [List.take_append_of_le_length (by simp; omega), sum_take f hj, Nat.zero_add]
  · rw [List.take_append, List.take_of_length_le (by simp; omega), List.sum_append, List.length_map, List.length_range,
      show h + j + 1 - h = j + 1 by omega, sum_take g hj, ← sum_take f le_rfl, List.take_of_length_le (by simp)]
theorem side_spec (y : round.Grid) (Γ : Grid) (hh : y.side.val = Γ.h ∧ Γ.h ≤ 14) (hg : y.gam.val = Γ.gam ∧ Γ.gam ≤ ONE)
    (hl : y.lam.val = Γ.lam ∧ Γ.lam ≤ ONE) (w a : U128) (cx : U64) (gap : round.Gap) (coin : U128) (count : round.Count) (hc : cx.val ≤ 14)
    (hp : gap.into.val ≤ ONE ∧ gap.past.val ≤ ONE) (hw : mul w.val gap.down.val < 2 ^ 128)
    (ha : a.val ≤ ONE ∧ mul a.val gap.down.val ≤ ONE) (hU : coin.val < 2 ^ 96) (hs : count.sum.val ≤ 14 * 2 ^ 97 ∧ count.passed.val ≤ 14) :
    round.Grid.impl.side y w a cx gap coin count ⦃ r =>
      let f i := (walk Γ gap.down.val gap.into.val gap.past.val w.val a.val cx.val i).1 >>> 31
      r.sum.val = count.sum.val + ∑ l ∈ range Γ.h, f l ∧ r.passed.val = count.passed.val + under coin.val count.sum.val f Γ.h ∧
      r.sum.val ≤ count.sum.val + 14 * 2 ^ 97 ∧ r.passed.val ≤ count.passed.val + 14 ⦄ := by
  unfold round.Grid.impl.side
  have o := one_lt
  have lw := lt128 w
  refine spec_bind (equal_spec _ _ (by omega) (by decide)) fun i hi => ?_
  refine spec_bind (mask_spec _ _ hi) fun m1 hm1 => ?_
  refine spec_bind (equal_spec _ _ (by omega) (by decide)) fun i1 hi1 => ?_
  refine spec_bind (mask_spec _ _ hi1) fun m2 hm2 => ?_
  refine spec_bind one_spec fun o1 ho1 => ?_
  refine spec_bind (choose_spec _ _ _ hm1) fun i3 h3 => ?_
  have z0 : (0#u64).val = 0 := rfl
  have z1 : (1#u64).val = 1 := rfl
  have e3 : mul w.val i3.val = if cx.val = 0 then mul w.val gap.down.val else w.val := by
    rw [h3, z0]; split; · rfl
    rw [ho1, mul_one']
  refine spec_bind (fixed_mul_spec _ _ (by rw [e3]; split <;> omega)) fun w1 hw1 => ?_
  refine spec_bind one_spec fun o2 ho2 => ?_
  refine spec_bind (choose_spec _ _ _ hm2) fun i5 h5 => ?_
  refine spec_bind (choose_spec _ _ _ hm1) fun i6 h6 => ?_
  have e6 : mul a.val i6.val = if cx.val = 0 then mul a.val Γ.lam else if cx.val = 1 then mul a.val gap.down.val else a.val := by
    rw [h6, h5, z0, z1]; split; · rw [hl.1]
    split; · rfl
    rw [ho2, mul_one']
  have b6 : mul a.val i6.val ≤ ONE := by
    have := mul_le_left (a := a.val) hl.2
    rw [e6]; split; · omega
    split <;> omega
  refine spec_bind (fixed_mul_spec _ _ (by omega)) fun a1 ha1 => ?_
  set F := walk Γ gap.down.val gap.into.val gap.past.val w.val a.val cx.val with hF
  unfold round.Grid.impl.side_loop
  refine span_loop steps64 _ (fun j (s : round.Count × U128 × U128) => (s.2.1.val, s.2.2.val) = F j ∧ s.2.2.val ≤ ONE ∧
    s.1.sum.val = count.sum.val + ∑ l ∈ range j, (F l).1 >>> 31 ∧
    s.1.passed.val = count.passed.val + under coin.val count.sum.val (fun i => (F i).1 >>> 31) j ∧
    s.1.sum.val ≤ count.sum.val + j * 2 ^ 97 ∧ s.1.passed.val ≤ count.passed.val + j) _ _ _ _
    ⟨?_, ha1 ▸ b6, by simp, by simp [under], by simp, by simp⟩ ?_ ?_
  · dsimp only
    rw [hw1, ha1, e3, e6, hF, z0, walk]
    simp only [List.range_zero, List.foldl_nil]
    split; · rfl
    split <;> rfl
  · rintro j it it' ⟨c, u, v⟩ _ hj nx ⟨k1, k2, k3, k4, k5, k6⟩
    dsimp only at k1 k2 k3 k4 k5 k6
    have lu := lt128 u
    have hj : j.val < 14 := by omega
    simp only [round.Grid.impl.side_loop.body, nx, bind_tc_ok, lift]
    refine spec_bind (shr _ _ 31 rfl (by omega)) fun i4 h4 => ?_
    refine spec_bind (shr _ _ 127 rfl (by omega)) fun i7 h7 => ?_
    have s5 : (core.num.U128.wrapping_add c.sum i4).val = c.sum.val + i4.val := by rw [wadd]; omega
    rw [wsub, s5] at h7
    have s9 : (UScalar.cast .U64 i7 ^^^ 1#u64).val = if c.sum.val + i4.val ≤ coin.val then 1 else 0 := by
      rw [UScalar.val_xor, c64]
      split
      · rw [show i7.val = 0 by omega]; rfl
      · rw [show i7.val = 1 by omega]; rfl
    refine spec_bind (fixed_mul_spec _ _ ((mul_le_left k2).trans_lt lu)) fun u1 hu1 => ?_
    step as ⟨i11, h11⟩
    refine spec_bind (equal_spec _ _ (by omega) (by omega)) fun i12 h12 => ?_
    refine spec_bind (mask_spec _ _ h12) fun m3 hm3 => ?_
    refine spec_bind (choose_spec _ _ _ hm3) fun nxt hn => ?_
    step as ⟨i14, h14⟩
    refine spec_bind (equal_spec _ _ (by omega) (by omega)) fun i15 h15 => ?_
    refine spec_bind (mask_spec _ _ h15) fun m4 hm4 => ?_
    refine spec_bind (choose_spec _ _ _ hm4) fun i17 h17 => ?_
    have e17 : i17.val = if cx.val = j.val + 2 then gap.into.val else if cx.val = j.val + 1 then gap.past.val else Γ.gam := by
      rw [h17, hn, h14, h11]; split; · rfl
      split; · rfl
      exact hg.1
    have b17 : mul v.val i17.val ≤ ONE := (mul_le_left (by rw [e17]; split; · exact hp.1
                                                           split; exacts [hp.2, hg.2])).trans k2
    refine spec_bind (fixed_mul_spec _ _ (by omega)) fun v1 hv1 => (spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
    have eu : i4.val = (F j.val).1 >>> 31 := by rw [← k1, h4, Nat.shiftRight_eq_div_pow]
    have s10 : (core.num.U64.wrapping_add c.passed (UScalar.cast .U64 i7 ^^^ 1#u64)).val =
        c.passed.val + if c.sum.val + i4.val ≤ coin.val then 1 else 0 := by rw [wadd64, s9]; split <;> omega
    dsimp only
    refine ⟨by rw [hF, walk_succ, ← hF, ← k1, hu1, hv1, e17], hv1 ▸ b17, by rw [s5, k3, sum_range_succ, eu, Nat.add_assoc], ?_,
      by omega, by rw [s10]; split <;> omega⟩
    rw [s10, k4, under, under, sum_range_succ, sum_range_succ _ j.val, k3, eu, Nat.add_assoc, Nat.add_assoc]
  · rintro it it' ⟨c, u, v⟩ nx ⟨-, -, k3, k4, k5, k6⟩
    simp only [round.Grid.impl.side_loop.body, nx, bind_tc_ok]
    rw [z0, Nat.zero_max, hh.1] at k3 k4 k5 k6
    dsimp only at k3 k4 k5 k6
    have t : Γ.h * 2 ^ 97 ≤ 14 * 2 ^ 97 := Nat.mul_le_mul_right _ hh.2
    exact (spec_ok _).2 ⟨_, rfl, k3, k4, k5.trans (Nat.add_le_add_left t _), k6.trans (Nat.add_le_add_left hh.2 _)⟩
end Fx
end Refine.RimeEarned
