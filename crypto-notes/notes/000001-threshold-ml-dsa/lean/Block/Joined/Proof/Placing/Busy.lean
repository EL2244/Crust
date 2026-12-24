import Block.Joined.Proof.Placing.Site
import MoulinUnaided.Proof.Placing.A5Busy
/-! # A test on numbers that finds each slot in use -/
noncomputable section
namespace Block.Joined.Placing
open Finset MoulinUnaided.Box Block.Joined.Layout
open MoulinUnaided.Proof.Placing (Numbers ungap_mono)
variable {k : Kind}

def fig (k : Kind) : Numbers := ⟨match k with | .keygen => 6551 | .reshare => 9412 | _ => 0, k.c, k.tries, k.full, 2946 / k.c,
  k.rowed, k.each, k.spare, k.copies, k.twinsAt, k.plainAt, k.blind - k.spare + 2816 * k.tries⟩
def busy (f : Numbers) (a : ℕ) : Bool := let n := a / 16384; let x := a % 16384
  if n < f.copies then f.placed (16384 * f.stack n + x)
    (n - ((3 + f.c) * min (f.stack n) (f.full + 1) + 4 * (f.stack n - (f.full + 1))))
  else if n < f.twinsAt then x < 16356 && 3 * (x % 1363) + (n - f.copies) % 3 < 2816
  else n < f.plainAt && 16384 * ((n - f.twinsAt) / 2) + x < f.rest
def Idle (f : Numbers) (a n : ℕ) : Prop := let k := a / 16384; let x := a % 16384; let s := f.stack k
  let j := k - ((3 + f.c) * min s (f.full + 1) + 4 * (s - (f.full + 1))); let v := 16384 * s + x; let w := f.ungap v
  x + n ≤ 16384 ∧ if k < f.copies then
    (if f.K = 0 then f.top ≤ v else 2946 ≤ v ∧ v + n ≤ 4089 ∨ 4089 ≤ v ∧ (16356 ≤ x ∨ f.K + 3 ≤ 12 * s + x / 1363)) ∧
      f.tag ≤ w ∧ (f.rowed ≤ w ∨ 4 ≤ j) ∧
      (f.ungap (v + n - 1) < f.rowed ∨ f.each ≤ j % 3 ∨ f.rowed ≤ w ∧ f.spare ≤ f.each * (w - f.rowed) + j % 3)
  else if k < f.twinsAt then 16356 ≤ x ∨ x / 1363 = (x + n - 1) / 1363 ∧ 2816 ≤ 3 * (x % 1363) + (k - f.copies) % 3
  else f.rest ≤ 16384 * ((k - f.twinsAt) / 2) + x
instance (f : Numbers) (a n : ℕ) : Decidable (Idle f a n) := by unfold Idle; infer_instance

theorem main_iff (v : ℕ) : (fig k).main v = true ↔ Main k v := by
  rcases k with _ | _ | _
  · simp [Numbers.main, fig, Kind.tries, Main]
  · have e : (fig .block).K = 238 := rfl
    simp only [Numbers.main, e, if_neg (show 238 ≠ 0 by omega), Main, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  · simp [Numbers.main, fig, Kind.tries, Main]
theorem ungap_gap (w : ℕ) : (fig k).ungap (k.gap w) = w := by
  rcases k with _ | _ | _
  · simp [Numbers.ungap, fig, Kind.tries, Kind.gap]
  · have a := gap_block w
    revert a
    generalize Kind.block.gap w = g
    have e : (fig .block).K = 238 ∧ (fig .block).full = 20 := ⟨rfl, rfl⟩
    unfold Numbers.ungap
    rw [e.1, e.2, if_neg (by omega)]
    split_ifs <;> omega
  · simp [Numbers.ungap, fig, Kind.tries, Kind.gap]
theorem stack_first {s j : ℕ} (hs : s < k.stacks) (hj : j < 3 + k.width s) : (fig k).stack (k.first s + j) = s := by
  have a := width_cases (k := k) s
  have e : (fig k).c = k.c ∧ (fig k).full = k.full := ⟨rfl, rfl⟩
  have hc : k.c = 2 ∨ k.c = 3 := by cases k <;> simp [Kind.c]
  unfold Numbers.stack Kind.first
  rw [e.1, e.2]
  rcases hc with hc | hc <;> rw [hc] at a ⊢ <;> split_ifs <;> omega
theorem busy_at {v j : ℕ} (h : Lane k v j) : busy (fig k) (k.atPlace v j) = (fig k).placed v j := by
  have e : (fig k).c = k.c ∧ (fig k).full = k.full ∧ (fig k).copies = k.copies := ⟨rfl, rfl, rfl⟩
  have l := at_lt h
  simp only [busy]
  rw [e.2.2, if_pos l, at_div, at_mod, stack_first h.1 h.2, Nat.div_add_mod, e.1, e.2.1]
  exact congrArg _ (Nat.add_sub_cancel_left _ _)
theorem busy_site {s : Site} (h : s.Ok k) : busy (fig k) (s.at k) = true := by
  have e : (fig k).tag = 2946 / k.c ∧ (fig k).rowed = k.rowed ∧ (fig k).each = k.each ∧ (fig k).spare = k.spare ∧
    (fig k).copies = k.copies ∧ (fig k).twinsAt = k.twinsAt ∧ (fig k).plainAt = k.plainAt ∧ (fig k).K = k.tries ∧
    (fig k).rest = k.blind - k.spare + 2816 * k.tries := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := e
  rcases s with ⟨r, u, j⟩ | ⟨γ, σ, x⟩ | ⟨t, side⟩
  · rw [Site.at, busy_at (row_lane h.1 h.2.1 h.2.2)]
    have a := row_facts h.1 h.2.1
    obtain ⟨-, hu, -, hj⟩ := h
    simp only [Numbers.placed, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, main_iff, e1, e2]
    rcases hg : gapNo k r u with _ | w <;> simp only [hg, Option.elim] at a
    · exact .inl (.inl (.inl a.1))
    · rw [a.2.1, ungap_gap]
      rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [gapNo, reduceCtorEq, Option.some.injEq] at hg
      · have hc : k.c = 2 ∨ k.c = 3 := by cases k <;> simp [Kind.c]
        refine .inl (.inl (.inr ?_))
        rcases hc with hc | hc <;> simp only [hc, RowId.size] at hu ⊢ <;> omega
      · exact .inl (.inr ⟨a.1, hj rfl⟩)
  · have c := copy_region h
    obtain ⟨h0, h1, h2, h3⟩ := h
    simp only [Site.at] at c ⊢
    have q : x / 3 < 939 := by omega
    have d := Nat.div_add_mod x 3
    have m := Nat.mod_lt x (show 0 < 3 by norm_num)
    generalize x / 3 = y at *; generalize x % 3 = j at *
    generalize σ = z at *
    have l : 1363 * z + y < 16356 := by omega
    have a : (16384 * (k.copies + 3 * γ + j) + (1363 * z + y)) / 16384 = k.copies + 3 * γ + j := by omega
    have b : (16384 * (k.copies + 3 * γ + j) + (1363 * z + y)) % 16384 = 1363 * z + y := by omega
    have b' : (1363 * z + y) % 1363 = y := by omega
    simp only [busy, a, b, b', e5, e6] at c ⊢
    rw [if_neg (by omega), if_pos c.2]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  · by_cases ht : t < k.spare
    · obtain ⟨f, p, p'⟩ := twin_facts ht h.2
      have m := Nat.mod_lt t p
      have d := Nat.div_add_mod t k.each
      have := h.2
      rw [Site.at, Kind.twinAt, if_pos ht, busy_at f]
      simp only [Numbers.placed, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ungap_gap, e2, e3, e4,
        Nat.add_sub_cancel_left]
      exact .inr ⟨⟨Nat.le_add_right _ _, by omega⟩, by omega⟩
    · have c := twin_region h ht
      have c' := copies_le (k := k)
      have sp := spare_le (k := k)
      obtain ⟨h1, h2⟩ := h
      simp only [Site.at, busy, e5, e6, e7, e9]
      rw [if_neg (by omega), if_neg (by omega)]
      simp only [Kind.twinAt, if_neg ht, Bool.and_eq_true, decide_eq_true_eq] at c ⊢
      omega
theorem empty_of {a : ℕ} (h : busy (fig k) a = false) : k.Empty a := fun x hx e => by
  rw [fixed_eq] at e
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 e
  rw [busy_site (site_ok hx hs)] at h
  cases h

theorem idle_all {f : Numbers} {a n : ℕ} (h : Idle f a n) (y : ℕ) (h1 : a ≤ y) (h2 : y < a + n) : busy f y = false ∧
    y / 16384 = a / 16384 := by
  obtain ⟨h0, h⟩ := h
  have e : y / 16384 = a / 16384 := by omega
  have e' : a % 16384 ≤ y % 16384 ∧ y % 16384 < a % 16384 + n := by omega
  refine ⟨?_, e⟩
  simp only [busy, e]
  generalize y % 16384 = z at *; generalize a % 16384 = x at *; generalize a / 16384 = c at *
  split_ifs at h ⊢ with h3 h4 h5
  rotate_left 2
  · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  all_goals
    generalize f.stack c = s at *
    have m1 := ungap_mono f (show 16384 * s + x ≤ 16384 * s + z by omega)
    have m2 := ungap_mono f (show 16384 * s + z ≤ 16384 * s + x + n - 1 by omega)
    have m3 := Nat.mul_le_mul_left f.each (Nat.sub_le_sub_right m1 f.rowed)
    have d : (16384 * s + z) / 16384 = s ∧ (16384 * s + z) % 16384 = z := by omega
    simp only [Numbers.placed, Numbers.main, h4, if_true, if_false, d.1, d.2, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
      decide_eq_false_iff_not]
    omega
end Block.Joined.Placing
