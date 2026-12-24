import MoulinUnaided.Proof.Placing.A5Numbers
import MoulinUnaided.Proof.Placing.A5Site
open MoulinUnaided.Layout
noncomputable section
namespace MoulinUnaided.Proof.Placing
open Finset MoulinUnaided.Box
variable {k : Kind}

theorem main_iff (hk : k.Valid) (v : ℕ) : (fig k).main v = true ↔ Main k v := by
  rcases k with _ | nb | _
  · simp [Numbers.main, fig, Kind.blocks, Main]
  · have : 4 * nb ≠ 0 := by have := hk.1; omega
    have e : (fig (.batch nb)).K = 4 * nb := rfl
    simp only [Numbers.main, e, if_neg this, Main, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  · simp [Numbers.main, fig, Kind.blocks, Main]
theorem ungap_gap (hk : k.Valid) (w : ℕ) : (fig k).ungap (k.gap w) = w := by
  rcases k with _ | nb | _
  · simp [Numbers.ungap, fig, Kind.blocks, Kind.gap]
  · have a := gap_batch nb w
    obtain ⟨h1, h2⟩ := hk
    revert a
    generalize (Kind.batch nb).gap w = g
    have e : (fig (.batch nb)).K = 4 * nb ∧ (fig (.batch nb)).full = (4 * nb + 2) / 12 := ⟨rfl, rfl⟩
    unfold Numbers.ungap
    rw [e.1, e.2, if_neg (by omega)]
    interval_cases nb <;> split_ifs <;> omega
  · simp [Numbers.ungap, fig, Kind.blocks, Kind.gap]
theorem stack_first (hk : k.Valid) {s j : ℕ} (hs : s < k.stacks) (hj : j < 3 + k.width s) : (fig k).stack (k.first s + j) = s := by
  have a := width_cases (k := k) s
  have e : (fig k).c = k.c ∧ (fig k).full = k.full := ⟨rfl, rfl⟩
  have hc : k.c = 2 ∨ k.c = 3 := by cases k <;> simp [Kind.c]
  unfold Numbers.stack Kind.first
  rw [e.1, e.2]
  rcases hc with hc | hc <;> rw [hc] at a ⊢ <;> split_ifs <;> omega
theorem busy_at (hk : k.Valid) {v j : ℕ} (h : Lane k v j) : (fig k).busy (k.atPlace v j) = (fig k).placed v j := by
  have e : (fig k).c = k.c ∧ (fig k).full = k.full ∧ (fig k).copies = k.copies := ⟨rfl, rfl, rfl⟩
  have l := at_lt hk h
  simp only [Numbers.busy]
  rw [e.2.2, if_pos l, at_div, at_mod, stack_first hk h.1 h.2, Nat.div_add_mod, e.1, e.2.1]
  exact congrArg _ (Nat.add_sub_cancel_left _ _)
theorem busy_site (hk : k.Valid) {s : Site} (h : s.Ok k) : (fig k).busy (s.at k) = true := by
  have e : (fig k).tag = 2946 / k.c ∧ (fig k).rowed = k.rowed ∧ (fig k).each = k.each ∧ (fig k).spare = k.spare ∧
    (fig k).copies = k.copies ∧ (fig k).twinsAt = k.twinsAt ∧ (fig k).plainAt = k.plainAt ∧ (fig k).K = 4 * k.blocks ∧
    (fig k).rest = k.blind - k.spare + 11264 * k.blocks := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := e
  rcases s with ⟨r, u, j⟩ | ⟨σ, x⟩ | ⟨t, side⟩
  · rw [Site.at, busy_at hk (row_lane hk h.1 h.2.1 h.2.2)]
    have a := row_facts hk h.1 h.2.1
    obtain ⟨-, hu, -, hj⟩ := h
    simp only [Numbers.placed, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, main_iff hk, e1, e2]
    rcases hg : gapNo k r u with _ | w <;> simp only [hg, Option.elim] at a
    · exact .inl (.inl (.inl a.1))
    · rw [a.2.1, ungap_gap hk]
      rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [gapNo, reduceCtorEq, Option.some.injEq] at hg
      · have hc : k.c = 2 ∨ k.c = 3 := by cases k <;> simp [Kind.c]
        refine .inl (.inl (.inr ?_))
        rcases hc with hc | hc <;> simp only [hc, RowId.size] at hu ⊢ <;> omega
      · exact .inl (.inr ⟨a.1, hj rfl⟩)
  · have c := copy_region h
    obtain ⟨h0, h1, h2, n, hn, rfl⟩ := h
    simp only [Site.at] at c ⊢
    have q : x / 3 < 939 := by omega
    have d := Nat.div_add_mod x 3
    have m := Nat.mod_lt x (show 0 < 3 by norm_num)
    generalize x / 3 = y at *; generalize x % 3 = j at *
    have σ : (n + 3) % 12 < 12 ∧ (12 ≤ 4 * k.blocks ∨ 3 ≤ (n + 3) % 12 ∧ (n + 3) % 12 < 4 * k.blocks + 3 ∨
      (n + 3) % 12 + 12 < 4 * k.blocks + 3) := by omega
    generalize (n + 3) % 12 = z at *
    have l : 1363 * z + y < 16356 := by omega
    have a : (16384 * (k.copies + j) + (1363 * z + y)) / 16384 = k.copies + j := by omega
    have b : (16384 * (k.copies + j) + (1363 * z + y)) % 16384 = 1363 * z + y := by omega
    have a' : (1363 * z + y) / 1363 = z := by omega
    have b' : (1363 * z + y) % 1363 = y := by omega
    simp only [Numbers.busy, a, b, a', b', e5, e6, e8] at c ⊢
    rw [if_neg (by omega), if_pos c.2]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    omega
  · by_cases ht : t < k.spare
    · obtain ⟨f, p, p'⟩ := twin_facts hk ht h.2
      have m := Nat.mod_lt t p
      have d := Nat.div_add_mod t k.each
      have := h.2
      rw [Site.at, Kind.twinAt, if_pos ht, busy_at hk f]
      simp only [Numbers.placed, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ungap_gap hk, e2, e3, e4,
        Nat.add_sub_cancel_left]
      exact .inr ⟨⟨Nat.le_add_right _ _, by omega⟩, by omega⟩
    · have c := twin_region hk h ht
      have c' := copies_le (k := k)
      have sp := spare_le (k := k)
      obtain ⟨h1, h2⟩ := h
      simp only [Site.at, Numbers.busy, e5, e6, e7, e9]
      rw [if_neg (by omega), if_neg (by omega)]
      simp only [Kind.twinAt, if_neg ht, Bool.and_eq_true, decide_eq_true_eq] at c ⊢
      omega
theorem empty_of (hk : k.Valid) {a : ℕ} (h : (fig k).busy a = false) : k.Empty a := fun x hx e => by
  rw [fixed_eq] at e
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 e
  rw [busy_site hk (site_ok hx hs)] at h
  cases h

theorem ungap_mono (f : Numbers) {v v' : ℕ} (h : v ≤ v') : f.ungap v ≤ f.ungap v' := by
  unfold Numbers.ungap; split_ifs <;> omega
theorem idle_all {f : Numbers} {a n : ℕ} (h : f.Idle a n) (y : ℕ) (h1 : a ≤ y) (h2 : y < a + n) : f.busy y = false ∧
    y / 16384 = a / 16384 := by
  obtain ⟨h0, h⟩ := h
  have e : y / 16384 = a / 16384 := by omega
  have e' : a % 16384 ≤ y % 16384 ∧ y % 16384 < a % 16384 + n := by omega
  refine ⟨?_, e⟩
  simp only [Numbers.busy, e]
  generalize y % 16384 = z at *; generalize a % 16384 = x at *; generalize a / 16384 = c at *
  split_ifs at h ⊢ with h3 h4 h5
  rotate_left 2
  · simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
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
theorem count_runs (p : ℕ → Prop) [DecidablePred p] (l : List (ℕ × ℕ)) (b e : ℕ) (hl : Rising b l e = true)
    (h : ∀ x ∈ l, ∀ a, x.1 ≤ a → a < x.1 + x.2 → p a) : Nat.count p b + (l.map Prod.snd).sum ≤ Nat.count p e := by
  induction l generalizing b with
  | nil => exact Nat.count_monotone p (by simpa [Rising] using hl)
  | cons x l ih =>
    simp only [Rising, Bool.and_eq_true, decide_eq_true_eq] at hl
    have h1 := ih _ hl.2 fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h2 : Nat.count (fun i => p (x.1 + i)) x.2 = x.2 :=
      Nat.count_iff_forall.2 fun i hi => h x List.mem_cons_self _ (by omega) (by omega)
    have h3 := Nat.count_monotone p hl.1
    rw [Nat.count_add, h2] at h1
    simp only [List.map_cons, List.sum_cons]; omega
end MoulinUnaided.Proof.Placing
