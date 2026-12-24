import Glaze.Links.Proof.Count

/-! # Cells in the game with lost marks

A failure shows the first column that missed, so the digits that lead to one view form a product. Each list has a slot, which
only early tests move. After them a miss takes one digit off one column. -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Glaze.Links

open Finset Glaze.Lasting
open scoped Classical

variable {Pair Digit : Type} [Fintype Pair] [Fintype Digit] {n : ℕ}

/-- The digits that give the outcome `r`. -/
def cutAt (H A : Fin n → Finset Digit) (r : WithTop (Fin n)) (c : Fin n) : Finset Digit :=
  if (c : WithTop (Fin n)) < r then H c ∩ A c else if r = c then H c \ A c else H c

theorem filter_cell (H : Pair → Fin n → Finset Digit) (p : Pair) (A : Fin n → Finset Digit) (r : WithTop (Fin n)) :
    (cell H).filter (fun Δ => firstMiss A (Δ p) = r) = cell (Function.update H p (cutAt (H p) A r)) := by
  ext Δ
  simp only [mem_filter, mem_cell]
  constructor
  · rintro ⟨h, rfl⟩ p' c
    by_cases e : p' = p
    · subst e
      rw [Function.update_self, cutAt]
      split_ifs with h1 h2
      exacts [mem_inter.2 ⟨h _ c, mem_of_lt_firstMiss h1⟩, mem_sdiff.2 ⟨h _ c, not_mem_of_firstMiss h2⟩, h _ c]
    · rw [Function.update_of_ne e]; exact h p' c
  · intro h
    have hp := h p
    rw [Function.update_self] at hp
    refine ⟨fun p' c => ?_, firstMiss_eq (fun c hc => ?_) fun c hc => ?_⟩
    · by_cases e : p' = p
      · subst e
        have := hp c
        rw [cutAt] at this
        split_ifs at this
        exacts [(mem_inter.1 this).1, (mem_sdiff.1 this).1, this]
      · have := h p' c; rwa [Function.update_of_ne e] at this
    · have := hp c
      rw [cutAt, if_pos hc] at this
      exact (mem_inter.1 this).2
    · have := hp c
      rw [cutAt, if_neg (by simp [hc]), if_pos hc] at this
      exact (mem_sdiff.1 this).2

theorem card_cell_update (H : Pair → Fin n → Finset Digit) (p : Pair) (X : Fin n → Finset Digit) :
    ((cell (Function.update H p X)).card : ℝ) = vol X * ∏ r ∈ univ.erase p, vol (H r) := by
  rw [card_cell, ← mul_prod_erase _ _ (mem_univ p), Function.update_self]
  exact congrArg _ (prod_congr rfl fun r hr => by rw [Function.update_of_ne (ne_of_mem_erase hr)])

/-- The sets `H` lie in those that fit. For a list that has not ended, the slot `N` covers the sets `E` that early tests left, and
each column is known or has lost one digit at most for each failure. The slot of a list that met a late test is at least 1. -/
def Slots (F : ℕ) (s : Book Pair Digit n) (H : Pair → Fin n → Finset Digit) (N : Pair → ℝ) : Prop :=
  ∀ p, 0 ≤ N p ∧ (∀ c, H p c ⊆ s.fits p c) ∧ (s.fails p ≤ F → ∃ E : Fin n → Finset Digit, gain E ≤ N p ∧ (p ∉ s.stored → E = H p) ∧
    ∀ c, c ∈ s.known p ∨ (E c).card ≤ (H p c).card + s.fails p) ∧ (p ∈ s.stored → 1 ≤ N p)

theorem one_le_gain (x : Fin n → Digit) (E : Fin n → Finset Digit) : 1 ≤ gain E :=
  one_le_prod_real _ fun c => have : Nonempty Digit := ⟨x c⟩; one_le_mul_inv _

/-- The slots after a test with the outcome `r`. -/
def slotsAfter (H : Pair → Fin n → Finset Digit) (N : Pair → ℝ) (t : Probe Pair Digit n) (r : WithTop (Fin n)) : Pair → ℝ :=
  if t.late then N else Function.update N t.pair (if r = ⊤ then gain (cutAt (H t.pair) t.pass ⊤) else 0)

variable {F : ℕ}

theorem Slots.next {s : Book Pair Digit n} {H : Pair → Fin n → Finset Digit} {N : Pair → ℝ} (h : Slots F s H N)
    {t : Probe Pair Digit n} (ht : ¬ s.Refuses F t) {Δ : Pair → Fin n → Digit} (hΔ : Δ ∈ cell H) :
    let r := firstMiss t.pass (Δ t.pair)
    Slots F (s.next F t r) (Function.update H t.pair (cutAt (H t.pair) t.pass r)) (slotsAfter H N t r) := by
  intro r p
  have fit : (s.next F t r).Fits Δ := Book.Fits.next (fun p c => (h p).2.1 c (mem_cell.1 hΔ p c)) t
  have keep : ∀ c ∈ s.known p, c ∈ (s.next F t r).known p := fun c hc =>
    mem_filter.2 ⟨mem_univ _, card_eq_one_of_subset (fit p c) (Book.fits_next_subset _ _ p c) (mem_filter.1 hc).2.le⟩
  by_cases e : p = t.pair
  · subst e
    rw [Function.update_self, Book.fails_self, Book.fits_self]
    refine ⟨?_, fun c => ?_, fun live => ?_, fun st => ?_⟩
    · unfold slotsAfter
      split_ifs
      · exact (h _).1
      · rw [Function.update_self]; exact gain_nonneg _
      · rw [Function.update_self]
    · unfold cutAt narrow
      split_ifs
      exacts [inter_subset_inter_right ((h _).2.1 c), sdiff_subset.trans ((h _).2.1 c), (h _).2.1 c]
    by_cases late : t.late
    · obtain ⟨E, h1, -, h3⟩ := (h t.pair).2.2.1 (not_lt.1 (not_or.1 ht).1)
      have more := Book.le_count ht r
      refine ⟨E, by rwa [slotsAfter, if_pos late], fun hn => absurd (by simp [Book.next, late]) hn, fun c => ?_⟩
      rcases h3 c with h3 | h3
      · exact .inl (keep c h3)
      unfold cutAt
      split_ifs with h4 h5
      · rcases t.plain late c with all | one
        · rw [all, inter_univ]; exact .inr (by omega)
        · refine .inl (mem_filter.2 ⟨mem_univ _, card_eq_one_of_subset (fit _ c) ?_ one⟩)
          rw [Book.fits_self, narrow, if_pos h4]
          exact inter_subset_right
      · have one := (t.plain late c).resolve_left fun all => not_mem_of_firstMiss h5 (all ▸ mem_univ _)
        have := card_le_card_sdiff_add_card (s := H t.pair c) (t := t.pass c)
        rw [Book.count, if_neg (by simp [h5]), if_pos late]
        exact .inr (by omega)
      · exact .inr (by omega)
    · have top : r = ⊤ := by_contra fun e => by
        rw [Book.count, if_neg e, if_neg late] at live
        omega
      refine ⟨_, ?_, fun _ => rfl, fun c => .inr (Nat.le_add_right _ _)⟩
      rw [slotsAfter, if_neg late, Function.update_self, if_pos top, top]
    · have late : t.late := by_contra fun e => (not_or.1 ht).2 ⟨by simpa [Book.next, e] using st, e⟩
      obtain ⟨E, h1, -⟩ := (h t.pair).2.2.1 (not_lt.1 (not_or.1 ht).1)
      rw [slotsAfter, if_pos late]
      exact (one_le_gain (Δ t.pair) E).trans h1
  · rw [Function.update_of_ne e, Book.fails_ne _ _ e, Book.fits_ne _ _ e,
      show slotsAfter H N t r p = N p from by unfold slotsAfter; split_ifs <;> simp only [Function.update_of_ne e]]
    have old : p ∈ (s.next F t r).stored → p ∈ s.stored := by
      simp only [Book.next]
      split_ifs
      exacts [fun hs => hs.resolve_left e, id]
    refine ⟨(h p).1, (h p).2.1, fun live => ?_, fun st => (h p).2.2.2 (old st)⟩
    obtain ⟨E, h1, h2, h3⟩ := (h p).2.2.1 live
    refine ⟨E, h1, fun hn => h2 fun hs => hn ?_, fun c => (h3 c).imp_left (keep c)⟩
    simp only [Book.next]
    split_ifs
    exacts [.inr hs, hs]

/-- The mean of `f` on each cell is at most `Φ` of the slots. -/
def Held (F : ℕ) (Φ : (Pair → ℝ) → ℝ) (f : (Pair → Fin n → Digit) → Book Pair Digit n → ℝ) : Prop :=
  ∀ s H N, Slots F s H N → ∑ Δ ∈ cell H, f Δ s ≤ (cell H).card * Φ N

variable {Φ : (Pair → ℝ) → ℝ} (σ : List (Shown n) → Probe Pair Digit n)

theorem Held.step (hΦ : ∀ N : Pair → ℝ, (∀ p, 0 ≤ N p) → ∀ p, ∃ α β, 0 ≤ β ∧
      ∀ N' : Pair → ℝ, (∀ r, r ≠ p → N' r = N r) → Φ N' = α + β * N' p)
    {f : (Pair → Fin n → Digit) → Book Pair Digit n → ℝ} (h : Held F Φ f) : Held F Φ fun Δ s => f Δ (Book.step F σ Δ s) := by
  intro s H N hS
  by_cases e : s.Refuses F (σ s.view)
  · simp only [Book.step_refused σ _ e]
    exact h { s with view := none :: s.view } H N hS
  simp only [Book.step_taken σ _ e]
  generalize σ s.view = t at e
  have one : ∑ Δ ∈ cell H, f Δ (s.next F t (firstMiss t.pass (Δ t.pair))) ≤
      ∑ Δ ∈ cell H, Φ (slotsAfter H N t (firstMiss t.pass (Δ t.pair))) := by
    have maps : ∀ Δ ∈ cell H, firstMiss t.pass (Δ t.pair) ∈ (cell H).image fun Δ => firstMiss t.pass (Δ t.pair) :=
      fun Δ hΔ => mem_image_of_mem _ hΔ
    rw [← sum_fiberwise_of_maps_to maps, ← sum_fiberwise_of_maps_to maps]
    refine sum_le_sum fun r hr => ?_
    obtain ⟨Δ, hΔ, rfl⟩ := mem_image.1 hr
    have := h _ _ _ (hS.next e hΔ)
    rw [← filter_cell, ← nsmul_eq_mul, ← sum_const] at this
    exact (sum_congr rfl fun Δ' h' => by rw [(mem_filter.1 h').2]).trans_le
      (this.trans_eq (sum_congr rfl fun Δ' h' => by rw [(mem_filter.1 h').2]))
  refine one.trans ?_
  by_cases late : t.late
  · simp only [slotsAfter, if_pos late, sum_const, nsmul_eq_mul, le_refl]
  obtain ⟨α, β, β0, hαβ⟩ := hΦ N (fun p => (hS p).1) t.pair
  obtain ⟨E, h1, h2, -⟩ := (hS t.pair).2.2.1 (not_lt.1 (not_or.1 e).1)
  obtain rfl := h2 fun hs => (not_or.1 e).2 ⟨hs, late⟩
  have top : cutAt (H t.pair) t.pass ⊤ = fun c => H t.pair c ∩ t.pass c := funext fun c => if_pos (WithTop.coe_lt_top c)
  have e1 : ∀ r, Φ (slotsAfter H N t r) = α + β * if r = ⊤ then gain (cutAt (H t.pair) t.pass ⊤) else 0 := fun r => by
    rw [slotsAfter, if_neg late, hαβ _ fun r hr => Function.update_of_ne hr _ _, Function.update_self]
  have e2 := card_cell_update H t.pair (H t.pair)
  rw [Function.update_eq_self] at e2
  have R0 : 0 ≤ ∏ r ∈ univ.erase t.pair, vol (H r) := prod_nonneg fun _ _ => vol_nonneg _
  simp only [e1, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_cell, card_cell_update, top, hαβ N fun _ _ => rfl, e2]
  have a1 := mul_le_mul_of_nonneg_left (vol_mul_gain (H t.pair) t.pass) (mul_nonneg β0 R0)
  have a2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg β0 R0) (vol_nonneg (H t.pair)))
  linarith

theorem Held.play (hΦ : ∀ N : Pair → ℝ, (∀ p, 0 ≤ N p) → ∀ p, ∃ α β, 0 ≤ β ∧
      ∀ N' : Pair → ℝ, (∀ r, r ≠ p → N' r = N r) → Φ N' = α + β * N' p)
    {f : (Pair → Fin n → Digit) → Book Pair Digit n → ℝ} (h : Held F Φ f) (t : ℕ) :
    Held F Φ fun Δ s => f Δ (Book.play F σ Δ s t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih.step σ hΦ

theorem slots_start [Nonempty Digit] : Slots F (Book.start : Book Pair Digit n) (fun _ _ => univ) fun _ => 1 := fun _ =>
  ⟨zero_le_one, fun _ => Subset.refl _, fun _ => ⟨fun _ => univ, gain_univ.le, fun _ => rfl, fun _ => .inr (Nat.le_add_right _ _)⟩,
    fun _ => le_rfl⟩

end Glaze.Links

end
