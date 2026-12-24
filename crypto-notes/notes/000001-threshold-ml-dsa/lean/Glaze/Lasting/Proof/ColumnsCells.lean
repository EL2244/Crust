import Glaze.Lasting.Statement.Columns

/-! # Cells of digits, and potentials that no test raises in the mean

The digits that lead to one state form a product over the pairs, and for an unmarked pair its factor is the product of the
sets that fit. A test splits one factor in two. So a bound that holds on each such cell holds after any number of tests,
and a potential whose mean no test raises bounds the chance of ever reaching a state at which it is at least one. -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Glaze.Lasting

open Finset
open scoped Classical

variable {Pair Col Digit : Type} [Fintype Pair] [Fintype Col] [Fintype Digit]

/-- The sets `D p` hold the digits that each pair may have, and those of unmarked pairs are the ones that fit. -/
def Cell (s : State Pair Col Digit) (D : Pair → Finset (Col → Digit)) : Prop :=
  ∀ p ∉ s.marked, D p = Fintype.piFinset (s.fits p)

/-- The state after a pass. -/
def onPass (s : State Pair Col Digit) (t : Test Pair Col Digit) : State Pair Col Digit :=
  ⟨true :: s.verdicts, s.marked, Function.update s.fits t.pair fun c => s.fits t.pair c ∩ t.pass c⟩

/-- The state after a failure. -/
def onFail (s : State Pair Col Digit) (t : Test Pair Col Digit) : State Pair Col Digit :=
  ⟨false :: s.verdicts, insert t.pair s.marked, s.fits⟩

variable (σ : List Bool → Test Pair Col Digit)

theorem step_marked (Δ : Pair → Col → Digit) {s : State Pair Col Digit} (h : (σ s.verdicts).pair ∈ s.marked) :
    step σ Δ s = ⟨false :: s.verdicts, s.marked, s.fits⟩ := if_pos h

theorem step_pass {Δ : Pair → Col → Digit} {s : State Pair Col Digit} (h : (σ s.verdicts).pair ∉ s.marked)
    (h' : ∀ c, Δ (σ s.verdicts).pair c ∈ (σ s.verdicts).pass c) : step σ Δ s = onPass s (σ s.verdicts) :=
  (if_neg h).trans (if_pos h')

theorem step_fail {Δ : Pair → Col → Digit} {s : State Pair Col Digit} (h : (σ s.verdicts).pair ∉ s.marked)
    (h' : ¬ ∀ c, Δ (σ s.verdicts).pair c ∈ (σ s.verdicts).pass c) : step σ Δ s = onFail s (σ s.verdicts) :=
  (if_neg h).trans (if_neg h')

theorem cell_start : Cell (start : State Pair Col Digit) fun _ => univ := fun p _ => by
  ext x; simp [start]

theorem Cell.pass {s : State Pair Col Digit} {D : Pair → Finset (Col → Digit)} (h : Cell s D) (t : Test Pair Col Digit) :
    Cell (onPass s t) (Function.update D t.pair (Fintype.piFinset fun c => s.fits t.pair c ∩ t.pass c)) := fun p hp => by
  by_cases e : p = t.pair
  · subst e; simp [onPass]
  · simp only [onPass, Function.update_of_ne e]; exact h p hp

theorem Cell.fail {s : State Pair Col Digit} {D : Pair → Finset (Col → Digit)} (h : Cell s D) (t : Test Pair Col Digit)
    (X : Finset (Col → Digit)) : Cell (onFail s t) (Function.update D t.pair X) := fun p hp => by
  have e : p ≠ t.pair := fun e => hp (.inl e)
  rw [Function.update_of_ne e]
  exact h p fun hm => hp (.inr hm)

theorem filter_piFinset {ι α : Type} [Fintype ι] (D : ι → Finset α) (p : ι) (E : α → Prop) :
    (Fintype.piFinset D).filter (fun x => E (x p)) = Fintype.piFinset (Function.update D p ((D p).filter E)) := by
  ext x
  simp only [mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h, e⟩ i
    by_cases hi : i = p
    · subst hi; simp [h, e]
    · rw [Function.update_of_ne hi]; exact h i
  · intro h
    have hp := h p
    rw [Function.update_self, mem_filter] at hp
    refine ⟨fun i => ?_, hp.2⟩
    by_cases hi : i = p
    · subst hi; exact hp.1
    · have := h i; rwa [Function.update_of_ne hi] at this

theorem card_piFinset_update {ι α : Type} [Fintype ι] (D : ι → Finset α) (p : ι) (X : Finset α) :
    (Fintype.piFinset (Function.update D p X)).card = X.card * ∏ i ∈ univ.erase p, (D i).card := by
  rw [Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ p), Function.update_self]
  exact congrArg _ (prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)])

/-- A test on an unmarked pair splits the cell. -/
theorem sum_step {s : State Pair Col Digit} {D : Pair → Finset (Col → Digit)} (h : Cell s D)
    (hp : (σ s.verdicts).pair ∉ s.marked) (f : (Pair → Col → Digit) → State Pair Col Digit → ℝ) :
    ∑ Δ ∈ Fintype.piFinset D, f Δ (step σ Δ s) =
      ∑ Δ ∈ Fintype.piFinset (Function.update D (σ s.verdicts).pair
        (Fintype.piFinset fun c => s.fits (σ s.verdicts).pair c ∩ (σ s.verdicts).pass c)), f Δ (onPass s (σ s.verdicts)) +
      ∑ Δ ∈ Fintype.piFinset (Function.update D (σ s.verdicts).pair (D (σ s.verdicts).pair \
        Fintype.piFinset fun c => s.fits (σ s.verdicts).pair c ∩ (σ s.verdicts).pass c)), f Δ (onFail s (σ s.verdicts)) := by
  rw [← sum_filter_add_sum_filter_not _ fun Δ => ∀ c, Δ (σ s.verdicts).pair c ∈ (σ s.verdicts).pass c]
  congr 1
  · rw [sum_congr rfl fun Δ hΔ => by rw [step_pass σ hp (mem_filter.1 hΔ).2]]
    refine sum_congr ?_ fun _ _ => rfl
    refine Eq.trans (by congr) ((filter_piFinset D _ fun x => ∀ c, x c ∈ (σ s.verdicts).pass c).trans ?_)
    congr 2
    ext x
    simp [h _ hp, forall_and]
  · rw [sum_congr rfl fun Δ hΔ => by rw [step_fail σ hp (mem_filter.1 hΔ).2]]
    refine sum_congr ?_ fun _ _ => rfl
    refine Eq.trans (by congr) ((filter_piFinset D _ fun x => ¬ ∀ c, x c ∈ (σ s.verdicts).pass c).trans ?_)
    congr 2
    ext x
    simp only [h _ hp, mem_filter, mem_sdiff, Fintype.mem_piFinset, mem_inter, forall_and]
    tauto

/-- `F` is at most `G` in the sum over each cell. -/
def Below (F G : (Pair → Col → Digit) → State Pair Col Digit → ℝ) : Prop :=
  ∀ s D, Cell s D → ∑ Δ ∈ Fintype.piFinset D, F Δ s ≤ ∑ Δ ∈ Fintype.piFinset D, G Δ s

theorem Below.step {F G : (Pair → Col → Digit) → State Pair Col Digit → ℝ} (h : Below F G) :
    Below (fun Δ s => F Δ (step σ Δ s)) fun Δ s => G Δ (step σ Δ s) := fun s D hD => by
  by_cases hp : (σ s.verdicts).pair ∈ s.marked
  · simp only [step_marked σ _ hp]
    exact h _ D hD
  · rw [sum_step σ hD hp, sum_step σ hD hp]
    exact add_le_add (h _ _ (hD.pass _)) (h _ _ (hD.fail _ _))

theorem Below.play {F G : (Pair → Col → Digit) → State Pair Col Digit → ℝ} (h : Below F G) (n : ℕ) :
    Below (fun Δ s => F Δ (play σ Δ s n)) fun Δ s => G Δ (play σ Δ s n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.step σ

/-- The number of digit vectors that fit. -/
def vol (g : Col → Finset Digit) : ℝ := ∏ c, ((g c).card : ℝ)

theorem vol_nonneg (g : Col → Finset Digit) : 0 ≤ vol g := prod_nonneg fun _ _ => Nat.cast_nonneg _

theorem vol_inter_le (g A : Col → Finset Digit) : vol (fun c => g c ∩ A c) ≤ vol g :=
  prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun _ _ => Nat.cast_le.2 (card_le_card inter_subset_left)

/-- No test raises the mean of `Φ`, a function of the marks and of the digits that fit. -/
def Super (Φ : Set Pair → (Pair → Col → Finset Digit) → ℝ) : Prop :=
  ∀ m G p (A : Col → Finset Digit), p ∉ m →
    vol (fun c => G p c ∩ A c) * Φ m (Function.update G p fun c => G p c ∩ A c) +
      (vol (G p) - vol fun c => G p c ∩ A c) * Φ (insert p m) G ≤ vol (G p) * Φ m G

theorem Super.step {Φ : Set Pair → (Pair → Col → Finset Digit) → ℝ} (h : Super Φ) :
    Below (fun Δ s => Φ (step σ Δ s).marked (step σ Δ s).fits) fun _ s => Φ s.marked s.fits := fun s D hD => by
  by_cases hp : (σ s.verdicts).pair ∈ s.marked
  · simp only [step_marked σ _ hp, le_refl]
  · have e := card_piFinset_update D (σ s.verdicts).pair (D (σ s.verdicts).pair)
    rw [Function.update_eq_self] at e
    rw [sum_step σ hD hp fun _ s => Φ s.marked s.fits, sum_const, sum_const, sum_const, e, card_piFinset_update,
      card_piFinset_update, card_sdiff_of_subset (by
        rw [hD _ hp]; exact Fintype.piFinset_subset _ _ fun _ => inter_subset_left), hD _ hp]
    have le : (Fintype.piFinset fun c => s.fits (σ s.verdicts).pair c ∩ (σ s.verdicts).pass c).card ≤
        (Fintype.piFinset (s.fits (σ s.verdicts).pair)).card :=
      card_le_card (Fintype.piFinset_subset _ _ fun _ => inter_subset_left)
    have := mul_le_mul_of_nonneg_left (h s.marked s.fits _ (σ s.verdicts).pass hp)
      (Nat.cast_nonneg (∏ i ∈ univ.erase (σ s.verdicts).pair, (D i).card))
    simp only [nsmul_eq_mul, Nat.cast_mul]
    rw [Nat.cast_sub le]
    simp only [Fintype.card_piFinset, onPass, onFail]
    simp only [vol, ← Nat.cast_prod] at this
    linarith

/-- The mean of a potential does not grow along a play. -/
theorem Super.play {Φ : Set Pair → (Pair → Col → Finset Digit) → ℝ} (h : Super Φ) (n : ℕ) :
    Below (fun Δ s => Φ (play σ Δ s n).marked (play σ Δ s n).fits) fun _ s => Φ s.marked s.fits := by
  induction n with
  | zero => exact fun _ _ _ => le_rfl
  | succ n ih => exact fun s D hD => (ih.step σ s D hD).trans (h.step σ s D hD)

/-- One if `p` holds, and zero if not. -/
def ind (p : Prop) : ℝ := if p then 1 else 0

theorem ind_pos {p : Prop} (h : p) : ind p = 1 := if_pos h
theorem ind_neg {p : Prop} (h : ¬ p) : ind p = 0 := if_neg h
theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
theorem ind_le {p : Prop} {x : ℝ} (h0 : 0 ≤ x) (h : p → 1 ≤ x) : ind p ≤ x := by
  unfold ind; split_ifs with e; exacts [h e, h0]
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := ind_le (ind_nonneg q) fun e => (ind_pos (h e)).ge

theorem chance_eq {α : Type} [Fintype α] (E : α → Prop) : chance E = (∑ x, ind (E x)) / Fintype.card α := by
  simp only [chance, ind, sum_boole]

/-- The chance of ever reaching a state at which the potential is at least one. -/
theorem Super.hit {Φ : Set Pair → (Pair → Col → Finset Digit) → ℝ} (h : Super Φ) (h0 : ∀ m G, 0 ≤ Φ m G)
    (E : State Pair Col Digit → Prop) (hE : ∀ s, E s → 1 ≤ Φ s.marked s.fits) :
    Below (fun Δ s => ind (∃ t, E (Lasting.play σ Δ s t))) fun _ s => Φ s.marked s.fits := by
  have upTo : ∀ n, Below (fun Δ s => ind (∃ t ≤ n, E (Lasting.play σ Δ s t))) fun _ s => Φ s.marked s.fits := by
    intro n
    induction n with
    | zero =>
      refine fun s D _ => sum_le_sum fun Δ _ => ind_le (h0 _ _) fun ⟨t, ht, e⟩ => ?_
      obtain rfl := Nat.le_zero.1 ht
      exact hE s e
    | succ n ih =>
      intro s D hD
      by_cases e : E s
      · exact sum_le_sum fun Δ _ => ind_le (h0 _ _) fun _ => hE s e
      · refine le_trans (sum_le_sum fun Δ _ => ind_mono fun ⟨t, ht, e'⟩ => ?_) ((ih.step σ s D hD).trans (h.step σ s D hD))
        cases t with
        | zero => exact absurd e' e
        | succ t => exact ⟨t, by omega, e'⟩
  intro s D hD
  have : ∀ Δ, ∃ n, (∃ t, E (Lasting.play σ Δ s t)) → E (Lasting.play σ Δ s n) := fun Δ => by
    by_cases e : ∃ t, E (Lasting.play σ Δ s t)
    · exact ⟨e.choose, fun _ => e.choose_spec⟩
    · exact ⟨0, fun e' => absurd e' e⟩
  choose n hn using this
  exact le_trans (sum_le_sum fun Δ _ => ind_mono fun e => ⟨n Δ, le_sup (mem_univ Δ), hn Δ e⟩) (upTo (univ.sup n) s D hD)

theorem Super.sum {ι : Type} (T : Finset ι) {Φ : ι → Set Pair → (Pair → Col → Finset Digit) → ℝ}
    (h : ∀ i, Super (Φ i)) : Super fun m G => ∑ i ∈ T, Φ i m G := fun m G p A hp => by
  simp only [mul_sum]
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => h i m G p A hp

/-- The value `lo` for a marked pair, and `x` for an unmarked one. -/
def factor (m : Set Pair) (p : Pair) (lo x : ℝ) : ℝ := if p ∈ m then lo else x

theorem factor_mem {m : Set Pair} {p : Pair} (h : p ∈ m) (lo x : ℝ) : factor m p lo x = lo := if_pos h
theorem factor_not {m : Set Pair} {p : Pair} (h : p ∉ m) (lo x : ℝ) : factor m p lo x = x := if_neg h
theorem factor_insert {m : Set Pair} {p q : Pair} (h : p ≠ q) (lo x : ℝ) : factor (insert q m) p lo x = factor m p lo x := by
  by_cases e : p ∈ m
  · rw [factor_mem e, factor_mem (Set.mem_insert_of_mem q e)]
  · rw [factor_not e, factor_not fun e' => e'.elim h e]
theorem le_factor {m : Set Pair} {p : Pair} {lo x a : ℝ} (h : a ≤ lo) (h' : a ≤ x) : a ≤ factor m p lo x := by
  unfold factor; split_ifs; exacts [h, h']

/-- A product of factors, one for each of some distinct pairs. -/
theorem super_prod {ι : Type} [Fintype ι] (e : ι → Pair) (he : Function.Injective e) (lo : ι → ℝ)
    (ψ : ι → (Col → Finset Digit) → ℝ) (h0 : ∀ i, 0 ≤ lo i) (h0' : ∀ i g, 0 ≤ ψ i g)
    (h : ∀ i g (A : Col → Finset Digit), vol (fun c => g c ∩ A c) * ψ i (fun c => g c ∩ A c) +
      (vol g - vol fun c => g c ∩ A c) * lo i ≤ vol g * ψ i g) :
    Super fun m G => ∏ i, factor m (e i) (lo i) (ψ i (G (e i))) := fun m G p A hp => by
  by_cases hi : ∃ i, e i = p
  · obtain ⟨i, rfl⟩ := hi
    have ne : ∀ j ∈ univ.erase i, e j ≠ e i := fun j hj e' => ne_of_mem_erase hj (he e')
    have hR : 0 ≤ ∏ j ∈ univ.erase i, factor m (e j) (lo j) (ψ j (G (e j))) :=
      prod_nonneg fun j _ => le_factor (h0 j) (h0' j _)
    beta_reduce
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i),
      factor_not hp, factor_not hp, factor_mem (Set.mem_insert _ _), Function.update_self,
      prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne j hj)],
      prod_congr rfl (s₁ := univ.erase i) fun j hj => factor_insert (ne j hj) _ _]
    have := mul_le_mul_of_nonneg_right (h i (G (e i)) A) hR
    linarith
  · have ne : ∀ j, e j ≠ p := fun j e' => hi ⟨j, e'⟩
    simp only [Function.update_of_ne (ne _), factor_insert (ne _)]
    linarith

end Glaze.Lasting

end
