import Graupel.Keygen.Program.Proof.Clear
/-! # A value reads no mask of its own round or of a later one, so the masks are solved in order -/
noncomputable section
namespace Graupel.Keygen.Program
open Classical Finset Layout
open Moulin (Fp coords)
open Moulin.Proof (psi)
open MoulinUnaided.Box (root unity cubeRoot)
open Common Whole
variable {V : ℕ → Fp} {l : Line} {n i : ℕ}

/-! ## What the forms read -/
theorem value_early (hn : n < 18) (hl : l ∈ rounds n) (hi : i < l.len) : value V l i ∈ Clear (before n) :=
  value_clear (before_prefix hn.le).subset (reads n hn l hl) hi
theorem value_mem (hn : n < 18) (hl : l ∈ rounds n) (hi : i < l.len) : value V l i ∈ On (before n) :=
  Clear.le (value_early hn hl hi)
theorem kept_clear (o : Out) : kept V o ∈ Clear order := by
  have low {v j : ℕ} (hv : v < 98304) (hj : j < 6) : Early order (stack v j) := .all ((stack_lt hv hj).trans (by norm_num))
  have row {v j g : ℕ} (hv : v < 98304) (hj : j < 3) (hg : g < 3) : cell (prod (stack v j) (stack v (3 + g))) ∈ Clear order :=
    (meets_row hv hj hg).clear (low hv (by omega)) (low hv (by omega)) fun e => by have := stack_inj (by omega) (by omega) e; omega
  have long (k : Fin 256974) : cell (longMask k) ∈ Clear order := (low (by omega) (by omega)).clear
  have few (r : Fin 16) : small r < 98304 := by unfold small; omega
  rcases o with (j | k | ⟨k, j⟩) | ⟨r, j | k | ⟨k, j⟩⟩
  · exact (Early.key j.2).clear
  · exact add_mem (long k) (Submodule.smul_mem _ _ unit_clear)
  · exact add_mem (add_mem (row (by omega) j.2 (by omega)) (Submodule.smul_mem _ _ (long k)))
      (Submodule.smul_mem _ _ (Early.key j.2).clear)
  · exact (low (few r) (by omega)).clear
  · exact (low (few r) (by omega)).clear
  · exact row (few r) j.2 k.2
theorem kept_mem (o : Out) : kept V o ∈ On order := Clear.le (kept_clear o)
theorem round_of (hl : l ∈ order) : ∃ n < 18, l ∈ rounds n := by
  obtain ⟨n, hn, hl⟩ := List.mem_flatMap.1 hl
  exact ⟨n, (List.mem_range'_1.1 hn).2, hl⟩
theorem forms_in_clear {f : Val} (hf : f ∈ forms V order) : f ∈ Clear order := by
  obtain ⟨l, hl, hf⟩ := List.mem_flatMap.1 hf
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
  have hi := List.mem_range.1 hi
  obtain ⟨n, hn, hr⟩ := round_of hl
  refine sub_mem (Clear.mono (before_prefix hn.le).subset (value_early hn hr hi)) ?_
  rcases e : l.mask i with _ | a
  exacts [zero_mem _, (Early.mask (List.Subset.refl _) hl hi e).clear]
theorem forms_mem {f : Val} (hf : f ∈ shown.map cell ++ forms V order) : f ∈ On order := by
  rcases List.mem_append.1 hf with hf | hf
  · obtain ⟨_, hx, rfl⟩ := List.mem_map.1 hf
    obtain ⟨a, s, rfl⟩ := mem_shown'.1 hx
    exact Submodule.subset_span ⟨_, .inr (.inr ⟨a, a, .source s, .source s, (meets_source s).1, rfl⟩), rfl⟩
  · exact Clear.le (forms_in_clear hf)
/-- A form in a span of places takes equal values at two assignments that agree on these places. -/
theorem span_agree {A : Set ℕ} {f : Val} (hf : f ∈ Submodule.span Fp (cell '' A)) {σ τ : ℕ → Fp} (e : ∀ a ∈ A, σ a = τ a) :
    f σ = f τ := by
  induction hf using Submodule.span_induction with
  | mem _ h => obtain ⟨a, ha, rfl⟩ := h; exact e a ha
  | zero => rfl
  | add _ _ _ _ a b => rw [Pi.add_apply, Pi.add_apply, a, b]
  | smul _ _ _ a => rw [Pi.smul_apply, Pi.smul_apply, a]
theorem Clear.unread {f : Val} (hf : f ∈ Clear order) {a : ℕ} (ha : a ∈ shown) : f (Pi.single a 1) = 0 := by
  induction hf using Submodule.span_induction with
  | mem _ h => obtain ⟨b, hb, rfl⟩ := h; exact Pi.single_eq_of_ne (by rintro rfl; exact hb.2 ha) 1
  | zero => rfl
  | add _ _ _ _ x y => rw [Pi.add_apply, x, y, add_zero]
  | smul _ _ _ x => rw [Pi.smul_apply, x, smul_zero]
/-- No opened form reads a square that the engine opened at once. -/
theorem forms_clear {f : Val} (hf : f ∈ forms V order) {a : ℕ} (ha : a ∈ shown) : f (Pi.single a 1) = 0 :=
  Clear.unread (forms_in_clear hf) ha
theorem On.agree {ls : List Line} {f : Val} (hf : f ∈ On ls) {x y : Cells} (e : ∀ a, Early ls a → x (spot a) = y (spot a)) :
    f (places x) = f (places y) := by
  have low (a) (h : Early ls a) : places x a = places y a := by rw [places_low x h.1, places_low y h.1, e a h]
  refine span_agree hf ?_
  rintro a (rfl | h | ⟨b, c, hb, hc, m, rfl⟩)
  · rw [places_one, places_one]
  · exact low a h
  · rw [places_prod x b c m.mem.1 m.mem.2, places_prod y b c m.mem.1 m.mem.2, low b hb, low c hc]

/-! ## Equations with ranks
Equation e sets the unknown at place e, and its right side reads only unknowns that equations of lower rank set. -/
section Ranked
variable {E S α : Type} {place : E → S} {rank : E → ℕ} {F : E → (S → α) → α}
  (reads : ∀ e x y, (∀ s, (∀ d, place d = s → rank d < rank e) → x s = y s) → F e x = F e y)
include reads
theorem ranked_unique {x y : S → α} (hx : ∀ e, x (place e) = F e x) (hy : ∀ e, y (place e) = F e y)
    (off : ∀ s, (¬ ∃ e, place e = s) → x s = y s) : x = y := by
  have cases (s) (h : ∀ e, place e = s → x (place e) = y (place e)) : x s = y s := by
    by_cases c : ∃ e, place e = s
    · obtain ⟨e, rfl⟩ := c; exact h e rfl
    · exact off s c
  have all (e) : x (place e) = y (place e) := by
    induction e using (measure rank).wf.induction with
    | _ e ih => rw [hx, hy, reads e x y fun s lt => cases s fun d hd => ih d (lt d hd)]
  exact funext fun s => cases s fun e _ => all e
theorem ranked_exists (inj : place.Injective) {N : ℕ} (top : ∀ e, rank e < N) (x : S → α) :
    ∃ y, (∀ s, (¬ ∃ e, place e = s) → y s = x s) ∧ ∀ e, y (place e) = F e y := by
  let T (y : S → α) : S → α := place.extend (F · y) x
  have on (y e) : T y (place e) = F e y := inj.extend_apply ..
  have off (y s) (c : ¬ ∃ e, place e = s) : T y s = x s := Function.extend_apply' _ _ _ c
  have settled : ∀ n s, (∀ d, place d = s → rank d < n) → T^[n] x s = T (T^[n] x) s := fun n => by
    induction n with
    | zero => exact fun s lt => (off x s fun ⟨e, c⟩ => absurd (lt e c) (Nat.not_lt_zero _)).symm
    | succ n ih =>
      intro s lt
      rw [Function.iterate_succ_apply']
      by_cases c : ∃ e, place e = s
      · obtain ⟨e, rfl⟩ := c
        rw [on, on]
        exact reads e _ _ fun s' lt' => ih s' fun d hd => by have := lt e rfl; have := lt' d hd; omega
      · rw [off _ s c, off _ s c]
  exact ⟨T^[N] x, fun s c => (settled N s fun d _ => top d).trans (off _ s c), fun e => (settled N _ fun d _ => top d).trans (on _ e)⟩
end Ranked

/-! ## The masked openings as such equations -/
/-- A masked opening: its line, its number and the place of its mask. -/
structure Opening where
  (l : Line) (i a : ℕ) (line : l ∈ order) (lt : i < l.len) (mask : l.mask i = some a)
namespace Opening
def place (e : Opening) : Moulin.Engine.Spot := spot e.a
def rank (e : Opening) : ℕ := order.idxOf e.l
def solve (V : ℕ → Fp) (e : Opening) (x : Cells) : Fp := value V e.l e.i (places x) - told V e.l e.i
theorem low (e : Opening) : e.a < 16384 * 95 := (once e.l e.line e.i e.lt e.a e.mask).1
theorem place_inj : place.Injective := fun d e h => by
  have a : d.a = e.a := spot_inj (by have := d.low; omega) (by have := e.low; omega) h
  have ⟨b, c⟩ := (once e.l e.line e.i e.lt e.a e.mask).2.2 d.l d.line d.i d.lt (a ▸ d.mask)
  cases d; cases e; cases a; cases b; cases c; rfl
theorem earlier : ∀ n < 18, ∀ l ∈ rounds n, ∀ m ∈ before n, order.idxOf m < order.idxOf l := by decide +kernel
theorem solve_reads (e : Opening) (x y : Cells) (h : ∀ s, (∀ d, place d = s → rank d < rank e) → x s = y s) :
    solve V e x = solve V e y := by
  obtain ⟨n, hn, hr⟩ := round_of e.line
  rw [solve, solve, On.agree (value_mem hn hr e.lt) fun a ha => h _ fun d hd => ?_]
  have same : d.a = a := spot_inj (by have := d.low; omega) (by have := ha.1; omega) hd
  exact earlier n hn _ hr _ (ha.2 d.l d.line d.i d.lt (same ▸ d.mask))
theorem masked_iff {x : Cells} : Masked (places x) V ↔ ∀ e, x (place e) = solve V e x := by
  refine ⟨fun h e => ?_, fun h l i a hl hi m => ?_⟩
  · rw [solve, h e.line e.lt e.mask, places_low x e.low, sub_sub_cancel, place]
  · rw [places_low x (low ⟨l, i, a, hl, hi, m⟩)]
    exact eq_sub_of_add_eq' (eq_sub_iff_add_eq.1 (h ⟨l, i, a, hl, hi, m⟩))
theorem masks_iff {s} : (∃ a, Masks a ∧ s = spot a) ↔ ∃ e, place e = s :=
  ⟨fun ⟨a, ⟨l, hl, i, hi, m⟩, e⟩ => ⟨⟨l, i, a, hl, hi, m⟩, e.symm⟩, fun ⟨e, h⟩ => ⟨e.a, ⟨e.l, e.line, e.i, e.lt, e.mask⟩, h.symm⟩⟩
end Opening
open Opening
theorem solve_exists (V : ℕ → Fp) (x : Cells) :
    ∃ y : Cells, (∀ s, (¬ ∃ a, Masks a ∧ s = spot a) → y s = x s) ∧ Masked (places y) V := by
  simp only [masks_iff, masked_iff]
  exact ranked_exists solve_reads place_inj (fun e => List.idxOf_lt_length_of_mem e.line) x
theorem solve_unique {x y : Cells} (hx : Masked (places x) V) (hy : Masked (places y) V)
    (e : ∀ s, (¬ ∃ a, Masks a ∧ s = spot a) → x s = y s) : x = y :=
  ranked_unique solve_reads (masked_iff.1 hx) (masked_iff.1 hy) fun s c => e s (mt masks_iff.1 c)
end Graupel.Keygen.Program
