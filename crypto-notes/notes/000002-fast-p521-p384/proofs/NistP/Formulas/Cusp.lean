import NistP.Formulas.Levels.Round
import NistP.Formulas.Doubling.DblTangent4m3s
import NistP.Formulas.Addition.MaddTangent10m3s

/-!
# A zero that hides on the cusp

The entries of a table lie over a common denominator.  A chain may treat them as affine points of the
isomorphic curve and keep a denominator `Z` of its own.  If the common denominator is zero, that curve is the cusp
`N^2 = 4 X^3`.  If the zero arises in the level that makes the entries, the results of all its jobs but one are `(0, 0)`,
and a chain of three entries or more whose first two come from different jobs still ends with `Z = 0`.  The chain is made of the programs `dbl-tangent-4m3s`
and `madd-tangent-10m3s` on the state `[X, N, Z, L]`.
-/
namespace NistP.Cusp
open Formulas

variable {F : Type*} [Field F]

/-- STATUS: If the product of the denominators of a level is zero, all its results lie on `N^2 = 4 X^3`, and those
of all jobs but one are `(0, 0)`. -/
theorem level_zero {js : List (Job F)} (h : (round js).2 = 0) :
    ∃ k, ∀ i (hi : i < (round js).1.length), ∀ c ∈ (round js).1[i], c.2 ^ 2 = 4 * c.1 ^ 3 ∧ (i ≠ k → c = 0) := by
  obtain ⟨e₁, e₂⟩ := others_spec (js.map Job.den)
  simp only [round] at h ⊢
  obtain ⟨k, hk, h0⟩ := List.getElem_of_mem (List.prod_eq_zero_iff.1 (e₂ ▸ h))
  refine ⟨k, fun i hi c hc => ?_⟩
  simp only [runJobs, h, List.getElem_zipWith] at hc
  have hl : i ≠ k → (others (js.map Job.den)).1[i]'(by simp [runJobs] at hi; omega) = 0 := fun ne => by
    simp only [e₁, List.getElem_map, List.getElem_range]
    exact List.prod_eq_zero_iff.2 (List.mem_eraseIdx_iff_getElem.2 ⟨k, hk, ne.symm, h0⟩)
  generalize (others (js.map Job.den)).1[i]'_ = l at hc hl
  generalize js[i]'_ = j at hc
  cases j <;> simp only [Job.run, Co.lift, List.mem_cons, List.not_mem_nil, or_false] at hc
  · subst hc; exact ⟨by ring, fun ne => by simp [hl ne]⟩
  · rcases hc with rfl | rfl <;> exact ⟨by ring, fun ne => by simp [hl ne]⟩
  · subst hc; exact ⟨by ring, fun ne => by simp [hl ne]⟩

/-- `k + 1` doublings and the addition of the entry `e = (x, 2 y)`. -/
def window (s : List F) (w : ℕ × Co F) : List F :=
  madd_tangent_10m3s.prog.eval ((dbl_tangent_4m3s.prog.eval^[w.1 + 1] s).take 3 ++ [w.2.1, w.2.2])

/-- The chain from the entry `e`, with `Z = 1` and the tangent's numerator of the cusp. -/
def chain (e : Co F) (ws : List (ℕ × Co F)) : List F := ws.foldl window [e.1, e.2, 1, 3 * e.1 ^ 2]

private theorem doublings (p : F → F → F → F → Prop)
    (hp : ∀ {X N Z L X' N' Z' L'}, p X N Z L → dbl_tangent_4m3s.prog.eval [X, N, Z, L] = [X', N', Z', L'] → p X' N' Z' L')
    (k : ℕ) {X N Z L : F} (h : p X N Z L) :
    ∃ X' N' Z' L', dbl_tangent_4m3s.prog.eval^[k] [X, N, Z, L] = [X', N', Z', L'] ∧ p X' N' Z' L' := by
  induction k generalizing X N Z L with
  | zero => exact ⟨_, _, _, _, rfl, h⟩
  | succ k ih =>
    obtain ⟨_, _, _, _, e⟩ := dbl_tangent_4m3s.shape X N Z L
    rw [Function.iterate_succ_apply, e]
    exact ih (hp h e)

private theorem window_zero {X N Z L : F} (h : Z = 0 ∨ N = 0) (w : ℕ × Co F) :
    ∃ X' N' L', window [X, N, Z, L] w = [X', N', 0, L'] := by
  obtain ⟨X₁, N₁, Z₁, L₁, e₁⟩ := dbl_tangent_4m3s.shape X N Z L
  have z₁ : Z₁ = 0 := dbl_tangent_4m3s.lines e₁ fun _ _ _ _ _ _ _ _ _ _ _ _ _ z => by
    rcases h with rfl | rfl <;> simp [z]
  obtain ⟨X₂, N₂, Z₂, L₂, e₂, rfl⟩ := doublings (fun _ _ Z _ => Z = 0)
    (fun h e => dbl_tangent_4m3s.lines e fun _ _ _ _ _ _ _ _ _ _ _ _ _ z => by simp [z, h]) w.1 (X := X₁) (N := N₁) (L := L₁) z₁
  obtain ⟨X₃, N₃, Z₃, L₃, e₃⟩ := madd_tangent_10m3s.shape X₂ N₂ 0 w.2.1 w.2.2
  obtain rfl : Z₃ = 0 := madd_tangent_10m3s.lines e₃ fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z => by simp [z]
  exact ⟨X₃, N₃, L₃, by rw [window, Function.iterate_succ_apply, e₁, e₂]; exact e₃⟩

private theorem windows_zero (ws : List (ℕ × Co F)) {X N L : F} :
    ∃ X' N' L', ws.foldl window [X, N, 0, L] = [X', N', 0, L'] := by
  induction ws generalizing X N L with
  | nil => exact ⟨_, _, _, rfl⟩
  | cons w ws ih =>
    obtain ⟨_, _, _, e⟩ := window_zero (X := X) (N := N) (L := L) (.inl rfl) w
    rw [List.foldl_cons, e]; exact ih

/-- STATUS: The cusp keeps the zero.  Let a chain start from an entry and add two entries or more, with doublings before
each.  If the first entry lies on `N^2 = 4 X^3` and one of the first two is `(0, 0)`, the chain ends with `Z = 0`. -/
theorem chain_zero {e : Co F} {v w : ℕ × Co F} (ws : List (ℕ × Co F)) (hc : e.2 ^ 2 = 4 * e.1 ^ 3)
    (h0 : e = 0 ∨ v.2 = 0) : (chain e (v :: w :: ws)).getD 2 1 = 0 := by
  have first : ∃ X N Z L, window [e.1, e.2, 1, 3 * e.1 ^ 2] v = [X, N, Z, L] ∧ (Z = 0 ∨ N = 0) := by
    rcases h0 with rfl | h0
    · obtain ⟨_, _, _, e⟩ := window_zero (X := (0 : Co F).1) (Z := 1) (L := 3 * (0 : Co F).1 ^ 2) (.inr rfl) v
      exact ⟨_, _, _, _, e, .inl rfl⟩
    obtain ⟨X, N, Z, L, e₁, hN, -⟩ := doublings (fun X N _ L => N ^ 2 = 4 * X ^ 3 ∧ L = 3 * X ^ 2)
      (fun {X N Z L X' N' Z' L'} h e => dbl_tangent_4m3s.lines e fun g v A D E a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ _ => by
        obtain ⟨h, rfl⟩ := h
        rw [h] at a₁
        subst a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈
        constructor <;> ring) (v.1 + 1) (Z := 1) ⟨hc, rfl⟩
    obtain ⟨X', N', Z', L', e₂⟩ := madd_tangent_10m3s.shape X N Z 0 0
    refine ⟨X', N', Z', L', by rw [window, e₁, h0]; exact e₂, .inr ?_⟩
    refine madd_tangent_10m3s.lines e₂ fun _ _ _ _ _ _ _ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ _ _ => ?_
    subst a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉
    linear_combination (2 * N) * hN
  obtain ⟨_, _, _, _, e₁, h⟩ := first
  obtain ⟨_, _, _, e₂⟩ := window_zero h w
  obtain ⟨_, _, _, e₃⟩ := windows_zero ws
  rw [chain, List.foldl_cons, List.foldl_cons, e₁, e₂, e₃]; rfl

/-- STATUS: If the denominator of a level is zero and the first two entries of a chain of three or more are results of
different jobs of that level, with either sign, the chain ends with `Z = 0`. -/
theorem level_chain_zero {js : List (Job F)} (h : (round js).2 = 0) {i j : ℕ} (hi : i < (round js).1.length)
    (hj : j < (round js).1.length) (ne : i ≠ j) {e : Co F} {v w : ℕ × Co F} (ws : List (ℕ × Co F))
    (he : e ∈ (round js).1[i] ∨ (e.1, -e.2) ∈ (round js).1[i])
    (hv : v.2 ∈ (round js).1[j] ∨ (v.2.1, -v.2.2) ∈ (round js).1[j]) : (chain e (v :: w :: ws)).getD 2 1 = 0 := by
  obtain ⟨k, hk⟩ := level_zero h
  have sign : ∀ {n} (hn : n < (round js).1.length) {c : Co F}, c ∈ (round js).1[n] ∨ (c.1, -c.2) ∈ (round js).1[n] →
      c.2 ^ 2 = 4 * c.1 ^ 3 ∧ (n ≠ k → c = 0) := by
    rintro n hn c (hc | hc)
    · exact hk n hn c hc
    · obtain ⟨a, b⟩ := hk n hn _ hc
      exact ⟨by simpa using a, fun ne => by simpa [Prod.ext_iff] using b ne⟩
  refine chain_zero ws (sign hi he).1 ?_
  by_cases hik : i = k
  · exact .inr ((sign hj hv).2 (by omega))
  · exact .inl ((sign hi he).2 hik)

/-- STATUS: With two entries only, the colliding one on top, the chain can end with `Z ≠ 0`. -/
theorem two_entries : (chain ((1 : ℚ), 2) [(0, (0, 0))]).getD 2 0 ≠ 0 := by decide +kernel

/-- STATUS: With three entries on the cusp of which only the last is `(0, 0)`, the chain can end with `Z ≠ 0`. -/
theorem three_entries : (chain ((1 : ℚ), 2) [(0, (4, 16)), (0, (0, 0))]).getD 2 0 ≠ 0 := by decide +kernel

end NistP.Cusp
