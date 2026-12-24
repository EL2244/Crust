import CallerProg.Text
import Caller.Stmt
/-! Namings as lists: the numbers in the line of sizes, plain lines, and the tests that the lines of a naming pass. -/
namespace Threshold.Caller
open Classical

/-- The numbers in a string, cut off at 255. -/
def scan (s : List Nat × Nat × Nat) (x : Nat) : List Nat × Nat × Nat :=
  if 48 ≤ x ∧ x ≤ 57 then (s.1, min (10 * s.2.1 + x - 48) 255, 1) else if s.2.2 = 1 then (s.1 ++ [s.2.1], 0, 0) else s
def numbers (s : Bytes) : List Nat := ((s ++ [0]).foldl scan ([], 0, 0)).1
def gap (i : Nat) : Bytes := if i = 0 then [] else if i % 4 = 0 then [44, 32] else [32]
/-- The first n numbers of u, in groups of four. -/
def render (u : Nat → Nat) : Nat → Bytes
  | 0 => []
  | n + 1 => render u n ++ gap n ++ dec (u n)
def Sizes.four (c : Sizes) : List Nat := [c.T, c.f, c.N, c.b]
def sizesText (cs : List Sizes) : Bytes := join ", " (cs.map fun c => join " " ([c.T, c.f, c.N, c.b].map dec))

theorem scan_dec (l : List Nat) (x : Nat) (h : x < 255) : (dec x).foldl scan (l, 0, 0) = (l, x, 1) := by
  induction x using Nat.strongRecOn with
  | _ x ih =>
    rw [dec_eq]; split
    · simp [scan]; rw [if_pos (by omega)]; simp; omega
    · rw [List.foldl_append, ih _ (by omega) (by omega)]
      simp [scan]; rw [if_pos (by omega)]; simp; omega
theorem scan_render (u : Nat → Nat) (n : Nat) (h : ∀ i ≤ n, u i < 255) :
    (render u (n + 1)).foldl scan ([], 0, 0) = ((List.range n).map u, u n, 1) := by
  induction n with
  | zero => simp [render, gap, scan_dec _ _ (h 0 (by omega))]
  | succ n ih =>
    rw [render, List.foldl_append, List.foldl_append, ih fun i hi => h i (by omega)]
    have : (gap (n + 1)).foldl scan ((List.range n).map u, u n, 1) = ((List.range (n + 1)).map u, 0, 0) := by
      unfold gap; rw [if_neg (by omega)]; split <;> simp [scan, List.range_succ]
    rw [this, scan_dec _ _ (h _ (by omega))]
theorem numbers_render (u : Nat → Nat) (n : Nat) (h : ∀ i < n, u i < 255) : numbers (render u n) = (List.range n).map u := by
  cases n with
  | zero => simp [numbers, render, scan]
  | succ n => rw [numbers, List.foldl_append, scan_render u n fun i hi => h i (by omega)]; simp [scan, List.range_succ]
theorem render_congr {u v : Nat → Nat} {n : Nat} (h : ∀ i < n, u i = v i) : render u n = render v n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [render, render, ih fun i hi => h i (by omega), h n (by omega)]
theorem intercalate_concat (s : Bytes) : ∀ (l : List Bytes) (a : Bytes), s.intercalate (l ++ [a]) = s.intercalate l ++ (if l = [] then [] else s) ++ a
  | [], a => by simp [List.intercalate]
  | [b], a => by simp [List.intercalate]
  | b :: c :: l, a => by
    have := intercalate_concat s (c :: l) a
    simp [List.intercalate] at this ⊢; exact this
/-- The groups of four numbers. -/
def groups (u : Nat → Nat) (k : Nat) : List Sizes := (List.range k).map fun i => ⟨u (4 * i), u (4 * i + 1), u (4 * i + 2), u (4 * i + 3)⟩
theorem render_groups (u : Nat → Nat) (k : Nat) : render u (4 * k) = sizesText (groups u k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : str ", " = [44, 32] := by decide
    have e' : str " " = [32] := by decide
    rw [show 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 by omega, render, render, render, render, ih]
    unfold sizesText groups join
    rw [List.range_succ, List.map_append, List.map_append, List.map_singleton, List.map_singleton, intercalate_concat, e, e']
    have g1 : gap (4 * k + 1) = [32] := by unfold gap; rw [if_neg (by omega), if_neg (by omega)]
    have g2 : gap (4 * k + 1 + 1) = [32] := by unfold gap; rw [if_neg (by omega), if_neg (by omega)]
    have g3 : gap (4 * k + 1 + 1 + 1) = [32] := by unfold gap; rw [if_neg (by omega), if_neg (by omega)]
    rw [g1, g2, g3]
    cases k with
    | zero => simp [gap, List.intercalate]
    | succ k => simp [gap, List.intercalate, show 4 * (k + 1) % 4 = 0 by omega]
def flat (cs : List Sizes) (j : Nat) : Nat := (cs.getD (j / 4) ⟨0, 0, 0, 0⟩).four.getD (j % 4) 0
theorem groups_flat (cs : List Sizes) : groups (flat cs) cs.length = cs := by
  apply List.ext_getElem (by simp [groups])
  intro i h1 h2
  simp [groups, flat, Sizes.four, show 4 * i / 4 = i by omega, show (4 * i + 1) / 4 = i by omega, show (4 * i + 2) / 4 = i by omega,
    show (4 * i + 3) / 4 = i by omega, show (4 * i + 1) % 4 = 1 by omega, show (4 * i + 2) % 4 = 2 by omega, show (4 * i + 3) % 4 = 3 by omega, h2]
theorem Sizes.Fit.small {c : Sizes} (h : c.Fit) : c.T ≤ 128 ∧ c.f < 64 ∧ c.N ≤ 128 ∧ c.b ≤ 128 := by
  unfold Sizes.Fit Sizes.least at h; omega
theorem flat_lt {cs : List Sizes} (h : ∀ c ∈ cs, c.Fit) (j : Nat) (hj : j < 4 * cs.length) : flat cs j < 255 := by
  have m : j / 4 < cs.length := by omega
  have := (h _ (List.getElem_mem m)).small
  unfold flat Sizes.four
  rw [List.getD_eq_getElem?_getD (l := cs), List.getElem?_eq_getElem m, Option.getD_some]
  have : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  rcases this with e | e | e | e <;> simp [e] <;> omega
theorem numbers_sizes {cs : List Sizes} (h : ∀ c ∈ cs, c.Fit) : numbers (sizesText cs) = (List.range (4 * cs.length)).map (flat cs) := by
  conv => lhs; rw [← groups_flat cs, ← render_groups]
  exact numbers_render _ _ (flat_lt h)
theorem sizesText_inj {a b : List Sizes} (ha : ∀ c ∈ a, c.Fit) (hb : ∀ c ∈ b, c.Fit) (h : sizesText a = sizesText b) : a = b := by
  have e := numbers_sizes ha
  rw [h, numbers_sizes hb] at e
  have l : b.length = a.length := by have := congrArg List.length e; simp at this; omega
  rw [← groups_flat a, ← groups_flat b, l]
  rw [l] at e
  have k : ∀ j < 4 * a.length, flat a j = flat b j := fun j hj => ((List.map_inj_left.1 e) j (List.mem_range.2 hj)).symm
  unfold groups
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.1 hi
  rw [k _ (by omega), k (4 * i + 1) (by omega), k (4 * i + 2) (by omega), k (4 * i + 3) (by omega)]

theorem Plain.line {l : Bytes} (h : Plain l) : 10 ∉ l := fun m => by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem m
  have := (h i hi).1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, e] at this; omega
/-- The test on byte j of a text. -/
def Good (t : Bytes) (j : Nat) : Prop := t.getD j 0 = 10 ∨ 32 ≤ t.getD j 0 ∧ t.getD j 0 ≤ 126 ∧ (t.getD j 0 = 32 → 32 < t.getD (j + 1) 0)
theorem good_iff : ∀ (ls : List Bytes), (∀ l ∈ ls, 10 ∉ l) → ((∀ j < (unlines ls).length, Good (unlines ls) j) ↔ ∀ l ∈ ls, Plain l)
  | [], _ => by simp [unlines]
  | l :: ls, h => by
    rw [unlines_cons, List.forall_mem_cons, ← good_iff ls fun l m => h l (by simp [m])]
    have h1 : ∀ j < l.length, (l ++ 10 :: unlines ls).getD j 0 = l.getD j 0 := fun j hj => by simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
    have h2 : (l ++ 10 :: unlines ls).getD l.length 0 = 10 := by simp [List.getD_eq_getElem?_getD]
    have h3 : ∀ j, (l ++ 10 :: unlines ls).getD (l.length + 1 + j) 0 = (unlines ls).getD j 0 := fun j => by
      simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_append_right (by omega), show l.length + 1 + j - l.length = j + 1 by omega]; rfl
    have h4 : l.getD l.length 0 = 0 := by simp [List.getD_eq_getElem?_getD]
    have h5 : ∀ j < l.length, l.getD j 0 ≠ 10 := fun j hj e => h l (by simp) (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at e; exact e ▸ List.getElem_mem hj)
    have n : (l ++ 10 :: unlines ls).length = l.length + 1 + (unlines ls).length := by simp; omega
    have k : ∀ j < l.length, (32 < (l ++ 10 :: unlines ls).getD (j + 1) 0 ↔ 32 < l.getD (j + 1) 0) := fun j hj => by
      by_cases e : j + 1 = l.length
      · rw [e, h2, h4]; omega
      · rw [h1 _ (by omega)]
    rw [n]
    constructor
    · intro g
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · have := g j (by omega); unfold Good at this; rw [h1 j hj, k j hj] at this; exact this.resolve_left (h5 j hj)
      · have := g (l.length + 1 + j) (by omega); unfold Good at this ⊢; rwa [h3, Nat.add_assoc _ j, h3] at this
    · intro ⟨a, b⟩ j hj
      unfold Good
      by_cases e : j < l.length
      · rw [h1 j e, k j e]; exact .inr (a j e)
      · by_cases e' : j = l.length
        · rw [e', h2]; exact .inl rfl
        · obtain ⟨i, rfl⟩ : ∃ i, j = l.length + 1 + i := ⟨j - l.length - 1, by omega⟩
          rw [h3, Nat.add_assoc _ i, h3]; exact b i (by omega)

end Threshold.Caller
