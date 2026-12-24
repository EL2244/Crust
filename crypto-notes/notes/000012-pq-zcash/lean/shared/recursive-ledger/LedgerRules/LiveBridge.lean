import LedgerRules.RecursiveNode
import LedgerRules.LiveGap
import LedgerRules.SafeBase
/-! The model's trees, frontiers and gap files agree with AppendTrees and Gap. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W)
abbrev nd (t : Nat) : W → W → W := fun a b => o.H t [a, b]
theorem root_eq (t d xs) : root o t d xs = AppendTrees.root (nd o t) (zero o) d xs := by
  induction d generalizing xs with
  | zero => cases xs <;> rfl
  | succ d ih => cases xs with
    | nil => rfl
    | cons a r => simp only [root, AppendTrees.root, ih]
theorem climb_eq (t x) (p : Path W Bool) : (val o).climb t x p = AppendTrees.climb (nd o t) x p := by
  unfold Alg.climb AppendTrees.climb; congr; funext c s; cases h : s.1 <;> simp [val, AppendTrees.step, h]
theorem ofBits_eq (p : Path W Bool) : ofBits (p.map (·.1)) = AppendTrees.idx p := by
  induction p with
  | nil => rfl
  | cons s r ih => simp only [AppendTrees.idx, ← ih]; simp [ofBits]; omega
theorem getD_take (xs : List W) (n j z) (h : j < n) : (xs.take n).getD j z = xs.getD j z := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, h]
theorem getD_drop (xs : List W) (n j z) : (xs.drop n).getD j z = xs.getD (n + j) z := by
  simp [List.getD_eq_getElem?_getD]
theorem path_down (f : W → W → W) (z d) (xs : List W) (i) (h : i < 2^(d+1)) : AppendTrees.path f z (d+1) xs i =
    if i < 2^d then AppendTrees.path f z d (xs.take (2^d)) i ++ [(false, AppendTrees.root f z d (xs.drop (2^d)))]
    else AppendTrees.path f z d (xs.drop (2^d)) (i - 2^d) ++ [(true, AppendTrees.root f z d (xs.take (2^d)))] := by
  induction d generalizing xs i with
  | zero =>
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · simp [AppendTrees.path, AppendTrees.sib]
    · simp [AppendTrees.path, AppendTrees.sib, List.getElem?_take]
  | succ d ih =>
    have e : 2^(d+1) = 2 * 2^d := by omega
    rw [AppendTrees.path, ih _ _ (by omega), e, AppendTrees.root_up, AppendTrees.root_up, AppendTrees.up_take, AppendTrees.up_drop]
    by_cases c : i < 2 * 2^d
    · rw [if_pos (by omega), if_pos c, AppendTrees.path, AppendTrees.up_take, getD_take _ _ _ _ (by unfold AppendTrees.sib; split <;> omega)]; rfl
    · rw [if_neg (by omega), if_neg c, AppendTrees.path, AppendTrees.up_drop, getD_drop,
        show (i - 2 * 2^d) % 2 = i % 2 by omega, show (i - 2 * 2^d) / 2 = i / 2 - 2^d by omega,
        show 2 * 2^d + AppendTrees.sib (i - 2 * 2^d) = AppendTrees.sib i by unfold AppendTrees.sib; split <;> split <;> omega]; rfl
theorem pathOf_eq (t d xs i) (h : i < 2^d) : pathOf o t d xs i = AppendTrees.path (nd o t) (zero o) d xs i := by
  induction d generalizing xs i with
  | zero => rfl
  | succ d ih =>
    rw [path_down _ _ _ _ _ h, pathOf, root_eq, root_eq]
    split
    · rw [ih _ _ ‹_›]
    · rw [ih _ _ (by omega)]
@[simp] theorem pathOf_length (t d xs i) : (pathOf o t d xs i).length = d := by
  induction d generalizing xs i with
  | zero => rfl
  | succ d ih => unfold pathOf; split <;> simp [ih]
/-- the frontier of a list -/
def frOf (t d : Nat) (xs : List W) : Fr W := xs.foldl (Fr.push o t) (Fr.new d)
theorem frOf_snoc (t d xs y) : frOf o t d (xs ++ [y]) = (frOf o t d xs).push o t y := by simp [frOf]
theorem foldl_push (t) (xs : List W) (r : Fr W) :
    xs.foldl (Fr.push o t) (none :: r) = AppendTrees.odd xs :: (AppendTrees.upF (nd o t) xs).foldl (Fr.push o t) r := by
  fun_induction AppendTrees.upF (nd o t) xs generalizing r with
  | case1 a b t ih => simp [Fr.push, AppendTrees.odd, ih]
  | case2 xs h => match xs, h with
    | [], _ => rfl
    | [a], _ => rfl
    | a :: b :: t, h => exact (h _ _ _ rfl).elim
theorem frOf_succ (t d xs) : frOf o t (d+1) xs = AppendTrees.odd xs :: frOf o t d (AppendTrees.upF (nd o t) xs) := foldl_push o t xs _
@[simp] theorem push_length (t) (f : Fr W) (x) : (f.push o t x).length = f.length := by
  fun_induction Fr.push o t f x <;> simp_all
@[simp] theorem frOf_length (t d xs) : (frOf o t d xs).length = d := by
  have : ∀ f : Fr W, (xs.foldl (Fr.push o t) f).length = f.length := by
    induction xs with
    | nil => simp
    | cons a r ih => intro f; simp [ih]
  simp [frOf, this, Fr.new]
theorem up_eq (t a f) : Fr.up o t a f = AppendTrees.carry (nd o t) (zero o) f a := by cases a <;> cases f <;> rfl
theorem frOf_carry (t d) (xs : List W) (c) (h : xs.length < 2^d) :
    ((frOf o t d xs).foldl (Fr.up o t) c).getD (zero o) = AppendTrees.root (nd o t) (zero o) d (xs ++ c.toList) := by
  induction d generalizing xs c with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; cases c <;> rfl
  | succ d ih => rw [frOf_succ, List.foldl_cons, ih _ _ (by rw [AppendTrees.upF_length]; omega), AppendTrees.root_up, AppendTrees.up_carry, up_eq]
/-- frontier root = tree root -/
theorem frOf_root (t d) (xs : List W) (h : xs.length < 2^d) : (frOf o t d xs).root o t = root o t d xs := by
  simpa [Fr.root, root_eq] using frOf_carry o t d xs none h
/-- a slot on top of a frontier that is not full -/
theorem push_top (t d) (xs : List W) (g : Fr W) (y) (h : xs.length + 1 < 2^d) :
    Fr.push o t (frOf o t d xs ++ g) y = frOf o t d (xs ++ [y]) ++ g := by
  rw [frOf_snoc]
  induction d generalizing xs y with
  | zero => omega
  | succ d ih =>
    rw [frOf_succ]
    cases q : AppendTrees.odd xs with
    | none => rfl
    | some a =>
      have : xs.length % 2 = 1 := by rw [AppendTrees.odd_eq] at q; split at q; assumption; cases q
      simp only [List.cons_append, Fr.push]; rw [ih _ _ (by rw [AppendTrees.upF_length]; omega)]
theorem root_top (t) (f : Fr W) (r) : Fr.root o t (f ++ [some r]) = o.H t [r, f.root o t] := by
  simp only [Fr.root, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases f.foldl (Fr.up o t) none <;> rfl
theorem climb_pathOf (t d xs i) (h : i < xs.length) (hd : i < 2^d) :
    (val o).climb t (xs.getD i (zero o)) (pathOf o t d xs i) = root o t d xs := by
  rw [climb_eq, pathOf_eq _ _ _ _ _ hd, root_eq, AppendTrees.climb_path _ _ _ _ _ h hd]
theorem bits_pathOf (t d xs i) (hd : i < 2^d) : ofBits ((pathOf o t d xs i).map (·.1)) = i := by
  rw [ofBits_eq, pathOf_eq _ _ _ _ _ hd, AppendTrees.idx_path _ _ _ _ _ hd]
theorem climb_app (t x) (p q : Path W Bool) : (val o).climb t x (p ++ q) = (val o).climb t ((val o).climb t x p) q := by
  simp [Alg.climb]

/-! Calls, in the form used by NC. -/
def tag (t : Nat) (A : List (W × W)) : List (Safe.Call W) := A.map fun u => (t, [u.1, u.2])
def climbCalls (t : Nat) (x : W) (p : Path W Bool) : List (Safe.Call W) := tag t (AppendTrees.calls (nd o t) x p)
def rootCalls (t d : Nat) (xs : List W) : List (Safe.Call W) := tag t (AppendTrees.tcalls (nd o t) (zero o) d xs)
theorem not_bad {D t A B} (n : Safe.NC o.H (zero o) D) (a : tag t A ⊆ D) (b : tag t B ⊆ D) :
    ¬ AppendTrees.Bad (nd o t) (zero o) A B := by
  rintro ⟨u, hu, h | ⟨v, hv, ne, e⟩⟩
  · exact n.ne (a (List.mem_map_of_mem hu)) h
  · have := (n.args (a (List.mem_map_of_mem hu)) (b (List.mem_map_of_mem hv)) e).2
    exact ne (Prod.ext (by simp_all) (by simp_all))
theorem climb_unique {D t d xs x} {p : Path W Bool} (n : Safe.NC o.H (zero o) D) (a : climbCalls o t x p ⊆ D)
    (b : rootCalls o t d xs ⊆ D) (hl : p.length = d) (h : (val o).climb t x p = root o t d xs) :
    x = xs.getD (ofBits (p.map (·.1))) (zero o) ∧ p = pathOf o t d xs (ofBits (p.map (·.1))) := by
  rw [climb_eq, root_eq] at h
  rw [ofBits_eq, pathOf_eq _ _ _ _ _ (hl ▸ AppendTrees.idx_lt p)]
  exact (AppendTrees.climb_sound _ _ d xs x p hl h).resolve_right (not_bad o n a b)

theorem gaps_eq (l : List W) : gaps o l = Gap.gaps (zero o) l (zero o) := by
  have : ∀ a, (a :: l).zip (l ++ [zero o]) = Gap.gaps a l (zero o) := by
    induction l with
    | nil => intro a; rfl
    | cons b r ih => intro a; simp only [Gap.gaps, ← ih]; rfl
  exact this _
theorem insW_perm (x) (l : List W) : (insW o x l).Perm (x :: l) := by
  induction l with
  | nil => exact .refl _
  | cons y r ih => unfold insW; split
                   · exact (ih.cons y).trans (.swap ..)
                   · exact .refl _
theorem sortW_perm (l : List W) : (sortW o l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons y r ih => exact (insW_perm o y _).trans (ih.cons y)
theorem sortW_sorted (h : Gap.Ord o.lt) (l : List W) : Gap.Sorted o.lt (sortW o l) := by
  induction l with
  | nil => exact .nil
  | cons x r ih =>
    show Gap.Sorted o.lt (insW o x (sortW o r))
    generalize sortW o r = s at ih
    induction s with
    | nil => simp [insW]
    | cons y s ih' =>
      have ih := List.pairwise_cons.1 ih
      unfold insW; split
      · next c =>
        refine List.pairwise_cons.2 ⟨fun a m => ?_, ih' ih.2⟩
        rcases List.mem_cons.1 ((insW_perm o x s).mem_iff.1 m) with rfl | m
        · exact h.asy c
        · exact ih.1 a m
      · next c =>
        have c : o.lt y x = false := by simpa using c
        refine List.pairwise_cons.2 ⟨fun a m => ?_, List.pairwise_cons.2 ih⟩
        rcases List.mem_cons.1 m with rfl | m
        · exact c
        · exact h.neg c (ih.1 a m)
/-- insertion sort = merge sort = a function of the multiset -/
theorem sortW_eq (h : Gap.Ord o.lt) (l : List W) : sortW o l = Gap.sort o.lt l := by
  refine List.Perm.eq_of_pairwise (le := fun a b => o.lt b a = false) (fun a b _ _ p q => ?_)
    (sortW_sorted o h l) (Gap.sorted_sort h l) ((sortW_perm o l).trans (List.mergeSort_perm _ _).symm)
  refine Classical.byContradiction fun e => ?_
  rcases h.tot _ _ e with s | s <;> simp_all
theorem gapLeaves_eq (h : Gap.Ord o.lt) (l) : gapLeaves o l = Gap.leaves o.lt (nd o DomainTagNumber.gap) (zero o) (zero o) l := by
  rw [gapLeaves, gaps_eq, sortW_eq o h]; rfl
theorem gapLeaves_perm (h : Gap.Ord o.lt) {l l' : List W} (p : l.Perm l') : gapLeaves o l = gapLeaves o l' := by
  rw [gapLeaves, gapLeaves, sortW_eq o h, sortW_eq o h, Gap.sort_perm h p]
end LedgerRules.ChainCircuits
