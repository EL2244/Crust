import LedgerRules.AppendOnlyTree
/-! Gap files: sort, adjacent pairs between two end words, one tree. -/
namespace LedgerRules.Gap
variable {W : Type} (lt : W → W → Bool)

/-- lt is a strict total order -/
structure Ord : Prop where
  irr : ∀ a, lt a a = false
  tr : ∀ a b c, lt a b = true → lt b c = true → lt a c = true
  tot : ∀ a b, a ≠ b → lt a b = true ∨ lt b a = true

def sort (F : List W) : List W := F.mergeSort fun a b => !lt b a
def gaps : W → List W → W → List (W × W)
  | lo, [], hi => [(lo, hi)]
  | lo, a :: r, hi => (lo, a) :: gaps a r hi
/-- the number of the gap that holds x -/
def find (xs : List W) (x : W) : Nat := (xs.takeWhile (lt · x)).length
abbrev Sorted (xs : List W) : Prop := xs.Pairwise fun a b => lt b a = false

variable {lt}
theorem Ord.asy (o : Ord lt) {a b} (h : lt a b = true) : lt b a = false := by
  cases q : lt b a
  · rfl
  · have := o.tr _ _ _ h q; simp [o.irr] at this
theorem Ord.neg (o : Ord lt) {a b c} (h : lt b a = false) (g : lt c b = false) : lt c a = false := by
  cases q : lt c a
  · rfl
  · by_cases e : a = b
    · subst e; simp_all
    · rcases o.tot _ _ e with s | s
      · have := o.tr _ _ _ q s; simp_all
      · simp_all
@[simp] theorem mem_sort {F : List W} {x} : x ∈ sort lt F ↔ x ∈ F := List.mem_mergeSort
@[simp] theorem length_sort {F : List W} : (sort lt F).length = F.length := List.length_mergeSort _
theorem sorted_sort (o : Ord lt) (F : List W) : Sorted lt (sort lt F) := by
  have := List.pairwise_mergeSort (le := fun a b => !lt b a)
    (fun a b c h g => by simpa using o.neg (by simpa using h) (by simpa using g))
    (fun a b => by cases h : lt b a <;> simp [o.asy, h]) F
  simpa [Sorted, sort] using this
/-- the file is a function of the set's multiset, not of the order of filing -/
theorem sort_perm (o : Ord lt) {F G : List W} (h : F.Perm G) : sort lt F = sort lt G := by
  refine List.Perm.eq_of_pairwise (le := fun a b => lt b a = false) (fun a b _ _ p q => ?_)
    (sorted_sort o F) (sorted_sort o G) (((List.mergeSort_perm _ _).trans h).trans (List.mergeSort_perm _ _).symm)
  refine Classical.byContradiction fun e => ?_
  rcases o.tot _ _ e with s | s <;> simp_all
@[simp] theorem length_gaps (lo hi : W) (xs) : (gaps lo xs hi).length = xs.length + 1 := by
  induction xs generalizing lo <;> simp [gaps, *]
theorem find_le (xs : List W) (x) : find lt xs x ≤ xs.length := (List.takeWhile_sublist _).length_le
theorem gaps_ends {lo hi : W} {xs i a b} (h : (gaps lo xs hi)[i]? = some (a, b)) :
    (i = 0 ∧ a = lo ∨ a ∈ xs) ∧ (i = xs.length ∧ b = hi ∨ b ∈ xs) := by
  induction xs generalizing lo i with
  | nil => cases i <;> simp_all [gaps]
  | cons y r ih =>
    cases i with
    | zero => simp_all [gaps]
    | succ j =>
      have := ih (lo := y) (i := j) (by simpa [gaps] using h)
      simp only [List.mem_cons, List.length_cons]
      grind
theorem gaps_sound (o : Ord lt) {lo hi : W} {xs i a b x} (s : Sorted lt xs) (h : (gaps lo xs hi)[i]? = some (a, b))
    (ha : i = 0 ∨ lt a x = true) (hb : i = xs.length ∨ lt x b = true) : x ∉ xs := by
  induction xs generalizing lo i with
  | nil => simp
  | cons y r ih =>
    have s := List.pairwise_cons.1 s
    cases i with
    | zero =>
      obtain ⟨rfl, rfl⟩ : lo = a ∧ y = b := by simpa [gaps] using h
      have hb : lt x y = true := by simpa using hb
      intro m; rcases List.mem_cons.1 m with e | m
      · subst e; simp [o.irr] at hb
      · simp [s.1 x m] at hb
    | succ j =>
      have h : (gaps y r hi)[j]? = some (a, b) := by simpa [gaps] using h
      have ha : lt a x = true := by simpa using ha
      intro m; rcases List.mem_cons.1 m with e | m
      · subst e
        rcases (gaps_ends h).1 with ⟨_, e⟩ | m
        · subst e; simp [o.irr] at ha
        · simp [s.1 a m] at ha
      · exact ih s.2 h (.inr ha) (by simpa using hb) m
theorem gaps_complete (o : Ord lt) (lo hi : W) {xs x} (h : x ∉ xs) : ∃ a b, (gaps lo xs hi)[find lt xs x]? = some (a, b) ∧
    (a = lo ∨ lt a x = true) ∧ (b = hi ∨ lt x b = true) := by
  induction xs generalizing lo with
  | nil => exact ⟨lo, hi, rfl, .inl rfl, .inl rfl⟩
  | cons y r ih =>
    have ⟨ne, h⟩ : x ≠ y ∧ x ∉ r := by simpa using h
    cases q : lt y x
    · refine ⟨lo, y, by simp [find, gaps, q], .inl rfl, .inr ?_⟩
      rcases o.tot _ _ ne with s | s <;> simp_all
    · obtain ⟨a, b, e, ha, hb⟩ := ih y h
      exact ⟨a, b, by simpa [find, gaps, q] using e, .inr (ha.elim (· ▸ q) id), hb⟩

variable (lt) (nd lf : W → W → W) (z bot top : W) (d : Nat)
def leaves (F : List W) : List W := (gaps bot (sort lt F) top).map fun g => lf g.1 g.2
def file (F : List W) : W := AppendTrees.root nd z d (leaves lt lf bot top F)
/-- the row that a reader builds from the set -/
def row (F : List W) (x : W) : (W × W) × AppendTrees.Path W :=
  let i := find lt (sort lt F) x
  ((gaps bot (sort lt F) top).getD i (bot, top), AppendTrees.path nd z d (leaves lt lf bot top F) i)
variable {lt}
/-- completeness: an absent word has a row, when the set fits the depth. With strict ends, add bot < x < top. -/
theorem row_complete (o : Ord lt) {F : List W} {x} (h : x ∉ F) (c : F.length < 2^d) :
    let r := row lt nd lf z bot top d F x
    AppendTrees.climb nd (lf r.1.1 r.1.2) r.2 = file lt nd lf z bot top d F ∧ r.2.length = d ∧
      (r.1.1 = bot ∨ lt r.1.1 x = true) ∧ (r.1.2 = top ∨ lt x r.1.2 = true) := by
  obtain ⟨a, b, e, ha, hb⟩ := gaps_complete o bot top (xs := sort lt F) (x := x) (by simpa using h)
  have l := find_le (lt := lt) (sort lt F) x
  simp only [length_sort] at l
  have := AppendTrees.climb_path nd z d (leaves lt lf bot top F) (find lt (sort lt F) x) (by simp [leaves]; omega) (by omega)
  simp only [row, List.getD_eq_getElem?_getD, e, Option.getD_some, AppendTrees.path_length, ha, hb, and_true, file, ← this]
  simp [leaves, e]
/-- soundness: for any F (overfull too). An end may be skipped when it is the end word and no member equals it. -/
theorem row_sound (o : Ord lt) {F : List W} {x a b} {p : AppendTrees.Path W} (hl : p.length = d)
    (h : AppendTrees.climb nd (lf a b) p = file lt nd lf z bot top d F)
    (ha : (a = bot ∧ bot ∉ F) ∨ lt a x = true) (hb : (b = top ∧ top ∉ F) ∨ lt x b = true) :
    x ∉ F ∨ AppendTrees.Bad nd z (AppendTrees.calls nd (lf a b) p) (AppendTrees.tcalls nd z d (leaves lt lf bot top F)) ∨
      AppendTrees.Bad lf z [(a, b)] (gaps bot (sort lt F) top) := by
  by_cases hz : lf a b = z
  · exact .inr (.inr ⟨_, .head _, .inl hz⟩)
  rcases AppendTrees.climb_mem nd z hl h hz with m | m
  · obtain ⟨g, e, q⟩ : ∃ g, (gaps bot (sort lt F) top)[AppendTrees.idx p]? = some g ∧ lf g.1 g.2 = lf a b := by
      simpa [leaves, -Prod.exists] using m
    by_cases c : (a, b) = g
    · subst c
      have ⟨e1, e2⟩ := gaps_ends e
      refine .inl fun mx => gaps_sound o (sorted_sort o F) e ?_ ?_ (mem_sort.2 mx)
      · rcases ha with ⟨rfl, n⟩ | ha
        · exact e1.elim (.inl ·.1) fun m => (n (mem_sort.1 m)).elim
        · exact .inr ha
      · rcases hb with ⟨rfl, n⟩ | hb
        · exact e2.elim (.inl ·.1) fun m => (n (mem_sort.1 m)).elim
        · exact .inr hb
    · exact .inr (.inr ⟨_, .head _, .inr ⟨g, List.mem_of_getElem? e, c, q.symm⟩⟩)
  · exact .inr (.inl m)
end LedgerRules.Gap
