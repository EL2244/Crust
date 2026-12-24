import Refine.StatelessKeygen.Proof.Base
/-! # Folds, inner products and the products along windows -/
noncomputable section
namespace Refine.StatelessKeygen.Halving
open Common Finset Classical

theorem fold_eq (r : K) (X : List K) :
    fold r X = first (X.length / 2) fun i => X[i]! + r * (X[X.length / 2 + i]! - X[i]!) := by
  refine List.ext_getElem (by simp [fold]; omega) fun i h1 h2 => ?_
  have hi : i < X.length / 2 := by simpa using h2
  simp only [fold, first, List.getElem_zipWith, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
  rw [getElem!_pos X i (by omega), getElem!_pos X _ (by omega)]
theorem fold_length (r : K) (X : List K) : (fold r X).length = X.length / 2 := by rw [fold_eq]; simp
theorem first_succ {α : Type} (n : ℕ) (f : ℕ → α) : first (n + 1) f = first n f ++ [f n] := by simp [first, List.range_succ]
theorem dot_first (n : ℕ) (f g : ℕ → K) : dot (first n f) (first n g) = ∑ i ∈ range n, f i * g i := by
  induction n with
  | zero => simp [dot, first]
  | succ n ih =>
    simp only [dot, first_succ] at ih ⊢
    rw [List.zipWith_append (by simp), List.sum_append, ih, sum_range_succ]; simp
theorem first_self {α : Type} [Inhabited α] (X : List α) : first X.length (X[·]!) = X :=
  List.ext_getElem (by simp) fun i h1 h2 => by simp [first, List.getElem?_eq_getElem h2]
theorem first_get {α : Type} [Inhabited α] {n i : ℕ} (f : ℕ → α) (h : i < n) : (first n f)[i]! = f i := by
  rw [getElem!_pos _ i (by simpa using h)]; simp [first]
theorem dot_eq (X Y : List K) (h : X.length = Y.length) : dot X Y = ∑ i ∈ range X.length, X[i]! * Y[i]! := by
  conv_lhs => rw [← first_self X, ← first_self Y, ← h]
  exact dot_first ..
theorem map_get {α β : Type} [Inhabited α] [Inhabited β] (f : α → β) (l : List α) {i : ℕ} (h : i < l.length) :
    (l.map f)[i]! = f l[i] := by rw [getElem!_pos _ i (by simpa using h)]; simp

/-- The number of products that the windows take. -/
def taken (ws : List Window) : ℕ := (ws.flatMap Window.places).length
theorem products_snoc (ws : List Window) (w : Window) :
    products (ws ++ [w]) = products ws ++ (w.places.map (w, ·)).zipIdx (1 + taken ws) := by
  simp [products, taken, List.zipIdx_append, List.length_flatMap]
theorem products_length (ws : List Window) : (products ws).length = taken ws := by
  simp [products, taken, List.length_flatMap]
theorem taken_append (a b : List Window) : taken (a ++ b) = taken a + taken b := by simp [taken]
theorem taken_snoc (ws : List Window) (w : Window) : taken (ws ++ [w]) = taken ws + (w.hi - w.lo) := by
  simp [taken, Window.places]
theorem taken_take (ws : List Window) (k : ℕ) : taken (ws.take k) ≤ taken ws := by
  have := taken_append (ws.take k) (ws.drop k)
  rw [List.take_append_drop] at this; omega
theorem cover_total {ws : List Window} (h : Cover ws) : taken ws = 11270 := by
  have := congrArg List.length h.2
  simpa [taken, List.length_flatMap] using this
theorem cover_inside {ws : List Window} (h : Cover ws) {w} (hw : w ∈ ws) : w.round < 2 ∧ w.hi ≤ 5635 := by
  have s := (h.1 w hw).1
  have : (w.round, w.hi - 1) ∈ ws.flatMap (fun w => w.places.map (w.round, ·)) :=
    List.mem_flatMap.2 ⟨w, hw, List.mem_map.2 ⟨w.hi - 1, by simp [Window.places]; omega, rfl⟩⟩
  rw [h.2] at this
  simp only [first, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq] at this
  rcases this with ⟨a, h1, h2, h3⟩ | ⟨a, h1, h2, h3⟩ <;> omega

/-- The claims of prover h among the products, and what each adds. -/
abbrev Claim' := (Window × ℕ) × ℕ
def mineOf (ws : List Window) (h : ℕ) : List Claim' := (products ws).filter (h ∈ ·.1.1.parties)
def wtOf (γ : K) (h : ℕ) (p : Claim') : K := γ ^ p.2 * K.of (weight p.1.1.parties h 0)
def xOf (R : ℕ → Round) (γ : K) (h : ℕ) (p : Claim') : K := wtOf γ h p * K.of ((R p.1.1.round).x p.1.2)
def yOf (R : ℕ → Round) (p : Claim') : K := K.of ((R p.1.1.round).y p.1.2)
def linOf (R : ℕ → Round) (γ : K) (h : ℕ) (p : Claim') : K := wtOf γ h p * K.of ((R p.1.1.round).linear h p.1.2)
def depth (ws : List Window) (h : ℕ) : ℕ := max 1 (Nat.clog 2 (mineOf ws h).length)
theorem claims_eq (R γ ws h) : claims R γ ws h =
    ⟨(mineOf ws h).map (xOf R γ h) ++ List.replicate (2 ^ depth ws h - (mineOf ws h).length) 0,
      (mineOf ws h).map (yOf R) ++ List.replicate (2 ^ depth ws h - (mineOf ws h).length) 0,
      ((mineOf ws h).map (linOf R γ h)).sum, depth ws h⟩ := by
  simp only [claims, mineOf, depth, List.length_map]; rfl
theorem mine_le (ws h) : (mineOf ws h).length ≤ taken ws := products_length ws ▸ List.length_filter_le ..
theorem mine_le_pow (ws h) : (mineOf ws h).length ≤ 2 ^ depth ws h :=
  (Nat.le_pow_clog (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) (le_max_right ..))
theorem depth_le {ws : List Window} (c : Cover ws) (h) : 1 ≤ depth ws h ∧ depth ws h ≤ 14 := by
  refine ⟨le_max_left .., max_le (by norm_num) ?_⟩
  have := mine_le ws h
  rw [cover_total c] at this
  exact Nat.clog_le_of_le_pow (by omega)
theorem mine_snoc (ws : List Window) (w : Window) (h : ℕ) : mineOf (ws ++ [w]) h =
    mineOf ws h ++ if h ∈ w.parties then (w.places.map (w, ·)).zipIdx (1 + taken ws) else [] := by
  rw [mineOf, products_snoc, List.filter_append]
  congr 1
  have all : ∀ x ∈ (w.places.map (w, ·)).zipIdx (1 + taken ws), x.1.1 = w := fun x hx => by
    have := List.fst_mem_of_mem_zipIdx hx
    obtain ⟨a, -, e⟩ := List.mem_map.1 this
    rw [← e]
  split_ifs with c
  · exact List.filter_eq_self.2 fun x hx => by simp [all x hx, c]
  · exact List.filter_eq_nil_iff.2 fun x hx => by simp [all x hx, c]
theorem mine_length (ws : List Window) (h : ℕ) :
    (mineOf ws h).length = ((ws.filter (h ∈ ·.parties)).map fun w => w.hi - w.lo).sum := by
  induction ws using List.reverseRecOn with
  | nil => simp [mineOf, products]
  | append_singleton ws w ih =>
    rw [mine_snoc, List.length_append, ih, List.filter_append]
    by_cases c : h ∈ w.parties <;> simp [c, Window.places]

end Refine.StatelessKeygen.Halving
