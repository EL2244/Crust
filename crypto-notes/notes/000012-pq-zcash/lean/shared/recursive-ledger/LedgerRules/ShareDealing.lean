import LedgerRules.CoFundingShares
/-! A table for any balanced set of parts. -/
namespace LedgerRules.ChainCircuits
abbrev Gv := List (U × Nat)
def Gv.by (p : U → Bool) (g : Gv) : Nat := ((g.filter (p ·.1)).map (·.2)).sum
/-- own value pays own targets first: what each still lacks, what is left -/
def short : Nat → List Nat → List Nat × Nat
  | s, [] => ([], s) | s, v :: r => let y := short (s - v) r; ((v - s) :: y.1, y.2)
def draw : Gv → Nat → Gv × Gv
  | [], _ => ([], []) | (l, s) :: r, d => if d ≤ s then ([(l, d)], (l, s - d) :: r) else let y := draw r (d - s); ((l, s) :: y.1, y.2)
def fill : Gv → List Nat → List Gv × Gv
  | g, [] => ([], g) | g, d :: r => let y := draw g d; let z := fill y.2 r; (y.1 :: z.1, z.2)
/-- A part: first cell, value in (the coin's owner adds the deposit), targets (outputs; the last adds cap and withdrawal). One list a target, in order. -/
abbrev Pr := U × Nat × List Nat
def Pr.lack (y : Pr) := (short y.2.1 y.2.2).1
def deal (ps : List Pr) : List Gv := (fill (ps.map fun y => (y.1, (short y.2.1 y.2.2).2)) (ps.flatMap (·.lack))).1
theorem by_cons (p a) (g : Gv) : Gv.by p (a :: g) = (if p a.1 then a.2 else 0) + g.by p := by cases e : p a.1 <;> simp [Gv.by, e]
theorem by_app (p) (g h : Gv) : Gv.by p (g ++ h) = g.by p + h.by p := by simp [Gv.by]
theorem short_ok : ∀ s l, s + (short s l).1.sum = l.sum + (short s l).2 ∧ ((short s l).1.sum = 0 ∨ (short s l).2 = 0) ∧ (short s l).2 ≤ s ∧
    (short s l).1.length = l.length ∧ ∀ y ∈ (short s l).1.zip l, y.1 ≤ y.2
  | _, [] => by simp [short]
  | s, v :: r => by
    obtain ⟨a, b, c, d, e⟩ := short_ok (s - v) r
    simp only [short, List.sum_cons, List.length_cons, List.zip_cons_cons, List.forall_mem_cons]
    exact ⟨by omega, by omega, by omega, by omega, by omega, e⟩
theorem draw_ok (p) : ∀ g d, (draw g d).1.by p + (draw g d).2.by p = g.by p ∧ (d ≤ g.by (fun _ => true) → (draw g d).1.by (fun _ => true) = d)
  | [], _ => by simp [draw, Gv.by]; omega
  | (l, s) :: r, d => by
    have := draw_ok p r (d - s); have z : ∀ p, Gv.by p [] = 0 := fun _ => rfl
    unfold draw; split <;> simp only [by_cons, z, ite_true] <;> split <;> omega
theorem fill_ok (p) : ∀ ds g, Gv.by p (fill g ds).1.flatten + (fill g ds).2.by p = g.by p ∧
    (ds.sum ≤ g.by (fun _ => true) → (fill g ds).1.map (·.by fun _ => true) = ds)
  | [], _ => by simp [fill, Gv.by]
  | d :: r, g => by
    have a := fill_ok p r (draw g d).2; have := draw_ok p g d; have b := draw_ok (fun _ => true) g d
    simp only [fill, List.flatten_cons, by_app, List.sum_cons, List.map_cons]
    exact ⟨by omega, fun h => by rw [b.2 (by omega), a.2 (by omega)]⟩
theorem by_le (p) (g : Gv) : g.by p ≤ g.by fun _ => true := by
  induction g with | nil => exact Nat.le_refl _ | cons a r ih => simp only [by_cons, ite_true]; split <;> omega
theorem by_flat (l : List Gv) : Gv.by (fun _ => true) l.flatten = (l.map (·.by fun _ => true)).sum := by
  induction l with | nil => rfl | cons a r ih => simp [by_app, ih]
/-- Balanced parts on distinct seats: each list sums to what its target lacks (at most its value, short_ok); each part's value is what it
    pays of its own targets plus what it gives; no part both gives and gets. -/
theorem deal_ok (ps : List Pr) (nd : (ps.map (·.1)).Nodup) (bal : (ps.map (·.2.1)).sum = (ps.map (·.2.2.sum)).sum) :
    (deal ps).map (·.by fun _ => true) = ps.flatMap (·.lack) ∧ ∀ y ∈ ps, y.2.1 + y.lack.sum = y.2.2.sum + Gv.by (· == y.1) (deal ps).flatten ∧
      (y.lack.sum = 0 ∨ Gv.by (· == y.1) (deal ps).flatten = 0) := by
  have t : (ps.map (·.2.1)).sum + (ps.flatMap (·.lack)).sum = (ps.map (·.2.2.sum)).sum + Gv.by (fun _ => true) (ps.map fun y => (y.1, (short y.2.1 y.2.2).2)) := by
    clear nd bal; induction ps with
    | nil => rfl
    | cons y r ih => have := (short_ok y.2.1 y.2.2).1; simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.sum_append, by_cons, ite_true, Pr.lack] at *; omega
  have a := fill_ok (fun _ => true) (ps.flatMap (·.lack)) (ps.map fun y => (y.1, (short y.2.1 y.2.2).2))
  have e := a.2 (by omega)
  refine ⟨e, fun y m => ?_⟩
  have b := (fill_ok (· == y.1) (ps.flatMap (·.lack)) (ps.map fun y => (y.1, (short y.2.1 y.2.2).2))).1
  have c := by_le (· == y.1) (fill (ps.map fun y => (y.1, (short y.2.1 y.2.2).2)) (ps.flatMap (·.lack))).2
  have d := a.1; rw [by_flat, e] at d
  have f : Gv.by (· == y.1) (ps.map fun y => (y.1, (short y.2.1 y.2.2).2)) = (short y.2.1 y.2.2).2 := by
    clear t a e b c d bal; induction ps with
    | nil => cases m
    | cons z r ih =>
      obtain ⟨n, nd⟩ := List.nodup_cons.1 nd
      rw [List.map_cons, by_cons]
      rcases List.mem_cons.1 m with rfl | m
      · rw [Gv.by, List.filter_eq_nil_iff.2 fun u mu q => n (by obtain ⟨v, mv, rfl⟩ := List.mem_map.1 mu; exact List.mem_map.2 ⟨v, mv, beq_iff_eq.1 q⟩)]; simp
      · rw [ih nd m, if_neg fun q => n (List.mem_map.2 ⟨y, m, (beq_iff_eq.1 q).symm⟩)]; simp
  have := short_ok y.2.1 y.2.2
  simp only [deal, Pr.lack] at *; omega
/-- The table: no entry of 0; all sums as in deal_ok -/
def dealN (ps : List Pr) : List Gv := (deal ps).map (·.filter (0 < ·.2))
theorem by_pos (p) (g : Gv) : Gv.by p (g.filter (0 < ·.2)) = g.by p := by
  induction g with
  | nil => rfl
  | cons a r ih => rw [List.filter_cons, by_cons]; split; rw [by_cons, ih]; next h => simp at h; simp [h, ih]
theorem dealN_ok (ps : List Pr) (p) : (dealN ps).map (·.by p) = (deal ps).map (·.by p) ∧ Gv.by p (dealN ps).flatten = Gv.by p (deal ps).flatten ∧
    ∀ y ∈ (dealN ps).flatten, 0 < y.2 :=
  ⟨by simp [dealN, by_pos], by rw [dealN, ← List.filter_flatten, by_pos], fun y m => by
    rw [dealN, ← List.filter_flatten] at m; simpa using (List.mem_filter.1 m).2⟩
#print axioms deal_ok
#print axioms dealN_ok
end LedgerRules.ChainCircuits
