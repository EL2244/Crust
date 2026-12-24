import Selection.Proof.Mqom.Tree
/-! The compact table. -/
namespace Selection.Mqom
open Faest
variable {P : Params}

theorem ell_pos : 0 < P.ell := by cases P <;> decide
theorem two_le_tau : 2 ≤ P.tau := by cases P <;> decide

theorem foldr_select {n : Nat} (x : Fin n → K) (p : Fin n → Prop) [DecidablePred p] (l : List (Fin n)) :
    l.foldr (fun j acc => (if p j then 1 else 0) * x j + acc) 0 = ((l.filter (p ·)).map x).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons, ih, List.filter_cons]; by_cases h : p a <;> simp [h] <;> grind

theorem sum_filter_or {n : Nat} (x : Fin n → K) (p q : Fin n → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ j, p j → ¬q j) (l : List (Fin n)) :
    ((l.filter fun j => p j ∨ q j).map x).sum = ((l.filter (p ·)).map x).sum + ((l.filter (q ·)).map x).sum := by
  induction l with
  | nil => show (0 : K) = 0 + 0; grind
  | cons a l ih =>
    simp only [List.filter_cons]
    by_cases hp : p a <;> by_cases hq : q a <;> simp [hp, hq] at ih ⊢ <;> grind

theorem filter_eq_single {n : Nat} (a : Fin n) : (List.finRange n).filter (fun j => decide (j.val = a.val)) = [a] := by
  have : ∀ l : List (Fin n), l.Nodup → a ∈ l → l.filter (fun j => decide (j.val = a.val)) = [a] := by
    intro l hl ha
    induction l with
    | nil => cases ha
    | cons b l ih =>
      rw [List.nodup_cons] at hl
      by_cases e : b = a
      · subst e
        rw [List.filter_cons_of_pos (by simp), List.filter_eq_nil_iff.2]
        intro c hc; simp only [decide_eq_true_eq]; intro e; exact hl.1 (Fin.ext e ▸ hc)
      · rw [List.filter_cons_of_neg (by simpa [Fin.ext_iff] using e)]
        exact ih hl.2 ((List.mem_cons.1 ha).resolve_left (Ne.symm e))
  exact this _ (List.nodup_finRange n) (List.mem_finRange a)

theorem select_row {n : Nat} (x : Vector K (1 + n)) (t : Nat) (ht : t < n) (b : Bool) :
    (List.finRange (1 + n)).foldr (fun j acc =>
      (Vector.ofFn fun c : Fin (1 + n) => if c.val = 1 + t ∨ (c.val = 0 ∧ !b) then (1 : K) else 0)[j] * x[j] + acc) 0 =
    x[1 + t] + if b then (0 : K) else x[0] := by
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  rw [foldr_select (fun j => x[j.val]) (fun j : Fin (1 + n) => j.val = 1 + t ∨ (j.val = 0 ∧ (!b) = true)),
    sum_filter_or _ _ _ (by omega), filter_eq_single ⟨1 + t, by omega⟩]
  cases b
  · simp only [Bool.not_false, and_true]; rw [filter_eq_single ⟨0, by omega⟩]; simp [GF.add_zero]
  · simp [GF.add_zero, List.filter_eq_nil_iff.2]

/-- The list whose entry `ℓe + j` is `g e (ℓ - 1 - j)`. -/
def byDepth (P : Params) (g : Fin P.tau → Nat → K) : List K := (List.range (P.tau * P.ell)).map fun t =>
  if h : t / P.ell < P.tau then g ⟨_, h⟩ (P.ell - 1 - t % P.ell) else 0

theorem div_lt {t : Nat} (h : t < P.tau * P.ell) : t / P.ell < P.tau :=
  Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])

theorem byDepth_congr {g g' : Fin P.tau → Nat → K} (h : ∀ e, ∀ j < P.ell, g e j = g' e j) :
    byDepth P g = byDepth P g' := by
  refine List.map_congr_left fun t _ => ?_
  split
  · exact h _ _ (by have := ell_pos (P := P); omega)
  · rfl

theorem getD_byDepth (g : Fin P.tau → Nat → K) (e : Fin P.tau) {j : Nat} (hj : j < P.ell) :
    (byDepth P g).getD (e * P.ell + j) 0 = g e (P.ell - 1 - j) := by
  have h1 : e * P.ell + j < P.tau * P.ell :=
    Nat.lt_of_lt_of_le (by rw [Nat.succ_mul]; omega) (Nat.mul_le_mul_right _ e.isLt)
  have h2 : (e * P.ell + j) / P.ell = e := by
    rw [Nat.mul_comm, Nat.mul_add_div ell_pos, Nat.div_eq_of_lt hj]; rfl
  have h3 : (e * P.ell + j) % P.ell = j := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  simp [byDepth, List.getD_eq_getElem?_getD, h1, h2, h3]

theorem getD_byDepth' (g : Fin P.tau → Nat → K) (e : Fin P.tau) {h : Nat} (hh : h < P.ell) :
    (byDepth P g).getD (e * P.ell + (P.ell - 1 - h)) 0 = g e h := by
  rw [getD_byDepth _ _ (by omega)]; congr 1; omega

theorem byDepth_getD {y : List K} (hy : y.length = P.tau * P.ell) :
    byDepth P (fun e h => y.getD (e * P.ell + (P.ell - 1 - h)) 0) = y := by
  apply List.ext_getElem (by simp [byDepth, hy])
  intro t h1 h2
  have := Nat.mod_lt t (ell_pos (P := P))
  have e : t / P.ell * P.ell + (P.ell - 1 - (P.ell - 1 - t % P.ell)) = t := by
    have := Nat.div_add_mod' t P.ell; omega
  simp [byDepth, div_lt (hy ▸ h2), e, List.getD_eq_getElem?_getD, h2]

theorem release_eq {δ : K} {trees : Forest P} (h : trees.HasRoot δ) (ch : BitVec 32 × Indices P) :
    trees.release δ ch = byDepth P fun e j => trees[e].side ch.2[e].toNat j := by
  show (rows ch.2).map _ = _
  rw [rows, List.map_map]
  refine List.map_congr_left fun t ht => ?_
  have ht := List.mem_range.1 ht
  have hd := div_lt ht
  refine (select_row (table δ trees) t ht _).trans ?_
  rw [dite_eq_left hd]; dsimp only
  rw [Tree.side_eq_first _ _ _ (by have := ell_pos (P := P); omega), h ⟨_, hd⟩]
  simp [table, hd, Vector.getD, BitVec.getLsbD]

variable (f : Fns P)

theorem ev_released (salt : K) (i : Indices P) (z : Paths P) : ev f (released salt i z) = byDepth P fun e h =>
    ((opened f (nodeKey P salt e) i[e].toNat (z[e].getD · 0) P.ell).map (·.getD 0)).side i[e].toNat h := by
  simp only [released, ev_bind, ev_tabulate, ev_pure]
  refine List.map_congr_left fun t ht => ?_
  have hd := div_lt (List.mem_range.1 ht)
  simp [hd, opened, Vector.getD]

theorem ev_openedNodes (salt : K) (i : Indices P) (y : List K) : ev f (openedNodes salt i y) =
    .ofFn fun e => .ofFn fun h : Fin P.ell =>
      recovered f (nodeKey P salt e) i[e].toNat P.ell (fun h => y.getD (e * P.ell + (P.ell - 1 - h)) 0) h := by
  simp only [openedNodes, ev_bind, ev_tabulate, ev_pure, recovered]

theorem openedNodes_released (salt : K) (i : Indices P) (z : Paths P) :
    ev f (openedNodes salt i (ev f (released salt i z))) = z := by
  rw [ev_openedNodes, ev_released]
  ext e he h hh : 2
  simp only [Vector.getElem_ofFn]
  rw [recovered_side f _ _ (z := (z[e].getD · 0)) (fun j hj => getD_byDepth' _ ⟨e, he⟩ hj) h hh]
  simp [Vector.getD, hh]

theorem released_openedNodes (salt : K) (i : Indices P) {y : List K} (hy : y.length = P.tau * P.ell) :
    ev f (released salt i (ev f (openedNodes salt i y))) = y := by
  rw [ev_released, ev_openedNodes]
  refine (byDepth_congr fun e j hj => ?_).trans (byDepth_getD hy)
  exact side_recovered f _ _ (y := fun h => y.getD (e * P.ell + (P.ell - 1 - h)) 0)
    (fun h hh => by simp [Vector.getD, hh]) j hj

theorem releasedBijective : ReleasedBijective := fun P (f : Fns P) salt i =>
  ⟨fun z => (yields_iff (det_bind (det_released ..) (det_openedNodes _ _))).2
      (by rw [ev_bind, openedNodes_released]),
    fun y hy => (yields_iff (det_bind (det_openedNodes ..) (det_released _ _))).2
      (by rw [ev_bind, released_openedNodes f _ _ hy])⟩

theorem releasedIgnoresHidden : ReleasedIgnoresHidden := by
  intro P δ δ' trees trees' ch h h' H
  rw [release_eq h, release_eq h']
  refine byDepth_congr fun e j _ => Tree.side_congr _ _ fun k hk hn => H e k hk ?_
  rwa [Nat.mod_eq_of_lt (BitVec.isLt _)] at hn

theorem opened_paths (trees : Forest P) (i : Indices P) (key) (e : Fin P.tau) :
    opened f key i[e].toNat ((trees.paths i)[e].getD · 0) P.ell =
      opened f key i[e].toNat (trees[e].sibling i[e].toNat) P.ell :=
  opened_congr f _ _ fun j hj => by simp [Forest.paths, Vector.getD, hj]

theorem releasedOfSigner : ReleasedOfSigner := by
  intro P (f : Fns P) δ salt roots trees ch H
  have H e := (yields_iff (det_correlated _ _ _ _)).1 (H e) ▸ correlated_spec f (nodeKey P salt e) ell_pos δ roots[e]
  have h : ev f (released salt ch.2 (trees.paths ch.2)) = trees.release δ ch := by
    rw [release_eq fun e => (H e).2, ev_released]
    refine byDepth_congr fun e j _ => ?_
    rw [opened_paths, side_fill f _ _ _ _ _ _ (trees[e].get ch.2[e].toNat), fill_sibling f _ _ (H e).1]
  exact ⟨(yields_iff (det_released ..)).2 h, (yields_iff (det_openedNodes ..)).2 (h ▸ openedNodes_released ..)⟩

theorem twoOpenings : TwoOpenings := by
  intro P δ trees ch ch' e j h hj hn
  rw [release_eq h, release_eq h, getD_byDepth _ _ hj, getD_byDepth _ _ hj, Tree.side_eq_first _ _ _ (by omega),
    Tree.side_eq_first _ _ _ (by omega), h e]
  simp only [BitVec.getLsbD] at hn
  split <;> split <;> grind

end Selection.Mqom
