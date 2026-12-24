import Selection.Proof.Sdith.Constraints
import Selection.Proof.Sdith.Layers
/-! The values that the compact table releases. -/
namespace Selection.Sdith
open Faest Seeds UPoly
open Eval (ev ev_bind ev_pure det_bind)
variable {P : Params} {α β : Type}

theorem compactLength : CompactLength := by unfold CompactLength; decide +kernel

/-! Sums over lists -/

def lsumK (l : List α) (g : α → K) : K := l.foldr (fun a acc => g a + acc) 0

theorem lsumK_append (l l' : List α) (g) : lsumK (l ++ l') g = lsumK l g + lsumK l' g := by
  induction l with
  | nil => exact (GF.zero_add _).symm
  | cons a l ih => exact (congrArg (g a + ·) ih).trans (GF.add_assoc ..).symm
theorem lsumK_flatMap (l : List α) (k : α → List β) (g) : lsumK (l.flatMap k) g = lsumK l fun a => lsumK (k a) g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, lsumK_append, ih]; rfl
theorem lsumK_map (l : List α) (k : α → β) (g) : lsumK (l.map k) g = lsumK l fun a => g (k a) := List.foldr_map
theorem lsumK_range (n : Nat) (g) : lsumK (List.range n) g = total n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, lsumK_append, ih, total_succ]; exact congrArg _ (GF.add_zero _)
theorem lsumK_zero {l : List α} {g} (h : ∀ a ∈ l, g a = 0) : lsumK l g = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show g a + lsumK l g = 0
    rw [h a (by simp), ih fun b hb => h b (by simp [hb]), GF.add_zero]
theorem lsumK_single {l : List α} {g} {x} (hn : l.Nodup) (hx : x ∈ l) (h : ∀ a, a ≠ x → g a = 0) : lsumK l g = g x := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    have ⟨ha, hl⟩ := List.nodup_cons.1 hn
    show g a + lsumK l g = _
    rcases List.mem_cons.1 hx with rfl | e
    · rw [lsumK_zero fun b hb => h b (by rintro rfl; exact ha hb), GF.add_zero]
    · rw [h a (by rintro rfl; exact ha e), ih hl e, GF.zero_add]
theorem foldr_finRange (l : List α) (g : α → K) :
    (List.finRange l.length).foldr (fun j acc => g l[j] + acc) 0 = lsumK l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show (List.finRange (l.length + 1)).foldr (fun j acc => g (a :: l)[j] + acc) 0 = _
    rw [List.finRange_succ, List.foldr_cons, List.foldr_map]; exact congrArg (g a + ·) ih

theorem total_succ' (n : Nat) (g : Nat → K) : total (n + 1) g = g 0 + total n fun j => g (j + 1) := by
  induction n with
  | zero => exact (GF.zero_add _).trans (GF.add_zero _).symm
  | succ n ih => rw [total_succ, ih, total_succ, GF.add_assoc]

theorem total_comm (n m : Nat) (g : Nat → Nat → K) :
    total n (fun a => total m (g a)) = total m fun b => total n (g · b) := by
  induction n with
  | zero => exact (total_zero fun _ _ => rfl).symm
  | succ n ih => rw [total_succ, ih, ← total_add]; rfl

theorem sum_zipWith (w : List K) (n : Nat) (s : Nat → K) :
    (List.zipWith (· * ·) w ((List.range n).map s)).sum = total n fun j => w.getD j 0 * s j := by
  induction w generalizing n s with
  | nil => exact (total_zero fun _ _ => GF.zero_mul _).symm
  | cons a w ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.zipWith_cons_cons, List.sum_cons, ih, total_succ']
      rfl

theorem total_evalLow {w : List K} {n : Nat} (h : w.length ≤ n) (x : K) :
    total n (fun j => w.getD j 0 * x ^ j) = evalLow w x := by
  induction w generalizing n with
  | nil => exact total_zero fun _ _ => GF.zero_mul _
  | cons a w ih =>
    cases n with
    | zero => cases h
    | succ n =>
      rw [total_succ', evalLow_cons, ← ih (Nat.le_of_succ_le_succ h), ← total_mul]
      refine congr (congrArg _ (GF.mul_one a)) (total_congr fun j _ => ?_)
      rw [GF.pow_succ, List.getD_cons_succ]; generalize x ^ j = y; grind

/-! The weights -/

theorem point_inj {h a b : Nat} (ha : P.inLayer h a) (hb : P.inLayer h b) (e : point P h a = point P h b) : a = b := by
  have := congrArg (·.val.toNat) e
  have hL : P.leaves < 2 ^ 128 := by cases P <;> decide
  have h1 := inLayer_range ha
  have h2 := inLayer_range hb
  rw [inLayer_iff] at ha hb
  have := edge_pos P h
  simp only [point, BitVec.toNat_ofNat] at *
  omega

theorem eval_locator (pt : Nat → K) (l : List Nat) (s x : K) :
    evalLow (l.foldr (fun o p => mulCoeffs [pt o, 1] p) [s]) x = l.foldr (fun o y => (x + pt o) * y) 1 * s := by
  induction l with
  | nil => simp; grind
  | cons o l ih => rw [List.foldr_cons, evalLow_mulCoeffs, ih, List.foldr_cons]; simp; grind

theorem length_locator (pt : Nat → K) (l : List Nat) (s : K) :
    (l.foldr (fun o p => mulCoeffs [pt o, 1] p) [s]).length ≤ l.length + 1 := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons o l ih => exact Nat.le_trans (length_mulCoeffs_le _ _) (by simp only [List.length_cons, List.length_nil]; omega)

theorem product_zero {g : Nat → K} {l : List Nat} {a} (ha : a ∈ l) (h : g a = 0) :
    l.foldr (fun o y => g o * y) 1 = 0 := by
  induction l with
  | nil => cases ha
  | cons o l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.1 ha with rfl | e
    · rw [h, GF.zero_mul]
    · rw [ih e, GF.mul_zero]

theorem product_ne_zero {g : Nat → K} {l : List Nat} (h : ∀ a ∈ l, g a ≠ 0) : l.foldr (fun o y => g o * y) 1 ≠ 0 := by
  induction l with
  | nil => exact (GF.zero_ne_one_of_pos (by decide)).symm
  | cons o l ih => exact GF.mul_ne_zero (h o (by simp)) (ih fun a ha => h a (by simp [ha]))

variable (i : Indices P) {h p : Nat} (hp : p ∈ i.paths.inner) (hl : P.inLayer h p)
include hp hl

theorem length_weights : (weights i h p).length ≤ rank P h := by
  have hm := List.mem_filter.2 ⟨hp, hl⟩
  refine Nat.le_trans (length_locator ..) (Nat.le_trans ?_ (hidden_count i h))
  have := List.length_pos_of_mem hm
  rw [List.length_erase_of_mem hm]; omega

omit hp in
theorem weights_self : evalLow (weights i h p) (point P h p) = 1 := by
  rw [weights, eval_locator]
  refine mul_inverse (product_ne_zero fun a ha e => ?_)
  have ⟨hne, hm⟩ := (List.Nodup.mem_erase_iff ((nodup_inner i).filter _)).1 ha
  exact hne (point_inj hl (List.mem_filter.1 hm).2 (GF.add_eq_zero_iff.1 e)).symm

omit hp hl in
theorem weights_other {a : Nat} (ha : a ∈ i.paths.inner) (hla : P.inLayer h a) (hne : a ≠ p) :
    evalLow (weights i h p) (point P h a) = 0 := by
  rw [weights, eval_locator, product_zero (g := fun o => point P h a + point P h o)
    ((List.mem_erase_of_ne hne).2 (List.mem_filter.2 ⟨ha, hla⟩)) (GF.add_self _), GF.zero_mul]

omit hp hl

/-- The weights of the parent of `c`, applied to the sums for its side. -/
def weighed (nodes : Array Block) (h c : Nat) : K :=
  total (rank P h) fun j => (weights i h (c / 2)).getD j 0 * powerSum P nodes h (c % 2) j

theorem phi_sketch (n) (nodes : Array Block) : (compact P).phi (some (n, i)) (sketch P nodes) =
    i.cover.map fun c => weighed i nodes (heightOf P (c / 2)) c := by
  simp only [Scheme.phi, Option.elim_some, compactRows, List.map_map]
  refine List.map_congr_left fun c hc => ?_
  have hr := inner_range i (parent_inner i hc)
  have ⟨hm, _⟩ := heightOf_spec hr.1 hr.2
  have hn : P.heights.Nodup := (List.reverse_perm _).nodup_iff.2 (List.nodup_range' ..)
  simp only [Function.comp, sketch, Fin.getElem_fin, Vector.getElem_ofFn]
  refine (foldr_finRange P.slots fun s => (if s.1 = heightOf P (c / 2) ∧ s.2.1 = c % 2 then
    (weights i (heightOf P (c / 2)) (c / 2)).getD s.2.2 0 else 0) * powerSum P nodes s.1 s.2.1 s.2.2).trans ?_
  generalize heightOf P (c / 2) = h at *
  simp only [Params.slots, lsumK_flatMap, lsumK_map, lsumK_range]
  rw [lsumK_single hn hm fun a ha => lsumK_zero fun b _ => total_zero fun j _ => by rw [ite_eq_right (by simp [ha]), GF.zero_mul],
    lsumK_single (x := c % 2) (by simp) (by simp; omega) fun b hb => total_zero fun j _ => by
      rw [ite_eq_right (by simp [hb]), GF.zero_mul]]
  simp only [and_self, ite_true]; rfl

/-- The value for `c` is `c` plus children of open nodes of the layer. -/
theorem weighed_eq (nodes : Array Block) {h c : Nat} (hc : c ∈ i.cover) (hl : P.inLayer h (c / 2)) :
    weighed i nodes h c = ⟨nodes.getD c 0⟩ + total (P.size h) fun n =>
      if P.edge h + n ∈ i.paths.inner then 0 else ⟨nodes.getD (2 * (P.edge h + n) + c % 2) 0⟩ *
        evalLow (weights i h (c / 2)) (point P h (P.edge h + n)) := by
  have hp := parent_inner i hc
  have hl' := inLayer_iff.1 hl
  have h1 : (⟨nodes.getD c 0⟩ : K) = total (P.size h) fun n => if n = c / 2 - P.edge h then ⟨nodes.getD c 0⟩ else 0 := by
    rw [total_single (k := c / 2 - P.edge h) (by rw [Params.size]; omega) fun j _ e => ite_eq_right e, ite_eq_left rfl]
  rw [h1, ← total_add, weighed]
  simp only [powerSum, ← total_mul]
  rw [total_comm]
  refine total_congr fun n hn => ?_
  have hv : P.inLayer h (P.edge h + n) := inLayer_iff.2 (by rw [Params.size] at hn; omega)
  have : total (rank P h) (fun j => (weights i h (c / 2)).getD j 0 *
      (⟨nodes.getD (2 * (P.edge h + n) + c % 2) 0⟩ * point P h (P.edge h + n) ^ j)) =
      ⟨nodes.getD (2 * (P.edge h + n) + c % 2) 0⟩ * evalLow (weights i h (c / 2)) (point P h (P.edge h + n)) := by
    rw [← total_evalLow (length_weights i hp hl), ← total_mul]
    refine total_congr fun j _ => ?_
    generalize point P h (P.edge h + n) ^ j = y; grind
  rw [this]
  by_cases e : n = c / 2 - P.edge h
  · have e' : P.edge h + n = c / 2 := by omega
    rw [ite_eq_left e, e', ite_eq_left hp, weights_self i hl, show 2 * (c / 2) + c % 2 = c by omega, GF.mul_one, GF.add_zero]
  · rw [ite_eq_right e, GF.zero_add]
    split
    · rw [weights_other i (by assumption) hv (by omega), GF.mul_zero]
    · rfl

theorem open_of_layer {h v : Nat} (hv : P.inLayer h v) (hn : v ∉ i.paths.inner) : ∃ c ∈ i.cover, Desc c v :=
  (node_cases 1 (by decide) (inLayer_range hv).2 (.root (inLayer_range hv).1)).resolve_left hn

theorem releasedIgnoresHidden : ReleasedIgnoresHidden := by
  intro P ⟨n, i⟩ nodes nodes' h
  rw [phi_sketch, phi_sketch]
  refine List.map_congr_left fun c hc => ?_
  have hr := inner_range i (parent_inner i hc)
  have hl := (heightOf_spec hr.1 hr.2).2
  have same {u} (e : hiddenIn i u = false) := h u (open_not_listed i e).1 (open_not_listed i e).2
  rw [weighed_eq i _ hc hl, weighed_eq i _ hc hl, same (open_below i hc (.refl _))]
  refine congrArg _ (total_congr fun m hm => ?_)
  split
  · rfl
  · rename_i hn
    obtain ⟨c', hc', hd⟩ := open_of_layer i (h := heightOf P (c / 2)) (inLayer_iff.2 (by rw [Params.size] at hm; omega)) hn
    rw [same (open_below i hc' (hd.trans ((Desc.refl _).parent (by omega))))]

end Selection.Sdith
