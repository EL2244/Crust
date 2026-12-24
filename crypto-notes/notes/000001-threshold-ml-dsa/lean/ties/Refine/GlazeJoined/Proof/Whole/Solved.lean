import Refine.GlazeJoined.Proof.Whole.Columns
/-! # The solved values and the leaves are those of the prover -/
noncomputable section
namespace Refine.GlazeJoined.Whole
open Classical Finset Rust
open Common (Bytes)
open Fips204 (integerToBits bytesToBits bitsToBytes bitsToInteger)
open Glaze (F Hash Flow)
open Glaze.Argument (eval lagrange part bits element octet many sample)
open Polynomial (C X)
open scoped Polynomial

variable {S : Sizes} (f : Fine S) {x : Sealed} {pairs : List (ℕ × ℕ)} {off w : ℕ → F} {laws : List Law}
/-- The secrets have their lengths, the masks add up to zero over 1 to 17, and the rows take the values w there. -/
structure Good (S : Sizes) (x : Sealed) (w : ℕ → F) : Prop where
  (sized : x.Sized S) (masks : ∀ k < S.mixes, ∑ h ∈ range 17, eval (x.masks.getD k []) ((h + 1 : ℕ) : F) = 0)
  (rows : ∀ r < S.rows, ∀ c < 17, eval (x.rows.getD (1 + r) []) ((c + 1 : ℕ) : F) = w (17 * r + c))
/-- The polynomial of combination k. -/
def sentPoly (S : Sizes) (x : Sealed) (pairs : List (ℕ × ℕ)) (off : ℕ → F) (laws : List Law) (k : ℕ) : F[X] :=
  poly (x.masks.getD k []) + (laws.getD k 0).spread S.rows pairs (unit 17) (rowPoly S x off)
theorem list_degree {α : Type} (l : List α) (g : α → F[X]) (n : ℕ) (h : ∀ a ∈ l, (g a).natDegree ≤ n) : (l.map g).sum.natDegree ≤ n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons]
    exact Polynomial.natDegree_add_le_of_degree_le (h a (by simp)) (ih fun b m => h b (by simp [m]))
include f
theorem sent_degree (hx : x.Sized S) {k : ℕ} (hk : k < S.mixes) (hp : ∀ r ∈ pairs, r.1 < S.rows ∧ r.2 < S.rows) :
    (sentPoly S x pairs off laws k).natDegree ≤ S.degree := by
  have fs := f.facts
  have := fs.layer; have := fs.points; have := fs.degree
  have u (c : ℕ) : (unit 17 c).natDegree ≤ 16 := natDegree_le_of (degree_through (n := 16 + 1) (by norm_num) _)
  have R (r : ℕ) (hr : r < S.rows) : (rowPoly S x off r).natDegree ≤ 16 + S.points := by
    have e : S.layer = 16 + S.points + 1 := by omega
    refine Polynomial.natDegree_add_le_of_degree_le (natDegree_le_of ?_) (natDegree_le_of ?_)
    · rw [← e, ← sized_get hx.rows (show 1 + r < S.rows + 1 by omega)]; exact degree_poly _
    · rw [← e]; exact degree_through (by omega) _
  refine Polynomial.natDegree_add_le_of_degree_le (natDegree_le_of ?_) (Polynomial.natDegree_add_le_of_degree_le ?_ ?_)
  · rw [← sized_get hx.masks hk]; exact degree_poly _
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun p m => (Polynomial.natDegree_smul_le ..).trans (Polynomial.natDegree_mul_le.trans ?_)
    have := u (p % 17); have := R (p / 17) (by have := mem_range.1 m; omega); omega
  · refine list_degree _ _ _ fun r m => Polynomial.natDegree_sum_le_of_forall_le _ _ fun c _ => (Polynomial.natDegree_smul_le ..).trans
      (Polynomial.natDegree_mul_le.trans ?_)
    have := Polynomial.natDegree_mul_le (p := unit 17 c) (q := rowPoly S x off r.1)
    have := u c; have := R _ (hp r m).1; have := R _ (hp r m).2; omega
theorem solved_eq (hx : Good S x w) (hp : ∀ r ∈ pairs, r.1 < S.rows ∧ r.2 < S.rows)
    (hl : ∀ k < S.mixes, value S.rows pairs (fun p => w p + off p) (laws.getD k 0) = 0) (e : List F) (he : e.length = S.points) :
    solved S pairs off ((List.range S.mixes).map fun k => (coeffs (S.degree + 1) (sentPoly S x pairs off laws k)).tail) e laws
      (e.flatMap fun y => S.sent.map (at' S x y)) = e.flatMap fun y => (List.range S.columns).map (at' S x y) := by
  have fs := f.facts
  obtain ⟨-, -, s1, s2, s3⟩ := sent_facts f
  have lt (c : ℕ) (hc : c ∈ S.sent) : c < S.columns := List.mem_range.1 (List.mem_filter.1 hc).1
  conv_rhs => rw [flat_getD e 0, he]
  refine List.flatMap_congr fun i hi => ?_
  have hi := List.mem_range.1 hi
  have given (c : ℕ) (hc : c ∈ S.sent) : (e.flatMap fun y => S.sent.map (at' S x y)).getD (i * S.sent.length + S.sent.idxOf c) 0 = at' S x (e.getD i 0) c := by
    have := List.idxOf_lt_length_of_mem hc
    rw [flatMap_getD_at e _ _ (fun _ _ => List.length_map _) i _ (he ▸ hi) this, List.getD_eq_getElem _ _ (by simpa), List.getElem_map,
      List.getElem_idxOf, List.getD_eq_getElem _ _ (he ▸ hi)]
  refine List.map_congr_left fun c hc => ?_
  have m := (s1 c (List.mem_range.1 hc)).2.2
  split
  · rename_i q; rw [q] at m; exact given c m
  · rename_i k q; rw [q] at m
    obtain ⟨hk, rfl⟩ := m
    have tot : ∑ h ∈ range 17, (sentPoly S x pairs off laws k).eval ((h + 1 : ℕ) : F) = -(laws.getD k 0).2.2 := by
      simp only [sentPoly, Polynomial.eval_add, eval_poly, sum_add_distrib, hx.masks k hk]
      rw [spread_sum _ _ _ hp _ (fun p => w p + off p) fun r hr c hc => ?_, hl k hk, zero_add, zero_sub]
      have := fs.layer; have := fs.points
      rw [rowPoly, Polynomial.eval_add, eval_poly, hx.rows r hr c hc, eval_through (by omega) _ (by omega), getD_rng _ _ hc]
    simp only
    rw [getD_rng _ _ hk, whole_eq _ _ (sent_degree f hx.sized hk hp) _ tot, sentPoly, Polynomial.eval_add, eval_poly, spread_eval,
      spread_congr _ _ _ hp (fun c hc => unit_eval hc _) (fun r hr => (row_eval fs _ off hx.sized hr).trans (by rw [← given _ (s2 r hr)])),
      add_sub_cancel_right, ← at_mask fs hx.sized _ hk, sub_eq_iff_eq_add]
    refine congrArg₂ (· + ·) rfl (sum_congr rfl fun j m => ?_)
    have := mem_Ico.1 m; have := fs.wide
    rw [given _ (by have := (s3 k hk).2 (j - 1) (by omega); rwa [Nat.sub_add_cancel (by omega)] at this)]

omit f in
theorem part_flat {α β : Type} (l : List α) (g : α → List β) (n : ℕ) (h : ∀ a ∈ l, (g a).length = n) (p : ℕ) (hp : p < l.length) :
    part (l.flatMap g) (p * n) n = g l[p] := by
  induction l generalizing p with
  | nil => simp at hp
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    cases p with
    | zero => rw [List.flatMap_cons, part, zero_mul, List.drop_zero, List.take_left' ha]; rfl
    | succ p =>
      rw [List.flatMap_cons, part, Nat.succ_mul, add_comm, ← List.drop_drop, List.drop_left' ha]
      exact ih (fun b m => h b (List.mem_cons_of_mem _ m)) p (by simpa using hp)
/-- The value of a line. -/
theorem line_eval (hx : x.Sized S) {i : ℕ} (hi : i < S.lines) (y : F) : eval (x.line S i) y =
    ∑ c ∈ range S.across, x.column S (i / S.layer * S.across + c) (i % S.layer) * lagrange S.span c y +
    ∑ t ∈ range S.positions, (x.more.getD i []).getD t 0 * lagrange S.span (S.across + t) y := by
  have fs := f.facts
  have := fs.span; have := fs.across; have := fs.positions
  obtain ⟨n, hn⟩ : ∃ n, S.span = n + 1 := ⟨S.span - 1, by omega⟩
  rw [Sealed.line, hn, eval_coeffs (by omega), ← hn, through_eval (by omega) _ S.span (by rw [List.length_append, sized_get hx.more hi]; simp; omega) le_rfl,
    fs.span, sum_range_add]
  refine congrArg₂ (· + ·) (sum_congr rfl fun c m => ?_) (sum_congr rfl fun t _ => ?_)
  · rw [List.getD_append _ _ _ _ (by simpa using m), getD_rng _ _ (mem_range.1 m)]
  · rw [List.getD_append_right _ _ _ _ (by simp), List.length_map, List.length_range, Nat.add_sub_cancel_left]
/-- The further values at the points. -/
def further (S : Sizes) (x : Sealed) (e : List F) : List F := e.flatMap fun y => (List.range S.layers).flatMap fun k => (List.range S.positions).map fun t =>
  ∑ r ∈ range S.layer, y ^ r * (x.more.getD (k * S.layer + r) []).getD t 0
theorem combined_eq (hx : x.Sized S) (e : List F) {i k : ℕ} (hi : i < e.length) (hk : k < S.layers) (y : F) :
    combined S (e.flatMap fun y => (List.range S.columns).map (at' S x y)) (further S x e) y i k =
      ∑ r ∈ range S.layer, e.getD i 0 ^ r * eval (x.line S (k * S.layer + r)) y := by
  have fs := f.facts
  have flat (n : ℕ) (g : ℕ → List F) (L : ℕ) (h : ∀ a, (g a).length = L) : ((List.range n).flatMap g).length = n * L := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton, h, Nat.succ_mul]
  rw [sum_congr rfl fun r m => by
    rw [line_eval f hx (fs.lines.1 ▸ below hk (mem_range.1 m)), (split_at k r (mem_range.1 m)).1, (split_at k r (mem_range.1 m)).2, mul_add, mul_sum, mul_sum],
    sum_add_distrib, sum_comm, sum_comm (s := range S.layer), combined, List.getD_eq_getElem _ _ hi]
  refine congrArg₂ (· + ·) (sum_congr rfl fun c _ => ?_) (sum_congr rfl fun t m => ?_)
  · split_ifs with h
    · rw [flatMap_getD_at e _ _ (fun _ _ => by simp) i _ hi h, getD_rng _ _ h, at', mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    · have := fs.columns
      exact (sum_eq_zero fun r _ => by rw [Sealed.column, if_neg (by omega), if_pos (by omega), zero_mul, mul_zero]).symm
  · have m := mem_range.1 m
    rw [add_mul, mul_assoc, add_assoc, further, flatMap_getD_at e _ _ (fun _ _ => flat _ _ _ fun _ => by simp) i _ hi (below hk m),
      flatMap_getD_at _ _ _ (fun _ _ => by simp) k t (by simpa) m, List.getElem_range, getD_rng _ _ m, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
theorem leaf_eq (hx : x.Sized S) (e : List F) (he : e.length = S.points ∧ e.Nodup ∧ ∀ a ∈ e, 2 ^ 20 ≤ a.val) (γ : List (List F)) (y : F) :
    leafValues S γ e (x.test S γ) (e.flatMap fun y => (List.range S.columns).map (at' S x y)) (further S x e)
      ((List.range S.layers).flatMap fun k => (List.range 17).map fun r => eval (x.line S (k * S.layer + r)) y) y = (x.polys S).map (eval · y) := by
  have fs := f.facts
  unfold leafValues
  extract_lets powers lines
  have ln : lines = (List.range S.lines).map fun i => eval (x.line S i) y := by
    have flat (n : ℕ) : (List.range (n * S.layer)).map (fun i => eval (x.line S i) y) =
        (List.range n).flatMap fun k => (List.range S.layer).map fun r => eval (x.line S (k * S.layer + r)) y := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.succ_mul, List.range_add, List.map_append, ih, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_map]; rfl
    rw [fs.lines.1, flat]
    refine List.flatMap_congr fun k hk => ?_
    have hk := List.mem_range.1 hk
    simp only
    rw [mul_comm 17 k, part_flat _ _ 17 (fun _ _ => by simp) k (by simpa), List.getElem_range]
    conv_rhs => rw [fs.layer, List.range_add, List.map_append, ← fs.layer]
    congr 1
    have u : (fun i : Fin S.points => combined S (e.flatMap fun y => (List.range S.columns).map (at' S x y)) (further S x e) y i k -
        eval ((List.range 17).map fun r => eval (x.line S (k * S.layer + r)) y) (e.getD i 0)) =
        powers.mulVec fun j => eval (x.line S (k * S.layer + (17 + j.val))) y := by
      funext i
      rw [combined_eq f hx e (by rw [he.1]; exact i.isLt) hk, eval_range, Matrix.mulVec, dotProduct]
      conv_lhs => rw [show range S.layer = range (17 + S.points) by rw [fs.layer], sum_range_add]
      simp only [mul_comm (eval _ y)]
      rw [add_sub_cancel_left, sum_range]
    rw [u, powers_solve e he.1 he.2.1 (fun a m z => absurd (he.2.2 a m) (by rw [z]; decide)), List.map_map, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range,
      List.map_map]; rfl
  rw [ln, Sealed.polys, List.map_append, List.map_map]
  congr 1
  conv_rhs => rw [← list_range x.hide [], hx.hide.1, List.map_map]
  refine List.map_congr_left fun k hk => ?_
  have hk := List.mem_range.1 hk
  have len (i : ℕ) : (x.line S i).length = S.span := by simp [Sealed.line, coeffs]
  rw [Sealed.test, part_flat _ _ S.span (fun _ _ => by simp) k (by simpa), List.getElem_range, eval_range, Function.comp, eval, sized_get hx.hide hk,
    sum_congr (s₁ := range S.lines) rfl fun i m => by rw [getD_rng _ _ (mem_range.1 m), eval, len, mul_sum], sum_comm]
  simp only [add_mul, sum_add_distrib, sum_mul, mul_assoc, add_sub_cancel_right]

end Refine.GlazeJoined.Whole
