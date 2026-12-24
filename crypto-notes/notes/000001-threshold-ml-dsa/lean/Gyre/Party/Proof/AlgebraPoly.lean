import Gyre.Party.Proof.AlgebraLists
/-! # Weights, sums, tapes and interpolation on lists, against those of the engine -/
noncomputable section
namespace Gyre.Party
open Common Classical Finset Polynomial
open Gyre.Circuit (nth)
open Gyre.Engine (Setup point Ext Rows Poly trim)
variable {p : Setup}

theorem weight_def (P : List ℕ) (x i : ℕ) :
    weight P x i = ((P.erase i).map fun j : ℕ => ((x : Fq) - j) * ((i : Fq) - j)⁻¹).prod := by
  rw [weight]
  induction P.erase i with
  | nil => rfl
  | cons a l ih => exact congrArg (_ * ·) ih
theorem weight_eq (G : Finset (Engine.Party p)) (j : Engine.Party p) : weight (rising G) 0 (num j) = Engine.weight G j := by
  rw [weight_def, ← rising_erase, prod_rising, Engine.weight]
  refine prod_congr rfl fun i _ => ?_
  rw [cast_num, cast_num, Nat.cast_zero, zero_sub, ← neg_sub (point i), inv_neg, neg_mul_neg]

/-! ## Dealt vectors as rows -/
/-- A vector of r rows and 16 mask values among the rows of the engine, with zero in the rows from r on, and back. -/
def embed (r : ℕ) (v : List Fq) : Rows p Fq := fun t =>
  if t.val < r then v.getD t 0 else if t.val < p.rows then 0 else v.getD (r + (t - p.rows)) 0
def extract (r : ℕ) (w : Rows p Fq) : List Fq := (List.range r).map (nth w) ++ (List.range 16).map fun k => nth w (p.rows + k)

theorem nth_embed_row {r t : ℕ} (ht : t < p.rows) (v : List Fq) :
    nth (embed (p := p) r v) t = if t < r then v.getD t 0 else 0 := by
  simp [nth, embed, ht, show t < p.rows + 16 by omega]
theorem nth_embed_mask {r k : ℕ} (hr : r ≤ p.rows) (hk : k < 16) (v : List Fq) :
    nth (embed (p := p) r v) (p.rows + k) = v.getD (r + k) 0 := by
  simp [nth, embed, hk, show ¬ p.rows + k < r by omega]
theorem trim_embed (r : ℕ) (v : List Fq) : trim r (embed (p := p) r v) = embed r v := by
  funext t; unfold trim embed; split_ifs <;> first | rfl | omega
@[simp] theorem length_extract (r : ℕ) (w : Rows p Fq) : (extract r w).length = r + 16 := by simp [extract]
theorem embed_extract (r : ℕ) (w : Rows p Fq) : embed r (extract r w) = trim r w := by
  funext t
  have := t.isLt
  unfold trim embed extract
  split_ifs with a b c d
  · omega
  · rw [List.getD_append _ _ _ _ (by simpa), List.getD_eq_getElem _ _ (by simpa)]; simp [nth]
  · rfl
  · omega
  · omega
  · rw [List.getD_append_right _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp; omega)]
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range, Nat.add_sub_cancel_left,
      show p.rows + (t.val - p.rows) = t.val by omega, nth, dif_pos this]
theorem extract_embed {r : ℕ} (hr : r ≤ p.rows) {v : List Fq} (hv : v.length = r + 16) : extract r (embed (p := p) r v) = v := by
  refine List.ext_getElem (by simp [hv]) fun k h h' => ?_
  simp only [extract, List.getElem_append, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
  split_ifs with a
  · rw [nth_embed_row (by omega), if_pos a, List.getD_eq_getElem]
  · rw [nth_embed_mask hr (by omega), show r + (k - r) = k by omega, List.getD_eq_getElem]
theorem embed_inj {r : ℕ} (hr : r ≤ p.rows) {v w : List Fq} (hv : v.length = r + 16) (hw : w.length = r + 16)
    (e : embed (p := p) r v = embed r w) : v = w := by rw [← extract_embed hr hv, e, extract_embed hr hw]
theorem getD_zipWith (g : Fq → Fq → Fq) (g0 : g 0 0 = 0) {u v : List Fq} (h : u.length = v.length) (k : ℕ) :
    (List.zipWith g u v).getD k 0 = g (u.getD k 0) (v.getD k 0) := by
  by_cases hk : k < u.length
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (h ▸ hk),
      List.getElem_zipWith]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega), g0]
theorem embed_add (r : ℕ) {u v : List Fq} (h : u.length = v.length) :
    embed (p := p) r (List.zipWith (· + ·) u v) = embed r u + embed r v := by
  funext t; simp only [embed, Pi.add_apply, getD_zipWith _ (add_zero 0) h]; split_ifs <;> simp
theorem embed_sub (r : ℕ) {u v : List Fq} (h : u.length = v.length) :
    embed (p := p) r (List.zipWith (· - ·) u v) = embed r u - embed r v := by
  funext t; simp only [embed, Pi.sub_apply, getD_zipWith _ (sub_zero 0) h]; split_ifs <;> simp

theorem total_eq {r : ℕ} (hr : r ≤ p.rows) (γ : Ext Fq) {v : List Fq} (hv : v.length = r + 16) :
    total γ v = Engine.total γ (embed (p := p) r v) := by
  rw [total, Engine.total, hv, Nat.add_sub_cancel]
  refine congrArg₂ (· + ·) ?_ ?_
  · funext k; exact (nth_embed_mask hr k.isLt v).symm
  · rw [← sum_subset (range_subset_range.2 hr) fun t ht n => by
      rw [nth_embed_row (mem_range.1 ht), if_neg (by simpa using n), zero_smul]]
    exact sum_congr rfl fun t ht => by rw [nth_embed_row (by have := mem_range.1 ht; omega), if_pos (mem_range.1 ht)]

/-- The vector that stands at the place of the point a. -/
def entry (P : List ℕ) (v : List (List Fq)) (a : ℕ) : List Fq := v.getD (P.idxOf a) []
theorem zip_eq {P : List ℕ} {v : List (List Fq)} (nd : P.Nodup) (len : v.length = P.length) :
    P.zip v = P.map fun a => (a, entry P v a) :=
  List.ext_getElem (by simp [len]) fun k h h' => by
    have hk : k < P.length := by simpa using h'
    simp [entry, nd.idxOf_getElem k hk, len ▸ hk]
theorem entry_map {P : List ℕ} (g : ℕ → List Fq) {a : ℕ} (ha : a ∈ P) : entry P (P.map g) a = g a := by
  have := List.idxOf_lt_length_iff.2 ha
  rw [entry, List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getElem_idxOf]
theorem map_entry {P : List ℕ} {v : List (List Fq)} (nd : P.Nodup) (len : v.length = P.length) : P.map (entry P v) = v := by
  have := congrArg (List.map Prod.snd) (zip_eq nd len)
  rw [List.map_snd_zip len.le, List.map_map] at this
  exact this.symm

/-- The two tapes agree on the values that the rows give. Above them one reads the mask and the other reads zero. -/
theorem tape_eq {r : ℕ} (hr : r ≤ p.rows) (D : Finset (Engine.Party p)) {v : List (List Fq)} (len : v.length = #D) {x : ℕ}
    (hx : x < r * (#D - p.f)) :
    tape (rising D) v p.f x = Engine.tape D (fun i => embed r (entry (rising D) v (num i))) x := by
  have row : x / (#D - p.f) < r := Nat.div_lt_of_lt_mul (mul_comm r _ ▸ hx)
  rw [tape, zip_eq (rising_nodup D) (by simpa), List.map_map, sum_rising, length_rising, Engine.tape]
  exact sum_congr rfl fun i _ => by simp only [Function.comp, cast_num, nth_embed_row (row.trans_le hr), if_pos row]

/-! ## Interpolation -/
/-- Distinct points below the modulus. -/
def Points (P : List ℕ) : Prop := P.Nodup ∧ ∀ a ∈ P, a < q
theorem Points.injOn {P : List ℕ} (h : Points P) : Set.InjOn (Nat.cast : ℕ → Fq) P.toFinset := fun a ha b hb e => by
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (h.2 a (by simpa using ha)), Nat.mod_eq_of_lt (h.2 b (by simpa using hb))] at e
theorem points_of_le {P : List ℕ} (nd : P.Nodup) (h : ∀ a ∈ P, a < 256) : Points P :=
  ⟨nd, fun a ha => (h a ha).trans (by norm_num)⟩
/-- The polynomial through place c of the vectors v at the points P, and its coefficients. -/
def interp (P : List ℕ) (v : List (List Fq)) (c : ℕ) : Fq[X] :=
  Lagrange.interpolate P.toFinset Nat.cast fun a => (entry P v a).getD c 0
def poly (p : Setup) (P : List ℕ) (v : List (List Fq)) (c : ℕ) : Poly p := fun k => (interp P v c).coeff k

theorem weight_basis {P : List ℕ} (nd : P.Nodup) (x i : ℕ) : weight P x i = (Lagrange.basis P.toFinset Nat.cast i).eval (x : Fq) := by
  have : (P.erase i).toFinset = P.toFinset.erase i := by ext; simp [nd.mem_erase_iff]
  rw [weight_def, ← List.prod_toFinset _ (nd.erase i), this, Lagrange.basis, eval_prod]
  exact prod_congr rfl fun j _ => by simp [Lagrange.basisDivisor, mul_comm]
theorem through_interp {P : List ℕ} {v : List (List Fq)} (nd : P.Nodup) (len : v.length = P.length) (x n : ℕ) :
    through P v x n = (List.range n).map fun c => (interp P v c).eval (x : Fq) := by
  refine List.map_congr_left fun c _ => ?_
  rw [zip_eq nd len, List.map_map, ← List.sum_toFinset _ nd, interp, Lagrange.interpolate_apply, eval_finsetSum]
  exact sum_congr rfl fun a _ => by simp [weight_basis nd, mul_comm]
variable {P : List ℕ} {v : List (List Fq)}
theorem eval_interp (h : Points P) (few : P.length ≤ p.f + 1) (c : ℕ) (x : Fq) :
    (interp P v c).eval x = ∑ k, poly p P v c k * x ^ k.val := by
  have deg : (interp P v c).natDegree < p.f + 1 := by
    by_cases h0 : interp P v c = 0
    · simp [h0]
    · exact (natDegree_lt_iff_degree_lt h0).2 ((Lagrange.degree_interpolate_lt _ h.injOn).trans_le
        (by exact_mod_cast (List.toFinset_card_le P).trans few))
  rw [eval_eq_sum_range' deg, ← Fin.sum_univ_eq_sum_range fun k => (interp P v c).coeff k * x ^ k]; rfl
/-- Interpolation at a party, and at zero, reads one polynomial for each place. -/
theorem through_num (h : Points P) (len : v.length = P.length) (few : P.length ≤ p.f + 1) (j : Engine.Party p) (n : ℕ) :
    through P v (num j) n = (List.range n).map fun c => (poly p P v c).at j := by
  simp only [through_interp h.1 len, eval_interp h few, cast_num, Engine.Poly.at]
theorem through_zero (h : Points P) (len : v.length = P.length) (few : P.length ≤ p.f + 1) (n : ℕ) :
    through P v 0 n = (List.range n).map fun c => poly p P v c 0 := by
  simp [through_interp h.1 len, eval_interp h few, Fin.sum_univ_succ]
theorem poly_point (h : Points P) (few : P.length ≤ p.f + 1) (c : ℕ) {a : ℕ} (ha : a ∈ P) :
    ∑ k, poly p P v c k * (a : Fq) ^ k.val = (entry P v a).getD c 0 := by
  rw [← eval_interp h few]; exact Lagrange.eval_interpolate_at_node _ h.injOn (by simpa)
theorem poly_at (h : Points P) (few : P.length ≤ p.f + 1) (c : ℕ) {j : Engine.Party p} (hj : num j ∈ P) :
    (poly p P v c).at j = (entry P v (num j)).getD c 0 := by rw [← poly_point h few c hj, cast_num]; rfl
/-- On f + 1 points there is no other such polynomial. -/
theorem poly_unique (h : Points P) (full : P.length = p.f + 1) {c : ℕ} {y : Poly p}
    (hy : ∀ a ∈ P, ∑ k, y k * (a : Fq) ^ k.val = (entry P v a).getD c 0) : y = poly p P v c := by
  have coeff (k : Fin (p.f + 1)) : y.poly.coeff k = y k := by
    simp [Engine.Poly.poly, coeff_monomial, Fin.val_inj]
  have deg : y.poly.degree < (#P.toFinset : ℕ) := by
    rw [List.toFinset_card_of_nodup h.1, full]
    exact (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun k _ =>
      (degree_monomial_le _ _).trans_lt (by exact_mod_cast k.isLt))
  have := Lagrange.eq_interpolate_of_eval_eq (fun a => (entry P v a).getD c 0) h.injOn deg fun a ha => by
    rw [← hy a (by simpa using ha)]; simp [Engine.Poly.poly, eval_finsetSum]
  funext k; rw [← coeff, this]; rfl

/-! ## The sums of a header: values at points, and coefficients -/
def coefs (p : Setup) (P : List ℕ) (v : List (List Fq)) : Fin (p.f + 1) → Ext Fq := fun k c => poly p P v c k
def values (P : List ℕ) (σ : Fin (p.f + 1) → Ext Fq) : List (List Fq) := P.map fun a : ℕ => List.ofFn (∑ e, (a : Fq) ^ e.val • σ e)

theorem through_coefs (h : Points P) (len : v.length = P.length) (few : P.length ≤ p.f + 1) (j : Engine.Party p) :
    through P v (num j) 16 = List.ofFn (∑ e, point j ^ e.val • coefs p P v e) := by
  rw [through_num h len few]
  exact List.ext_getElem (by simp) fun c _ _ => by
    rw [List.getElem_ofFn]; simp [Engine.Poly.at, coefs, Finset.sum_apply, mul_comm]
theorem coefs_unique (h : Points P) (full : P.length = p.f + 1) {σ : Fin (p.f + 1) → Ext Fq}
    (hσ : ∀ a : ℕ, a ∈ P → List.ofFn (∑ e, (a : Fq) ^ e.val • σ e) = entry P v a) : coefs p P v = σ := by
  funext k c
  refine (congrFun (poly_unique (y := fun k => σ k c) h full fun a ha => ?_) k).symm
  rw [← hσ a ha, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  simp [Finset.sum_apply, mul_comm]
theorem coefs_values (h : Points P) (full : P.length = p.f + 1) (σ : Fin (p.f + 1) → Ext Fq) : coefs p P (values P σ) = σ :=
  coefs_unique h full fun _ ha => by rw [values, entry_map _ ha]
theorem values_coefs (h : Points P) (len : v.length = P.length) (few : P.length ≤ p.f + 1) (wide : ∀ u ∈ v, u.length = 16) :
    values P (coefs p P v) = v := by
  refine .trans (List.map_congr_left fun a ha => ?_) (map_entry h.1 len)
  have w : (entry P v a).length = 16 := wide _ (by rw [← map_entry h.1 len]; rw [entry_map _ ha]; exact List.mem_map_of_mem ha)
  refine List.ext_getElem (by simp [w]) fun c hc _ => ?_
  rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0, ← poly_point h few c ha, List.getD_eq_getElem _ _ hc,
    List.getElem_ofFn]
  simp [Finset.sum_apply, coefs, mul_comm]
end Gyre.Party
