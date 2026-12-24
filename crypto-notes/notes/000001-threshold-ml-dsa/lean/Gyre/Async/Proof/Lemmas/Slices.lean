import Gyre.Async.Proof.Model.OpeningPoly

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Gyre.Async

namespace Slices

open Gyre.Async.Opening

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

theorem linProd_high : ∀ (ls : List K) (g : ℕ), ls.length < g → linProd ls g = 0
  | [], g, h => by simp only [linProd]; rw [if_neg (by simp at h; omega)]
  | l :: ls, g, h => by
    simp only [List.length_cons] at h
    simp only [linProd]
    rw [if_neg (by omega), linProd_high ls _ (by omega), linProd_high ls _ (by omega)]
    simp

theorem linProd_eval (ls : List K) (x : K) :
    ∑ g ∈ Finset.range (ls.length + 1), x ^ g * linProd ls g = (ls.map fun l => x - l).prod := by
  induction ls with
  | nil => simp [linProd]
  | cons l ls ih =>
    simp only [linProd, List.length_cons, List.map_cons, List.prod_cons, mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_range_succ' _ (ls.length + 1), Finset.sum_range_succ (fun g => x ^ g * (l * linProd ls g)),
      linProd_high ls _ (Nat.lt_succ_self _), ← ih, sub_mul, Finset.mul_sum, Finset.mul_sum]
    simp only [Nat.succ_ne_zero, if_false, if_true, Nat.add_sub_cancel, mul_zero, add_zero]
    congr 1 <;> refine Finset.sum_congr rfl fun g _ => by ring

theorem linProd_eval_le (ls : List K) (x : K) {n : ℕ} (hn : ls.length < n) :
    ∑ g ∈ Finset.range n, x ^ g * linProd ls g = (ls.map fun l => x - l).prod := by
  rw [← linProd_eval]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun g _ hg => ?_).symm
  rw [linProd_high ls g (by simpa using hg), mul_zero]

theorem list_sum_finset {α β : Type} (L : List α) (S : Finset β) (F : α → β → A) :
    (L.map fun m => ∑ g ∈ S, F m g).sum = ∑ g ∈ S, (L.map fun m => F m g).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, Finset.sum_add_distrib]

theorem coeff_interp (I : Nodes K) {nodes : List ℕ} (v : ℕ → A) (x : ℕ) :
    ∑ g ∈ Finset.range nodes.length, ((x : K) ^ g) • I.coeff nodes v g = I.interp nodes v x := by
  unfold Nodes.coeff Nodes.interp
  simp only [List.smul_sum, List.map_map, Function.comp_def]
  rw [← list_sum_finset]
  congr 1
  refine List.map_congr_left fun m hm => ?_
  have hlt : (nodes.filter fun l => decide (l ≠ m)).length < nodes.length :=
    List.length_filter_lt_length_iff_exists.2 ⟨m, hm, by simp⟩
  simp only [smul_smul, ← Finset.sum_smul, ← mul_assoc, ← Finset.sum_mul]
  rw [linProd_eval_le _ _ (by simpa using hlt), Nodes.w, List.map_map, List.prod_map_mul]
  rfl

theorem coeff_congr (I : Nodes K) {nodes : List ℕ} {v v' : ℕ → A} (h : ∀ m ∈ nodes, v m = v' m) (g : ℕ) :
    I.coeff nodes v g = I.coeff nodes v' g := by
  unfold Nodes.coeff
  congr 1
  exact List.map_congr_left fun m hm => by rw [h m hm]

theorem coeff_high (I : Nodes K) {nodes : List ℕ} (v : ℕ → A) {g : ℕ} (hg : nodes.length ≤ g) :
    I.coeff nodes v g = 0 := by
  unfold Nodes.coeff
  refine List.sum_eq_zero fun a ha => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ha
  have hlt : (nodes.filter fun l => decide (l ≠ m)).length < nodes.length :=
    List.length_filter_lt_length_iff_exists.2 ⟨m, hm, by simp⟩
  dsimp only
  rw [linProd_high _ _ (by rw [List.length_map]; omega), zero_mul, zero_smul]

theorem coeff_map (I : Nodes K) (nodes : List ℕ) (φ : A →ₗ[K] A) (v : ℕ → A) (g : ℕ) :
    I.coeff nodes (fun m => φ (v m)) g = φ (I.coeff nodes v g) := by
  simp only [Nodes.coeff, map_list_sum, List.map_map, Function.comp_def, map_smul]

theorem evalCol_isPoly {f : ℕ} {col : List A} (hcol : col.length = f + 1) : IsPoly K f (evalCol col) :=
  ⟨fun g => col.getD g 0, fun x => by rw [evalCol_eq (K := K), hcol]⟩

theorem coeff_evalCol (I : Nodes K) {f : ℕ} {nodes : List ℕ} (hn : nodes.Nodup) (hN : ∀ l ∈ nodes, l ≤ I.N)
    (hlen : nodes.length = f + 1) (hfN : f ≤ I.N) {col : List A} (hcol : col.length = f + 1) (g : ℕ) :
    I.coeff nodes (fun h => evalCol col h) g = col.getD g 0 := by
  by_cases hg : g ≤ f
  · refine sub_eq_zero.1 (coef_eq_zero I (d := f)
      (a := fun g => I.coeff nodes (fun h => evalCol col h) g - col.getD g 0) hfN (fun x => ?_) g hg)
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← hlen, coeff_interp, interp_of_isPoly I hn hN (evalCol_isPoly hcol) (by omega), evalCol_eq (K := K), hcol,
      hlen, sub_self]
  · rw [coeff_high I _ (by omega), List.getD_eq_default _ _ (by omega)]

theorem zipIdx_sum {α : Type} (F : ℕ → α → A) (d : α) : ∀ (xs : List α) (n : ℕ),
    ((xs.zipIdx n).map fun y => F y.2 y.1).sum = ∑ u ∈ Finset.range xs.length, F (n + u) (xs.getD u d)
  | [], n => by simp
  | a :: xs, n => by
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, zipIdx_sum F d xs (n + 1), List.length_cons,
      Finset.sum_range_succ', add_comm]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [show n + 1 + u = n + (u + 1) by omega]
    rfl

theorem weighCols_eq (W : ℕ → A →ₗ[K] A) (xs : List A) :
    Ctx.weighCols W xs = ∑ u ∈ Finset.range xs.length, W u (xs.getD u 0) := by
  rw [Ctx.weighCols, zipIdx_sum (fun u a => W u a) 0]
  simp

theorem weighted_eq (w : ℕ → A) (xs : List A) :
    weighted w xs = ∑ u ∈ Finset.range xs.length, w u * xs.getD u 0 := by
  rw [weighted, zipIdx_sum (fun u a => w u * a) 0]
  simp

theorem getD_zipWith_add {xs ys : List A} (h : xs.length = ys.length) (u : ℕ) :
    (List.zipWith (· + ·) xs ys).getD u 0 = xs.getD u 0 + ys.getD u 0 := by
  by_cases hu : u < xs.length
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ (by omega)]
    simp
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega),
      List.getD_eq_default _ _ (by omega), add_zero]

theorem ext_getD {xs ys : List A} (h : xs.length = ys.length) (he : ∀ u < xs.length, xs.getD u 0 = ys.getD u 0) :
    xs = ys :=
  List.ext_getElem h fun u h1 h2 => by
    have := he u h1
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

theorem weighted_zipWith_add (w : ℕ → A) {xs ys : List A} (h : xs.length = ys.length) :
    weighted w (List.zipWith (· + ·) xs ys) = weighted w xs + weighted w ys := by
  simp only [weighted_eq, List.length_zipWith, ← h, min_self, getD_zipWith_add h, mul_add, Finset.sum_add_distrib]

variable (c : Ctx K A P) (s : Sid P A) (prev : List Shape)

theorem mem_cols {col : List (Option Val)} : col ∈ c.cols s prev ↔ ∃ vs ∈ c.parts s prev,
    ∃ k < (vs.length + s.f) / (s.f + 1), (List.range (s.f + 1)).map (fun g => vs[k * (s.f + 1) + g]?) = col := by
  simp only [Ctx.cols, List.mem_flatMap, List.mem_map, List.mem_range]

theorem cols_length {col : List (Option Val)} (h : col ∈ c.cols s prev) : col.length = s.f + 1 := by
  obtain ⟨vs, -, k, -, rfl⟩ := (mem_cols c s prev).1 h
  simp

theorem mem_layout {v : Val} : v ∈ c.layout s prev ↔ ∃ vs ∈ c.parts s prev, v ∈ vs := by
  simp only [Ctx.layout, Ctx.parts, Ctx.chi, List.range_succ, List.map_append, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, List.map_cons, List.map_nil]
  tauto

theorem layout_col {v : Val} (hv : v ∈ c.layout s prev) : ∃ col ∈ c.cols s prev, some v ∈ col := by
  obtain ⟨vs, hvs, hv⟩ := (mem_layout c s prev).1 hv
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hv
  have h1 := Nat.div_add_mod p (s.f + 1)
  have h2 := Nat.mod_lt p (show 0 < s.f + 1 by omega)
  refine ⟨_, (mem_cols c s prev).2 ⟨vs, hvs, p / (s.f + 1), ?_, rfl⟩, List.mem_map.2 ⟨p % (s.f + 1),
    List.mem_range.2 h2, ?_⟩⟩
  · rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), add_mul, mul_comm]
    omega
  · rw [mul_comm, h1, List.getElem?_eq_getElem hp]

theorem col_part {col : List (Option Val)} (h : col ∈ c.cols s prev) :
    ∃ vs ∈ c.parts s prev, ∀ v, some v ∈ col → v ∈ vs := by
  obtain ⟨vs, hvs, k, -, rfl⟩ := (mem_cols c s prev).1 h
  refine ⟨vs, hvs, fun v hv => ?_⟩
  obtain ⟨g, -, hg⟩ := List.mem_map.1 hv
  exact List.mem_of_getElem? hg

theorem col_layout {col : List (Option Val)} (h : col ∈ c.cols s prev) {v : Val} (hv : some v ∈ col) :
    v ∈ c.layout s prev := by
  obtain ⟨vs, hvs, h⟩ := col_part c s prev h
  exact (mem_layout c s prev).2 ⟨vs, hvs, h v hv⟩

theorem cols_sent {col : List (Option Val)} (h : col ∈ c.cols s prev) {v v' : Val} (hv : some v ∈ col)
    (hv' : some v' ∈ col) : v.free = v'.free := by
  obtain ⟨vs, hvs, h⟩ := col_part c s prev h
  have h1 := h v hv
  have h2 := h v' hv'
  simp only [Ctx.parts, List.mem_cons, List.not_mem_nil, or_false] at hvs
  rcases hvs with rfl | rfl | rfl
  · simp only [List.mem_singleton] at h1 h2
    rw [h1, h2]
  · simp only [List.mem_append, List.mem_map] at h1 h2
    rcases h1 with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> rcases h2 with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> rfl
  · split_ifs at h1 h2
    · simp only [List.mem_append, List.mem_map] at h1 h2
      rcases h1 with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> rcases h2 with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> rfl
    · cases h1

def place (u g : ℕ) : Option Val := ((c.cols s prev).getD u []).getD g none

theorem getD_map_elim (col : List (Option Val)) (x : Val → A) (g : ℕ) :
    (col.map (·.elim 0 x)).getD g 0 = (col.getD g none).elim 0 x := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases col[g]? <;> rfl

theorem slice_length (x : Val → A) (r : ℕ) : (c.slice s prev x r).length = (c.cols s prev).length := by
  simp [Ctx.slice, Ctx.colVals]

theorem total_length (W : ℕ → A →ₗ[K] A) (x : Val → A) : (c.total W s prev x).length = s.f + 1 := by
  simp [Ctx.total]

theorem slice_getD (x : Val → A) (r u : ℕ) : (c.slice s prev x r).getD u 0 =
    ∑ g ∈ Finset.range (s.f + 1), ((r : K) ^ g) • (place c s prev u g).elim 0 x := by
  unfold place
  by_cases hu : u < (c.cols s prev).length
  · rw [List.getD_eq_getElem _ _ (by rwa [slice_length]), List.getD_eq_getElem _ _ hu]
    simp only [Ctx.slice, Ctx.colVals, List.getElem_map, evalCol_eq (K := K), List.length_map, getD_map_elim,
      cols_length c s prev (List.getElem_mem hu)]
  · rw [List.getD_eq_default _ _ (by rw [slice_length]; omega), List.getD_eq_default _ _ (by omega)]
    simp

theorem total_getD (W : ℕ → A →ₗ[K] A) (x : Val → A) (g : ℕ) : (c.total W s prev x).getD g 0 =
    ∑ u ∈ Finset.range (c.cols s prev).length, W u ((place c s prev u g).elim 0 x) := by
  have key : ∀ u ∈ Finset.range (c.cols s prev).length, ((c.colVals s prev x).map (·.getD g 0)).getD u 0 =
      (place c s prev u g).elim 0 x := fun u hu => by
    have hu := Finset.mem_range.1 hu
    rw [List.getD_eq_getElem _ _ (by simpa [Ctx.colVals] using hu), place, List.getD_eq_getElem _ _ hu]
    simp only [Ctx.colVals, List.getElem_map, getD_map_elim]
  by_cases hg : g < s.f + 1
  · rw [Ctx.total, getD_map_range _ _ hg, weighCols_eq]
    simp only [List.length_map, Ctx.colVals] at key ⊢
    exact Finset.sum_congr rfl fun u hu => by rw [key u hu]
  · rw [List.getD_eq_default _ _ (by rw [total_length]; omega)]
    refine (Finset.sum_eq_zero fun u hu => ?_).symm
    have hu := Finset.mem_range.1 hu
    rw [place, List.getD_eq_getElem _ _ hu,
      List.getD_eq_default _ _ (by rw [cols_length c s prev (List.getElem_mem hu)]; omega)]
    simp

theorem colVals_congr {x y : Val → A} (h : ∀ v ∈ c.layout s prev, x v = y v) : c.colVals s prev x = c.colVals s prev y := by
  refine List.map_congr_left fun col hc => List.map_congr_left fun o ho => ?_
  cases o with
  | none => rfl
  | some v => exact h v (col_layout c s prev hc ho)

theorem slice_congr {x y : Val → A} (h : ∀ v ∈ c.layout s prev, x v = y v) (r : ℕ) :
    c.slice s prev x r = c.slice s prev y r := by
  rw [Ctx.slice, colVals_congr c s prev h, Ctx.slice]

theorem total_congr (W : ℕ → A →ₗ[K] A) {x y : Val → A} (h : ∀ v ∈ c.layout s prev, x v = y v) :
    c.total W s prev x = c.total W s prev y := by
  rw [Ctx.total, colVals_congr c s prev h, Ctx.total]

theorem elim_add (o : Option Val) (x y : Val → A) : o.elim 0 (x + y) = o.elim 0 x + o.elim 0 y := by
  cases o <;> simp

theorem elim_interp (o : Option Val) (hs : List ℕ) (G : ℕ → Val → A) (y : ℕ) :
    o.elim 0 (fun v => c.I.interp hs (fun h => G h v) y) = c.I.interp hs (fun h => o.elim 0 (G h)) y := by
  cases o with
  | none => exact (interp_zero c.I hs y).symm
  | some v => rfl

theorem interp_finset_sum {β : Type} (I : Nodes K) (hs : List ℕ) (S : Finset β) (F : β → ℕ → A) (y : ℕ) :
    I.interp hs (fun h => ∑ b ∈ S, F b h) y = ∑ b ∈ S, I.interp hs (F b) y := by
  simp only [Nodes.interp, Finset.smul_sum, list_sum_finset]

theorem slice_add (x y : Val → A) (r : ℕ) :
    c.slice s prev (x + y) r = List.zipWith (· + ·) (c.slice s prev x r) (c.slice s prev y r) :=
  ext_getD (by simp [slice_length]) fun u _ => by
    rw [getD_zipWith_add (by simp [slice_length])]
    simp only [slice_getD, elim_add, smul_add, Finset.sum_add_distrib]

theorem total_add (W : ℕ → A →ₗ[K] A) (x y : Val → A) :
    c.total W s prev (x + y) = List.zipWith (· + ·) (c.total W s prev x) (c.total W s prev y) :=
  ext_getD (by simp [total_length]) fun g _ => by
    rw [getD_zipWith_add (by simp [total_length])]
    simp only [total_getD, elim_add, map_add, Finset.sum_add_distrib]

theorem total_zero (W : ℕ → A →ₗ[K] A) : c.total W s prev (fun _ => 0) = List.replicate (s.f + 1) 0 :=
  ext_getD (by simp [total_length]) fun g _ => by
    rw [total_getD, Finset.sum_eq_zero fun u _ => by cases place c s prev u g <;> simp]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl

theorem weighted_total_add (w : ℕ → A) (W : ℕ → A →ₗ[K] A) (x y : Val → A) :
    weighted w (c.total W s prev (x + y)) = weighted w (c.total W s prev x) + weighted w (c.total W s prev y) := by
  rw [total_add, weighted_zipWith_add _ (by simp [total_length])]

theorem weighCols_slice (W : ℕ → A →ₗ[K] A) (x : Val → A) (h : ℕ) :
    Ctx.weighCols W (c.slice s prev x h) = evalCol (c.total W s prev x) h := by
  rw [weighCols_eq, evalCol_eq (K := K), slice_length, total_length]
  simp only [slice_getD, total_getD, map_sum, map_smul, Finset.smul_sum]
  exact Finset.sum_comm

theorem slice_interp (hs : List ℕ) (G : ℕ → Val → A) (y r u : ℕ) :
    (c.slice s prev (fun v => c.I.interp hs (fun h => G h v) y) r).getD u 0 =
      c.I.interp hs (fun h => (c.slice s prev (G h) r).getD u 0) y := by
  simp only [slice_getD, elim_interp, interp_finset_sum, interp_smul]

def scoreL (w : ℕ → A) (W : ℕ → A →ₗ[K] A) : (Val → A) →ₗ[K] A where
  toFun x := weighted w (c.total W s prev x)
  map_add' := weighted_total_add c s prev w W
  map_smul' a x := by
    simp only [weighted_eq, total_length, total_getD, RingHom.id_apply, Finset.smul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun u _ => ?_
    cases place c s prev u g <;> simp

theorem scoreL_apply (w : ℕ → A) (W : ℕ → A →ₗ[K] A) (x : Val → A) :
    scoreL c s prev w W x = weighted w (c.total W s prev x) := rfl

theorem slice_isPoly_place (x : Val → A) (u : ℕ) : IsPoly K s.f fun r => (c.slice s prev x r).getD u 0 :=
  ⟨fun g => (place c s prev u g).elim 0 x, fun r => slice_getD c s prev x r u⟩

theorem fromSlices_congr {hs : List ℕ} {vec vec' : ℕ → List A} (h : ∀ r ∈ hs, vec r = vec' r) :
    c.fromSlices s prev hs vec = c.fromSlices s prev hs vec' := by
  funext v
  unfold Ctx.fromSlices
  congr 2
  funext y
  exact coeff_congr c.I (fun r hr => by rw [h r hr]) _

theorem ros_N (hr : c.committeeOk s.committee = true) : s.f ≤ c.I.N ∧ s.n ≤ c.I.N := by
  simp only [Ctx.committeeOk, Bool.and_eq_true, decide_eq_true_eq] at hr
  have h1 := hr.1.1.2
  have h2 := hr.1.2
  unfold Sid.f Sid.n
  omega

theorem fromSlices_slice (hr : c.committeeOk s.committee = true) {hs : List ℕ} (hn : hs.Nodup) (hb : ∀ h ∈ hs, 1 ≤ h ∧ h ≤ s.n)
    (hlen : hs.length = s.f + 1) (x : Val → A) {v : Val} (hv : v ∈ c.layout s prev) :
    c.fromSlices s prev hs (c.slice s prev x) v = x v := by
  obtain ⟨col0, hc0, hv0⟩ := layout_col c s prev hv
  obtain ⟨u0, hu0, rfl⟩ := List.getElem_of_mem hc0
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun y : List (Option Val) × ℕ =>
    decide (some v ∈ y.1))).2 ⟨((c.cols s prev)[u0], u0), List.mem_zipIdx_iff_getElem?.2
      (List.getElem?_eq_getElem hu0), by simpa using hv0⟩)
  have h1 : some v ∈ y.1 := by simpa using List.find?_some hy
  have h2 : (c.cols s prev)[y.2]? = some y.1 := List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some hy)
  have hcl := cols_length c s prev (List.mem_of_getElem? h2)
  have e : (fun h => (c.slice s prev x h).getD y.2 0) = fun h => evalCol (y.1.map (·.elim 0 x)) h := funext fun h => by
    simp only [Ctx.slice, Ctx.colVals, List.getD_eq_getElem?_getD, List.getElem?_map, h2, Option.map_some,
      Option.getD_some]
  rw [Ctx.fromSlices, hy, Option.map_some, Option.getD_some, e, coeff_evalCol c.I hn
    (fun l hl => (hb l hl).2.trans (ros_N c s hr).2) hlen (ros_N c s hr).1 (by simpa using hcl), getD_map_elim,
    List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem h1), List.getElem_idxOf]
  rfl

theorem slice_ext (hr : c.committeeOk s.committee = true) {hs : List ℕ} (hn : hs.Nodup) (hb : ∀ h ∈ hs, 1 ≤ h ∧ h ≤ s.n)
    (hlen : s.f + 1 ≤ hs.length) {x y : Val → A} (h : ∀ h ∈ hs, c.slice s prev x h = c.slice s prev y h)
    {v : Val} (hv : v ∈ c.layout s prev) : x v = y v := by
  have hn' : (hs.take (s.f + 1)).Nodup := hn.sublist (List.take_sublist _ _)
  have hb' : ∀ h ∈ hs.take (s.f + 1), 1 ≤ h ∧ h ≤ s.n := fun h hh => hb h (List.mem_of_mem_take hh)
  have hl' : (hs.take (s.f + 1)).length = s.f + 1 := by rw [List.length_take]; omega
  rw [← fromSlices_slice c s prev hr hn' hb' hl' x hv, ← fromSlices_slice c s prev hr hn' hb' hl' y hv,
    fromSlices_congr c s prev fun r hr => h r (List.mem_of_mem_take hr)]

end Slices

end Gyre.Async
