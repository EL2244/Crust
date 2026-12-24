import Bridge.Base
/-! The transforms agree, and depend on residues only. -/
namespace Bridge
open MlDsa PQ.Spec

theorem get_arr (w : Dsa.Poly) (j : Nat) : w.toArray[j]! = w.at j := by
  simp [Dsa.Poly.at, Array.getElem!_eq_getD]

theorem poly_arr {f : Nat → Int} {w : Dsa.Poly} (h : ∀ j < 256, f j % 8380417 = w.at j) : Fips.poly f = w.toArray := by
  refine Array.ext (by simp [Fips.poly]) fun j h1 h2 => ?_
  have hj : j < 256 := by simpa using h2
  simp [Fips.poly, h j hj, at_eq _ hj]

theorem zeta_eq : ∀ m < 256, Fips.zeta m = zeta m := by decide +kernel

theorem q_eq : ((Dsa.q : Nat) : Int) = 8380417 := rfl

/-- a holds the residues of w, or w itself. -/
def Near (a : Array Int) (w : Dsa.Poly) : Prop := ∀ j, a[j]! % 8380417 = w.at j % 8380417

theorem near_arr (w : Dsa.Poly) : Near w.toArray w := fun j => by rw [get_arr]
theorem near_poly {f : Nat → Int} {w : Dsa.Poly} (h : ∀ j < 256, f j % 8380417 = w.at j % 8380417) : Near (Fips.poly f) w := fun j => by
  by_cases hj : j < 256
  · simp [Fips.poly, hj, h j hj]
  · simp [Fips.poly, Dsa.Poly.at, hj]

theorem mul_congr {a b : Int} (z : Int) (h : a % 8380417 = b % 8380417) : z * a % 8380417 = z * b % 8380417 := by
  rw [Int.mul_emod, h, ← Int.mul_emod]

theorem forward_eq {a w} (h : Near a w) {len : Nat} (hl : len ∈ lens) :
    (Fips.poly fun j => let z := Fips.zeta (128 / len + j / (2 * len))
      if j % (2 * len) < len then a[j]! + z * a[j + len]! else a[j - len]! - z * a[j]!) = (forward w len).toArray :=
  poly_arr fun j hj => by
    have : 128 / len + j / (2 * len) < 256 := by
      simp only [lens, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    simp only [forward, at_poly _ hj, zeta_eq _ this, q_eq]
    generalize zeta _ = z
    have := h j; have := h (j - len); have := mul_congr z (h j); have := mul_congr z (h (j + len))
    split <;> omega

theorem backward_eq {a w} (h : Near a w) {len : Nat} (hl : len ∈ lens) :
    (Fips.poly fun j => let z := -Fips.zeta (256 / len - 1 - j / (2 * len))
      if j % (2 * len) < len then a[j]! + a[j + len]! else z * (a[j - len]! - a[j]!)) = (backward w len).toArray :=
  poly_arr fun j hj => by
    have : 256 / len - 1 - j / (2 * len) < 256 := by
      have := Nat.div_le_self 256 len; generalize j / (2 * len) = a; omega
    simp only [backward, at_poly _ hj, zeta_eq _ this, q_eq]
    have := h j; have := h (j - len); have := h (j + len)
    split
    · omega
    · exact mul_congr _ (by omega)

theorem ntt_eq {a w} (h : Near a w) : Fips.ntt a = (Dsa.ntt w).toArray := by
  simp (disch := decide) only [ntt_layers, lens, Fips.ntt_eq, OnLists.ntt, List.foldl_cons, List.foldl_nil, forward_eq h, forward_eq (near_arr _)]

theorem nttInv_eq {a w} (h : Near a w) : Fips.nttInv a = (Dsa.nttInv w).toArray := by
  simp (disch := decide) only [nttInv_layers, Fips.nttInv, List.foldl_cons, List.foldl_nil, backward_eq h, backward_eq (near_arr _)]
  exact poly_arr fun j hj => by rw [at_map _ _ hj, get_arr]; rfl

/-! Vectors -/

theorem get_tab {α : Type} [Inhabited α] (f : Nat → α) {n i : Nat} (h : i < n) : ((List.range n).map f)[i]! = f i := by simp [h]

theorem tab_congr {α : Type} {f g : Nat → α} {n : Nat} (h : ∀ i < n, f i = g i) : (List.range n).map f = (List.range n).map g :=
  List.map_congr_left fun i hi => h i (List.mem_range.1 hi)

theorem each_range (g : Int → Int) (n : Nat) (u : Nat → Dsa.Poly) :
    Dsa.each g ((List.range n).map u) = (List.range n).map fun i => (u i).map g := by simp [Dsa.each]

theorem each2_range (g : Int → Int → Int) (n : Nat) (u v : Nat → Dsa.Poly) :
    Dsa.each2 g ((List.range n).map u) ((List.range n).map v) = (List.range n).map fun i => .map2 g (u i) (v i) := by
  simp [Dsa.each2, List.zipWith_map]

theorem modPM_eq (x : Int) (a : Nat) : Dsa.modPM x a = Rounding.modpm x a := by
  unfold Dsa.modPM Rounding.modpm; split <;> split <;> omega

theorem normGe_range (n b : Nat) (f : Nat → Dsa.Poly) :
    Dsa.normGe ((List.range n).map f) b = true ↔ ∃ i < n, ∃ j < 256, b ≤ Rounding.norm ((f i).at j) := by
  simp [Dsa.normGe, toList_eq, modPM_eq, q_eq, Rounding.norm_eq]

/-- Row r of Â ∘ û. -/
def dot (A : List (List Nat)) (u : Nat → Dsa.Poly) (r : Nat) : Dsa.Poly := (List.range P.l).foldl (init := 0) fun w s =>
  Dsa.addNTT w (Dsa.multiplyNTT (Dsa.poly fun j => (A[P.l * r + s]![j]! : Nat)) (u s))

theorem matrix_eq (A : List (List Nat)) (u : Nat → Dsa.Poly) :
    Dsa.matrixVectorNTT (matrix A) ((List.range P.l).map u) = (List.range P.k).map (dot A u) := by
  simp only [Dsa.matrixVectorNTT, matrix, List.map_map]
  exact tab_congr fun r _ => by simp only [Function.comp, List.zip_map', List.foldl_map, dot]

theorem sum_eq {e u : Nat → Dsa.Poly} {f : Nat → Int} {j : Nat} (hj : j < 256) : ∀ n, (∀ s < n, f s = (e s).at j * (u s).at j) →
    Sig.sumTo n f % 8380417 = ((List.range n).foldl (init := (0 : Dsa.Poly)) fun w s => Dsa.addNTT w (Dsa.multiplyNTT (e s) (u s))).at j
  | 0, _ => (at_zero j).symm
  | n + 1, h => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Dsa.addNTT, Dsa.multiplyNTT, at_map2 _ _ _ hj,
      at_map2 _ _ _ hj, ← h n (by omega), q_eq]
    have := sum_eq hj n fun s hs => h s (by omega)
    rw [Dsa.addNTT, Dsa.multiplyNTT, q_eq] at this
    rw [← this, Sig.sumTo]; omega

theorem dot_at (A : List (List Nat)) (u : Nat → Dsa.Poly) (r : Nat) {j : Nat} (hj : j < 256) :
    Sig.sumTo P.l (fun s => (A[P.l * r + s]![j]! : Int) * ((List.range P.l).map fun s => (u s).toArray)[s]![j]!) % 8380417 = (dot A u r).at j :=
  sum_eq hj _ fun s hs => by rw [get_tab _ hs, get_arr, at_poly _ hj]

attribute [local irreducible] Fips.nttInv Dsa.ntt Dsa.nttInv Fips.poly Dsa.poly Sig.sumTo dot

theorem times_eq (A : List (List Nat)) {a : Nat → Array Int} {u : Nat → Dsa.Poly} (h : ∀ s < P.l, Near (a s) (u s)) :
    Fips.times A ((List.range P.l).map a) = (List.range P.k).map fun r => (Dsa.nttInv (dot A (fun s => Dsa.ntt (u s)) r)).toArray := by
  have e : ((List.range P.l).map a).map Fips.ntt = (List.range P.l).map fun s => (Dsa.ntt (u s)).toArray := by
    simp only [List.map_map, Function.comp_def]; exact tab_congr fun s hs => ntt_eq (h s hs)
  rw [Fips.times_set, e]
  refine tab_congr (n := P.k) fun r _ => nttInv_eq (near_poly fun j hj => ?_)
  rw [← dot_at A _ r hj, Int.emod_emod]; rfl

/-- NTT⁻¹(ĉ ∘ v̂) -/
def product (c v : Dsa.Poly) : Dsa.Poly := Dsa.nttInv (Dsa.multiplyNTT (Dsa.ntt c) (Dsa.ntt v))

theorem scale_eq (c : Dsa.Poly) (v : Nat → Dsa.Poly) (n : Nat) :
    Fips.scale (Dsa.ntt c).toArray ((List.range n).map fun i => (Dsa.ntt (v i)).toArray) =
      (List.range n).map fun i => (product c (v i)).toArray := by
  rw [Fips.scale_eq, List.map_map]
  refine tab_congr fun i _ => nttInv_eq (near_poly fun j hj => ?_)
  rw [Dsa.multiplyNTT, at_map2 _ _ _ hj, get_arr, get_arr, q_eq, Int.emod_emod]

/-! Rounding -/

theorem power2Round_eq (r : Int) : Dsa.power2Round r = Rounding.power2Round r := by
  simp only [Dsa.power2Round, modPM_eq, Rounding.power2Round_eq]; rfl
theorem decompose_eq (γ : Nat) (r : Int) : Dsa.decompose γ r = Rounding.decompose γ r := by
  simp only [Dsa.decompose, modPM_eq, Int.natCast_mul]; rfl
theorem valid : Rounding.ValidGamma2 P.γ2 := by unfold Rounding.ValidGamma2; decide
theorem highBits_eq (r : Int) : Dsa.highBits P.γ2 r = Rounding.highBits P.γ2 r :=
  (congrArg Prod.fst (decompose_eq _ r)).trans (Rounding.highBits_eq valid.cases r).symm
theorem lowBits_eq (r : Int) : Dsa.lowBits P.γ2 r = Rounding.lowBits P.γ2 r :=
  (congrArg Prod.snd (decompose_eq _ r)).trans (Rounding.lowBits_eq valid.cases r).symm
theorem makeHint_eq (z r : Int) : Dsa.makeHint P.γ2 z r = if Rounding.makeHint P.γ2 z r then 1 else 0 := by
  simp [Dsa.makeHint, Rounding.makeHint_eq, highBits_eq]
theorem high_lt (r : Int) : Rounding.highBits P.γ2 r < (8380417 - 1) / (2 * P.γ2) := (Rounding.decompose_spec valid r).2.2.2.2
theorem norm_low (r : Int) : Rounding.norm (Rounding.lowBits P.γ2 r) = (Rounding.lowBits P.γ2 r).natAbs := by
  have := Rounding.decompose_spec valid r
  exact Sig.Polys.norm_centred _ (by have := valid.cases; omega)

end Bridge
