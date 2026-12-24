import Selection.Proof.Seeds.Weighted
/-! Clashes of hidden calls with a given list of calls. -/
namespace Selection.Seeds.Core
open Faest Selection.Ratio
open Faest.Prog hiding pure bind
variable {lam s m : Nat} {labT : Labels lam s 2} {labΛ : Labels lam s m}

noncomputable def hit (q : Call lam lam) (H : List (Call lam lam)) : Rat := lsum H fun h => ind (h.clash q = true)

def labs (labT : Labels lam s 2) (labΛ : Labels lam s m) (salt : BitVec s) (t : Paths) : List (BitVec lam) :=
  (nodeLabels labT labΛ salt t).flatten

theorem toList_two (v : Blocks lam 2) : v.toList = [v[0], v[1]] := by
  apply List.ext_getElem (by simp)
  intro i h _
  match i with
  | 0 => simp
  | 1 => simp
  | _ + 2 => simp at h; omega

theorem labs_node (salt v l r) : (labs labT labΛ salt (.node v l r)).Perm
    ((labT salt v)[0] :: (labT salt v)[1] :: (labs labT labΛ salt l ++ labs labT labΛ salt r)) := by
  rw [List.perm_iff_count]; intro x
  simp only [labs, nodeLabels, labelsOf, Paths.inner, Paths.leaves, List.map_cons, List.map_append, List.flatten_append,
    List.flatten_cons, toList_two (labT salt v), List.count_append, List.count_cons, List.count_nil]
  omega

theorem labs_free (salt l r) : (labs labT labΛ salt (.free l r)).Perm
    (labs labT labΛ salt l ++ labs labT labΛ salt r) := by
  rw [List.perm_iff_count]; intro x
  simp only [labs, nodeLabels, labelsOf, Paths.inner, Paths.leaves, List.map_append, List.flatten_append,
    List.count_append]
  omega

theorem length_labs (salt) (t : Paths) : (labs labT labΛ salt t).length = t.inner.length * 2 + t.leaves.length * m := by
  have (n) (lab : Labels lam s n) (l : List Nat) : (labelsOf lab salt l).flatten.length = l.length * n := by
    induction l with
    | nil => simp [labelsOf]
    | cons v l ih => simp only [labelsOf, List.map_cons, List.flatten_cons, List.length_append, Vector.length_toList,
        List.length_cons] at ih ⊢; rw [ih, Nat.succ_mul]; omega
  simp only [labs, nodeLabels, List.flatten_append, List.length_append, this]

theorem count_cons' (x y : BitVec lam) (l) : ((y :: l).count x : Rat) = ind (y = x) + l.count x := by
  by_cases h : y = x
  · simp [h, ind_true]; grind
  · simp [h, ind_false]

theorem clash_le (k x y) (q : Call lam lam) :
    ind ((⟨k, x, y⟩ : Call lam lam).clash q = true) ≤ ind (k = q.key) * (ind (x = q.inp) + ind (y = q.out)) := by
  rw [ind_congr clash_iff, ind_and]
  exact Rat.mul_le_mul_of_nonneg_left (ind_or_le ..) (ind_nonneg _)

theorem hit_zip (q : Call lam lam) (k) (xs ys : List (BitVec lam)) :
    hit q (List.zipWith (fun x y => ⟨k, x, y⟩) xs ys) ≤ ind (k = q.key) * (xs.count q.inp + ys.count q.out) := by
  have h0 := ind_nonneg (k = q.key)
  have nn (xs ys : List (BitVec lam)) : 0 ≤ ind (k = q.key) * ((xs.count q.inp : Rat) + ys.count q.out) :=
    Rat.mul_nonneg h0 (Rat.add_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
  induction xs generalizing ys with
  | nil => exact nn ..
  | cons x xs ih =>
    cases ys with
    | nil => exact nn ..
    | cons y ys =>
      have := ih ys
      have := clash_le k x y q
      simp only [hit, List.zipWith_cons_cons, lsum_cons, count_cons'] at *
      grind

theorem top_eq (F : Filled lam m) (y) :
    F.top.expect (fun a => ind (a = y)) ≤ F.shownRoot.count y + 1 / 2 ^ lam := by
  have := inv_two_pow_nonneg lam
  cases F with
  | opened v z => simp only [Filled.top, expect_pure, Filled.shownRoot, count_cons']; simp; grind
  | _ => exact le_of_eq' (by simpa [Filled.shownRoot, Filled.top, mass_eq] using mass_bits lam y)

theorem hit_tree (q : Call lam lam) (salt) (F : Filled lam m) :
    F.top.expect (fun a => (F.calls labT labΛ salt a).expect (hit q)) ≤ 1 / 2 ^ lam *
      ((labs labT labΛ salt F.paths).count q.inp + F.outs.count q.out +
        1 / 2 ^ lam * (labs labT labΛ salt F.paths).length) := by
  have h0 := inv_two_pow_nonneg lam
  have hk : (bits lam : P0 _).expect (fun k => ind (k = q.key)) = 1 / 2 ^ lam := mass_bits lam q.key
  generalize (1 : Rat) / 2 ^ lam = ε at *
  have happ (H H') : hit q (H ++ H') = hit q H + hit q H' := lsum_append ..
  induction F with
  | opened v z => simp [Filled.top, Filled.calls, hit, labs, nodeLabels, labelsOf, Filled.paths, Paths.inner,
      Paths.leaves, Filled.outs]
  | leaf v o =>
    refine Rat.le_trans (expect_mono _ fun k => hit_zip q k _ _) ?_
    rw [top_leaf, expect_mul_right, hk]
    refine Rat.mul_le_mul_of_nonneg_left ?_ h0
    have : 0 ≤ ε * ((labs labT labΛ salt (Filled.leaf v o).paths).length : Rat) := Rat.mul_nonneg h0 Rat.natCast_nonneg
    have e : labs labT labΛ salt (Filled.leaf v o).paths = (labΛ salt v).toList := by
      simp [labs, nodeLabels, labelsOf, Filled.paths, Paths.inner, Paths.leaves]
    rw [e] at this ⊢
    simp only [Filled.outs]; grind
  | node v l r il ir =>
    have hl := top_eq l q.out
    have hr := top_eq r q.out
    rw [show (1 : Rat) / 2 ^ lam = ε from (mass_bits lam q.key).symm.trans hk] at hl hr
    have e : (Filled.node v l r).top.expect (fun a => ((Filled.node v l r).calls labT labΛ salt a).expect (hit q)) ≤
        (bits lam).expect fun k => l.top.expect fun a => r.top.expect fun b =>
          (l.calls labT labΛ salt a).expect fun Hl => (r.calls labT labΛ salt b).expect fun Hr =>
            ind (k = q.key) * (ind ((labT salt v)[0] = q.inp) + ind ((labT salt v)[1] = q.inp)) +
              ind (k = q.key) * ind (a = q.out) + ind (k = q.key) * ind (b = q.out) + hit q Hl + hit q Hr := by
      simp only [top_node, Filled.calls, expect_bind, expect_pure]
      refine expect_mono _ fun k => expect_mono _ fun a => expect_mono _ fun b => expect_mono _ fun Hl =>
        expect_mono _ fun Hr => ?_
      have h1 := clash_le k (labT salt v)[0] a q
      have h2 := clash_le k (labT salt v)[1] b q
      have := happ Hl Hr
      simp only [hit, lsum_cons] at *
      grind
    refine Rat.le_trans e ?_
    simp only [expect_add, expect_const, expect_mul_left, expect_mul_right, hk]
    have p := labs_node (labT := labT) (labΛ := labΛ) salt v l.paths r.paths
    simp only [Filled.paths, Filled.outs, p.count_eq, p.length_eq, count_cons', List.count_append, List.length_cons,
      List.length_append, Rat.natCast_add]
    have := Rat.mul_le_mul_of_nonneg_left hl h0
    have := Rat.mul_le_mul_of_nonneg_left hr h0
    push_cast
    grind
  | free l r il ir =>
    have p := labs_free (labT := labT) (labΛ := labΛ) salt l.paths r.paths
    simp only [top_free, Filled.calls, expect_bind, expect_pure, happ, expect_add, expect_const,
      Filled.paths, Filled.outs, p.count_eq, p.length_eq, List.count_append, List.length_append, Rat.natCast_add]
    grind

theorem hit_all (q : Call lam lam) (vs : List (Session lam s m)) :
    (hiddenAll labT labΛ vs).expect (hit q) ≤ 1 / 2 ^ lam *
      ((allLabels labT labΛ vs).count q.inp + (allOuts vs).count q.out +
        1 / 2 ^ lam * (allLabels labT labΛ vs).length) := by
  have happ (H H') : hit q (H ++ H') = hit q H + hit q H' := lsum_append ..
  induction vs with
  | nil => simp [hiddenAll, mapList, hit, allLabels, allOuts]
  | cons v vs ih =>
    have := hit_tree (labT := labT) (labΛ := labΛ) q v.1 v.2
    simp only [expect_hiddenAll_cons, happ, expect_add, expect_const, allLabels, allOuts, List.flatMap_cons,
      List.count_append, List.length_append, Rat.natCast_add, labs] at *
    grind

def Crowded (labT : Labels lam s 2) (labΛ : Labels lam s m) (ν₀ ν : Nat) (vs : List (Session lam s m)) : Prop :=
  ∃ x, ν₀ * ν < (allLabels labT labΛ vs).count x ∨ ν < (allOuts vs).count x

theorem clash_all {ν₀ ν : Nat} {M : Rat} (vs : List (Session lam s m)) (hM : (allLabels labT labΛ vs).length ≤ M)
    (Q : List (Call lam lam)) :
    (hiddenAll labT labΛ vs).expect (fun H => ind (clashes H Q = true)) ≤
      (hiddenAll labT labΛ vs).expect (fun H => ind (clashes H [] = true)) + ind (Crowded labT labΛ ν₀ ν vs) +
        (((ν₀ + 1) * ν : Nat) + M / 2 ^ lam) / 2 ^ lam * Q.eraseDups.length := by
  have h0 := inv_two_pow_nonneg lam
  have hc : (((ν₀ + 1) * ν : Nat) + M / 2 ^ lam) / 2 ^ lam =
      1 / 2 ^ lam * (((ν₀ * ν : Nat) : Rat) + ν + 1 / 2 ^ lam * M) := by
    rw [Nat.add_mul, Nat.one_mul, Rat.natCast_add]; simp only [Rat.div_def]; grind
  have hM0 : 0 ≤ M := Rat.le_trans Rat.natCast_nonneg hM
  have hp : 0 ≤ (hiddenAll labT labΛ vs).expect (fun H => ind (clashes H [] = true)) :=
    expect_nonneg _ fun _ => ind_nonneg _
  rw [hc]
  by_cases hb : Crowded labT labΛ ν₀ ν vs
  · have : (hiddenAll labT labΛ vs).expect (fun H => ind (clashes H Q = true)) ≤ 1 := expect_le _ fun _ => ind_le_one _
    have : 0 ≤ 1 / 2 ^ lam * (((ν₀ * ν : Nat) : Rat) + ν + 1 / 2 ^ lam * M) * Q.eraseDups.length :=
      Rat.mul_nonneg (Rat.mul_nonneg h0 (Rat.add_nonneg (Rat.add_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
        (Rat.mul_nonneg h0 hM0))) Rat.natCast_nonneg
    rw [ind_true hb]; grind
  · rw [ind_false hb, Rat.add_zero, Rat.mul_comm _ (Q.eraseDups.length : Rat)]
    have h1 (q : Call lam lam) : (hiddenAll labT labΛ vs).expect (hit q) ≤
        1 / 2 ^ lam * (((ν₀ * ν : Nat) : Rat) + ν + 1 / 2 ^ lam * M) := by
      refine Rat.le_trans (hit_all q vs) (Rat.mul_le_mul_of_nonneg_left ?_ h0)
      have a : ((allLabels labT labΛ vs).count q.inp : Rat) ≤ (ν₀ * ν : Nat) :=
        Rat.natCast_le_natCast.2 (Nat.le_of_not_lt fun h => hb ⟨_, .inl h⟩)
      have b : ((allOuts vs).count q.out : Rat) ≤ ν :=
        Rat.natCast_le_natCast.2 (Nat.le_of_not_lt fun h => hb ⟨_, .inr h⟩)
      have := Rat.mul_le_mul_of_nonneg_left hM h0
      grind
    refine Rat.le_trans ?_ (Rat.add_le_add_left.2 (lsum_le_length_mul fun q (_ : q ∈ Q.eraseDups) => h1 q))
    rw [← expect_lsum, ← expect_add]
    refine expect_mono _ fun H => ?_
    have hq : ind (Meets H Q) ≤ lsum Q.eraseDups fun q => hit q H := by
      refine Rat.le_trans (ind_mono fun ⟨c, hc, q, hq, h⟩ => ⟨q, List.mem_eraseDups.2 hq, c, hc, h⟩)
        (Rat.le_trans (ind_exists_le Q.eraseDups fun q => ∃ c ∈ H, c.clash q = true)
          (lsum_mono fun q _ => ind_exists_le ..))
    rw [ind_congr clashes_iff, ind_congr clashes_nil_iff]
    exact Rat.le_trans (ind_or_le ..) (Rat.add_le_add_left.2 hq)

end Selection.Seeds.Core
