import Aggregate.Circuit.Proof.Fidelity.GadgetSel
import Aggregate.Circuit.Statement.Fidelity.Elements
/-! # Claims of the circuit's gadgets read in an extension field

The gadgets of the outer circuit are specified with coefficients in a field `R`, while the verifier's checks speak of
a field `E`. This module fixes an algebra map `φ` from `R` to `E` over `K` and restates each gadget's claim through
`val`, the value of a linear form in `E`, and `vals`, the values of a list of forms. It covers lists of forms, loops,
the primitive rows, inverses and square roots, products, equality tables, folds, twisted sums and points. The outer
circuit uses these gadgets to run the inner verifier and the fold of claims, as sections 5 and 8 of specs/aggregate-proof-system.md describe. -/

open Finset hiding val

namespace Aggregate.Iop.Fidelity

open Aggregate.Iop.Fidelity.Walk (val pv)

variable {K R E : Type} [Field K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  (φ : R →ₐ[K] E) (σ : ℕ → K)

/-- `vals φ σ l i` is the value in `E` of entry `i` of the list of linear forms `l`, under the assignment `σ` and the map
`φ`. An index past the end of `l` has the value zero. -/
def vals (l : List (Lc R)) (i : ℕ) : E := val φ σ (l.getD i [])

/-- The list `t` of forms has exactly `n` entries. For each `i < n`, entry `i` has the value `f i` in `E` under `φ` and
`σ`. -/
def TabV (t : List (Lc R)) (n : ℕ) (f : ℕ → E) : Prop := t.length = n ∧ ∀ i < n, vals φ σ t i = f i

variable {X : Model K R} {σ}

namespace V

include φ in
theorem two (X : Model K R) : (2 : E) = 0 := by
  have := congrArg φ X.two
  rwa [map_ofNat, map_zero] at this

include φ in
theorem charP (X : Model K R) : CharP E 2 :=
  (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 (by exact_mod_cast two φ X)

theorem inj : Function.Injective φ := φ.toRingHom.injective

theorem map_evs (l : List (Lc R)) (i : ℕ) : φ (evs σ l i) = vals φ σ l i := rfl

theorem map_ev (a : Lc R) : φ (ev σ a) = val φ σ a := rfl

theorem map_eqv (n : ℕ) (p : ℕ → R) (j : ℕ) : φ (eqv n p j) = eqv n (fun k => φ (p k)) j := by
  unfold eqv
  rw [map_prod]
  exact prod_congr rfl fun b _ => by split_ifs <;> simp

theorem map_eqv_evs (n : ℕ) (l : List (Lc R)) (j : ℕ) :
    φ (eqv n (evs σ l) j) = eqv n (vals φ σ l) j := map_eqv φ n _ j

@[simp] theorem val_nil : val φ σ ([] : Lc R) = 0 := by simp [val]

@[simp] theorem val_add (a b : Lc R) : val φ σ (add X.O a b) = val φ σ a + val φ σ b := by
  simp [val, ev_add]

@[simp] theorem val_scale (a : Lc R) (e : R) : val φ σ (scale X.O a e) = val φ σ a * φ e := by
  simp [val, ev_scale]

theorem val_scale_ck (a : Lc R) (k : ℕ) :
    val φ σ (scale X.O a (X.O.ck k)) = val φ σ a * algebraMap K E (X.wd k) := by
  rw [val_scale, X.ck, φ.commutes]

@[simp] theorem val_sum (xs : List (Lc R)) : val φ σ (sum X.O xs) = (xs.map (val φ σ)).sum := by
  rw [val, ev_sum, map_list_sum, List.map_map]; rfl

theorem val_const (h : σ (stmt 0) = 1) (k : ℕ) :
    val φ σ (const X.O k) = algebraMap K E (X.wd k) := by rw [val, ev_const h, φ.commutes]

theorem val_one (h : σ (stmt 0) = 1) : val φ σ (one X.O) = 1 := by rw [val, ev_one h, map_one]

theorem val_compl (h : σ (stmt 0) = 1) (a : Lc R) : val φ σ (compl X.O a) = 1 + val φ σ a := by
  rw [val, ev_compl h, map_add, map_one]; rfl

theorem val_eq1 (h : σ (stmt 0) = 1) (a b : Lc R) :
    val φ σ (eq1 X.O a b) = 1 + val φ σ a + val φ σ b := by
  rw [val, ev_eq1 h, map_add, map_add, map_one]; simp only [map_ev]; ring

theorem val_lincombK (xs : List (Lc R)) (ks : List ℕ) : val φ σ (lincombK X.O xs ks) =
    (List.zipWith (fun x k => val φ σ x * algebraMap K E (X.wd k)) xs ks).sum := by
  rw [val, ev_lincombK, comb, map_list_sum, List.map_zipWith]
  simp only [map_mul, φ.commutes, map_ev]

theorem val_of_ev {a : Lc R} {k : K} (h : ev σ a = algebraMap K R k) :
    val φ σ a = algebraMap K E k := by rw [val, h, φ.commutes]

theorem val_holds {a : Lc R} {n : ℕ} (h : Holds X σ a n) : val φ σ a = algebraMap K E (X.wd n) :=
  val_of_ev φ h.2

@[simp] theorem val_getD (l : List (Lc R)) (i : ℕ) : val φ σ (l.getD i []) = vals φ σ l i := rfl

@[simp] theorem val_getD' (l : List (Lc R)) (i : ℕ) : val φ σ (l[i]?.getD []) = vals φ σ l i := by
  rw [vals, List.getD_eq_getElem?_getD]

@[simp] theorem vals_nil (i : ℕ) : vals φ σ ([] : List (Lc R)) i = 0 := by
  rw [vals, List.getD_nil, val_nil]

@[simp] theorem vals_cons_zero (a : Lc R) (l : List (Lc R)) : vals φ σ (a :: l) 0 = val φ σ a := rfl

@[simp] theorem vals_cons_succ (a : Lc R) (l : List (Lc R)) (i : ℕ) :
    vals φ σ (a :: l) (i + 1) = vals φ σ l i := rfl

theorem vals_past {l : List (Lc R)} {i : ℕ} (h : l.length ≤ i) : vals φ σ l i = 0 := by
  rw [vals, List.getD_eq_default _ _ h, val_nil]

theorem vals_getElem {l : List (Lc R)} {i : ℕ} (h : i < l.length) : vals φ σ l i = val φ σ l[i] := by
  rw [vals, List.getD_eq_getElem _ _ h]

theorem vals_append (a b : List (Lc R)) (i : ℕ) :
    vals φ σ (a ++ b) i = if i < a.length then vals φ σ a i else vals φ σ b (i - a.length) := by
  split_ifs with h
  · rw [vals, List.getD_append _ _ _ _ h]; rfl
  · rw [vals, List.getD_append_right _ _ _ _ (not_lt.1 h)]; rfl

theorem vals_take (l : List (Lc R)) (n i : ℕ) :
    vals φ σ (l.take n) i = if i < n then vals φ σ l i else 0 := by
  rw [← val_getD', List.getElem?_take]
  split_ifs <;> simp

@[simp] theorem vals_drop (l : List (Lc R)) (n i : ℕ) : vals φ σ (l.drop n) i = vals φ σ l (n + i) := by
  rw [← val_getD', List.getElem?_drop, val_getD']

theorem vals_drop' (l : List (Lc R)) (n : ℕ) : vals φ σ (l.drop n) = drop n (vals φ σ l) :=
  funext (vals_drop φ l n)

theorem vals_map {ι : Type} (f : ι → Lc R) (l : List ι) (i : ℕ) (h : i < l.length) :
    vals φ σ (l.map f) i = val φ σ (f l[i]) := by
  rw [vals_getElem φ (by simpa using h), List.getElem_map]

theorem vals_map_range (f : ℕ → Lc R) (n i : ℕ) :
    vals φ σ ((List.range n).map f) i = if i < n then val φ σ (f i) else 0 := by
  split_ifs with h
  · rw [vals_map φ f _ i (by simpa using h), List.getElem_range]
  · exact vals_past φ (by simpa using h)

theorem vals_map_val (f : Lc R → Lc R) (g : E → E) (hf : ∀ a, val φ σ (f a) = g (val φ σ a))
    (l : List (Lc R)) (i : ℕ) (h : i < l.length) : vals φ σ (l.map f) i = g (vals φ σ l i) := by
  rw [vals_map φ f l i h, hf, vals_getElem φ h]

theorem vals_zipWith (f : Lc R → Lc R → Lc R) (a b : List (Lc R)) (i : ℕ) (ha : i < a.length)
    (hb : i < b.length) : vals φ σ (List.zipWith f a b) i = val φ σ (f a[i] b[i]) := by
  rw [vals_getElem φ (by simp [ha, hb]), List.getElem_zipWith]

theorem vals_reverse (l : List (Lc R)) (i : ℕ) (h : i < l.length) :
    vals φ σ l.reverse i = vals φ σ l (l.length - 1 - i) := by
  rw [vals_getElem φ (by simpa using h), List.getElem_reverse, vals_getElem φ (by omega)]

theorem vals_replicate (n : ℕ) (a : Lc R) (i : ℕ) :
    vals φ σ (List.replicate n a) i = if i < n then val φ σ a else 0 := by
  rw [← val_getD', List.getElem?_replicate]
  split_ifs <;> simp

@[simp] theorem vals_replicate_nil (n i : ℕ) : vals φ σ (List.replicate n ([] : Lc R)) i = 0 := by
  rw [vals_replicate]; simp

theorem sum_vals (l : List (Lc R)) :
    (l.map (val φ σ)).sum = ∑ i ∈ range l.length, vals φ σ l i := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, sum_range_succ', add_comm]; rfl

theorem prod_vals (l : List (Lc R)) :
    (l.map (val φ σ)).prod = ∏ i ∈ range l.length, vals φ σ l i := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.prod_cons, ih, List.length_cons, prod_range_succ', mul_comm]; rfl

theorem tab {t : List (Lc R)} {n : ℕ} {f : ℕ → R} (h : Tab σ t n f) : TabV φ σ t n fun i => φ (f i) :=
  ⟨h.1, fun i hi => congrArg φ (h.2 i hi)⟩

theorem spells {b : List (Lc R)} {e n : ℕ} (h : Spells σ b e n) :
    TabV φ σ b e fun i => if n.testBit i then 1 else 0 :=
  ⟨h.1, fun i hi => (congrArg φ (h.2 i hi)).trans (by dsimp only; split_ifs <;> simp)⟩

end V

variable {φ} in
theorem TabV.congr {t : List (Lc R)} {n : ℕ} {f g : ℕ → E} (h : TabV φ σ t n f)
    (e : ∀ i < n, f i = g i) : TabV φ σ t n g := ⟨h.1, fun i hi => (h.2 i hi).trans (e i hi)⟩

variable {φ} in
theorem TabV.at {t : List (Lc R)} {n : ℕ} {f : ℕ → E} (h : TabV φ σ t n f) (i : ℕ) :
    vals φ σ t i = if i < n then f i else 0 := by
  split_ifs with hi
  · exact h.2 i hi
  · exact V.vals_past φ (h.1 ▸ not_lt.1 hi)

namespace V

theorem forall₂_at {ι α : Type} {Φ : ι → α → Prop} {l : List ι} {r : List α}
    (h : List.Forall₂ Φ l r) : r.length = l.length ∧
      ∀ i (hl : i < l.length) (hr : i < r.length), Φ l[i] r[i] :=
  ⟨h.length_eq.symm, fun _ hl hr => (List.forall₂_iff_get.1 h).2 _ hl hr⟩

theorem forall₂_range {α : Type} {Φ : ℕ → α → Prop} {n : ℕ} {r : List α}
    (h : List.Forall₂ Φ (List.range n) r) : r.length = n ∧ ∀ i < n, ∀ d, Φ i (r.getD i d) := by
  obtain ⟨hl, hi⟩ := forall₂_at h
  rw [List.length_range] at hl
  refine ⟨hl, fun i hn d => ?_⟩
  have := hi i (by simpa using hn) (hl ▸ hn)
  rwa [List.getElem_range, ← List.getD_eq_getElem _ d] at this

theorem seqAt {ι α : Type} (f : ι → M R α) (Φ : ι → α → Prop) (l : List ι)
    (h : ∀ i ∈ l, Spec X σ (f i) (Φ i)) : Spec X σ (seq f l) fun r => r.length = l.length ∧
      ∀ i (hl : i < l.length) (hr : i < r.length), Φ l[i] r[i] :=
  (spec_seq f Φ l h).mono fun _ _ => forall₂_at

theorem eachAt {ι α : Type} (f : ι → M R α) (Φ : ι → α → Prop) (l : List ι)
    (h : ∀ i ∈ l, Spec X σ (f i) (Φ i)) : Spec X σ (each X.O l f) fun r => r.length = l.length ∧
      ∀ i (hl : i < l.length) (hr : i < r.length), Φ l[i] r[i] :=
  (spec_each f Φ l h).mono fun _ _ => forall₂_at

theorem seqRange {α : Type} (n : ℕ) (f : ℕ → M R α) (Φ : ℕ → α → Prop)
    (h : ∀ i < n, Spec X σ (f i) (Φ i)) :
    Spec X σ (seq f (List.range n)) fun r => r.length = n ∧ ∀ i < n, ∀ d, Φ i (r.getD i d) :=
  (spec_seq f Φ _ fun i hi => h i (List.mem_range.1 hi)).mono fun _ _ => forall₂_range

theorem eachRange {α : Type} (n : ℕ) (f : ℕ → M R α) (Φ : ℕ → α → Prop)
    (h : ∀ i < n, Spec X σ (f i) (Φ i)) :
    Spec X σ (each X.O (List.range n) f) fun r => r.length = n ∧ ∀ i < n, ∀ d, Φ i (r.getD i d) :=
  (spec_each f Φ _ fun i hi => h i (List.mem_range.1 hi)).mono fun _ _ => forall₂_range

theorem seqTab (n : ℕ) (f : ℕ → M R (Lc R)) (F : ℕ → E)
    (h : ∀ i < n, Spec X σ (f i) fun c => val φ σ c = F i) :
    Spec X σ (seq f (List.range n)) fun t => TabV φ σ t n F :=
  (seqRange n f _ h).mono fun _ _ h => ⟨h.1, fun i hi => h.2 i hi []⟩

theorem eachTab (n : ℕ) (f : ℕ → M R (Lc R)) (F : ℕ → E)
    (h : ∀ i < n, Spec X σ (f i) fun c => val φ σ c = F i) :
    Spec X σ (each X.O (List.range n) f) fun t => TabV φ σ t n F :=
  (eachRange n f _ h).mono fun _ _ h => ⟨h.1, fun i hi => h.2 i hi []⟩

theorem tab_of_at {ι : Type} {l : List ι} {r : List (Lc R)} {F : ι → E} (d : ι)
    (h : r.length = l.length ∧ ∀ i (hl : i < l.length) (hr : i < r.length), val φ σ r[i] = F l[i]) :
    TabV φ σ r l.length fun i => F (l.getD i d) :=
  ⟨h.1, fun i hi => by
    rw [vals_getElem φ (h.1 ▸ hi), h.2 i hi]; dsimp only; rw [List.getD_eq_getElem _ _ hi]⟩

theorem seqList {ι : Type} (d : ι) (l : List ι) (f : ι → M R (Lc R)) (F : ι → E)
    (h : ∀ x ∈ l, Spec X σ (f x) fun c => val φ σ c = F x) :
    Spec X σ (seq f l) fun t => TabV φ σ t l.length fun i => F (l.getD i d) :=
  (seqAt f _ l h).mono fun _ _ => tab_of_at φ d

theorem eachList {ι : Type} (d : ι) (l : List ι) (f : ι → M R (Lc R)) (F : ι → E)
    (h : ∀ x ∈ l, Spec X σ (f x) fun c => val φ σ c = F x) :
    Spec X σ (each X.O l f) fun t => TabV φ σ t l.length fun i => F (l.getD i d) :=
  (eachAt f _ l h).mono fun _ _ => tab_of_at φ d

theorem join (w : List (Lc R)) : Spec X σ (Fidelity.join X.O w) fun v => w.length ≤ 4 ∧
    (∀ a ∈ w, InK σ a) ∧ val φ σ v = ∑ p ∈ range 4, vals φ σ w p * φ (X.O.y p) :=
  (spec_join w).mono fun _ _ h => ⟨h.1, h.2.1, by
    rw [val, h.2.2, map_sum]; simp only [map_mul, map_evs]⟩

theorem assertZero (a : Lc R) : Spec X σ (Fidelity.assertZero a) fun _ => val φ σ a = 0 :=
  (spec_assertZero a).mono fun _ _ h => by rw [val, h, map_zero]

theorem assertEq (a b : Lc R) : Spec X σ (Fidelity.assertEq X.O a b) fun _ => val φ σ a = val φ σ b :=
  (spec_assertEq a b).mono fun _ _ h => congrArg φ h

theorem assertMul (a b c : Lc R) :
    Spec X σ (Fidelity.assertMul a b c) fun _ => val φ σ a * val φ σ b = val φ σ c :=
  (spec_assertMul a b c).mono fun _ _ h => by rw [val, val, ← map_mul, h]; rfl

theorem mul (a b : Lc R) : Spec X σ (Fidelity.mul X.O a b) fun c => val φ σ c = val φ σ a * val φ σ b :=
  (spec_mul a b).mono fun _ _ h => by rw [val, h, map_mul]; rfl

theorem sq (a : Lc R) : Spec X σ (Fidelity.sq X.O a) fun c => val φ σ c = val φ σ a ^ 2 :=
  (spec_sq a).mono fun _ _ h => by rw [val, h, map_pow]; rfl

theorem mulAdd (a b d : Lc R) :
    Spec X σ (Fidelity.mulAdd X.O a b d) fun c => val φ σ c = val φ σ a * val φ σ b + val φ σ d :=
  (spec_mulAdd a b d).mono fun _ _ h => by rw [val, h, map_add, map_mul]; rfl

theorem map_dot (n : ℕ) (a b : List (Lc R)) : φ (∑ i ∈ range n, evs σ a i * evs σ b i) =
    ∑ i ∈ range n, vals φ σ a i * vals φ σ b i := by
  rw [map_sum]; simp only [map_mul, map_evs]

theorem assertDot (a b : List (Lc R)) (c : Lc R) : Spec X σ (Fidelity.assertDot X.O a b c) fun _ =>
    a.length = b.length ∧ ∑ i ∈ range a.length, vals φ σ a i * vals φ σ b i = val φ σ c :=
  (spec_assertDot a b c).mono fun _ _ h => ⟨h.1, by rw [← map_dot, h.2]; rfl⟩

theorem assertGroup (a b : List (Lc R)) (c : Lc R) : Spec X σ (Fidelity.assertGroup X.O a b c) fun _ =>
    a.length = b.length ∧ ∑ i ∈ range a.length, vals φ σ a i * vals φ σ b i = val φ σ c :=
  (spec_assertGroup a b c).mono fun _ _ h => ⟨h.1, by rw [← map_dot, h.2]; rfl⟩

theorem dot (a b : List (Lc R)) : Spec X σ (Fidelity.dot X.O a b) fun c => a.length = b.length ∧
    val φ σ c = ∑ i ∈ range a.length, vals φ σ a i * vals φ σ b i :=
  (spec_dot a b).mono fun _ _ h => ⟨h.1, by rw [← map_dot, ← h.2]; rfl⟩

theorem fix (a : Lc R) : Spec X σ (Fidelity.fix X.O a) fun w => val φ σ w = val φ σ a :=
  (spec_fix a).mono fun _ _ h => congrArg φ h

theorem inv (a : Lc R) :
    Spec X σ (Fidelity.inv X.O a) fun i => val φ σ a ≠ 0 ∧ val φ σ i = (val φ σ a)⁻¹ :=
  (spec_inv a).mono fun _ _ h =>
    ⟨fun e => h.1 (inj φ (e.trans (map_zero φ).symm)), by rw [val, h.2, map_inv₀]; rfl⟩

theorem sqrtHint (v : Lc R) : Spec X σ (Fidelity.sqrtHint X.O v) fun r =>
    val φ σ r ^ 2 = val φ σ v ∧ ∀ x, x ^ 2 = val φ σ v → x = val φ σ r :=
  (spec_sqrtHint v).mono fun r _ h => by
    have e : val φ σ r ^ 2 = val φ σ v := by rw [val, ← map_pow, (h _).2 rfl]; rfl
    refine ⟨e, fun x hx => sub_eq_zero.1 (mul_self_eq_zero.1 ?_)⟩
    linear_combination hx - e + (val φ σ r ^ 2 - x * val φ σ r) * two φ X

theorem prod (xs : List (Lc R)) :
    Spec X σ (Fidelity.prod X.O xs) fun c => val φ σ c = ∏ i ∈ range xs.length, vals φ σ xs i :=
  (spec_prod xs).mono fun _ _ h => by
    rw [val, h, map_list_prod, List.map_map, ← prod_vals]; rfl

theorem prodList (xs : List (Lc R)) :
    Spec X σ (Fidelity.prod X.O xs) fun c => val φ σ c = (xs.map (val φ σ)).prod :=
  (prod φ xs).mono fun _ _ h => h.trans (prod_vals φ xs).symm

theorem eqEval (a b : List (Lc R)) : Spec X σ (Fidelity.eqEval X.O a b) fun c => a.length = b.length ∧
    val φ σ c = eqPt a.length (vals φ σ a) (vals φ σ b) :=
  (spec_eqEval a b).mono fun _ _ h => ⟨h.1, by
    rw [val, h.2, map_prod, eqPt]
    exact prod_congr rfl fun i _ => by simp only [map_add, map_one, map_evs]; ring⟩

theorem lerp (a b r : Lc R) : Spec X σ (Fidelity.lerp X.O a b r) fun c =>
    val φ σ c = val φ σ a + val φ σ r * (val φ σ a + val φ σ b) :=
  (spec_lerp a b r).mono fun _ _ h => by rw [val, h]; simp only [map_add, map_mul, map_ev]

theorem nextClaim (t c0 c2 r : Lc R) : Spec X σ (Fidelity.nextClaim X.O t c0 c2 r) fun c =>
    val φ σ c = val φ σ c0 + val φ σ r * (val φ σ t + val φ σ c2 + val φ σ r * val φ σ c2) :=
  (spec_nextClaim t c0 c2 r).mono fun _ _ h => by rw [val, h]; simp only [map_add, map_mul, map_ev]

theorem tab_eqv {t r : List (Lc R)} {n : ℕ} (h : Tab σ t n (eqv r.length (evs σ r))) :
    TabV φ σ t n (eqv r.length (vals φ σ r)) := (tab φ h).congr fun i _ => map_eqv_evs φ _ r i

theorem eqWires (r : List (Lc R)) : Spec X σ (Fidelity.eqWires X.O r) fun t =>
    TabV φ σ t (2 ^ r.length) (eqv r.length (vals φ σ r)) :=
  (spec_eqWires r).mono fun _ _ => tab_eqv φ

theorem eqTab (r : List (Lc R)) : Spec X σ (Fidelity.eqTab X.O r) fun t =>
    TabV φ σ t (2 ^ r.length) (eqv r.length (vals φ σ r)) :=
  (spec_eqTab r).mono fun _ _ => tab_eqv φ

theorem eqTabScaled (s : Option (Lc R)) (r : List (Lc R)) : Spec X σ (Fidelity.eqTabScaled X.O s r) fun t =>
    TabV φ σ t (2 ^ r.length) fun i => s.elim 1 (val φ σ) * eqv r.length (vals φ σ r) i :=
  (spec_eqTabScaled s r).mono fun _ _ h => (tab φ h).congr fun i _ => by
    rw [map_mul, map_eqv_evs]; cases s <;> simp [map_ev]

theorem eqFirst (r : List (Lc R)) (len : ℕ) : Spec X σ (Fidelity.eqFirst X.O r len) fun t =>
    len ≤ 2 ^ r.length ∧ TabV φ σ t len (eqv r.length (vals φ σ r)) :=
  (spec_eqFirst r len).mono fun _ _ h => ⟨h.1, tab_eqv φ h.2⟩

theorem eqAt (p : List (Lc R)) (x : ℕ) :
    Spec X σ (Fidelity.eqAt X.O p x) fun c => val φ σ c = eqv p.length (vals φ σ p) x :=
  (spec_eqAt p x).mono fun _ _ h => by rw [val, h, map_eqv_evs]

theorem eqTabs (p : List (Lc R)) : Spec X σ (Fidelity.eqTabs X.O p) fun ts =>
    ts.length = (p.length + 3) / 4 ∧ ∀ j < ts.length,
      TabV φ σ (ts.getD j []) (2 ^ min 4 (p.length - 4 * j))
        (eqv (min 4 (p.length - 4 * j)) fun k => vals φ σ p (4 * j + k)) :=
  (spec_eqTabs p).mono fun _ _ h => ⟨h.1, fun j hj =>
    (tab φ (h.2 j hj)).congr fun i _ => map_eqv φ _ _ i⟩

theorem tensor (f : List (Lc R × Lc R)) : Spec X σ (Fidelity.tensor X.O f) fun t =>
    TabV φ σ t (2 ^ f.length) fun x => ∏ k ∈ range f.length,
      val φ σ (if x.testBit k then (f.getD k ([], [])).2 else (f.getD k ([], [])).1) :=
  (spec_tensor f).mono fun _ _ h => (tab φ h).congr fun _ _ => map_prod φ _ _

theorem map_fold (tabs : List (List (Lc R))) (u : ℕ → R) (i : ℕ) :
    φ (tabs.foldl (fun u t i => ∑ j ∈ range t.length, evs σ t j * u (i * t.length + j)) u i) =
      tabs.foldl (fun u t i => ∑ j ∈ range t.length, vals φ σ t j * u (i * t.length + j))
        (fun k => φ (u k)) i := by
  induction tabs generalizing u with
  | nil => rfl
  | cons t ts ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    simp only [map_sum, map_mul, map_evs]

theorem fold16 (v : List (Lc R)) (tabs : List (List (Lc R))) (ht : ∀ t ∈ tabs, t ≠ []) :
    Spec X σ (Fidelity.fold16 X.O v tabs) fun c => val φ σ c = tabs.foldl
      (fun u t i => ∑ j ∈ range t.length, vals φ σ t j * u (i * t.length + j)) (vals φ σ v) 0 :=
  (spec_fold16 v tabs ht).mono fun _ _ h => by rw [val, h, map_fold]; rfl

theorem correlate (a s : List (Lc R)) : Spec X σ (Fidelity.correlate X.O a s) fun t =>
    TabV φ σ t 64 fun d => ∑ z ∈ range 64, eqv 6 (vals φ σ a) ((z + d) % 64) * vals φ σ s z :=
  (spec_correlate a s).mono fun _ _ h => (tab φ h).congr fun d _ => by
    rw [map_sum]; simp only [map_mul, map_eqv_evs, map_evs]

theorem map_twisted (step : ℕ) (g x : ℕ → R) :
    φ (twisted step g x) = twisted step (fun i => φ (g i)) fun i => φ (x i) := by
  unfold twisted
  beta_reduce
  generalize (List.range 63).reverse = l
  generalize x 63 = a
  induction l generalizing a with
  | nil => rfl
  | cons i l ih => rw [List.foldl_cons, List.foldl_cons, ih, map_add, map_mul, map_pow]

theorem horner (step : ℕ) (ch : List (Lc R)) (x : ℕ → Hx R) : Spec X σ (Fidelity.horner X.O step ch x) fun c =>
    val φ σ c = twisted step (vals φ σ ch) fun i => φ ((x i).val σ) :=
  (spec_horner step ch x).mono fun _ _ h => by rw [val, h, map_twisted]; rfl

theorem rsTarget (step : ℕ) (tab : ℕ → List ℕ) (ch s : List (Lc R)) :
    Spec X σ (Fidelity.rsTarget X.O step tab ch s) fun c => val φ σ c = twisted step (vals φ σ ch) fun i =>
      (List.zipWith (fun x k => val φ σ x * algebraMap K E (X.wd k)) s (tab i)).sum :=
  (spec_rsTarget step tab ch s).mono fun _ _ h => by
    rw [val, h, map_twisted]
    simp only [← ev_lincombK, map_ev, val_lincombK]; rfl

theorem vals_eq_pv (l : List (Lc R)) : vals φ σ l = pv φ σ (Tree.ofList l) := rfl

@[simp] theorem length_toList (n : ℕ) (p : Tree.Pt R) : (Tree.toList n p).length = n := by
  simp [Tree.toList]

theorem vals_toList {n k : ℕ} (p : Tree.Pt R) (h : k < n) : vals φ σ (Tree.toList n p) k = pv φ σ p k := by
  simp [vals, Tree.toList, pv, List.getD_eq_getElem?_getD, h]

theorem eqv_congr {n : ℕ} {p q : ℕ → E} (h : ∀ k < n, p k = q k) (j : ℕ) : eqv n p j = eqv n q j :=
  prod_congr rfl fun b hb => by rw [h b (mem_range.1 hb)]

theorem eqPt_congr {n : ℕ} {a a' b b' : ℕ → E} (h : ∀ k < n, a k = a' k) (h' : ∀ k < n, b k = b' k) :
    eqPt n a b = eqPt n a' b' :=
  prod_congr rfl fun k hk => by rw [h k (mem_range.1 hk), h' k (mem_range.1 hk)]

theorem eqAtP (n : ℕ) (p : Tree.Pt R) (x : ℕ) :
    Spec X σ (Fidelity.eqAt X.O (Tree.toList n p) x) fun c => val φ σ c = eqv n (pv φ σ p) x :=
  (eqAt φ _ x).mono fun _ _ h => by
    rw [h, length_toList]; exact eqv_congr (fun _ hk => vals_toList φ p hk) x

theorem eqEvalP (n : ℕ) (a b : Tree.Pt R) :
    Spec X σ (Fidelity.eqEval X.O (Tree.toList n a) (Tree.toList n b)) fun c =>
      val φ σ c = eqPt n (pv φ σ a) (pv φ σ b) :=
  (eqEval φ _ _).mono fun _ _ h => by
    rw [h.2, length_toList]
    exact eqPt_congr (fun _ hk => vals_toList φ a hk) fun _ hk => vals_toList φ b hk

theorem eqWiresP (n : ℕ) (p : Tree.Pt R) :
    Spec X σ (Fidelity.eqWires X.O (Tree.toList n p)) fun t => TabV φ σ t (2 ^ n) (eqv n (pv φ σ p)) :=
  (eqWires φ _).mono fun _ _ h => by
    rw [length_toList] at h
    exact ⟨h.1, fun i hi => (h.2 i hi).trans (eqv_congr (fun _ hk => vals_toList φ p hk) i)⟩

theorem prodP (n : ℕ) (p : Tree.Pt R) :
    Spec X σ (Fidelity.prod X.O (Tree.toList n p)) fun c => val φ σ c = ∏ k ∈ range n, pv φ σ p k :=
  (prod φ _).mono fun _ _ h => by
    rw [h, length_toList]; exact prod_congr rfl fun _ hk => vals_toList φ p (mem_range.1 hk)

end V

end Aggregate.Iop.Fidelity
