import Pingo.Seeds.Statement.Toss
import Pingo.Seeds.Statement.Lock
import Common.Tools.Mean

/-! # Shared values: the algebra and the counts -/
noncomputable section
namespace Pingo.Seeds.Proof
open Finset Function Classical Common Pingo Pingo.Seeds
open scoped Polynomial

variable {T f : ℕ} {F : Type} [Field F] (π : Places T F)

lemma phi_zero (U : Finset (Fin T)) : π.phi U 0 = 1 :=
  prod_eq_one fun u _ => by rw [sub_zero, div_self (π.ne u)]

lemma phi_mem {U : Finset (Fin T)} {j : Fin T} (h : j ∈ U) : π.phi U (π.x j) = 0 :=
  prod_eq_zero h (by rw [sub_self, zero_div])

lemma point_eq (p : Sets T f → F) (j : Fin T) : π.point p j = ∑ U, π.phi U.1 (π.x j) * p U := by
  rw [Places.point, sum_filter]
  refine sum_congr rfl fun U _ => ?_
  split_ifs with h
  · rw [phi_mem π h, zero_mul]
  · rfl

lemma eval_poly (p : Sets T f → F) (z : F) : (poly π p).eval z = ∑ U, π.phi U.1 z * p U := by
  simp only [poly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, Places.phi]
  refine sum_congr rfl fun U _ => ?_
  rw [mul_comm]
  congr 1
  exact prod_congr rfl fun u _ => by rw [div_eq_inv_mul]

lemma natDegree_poly (p : Sets T f → F) : (poly π p).natDegree ≤ f := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun U _ => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  refine (sum_le_card_nsmul _ _ 1 fun u _ => ?_).trans (by simp [U.2])
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans ?_)
  simp

lemma degree_poly (p : Sets T f → F) : (poly π p).degree ≤ f := Polynomial.degree_le_of_natDegree_le (natDegree_poly π p)

lemma eval_poly_zero (p : Sets T f → F) : (poly π p).eval 0 = value p := by
  simp only [eval_poly, phi_zero, one_mul, value]

lemma eval_poly_at (p : Sets T f → F) (j : Fin T) : (poly π p).eval (π.x j) = π.point p j := by
  rw [eval_poly, point_eq]

lemma shares_point (p : Sets T f → F) : π.Shares univ f (π.point p) (value p) :=
  ⟨poly π p, degree_poly π p, eval_poly_zero π p, fun j _ => eval_poly_at π p j⟩

theorem onePolynomial : OnePolynomial := fun _ _ _ _ π p =>
  ⟨degree_poly π p, eval_poly_zero π p, eval_poly_at π p, shares_point π p⟩

lemma point_congr {p p' : Sets T f → F} {j : Fin T} (h : ∀ U : Sets T f, j ∉ U.1 → p U = p' U) :
    π.point p j = π.point p' j := sum_congr rfl fun U hU => by rw [h U (mem_filter.1 hU).2]

lemma without_congr {R : Type} [Zero R] {p p' : Sets T f → R} {j : Fin T} (h : ∀ U : Sets T f, j ∉ U.1 → p U = p' U) :
    without j p = without j p' := by
  funext U
  unfold without
  split_ifs with c
  · rfl
  · exact h U c

theorem honestPoints : HonestPoints := fun _ _ _ _ π _ _ p h =>
  ⟨fun j hj => point_congr π (h j hj), poly π p, degree_poly π p, eval_poly_zero π p, fun j hj =>
    (eval_poly_at π p j).trans (point_congr π (h j (mem_compl.1 hj))).symm⟩

theorem knownTo : KnownTo := fun _ _ _ _ π _ _ => ⟨shares_point π _, fun _ h => without_congr h⟩

variable {π}
lemma shares_const (S : Finset (Fin T)) (d : ℕ) (a : F) : π.Shares S d (fun _ => a) a :=
  ⟨Polynomial.C a, Polynomial.degree_C_le.trans (by exact_mod_cast Nat.zero_le d), by simp, by simp⟩

lemma shares_add {S : Finset (Fin T)} {d : ℕ} {y y' : Fin T → F} {v v' : F} (h : π.Shares S d y v)
    (h' : π.Shares S d y' v') : π.Shares S d (fun j => y j + y' j) (v + v') := by
  obtain ⟨g, a, b, c⟩ := h
  obtain ⟨g', a', b', c'⟩ := h'
  exact ⟨g + g', (Polynomial.degree_add_le _ _).trans (max_le a a'), by simp [b, b'], fun j hj => by simp [c j hj, c' j hj]⟩

lemma shares_smul {S : Finset (Fin T)} {d : ℕ} {y : Fin T → F} {v : F} (c : F) (h : π.Shares S d y v) :
    π.Shares S d (fun j => c * y j) (c * v) := by
  obtain ⟨g, a, b, e⟩ := h
  exact ⟨c • g, (Polynomial.degree_smul_le _ _).trans a, by simp [b], fun j hj => by simp [e j hj]⟩

lemma shares_mul {S : Finset (Fin T)} {d d' : ℕ} {y y' : Fin T → F} {v v' : F} (h : π.Shares S d y v)
    (h' : π.Shares S d' y' v') : π.Shares S (d + d') (fun j => y j * y' j) (v * v') := by
  obtain ⟨g, a, b, c⟩ := h
  obtain ⟨g', a', b', c'⟩ := h'
  exact ⟨g * g', (Polynomial.degree_mul_le _ _).trans (by push_cast; exact add_le_add a a'), by simp [b, b'],
    fun j hj => by simp [c j hj, c' j hj]⟩

lemma shares_mono {S : Finset (Fin T)} {d d' : ℕ} {y : Fin T → F} {v : F} (h : π.Shares S d y v) (hd : d ≤ d') :
    π.Shares S d' y v := by
  obtain ⟨g, a, b, c⟩ := h
  exact ⟨g, a.trans (by exact_mod_cast hd), b, c⟩

lemma shares_sum {ι : Type} (s : Finset ι) {S : Finset (Fin T)} {d : ℕ} {y : ι → Fin T → F} {v : ι → F}
    (h : ∀ k ∈ s, π.Shares S d (y k) (v k)) : π.Shares S d (fun j => ∑ k ∈ s, y k j) (∑ k ∈ s, v k) := by
  induction s using Finset.induction_on with
  | empty => simpa using shares_const S d (0 : F)
  | insert k s hk ih =>
    simp only [sum_insert hk]
    exact shares_add (h k (mem_insert_self _ _)) (ih fun l hl => h l (mem_insert_of_mem hl))

theorem affine : Affine := by
  intro T F ι _ π s c
  refine ⟨fun S d a y v h => shares_add (shares_const S d a) (shares_sum s fun k hk => shares_smul (c k) (h k hk)),
    fun f p j => ?_⟩
  simp only [point_eq, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun U _ => by ring

theorem determined : Determined := by
  rintro T F _ π S d y v v' hd ⟨g, a, rfl, c⟩ ⟨g', a', rfl, c'⟩
  rw [Polynomial.eq_of_degrees_lt_of_eval_index_eq S π.inj.injOn (a.trans_lt (by exact_mod_cast hd))
    (a'.trans_lt (by exact_mod_cast hd)) fun j hj => (c j hj).trans (c' j hj).symm]

theorem mapped : Mapped := by
  intro T F K _ _ π φ
  refine ⟨fun f p j => by simp [Places.point, Places.phi, Places.map], fun j => by simp [Places.weight, Places.map], ?_⟩
  rintro S d y v ⟨g, a, rfl, c⟩
  refine ⟨g.map φ, Polynomial.degree_map_le.trans a, ?_, fun j hj => ?_⟩
  · rw [← map_zero φ, Polynomial.eval_map_apply]
  · exact (Polynomial.eval_map_apply _ _).trans (congrArg φ (c j hj))

theorem entry : Entry := by
  intro T f F _ π v x₀ i r
  have e : ((v + x₀ - value (without i r) : ℤ) : F) = (v + x₀) + -1 * value (without i fun U => (r U : F)) := by
    simp only [value, without]
    push_cast
    ring
  rw [e]
  have h := shares_add (shares_const univ f ((v : F) + x₀)) (shares_smul (-1) (shares_point π (without i fun U => (r U : F))))
  convert h using 2
  simp only [Seeds.entry]
  ring

lemma not_hidden {C : Finset (Fin T)} {j : Fin T} (hj : j ∈ C) {U : Sets T f} (h : j ∉ U.1) : ¬ Hidden C U :=
  fun c => h (c hj)

theorem corruptPoint : CorruptPoint := fun _ _ _ _ π _ _ _ h _ hj =>
  ⟨point_congr π fun U hU => h U (not_hidden hj hU), without_congr fun U hU => h U (not_hidden hj hU)⟩

theorem holders : Holders := by
  intro N T f S C hT hC
  refine ⟨le_trans (card_le_card_of_injOn S (fun j hj => by simpa [within] using hj) S.injective.injOn) hC, fun U => ?_⟩
  have e : #(group S U) = T - f := by simp [group, card_compl, U.2]
  refine ⟨e, by omega, exists_mem_notMem_of_card_lt_card (by omega), ?_⟩
  simp only [Hidden, within, group, subset_iff, mem_filter, mem_univ, true_and, disjoint_left, mem_map, mem_compl]
  constructor
  · rintro h a ⟨j, hj, rfl⟩ ha
    exact hj (h ha)
  · intro h j hj
    by_contra c
    exact h ⟨j, c, rfl⟩ hj

lemma card_hidden (C : Finset (Fin T)) {i : Fin T} (hC : #C ≤ f) (hi : i ∉ C) :
    #{U : Sets T f | Hidden C U ∧ i ∉ U.1} = (T - 1 - #C).choose (f - #C) := by
  have h := card_filter_powersetCard_subset C (univ.erase i) f (fun j hj => mem_erase.2 ⟨by rintro rfl; exact hi hj, mem_univ _⟩) hC
  rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at h
  rw [← h]
  refine card_bij (fun U _ => U.1) (fun U hU => ?_) (fun _ _ _ _ e => Subtype.ext e) fun U hU => ?_
  · obtain ⟨-, a, b⟩ := mem_filter.1 hU
    exact mem_filter.2 ⟨mem_powersetCard.2 ⟨fun j hj => mem_erase.2 ⟨by rintro rfl; exact b hj, mem_univ _⟩, U.2⟩, a⟩
  · obtain ⟨a, b⟩ := mem_filter.1 hU
    obtain ⟨c, d⟩ := mem_powersetCard.1 a
    exact ⟨⟨U, d⟩, mem_filter.2 ⟨mem_univ _, b, fun e => (mem_erase.1 (c e)).1 rfl⟩, rfl⟩

lemma two_le_choose {n k : ℕ} (h1 : 1 ≤ k) (h2 : k < n) : 2 ≤ n.choose k := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have a := Nat.choose_pos (show k ≤ n by omega)
  have b := Nat.choose_pos (show k + 1 ≤ n by omega)
  rw [Nat.choose_succ_succ']
  omega

theorem hiddenCount : HiddenCount := by
  intro T f i
  refine ⟨?_, fun C hT hC hi => ?_⟩
  · simpa [Hidden] using card_hidden (f := f) ∅ (i := i) (by simp) (notMem_empty _)
  · have e := card_hidden C hC hi
    refine ⟨e, ?_, fun h => ?_⟩
    · rw [e]; exact Nat.choose_pos (by omega)
    · rw [e]; exact two_le_choose (by omega) (by omega)

/-- A hidden set that misses a given honest signer. -/
lemma exists_hidden {C : Finset (Fin T)} {i : Fin T} (hT : 2 * f + 1 ≤ T) (hC : #C ≤ f) (hi : i ∉ C) :
    ∃ U : Sets T f, Hidden C U ∧ i ∉ U.1 := by
  obtain ⟨U, hU⟩ := card_pos.1 ((hiddenCount T f i).2 C hT hC hi).2.1
  exact ⟨U, (mem_filter.1 hU).2⟩

lemma interpolates' (π : Places T F) {g : F[X]} (h : g.degree < T) : ∑ j, π.weight j * g.eval (π.x j) = g.eval 0 := by
  have e := Lagrange.eq_interpolate (s := univ) (v := π.x) π.inj.injOn (f := g) (by simpa using h)
  conv_rhs => rw [e, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm, Lagrange.basis, Polynomial.eval_prod, Places.weight]
  congr 1
  refine prod_congr rfl fun l _ => ?_
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  rw [← neg_sub (π.x l), inv_neg, zero_sub, neg_mul_neg, div_eq_inv_mul]

theorem interpolates : Interpolates := fun _ _ _ π _ h => interpolates' π h

lemma shares_weight {d : ℕ} {y : Fin T → F} {v : F} (h : π.Shares univ d y v) (hd : d < T) :
    ∑ j, π.weight j * y j = v := by
  obtain ⟨g, a, b, c⟩ := h
  rw [← b, ← interpolates' π (a.trans_lt (by exact_mod_cast hd))]
  exact sum_congr rfl fun j _ => by rw [c j (mem_univ j)]

theorem products : Products := fun _ _ _ _ _ _ _ _ _ hT h h' => shares_weight (shares_mul h h') (by omega)

/-! ## The toss -/

lemma sum_coeffs (π : Places T F) (p : Sets T f → F) (z : F) : ∑ k, coeffs π p k * z ^ (k : ℕ) = (poly π p).eval z := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_poly π p)), Finset.sum_range]
  rfl

theorem fixes : Fixes := by
  intro T f F _ π p
  refine ⟨fun j => (sum_coeffs π p _).trans (eval_poly_at π p j), fun S a hS h => ?_⟩
  have hd : (∑ k : Fin (f + 1), Polynomial.C (a k) * Polynomial.X ^ (k : ℕ)).degree < ((f + 1 : ℕ) : WithBot ℕ) :=
    Polynomial.degree_sum_fin_lt a
  have e : (∑ k : Fin (f + 1), Polynomial.C (a k) * Polynomial.X ^ (k : ℕ)) = poly π p := by
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq S π.inj.injOn (hd.trans_le (by exact_mod_cast hS))
      ((degree_poly π p).trans_lt (by exact_mod_cast hS)) fun j hj => ?_
    rw [eval_poly_at, ← h j hj]
    simp [Polynomial.eval_finsetSum]
  funext k
  rw [coeffs, ← e, Polynomial.finsetSum_coeff, sum_eq_single k]
  · simp
  · intro l _ hl
    rw [Polynomial.coeff_C_mul_X_pow, if_neg fun c => hl (Fin.ext c.symm)]
  · simp

lemma coeffs_zero (π : Places T F) (p : Sets T f → F) : coeffs π p 0 = value p := by
  rw [← eval_poly_zero π p, ← Polynomial.coeff_zero_eq_eval_zero]
  rfl

lemma value_update {R : Type} [AddCommMonoid R] (p : Sets T f → R) (U : Sets T f) (x : R) :
    value (update p U x) = ∑ U' ∈ univ \ {U}, p U' + x := by
  rw [value, sum_update_of_mem (mem_univ U), add_comm]

lemma point_update (π : Places T F) (p : Sets T f → F) {U : Sets T f} (x : F) {j : Fin T} (hj : j ∈ U.1) :
    π.point (update p U x) j = π.point p j :=
  point_congr π fun _ h => update_of_ne (by rintro rfl; exact h hj) _ _

theorem unread : Unread := by
  intro T f F _ _ π p U
  refine ⟨fun x j hj => point_update π p x hj, coeffs_zero π p, ?_⟩
  simp only [value_update]
  exact unif_map_add _

/-! ## Pads and parts -/

variable {Γ : Type} [AddCommGroup Γ]

/-- The pads of the members of a set sum to zero. -/
lemma sum_pads (A : Finset (Fin T)) (m : Fin T → Fin T → Γ) : ∑ j ∈ A, pads A m j = 0 := by
  have e : ∀ i j : Fin T, (if i < j then m i j else if j < i then -m j i else 0) =
      (if i < j then m i j else 0) - (if j < i then m j i else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt]
    · simp [h]
    · simp [h, h.not_gt]
  simp only [pads, e, sum_sub_distrib]
  rw [sum_comm (s := A) (t := A) (f := fun i j => if j < i then m j i else 0), sub_self]

lemma pads_congr (A : Finset (Fin T)) {m m' : Fin T → Fin T → Γ} {j : Fin T}
    (h : ∀ l ∈ A, m j l = m' j l ∧ m l j = m' l j) : pads A m j = pads A m' j :=
  sum_congr rfl fun l hl => by rw [(h l hl).1, (h l hl).2]

lemma pads_add (A : Finset (Fin T)) (m e : Fin T → Fin T → Γ) (j : Fin T) :
    pads A (m + e) j = pads A m j + pads A e j := by
  unfold pads
  rw [← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  split_ifs
  · rfl
  · simp only [Pi.add_apply, neg_add]
  · simp

theorem partsSum : PartsSum := by
  intro T f F _ π i key blind pad d Δ hT h
  simp only [part, sum_add_distrib, sum_pads, add_zero]
  exact shares_weight (shares_add (shares_mono (shares_point π _) (Nat.le_add_right f f)) (shares_mul (shares_point π _) h))
    (by omega)

lemma part_congr {C : Finset (Fin T)} {i j : Fin T} (hj : j ∈ C) {key key' blind blind' : Sets T f → F}
    {pad pad' : Fin T → Fin T → F} (d : F) (h : ∀ U, ¬ Hidden C U → key U = key' U ∧ blind U = blind' U)
    (h' : ∀ j l, j ∈ C ∨ l ∈ C → pad j l = pad' j l) : part π i key blind pad j d = part π i key' blind' pad' j d := by
  unfold part
  rw [point_congr π (p := blind) fun U hU => (h U (not_hidden hj hU)).2,
    point_congr π (p := without i key) (p' := without i key') fun U hU => by
      simp only [without, (h U (not_hidden hj hU)).1],
    pads_congr univ fun l _ => ⟨h' j l (.inl hj), h' l j (.inr hj)⟩]

theorem termKnown : Lock.TermKnown := by
  intro F T f _ π s s' e e' h h' h''
  unfold Lock.Scene.term
  rw [← e, ← e']
  congr 1
  exact sum_congr rfl fun j hj => by rw [part_congr hj _ h h', h'' j hj]

theorem closing : Lock.Closing := by
  intro W F T f _ π s t w hT
  have h := partsSum T f F π s.keeper (s.keys t w) (s.blinds t w) (s.pairs t w) s.check s.delta hT s.shared
  have e : ∑ j ∈ s.corrupt, s.sends t w j = -s.term := by
    rw [Lock.Scene.term, neg_neg]
    refine sum_congr rfl fun j hj => part_congr hj _ (fun U hU => ⟨if_neg hU, if_neg hU⟩) fun j l c => if_neg ?_
    tauto
  rw [← sum_add_sum_compl s.corrupt] at h
  change ∑ j ∈ s.corrupt, s.sends t w j + ∑ j ∈ s.corruptᶜ, s.sends t w j = s.secret t w + _ at h
  rw [e] at h
  linear_combination h

end Pingo.Seeds.Proof
