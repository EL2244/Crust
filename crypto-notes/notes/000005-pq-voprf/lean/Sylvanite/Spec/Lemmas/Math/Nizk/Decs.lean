import Sylvanite.Spec.Lemmas.Math.Nizk.Prob
import Sylvanite.Spec.Lemmas.Math.Nizk.Subsets
/-! The degree-enforcing commitment: degree test, extraction, query round, completeness. -/
open Polynomial Finset ENNReal
namespace Sylvanite.Nizk

section Coeffs
variable {R : Type} [Semiring R] [DecidableEq R]

theorem ofFn_natDegree_le {d : ℕ} (c : Fin (d + 1) → R) : (ofFn (d + 1) c).natDegree ≤ d :=
  Nat.lt_succ_iff.1 (ofFn_natDegree_lt (by omega) c)

theorem ofFn_toFn {d : ℕ} {p : R[X]} (h : p.natDegree ≤ d) : ofFn (d + 1) (toFn (d + 1) p) = p := by
  ext i
  by_cases hi : i < d + 1
  · rw [ofFn_coeff_eq_val_of_lt _ hi]; rfl
  · rw [ofFn_coeff_eq_zero_of_ge _ (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
end Coeffs

variable {F ι : Type} [Field F] [DecidableEq F] [Fintype ι] {η d N : ℕ} {pt : ℕ → F}
  {f : ℕ → Option (Leaf F ι η)} {Γ : Fin η → ι → F} {Cm : Polys F η d}

theorem mem_goodSet {i : ℕ} :
    i ∈ goodSet N pt f Γ Cm ↔ i < N ∧ ∃ v, f i = some (fillLeaf Γ Cm (pt i) v) := by
  simp [goodSet]

theorem goodSet_subset : goodSet N pt f Γ Cm ⊆ range N := fun _ h => mem_range.2 (mem_goodSet.1 h).1

omit [DecidableEq F] [Fintype ι] in
theorem rowVal_of_eq {i : ℕ} {v : Leaf F ι η} (h : f i = some v) (r : ι) : rowVal f r i = v.1 r := by
  simp [rowVal, h]

theorem rowVal_fill {i : ℕ} {x : F} {v : ι → F} (h : f i = some (fillLeaf Γ Cm x v)) (r : ι) :
    rowVal f r i = v r := rowVal_of_eq h r

/-- The interpolation nodes of `extRows`. -/
theorem nodes_subset (E : Finset ℕ) (n : ℕ) : ((E.sort (· ≤ ·)).take n).toFinset ⊆ E :=
  fun _ hx => (mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 hx))

theorem card_nodes (E : Finset ℕ) (n : ℕ) :
    ((E.sort (· ≤ ·)).take n).toFinset.card = min n E.card := by
  rw [List.toFinset_card_of_nodup ((E.sort_nodup _).sublist (List.take_sublist _ _))]
  simp

theorem extRows_natDegree_le (r : ι) : (extRows N pt f Γ Cm r).natDegree ≤ d := by
  unfold extRows
  have h := card_nodes (goodSet N pt f Γ Cm) (d + 1)
  generalize (((goodSet N pt f Γ Cm).sort (· ≤ ·)).take (d + 1)).toFinset = S at h
  rw [Lagrange.interpolate_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_le _ _).trans ?_
  unfold Lagrange.basis
  refine (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans ?_)
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)
  · rw [card_erase_of_mem hi]; simp; omega

/-- If the degree test did not fail and `E` is large, the extracted rows match on all of `E`. -/
theorem rowVal_eq_extRows {a : ℕ} (h : ¬ DegBad N pt d a f Γ) (ha : a < (goodSet N pt f Γ Cm).card)
    {i : ℕ} (hi : i ∈ goodSet N pt f Γ Cm) (r : ι) :
    rowVal f r i = (extRows N pt f Γ Cm r).eval (pt i) := by
  by_contra hne
  exact h ⟨Cm, ha, i, hi, r, hne⟩

/-- A codeword on a large `E` is the extracted row. -/
theorem extRows_eq (hinj : Set.InjOn pt (range N)) (hd : d < (goodSet N pt f Γ Cm).card) {r : ι}
    {p : F[X]} (hp : p.degree < (d + 1 : ℕ))
    (hv : ∀ i ∈ goodSet N pt f Γ Cm, rowVal f r i = p.eval (pt i)) : extRows N pt f Γ Cm r = p := by
  refine (Lagrange.eq_interpolate_of_eval_eq _
    (hinj.mono (coe_subset.2 ((nodes_subset _ _).trans goodSet_subset))) ?_ fun i hi => ?_).symm
  · rwa [card_nodes, min_eq_left hd]
  · exact (hv i (nodes_subset _ _ hi)).symm

variable [Fintype F]

/-- A set on which some row is not a codeword survives all `η` combinations with probability at
most `q^-η`. -/
theorem survive_le [DecidableEq ι] (f : ℕ → Option (Leaf F ι η)) (S : Finset ℕ) :
    Pr (U (Fin η → ι → F)) (fun Γ => (∃ r, ¬ Cw pt (d + 1) (rowVal f r) S) ∧
      ∃ Cm : Polys F η d, S ⊆ goodSet N pt f Γ Cm) ≤ (Fintype.card F : ℝ≥0∞)⁻¹ ^ η := by
  by_cases hr : ∃ r, ¬ Cw pt (d + 1) (rowVal f r) S
  swap
  · rw [Pr_eq_zero _ fun _ h => hr h.1]; exact zero_le
  obtain ⟨r, hr⟩ := hr
  let mv : Fin η → ℕ → F := fun j i => match f i with | some v => v.2 j | none => 0
  refine (Pr_mono' _ (F := fun Γ : Fin η → ι → F => ∀ j,
    Cw pt (d + 1) (fun i => mv j i + ∑ s, Γ j s * rowVal f s i) S) ?_).trans ?_
  · rintro Γ ⟨-, Cm, hS⟩ j
    refine ⟨ofFn (d + 1) (Cm j), ofFn_degree_lt _, fun i hi => ?_⟩
    obtain ⟨-, v, hv⟩ := mem_goodSet.1 (hS hi)
    simp only [mv, rowVal, hv, fillLeaf]
    ring
  refine (Pr_U_forall_le (ε := (Fintype.card F : ℝ≥0∞)⁻¹) (E := fun j (γ : ι → F) =>
    Cw pt (d + 1) (fun i => mv j i + ∑ s, γ s * rowVal f s i) S) fun j => ?_).trans_eq (by simp)
  refine Pr_U_pi_le r fun g => Pr_U_le_inv _ ?_
  rintro a b ⟨p, hp, hpv⟩ ⟨q, hq, hqv⟩
  by_contra hab
  have key : ∀ a i, ∑ s, Function.update g r a s * rowVal f s i =
      a * rowVal f r i + ∑ s ∈ univ.erase r, g s * rowVal f s i := by
    intro a i
    rw [← add_sum_erase _ _ (mem_univ r), Function.update_self]
    congr 1
    exact sum_congr rfl fun s hs => by rw [Function.update_of_ne (ne_of_mem_erase hs)]
  refine hr ⟨C (a - b)⁻¹ * (p - q), ?_, fun i hi => ?_⟩
  · rw [← smul_eq_C_mul]
    exact (degree_smul_le _ _).trans_lt ((degree_sub_le _ _).trans_lt (max_lt hp hq))
  · have h1 := hpv i hi
    have h2 := hqv i hi
    simp only [key] at h1 h2
    have : a - b ≠ 0 := sub_ne_zero.2 hab
    simp only [eval_mul, eval_C, eval_sub, ← h1, ← h2]
    field_simp
    ring

/-- The degree test. -/
theorem degBad_le [DecidableEq ι] (hinj : Set.InjOn pt (range N)) {a : ℕ} (hda : d ≤ a)
    (f : ℕ → Option (Leaf F ι η)) :
    Pr (U (Fin η → ι → F)) (DegBad N pt d a f) ≤ epsDeg N d a (Fintype.card F) η := by
  classical
  have hm := Pr_markov (U (Fin η → ι → F)) (powersetCard (d + 2) (range N))
    (fun S Γ => (∃ r, ¬ Cw pt (d + 1) (rowVal f r) S) ∧
      ∃ Cm : Polys F η d, S ⊆ goodSet N pt f Γ Cm) (DegBad N pt d a f) (max 1 (a.choose (d + 1))) ?_
  · have hs := sum_le_card_nsmul _ _ _ fun S (_ : S ∈ powersetCard (d + 2) (range N)) =>
      survive_le (N := N) (pt := pt) (d := d) f S
    rw [card_powersetCard, card_range, nsmul_eq_mul] at hs
    have h0 : ((max 1 (a.choose (d + 1)) : ℕ) : ℝ≥0∞) ≠ 0 := by simp
    rw [epsDeg, Nat.cast_mul, Nat.cast_pow, div_eq_mul_inv,
      ENNReal.mul_inv (.inl h0) (.inl (natCast_ne_top _)), ENNReal.inv_pow, mul_left_comm,
      ← ENNReal.mul_le_mul_iff_right h0 (natCast_ne_top _), ← mul_assoc,
      ENNReal.mul_inv_cancel h0 (natCast_ne_top _), one_mul]
    exact hm.trans hs
  rintro Γ ⟨Cm, ha, i, hi, r, hne⟩
  have hiE : Set.InjOn pt (goodSet N pt f Γ Cm) := hinj.mono (coe_subset.2 goodSet_subset)
  have hc : ¬ Cw pt (d + 1) (rowVal f r) (goodSet N pt f Γ Cm) := by
    rintro ⟨p, hp, hv⟩
    exact hne (by rw [extRows_eq hinj (by omega) hp hv]; exact hv i hi)
  have hbig : d + 1 < (goodSet N pt f Γ Cm).card :=
    lt_of_not_ge fun h => hc (Cw.of_card_le hiE h)
  refine le_trans (max_le (Nat.choose_pos (by omega)) (Nat.choose_le_choose _ (by omega)))
    ((card_bad_subsets _ _ _ hiE hc).trans (card_le_card fun S hS => ?_))
  simp only [mem_filter, mem_powersetCard] at hS ⊢
  exact ⟨⟨hS.1.1.trans goodSet_subset, hS.1.2⟩, ⟨r, hS.2⟩, Cm, hS.1.1⟩

/-- The degree test, for a challenge decoded from a stream. -/
theorem degBad_dec_le [DecidableEq ι] {X : Type} [Fintype X] [Nonempty X]
    {dec : X → Option (Fin η → ι → F)} (hu : SubUnif dec) (hinj : Set.InjOn pt (range N)) {a : ℕ}
    (hda : d ≤ a) (f : ℕ → Option (Leaf F ι η)) :
    Pr (U X) (fun x => ∃ Γ, dec x = some Γ ∧ DegBad N pt d a f Γ)
      ≤ epsDeg N d a (Fintype.card F) η := (hu.pr_le _).trans (degBad_le hinj hda f)

omit [Fintype F] in
theorem ofFn_degMsg {P : ι → F[X]} (hP : ∀ i, (P i).natDegree ≤ d) (M : Polys F η d) (j : Fin η) :
    ofFn (d + 1) (degMsg Γ P M j) = ofFn (d + 1) (M j) + ∑ i, C (Γ j i) * P i :=
  ofFn_toFn ((natDegree_add_le _ _).trans (max_le (ofFn_natDegree_le _)
    (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (hP i))))

omit [Fintype F] in
/-- The verifier rebuilds the honest leaf from the row values. -/
theorem fillLeaf_degMsg {P : ι → F[X]} (hP : ∀ i, (P i).natDegree ≤ d) (M : Polys F η d) (x : F) :
    fillLeaf Γ (degMsg Γ P M) x (fun i => (P i).eval x) = leafAt P M x := by
  refine Prod.ext rfl (funext fun j => ?_)
  simp [fillLeaf, leafAt, ofFn_degMsg hP, eval_finsetSum]

/-- The chance that grinding passes and all `l` positions fall in a set of at most `a` points. -/
theorem PosOk.query_le {X : Type} [Fintype X] [Nonempty X] {grind : X → Bool}
    {pos : X → Option (List ℕ)} {logN l g a : ℕ} (h : PosOk grind pos logN l g) {A : Finset ℕ}
    (hA : A.card ≤ a) :
    Pr (U X) (fun x => grind x = true ∧ ∃ S, pos x = some S ∧ ∀ i ∈ S, i ∈ A)
      ≤ epsQuery (2 ^ logN) l a g := by
  refine (Pr_mono' _ (F := fun x => ∃ T ∈ powersetCard l A,
    grind x = true ∧ pos x = some (T.sort (· ≤ ·))) ?_).trans
    ((Pr_exists_mem_le_card _ _ _ fun T _ => h.unif _).trans ?_)
  · rintro x ⟨hg, S, hS, hSA⟩
    obtain ⟨hl, hs, -⟩ := h.shape x S hS
    have hn : S.Nodup := hs.imp Nat.ne_of_lt
    refine ⟨S.toFinset, mem_powersetCard.2 ⟨fun i hi => hSA i (List.mem_toFinset.1 hi), ?_⟩, hg, ?_⟩
    · rw [List.toFinset_card_of_nodup hn, hl]
    · rw [(List.toFinset_sort _ hn).2 (hs.imp Nat.le_of_lt), hS]
  · rw [epsQuery, div_eq_mul_inv, card_powersetCard]
    gcongr

theorem Iop.mem_agree {St Wit Coins Msg Part Lf X : Type} {P : Iop St Wit Coins Msg Part Lf X}
    {st : St} {f : ℕ → Option Lf} {ms : List Msg} {xs : List X} {i : ℕ} :
    i ∈ P.agree st f ms xs ↔ i < 2 ^ P.logN ∧ ∃ p, f i = some (P.derive st ms xs i p) := by
  simp [Iop.agree]

omit [Fintype F] in
/-- When the verifier's leaves come from `fillLeaf`, the openable positions lie in `E`. -/
theorem agree_subset_goodSet {St Wit Coins Msg Part X : Type}
    {P : Iop St Wit Coins Msg Part (Leaf F ι η) X} {st : St} {ms : List Msg} {xs : List X}
    (h : ∀ i p, ∃ v, P.derive st ms xs i p = fillLeaf Γ Cm (pt i) v) :
    P.agree st f ms xs ⊆ goodSet (2 ^ P.logN) pt f Γ Cm := fun i hi => by
  obtain ⟨hi, p, hp⟩ := Iop.mem_agree.1 hi
  obtain ⟨v, hv⟩ := h i p
  exact mem_goodSet.2 ⟨hi, v, hv ▸ hp⟩

/-- Two different polynomials of degree at most `n` agree on at most `n` evaluation points. -/
theorem card_agree_le {K : Type} [Field K] {y : ℕ → K} {A : Finset ℕ} (hinj : Set.InjOn y A)
    {p q : K[X]} (hne : p ≠ q) {n : ℕ} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (h : ∀ i ∈ A, p.eval (y i) = q.eval (y i)) : A.card ≤ n := by
  by_contra hlt
  have hc : (n : WithBot ℕ) < A.card := by exact_mod_cast lt_of_not_ge hlt
  exact hne (eq_of_degrees_lt_of_eval_index_eq A hinj
    ((degree_le_of_natDegree_le hp).trans_lt hc) ((degree_le_of_natDegree_le hq).trans_lt hc) h)

end Sylvanite.Nizk
