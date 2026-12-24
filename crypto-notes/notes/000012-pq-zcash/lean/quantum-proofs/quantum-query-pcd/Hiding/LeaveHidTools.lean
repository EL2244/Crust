import Hiding.Compare
/-! Tools for step (3). -/
open Finset Classical Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {F Cu Y C Pt ι : Type} [AddCommGroup F] [Fintype F] [AddCommGroup Y] [Fintype Y] [Fintype C] [Fintype Cu] [Fintype ι]
  {cl : Cu → ι} {π : Pic F Cu Y C Pt} {M M' Z : Type} [Fintype M] [Fintype M'] [Fintype Z]
lemma swS_unif (T : Finset ι) (E : DB cl Y) (i) (f : i ∈ T) (b : E i ≠ none) : (swS T *ᵥ fun E => unif E) E = 0 := by
  simp only [mulVec, dotProduct, swS, unif, ← prod_mul_distrib]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun j o => (if j ∈ T then sw _ (E j) o else
    if E j = o then 1 else 0) * o.elim 0 fun _ => (((√(Fintype.card (Val cl Y j)))⁻¹ : ℝ) : ℂ)]
  refine prod_eq_zero (mem_univ i) ?_
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 b
  have q := chi_sq (V := Val cl Y i)
  simp only [f, if_true, hy, Fintype.sum_option, Option.elim, mul_zero, zero_add, sw, chi0, sub_mul, sum_sub_distrib, Option.some.injEq, ite_mul,
    one_mul, zero_mul, sum_ite_eq, mem_univ, sum_const, card_univ, nsmul_eq_mul, Complex.ofReal_inv]
  linear_combination (-((√(Fintype.card (Val cl Y i)) : ℝ) : ℂ)⁻¹) * q
variable {a : ι}
/-- first the exchange τ with a new spare, then σ -/
def comp2 (σ : Equiv.Perm (DB cl Y × Z)) (τ : Equiv.Perm (DB cl Y × DB cl Y)) : Equiv.Perm (DB cl Y × Z × DB cl Y) where
  toFun x := ((σ ((τ (x.1, x.2.2)).1, x.2.1)).1, (σ ((τ (x.1, x.2.2)).1, x.2.1)).2, (τ (x.1, x.2.2)).2)
  invFun x := ((τ.symm ((σ.symm (x.1, x.2.1)).1, x.2.2)).1, (σ.symm (x.1, x.2.1)).2, (τ.symm ((σ.symm (x.1, x.2.1)).1, x.2.2)).2)
  left_inv x := by simp
  right_inv x := by simp
/-- σ T commutes with changes of cells outside X -/
def Loc (X : Finset ι) (σ : Finset ι → Equiv.Perm (DB cl Y × Z)) : Prop :=
  ∀ T (U : Finset ι), Disjoint U X → ∀ D e z, σ T ((exch U (D, e)).1, z) = ((exch U ((σ T (D, z)).1, e)).1, (σ T (D, z)).2)
lemma exch1 (U : Finset ι) (D e : DB cl Y) (i) : (exch U (D, e)).1 i = if i ∈ U then e i else D i := rfl
lemma exch2 (U : Finset ι) (D e : DB cl Y) (i) : (exch U (D, e)).2 i = if i ∈ U then D i else e i := rfl
lemma Acts.off {X : Finset ι} {σ : Finset ι → Equiv.Perm (DB cl Y × Z)} (h : Acts X σ) (T D z i) (n : i ∉ X) : (σ T (D, z)).1 i = D i := by
  rw [h.same T (T ∩ X) fun j hj => by simp [hj]]; exact h.fix _ _ _ _ fun k => n (mem_inter.1 k).2
lemma acts_comp {X X' : Finset ι} {σ : Finset ι → Equiv.Perm (DB cl Y × Z)} (h : Acts X σ) :
    Acts (X ∪ X') fun T => comp2 (σ T) (exch (X' ∩ T)) where
  same T T' k := by
    rw [h.same T T' fun i hi => k i (mem_union_left _ hi), (acts_exch (cl := cl) (Y := Y) X').same T T' fun i hi => k i (mem_union_right _ hi)]
  fix T D z i n := (h.fix T _ _ i n).trans (if_neg fun k => n (mem_inter.1 k).2)
lemma loc_comp {X X' : Finset ι} {σ : Finset ι → Equiv.Perm (DB cl Y × Z)} (h : Loc X σ) :
    Loc (X ∪ X') fun T => comp2 (σ T) (exch (X' ∩ T)) := fun T U d D e z => by
  have d1 := (disjoint_union_right.1 d).1
  have d2 := disjoint_left.1 (disjoint_union_right.1 d).2
  have e1 : (exch (X' ∩ T) ((exch U (D, e)).1, z.2)).1 = (exch U ((exch (X' ∩ T) (D, z.2)).1, e)).1 := funext fun i => by
    simp only [exch1]; by_cases a : i ∈ U
    · simp [a, d2 a]
    · simp [a]
  have e2 : (exch (X' ∩ T) ((exch U (D, e)).1, z.2)).2 = (exch (X' ∩ T) (D, z.2)).2 := funext fun i => by
    simp only [exch1, exch2]; by_cases a : i ∈ U
    · simp [a, d2 a]
    · simp [a]
  simp only [comp2, Equiv.coe_fn_mk, e1, e2, h T U d1]
lemma fhits' {Γ K I : Type} [Fintype Γ] [Fintype I] {w : Γ → ℝ} {κ : Γ → K} {X : Γ → Finset ι} {ε : ℝ} (h : Hid w κ X ε) (w0 : ∀ γ, 0 ≤ w γ)
    (ε0 : 0 ≤ ε) (β : K → I → ℂ) (T : K → I → Finset ι) {b : ℕ} (hT : ∀ γ x, β (κ γ) x ≠ 0 → #(T (κ γ) x) ≤ b) :
    ∑ γ, w γ * nn (cut (fun x => ∃ i ∈ X γ, i ∈ T (κ γ) x) (β (κ γ))) ≤ b * ε * ∑ γ, w γ * nn (β (κ γ)) := by
  have := fhits h w0 ε0 (fun k => if ∀ x, β k x ≠ 0 → #(T k x) ≤ b then β k else 0) T (b := b) fun k x n => by
    split_ifs at n with c
    exacts [c x n, absurd rfl n]
  simpa only [if_pos (hT _)] using this
lemma Hid.prod {Γ K G K' : Type} [Fintype Γ] [Fintype G] {w : Γ → ℝ} {κ : Γ → K} {X : Γ → Finset ι} {ε ε' : ℝ} (h : Hid w κ X ε)
    {w' : G → ℝ} {κ' : G → K'} {X' : G → Finset ι} (h' : Hid w' κ' X' ε') (w0 : ∀ γ, 0 ≤ w γ) (w0' : ∀ g, 0 ≤ w' g) :
    Hid (fun x : Γ × G => w x.1 * w' x.2) (fun x => (κ x.1, κ' x.2)) (fun x => X x.1 ∪ X' x.2) (ε + ε') ∧
    Hid (fun x : Γ × G => w x.1 * w' x.2) (fun x => (κ x.1, x.2)) (fun x => X x.1) ε ∧
    Hid (fun x : Γ × G => w x.1 * w' x.2) (fun x => (κ x.1, κ' x.2)) (fun x => X' x.2) ε' := by
  have l : ∀ {K2 : Type} (k2 : G → K2), Hid (fun x : Γ × G => w x.1 * w' x.2) (fun x => (κ x.1, k2 x.2)) (fun x => X x.1) ε := fun k2 φ φ0 i => by
    simp only [Fintype.sum_prod_type]
    rw [sum_comm, sum_comm (s := (univ : Finset Γ)), mul_sum]
    refine sum_le_sum fun g _ => ?_
    have := h (fun k => w' g * φ (k, k2 g)) (fun k => mul_nonneg (w0' g) (φ0 _)) i
    simpa only [mul_assoc] using this
  have r : Hid (fun x : Γ × G => w x.1 * w' x.2) (fun x => (κ x.1, κ' x.2)) (fun x => X' x.2) ε' := fun φ φ0 i => by
    simp only [Fintype.sum_prod_type]
    rw [mul_sum]
    refine sum_le_sum fun γ _ => ?_
    have := h' (fun k => w γ * φ (κ γ, k)) (fun k => mul_nonneg (w0 γ) (φ0 _)) i
    simpa only [mul_assoc, mul_left_comm (w γ)] using this
  refine ⟨fun φ φ0 i => le_trans ?_ ((add_le_add (l κ' φ φ0 i) (r φ φ0 i)).trans_eq (add_mul ..).symm), l id, r⟩
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have := mul_nonneg (mul_nonneg (w0 x.1) (w0' x.2)) (φ0 (κ x.1, κ' x.2))
  by_cases a : i ∈ X x.1 <;> by_cases b : i ∈ X' x.2 <;> simp [a, b, this]
/-- two programmings that differ only on the cells T: the error over hidden draws -/
lemma close_hid {Γ K : Type} [Fintype Γ] {α : Γ → ℂ} {κ : Γ → K} {X : Γ → Finset ι} {ε : ℝ} (h : Hid (fun γ => ‖α γ‖ ^ 2) κ X ε) (ε0 : 0 ≤ ε)
    (β : K → Ix C cl Y M → ℂ) (s : Γ → Z → ℂ) (s1 : ∀ γ, nn (s γ) = 1) {σ : Γ → Finset ι → Equiv.Perm (DB cl Y × Z)} (ac : ∀ γ, Acts (X γ) (σ γ))
    (A A' T : K → C → M → Finset ι) (hA : ∀ γ c m, ∀ i ∈ X γ, i ∉ T (κ γ) c m → (i ∈ A (κ γ) c m ↔ i ∈ A' (κ γ) c m)) {b : ℕ}
    (hT : ∀ γ x, β (κ γ) x ≠ 0 → #(T (κ γ) x.1 x.2.2) ≤ b) (t : ∑ γ, ‖α γ‖ ^ 2 * nn (β (κ γ)) ≤ 1) :
    nf (fun γ => act (fun c m => σ γ (A (κ γ) c m)) (ten (α γ • β (κ γ)) fun _ => s γ) -
      act (fun c m => σ γ (A' (κ γ) c m)) (ten (α γ • β (κ γ)) fun _ => s γ)) ≤ 2 * √(b * ε) := by
  have k := fhits' h (fun _ => by positivity) ε0 β (fun k x => T k x.1 x.2.2) hT
  refine (nf_le_two (b := b * ε) (r := 1) (by positivity) zero_le_one (le_trans (sum_le_sum fun γ _ => act_close
    (fun c m => ∃ i ∈ X γ, i ∈ T (κ γ) c m) (fun c m n => (ac γ).same _ _ fun i hi => hA γ c m i hi fun k => n ⟨i, hi, k⟩) _) ?_)).trans_eq (by simp)
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq (sum_congr rfl fun γ _ => ?_)) (k.trans ?_)) (by norm_num)
  · rw [cut_ten (fun c m => ∃ i ∈ X γ, i ∈ T (κ γ) c m), nn_ten', s1, mul_one, ← nn_smul]; congr 1; funext x; simp [cut]
  · exact mul_le_mul_of_nonneg_left t (by positivity)
lemma K_iff {J : Finset Pt} {S : Finset Cu} {c i} (ia : i ≠ a) (n : i ∉ π.K cl {a} J S c) : i ∈ apart cl (π.B c) ↔ i ∈ apart cl (π.Bp J c ∪ S) := by
  simp only [mem_apart]
  exact ⟨fun f p hp e => n (π.mem_K.2 ⟨π.mem_free.2 ⟨by simpa using ia, f⟩, p, hp, e⟩), fun f p hp => f p (mem_union_left _ (π.sub _ _ hp))⟩
/-- few points used, few cells tied -/
def Tm (π : Pic F Cu Y C Pt) (a : ι) (j : ℕ) (u : Ix C cl Y M → ℂ) : Prop :=
  ∀ x, u x ≠ 0 → π.uses j x.1 ∧ #(((π.B x.1).image cl).erase a) ≤ j
lemma Tm.K {j} {u : Ix C cl Y M → ℂ} (h : Tm π a j u) {J S k c'} (x) (n : u x ≠ 0) (wt : π.weight cl {a} J S ≤ k) (room : j + k ≤ π.n0)
    (nr : π.Near J x.1 c') : #(π.K cl {a} J S c') ≤ k := by
  have := Nat.le_mul_of_pos_left #J π.iota_pos
  exact (Pic.K_card (h x n).1 (by unfold Pic.weight at wt; omega) nr).trans wt
lemma Tm.hat {j} {u : Ix C cl Y M → ℂ} (h : Tm π a j u) {G : F → Matrix M' M ℂ} {J S J' S'} (rd : π.Reads G J S J' S') {k}
    (wt : ∀ m, π.weight cl {a} (J m) (S m) ≤ k) (room : j + k ≤ π.n0) :
    Tm π a (j + k) (π.hat G *ᵥ u) ∧ ∀ x, (π.hat G *ᵥ u) x ≠ 0 → #(π.K cl {a} (J' x.2.2) (S' x.2.2) x.1) ≤ k := by
  refine ⟨fun x n => ?_, fun x n => ?_⟩ <;> obtain ⟨y, p, q⟩ := mulVec_ne n <;> obtain ⟨-, nr, f, gf⟩ := π.hat_ne rd p
  · have w := wt y.2.2
    have := Nat.le_mul_of_pos_left #(J y.2.2) π.iota_pos
    refine ⟨π.uses_mono _ _ _ (by unfold Pic.weight at w; omega) (π.uses_step _ j _ _ (h y q).1 nr), ?_⟩
    refine (card_le_card (t := ((π.B y.1).image cl).erase a ∪ π.K cl {a} (J y.2.2) (S y.2.2) y.1) fun i hi => ?_).trans
      ((card_union_le _ _).trans (add_le_add (h y q).2 (h.K y q w room fun _ _ _ => rfl)))
    obtain ⟨ia, hi⟩ := mem_erase.1 hi
    obtain ⟨p, hp, e⟩ := mem_image.1 hi
    by_cases b : ∃ p ∈ π.B y.1, cl p = i
    · exact mem_union_left _ (mem_erase.2 ⟨ia, mem_image.2 b⟩)
    · exact mem_union_right _ (π.mem_K.2 ⟨π.mem_free.2 ⟨by simpa using ia, fun p x e => b ⟨p, x, e⟩⟩, p,
        mem_union_left _ (π.Bp_eq _ _ _ nr ▸ π.sub _ _ hp), e⟩)
  · rw [(rd.keep f _ _ gf).1, (rd.keep f _ _ gf).2]; exact h.K y q (wt _) room nr
lemma Tm.mono {j j'} {u : Ix C cl Y M → ℂ} (h : Tm π a j u) (l : j ≤ j') : Tm π a j' u :=
  fun x n => ⟨π.uses_mono _ _ _ l (h x n).1, (h x n).2.trans l⟩
lemma acc_eq {R Pf : Type} [Fintype R] [Fintype Pf] {W W' : World C cl Y R Pf}
    (hm : ∀ {M M' : Type} [Fintype M] [Fintype M'] r g (e : M' → M) (α : M' → ℂ) (u : Ix C cl Y M → ℂ), W'.op r g (mm e α u) = mm e α (W'.op r g u))
    (k : ∀ {M : Type} [Fintype M] r (Φ : Pf → (Ix C cl Y M → ℂ) → ℝ) (u : Pf → Ix C cl Y M → ℂ),
      (∀ p (α : ℂ) v, Φ p (α • v) = ‖α‖ ^ 2 * Φ p v) → ∑ g, Φ (W.pf r g) (W.op r g (u (W.pf r g))) = ∑ g, Φ (W'.pf r g) (W'.op r g (u (W'.pf r g))))
    (b) (P : Att π cl a R Pf M) (u) : P.acc W b u = P.acc W' b u := by
  have sm : ∀ {M : Type} [Fintype M] (P : Att π cl a R Pf M) (α : ℂ) u, P.acc W' b (α • u) = ‖α‖ ^ 2 * P.acc W' b u := fun P α u => by
    induction P with
    | done E => rw [Att.acc, Att.acc, ← nn_smul]; congr 1; funext x; simp [cut]
    | step O J S J' S' k rd iso wt P ih => rw [Att.acc, Att.acc, mulVec_smul, ih]
    | ask rq P ih =>
      have : ∀ r (p : Pf), branch rq r p (α • u) = mm id (fun _ => α) (branch rq r p u) := fun r p => funext fun x => by simp [branch, mm]
      have e : ∀ {M : Type} (v : Ix C cl Y M → ℂ), mm id (fun _ => α) v = α • v := fun _ => rfl
      simp only [Att.acc, this, hm]
      simp only [e, ih, mul_sum]
  induction P with
  | done E => rfl
  | step O J S J' S' k rd iso wt P ih => exact ih _
  | ask rq P ih =>
    simp only [Att.acc, ih]
    exact sum_congr rfl fun r _ => k r (fun _ v => P.acc W' b v) (fun p => branch rq r p u) fun _ α v => sm P α v
end QueryPcd
