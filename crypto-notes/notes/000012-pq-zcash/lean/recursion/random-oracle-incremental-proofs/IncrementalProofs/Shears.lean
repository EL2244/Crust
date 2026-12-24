import IncrementalProofs.SecondShearBound
/-! Shears and the first shear bound. -/
open Classical
set_option linter.unusedSectionVars false
namespace IncrementalProofs
open Law
section forest
variable {H Pt Lb G : Type} [Fintype H] [Fintype G] [AddCommGroup G]

noncomputable def labs (lab : Pt → Lb) (S : Finset (Pt × Pt)) : Finset Lb :=
  S.image (fun e => lab e.1) ∪ S.image (fun e => lab e.2)
theorem card_labs (lab : Pt → Lb) (S : Finset (Pt × Pt)) : (labs lab S).card ≤ 2 * S.card :=
  (Finset.card_union_le _ _).trans (by
    have := Finset.card_image_le (s := S) (f := fun e => lab e.1)
    have := Finset.card_image_le (s := S) (f := fun e => lab e.2); omega)

/-- a forest on labels, grown by edges with a new end -/
inductive Forest (lab : Pt → Lb) : Finset (Pt × Pt) → Prop
  | nil : Forest lab ∅
  | cons {S x x'} : Forest lab S → lab x ∉ labs lab S → lab x ≠ lab x' →
      Forest lab (insert (x, x') S)

theorem notMem_of_fresh {lab : Pt → Lb} {S : Finset (Pt × Pt)} {x x'} (h : lab x ∉ labs lab S) :
    (x, x') ∉ S := fun e => h (Finset.mem_union_left _ (Finset.mem_image_of_mem (fun e => lab e.1) e))

theorem forest_pr {μ : Law H} {h : H → Lb → G} {t : ℕ} (hw : TW μ h t) (lab : Pt → Lb)
    (off : Pt → G) {S : Finset (Pt × Pt)} (hS : Forest lab S) (ht : 2 * S.card ≤ t) :
    μ.pr (fun η => ∀ e ∈ S, off e.1 + h η (lab e.1) = off e.2 + h η (lab e.2))
      = 1 / (Fintype.card G : ℝ) ^ S.card := by
  induction hS with
  | nil => simp [pr, μ.one]
  | @cons S x x' _ hx hne ih =>
    rw [Finset.card_insert_of_notMem (notMem_of_fresh hx)] at ht ⊢
    have hc := (Finset.card_insert_le (lab x') (labs lab S))
    have := card_labs lab S
    rw [pow_succ, ← div_div, ← ih (by omega),
      ← hw.fresh (s := insert (lab x') (labs lab S)) (a := lab x) (by simp [hne, hx]) (by omega)
        (p := fun f => ∀ e ∈ S, off e.1 + f (lab e.1) = off e.2 + f (lab e.2))
        (φ := fun f => off x' + f (lab x') - off x)]
    · refine μ.pr_congr fun η => ?_
      simp only [Finset.forall_mem_insert, eq_sub_iff_add_eq']
      exact and_comm
    · intro f f' e
      refine propext (forall₂_congr fun z hz => ?_)
      rw [e (lab z.1) (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image_of_mem (fun e => lab e.1) hz))),
        e (lab z.2) (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image_of_mem (fun e => lab e.2) hz)))]
    · intro f f' e
      simp only [e (lab x') (by simp)]

theorem forest_exists (lab : Pt → Lb) (R : Pt → Pt → Prop) (C : Finset Pt) (k : ℕ)
    (hC : ∀ x ∈ C, ∃ x', lab x ≠ lab x' ∧ R x x') (hk : 2 * k < (C.image lab).card) :
    ∃ S, Forest lab S ∧ S.card = k ∧ ∀ e ∈ S, R e.1 e.2 := by
  induction k with
  | zero => exact ⟨∅, .nil, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨S, hS, hc, hR⟩ := ih (by omega)
    have := card_labs lab S
    obtain ⟨l, hl, hl'⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := labs lab S) (t := C.image lab) (by omega)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hl
    obtain ⟨x', hne, hr⟩ := hC x hx
    refine ⟨_, .cons hS hl' hne, by rw [Finset.card_insert_of_notMem (notMem_of_fresh hl'), hc], ?_⟩
    simpa only [Finset.forall_mem_insert] using ⟨hr, hR⟩

/-- more than 2k labels on points that collide across labels: probability ≤ 1/k! -/
theorem many_labels {μ : Law H} {h : H → Lb → G} {k : ℕ} (hw : TW μ h (2*k)) (lab : Pt → Lb)
    (off : Pt → G) (E : Finset Pt) (hG : E.card ^ 2 ≤ Fintype.card G) :
    μ.pr (fun η => ∃ C ⊆ E, (∀ x ∈ C, ∃ x' ∈ E, lab x ≠ lab x' ∧
      off x + h η (lab x) = off x' + h η (lab x')) ∧ 2 * k < (C.image lab).card)
      ≤ 1 / k.factorial := by
  have hpos : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  refine (μ.pr_mono (q := fun η => ∃ S ∈ ((E ×ˢ E).powersetCard k).filter (Forest lab),
    ∀ e ∈ S, off e.1 + h η (lab e.1) = off e.2 + h η (lab e.2)) ?_).trans
    ((μ.pr_union _ _).trans ?_)
  · rintro η ⟨C, hC, hx, hk⟩
    obtain ⟨S, hS, hc, hR⟩ := forest_exists lab
      (fun x x' => x ∈ E ∧ x' ∈ E ∧ off x + h η (lab x) = off x' + h η (lab x')) C k
      (fun x hx' => let ⟨x', a, b, c⟩ := hx x hx'; ⟨x', b, hC hx', a, c⟩) hk
    exact ⟨S, Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2
      ⟨fun e he => Finset.mem_product.2 ⟨(hR e he).1, (hR e he).2.1⟩, hc⟩, hS⟩,
      fun e he => (hR e he).2.2⟩
  · rw [Finset.sum_congr rfl (g := fun _ => 1 / (Fintype.card G : ℝ) ^ k) fun S hS => by
      have h1 := Finset.mem_filter.1 hS
      have h2 := (Finset.mem_powersetCard.1 h1.1).2
      rw [forest_pr hw lab off h1.2 (by omega), h2]]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_le_iff₀ (by positivity)]
    calc _ ≤ (((E.card ^ 2).choose k : ℕ) : ℝ) := by
          norm_cast
          refine (Finset.card_filter_le _ _).trans ?_
          rw [Finset.card_powersetCard, Finset.card_product, sq]
      _ ≤ ((E.card ^ 2 : ℕ) : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k _
      _ ≤ (Fintype.card G : ℝ) ^ k / k.factorial := by gcongr
      _ = _ := by ring
end forest

theorem factorial_half_pow {k : ℕ} (hk : 6 ≤ k) : (1:ℝ) / k.factorial + 1 / k.factorial ≤ (1/2) ^ k := by
  have : 2 * 2 ^ k ≤ k.factorial := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [Nat.factorial_succ, pow_succ]; nlinarith
  have h : (2:ℝ) * 2 ^ k ≤ k.factorial := by exact_mod_cast this
  rw [← add_div, one_div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

variable {J A B : Type} [AddCommGroup A] [AddCommGroup B]

/-- kap(j,xL,xR) = (j,yL,yR), yR = xR + h1(j,xL), yL = xL + h2(j,yR): a permutation -/
def shear (h1 : J × A → B) (h2 : J × B → A) : Equiv.Perm (J × A × B) where
  toFun x := (x.1, x.2.1 + h2 (x.1, x.2.2 + h1 (x.1, x.2.1)), x.2.2 + h1 (x.1, x.2.1))
  invFun y := (y.1, y.2.1 - h2 (y.1, y.2.2), y.2.2 - h1 (y.1, y.2.1 - h2 (y.1, y.2.2)))
  left_inv x := by simp
  right_inv y := by simp

/-- the first shear bound: |A|, |B| ≥ N^2 (in use ≥ 2^floor(a*/2) ≥ (e+1)^2), h1, h2 independent -/
theorem first_shear_bound [Fintype A] [Fintype B] {H1 H2 : Type} [Fintype H1] [Fintype H2]
    {μ1 : Law H1} {μ2 : Law H2} {h1 : H1 → J × A → B} {h2 : H2 → J × B → A} {k : ℕ} (hk : 6 ≤ k)
    (w1 : TW μ1 h1 (2*k)) (w2 : TW μ2 h2 (2*k)) (E : Finset (J × A × B))
    (hA : E.card ^ 2 ≤ Fintype.card A) (hB : E.card ^ 2 ≤ Fintype.card B) :
    (μ1.prod μ2).pr (fun η => (E.image fun x => (shear (h1 η.1) (h2 η.2) x).2).card + 4 * k ^ 2
      < E.card) ≤ (1/2) ^ k := by
  have b1 := many_labels w1 (fun x : J × A × B => (x.1, x.2.1)) (fun x => x.2.2) E hB
  have b2 := pr_prod_le μ1 μ2 (fun η => ∃ C ⊆ E, (∀ x ∈ C, ∃ x' ∈ E,
      (x.1, x.2.2 + h1 η.1 (x.1, x.2.1)) ≠ (x'.1, x'.2.2 + h1 η.1 (x'.1, x'.2.1)) ∧
      x.2.1 + h2 η.2 (x.1, x.2.2 + h1 η.1 (x.1, x.2.1))
        = x'.2.1 + h2 η.2 (x'.1, x'.2.2 + h1 η.1 (x'.1, x'.2.1))) ∧
      2 * k < (C.image fun x => (x.1, x.2.2 + h1 η.1 (x.1, x.2.1))).card)
    fun η => by
      convert many_labels w2 (fun x : J × A × B => (x.1, x.2.2 + h1 η (x.1, x.2.1)))
        (fun x => x.2.1) E hA
  have fst : ∀ p : H1 → Prop, (μ1.prod μ2).pr (fun η => p η.1) = μ1.pr p := fun p => by
    rw [pr_prod, pr]
    exact Finset.sum_congr rfl fun x _ => by by_cases e : p x <;> simp [e, pr, μ2.one]
  rw [← fst] at b1
  refine le_trans (pr_mono _ ?_) ((pr_or _ _ _).trans ((add_le_add b1 b2).trans (factorial_half_pow hk)))
  rintro ⟨η1, η2⟩ hlt
  dsimp only at hlt ⊢
  set κ := shear (h1 η1) (h2 η2) with hκ
  let C := E.filter fun x => ∃ x' ∈ E, x' ≠ x ∧ (κ x).2 = (κ x').2
  have hCE : C ⊆ E := Finset.filter_subset _ _
  have c1 : (E \ C).card ≤ (E.image fun x => (κ x).2).card := by
    refine Finset.card_le_card_of_injOn (fun x => (κ x).2)
      (fun x hx => Finset.mem_image_of_mem _ (Finset.mem_sdiff.1 hx).1) fun x hx x' hx' e => ?_
    by_contra hn
    exact (Finset.mem_sdiff.1 hx).2 (Finset.mem_filter.2
      ⟨(Finset.mem_sdiff.1 hx).1, x', (Finset.mem_sdiff.1 hx').1, Ne.symm hn, e⟩)
  have c2 := Finset.card_sdiff_add_card_eq_card hCE
  have c3 : C.card ≤ (C.image fun x => (x.1, x.2.1)).card *
      (C.image fun x => (x.1, x.2.2 + h1 η1 (x.1, x.2.1))).card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn
      (fun x => ((x.1, x.2.1), (x.1, x.2.2 + h1 η1 (x.1, x.2.1))))
      (fun x hx => Finset.mem_coe.2 (Finset.mem_product.2
        ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩)) ?_
    rintro ⟨j, a, b⟩ - ⟨j', a', b'⟩ - e
    simp only [Prod.mk.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, -, e⟩ := e
    rw [add_right_cancel e]
  have part : ∀ x ∈ C, ∃ x' ∈ E, x.1 ≠ x'.1 ∧ (κ x).2 = (κ x').2 := by
    intro x hx
    obtain ⟨x', a, b, c⟩ := (Finset.mem_filter.1 hx).2
    exact ⟨x', a, fun e => b (κ.injective (Prod.ext e c)).symm, c⟩
  by_cases hl : 2 * k < (C.image fun x => (x.1, x.2.1)).card
  · refine Or.inl ⟨C, hCE, fun x hx => ?_, by convert hl⟩
    obtain ⟨x', a, b, c⟩ := part x hx
    exact ⟨x', a, fun e => b (Prod.mk.inj e).1, congrArg Prod.snd c⟩
  · refine Or.inr ⟨C, hCE, fun x hx => ?_, ?_⟩
    · obtain ⟨x', a, b, c⟩ := part x hx
      exact ⟨x', a, fun e => b (Prod.mk.inj e).1, congrArg Prod.fst c⟩
    · by_contra hr
      have := Nat.mul_le_mul (not_lt.1 hl) (not_lt.1 hr)
      nlinarith

theorem unif_prod {H1 H2 : Type} [Fintype H1] [Fintype H2] [Nonempty H1] [Nonempty H2]
    (p : H1 × H2 → Prop) : ((unif H1).prod (unif H2)).pr p = dens p := by
  rw [← pr_unif]; unfold pr
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [unif, Law.prod, mul_comm]

#print axioms shear
#print axioms first_shear_bound
end IncrementalProofs
