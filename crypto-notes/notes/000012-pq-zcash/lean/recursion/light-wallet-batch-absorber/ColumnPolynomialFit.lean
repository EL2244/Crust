import Mathlib
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
open Finset Polynomial
namespace ColumnLeafSteps
open Classical
/-! Helpers. Fit d J v: v agrees on J with a polynomial of degree < D=d+1. -/
noncomputable def frac {α : Type} [Fintype α] (p : α → Prop) : ℝ :=
  ((univ.filter p).card : ℝ) / Fintype.card α

theorem frac_nonneg {α : Type} [Fintype α] (p : α → Prop) : 0 ≤ frac p := by
  unfold frac; positivity

theorem frac_pi {ι : Type} [Fintype ι] {L : ι → Type} [∀ g, Fintype (L g)] (p : ∀ g, L g → Prop) :
    frac (fun l : (∀ g, L g) => ∀ g, p g (l g)) = ∏ g, frac (p g) := by
  unfold frac
  rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, Fintype.card_pi, ← Fintype.card_piFinset]
  congr 3
  ext l; simp

theorem frac_mono {α : Type} [Fintype α] (p q : α → Prop) (h : ∀ x, p x → q x) :
    frac p ≤ frac q := by
  unfold frac
  gcongr
  exact h _

section
variable {F : Type} [Field F]
def Fit (t : ℕ) (J : Finset F) (v : F → F) : Prop :=
  ∃ p : F[X], p.natDegree ≤ t ∧ ∀ x ∈ J, p.eval x = v x

theorem fit_small (t : ℕ) (J : Finset F) (hJ : J.card ≤ t + 1) (v : F → F) : Fit t J v := by
  refine ⟨Lagrange.interpolate J id v, ?_, fun x hx =>
    Lagrange.eval_interpolate_at_node (v := id) v (Set.injOn_id _) hx⟩
  have := Lagrange.degree_interpolate_le (s := J) (v := id) v (Set.injOn_id _)
  exact (natDegree_le_of_degree_le this).trans (by omega)

theorem fit_iff (t : ℕ) (J : Finset F) (hJ : J.card = t + 2) (v : F → F) :
    Fit t J v ↔ (Lagrange.interpolate J id v).coeff (t+1) = 0 := by
  constructor
  · rintro ⟨p, hp, h⟩
    rw [← Lagrange.eq_interpolate_of_eval_eq (s := J) (v := id) (f := p) v (Set.injOn_id _)
      (degree_le_natDegree.trans_lt (by rw [hJ]; exact_mod_cast (by omega))) h]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  · intro h
    refine ⟨Lagrange.interpolate J id v, ?_, fun x hx =>
      Lagrange.eval_interpolate_at_node (v := id) v (Set.injOn_id _) hx⟩
    have := natDegree_le_of_degree_le
      (Lagrange.degree_interpolate_le (s := J) (v := id) v (Set.injOn_id _))
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rcases (Nat.succ_le_of_lt hN).eq_or_lt with rfl | hlt
    · exact h
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
end

theorem lin_hash {K κ ρ : Type*} [Field K] [Fintype κ] [Fintype ρ] (g : κ → K)
    (hg : Function.Injective g) (mu : K) (row : ρ → K) (h : mu ≠ 0 ∨ row ≠ 0) :
    (univ.filter fun k : ρ → κ => mu + ∑ r, g (k r) * row r = 0).card * Fintype.card κ
      ≤ Fintype.card (ρ → κ) := by
  by_cases hr : row = 0
  · have hmu : mu ≠ 0 := h.resolve_right (not_not.mpr hr)
    simp [hr, hmu]
  obtain ⟨r0, hr0⟩ := Function.ne_iff.mp hr
  rw [← card_univ (α := κ), ← card_product, ← card_univ]
  apply card_le_card_of_injOn (fun p => Function.update p.1 r0 p.2) (fun _ _ => by simp)
  rintro ⟨k, a⟩ hk ⟨k', a'⟩ hk' e
  simp only [coe_product, Set.mem_prod, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hk hk'
  have ha : a = a' := by simpa using congrFun e r0
  have ho : ∀ r, r ≠ r0 → k r = k' r := fun r hr => by
    simpa [Function.update_of_ne hr] using congrFun e r
  have h1 := hk.1
  have h2 := hk'.1
  rw [← add_sum_erase _ _ (mem_univ r0)] at h1 h2
  have h3 : ∑ r ∈ univ.erase r0, g (k r) * row r = ∑ r ∈ univ.erase r0, g (k' r) * row r :=
    sum_congr rfl fun r hr => by rw [ho r (ne_of_mem_erase hr)]
  have h4 : g (k r0) = g (k' r0) := mul_right_cancel₀ hr0 (by linear_combination h1 - h2 - h3)
  refine Prod.ext (funext fun r => ?_) ha
  by_cases hr : r = r0
  · subst hr; exact hg h4
  · exact ho r hr

theorem mf {α : Type} {p : α → Prop} {i : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @filter α p i s ↔ a ∈ s ∧ p a := mem_filter

/-! ## The off-code count -/
theorem count_abstract {α : Type} (good : Finset α → Prop) (D : ℕ)
    (small : ∀ T, T.card ≤ D → good T)
    (glue : ∀ T p S, p ∈ S → S ⊆ T → S.card = D + 1 → good (T.erase p) → good S → good T) :
    ∀ (n : ℕ) (T : Finset α), T.card = n → ¬ good T →
      (n - 1).choose D ≤ ((T.powersetCard (D+1)).filter fun S => ¬ good S).card := by
  intro n
  induction n with
  | zero => intro T hT h; exact absurd (small T (by omega)) h
  | succ n ih =>
    intro T hT h
    simp only [Nat.add_sub_cancel]
    by_cases h1 : ∃ p ∈ T, good (T.erase p)
    · obtain ⟨p, hp, hg⟩ := h1
      have hc : (T.erase p).card = n := by rw [card_erase_of_mem hp]; omega
      rw [← hc, ← card_powersetCard]
      refine card_le_card_of_injOn (fun S => insert p S) ?_ ?_
      · intro S hS
        obtain ⟨a, b⟩ := mem_powersetCard.mp (mem_coe.mp hS)
        have hn : p ∉ S := fun e => by simpa using a e
        have hsub : insert p S ⊆ T := insert_subset hp (a.trans (erase_subset _ _))
        have hcard : (insert p S).card = D + 1 := by rw [card_insert_of_notMem hn, b]
        exact mem_coe.mpr (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub, hcard⟩,
          fun e => h (glue T p _ (mem_insert_self _ _) hsub hcard hg e)⟩)
      · intro S hS S' hS' e
        have hn : p ∉ S := fun e => by simpa using (mem_powersetCard.mp (mem_coe.mp hS)).1 e
        have hn' : p ∉ S' := fun e => by simpa using (mem_powersetCard.mp (mem_coe.mp hS')).1 e
        have := congrArg (fun X => erase X p) e
        simpa [erase_insert hn, erase_insert hn'] using this
    · push Not at h1
      obtain ⟨p0, hp0⟩ : T.Nonempty := card_pos.mp (by omega)
      have hn : D < n := by
        by_contra hh
        exact h1 p0 hp0 (small _ (by rw [card_erase_of_mem hp0]; omega))
      set B := (T.powersetCard (D+1)).filter fun S => ¬ good S with hB
      have dc := card_mul_le_card_mul (s := T) (t := B) (fun p S => p ∉ S)
        (m := (n-1).choose D) (n := n - D) ?_ ?_
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        simp only [Nat.add_sub_cancel, hT] at dc
        have e := Nat.choose_mul_succ_eq m D
        have : (m+1).choose D * (m + 1 - D) ≤ B.card * (m + 1 - D) := by
          rw [← e]; refine le_trans ?_ dc; nlinarith
        exact Nat.le_of_mul_le_mul_right this (by omega)
      · intro p hp
        refine (ih (T.erase p) (by rw [card_erase_of_mem hp]; omega) (h1 p hp)).trans
          (card_le_card ?_)
        intro S hS
        obtain ⟨a, c⟩ := mem_filter.mp hS
        obtain ⟨a, b⟩ := mem_powersetCard.mp a
        exact (mem_bipartiteAbove _).mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨a.trans (erase_subset _ _), b⟩, c⟩, fun e => by simpa using a e⟩
      · intro S hS
        obtain ⟨a, b⟩ := mem_powersetCard.mp (mem_filter.mp hS).1
        have : T.bipartiteBelow (fun p S => p ∉ S) S = T \ S := by
          ext x; simp [mem_bipartiteBelow]
        rw [this, card_sdiff_of_subset a]; omega

section
variable {F : Type} [Field F]

theorem poly_eq {d : ℕ} {p q : F[X]} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (J : Finset F) (hJ : d < J.card) (h : ∀ x ∈ J, p.eval x = q.eval x) : p = q :=
  eq_of_degrees_lt_of_eval_finset_eq J
    (degree_le_natDegree.trans_lt (by exact_mod_cast (by omega)))
    (degree_le_natDegree.trans_lt (by exact_mod_cast (by omega))) h

theorem fit_glue (d : ℕ) (v : F → F) (T : Finset F) (p : F) (S : Finset F) (hp : p ∈ S)
    (hS : S ⊆ T) (hc : S.card = d + 1 + 1) (h1 : Fit d (T.erase p) v) (h2 : Fit d S v) :
    Fit d T v := by
  obtain ⟨f, hf, hv⟩ := h1
  obtain ⟨g, hg, hw⟩ := h2
  have : f = g := poly_eq hf hg (S.erase p) (by rw [card_erase_of_mem hp]; omega) fun x hx => by
    rw [hv x (erase_subset_erase p hS hx), hw x (mem_of_mem_erase hx)]
  refine ⟨f, hf, fun x hx => ?_⟩
  by_cases e : x = p
  · rw [this, e]; exact hw p hp
  · exact hv x (mem_erase.mpr ⟨e, hx⟩)

/-- Count: a matrix of columns (rows sigma) that is off the code of dimension D=d+1 on T
is off-code on at least C(|T|-1,D) of the (D+1)-subsets of T. -/
theorem column_test_count {σ : Type} (d : ℕ) (c : σ → F → F) (T : Finset F)
    (h : ¬ ∀ r, Fit d T (c r)) :
    (T.card - 1).choose (d+1) ≤
      ((T.powersetCard (d+2)).filter fun S => ¬ ∀ r, Fit d S (c r)).card := by
  have := count_abstract (fun S => ∀ r, Fit d S (c r)) (d+1)
    (fun T hT r => fit_small d T hT _)
    (fun T p S a b e f g r => fit_glue d _ T p S a b e (by convert f r) (g r)) T.card T rfl h
  convert this

theorem frac_markov {α β : Type} [Fintype α] (s : Finset β) (p : β → α → Prop) (q : α → Prop)
    (N : ℕ) (h : ∀ x, q x → N ≤ (s.filter fun b => p b x).card) :
    frac q * N ≤ ∑ b ∈ s, frac (p b) := by
  unfold frac
  rw [← sum_div, ← Nat.cast_sum, div_mul_eq_mul_div, ← Nat.cast_mul]
  gcongr
  have e : ∑ b ∈ s, (univ.filter (p b)).card = ∑ x, (s.filter fun b => p b x).card := by
    simp only [card_filter]; exact sum_comm
  rw [e]
  calc _ = ∑ x ∈ univ.filter q, N := by simp
    _ ≤ ∑ x ∈ univ.filter q, (s.filter fun b => p b x).card :=
      sum_le_sum fun x hx => h x (mem_filter.mp hx).2
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

variable {ρ η : Type} [Fintype ρ] [Fintype η]
/-- [I|R] applied to the committed columns: mask rows mu, other rows sh. -/
noncomputable def fold (sh : ρ → F → F) (mu : η → F → F) (R : η → ρ → F) (h : η) : F → F :=
  mu h + ∑ r, R h r • sh r
def OnCode (d : ℕ) (sh : ρ → F → F) (mu : η → F → F) (T : Finset F) : Prop :=
  (∀ r, Fit d T (sh r)) ∧ ∀ h, Fit d T (mu h)
/-- Alive after round 1: some T of unerased points, |T|>a0, off-code with on-code fold. -/
def Alive (d a0 : ℕ) (P : Finset F) (sh : ρ → F → F) (mu : η → F → F) (R : η → ρ → F) : Prop :=
  ∃ T ⊆ P, a0 < T.card ∧ ¬ OnCode d sh mu T ∧ ∀ h, Fit d T (fold sh mu R h)

theorem mask_on (d : ℕ) (sh : ρ → F → F) (mu : η → F → F) (R : η → ρ → F) (T : Finset F)
    (h1 : ∀ r, Fit d T (sh r)) (h : η) (h2 : Fit d T (fold sh mu R h)) : Fit d T (mu h) := by
  choose f hf hv using h1
  obtain ⟨g, hg, hw⟩ := h2
  refine ⟨g - ∑ r, R h r • f r, (natDegree_sub_le _ _).trans (max_le hg ?_), fun x hx => ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun r _ => (natDegree_smul_le _ _).trans (hf r)
  · simp [eval_finset_sum, hw x hx, fold, fun r => hv r x hx]

/-- First-round error eps_1: for EVERY committed matrix, uniform R in F^(eta x rho):
Pr[alive] <= C(M,D+1) |F|^-eta / C(max a0 D, D); the denominator is 1 at a0=D-1. -/
theorem column_test_eps1 [Fintype F] (d a0 : ℕ) (P : Finset F) (sh : ρ → F → F) (mu : η → F → F) :
    frac (Alive d a0 P sh mu) ≤ P.card.choose (d+2) / (Fintype.card F : ℝ) ^ Fintype.card η
      / (max a0 (d+1)).choose (d+1) := by
  let lam : Finset F → (F → F) → F := fun J v => (Lagrange.interpolate J id v).coeff (d+1)
  let bad := (P.powersetCard (d+2)).filter fun J => ∃ r, lam J (sh r) ≠ 0
  have h1 := frac_markov bad
    (fun J (k : η → ρ → F) => ∀ h, lam J (mu h) + ∑ r, k h r * lam J (sh r) = 0)
    (Alive d a0 P sh mu) ((max a0 (d+1)).choose (d+1)) ?_
  · rw [le_div_iff₀ (by exact_mod_cast Nat.choose_pos (le_max_right _ _))]
    refine h1.trans ?_
    have hc : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    refine (sum_le_card_nsmul _ _ (1 / (Fintype.card F : ℝ) ^ Fintype.card η) ?_).trans ?_
    · intro J hJ
      obtain ⟨r, hr⟩ := (mem_filter.mp hJ).2
      have := frac_pi (L := fun _ : η => ρ → F)
        (fun h k => lam J (mu h) + ∑ r, k r * lam J (sh r) = 0)
      refine (le_of_eq (by convert this)).trans ?_
      rw [← one_div_pow, ← card_univ (α := η), ← prod_const]
      refine prod_le_prod₀ (fun _ _ => frac_nonneg _) fun h _ => ?_
      have := lin_hash (K := F) id Function.injective_id (lam J (mu h)) (fun r => lam J (sh r))
        (Or.inr fun e => hr (congrFun e r))
      unfold frac
      rw [div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) hc, one_mul]
      exact_mod_cast this
    · rw [nsmul_eq_mul, mul_one_div, ← card_powersetCard]
      gcongr
      exact filter_subset _ _
  · rintro k ⟨T, hT, ha, hoff, hfit⟩
    have hsh : ¬ ∀ r, Fit d T (sh r) := fun e => hoff ⟨e, fun h => mask_on d sh mu k T e h (hfit h)⟩
    have hD : d + 1 < T.card := by
      by_contra hh; exact hsh fun r => fit_small d T (by omega) _
    refine (Nat.choose_le_choose _ (by omega)).trans ((column_test_count d sh T hsh).trans
      (card_le_card fun J hJ => ?_))
    rw [mf] at hJ ⊢
    obtain ⟨a, c⟩ := hJ
    obtain ⟨a, b⟩ := mem_powersetCard.mp a
    obtain ⟨r, c⟩ := not_forall.mp c
    refine ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨a.trans hT, b⟩, r,
      fun e => c ((fit_iff d J b _).mpr e)⟩, fun h => ?_⟩
    obtain ⟨p, hp, hv⟩ := hfit h
    have := (fit_iff d J b _).mp ⟨p, hp, fun x hx => hv x (a hx)⟩
    rw [fold, LinearMap.map_add, map_sum (Lagrange.interpolate J id), coeff_add,
      finset_sum_coeff] at this
    simpa only [map_smul, coeff_smul, smul_eq_mul] using this
end

/-! ## Extractor, last coin, tightness, ZK steps -/
section
variable {F : Type} [Field F] {ρ η : Type} [Fintype ρ] [Fintype η]

/-- agreement set named by the test message U -/
noncomputable def agr (P : Finset F) (sh : ρ → F → F) (mu : η → F → F) (R : η → ρ → F)
    (U : η → F[X]) : Finset F := P.filter fun x => ∀ h, (U h).eval x = fold sh mu R h x
/-- E(Pi_1,R,U): interpolate each row on A. Does not read om, y or the query set. -/
noncomputable def Ext (P : Finset F) (sh : ρ → F → F) (mu : η → F → F) (R : η → ρ → F)
    (U : η → F[X]) (r : ρ) : F[X] := Lagrange.interpolate (agr P sh mu R U) id (sh r)

/-- not alive and |A|>a0>=D-1: E's output is a codeword matrix, agrees on A, and is the only one. -/
theorem column_test_ext (d a0 : ℕ) (ha : d ≤ a0) (P : Finset F) (sh : ρ → F → F) (mu : η → F → F)
    (R : η → ρ → F) (hR : ¬ Alive d a0 P sh mu R) (U : η → F[X]) (hU : ∀ h, (U h).natDegree ≤ d)
    (hA : a0 < (agr P sh mu R U).card) (r : ρ) :
    (Ext P sh mu R U r).natDegree ≤ d ∧ (∀ x ∈ agr P sh mu R U, (Ext P sh mu R U r).eval x = sh r x)
    ∧ ∀ f : F[X], f.natDegree ≤ d → (∀ x ∈ agr P sh mu R U, f.eval x = sh r x) →
      f = Ext P sh mu R U r := by
  have hon : OnCode d sh mu (agr P sh mu R U) := by
    by_contra hh
    exact hR ⟨_, filter_subset _ _, hA, hh, fun h => ⟨U h, hU h, fun x hx => (mem_filter.mp hx).2 h⟩⟩
  have u : ∀ f : F[X], f.natDegree ≤ d → (∀ x ∈ agr P sh mu R U, f.eval x = sh r x) →
      f = Ext P sh mu R U r := fun f hf hv =>
    Lagrange.eq_interpolate_of_eval_eq (v := id) _ (Set.injOn_id _)
      (degree_le_natDegree.trans_lt (by exact_mod_cast (by omega))) hv
  obtain ⟨f, hf, hv⟩ := hon.1 r
  rw [← u f hf hv]
  exact ⟨hf, hv, fun g hg hw => (u g hg hw).trans (u f hf hv).symm⟩

/-- V's decision on a query set Q: no erased column, U and y match the opened columns. -/
def Acc (P : Finset F) (sh : ρ → F → F) (mu : η → F → F) (R : η → ρ → F) (U : η → F[X])
    (om : ρ → F) (y : F[X]) (Q : Finset F) : Prop :=
  ∀ x ∈ Q, x ∈ P ∧ (∀ h, (U h).eval x = fold sh mu R h x) ∧ y.eval x = ∑ r, om r * sh r x

theorem column_test_last_count (d a0 t : ℕ) (ha : d ≤ a0) (P Pall : Finset F) (sh : ρ → F → F)
    (mu : η → F → F) (R : η → ρ → F) (hR : ¬ Alive d a0 P sh mu R) (U : η → F[X])
    (hU : ∀ h, (U h).natDegree ≤ d) (om : ρ → F) (y : F[X]) (hy : y.natDegree ≤ d)
    (hf : (agr P sh mu R U).card ≤ a0 ∨ y ≠ ∑ r, om r • Ext P sh mu R U r) :
    ((Pall.powersetCard t).filter (Acc P sh mu R U om y)).card ≤ a0.choose t := by
  let G := (agr P sh mu R U).filter fun x => y.eval x = ∑ r, om r * sh r x
  have hG : G.card ≤ a0 := by
    by_cases hA : (agr P sh mu R U).card ≤ a0
    · exact (card_filter_le _ _).trans hA
    have e := column_test_ext d a0 ha P sh mu R hR U hU (not_le.mp hA)
    by_contra hh
    refine hf.resolve_left hA (poly_eq hy (natDegree_sum_le_of_forall_le _ _ fun r _ =>
      (natDegree_smul_le _ _).trans (e r).1) G (by omega) fun x hx => ?_)
    obtain ⟨a, b⟩ := mem_filter.mp hx
    simp [b, eval_finset_sum, fun r => (e r).2.1 x a]
  refine le_trans ?_ (Nat.choose_le_choose t hG)
  rw [← card_powersetCard]
  refine card_le_card fun Q hQ => ?_
  obtain ⟨a, b⟩ := mem_filter.mp hQ
  exact mem_powersetCard.mpr ⟨fun x hx => mem_filter.mpr
    ⟨mem_filter.mpr ⟨(b x hx).1, (b x hx).2.1⟩, (b x hx).2.2⟩, (mem_powersetCard.mp a).2⟩

/-- Last coin, per coin draw: uniform t-subset of the M points and g uniform bits that must
be zero; any further shape test. Error C(a0,t)/C(M,t) 2^-g. -/
theorem column_test_last (d a0 t g : ℕ) (ha : d ≤ a0) (P Pall : Finset F) (sh : ρ → F → F)
    (mu : η → F → F) (R : η → ρ → F) (hR : ¬ Alive d a0 P sh mu R) (U : η → F[X])
    (hU : ∀ h, (U h).natDegree ≤ d) (om : ρ → F) (y : F[X]) (hy : y.natDegree ≤ d)
    (hf : (agr P sh mu R U).card ≤ a0 ∨ y ≠ ∑ r, om r • Ext P sh mu R U r)
    (shape : Finset F → Prop) :
    frac (fun c : Pall.powersetCard t × (Fin g → Bool) =>
      Acc P sh mu R U om y c.1 ∧ shape c.1 ∧ c.2 = fun _ => false)
      ≤ (a0.choose t : ℝ) / Pall.card.choose t / 2 ^ g := by
  unfold frac
  rw [div_div, Fintype.card_prod, Fintype.card_coe, card_powersetCard]
  simp only [Fintype.card_pi, Fintype.card_bool, prod_const, card_univ, Fintype.card_fin]
  push_cast
  gcongr
  refine le_trans ?_ (column_test_last_count d a0 t ha P Pall sh mu R hR U hU om y hy hf)
  refine card_le_card_of_injOn (fun c => c.1.1) ?_ ?_
  · intro c hc
    rw [mem_coe, mf] at hc ⊢
    exact ⟨c.1.2, hc.2.1⟩
  · intro c hc c' hc' e
    rw [mem_coe, mf] at hc hc'
    exact Prod.ext (Subtype.ext e) (hc.2.2.2.trans hc'.2.2.2.symm)

/-- the count is tight: one wrong point -/
theorem count_tight (d : ℕ) (T : Finset F) (p : F) (hp : p ∈ T) (hT : d + 1 < T.card) :
    ¬ Fit d T (fun x => if x = p then 1 else 0) ∧
    ((T.powersetCard (d+2)).filter fun S => ¬ Fit d S (fun x => if x = p then (1:F) else 0)).card
      ≤ (T.card - 1).choose (d+1) := by
  constructor
  · rintro ⟨f, hf, hv⟩
    have : f = 0 := poly_eq hf (by simp) (T.erase p) (by rw [card_erase_of_mem hp]; omega)
      fun x hx => by simp [hv x (mem_of_mem_erase hx), ne_of_mem_erase hx]
    simpa [this] using hv p hp
  · have key : ∀ S : Finset F, ¬ Fit d S (fun x => if x = p then (1:F) else 0) → p ∈ S :=
      fun S h => by_contra fun hn => h ⟨0, by simp, fun x hx => by
        have : x ≠ p := fun e => hn (e ▸ hx)
        simp [this]⟩
    rw [← card_erase_of_mem hp, ← card_powersetCard]
    refine card_le_card_of_injOn (fun S => S.erase p) ?_ ?_
    · intro S hS
      rw [mem_coe, mem_filter, mem_powersetCard] at hS
      exact mem_coe.mpr (mem_powersetCard.mpr ⟨erase_subset_erase p hS.1.1, by
        rw [card_erase_of_mem (key S hS.2), hS.1.2]; rfl⟩)
    · intro S hS S' hS' e
      rw [mem_coe, mem_filter] at hS hS'
      have := congrArg (insert p) e
      simpa [insert_erase (key S hS.2), insert_erase (key S' hS'.2)] using this

/-- for every fixed part c, exactly one r of degree <|Q| gives prescribed values on Q -/
theorem zk_row (Q : Finset F) (c : F[X]) (val : F → F) :
    ∃! r : F[X], r.degree < Q.card ∧ ∀ x ∈ Q, (r + c).eval x = val x := by
  refine ⟨Lagrange.interpolate Q id fun x => val x - c.eval x, ⟨Lagrange.degree_interpolate_lt _
    (Set.injOn_id _), fun x hx => ?_⟩, fun r hr => ?_⟩
  · have := Lagrange.eval_interpolate_at_node (v := id) (fun x => val x - c.eval x)
      (Set.injOn_id _) hx
    rw [eval_add]; exact eq_sub_iff_add_eq.mp this
  · exact Lagrange.eq_interpolate_of_eval_eq (v := id) _ (Set.injOn_id _) hr.1
      fun x hx => eq_sub_iff_add_eq.mpr (by simpa using hr.2 x hx)

variable {κ : Type} [Fintype κ]
noncomputable def top (Xb : κ → F[X]) (cell : κ → F) : F[X] := ∑ j, cell j • Xb j

/-- ZK of (opened columns, U): for fixed coins (R,Q) and EVERY cell matrix w of the non-mask rows,
every target (columns on Q, top cells of U) has exactly one preimage among the prover's coins
(r per row, mask cells): the view is uniform, whatever w. -/
theorem zk_view (Xb : κ → F[X]) (Q : Finset F) (R : η → ρ → F) (w : ρ → κ → F)
    (cs : ρ → F → F) (cm : η → F → F) (tp : η → κ → F) :
    ∃! z : (ρ → F[X]) × (η → F[X]) × (η → κ → F),
      (∀ r, (z.1 r).degree < Q.card ∧ ∀ x ∈ Q, (z.1 r + top Xb (w r)).eval x = cs r x) ∧
      (∀ h, (z.2.1 h).degree < Q.card ∧ ∀ x ∈ Q, (z.2.1 h + top Xb (z.2.2 h)).eval x = cm h x) ∧
      ∀ h, z.2.2 h + ∑ r, R h r • w r = tp h := by
  choose a ha ua using fun r => zk_row Q (top Xb (w r)) (cs r)
  choose b hb ub using fun h => zk_row Q (top Xb (tp h - ∑ r, R h r • w r)) (cm h)
  refine ⟨(a, b, fun h => tp h - ∑ r, R h r • w r), ⟨ha, hb, fun h => by simp⟩, ?_⟩
  rintro ⟨a', b', m'⟩ ⟨h1, h2, h3⟩
  have e : m' = fun h => tp h - ∑ r, R h r • w r := funext fun h => eq_sub_iff_add_eq.mpr (h3 h)
  subst e
  exact Prod.ext (funext fun r => ua r _ (h1 r)) (Prod.ext (funext fun h => ub h _ (h2 h)) rfl)

end

/-- parameter set (M,k,t,mu)=(512,64,52,4), D=116, a0=118: eps_1 < 2^-132 -/
theorem leafParams_eps1 : Nat.choose 512 117 * 2 ^ 132 < (2 ^ 128) ^ 4 * Nat.choose 118 116 := by
  rw [Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel
/-- last coin with g=4: < 2^-129; without ground bits it is above 2^-126 -/
theorem leafParams_last : Nat.choose 118 52 * 2 ^ 129 < Nat.choose 512 52 * 2 ^ 4 ∧
    Nat.choose 512 52 < Nat.choose 118 52 * 2 ^ 126 := by
  rw [Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-! ## The alive event occurs; random combination of constraints -/
section
variable {F : Type} [Field F] {ρ η : Type} [Fintype ρ] [Fintype η]

/-- one off-code row is alive as soon as its column of R is zero. -/
theorem alive_zero_col (d a0 : ℕ) (P : Finset F) (hP : a0 < P.card) (v : F → F) (hv : ¬ Fit d P v)
    (r0 : ρ) (R : η → ρ → F) (hR : ∀ h, R h r0 = 0) :
    Alive d a0 P (fun r => if r = r0 then v else 0) 0 R := by
  refine ⟨P, Subset.rfl, hP, fun h => hv (by simpa using h.1 r0), fun h => ⟨0, by simp, ?_⟩⟩
  intro x _
  simp [fold, hR]

/-- row errors fixed before the coins, distinct monomials of degree <= N. -/
theorem rows_monomials [Fintype F] {n : ℕ} {ι : Type} (I : Finset ι) (mon : ι → (Fin n →₀ ℕ))
    (hinj : Set.InjOn mon I) (N : ℕ) (hN : ∀ i ∈ I, (mon i).sum (fun _ e => e) ≤ N)
    (err : ι → F) (i0 : ι) (hi : i0 ∈ I) (he : err i0 ≠ 0) :
    frac (fun x : Fin n → F => ∑ i ∈ I, err i * ∏ j, x j ^ mon i j = 0)
      ≤ N / (Fintype.card F : ℝ) := by
  let p : MvPolynomial (Fin n) F := ∑ i ∈ I, MvPolynomial.monomial (mon i) (err i)
  have hp : p ≠ 0 := fun h => he (by
    have := congrArg (fun q : MvPolynomial (Fin n) F => q.coeff (mon i0)) h
    simp only [p] at this
    rw [MvPolynomial.coeff_sum, sum_eq_single i0 (fun j hj hne => by
      rw [MvPolynomial.coeff_monomial, if_neg fun e => hne (hinj hj hi e)])
      (fun h => absurd hi h)] at this
    simpa using this)
  have hd : p.totalDegree ≤ N := MvPolynomial.totalDegree_finsetSum_le fun i hi =>
    (MvPolynomial.totalDegree_monomial_le _ _).trans (hN i hi)
  have sz := MvPolynomial.schwartz_zippel_totalDegree hp (univ : Finset F)
  have ev : ∀ x : Fin n → F, MvPolynomial.eval x p = ∑ i ∈ I, err i * ∏ j, x j ^ mon i j := by
    intro x; simp [p, MvPolynomial.eval_monomial, Finsupp.prod_fintype]
  simp only [ev, Fintype.piFinset_univ, card_univ] at sz
  have sz' := (NNRat.cast_le (K := ℝ)).mpr sz
  push_cast at sz'
  unfold frac
  rw [Fintype.card_fun, Fintype.card_fin]
  push_cast
  refine le_trans (by convert sz') ?_
  gcongr

end

/-! ## Geometric weights, conversion -/
section GeometricWeights
variable {K : Type} [Field K]

/-- the word with coefficients b_z, z<n -/
noncomputable def word {R : Type} [Semiring R] (n : ℕ) (b : ℕ → R) : R[X] :=
  ∑ z ∈ range n, monomial z (b z)
/-- Z^(n-1) W(1/Z) -/
noncomputable def rev (n : ℕ) (w : ℕ → K) : K[X] := ∑ z ∈ range n, monomial (n - 1 - z) (w z)

variable {ι : Type}
noncomputable def convP (I : Finset ι) (n : ℕ) (s W : ι → ℕ → K) : K[X] :=
  ∑ l ∈ I, word n (s l) * rev n (W l)

theorem conv_claim_coeff (I : Finset ι) (n : ℕ) (s W : ι → ℕ → K) :
    (convP I n s W).coeff (n - 1) = ∑ l ∈ I, ∑ z ∈ range n, W l z * s l z := by
  rw [convP, finset_sum_coeff]
  refine sum_congr rfl fun l _ => ?_
  rw [word, rev, sum_mul_sum, finset_sum_coeff]
  refine sum_congr rfl fun z hz => ?_
  rw [finset_sum_coeff, sum_eq_single z]
  · have := mem_range.mp hz
    rw [monomial_mul_monomial, coeff_monomial, if_pos (by omega), mul_comm]
  · intro y hy hne
    have := mem_range.mp hz; have := mem_range.mp hy
    rw [monomial_mul_monomial, coeff_monomial, if_neg (by omega)]
  · intro h; exact absurd hz h

theorem conv_claim_deg (I : Finset ι) (n : ℕ) (s W : ι → ℕ → K) :
    (convP I n s W).natDegree ≤ 2 * (n - 1) := by
  refine natDegree_sum_le_of_forall_le _ _ fun l _ => natDegree_mul_le.trans ?_
  have h1 : (word n (s l)).natDegree ≤ n - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun z hz => (natDegree_monomial_le _).trans
      (by have := mem_range.mp hz; omega)
  have h2 : (rev n (W l)).natDegree ≤ n - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun z hz => (natDegree_monomial_le _).trans (by omega)
  omega

/-- the new claim has geometric weights u_l zeta^z and is true for the honest P, at every zeta -/
theorem conv_claim_complete (I : Finset ι) (n : ℕ) (s W : ι → ℕ → K) (ζ : K) :
    ∑ l ∈ I, ∑ z ∈ range n, (rev n (W l)).eval ζ * ζ ^ z * s l z = (convP I n s W).eval ζ := by
  rw [convP, eval_finset_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [eval_mul, word, eval_finset_sum, sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [eval_monomial]; ring

theorem agree_le [Fintype K] {p q : K[X]} {N : ℕ} (hp : p.natDegree ≤ N) (hq : q.natDegree ≤ N)
    (h : p ≠ q) : (univ.filter fun x => p.eval x = q.eval x).card ≤ N := by
  by_contra hh
  exact h (eq_of_degrees_lt_of_eval_finset_eq _
    (degree_le_natDegree.trans_lt (by exact_mod_cast (hp.trans_lt (not_le.mp hh))))
    (degree_le_natDegree.trans_lt (by exact_mod_cast (hq.trans_lt (not_le.mp hh))))
    fun x hx => (mem_filter.mp hx).2)

/-- soundness: a false v, ANY sent P' of degree <= 2(n-1) with coefficient n-1 set to v:
the new claim is true for at most 2(n-1) points (126 at n=64, 254 at n=128). -/
theorem conv_claim_sound [Fintype K] (I : Finset ι) (n : ℕ) (s W : ι → ℕ → K) (v : K)
    (hv : v ≠ ∑ l ∈ I, ∑ z ∈ range n, W l z * s l z) (P' : K[X])
    (hd : P'.natDegree ≤ 2 * (n - 1)) (hc : P'.coeff (n - 1) = v) :
    frac (fun ζ : K => ∑ l ∈ I, ∑ z ∈ range n, (rev n (W l)).eval ζ * ζ ^ z * s l z = P'.eval ζ)
      ≤ (2 * (n - 1) : ℕ) / (Fintype.card K : ℝ) := by
  unfold frac
  gcongr
  have := agree_le (conv_claim_deg I n s W) hd fun e => hv (by rw [← hc, ← e, conv_claim_coeff])
  simp only [conv_claim_complete]
  convert this

/-- copy round: true q0 and sent q of degree <= 2, check (1-tau)q(0)+tau q(1)=v. -/
theorem copy_round [Fintype K] (τ v : K) (q0 q : K[X]) (h0 : q0.natDegree ≤ 2)
    (h1 : q.natDegree ≤ 2) (hv : v ≠ (1 - τ) * q0.eval 0 + τ * q0.eval 1)
    (hc : (1 - τ) * q.eval 0 + τ * q.eval 1 = v) :
    (univ.filter fun r => q.eval r = q0.eval r).card ≤ 2 :=
  agree_le h1 h0 fun e => hv (by rw [← hc, e])
end GeometricWeights

/-! ## One pass over the table -/
section TablePass
variable {K : Type} [CommRing K] {β μ : Type} [Fintype β] [Fintype μ]
noncomputable def eqw (r : β → K) (x : β → Bool) : K := ∏ j, if x j then r j else 1 - r j
/-- multilinear extension of g on the cube, at r -/
noncomputable def mle (g : (β → Bool) → K) (r : β → K) : K := ∑ x, g x * eqw r x

theorem mle_cube (g : (β → Bool) → K) (y : β → Bool) :
    mle g (fun j => if y j then 1 else 0) = g y := by
  rw [mle, sum_eq_single y]
  · rw [eqw, prod_eq_one, mul_one]; intro j _; cases y j <;> simp
  · intro x _ hx
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    rw [eqw, prod_eq_zero (mem_univ j), mul_zero]
    revert hj; cases x j <;> cases y j <;> simp
  · simp

/-- ONE table T: a vector v=T eq(r), independent of the client, serves every c; only the support
of c is read (t look-ups). -/
theorem table_lookup (T : μ → (β → Bool) → K) (r : β → K) :
    ∃ v : μ → K, (∀ m, v m = mle (T m) r) ∧ ∀ (c : μ → K) (Q : Finset μ), (∀ m ∉ Q, c m = 0) →
      mle (fun x => ∑ m, c m * T m x) r = ∑ m ∈ Q, c m * v m := by
  refine ⟨fun m => mle (T m) r, fun _ => rfl, fun c Q hQ => ?_⟩
  rw [sum_subset (subset_univ Q) fun m _ hm => by rw [hQ m hm, zero_mul]]
  simp only [mle, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

end TablePass

#print axioms frac_nonneg
#print axioms frac_pi
#print axioms frac_mono
#print axioms fit_small
#print axioms fit_iff
#print axioms lin_hash
#print axioms mf
#print axioms count_abstract
#print axioms poly_eq
#print axioms fit_glue
#print axioms column_test_count
#print axioms frac_markov
#print axioms mask_on
#print axioms column_test_eps1
#print axioms column_test_ext
#print axioms column_test_last_count
#print axioms column_test_last
#print axioms count_tight
#print axioms zk_row
#print axioms zk_view
#print axioms leafParams_eps1
#print axioms leafParams_last
#print axioms alive_zero_col
#print axioms rows_monomials
#print axioms conv_claim_coeff
#print axioms conv_claim_deg
#print axioms conv_claim_complete
#print axioms agree_le
#print axioms conv_claim_sound
#print axioms copy_round
#print axioms mle_cube
#print axioms table_lookup
end ColumnLeafSteps
