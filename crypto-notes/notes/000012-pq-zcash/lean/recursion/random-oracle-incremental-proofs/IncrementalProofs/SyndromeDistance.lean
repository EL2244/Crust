import IncrementalProofs.MultilinearTables
/-! The syndrome distance bound, the line lemma and its fold form. -/
open Classical Finset
namespace IncrementalProofs
variable {K : Type} [Field K] {Y : Type} [Fintype Y]

/-- number of rows that differ -/
noncomputable def hd {V : Type} (u v : Y → V) : ℕ := (univ.filter fun y => u y ≠ v y).card

theorem hd_mono {V V' : Type} {u v : Y → V} {u' v' : Y → V'} (h : ∀ y, u' y = v' y → u y = v y) :
    hd u v ≤ hd u' v' := by
  unfold hd; apply card_le_card; intro y; simp only [mem_filter, mem_univ, true_and]
  exact fun a b => a (h y b)
theorem hd_comm {V : Type} (u v : Y → V) : hd u v = hd v u :=
  le_antisymm (hd_mono fun _ h => h.symm) (hd_mono fun _ h => h.symm)
theorem hd_tri' {V V1 V2 : Type} {u v : Y → V} {a b : Y → V1} {c d : Y → V2}
    (h : ∀ y, a y = b y → c y = d y → u y = v y) : hd u v ≤ hd a b + hd c d := by
  unfold hd; refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro y; simp only [mem_filter, mem_univ, true_and, mem_union]
  intro hy; by_contra hn; push Not at hn; exact hy (h y hn.1 hn.2)
theorem hd_tri {V : Type} (u v w : Y → V) : hd u w ≤ hd u v + hd v w :=
  hd_tri' fun _ a b => a.trans b
theorem hd_self {V : Type} (u : Y → V) : hd u u = 0 := by simp [hd]

variable {V : Type} [AddCommGroup V] [Module K V]

/-- syn(u)_b = sum_y <y>^b u(y), b < Del -/
def syn (α : Y → K) (Del : ℕ) (V : Type) [AddCommGroup V] [Module K V] :
    (Y → V) →ₗ[K] (Fin Del → V) where
  toFun u b := ∑ y, α y ^ (b : ℕ) • u y
  map_add' u v := by funext b; simp [sum_add_distrib]
  map_smul' c u := by funext b; simp [smul_sum, smul_comm c]

theorem syn_apply (α : Y → K) (Del : ℕ) (u : Y → V) (b : Fin Del) :
    syn α Del V u b = ∑ y, α y ^ (b : ℕ) • u y := rfl

/-- u ≠ 0 with syn u = 0 has more than Del nonzero rows -/
theorem syn_dist {α : Y → K} (hα : Function.Injective α) {Del : ℕ} {u : Y → V}
    (hu : u ≠ 0) (h : syn α Del V u = 0) : Del < hd u 0 := by
  by_contra hn
  push Not at hn
  obtain ⟨y0, hy0⟩ := Function.ne_iff.1 hu
  set S := univ.filter fun y => u y ≠ (0 : Y → V) y with hS
  have hm : y0 ∈ S := by simpa [hS] using hy0
  set p : Polynomial K := ∏ y ∈ S.erase y0, (Polynomial.X - Polynomial.C (α y)) with hp
  have hdeg : p.natDegree < Del := by
    rw [hp, Polynomial.natDegree_finsetProd_X_sub_C_eq_card, card_erase_of_mem hm]
    have : 0 < S.card := card_pos.2 ⟨_, hm⟩
    have : S.card ≤ Del := hn
    omega
  have h1 : ∑ y, p.eval (α y) • u y = 0 := by
    have : ∀ y, p.eval (α y) • u y = ∑ b : Fin Del, p.coeff b • (α y ^ (b : ℕ) • u y) := by
      intro y
      rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_range, sum_smul]
      simp [mul_smul]
    simp_rw [this]
    rw [sum_comm]
    refine sum_eq_zero fun b _ => ?_
    rw [← smul_sum, ← syn_apply, h]; simp
  rw [sum_eq_single y0] at h1
  · have : p.eval (α y0) ≠ 0 := by
      rw [hp, Polynomial.eval_prod]
      refine prod_ne_zero_iff.2 fun y hy => ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      exact fun e => (mem_erase.1 hy).1 (hα e).symm
    exact hy0 ((smul_eq_zero.1 h1).resolve_left this)
  · intro y _ hy
    by_cases hz : u y = 0
    · simp [hz]
    · have : p.eval (α y) = 0 := by
        rw [hp, Polynomial.eval_prod]
        exact prod_eq_zero (i := y) (by simp [hS, hy, hz]) (by simp)
      simp [this]
  · simp

/-- a linear checksum of distance > Del -/
def Dist {T : Type} [AddCommGroup T] [Module K T] (s : (Y → V) →ₗ[K] T) (Del : ℕ) : Prop :=
  ∀ u v, s u = s v → hd u v ≤ Del → u = v

theorem syn_Dist {α : Y → K} (hα : Function.Injective α) (Del : ℕ) : Dist (syn α Del V) Del := by
  intro u v h hd'
  by_contra hn
  have := syn_dist hα (Del := Del) (sub_ne_zero.2 hn) (by rw [map_sub, h, sub_self])
  have h2 : hd (u - v) 0 ≤ hd u v := hd_mono fun y hy => by simp [hy]
  omega

theorem row_two {a b : V} {c1 c2 : K} (hc : c1 ≠ c2) (h1 : (1 - c1) • a + c1 • b = 0)
    (h2 : (1 - c2) • a + c2 • b = 0) : a = 0 ∧ b = 0 := by
  have h3 : (c1 - c2) • (b - a) = 0 := by
    have : (c1 - c2) • (b - a) = ((1 - c1) • a + c1 • b) - ((1 - c2) • a + c2 • b) := by module
    rw [this, h1, h2, sub_self]
  have h4 : b = a := sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hc))
  subst h4
  have : b = 0 := by rw [← h1]; module
  exact ⟨this, this⟩

/-- the line lemma, for any linear checksum of distance > Del -/
theorem line_lemma {T : Type} [AddCommGroup T] [Module K T] {s : (Y → V) →ₗ[K] T} {Del e : ℕ}
    (hs : Dist s Del) (he : 3 * e ≤ Del) (u0 u1 : Y → V) (χ0 χ1 : T)
    (H : ¬ ∃ g0 g1, s g0 = χ0 ∧ s g1 = χ1 ∧
      hd (fun y => (g0 y, g1 y)) (fun y => (u0 y, u1 y)) ≤ e)
    (Ex : Finset K) (hEx : ∀ c ∈ Ex, ∃ g, s g = (1 - c) • χ0 + c • χ1 ∧
      hd g ((1 - c) • u0 + c • u1) ≤ e) : Ex.card ≤ e + 1 := by
  by_contra hn
  push Not at hn
  obtain ⟨c1, h1, c2, h2, hc⟩ := one_lt_card.1 (by omega : 1 < Ex.card)
  obtain ⟨g, hg, dg⟩ := hEx c1 h1
  obtain ⟨g', hg', dg'⟩ := hEx c2 h2
  have hc' : c2 - c1 ≠ 0 := sub_ne_zero.2 hc.symm
  obtain ⟨t, ht⟩ : ∃ t : Y → V, t = (c2 - c1)⁻¹ • (g' - g) := ⟨_, rfl⟩
  have ht' : g' = g + (c2 - c1) • t := by rw [ht, smul_smul, mul_inv_cancel₀ hc']; module
  have hst : s t = χ1 - χ0 := by
    rw [ht, map_smul, map_sub, hg, hg']
    have : (1 - c2) • χ0 + c2 • χ1 - ((1 - c1) • χ0 + c1 • χ1) = (c2 - c1) • (χ1 - χ0) := by module
    rw [this, smul_smul, inv_mul_cancel₀ hc', one_smul]
  obtain ⟨g0, hg0⟩ : ∃ g0, g0 = g - c1 • t := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g1, g1 = g0 + t := ⟨_, rfl⟩
  have s0 : s g0 = χ0 := by rw [hg0, map_sub, map_smul, hg, hst]; module
  have s1 : s g1 = χ1 := by rw [hg1, map_add, s0, hst]; module
  have e1 : g = (1 - c1) • g0 + c1 • g1 := by rw [hg1, hg0]; module
  have e2 : g' = (1 - c2) • g0 + c2 • g1 := by rw [ht', hg1, hg0]; module
  have key : ∀ y (a b : K), a ≠ b → ((1 - a) • g0 + a • g1) y = ((1 - a) • u0 + a • u1) y →
      ((1 - b) • g0 + b • g1) y = ((1 - b) • u0 + b • u1) y → (g0 y, g1 y) = (u0 y, u1 y) := by
    intro y a b hab p q
    simp only [Pi.add_apply, Pi.smul_apply] at p q
    have := row_two (a := g0 y - u0 y) (b := g1 y - u1 y) hab
      (by rw [← sub_eq_zero.2 p]; module) (by rw [← sub_eq_zero.2 q]; module)
    rw [sub_eq_zero.1 this.1, sub_eq_zero.1 this.2]
  have hN1 : e < hd (fun y => (g0 y, g1 y)) (fun y => (u0 y, u1 y)) := by
    by_contra hh; exact H ⟨g0, g1, s0, s1, not_lt.1 hh⟩
  have hN2 : hd (fun y => (g0 y, g1 y)) (fun y => (u0 y, u1 y)) ≤ e + e := by
    rw [e1] at dg; rw [e2] at dg'
    exact (hd_tri' fun y p q => key y c1 c2 hc p q).trans (add_le_add dg dg')
  have near : ∀ c ∈ Ex, hd ((1 - c) • g0 + c • g1) ((1 - c) • u0 + c • u1) ≤ e := by
    intro c hcx
    obtain ⟨w, hw, dw⟩ := hEx c hcx
    have a1 : hd ((1 - c) • u0 + c • u1) ((1 - c) • g0 + c • g1) ≤
        hd (fun y => (g0 y, g1 y)) (fun y => (u0 y, u1 y)) := hd_mono fun y hy => by
      simp only [Prod.mk.injEq] at hy; simp [hy.1, hy.2]
    have a2 := hd_tri w ((1 - c) • u0 + c • u1) ((1 - c) • g0 + c • g1)
    have : w = (1 - c) • g0 + c • g1 := hs _ _ (by simp [hw, s0, s1]) (by omega)
    rwa [← this]
  unfold hd at near
  set S := univ.filter fun y => (g0 y, g1 y) ≠ (u0 y, u1 y) with hS
  have hN1' : e < S.card := by unfold hd at hN1; convert hN1
  let Z : K → Finset Y := fun c =>
    S.filter fun y => ((1 - c) • g0 + c • g1) y = ((1 - c) • u0 + c • u1) y
  have hZ : ∀ c ∈ Ex, S.card - e ≤ (Z c).card := by
    intro c hcx
    have a := near c hcx
    have b := card_filter_add_card_filter_not (s := S)
      (fun y => ((1 - c) • g0 + c • g1) y = ((1 - c) • u0 + c • u1) y)
    have d : (S.filter fun y => ¬ ((1 - c) • g0 + c • g1) y = ((1 - c) • u0 + c • u1) y).card ≤
        (univ.filter fun y => ((1 - c) • g0 + c • g1) y ≠ ((1 - c) • u0 + c • u1) y).card :=
      card_le_card (filter_subset_filter _ (subset_univ _))
    simp only [Z]; omega
  have hdis : (Ex : Set K).PairwiseDisjoint Z := by
    intro a _ b _ hab
    refine disjoint_left.2 fun y ha hb => ?_
    have ha := mem_filter.1 ha
    exact (mem_filter.1 ha.1).2 (key y a b hab ha.2 (mem_filter.1 hb).2)
  have t1 : (Ex.biUnion Z).card ≤ S.card :=
    card_le_card (biUnion_subset.2 fun c _ => filter_subset _ _)
  rw [card_biUnion hdis] at t1
  have t2 := card_nsmul_le_sum Ex (fun c => (Z c).card) _ hZ
  obtain ⟨p, hp⟩ : ∃ p, S.card = e + 1 + p := ⟨S.card - (e + 1), by omega⟩
  have : S.card - e = p + 1 := by omega
  rw [this, smul_eq_mul] at t2
  nlinarith

/-- k fresh coins in K, each its own round, keep Q off Bad sets of measure ≤ ε -/
def Fresh [Fintype K] (ε : ℝ) : (k : ℕ) → ((Fin k → K) → Prop) → Prop
  | 0, Q => Q Fin.elim0
  | k+1, Q => dens (fun x : K => ¬ Fresh ε k (fun c => Q (Fin.cons x c))) ≤ ε

/-- slices as columns -/
def cols {T : Type} [AddCommGroup T] [Module K T] (s : (Y → V) →ₗ[K] T) (J : Type) :
    (Y → J → V) →ₗ[K] (J → T) where
  toFun u j := s (fun y => u y j)
  map_add' u v := by funext j; exact s.map_add _ _
  map_smul' c u := by funext j; exact s.map_smul c _

theorem Dist.cols {T : Type} [AddCommGroup T] [Module K T] {s : (Y → V) →ₗ[K] T} {Del : ℕ}
    (hs : Dist s Del) (J : Type) : Dist (cols s J) Del := by
  intro u v h hd'
  funext y j
  exact congrFun (hs (fun y => u y j) (fun y => v y j) (congrFun h j)
    ((hd_mono fun y hy => by simp [hy]).trans hd')) y

/-- the line lemma at each of the k fold coins (the unfolded slices are columns) -/
theorem fold_lemma [Fintype K] {T : Type} [AddCommGroup T] [Module K T] {s : (Y → V) →ₗ[K] T}
    {Del e : ℕ} (hs : Dist s Del) (he : 3 * e ≤ Del) {ε : ℝ}
    (hε : ((e + 1 : ℕ) : ℝ) / Fintype.card K ≤ ε) :
    ∀ (k : ℕ) (f : Y → (Fin k → Bool) → V) (χ : (Fin k → Bool) → T),
      (¬ ∃ g, cols s _ g = χ ∧ hd g f ≤ e) →
      Fresh ε k (fun c : Fin k → K => ¬ ∃ g, s g = ext χ c ∧ hd g (fun y => ext (f y) c) ≤ e)
  | 0, f, χ, H => by
      rintro ⟨g, h1, h2⟩
      refine H ⟨fun y _ => g y, funext fun j => ?_, le_trans (hd_mono fun y hy => ?_) h2⟩
      · rw [ext_zero_dim _ _ j] at h1; exact h1
      · funext j; rw [ext_zero_dim _ _ j] at hy; exact hy
  | k+1, f, χ, H => by
      let u0 : Y → (Fin k → Bool) → V := fun y j => f y (Fin.cons false j)
      let u1 : Y → (Fin k → Bool) → V := fun y j => f y (Fin.cons true j)
      let χ0 : (Fin k → Bool) → T := fun j => χ (Fin.cons false j)
      let χ1 : (Fin k → Bool) → T := fun j => χ (Fin.cons true j)
      let Ex : Finset K := univ.filter fun c => ∃ g, cols s _ g = (1 - c) • χ0 + c • χ1 ∧
        hd g ((1 - c) • u0 + c • u1) ≤ e
      have hEx : Ex.card ≤ e + 1 := by
        refine line_lemma (hs.cols _) he u0 u1 χ0 χ1 ?_ Ex (fun c hc => (mem_filter.1 hc).2)
        rintro ⟨g0, g1, a0, a1, a2⟩
        refine H ⟨fun y j => if j 0 then g1 y (Fin.tail j) else g0 y (Fin.tail j), ?_,
          le_trans (hd_mono fun y hy => ?_) a2⟩
        · funext j
          have b0 := congrFun a0 (Fin.tail j)
          have b1 := congrFun a1 (Fin.tail j)
          rw [← Fin.cons_self_tail j]
          cases j 0
          · exact b0
          · exact b1
        · funext j
          simp only [Prod.mk.injEq] at hy
          rw [← Fin.cons_self_tail j]
          cases j 0
          · exact congrFun hy.1 _
          · exact congrFun hy.2 _
      refine (dens_le_card Ex fun c hc => ?_).trans (le_trans (by gcongr) hε)
      by_contra hn
      apply hc
      simp only [ext_cons]
      refine fold_lemma hs he hε k (fun y => fold1 c (f y)) (fold1 c χ) fun h => hn ?_
      exact mem_filter.2 ⟨mem_univ _, h⟩

example : Dist (syn (fun y : ZMod 7 => haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩; (y.val : ℚ)) 3 ℚ) 3 :=
  syn_Dist (fun a b h => ZMod.val_injective 7 (by exact_mod_cast h)) 3

#print axioms syn_dist
#print axioms line_lemma
#print axioms fold_lemma
end IncrementalProofs
