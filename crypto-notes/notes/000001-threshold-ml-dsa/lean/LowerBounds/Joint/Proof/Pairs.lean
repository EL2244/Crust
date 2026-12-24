import LowerBounds.Joint.Proof.PairsStars

/-! # Pairwise correlations: counting the variance

Each part of the nonce is hidden by at most two parties. -/

open Finset Function

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint.Pairs

open LowerBounds.Joint.Var

variable {S ε : Type*} [Fintype S] [DecidableEq S] [Fintype ε] [DecidableEq ε]
  {X : S → Type*} [∀ i, Fintype (X i)] {U : ε → Type*} [∀ e, Fintype (U e)] {R : Type*} {Q : ℤ}

namespace Model
variable (M : Model S ε X U R Q)

noncomputable def Yr (x : ∀ j, X j) : (∀ e, U e) → ℝ := fun u => M.Y x u
noncomputable def tr (i : S) (x : ∀ j, X j) : (∀ e, U e) → ℝ := fun u => M.t i x u
noncomputable def Zr (x : ∀ j, X j) : (∀ e, U e) → ℝ := fun u => M.Z x u
noncomputable def Φ (e : ε) (x : ∀ j, X j) (a : U e) : ℝ := (M.Z x (update M.u0 e a) : ℝ) - M.Z x M.u0
noncomputable def Ybar (x : ∀ j, X j) : ℝ := cE M.wu ∅ (M.Yr x) M.u0

theorem Yr_eq (x) : M.Yr x = ∑ i, M.tr i x + M.Zr x := by
  funext u; simp [Yr, tr, Zr, Z, Finset.sum_apply]

theorem dep_tr (i x) : Dep (univ.filter fun e => i ∈ M.ends e) (M.tr i x) :=
  dep_of_update _ _ fun e he u a => by
    simp only [tr, t, M.view_upd (by simpa using he)]

theorem tr0 (i) (x x' : ∀ j, X j) (h : x i = x' i) (u u') :
    cE M.wu ∅ (M.tr i x) u = cE M.wu ∅ (M.tr i x') u' := by
  have := product_dist M.hu (fun e => M.ρ e i x) (fun e => M.ρ e i x') (fun e φ => M.priv' e i x x' h φ)
    (fun r => (M.φ i (x i, r) : ℝ))
  simp only [cE_apply, tr, t, view, ← h]
  exact this

theorem tr1 (i e) (x x' : ∀ j, X j) (h : x i = x' i) (u u' : ∀ e, U e)
    (hr : M.ρ e i x (u e) = M.ρ e i x' (u' e)) :
    c1 M.wu e (M.tr i x) u = c1 M.wu e (M.tr i x') u' := by
  have := product_dist M.hu (fun e' a => if e' = e then M.ρ e i x (u e) else M.ρ e' i x a)
    (fun e' a => if e' = e then M.ρ e i x (u e) else M.ρ e' i x' a)
    (fun e' φ => by
      by_cases he : e' = e
      · simp [he]
      · simpa [he] using M.priv' e' i x x' h φ)
    (fun r => (M.φ i (x i, r) : ℝ))
  simp only [c1_apply, Pi.sub_apply]
  rw [M.tr0 i x x' h u u']
  congr 1
  simp only [cE_apply, tr, t, view, ← h]
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) (this.trans (Finset.sum_congr rfl fun v _ => ?_))
  · congr 4; funext e'
    by_cases he : e' = e
    · subst he; simp [pc]
    · simp [pc, he]
  · congr 4; funext e'
    by_cases he : e' = e
    · subst he; simp [pc, hr]
    · simp [pc, he]

theorem hi_tr (i) (x x' : ∀ j, X j) (u u') (h : M.view i x u = M.view i x' u') :
    hi M.wu (M.tr i x) u = hi M.wu (M.tr i x') u' := by
  have h1 : x i = x' i := congrArg Prod.fst h
  have h2 : ∀ e, M.ρ e i x (u e) = M.ρ e i x' (u' e) := fun e => congrFun (congrArg Prod.snd h) e
  simp only [hi_apply, Pi.sub_apply, Finset.sum_apply]
  rw [M.tr0 i x x' h1 u u', Finset.sum_congr rfl fun e _ => M.tr1 i e x x' h1 u u' (h2 e)]
  simp only [tr, t, h]

theorem hi_orth (x) {i j : S} (hij : i ≠ j) :
    form M.wu (hi M.wu (M.tr i x)) (hi M.wu (M.tr j x)) = 0 := by
  refine orth M.hu (dep_hi (M.dep_tr i x)) (dep_hi (M.dep_tr j x)) ?_
  by_cases hc : ∃ e, i ∈ M.ends e ∧ j ∈ M.ends e
  · obtain ⟨e, he⟩ := hc
    have : (univ.filter fun e => j ∈ M.ends e) ∩ (univ.filter fun e => i ∈ M.ends e) = {e} := by
      ext e'
      simp only [mem_inter, mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => M.simple e' e i j h.2 he.1 h.1 he.2 hij, fun h => h ▸ ⟨he.2, he.1⟩⟩
    rw [this, e1_hi M.hu]
  · have : (univ.filter fun e => j ∈ M.ends e) ∩ (univ.filter fun e => i ∈ M.ends e) = ∅ := by
      ext e'
      simp only [mem_inter, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      exact fun h => hc ⟨e', h.2, h.1⟩
    rw [this, e0_hi M.hu]

variable {M} {lo wd : ℝ} (hI : ∀ x u, lo ≤ M.Y x u ∧ M.Y x u ≤ lo + wd) (hq : 4 * wd < Q)
include hI hq

theorem Zr_eq (x) : M.Zr x = (fun _ => (M.Z x M.u0 : ℝ)) + ∑ e, fun u : ∀ e, U e => M.Φ e x (u e) := by
  funext u
  simp only [Zr, Φ, Pi.add_apply, Finset.sum_apply]
  exact (Zadd hI hq x).2 M.u0 u

theorem Φx {h : S} {e : ε} (he : h ∉ M.ends e) (x k a) : M.Φ e (update x h k) a = M.Φ e x a := by
  have := ZX hI hq he x k a (M.u0 e)
  simpa [Φ] using this

omit hI hq in
theorem depΦ (e x) : Dep {e} (fun u : ∀ e, U e => M.Φ e x (u e)) := fun u u' h => by
  simp only [h e (mem_singleton_self e)]

theorem hi_Y (x) : hi M.wu (M.Yr x) = ∑ i, hi M.wu (M.tr i x) := by
  rw [Yr_eq, map_add, map_sum, Zr_eq hI hq, map_add, map_sum, hi_const M.hu (fun _ _ _ => rfl),
    Finset.sum_eq_zero fun e _ => hi_single M.hu (depΦ e x)]
  simp

theorem c1_Z (e x u) : c1 M.wu e (M.Zr x) u = M.Φ e x (u e) - ∑ v, pw M.wu v * M.Φ e x (v e) := by
  rw [Zr_eq hI hq, map_add, map_sum, c1_of_dep (F := ∅) (fun _ _ _ => rfl) (by simp), Finset.sum_eq_single e,
    c1_apply, cE_self M.hu (depΦ e x)]
  · simp [cE_apply, pc]
  · intro b _ hb; exact c1_of_dep (depΦ b x) (by simpa using hb.symm)
  · simp

theorem c1_Y {h : S} {e : ε} (he : h ∉ M.ends e) (x k u u')
    (hv : ∀ i, i ≠ h → M.view i x u = M.view i (update x h k) u') :
    c1 M.wu e (M.Yr x) u = c1 M.wu e (M.Yr (update x h k)) u' := by
  simp only [Yr_eq, map_add, map_sum, Pi.add_apply, Finset.sum_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ M.ends e
    · have := hv i (fun hh => he (hh ▸ hi))
      exact M.tr1 i e _ _ (congrArg Prod.fst this) u u' (congrFun (congrArg Prod.snd this) e)
    · rw [c1_of_dep (M.dep_tr i x) (by simpa using hi), c1_of_dep (M.dep_tr i _) (by simpa using hi)]; rfl
  · rw [c1_Z hI hq, c1_Z hI hq]
    simp only [Φx hI hq he]
    congr 1
    unfold Φ
    rw [Zeq hI hq x (update M.u0 e (u e)) (update M.u0 e (u' e))]
    intro i
    by_cases hi : i ∈ M.ends e
    · refine Prod.ext rfl ?_
      funext e'
      simp only [view]
      by_cases hee : e' = e
      · subst hee
        simp only [update_self]
        have := congrFun (congrArg Prod.snd (hv i (fun hh => he (hh ▸ hi)))) e'
        simp only [view] at this
        rw [this, M.reads _ i _ h he]
      · rw [update_of_ne hee, update_of_ne hee]
    · rw [M.view_upd hi, M.view_upd hi]

theorem Ybar_order : OrderLe (avg M.wx) univ 2 M.Ybar := by
  have hk : ∀ x, ∃ k : ℤ, M.Z x M.u0 + ∑ i, ∑ j ∈ univ.erase i, M.P i j x M.u0 = Q * k := fun x => M.Zcong x M.u0
  choose k hk using hk
  refine no_wrap M.hx (α := (S × S) ⊕ (ε ⊕ S)) 2 Q lo wd M.Ybar ?_
    (Sum.elim (fun p => {p.1, p.2}) (Sum.elim M.ends fun i => {i})) ?_
    (Sum.elim (fun p x => if p.2 ≠ p.1 then -(M.P p.1 p.2 x M.u0 : ℝ) else 0)
      (Sum.elim (fun e x => ∑ v, pw M.wu v * M.Φ e x (v e)) fun i x => cE M.wu ∅ (M.tr i x) M.u0)) ?_ k ?_
    (by linarith)
  · intro x
    simp only [Ybar, cE_apply, Yr]
    have h1 := pw_sum M.hu
    constructor
    · calc lo = ∑ v, pw M.wu v * lo := by rw [← Finset.sum_mul, h1, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hI _ _).1 (pw_nonneg M.hu v)
    · calc _ ≤ ∑ v, pw M.wu v * (lo + wd) :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hI _ _).2 (pw_nonneg M.hu v)
        _ = _ := by rw [← Finset.sum_mul, h1, one_mul]
  · rintro (p | e | i)
    · exact Finset.card_le_two
    · exact M.card_ends e
    · simp
  · rintro (p | e | i) j hj x b
    · simp only [Sum.elim_inl, mem_insert, mem_singleton, not_or] at hj ⊢
      split_ifs with hp
      · rw [M.P_updx hp hj.1 hj.2]
      · rfl
    · simp only [Sum.elim_inr, Sum.elim_inl] at hj ⊢
      simp only [Φx hI hq hj]
    · simp only [Sum.elim_inr, mem_singleton] at hj ⊢
      exact M.tr0 i _ _ (update_of_ne (Ne.symm hj) _ _) _ _
  · intro x
    have h1 : (M.Z x M.u0 : ℝ) + ∑ i, ∑ j ∈ univ.erase i, (M.P i j x M.u0 : ℝ) = Q * k x := by
      exact_mod_cast hk x
    have h2 : ∑ p : S × S, (if p.2 ≠ p.1 then -(M.P p.1 p.2 x M.u0 : ℝ) else 0) =
        -∑ i, ∑ j ∈ univ.erase i, (M.P i j x M.u0 : ℝ) := by
      rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter, Finset.filter_ne', Finset.sum_neg_distrib]
    have h3 : M.Ybar x = ∑ i, cE M.wu ∅ (M.tr i x) M.u0 +
        (M.Z x M.u0 + ∑ e, ∑ v, pw M.wu v * M.Φ e x (v e)) := by
      rw [Ybar, Yr_eq, map_add, map_sum, Zr_eq hI hq, map_add, map_sum,
        cE_self M.hu (G := ∅) (f := fun _ => (M.Z x M.u0 : ℝ)) (fun _ _ _ => rfl)]
      simp only [Pi.add_apply, Finset.sum_apply]
      rfl
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [h2, h3]; linarith

theorem decomp (x u) : (M.Y x u : ℝ) = M.Ybar x + ∑ i, hi M.wu (M.tr i x) u + ∑ e, c1 M.wu e (M.Yr x) u := by
  have := congrFun (hi_Y hI hq x) u
  rw [hi_apply] at this
  simp only [Pi.sub_apply, Finset.sum_apply] at this
  rw [dep_cE ∅ (M.Yr x) u M.u0 (by simp)] at this
  simp only [Ybar]; simp only [Yr] at this ⊢; linarith

theorem V_le (h : S) : M.V h ≤ ∑ x, pw M.wx x * ((M.Ybar x - avg M.wx h M.Ybar x) ^ 2 +
    form M.wu (hi M.wu (M.tr h x)) (hi M.wu (M.tr h x)) +
    ∑ e ∈ univ.filter (fun e => h ∈ M.ends e), form M.wu (c1 M.wu e (M.Yr x)) (c1 M.wu e (M.Yr x))) := by
  refine le_trans (condVar_le M.W (fun ω => mul_nonneg (pw_nonneg M.hx _) (pw_nonneg M.hu _)) _ _
    (fun ω => avg M.wx h M.Ybar ω.1 + ∑ i ∈ univ.erase h, hi M.wu (M.tr i ω.1) ω.2 +
      ∑ e ∈ univ.filter (fun e => ¬ h ∈ M.ends e), c1 M.wu e (M.Yr ω.1) ω.2) ?_) (le_of_eq ?_)
  · rintro ⟨x, u⟩ ⟨x', u'⟩ hv
    have hv' : ∀ i, i ≠ h → M.view i x u = M.view i x' u' := fun i hi => congrFun hv ⟨i, hi⟩
    have hx : x' = update x h (x' h) :=
      eq_update_of_others (funext fun i => congrArg Prod.fst (hv' i.1 i.2))
    simp only
    congr 1
    · congr 1
      · rw [hx, avg_indep]
      · exact Finset.sum_congr rfl fun i hi => M.hi_tr i _ _ _ _ (hv' i (ne_of_mem_erase hi))
    · refine Finset.sum_congr rfl fun e he => ?_
      rw [hx] at hv' ⊢
      exact c1_Y hI hq (by simpa using he) _ _ _ _ hv'
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← norm_split M.hu _ _ (e0_hi M.hu _) (fun e => e1_hi M.hu e _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [W]
    rw [decomp hI hq x u, ← Finset.add_sum_erase _ _ (mem_univ h),
      ← Finset.sum_filter_add_sum_filter_not univ (fun e => h ∈ M.ends e)]
    ring

theorem total (c : ℝ) : ∑ ω, M.W ω * ((M.Y ω.1 ω.2 : ℝ) - c) ^ 2 = ∑ x, pw M.wx x * ((M.Ybar x - c) ^ 2 +
    ∑ i, form M.wu (hi M.wu (M.tr i x)) (hi M.wu (M.tr i x)) +
    ∑ e, form M.wu (c1 M.wu e (M.Yr x)) (c1 M.wu e (M.Yr x))) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← norm_sum univ _ fun a _ b _ hab => M.hi_orth x hab, ← hi_Y hI hq,
    ← norm_split M.hu _ _ (e0_hi M.hu _) (fun e => e1_hi M.hu e _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [W]
  rw [decomp hI hq x u, hi_Y hI hq, Finset.sum_apply]
  ring

theorem sum_V_le (c : ℝ) : ∑ h, M.V h ≤ 2 * ∑ ω, M.W ω * ((M.Y ω.1 ω.2 : ℝ) - c) ^ 2 := by
  have P := proj_avg M.hu
  refine le_trans (Finset.sum_le_sum fun h _ => V_le hI hq h) ?_
  rw [total hI hq]
  have l1 := order_bound_avg M.hx 2 M.Ybar (Ybar_order hI hq) c
  have l2 : ∀ x, ∑ h, (form M.wu (hi M.wu (M.tr h x)) (hi M.wu (M.tr h x)) +
      ∑ e ∈ univ.filter (fun e => h ∈ M.ends e), form M.wu (c1 M.wu e (M.Yr x)) (c1 M.wu e (M.Yr x))) ≤
      2 * (∑ i, form M.wu (hi M.wu (M.tr i x)) (hi M.wu (M.tr i x)) +
        ∑ e, form M.wu (c1 M.wu e (M.Yr x)) (c1 M.wu e (M.Yr x))) := by
    intro x
    rw [Finset.sum_add_distrib]
    have a1 : 0 ≤ ∑ i, form M.wu (hi M.wu (M.tr i x)) (hi M.wu (M.tr i x)) := Finset.sum_nonneg fun _ _ => P.pos _
    have a2 : ∑ h, ∑ e ∈ univ.filter (fun e => h ∈ M.ends e), form M.wu (c1 M.wu e (M.Yr x)) (c1 M.wu e (M.Yr x)) ≤
        2 * ∑ e, form M.wu (c1 M.wu e (M.Yr x)) (c1 M.wu e (M.Yr x)) := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast M.card_ends e) (P.pos _)
    linarith
  have l3 := Finset.sum_le_sum fun x (_ : x ∈ univ) => mul_le_mul_of_nonneg_left (l2 x) (pw_nonneg M.hx x)
  simp only [add_assoc, mul_add, Finset.sum_add_distrib, Finset.mul_sum] at l1 l3 ⊢
  rw [Finset.sum_comm (s := (univ : Finset S)) (f := fun h x => pw M.wx x * form M.wu (hi M.wu (M.tr h x)) (hi M.wu (M.tr h x))),
    Finset.sum_comm (s := (univ : Finset S)) (f := fun h x => ∑ e ∈ univ.filter (fun e => h ∈ M.ends e),
      pw M.wx x * form M.wu (c1 M.wu e (M.Yr x)) (c1 M.wu e (M.Yr x)))]
  simp only [mul_left_comm (pw M.wx _) (2 : ℝ)] at l3
  push_cast at l1
  linarith

end Model

end LowerBounds.Joint.Pairs

namespace LowerBounds.Joint

theorem claimPairwise : ClaimPairwise := by
  intro ι E _ _ _ _ X _ U _ R C q W c Y y hY hW hq
  obtain ⟨a, ha⟩ := hW
  let M : Pairs.Model ι E X U R q :=
    { wx := C.seeds.p, wu := C.coins.p, hx := C.seeds.isDist, hu := C.coins.isDist, pos := C.coins_pos
      ends := C.ends, card_ends := C.two, simple := C.one_edge, ρ := C.out, reads := C.reads_ends
      silent := C.silent, priv := C.hides_seed, y := y, Y := fun x u => Y (x, u), cong := fun x u => hY (x, u) }
  exact Pairs.Model.sum_V_le (M := M) (lo := a) (wd := W) (fun x u => ha (x, u)) hq c

end LowerBounds.Joint
