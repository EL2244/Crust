import QuantumRewinding.ExtractorGames
/-! The games of the name bound and the cancelling sum. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

namespace Par
open Classical
variable {M : Data} {P : Par M}
theorem Hyp.ev_V (hP : P.Hyp) (h : M.Hyp) (ω : Sup M) (φ : M.Hs) :
    ∑ u, ev ((P.run u).V ω) (pj (M.hasI u) φ) = ev ((P.rdP (labS ω)).pull (P.Q ω)) φ := by
  rw [Finset.sum_eq_single (M.child (labS ω)) (fun u _ ne => by rw [hP.Vc_eq, if_neg ne.symm, ev_zero]) (by simp),
    hP.Vc_eq, if_pos rfl, ← pull_sand _ (hP.Q_proj ω), ev_sandwich (pj_proj _).sym, ev_sandwich (pj_proj _).sym,
    ← Module.End.mul_apply, pj_mul_of fun b hb => (h.hasL_child hb).1]
theorem top_iff {t : M.Rec × M.Slot × M.Cont} {b : M.Bs} : M.hasL (.inr t) b ↔
    M.acc b ∧ (M.rc b.1 (M.dep b.1), M.sl b.1 (M.dep b.1), M.ct b.1 (M.dep b.1)) = t := by
  refine and_congr_right' ⟨fun ⟨j, hj, e⟩ => ?_, fun e => ⟨_, le_rfl, by rw [Data.lab, if_neg (lt_irrefl _), e]⟩⟩
  unfold Data.lab at e; split_ifs at e with l
  obtain rfl : j = M.dep b.1 := by omega
  exact Sum.inr.inj e
/-- Σ_u ⟨E↑_u⟩ = ⟨Π⟩ + Σ_λ ⟨E_λ⟩ over read labels. -/
theorem Hyp.cancel_up (hP : P.Hyp) (h : M.Hyp) (φ : M.Hs) :
    ∑ u, ∑ ω, ev ((P.run u).V ω) (pj (M.hasI u) φ) = ∑ l, ev (P.El l) φ + ‖pj M.acc φ‖ ^ 2 := by
  rw [Finset.sum_comm]
  simp only [hP.ev_V h, Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [El, Prog.ev_pull, ev_sum]
    refine (Prog.ex_sum univ (P.rdP (.inl l)) (fun Ω _ x => ev (P.Q (.inl (l, Ω))) x) φ).symm.trans ?_
    congr 1; funext _ x
    simp only [Q, apply_ite (ev · x), ev_zero, Finset.sum_ite_mem, univ_inter]
  · have e : ∀ x : (M.Rec × M.Slot × M.Cont) × M.Body, ev ((P.rdP (labS (.inr x))).pull (P.Q (.inr x))) φ
        = ‖pj (fun b => M.hasL (.inr x.1) b ∧ M.bd b.1 = x.2) φ‖ ^ 2 := fun x => by
      rw [Prog.ev_pull]
      refine (Prog.ex_one _ _ _ _).trans ?_
      rw [(hP.Q_proj _).ev_eq, Q, ← comp_apply, iota_inter, comp_apply, iota_norm, ← Module.End.mul_apply,
        pj_mul_of' fun b hb => hb.1]
    have uq : ∀ (x x' : (M.Rec × M.Slot × M.Cont) × M.Body) b, (M.hasL (.inr x.1) b ∧ M.bd b.1 = x.2) →
        (M.hasL (.inr x'.1) b ∧ M.bd b.1 = x'.2) → x = x' := fun x x' b k k' =>
      Prod.ext ((top_iff.1 k.1).2.symm.trans (top_iff.1 k'.1).2) (k.2.symm.trans k'.2)
    simp only [e]
    rw [← (pj_orth uq).norm_sum, pj_sum _ fun x _ x' _ => uq x x', pj_congr (q := M.acc) fun b =>
      ⟨fun ⟨_, _, k⟩ => k.1.1, fun k => ⟨(_, _), mem_univ _, top_iff.2 ⟨k, rfl⟩, rfl⟩⟩]
theorem Hyp.cancel_own (hP : P.Hyp) (h : M.Hyp) (φ : M.Hs) : ∑ u, ev (P.Own u) (pj (M.hasI u) φ)
    = ∑ l, ev (P.El l) φ + ∑ l : M.RL, ev (P.FR l.1) (pj (M.hasL (.inl l)) φ) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_fiberwise univ M.owner]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Own, ev_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  obtain rfl := (mem_filter.1 hl).2
  have e : pj (M.hasL (.inl l)) (pj (M.hasI (M.owner l)) φ) = pj (M.hasL (.inl l)) φ :=
    LinearMap.congr_fun (pj_mul_of fun b hb => (h.hasL_owner hb).1) φ
  rw [ev_add, El, ← pull_sand _ (hP.Y_proj l)]
  simp only [ev_sandwich (pj_proj (M.hasL (.inl l))).sym, e]

variable (P) in
/-- The test-site game, times r̄: Test after measuring the content, and Test without measuring it. -/
def nameT1 (φ : M.Hs) : ℝ := ∑ β : M.TS, ∑ R, ev (P.FT β) (pj (M.hasI (M.low β.1 0, β.2, R)) φ)
variable (P) in
def nameT2 (φ : M.Hs) : ℝ := ∑ β, ev (P.FT β) φ
variable (P) in
/-- The two games at read sites, times d: nothing, R, then R and R' measured. -/
def nameR0 (φ : M.Hs) : ℝ := ∑ β, ev (P.FR β) φ
variable (P) in
def nameR1 (φ : M.Hs) : ℝ := ∑ β : M.RS, ∑ R, ev (P.FR β) (pj (fun b => ∃ R', M.hasL (.inl (β, R, R')) b) φ)
variable (P) in
def nameR2 (φ : M.Hs) : ℝ := ∑ l : M.RL, ev (P.FR l.1) (pj (M.hasL (.inl l)) φ)
theorem Fu_sum (φ : M.Hs) : ∑ u, ∑ j ∈ range (M.rd u.1), ev (P.Fu u j) (pj (M.hasI u) φ) ≤ P.nameT1 φ := by
  have a : ∀ u : M.Item, ∑ j ∈ range (M.rd u.1), ev (P.Fu u j) (pj (M.hasI u) φ)
      ≤ ∑ z, if M.low z 0 = u.1 then ev (P.FT (z, u.2.1)) (pj (M.hasI u) φ) else 0 := fun u => by
    simp only [Fu, ev_sum, ev_sandwich (pj_proj (M.hasI u)).sym, (pj_proj (M.hasI u)).ap]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun z _ => le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
      ((sum_ite_le (range (M.rd u.1)) (M.low z 0 = u.1) (M.lvl z) (((P.f _).ft_pos _ _).nonneg _)).trans (le_of_eq (by congr)))
    exact if_congr ⟨fun k => ⟨k.2, k.1.symm⟩, fun k => ⟨k.2.symm, k.1⟩⟩ rfl rfl
  refine (Finset.sum_le_sum fun u _ => a u).trans (le_of_eq ?_)
  rw [Finset.sum_comm, nameT1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (M.low z 0) (fun z' _ ne => by simp [ne.symm]) (by simp),
    Fintype.sum_prod_type]
  simp only [if_true]
/-- Leaf items weigh at most 1 and node items at most d. -/
theorem weight (h : M.Hyp) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (φ : M.Hs) :
    ∑ u : M.Item, (if M.node u.1 then a else b) * ‖pj (M.hasI u) φ‖ ^ 2 ≤ (M.d * a + b) * ‖φ‖ ^ 2 := by
  have n := pj_count (fun (u : M.Item) b => M.node u.1 ∧ M.hasI u b) (c := M.d) (fun b => by
    have : (univ.filter fun u : M.Item => M.node u.1 ∧ M.hasI u b) ⊆ (range M.d).image fun j => M.item b.1 (j + 1) :=
      fun u hu => by
        obtain ⟨nd, ac, j, hj, rfl⟩ := (mem_filter.1 hu).2
        cases j with
        | zero => exact absurd nd (h.ALeaf b ac)
        | succ j => exact mem_image.2 ⟨j, mem_range.2 (hj.trans (h.dep_le _)), rfl⟩
    have c := (Finset.card_le_card this).trans Finset.card_image_le
    rw [Finset.card_range] at c
    convert (Nat.cast_le (α := ℝ)).2 c) φ
  have z : ∀ (u : M.Item) b, (¬ M.node u.1 ∧ M.hasI u b) → u = M.item b.1 0 := by
    rintro u b ⟨nd, ac, j, hj, rfl⟩
    cases j with
    | zero => rfl
    | succ j => exact absurd (h.ANode b ac j hj) nd
  have l := (pj_orth fun u u' b k k' => (z u b k).trans (z u' b k').symm).sum_le univ φ
  refine le_trans (le_of_eq ?_) ((add_le_add (mul_le_mul_of_nonneg_left n ha) (mul_le_mul_of_nonneg_left l hb)).trans
    (le_of_eq (by ring)))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases nd : M.node u.1 <;> simp [nd, pj_false fun _ => not_false]

variable (P) in
/-- The conclusion of the fork bound at test sites and at read sites. -/
structure Forks (φ : M.Hs) (B : ℝ) : Prop where
  test : ∑ β : M.TS, ev ((P.f β.1).filt (pj fun b => M.acc b ∧ M.showT β b.1) (cell β.1 (avg (M.ok β.1))) (P.τT β.1)) φ
    ≤ P.τ0 * B
  read : ∑ β : M.RS, ev ((P.f β.1).filt (pj fun b => M.acc b ∧ M.showR β b.1) (cell β.1 (avg (M.ok β.1))) (P.τR β.1)) φ
    ≤ P.τ0 * B
theorem Forks.nameT2 (hP : P.Hyp) (h : M.Hyp) {φ : M.Hs} {B : ℝ} (k : P.Forks φ B) : P.nameT2 φ ≤ 1.03 * (P.τ0 * B) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left k.test (by norm_num))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun β _ =>
    ((P.f _).ft_bounds (pj_proj _) (avg_proj _ (h.ok_ne _)) (hP.τT_pos h _) (hP.testT _) φ).2
theorem Forks.nameR0 (hP : P.Hyp) (h : M.Hyp) {φ : M.Hs} {B : ℝ} (k : P.Forks φ B) : P.nameR0 φ ≤ 1.03 * (P.τ0 * B) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left k.read (by norm_num))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun β _ =>
    ((P.f _).ft_bounds (pj_proj _) (avg_proj _ (h.ok_ne _)) (hP.τR_pos h _) (hP.testR _) φ).2

/-- The cancelling sum, with every game left explicit. -/
theorem total (hP : P.Hyp) (h : M.Hyp) (Φ : FP M) (hΦ : Φ.Hyp P.ν) (φ : M.Hs) :
    ‖pj M.acc φ‖ ^ 2 - (extractor hP h Φ).pr (fun o => wit o.1 o.2.1 o.2.2) φ ≤
      P.α * P.nameT1 φ + P.nameR2 φ + (M.d * (eta M.K P.C + Φ.ζ') + Φ.ζ) * ‖φ‖ ^ 2
      + (M.d + 1) * (6 / 14.21 * ∑ a ∈ range M.r ×ˢ range Φ.Jmax, fillGame hP h Φ φ a.1 a.2 + colGame hP h Φ φ) := by
  have s := Finset.sum_le_sum fun u (_ : u ∈ univ) => item_bound hP h Φ hΦ u φ
  have w := weight h (add_nonneg (eta_nonneg h P.C) hΦ.ζ0') hΦ.ζ0 φ
  have f := mul_le_mul_of_nonneg_left (Fu_sum (P := P) φ) hP.α_pos
  have d : (M.d + 1 : ℝ) ≠ 0 := by positivity
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at s
  rw [hP.cancel_up h, hP.cancel_own h, ← extractor_pr, Finset.sum_comm (t := range M.r ×ˢ range Φ.Jmax)] at s
  simp only [fillGame, colGame, ← Finset.sum_div, nameR2]
  rw [← mul_div_assoc, ← add_div, mul_div_cancel₀ _ d]
  linarith
end Par

end QuantumRewinding
