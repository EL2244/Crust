import Freshet.Statement.Judged
/-! # Shannon's entropy on a finite probability space: laws, maps and values that determine each other -/
open Finset
open scoped BigOperators
namespace Freshet.Judged.Space
variable {Ω : Type} [Fintype Ω] (S : Space Ω)

theorem law_nonneg {α : Type} [DecidableEq α] (X : Ω → α) (a : α) : 0 ≤ S.law X a :=
  Finset.sum_nonneg fun ω _ => by split_ifs <;> simp [S.nonneg ω]

/-- A mean over the space is a mean over the law. -/
theorem sum_eq_law {α : Type} [Fintype α] [DecidableEq α] (X : Ω → α) (F : α → ℝ) :
    ∑ ω, S.w ω * F (X ω) = ∑ a, S.law X a * F a := by
  simp only [law, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (X ω)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem sum_law {α : Type} [Fintype α] [DecidableEq α] (X : Ω → α) : ∑ a, S.law X a = 1 := by
  have := S.sum_eq_law X (fun _ => 1)
  simp only [mul_one] at this
  rw [← this, S.one]

theorem law_le_one {α : Type} [Fintype α] [DecidableEq α] (X : Ω → α) (a : α) : S.law X a ≤ 1 := by
  rw [← S.sum_law X]
  exact Finset.single_le_sum (fun b _ => S.law_nonneg X b) (mem_univ a)

/-- The law of a map of `W` adds the law of `W` over the points that the map sends to one value. -/
theorem law_map {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β] (W : Ω → α) (m : α → β) (b : β) :
    S.law (fun ω => m (W ω)) b = ∑ a, if m a = b then S.law W a else 0 := by
  have := S.sum_eq_law W (fun a => if m a = b then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at this
  rw [law, ← this]

/-- The entropy of a map of `W`, as a mean over the law of `W`. -/
theorem H_map {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (W : Ω → α) (m : α → β) :
    S.H (fun ω => m (W ω)) = ∑ a, S.law W a * -Real.log (S.law (fun ω => m (W ω)) (m a)) := by
  unfold H
  simp only [Real.negMulLog]
  have : ∀ b, -(S.law (fun ω => m (W ω)) b) * Real.log (S.law (fun ω => m (W ω)) b) =
      ∑ a, if m a = b then S.law W a * -Real.log (S.law (fun ω => m (W ω)) (m a)) else 0 := by
    intro b
    have hp := S.law_map W m b
    calc -(S.law (fun ω => m (W ω)) b) * Real.log (S.law (fun ω => m (W ω)) b)
        = -(∑ a, if m a = b then S.law W a else 0) * Real.log (S.law (fun ω => m (W ω)) b) := by rw [← hp]
      _ = ∑ a, if m a = b then S.law W a * -Real.log (S.law (fun ω => m (W ω)) b) else 0 := by
          rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          split_ifs <;> ring
      _ = ∑ a, if m a = b then S.law W a * -Real.log (S.law (fun ω => m (W ω)) (m a)) else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          split_ifs with h
          · rw [h]
          · rfl
  rw [Finset.sum_congr rfl fun b _ => this b, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- The entropy of `W` itself, as a mean over its law. -/
theorem H_self {α : Type} [Fintype α] [DecidableEq α] (W : Ω → α) :
    S.H W = ∑ a, S.law W a * -Real.log (S.law W a) := by
  have := S.H_map W id
  simpa using this

/-- A value and a function of it have the entropy of the value. -/
theorem H_pair_fun {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (X : Ω → α) (g : α → β) :
    S.H (fun ω => (X ω, g (X ω))) = S.H X := by
  rw [S.H_map X (fun a => (a, g a)), S.H_self X]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 2
  rw [S.law_map X (fun a => (a, g a)), Finset.sum_eq_single a]
  · simp
  · intro b _ hb; rw [if_neg (fun h => hb (congrArg Prod.fst h))]
  · simp

/-- A second value adds no less than nothing: `H Y ≤ H (X, Y)`. -/
theorem H_le_pair {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (X : Ω → α) (Y : Ω → β) :
    S.H Y ≤ S.H (fun ω => (X ω, Y ω)) := by
  rw [S.H_map (fun ω => (X ω, Y ω)) Prod.snd, S.H_self (fun ω => (X ω, Y ω))]
  refine Finset.sum_le_sum fun p _ => ?_
  have hp := S.law_nonneg (fun ω => (X ω, Y ω)) p
  by_cases h0 : S.law (fun ω => (X ω, Y ω)) p = 0
  · rw [h0]; simp
  have hpos : 0 < S.law (fun ω => (X ω, Y ω)) p := lt_of_le_of_ne hp (Ne.symm h0)
  have hle : S.law (fun ω => (X ω, Y ω)) p ≤ S.law (fun ω => ((X ω, Y ω)).2) p.2 := by
    rw [S.law_map (fun ω => (X ω, Y ω)) Prod.snd]
    calc S.law (fun ω => (X ω, Y ω)) p = if p.2 = p.2 then S.law (fun ω => (X ω, Y ω)) p else 0 := by simp
      _ ≤ ∑ a, if a.2 = p.2 then S.law (fun ω => (X ω, Y ω)) a else 0 :=
        Finset.single_le_sum (f := fun a => if a.2 = p.2 then S.law (fun ω => (X ω, Y ω)) a else 0)
          (fun a _ => by split_ifs <;> simp [S.law_nonneg]) (mem_univ p)
  have := Real.log_le_log hpos hle
  exact mul_le_mul_of_nonneg_left (by linarith) hp

/-- Values that determine each other have one entropy. -/
theorem H_det {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (X : Ω → α) (Y : Ω → β)
    (g : α → β) (g' : β → α) (h1 : ∀ ω, Y ω = g (X ω)) (h2 : ∀ ω, X ω = g' (Y ω)) : S.H X = S.H Y := by
  apply le_antisymm
  · calc S.H X ≤ S.H (fun ω => (Y ω, X ω)) := S.H_le_pair Y X
      _ = S.H (fun ω => (Y ω, g' (Y ω))) := by congr 1; funext ω; rw [h2 ω]
      _ = S.H Y := S.H_pair_fun Y g'
  · calc S.H Y ≤ S.H (fun ω => (X ω, Y ω)) := S.H_le_pair X Y
      _ = S.H (fun ω => (X ω, g (X ω))) := by congr 1; funext ω; rw [h1 ω]
      _ = S.H X := S.H_pair_fun X g

end Freshet.Judged.Space

namespace Freshet.Judged.Space
variable {Ω : Type} [Fintype Ω] (S : Space Ω)
variable {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

theorem law_map_ge {δ : Type} [DecidableEq δ] (W : Ω → α) (m : α → δ) (a : α) :
    S.law W a ≤ S.law (fun ω => m (W ω)) (m a) := by
  rw [S.law_map W m (m a)]
  calc S.law W a = if m a = m a then S.law W a else 0 := by simp
    _ ≤ ∑ b, if m b = m a then S.law W b else 0 :=
      Finset.single_le_sum (f := fun b => if m b = m a then S.law W b else 0)
        (fun b _ => by split_ifs <;> simp [S.law_nonneg]) (mem_univ a)

/-- The information as a mean over the joint law of the three values. -/
theorem info_eq_sum (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    S.info X Y Z = ∑ w : α × β × γ, S.law (fun ω => (X ω, Y ω, Z ω)) w *
      (Real.log (S.law (fun ω => (X ω, Y ω, Z ω)) w) + Real.log (S.law Z w.2.2)
        - Real.log (S.law (fun ω => (X ω, Z ω)) (w.1, w.2.2)) - Real.log (S.law (fun ω => (Y ω, Z ω)) (w.2.1, w.2.2))) := by
  set W : Ω → α × β × γ := fun ω => (X ω, Y ω, Z ω)
  have h1 : S.H (fun ω => (X ω, Z ω)) = ∑ w, S.law W w * -Real.log (S.law (fun ω => (X ω, Z ω)) (w.1, w.2.2)) :=
    S.H_map W (fun w => (w.1, w.2.2))
  have h2 : S.H (fun ω => (Y ω, Z ω)) = ∑ w, S.law W w * -Real.log (S.law (fun ω => (Y ω, Z ω)) (w.2.1, w.2.2)) :=
    S.H_map W (fun w => (w.2.1, w.2.2))
  have h3 : S.H Z = ∑ w, S.law W w * -Real.log (S.law Z w.2.2) := S.H_map W (fun w => w.2.2)
  have h4 : S.H W = ∑ w, S.law W w * -Real.log (S.law W w) := S.H_self W
  unfold info
  rw [h1, h2, h3, show S.H (fun ω => (X ω, Y ω, Z ω)) = S.H W from rfl, h4, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => by ring

/-- **Simmons's bound.** If the event `pass` holds wherever the three values have positive chance, then drawing the
first two independently given the third passes with chance at least `exp(-I)`. -/
theorem simmons (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (pass : α × β × γ → Prop) [DecidablePred pass]
    (hpass : ∀ w, 0 < S.law (fun ω => (X ω, Y ω, Z ω)) w → pass w) :
    Real.exp (-S.info X Y Z) ≤ ∑ w : α × β × γ, if pass w then
      S.law (fun ω => (X ω, Z ω)) (w.1, w.2.2) * S.law (fun ω => (Y ω, Z ω)) (w.2.1, w.2.2) / S.law Z w.2.2 else 0 := by
  set W : Ω → α × β × γ := fun ω => (X ω, Y ω, Z ω)
  set p := S.law W
  set b : α × β × γ → ℝ := fun w =>
    S.law (fun ω => (X ω, Z ω)) (w.1, w.2.2) * S.law (fun ω => (Y ω, Z ω)) (w.2.1, w.2.2) / S.law Z w.2.2
  set s := (univ : Finset (α × β × γ)).filter fun w => 0 < p w
  have hp1 : ∀ w, p w ≤ S.law (fun ω => (X ω, Z ω)) (w.1, w.2.2) := fun w => S.law_map_ge W (fun w => (w.1, w.2.2)) w
  have hp2 : ∀ w, p w ≤ S.law (fun ω => (Y ω, Z ω)) (w.2.1, w.2.2) := fun w => S.law_map_ge W (fun w => (w.2.1, w.2.2)) w
  have hp3 : ∀ w, p w ≤ S.law Z w.2.2 := fun w => S.law_map_ge W (fun w => w.2.2) w
  have hb : ∀ w ∈ s, 0 < b w := fun w hw => by
    have := (mem_filter.mp hw).2
    exact div_pos (mul_pos (lt_of_lt_of_le this (hp1 w)) (lt_of_lt_of_le this (hp2 w))) (lt_of_lt_of_le this (hp3 w))
  -- -I is a mean over the support of log (b / p).
  have hneg : -S.info X Y Z = ∑ w ∈ s, p w * Real.log (b w / p w) := by
    rw [S.info_eq_sum X Y Z, ← Finset.sum_neg_distrib, ← Finset.sum_filter_add_sum_filter_not univ (fun w => 0 < p w)]
    have hzero : ∑ w ∈ univ.filter (fun w => ¬ 0 < p w), -(p w * (Real.log (p w) + Real.log (S.law Z w.2.2)
        - Real.log (S.law (fun ω => (X ω, Z ω)) (w.1, w.2.2)) - Real.log (S.law (fun ω => (Y ω, Z ω)) (w.2.1, w.2.2)))) = 0 :=
      Finset.sum_eq_zero fun w hw => by
        have h0 : p w = 0 := le_antisymm (not_lt.mp (mem_filter.mp hw).2) (S.law_nonneg W w)
        simp [h0]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hpw := (mem_filter.mp hw).2
    have e1 := lt_of_lt_of_le hpw (hp1 w); have e2 := lt_of_lt_of_le hpw (hp2 w); have e3 := lt_of_lt_of_le hpw (hp3 w)
    simp only [b]
    rw [Real.log_div (by positivity) hpw.ne', Real.log_div (by positivity) e3.ne', Real.log_mul e1.ne' e2.ne']
    ring
  have hsum : ∑ w ∈ s, p w = 1 := by
    rw [← S.sum_law W, ← Finset.sum_filter_add_sum_filter_not univ (fun w => 0 < p w)]
    have : ∑ w ∈ univ.filter (fun w => ¬ 0 < p w), p w = 0 :=
      Finset.sum_eq_zero fun w hw => le_antisymm (not_lt.mp (mem_filter.mp hw).2) (S.law_nonneg W w)
    rw [this, add_zero]
  -- Jensen, for the concave logarithm.
  have hjensen : ∑ w ∈ s, p w * Real.log (b w / p w) ≤ Real.log (∑ w ∈ s, p w * (b w / p w)) := by
    have := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum (t := s) (w := p) (p := fun w => b w / p w)
      (fun w hw => (mem_filter.mp hw).2.le) hsum (fun w hw => Set.mem_Ioi.mpr (div_pos (hb w hw) (mem_filter.mp hw).2))
    simpa [smul_eq_mul] using this
  have hcancel : ∑ w ∈ s, p w * (b w / p w) = ∑ w ∈ s, b w :=
    Finset.sum_congr rfl fun w hw => by field_simp [(mem_filter.mp hw).2.ne']
  have hne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  have hpos : 0 < ∑ w ∈ s, b w := Finset.sum_pos hb hne
  have hle : ∑ w ∈ s, b w ≤ ∑ w, if pass w then b w else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => mem_filter.mpr ⟨mem_univ w, hpass w (mem_filter.mp hw).2⟩) ?_
    intro w _ _
    exact div_nonneg (mul_nonneg (S.law_nonneg _ _) (S.law_nonneg _ _)) (S.law_nonneg _ _)
  calc Real.exp (-S.info X Y Z) ≤ Real.exp (Real.log (∑ w ∈ s, b w)) := by
        rw [hneg]; exact Real.exp_le_exp.mpr (hcancel ▸ hjensen)
    _ = ∑ w ∈ s, b w := Real.exp_log hpos
    _ ≤ _ := hle

/-- The entropy of `X` given `Z` splits at a further value `Y`. -/
theorem condH_split (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    S.condH X Z = S.info X Y Z + S.condH X (fun ω => (Y ω, Z ω)) := by
  unfold condH info; ring

theorem condH_nonneg (X : Ω → α) (Z : Ω → γ) : 0 ≤ S.condH X Z := by
  unfold condH; linarith [S.H_le_pair X Z]

/-- Conditions that determine each other give one conditional entropy. -/
theorem condH_congr {δ : Type} [Fintype δ] [DecidableEq δ] (X : Ω → α) (Z : Ω → γ) (Z' : Ω → δ) (g : γ → δ)
    (g' : δ → γ) (h1 : ∀ ω, Z' ω = g (Z ω)) (h2 : ∀ ω, Z ω = g' (Z' ω)) : S.condH X Z = S.condH X Z' := by
  unfold condH
  rw [S.H_det Z Z' g g' h1 h2,
    S.H_det (fun ω => (X ω, Z ω)) (fun ω => (X ω, Z' ω)) (fun p => (p.1, g p.2)) (fun p => (p.1, g' p.2))
      (fun ω => by simp [h1 ω]) (fun ω => by simp [h2 ω])]

theorem info_symm (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : S.info X Y Z = S.info Y X Z := by
  unfold info
  rw [S.H_det (fun ω => (X ω, Y ω, Z ω)) (fun ω => (Y ω, X ω, Z ω)) (fun p => (p.2.1, p.1, p.2.2))
    (fun p => (p.2.1, p.1, p.2.2)) (fun ω => rfl) (fun ω => rfl)]
  ring

/-- **Min-entropy gives entropy.** If `X` takes no value with chance above `c` given `Z`, then `H(X | Z) ≥ -log c`. -/
theorem condH_ge_minent (X : Ω → α) (Z : Ω → γ) (c : ℝ) (hc : 0 < c)
    (h : ∀ z x, S.law (fun ω => (Z ω, X ω)) (z, x) ≤ c * S.law Z z) : -Real.log c ≤ S.condH X Z := by
  set W : Ω → α × γ := fun ω => (X ω, Z ω)
  have hswap : ∀ x z, S.law W (x, z) = S.law (fun ω => (Z ω, X ω)) (z, x) := fun x z => by
    simp only [law, W, Prod.mk.injEq]; exact Finset.sum_congr rfl fun ω _ => by by_cases h1 : X ω = x <;> by_cases h2 : Z ω = z <;> simp [h1, h2]
  have hZ : S.H Z = ∑ w, S.law W w * -Real.log (S.law Z w.2) := S.H_map W Prod.snd
  have hW : S.H W = ∑ w, S.law W w * -Real.log (S.law W w) := S.H_self W
  unfold condH
  rw [show S.H (fun ω => (X ω, Z ω)) = S.H W from rfl, hW, hZ, ← Finset.sum_sub_distrib]
  have hsum1 : ∑ w, S.law W w * -Real.log c = -Real.log c := by rw [← Finset.sum_mul, S.sum_law W, one_mul]
  rw [← hsum1]
  refine Finset.sum_le_sum fun w _ => ?_
  have hp := S.law_nonneg W w
  by_cases h0 : S.law W w = 0
  · simp [h0]
  have hpos : 0 < S.law W w := lt_of_le_of_ne hp (Ne.symm h0)
  have hz : S.law W w ≤ S.law Z w.2 := S.law_map_ge W Prod.snd w
  have hzpos : 0 < S.law Z w.2 := lt_of_lt_of_le hpos hz
  have hle : S.law W w ≤ c * S.law Z w.2 := by rw [show w = (w.1, w.2) from rfl, hswap]; exact h w.2 w.1
  have : Real.log (S.law W w) ≤ Real.log c + Real.log (S.law Z w.2) := by
    rw [← Real.log_mul hc.ne' hzpos.ne']; exact Real.log_le_log hpos hle
  nlinarith

end Freshet.Judged.Space
