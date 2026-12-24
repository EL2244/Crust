import LowerBounds.Seeds.Proof.Model
import LowerBounds.Seeds.Proof.Chain
/-! # The stock of entropy: the two halves joined -/
set_option linter.unusedSectionVars false

namespace LowerBounds.Seeds.Stock
open Finset Function LowerBounds.Entropy
open scoped Classical

variable {M P Y R S0 W Pb Z Ms : Type} [Fintype M] [DecidableEq M] [Fintype P] [DecidableEq P] [Fintype Y] [Inhabited Y]
  [Fintype R] {m : ℕ}

namespace Scheme
variable (E : Scheme M P Y R S0 W Pb Z Ms m)

theorem C_pos : (0 : ℝ) < (Fintype.card M).choose E.f := by exact_mod_cast Nat.choose_pos E.hf

theorem w_mass : IsProb E.w := by
  refine wt_mass (fun b : R × {F : Finset M // F.card = E.f} => E.coin b.1 / (Fintype.card M).choose E.f) ⟨fun b => div_nonneg (E.hcoin.nonneg _) E.C_pos.le, ?_⟩ _ E.hμ
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_finset_len, nsmul_eq_mul]
  have := E.C_pos
  rw [← E.hcoin.sum_one]; exact sum_congr rfl fun r _ => by field_simp

noncomputable def K (j : ℕ) (ω : E.Run) := E.atom j (E.σ ω) (E.past j ω, E.probe j ω)

theorem hist_F (r : R) (F F') (H : Fin m → P → Y) : ∀ j, E.log ((r, F), H) j = E.log ((r, F'), H) j
  | 0 => rfl
  | j + 1 => by simp only [log, hist_F r F F' H j]; rfl

theorem rdrs_F (r : R) (F F') (H : Fin m → P → Y) (j : ℕ) (x : P) : E.readers j ((r, F), H) x = E.readers j ((r, F'), H) x := by
  simp only [readers, points, E.hist_F r F F' H j]; rfl

theorem miss (Rs : Finset M) (hcoin : E.f < Rs.card) :
    ∑ F : {F : Finset M // F.card = E.f}, ind (Disjoint F.1 Rs) ≤ (Fintype.card M - E.f - 1).choose E.f := by
  have : (univ.filter fun F : {F : Finset M // F.card = E.f} => Disjoint F.1 Rs).card ≤ (Rsᶜ.powersetCard E.f).card :=
    card_le_card_of_injOn (fun F => F.1) (fun F hF => by
      have hd := (mem_filter.1 hF).2
      exact mem_coe.2 (mem_powersetCard.2 ⟨fun x hx => mem_compl.2 (disjoint_left.1 hd hx), F.2⟩))
      fun F _ F' _ e => Subtype.ext e
  rw [card_powersetCard, card_compl] at this
  have h2 := this.trans (Nat.choose_le_choose E.f (show Fintype.card M - Rs.card ≤ Fintype.card M - E.f - 1 by omega))
  have e : ∑ F : {F : Finset M // F.card = E.f}, ind (Disjoint F.1 Rs) =
      ((univ.filter fun F : {F : Finset M // F.card = E.f} => Disjoint F.1 Rs).card : ℝ) := by
    rw [card_filter]; push_cast
    exact sum_congr rfl fun F _ => by unfold ind; split_ifs <;> rfl
  rw [e]; exact_mod_cast h2

theorem wide_avg (j : ℕ) : (Fintype.card M).choose E.f * ∑ ω, E.w ω * E.missed j ω ≤
    (Fintype.card M - E.f - 1).choose E.f * ∑ ω, E.w ω * E.wide j ω := by
  set F0 : {F : Finset M // F.card = E.f} := ⟨E.late, E.card_late⟩
  have re : ∀ g : E.Run → ℝ, ∑ ω, E.w ω * g ω = ∑ r, ∑ H, E.w ((r, F0), H) * ∑ F, g ((r, F), H) := fun g => by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun H _ => by rw [mul_sum]; rfl
  rw [re, re, mul_sum, mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun H _ => ?_
  have h1 : ∑ F, E.wide j ((r, F), H) = (Fintype.card M).choose E.f * E.wide j ((r, F0), H) := by
    rw [sum_congr rfl fun F _ => show E.wide j ((r, F), H) = E.wide j ((r, F0), H) by
      simp only [wide, E.rdrs_F r F F0 H]]
    simp [Fintype.card_finset_len]
  have h2 : ∑ F, E.missed j ((r, F), H) ≤ (Fintype.card M - E.f - 1).choose E.f * E.wide j ((r, F0), H) := by
    simp only [missed, wide]
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun x _ => ?_
    simp only [E.rdrs_F r _ F0 H]
    by_cases hx : E.f < (E.readers j ((r, F0), H) x).card
    · have := E.miss _ hx
      simp only [hx, true_and]
      rw [show ind True = 1 by simp [ind], mul_one]; exact this
    · simp [ind, hx]
  have hw := E.w_mass.nonneg ((r, F0), H)
  have hC := E.C_pos
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hC.le hw)]

section
variable (j : Fin m) (ω : E.Run) (ϖ : P → Y)
theorem K_res : E.K j (res j (E.τ j) ω ϖ) = E.K j ω := by
  simp only [K, E.sigma_res, E.Vc_res j ω ϖ j le_rfl, E.L_res]
theorem out_res (A : Finset M) : E.out (res j (E.τ j) ω ϖ) j A = (E.K j ω).out A ϖ := by
  simp only [out, view, E.hist_res j ω ϖ j le_rfl, E.st_res, E.Hn_res_self, K, atom, E.histOf_Vc]; rfl
theorem rd_res (i : M) : (E.K j ω).reads i ϖ = (E.points (res j (E.τ j) ω ϖ) j i).filter fun p => E.τ j ω p = none := by
  simp only [points, E.hist_res j ω ϖ j le_rfl, E.st_res, E.Hn_res_self, K, atom, E.histOf_Vc]; rfl
theorem wide_res (x : P) (h : (E.K j ω).Wide x ϖ) :
    E.f < (E.readers j (res j (E.τ j) ω ϖ) x).card ∧ Disjoint (res j (E.τ j) ω ϖ).1.2.1 (E.readers j (res j (E.τ j) ω ϖ) x) := by
  unfold Atom.Wide at h
  simp only [E.rd_res, mem_filter] at h
  obtain ⟨i0, hi0⟩ := card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) h)
  have hτ : E.τ j ω x = none := (mem_filter.1 hi0).2.2
  refine ⟨lt_of_lt_of_le h (card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2.1⟩), ?_⟩
  have := (E.τ_none j (res j (E.τ j) ω ϖ) x (by rw [E.τ_res]; exact hτ)).1
  exact disjoint_left.2 fun i hi hr => this i hi (mem_filter.1 hr).2
end

theorem K_Tr (j : Fin m) (Tr : ℕ) (hTr : ∀ ω, (E.fresh j ω).card ≤ Tr) (ω : E.Run) : (E.K j ω).Tr ≤ Tr := by
  refine Finset.sup_le fun ϖ _ => le_trans (card_le_card fun p hp => ?_) (hTr (res j (E.τ j) ω ϖ))
  have h1 := (skip_spec _ ϖ _).2 hp
  obtain ⟨h2, h3⟩ := mem_filter.1 h1
  obtain ⟨i, hi⟩ := (E.Tz_spec _ _ _ _).2 p h2
  have hτ : E.τ j ω p = none := h3
  refine mem_filter.2 ⟨mem_biUnion.2 ⟨i, mem_univ _, ?_⟩,
    (E.τ_none j (res j (E.τ j) ω ϖ) p (by rw [E.τ_res]; exact hτ)).2⟩
  simp only [points, E.hist_res j ω ϖ j le_rfl, E.st_res, E.Hn_res_self]
  simp only [E.histOf_Vc] at hi; exact hi

/-- The seed of round `j` is nearly fixed by the set-up's data, the coalition's past and the points that it reads in round `j`. -/
theorem fixed (j : Fin m) (Tr : ℕ) (hTr : ∀ ω, (E.fresh j ω).card ≤ Tr) :
    1 - 2 * Tr * ∑ ω, E.w ω * ind (E.Disagree j ω) - ∑ ω, E.w ω * E.missed j ω ≤
      ∑ ω, E.w ω * ind (E.seed j ω = modeOf (E.K j ω)) := by
  have rs := resample (fun b : R × {F : Finset M // F.card = E.f} => E.coin b.1 / (Fintype.card M).choose E.f) E.μ E.hμ j
    (E.τ j) (E.τ_val j) (E.τ_res j)
  have r1 := rs fun ω => ind (E.seed j ω = modeOf (E.K j ω))
  have r2 := rs fun ω => ind (E.Disagree j ω)
  have r3 := rs (E.missed j)
  change ∑ ω, E.w ω * _ = ∑ ω, E.w ω * _ at r1 r2 r3
  rw [r1, r2, r3, ← E.w_mass.sum_one, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun ω _ => ?_
  set A := E.K j ω with hA
  have hm := Classical.choose_spec A.mode_le
  have hf := A.atom_fixed
  have hT : (A.Tr : ℝ) ≤ Tr := by exact_mod_cast E.K_Tr j Tr hTr ω
  have hi := A.incons_nonneg
  change 1 - ∑ ϖ, pw A.μ ϖ * ind (A.T.eval ϖ = modeOf A) ≤ _ at hm
  have e1 : ∑ ϖ, pw (X := fun _ => Y) E.μ ϖ * ind (E.seed j (res j (E.τ j) ω ϖ) = modeOf (E.K j (res j (E.τ j) ω ϖ))) =
      ∑ ϖ, pw A.μ ϖ * ind (A.T.eval ϖ = modeOf A) :=
    sum_congr rfl fun ϖ _ => by rw [E.K_res, seed, E.out_res, A.hT]; rfl
  have e2 : ∑ ϖ, pw (X := fun _ => Y) E.μ ϖ * ind (E.Disagree j (res j (E.τ j) ω ϖ)) = A.incons :=
    sum_congr rfl fun ϖ _ => by simp only [Disagree, E.out_res]; rfl
  have e3 : A.wideMass ≤ ∑ ϖ, pw (X := fun _ => Y) E.μ ϖ * E.missed j (res j (E.τ j) ω ϖ) := by
    unfold Atom.wideMass missed
    rw [sum_comm]
    refine sum_le_sum fun ϖ _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (pw_nonneg E.hμ ϖ)
    by_cases hx : A.Wide x ϖ
    · simp [ind, hx, E.wide_res j ω ϖ x hx]
    · simp only [ind, hx, if_false]; split_ifs <;> norm_num
  rw [e1, e2]
  have hw := E.w_mass.nonneg ω
  have : 1 - 2 * Tr * A.incons - ∑ ϖ, pw (X := fun _ => Y) E.μ ϖ * E.missed j (res j (E.τ j) ω ϖ) ≤
      ∑ ϖ, pw A.μ ϖ * ind (A.T.eval ϖ = modeOf A) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left this hw]
end Scheme

/-- The likeliest value given y: γ(y) = Pr[z = g*(y) | y], and E γ is the success of the guess g*. -/
theorem gamma {Ω Yt : Type*} [Fintype Ω] [Fintype Z] [Nonempty Z] {w : Ω → ℝ} (hw : IsProb w) (Yv : Ω → Yt) (z : Ω → Z) :
    ∃ (γ : Yt → ℝ) (g : Yt → Z), (∀ y a, mass w (fun ω => (Yv ω, z ω)) (y, a) ≤ γ y * mass w Yv y) ∧
      (∀ y, 0 ≤ γ y) ∧ ∑ ω, w ω * γ (Yv ω) = ∑ ω, w ω * ind (z ω = g (Yv ω)) := by
  choose g _ hg using fun y => exists_max_image univ (fun a => mass w (fun ω => (Yv ω, z ω)) (y, a)) univ_nonempty
  refine ⟨fun y => mass w (fun ω => (Yv ω, z ω)) (y, g y) / mass w Yv y, g, fun y a => ?_,
    fun y => div_nonneg (mass_nonneg hw _ _) (mass_nonneg hw _ _), tower hw Yv z g⟩
  rcases (mass_nonneg hw Yv y).eq_or_lt with h | h
  · have := mass_pair_le hw Yv z y a
    rw [← h] at this ⊢; simpa using this
  · rw [div_mul_cancel₀ _ h.ne']; exact hg y a (mem_univ a)

/-- The bound, in nats. -/
theorem seed_exec [Fintype Z] [Nonempty Z] (E : Scheme M P Y R S0 W Pb Z Ms m) (Tr : ℕ) (δ k : ℝ) (hk : 0 ≤ k)
    (hTr : ∀ (j : Fin m) ω, (E.fresh j ω).card ≤ Tr)
    (hδ : ∀ j < m, ∑ ω, E.w ω * ind (E.Disagree j ω) ≤ δ) (hδT : 40 * Tr * δ ≤ 1)
    (hW : E.FewWide ∨ E.FewMissed)
    (hguess : ∀ j < m, ∀ g : _ × (P → Option Y) → Z, ∑ ω, E.w ω * ind (E.seed j ω = g (E.past j ω, E.probe j ω)) ≤ (2 : ℝ) ^ (-k)) :
    m * (0.85 * k - 1.2) * Real.log 2 ≤ H E.w E.σ := by
  choose γ g h1 h2 h3 using fun j => gamma E.w_mass (fun ω => (E.past j ω, E.probe j ω)) (E.seed j)
  refine seed_A E.w_mass E.σ E.past E.probe E.seed (fun j s wv => modeOf (E.atom j s wv)) γ m k hk
    (fun j _ ω ω' h => ?_) (fun j _ ω a => h1 j _ a) (fun j _ ω => h2 j _) (fun j hj => (h3 j).trans_le (hguess j hj (g j)))
    fun j hj => ?_
  · simp only [Scheme.past, Prod.mk.injEq, List.cons.injEq] at h ⊢
    exact ⟨⟨Prod.ext h.1 h.2.2, h.2.1.1⟩, h.2.1.2.1⟩
  · have a := E.fixed ⟨j, hj⟩ Tr (hTr _)
    have b := E.wide_avg j
    have d := hδ j hj
    have hC := E.C_pos
    have e : ∑ ω, E.w ω * E.missed j ω ≤ 0.1 := hW.elim (fun h => by
      have c := h j hj
      by_contra hc; push Not at hc; nlinarith) fun h => h j hj
    have hT0 : (0 : ℝ) ≤ Tr := Nat.cast_nonneg _
    have : 2 * Tr * ∑ ω, E.w ω * ind (E.Disagree j ω) ≤ 0.05 := by nlinarith
    change 0.85 ≤ ∑ ω, E.w ω * ind (E.seed j ω = modeOf (E.K j ω))
    simp only at a
    linarith


theorem claim_holds : Claim := by
  intro M P Y R S0 W Pb Z Ms _ _ _ _ _ _ _ _ _ m E t k hk hA hW hH
  rw [le_div_iff₀ (Real.log_pos one_lt_two)]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · refine seed_exec E 0 1 k hk hA.1 (fun j _ => ?_) (by simp) hW hH
    rw [← E.w_mass.sum_one]
    exact sum_le_sum fun ω _ => mul_le_of_le_one_right (E.w_mass.nonneg ω) (Atom.ind_le_one _)
  · have ht' : (0 : ℝ) < 40 * t := by positivity
    refine seed_exec E t (1 / (40 * t)) k hk hA.1 (fun j hj => ?_) (by rw [mul_one_div_cancel ht'.ne']) hW hH
    rw [le_div_iff₀ ht', mul_comm]; exact hA.2 j hj

end LowerBounds.Seeds.Stock
