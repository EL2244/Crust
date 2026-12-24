import Aggregate.Inner.Proof.Opening.Bound
open Compressed

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Front
open scoped Classical

namespace Aggregate.Iop.Inner.Open

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [CharP E 2]

attribute [local irreducible] chance

variable [Fintype E] {S : Type} {R : S → Prop} {κ : ℚ}

theorem switch_doomed {cm : ℕ → K} (hcm : Cantor cm) (β : Module.Basis (Fin 64) (ZMod 2) K)
    (g : Group) (q mp : ℕ) (hc : (⟨g.logMsg, g.rate, q, g.agree, mp⟩ : Code).Ok) {ids : Finset ℕ}
    (hids : ids ⊆ range (2 ^ g.kappa)) (hk1 : 1 ≤ g.kappa) (f : Tab K) (pr pc : ℕ → E)
    (sl : Fin 64 → E) {k : Run E → E → Prot S} {ε : ℚ} (hε : 0 ≤ ε)
    (h1 : ((2 ^ 32 + 2 ^ 31) * (⟨g.logMsg, g.rate, q, g.agree, mp⟩ : Code).L : ℕ) /
      (Fintype.card E : ℚ) ≤ κ)
    (h2 : (⟨g.logMsg, g.rate, q, g.agree, mp⟩ : Code).fold (Fintype.card E) + ε ≤ κ)
    (hsl : ∀ a ∈ listAt cm g ids f, sl ≠ slices β g.logMsg g.kappa pr pc a)
    (hk : ∀ A : Run E, A.code = ⟨g.logMsg, g.rate, q, g.agree, mp⟩ →
      AffOn (Set.Iio A.code.n) A.w → RDead cm A →
      chance {x | ¬ Doomed (ENNReal.ofReal κ) R (k A x)} ≤ ε) :
    Doomed (ENNReal.ofReal κ) R
      (switch β ⟨g.logMsg, g.rate, q, g.agree, mp⟩ g.kappa ids f pr pc sl k) := by
  have hB := chance_family (listAt cm g ids f) (listAt_encard hcm g q mp hc ids f)
    (fun a => {ch : E × E | ringClaim β ch sl = ringClaim β ch (slices β g.logMsg g.kappa pr pc a)})
    (p := (2 ^ 32 + 2 ^ 31 : ℕ) / (Fintype.card E : ℚ)) (by positivity)
    fun a ha => ring_parts β (hsl a ha)
  refine doomed_draw_of _ (hB.trans (le_trans (le_of_eq ?_) h1)) fun ch hch => ?_
  · push_cast; ring
  have hw := aff_ringWeight (g.logMsg + g.kappa) ch (mix g.logMsg pr fun b => pc (b - g.logMsg))
  refine (rounds_fold hcm hc hw hε h2 g.kappa (wordE E ids f) _ 0 ?_
    fun h' pt' _ hD => ?_).2 hk1 0
  · intro T hT e
    obtain ⟨a, ha, rfl⟩ := inL_group hcm g q mp hc hids f T hT
    refine hch ⟨a, ha, ?_⟩
    have e' : val (g.logMsg + g.kappa) (fun r => ringWeight (g.logMsg + g.kappa) ch
        (mix g.logMsg pr fun b => pc (b - g.logMsg)) (mix (g.logMsg + g.kappa) r 0))
        (flat E g.logMsg g.kappa a) = ringClaim β ch sl := e
    rw [val_mix hw, ← ringClaim_slices] at e'
    exact e'.symm
  · refine hk _ rfl (aff_mix hw _ pt') fun T hT => hD T (inL_congr (fun x j _ => ?_) hT)
    exact (ext_wordE hids f x _).symm

theorem switch_free (β : Module.Basis (Fin 64) (ZMod 2) K) (c : Code) {kappa : ℕ} (ids : Finset ℕ)
    (hk1 : 1 ≤ kappa) (f : Tab K) (pr pc : ℕ → E) (sl : Fin 64 → E) {k : Run E → E → Prot S}
    {ε : ℚ} (hε : 0 ≤ ε) (hκ : ε ≤ κ)
    (hk : ∀ A : Run E, A.code = c → AffOn (Set.Iio A.code.n) A.w →
      chance {x | ¬ Doomed (ENNReal.ofReal κ) R (k A x)} ≤ ε) :
    Doomed (ENNReal.ofReal κ) R (switch β c kappa ids f pr pc sl k) :=
  all_draw (hε.trans hκ) fun ch =>
    (rounds_free _ hε hκ (fun _ pt' => hk _ rfl (aff_mix (aff_ringWeight _ ch _) _ pt')) kappa _
      0).2 hk1 0

theorem chance_batch (v v' : Fin 9 → E) (h : v ≠ v') :
    chance {u : E | ∑ t : Fin 9, u ^ (t : ℕ) * v t = ∑ t : Fin 9, u ^ (t : ℕ) * v' t} ≤
      (9 : ℕ) / (Fintype.card E : ℚ) := by
  set p : E[X] := ∑ t : Fin 9, monomial t (v t - v' t) with hp
  have hne : p ≠ 0 := by
    intro h0
    obtain ⟨t, ht⟩ := Function.ne_iff.mp h
    have := congrArg (fun r => coeff r t) h0
    simp only [hp, finsetSum_coeff, coeff_monomial, coeff_zero] at this
    rw [sum_eq_single t (fun t' _ hne => if_neg fun e => hne (Fin.ext e))
      (fun hn => absurd (mem_univ t) hn), if_pos rfl] at this
    exact ht (sub_eq_zero.mp this)
  have hd : p.natDegree ≤ 9 :=
    natDegree_sum_le_of_forall_le _ _ fun t _ => (natDegree_monomial_le _).trans t.2.le
  refine le_trans (chance_mono ?_) (chance_roots p hne hd)
  intro u hu
  have hu' : _ = _ := hu
  show eval u p = 0
  simp only [hp, eval_finsetSum, eval_monomial, sub_mul, sum_sub_distrib]
  rw [sub_eq_zero]
  simpa only [mul_comm] using hu'

theorem open_sound : OpenStmt := by
  intro K E _ _ _ _ _ _ β cm P κ hcm hP f₀ f₁ c cs hdead
  obtain ⟨i₀, i₁, k₀, k₁, c₀, c₁, r₀, r₁, fu, f1, hb⟩ := hP
  have hQ : (0 : ℚ) < Fintype.card E := Qpos
  have hκ : 0 ≤ κ := (fold_nonneg _ _).trans f1
  have hL9 : (0 : ℚ) ≤ (9 * P.c₁.L : ℕ) / (Fintype.card E : ℚ) := by positivity
  obtain ⟨ε, hε0, hεκ, hε⟩ : ∃ ε : ℚ, 0 ≤ ε ∧ P.c₁.fold (Fintype.card E) + ε ≤ κ ∧
      ∀ A G : Run E, A.code = P.c₀ → G.code = P.c₁ → AffOn (Set.Iio A.code.n) A.w →
        AffOn (Set.Iio G.code.n) G.w → RDead cm A ∨ RDead cm G →
        chance {x | ¬ Doomed (ENNReal.ofReal κ) (fun _ => True)
          (boundaries cm P.pow 0 P.levels A (some G) x)} ≤ ε := by
    refine ⟨joinCost (E := E) (Fintype.card E) ⟨0, 0, 0, P.c₀⟩ (some ⟨0, 0, 0, P.c₁⟩),
      joinCost_nonneg _ _ _,
      (ok_view (E := E) (A := ⟨0, 0, 0, P.c₀⟩) (G := some ⟨0, 0, 0, P.c₁⟩) hb).2.1 f1,
      fun A G eA eG hA hG hd => ?_⟩
    have hG' : ∀ g ∈ some G, g.code.Ok ∧ AffOn (Set.Iio g.code.n) g.w := fun g hg => by
      obtain rfl : G = g := by simpa using hg
      exact ⟨eG ▸ c₁, hG⟩
    refine le_trans (chance_mono ?_) ((chance_SD hcm A (some G) (eA ▸ c₀)
      (fun g hg => (hG' g hg).1) (hd.imp_right fun h => ⟨G, rfl, h⟩)).trans (le_of_eq ?_))
    · intro x hx hs
      refine hx (boundaries_doomed hcm P.pow hκ P.levels 0 A (some G) x
        (P.c₁.fold (Fintype.card E)) (eA ▸ c₀) hA hG' ?_ hs)
      rw [eA, Option.map_some, eG]
      exact hb
    · by_cases hn : P.c₁.n = P.c₀.n <;> simp [joinCost, joining, Option.filter, eA, eG, hn]
  have hεκ' : ε ≤ κ := (le_add_of_nonneg_left (fold_nonneg _ _)).trans hεκ
  rw [opening, doomed_send]
  intro sl₀
  rw [doomed_check]
  intro hsl₀
  by_cases hA : ∀ a ∈ listAt cm P.g₀ P.ids₀ f₀, ¬ c.Holds β P.g₀ a
  ·
    refine switch_doomed hcm β P.g₀ P.q₀ P.mp₀ c₀ i₀ k₀ f₀ _ _ sl₀ hL9 r₀ fu
      (fun a ha e => hA a ha ((point_holds β P.g₀ c a).mpr (e ▸ hsl₀))) fun A eA hAw hD =>
        chance_le_of_none hL9 fun u => rounds_all 0 hκ (fun h pt _ => ?_) _ _ _ _
    rw [doomed_send]
    intro sl₁
    rw [doomed_check]
    intro _
    exact switch_free β P.c₁ P.ids₁ k₁ f₁ _ _ sl₁ hε0 hεκ' fun G eG hGw =>
      hε A G eA eG hAw hGw (Or.inl hD)
  ·
    push Not at hA
    obtain ⟨a, ha, hca⟩ := hA
    have hB : ∀ b ∈ listAt cm P.g₁ P.ids₁ f₁, (fun t => claimVal β P.g₁ (cs t) b) ≠
        fun t => (cs t).val := fun b hb' e => hdead a ha b hb' ⟨hca, fun i => congrFun e i⟩
    have hL := listAt_encard hcm P.g₁ P.q₁ P.mp₁ c₁ P.ids₁ f₁
    have h9 : (9 * P.c₁.L : ℕ) / (Fintype.card E : ℚ) ≤ κ :=
      (le_add_of_nonneg_left (fold_nonneg _ _)).trans fu
    refine switch_free β P.c₀ P.ids₀ k₀ f₀ _ _ sl₀ hL9 h9 fun A eA hAw => ?_
    have hu := chance_family (listAt cm P.g₁ P.ids₁ f₁) hL
      (fun b => {u : E | ∑ t : Fin 9, u ^ (t : ℕ) * claimVal β P.g₁ (cs t) b =
        ∑ t : Fin 9, u ^ (t : ℕ) * (cs t).val}) (p := (9 : ℕ) / (Fintype.card E : ℚ))
      (by positivity) fun b hb' => chance_batch _ _ (hB b hb')
    refine le_trans (chance_mono ?_) (hu.trans (le_of_eq ?_))
    swap
    · show (P.c₁.L : ℚ) * _ = _
      push_cast; ring
    intro u hnd
    by_contra hgood
    refine hnd (rounds_plain (listAt cm P.g₁ P.ids₁ f₁) hL (aff_alignW P.g₁ cs u) ?_ _
      (fun b => bitsTab E β P.g₁.kappa b) _ _ _ (fun b hb' e => hgood ⟨b, hb', ?_⟩)
      fun h pt _ _ hne => ?_)
    · refine le_trans ?_ h9
      show (P.c₁.L : ℚ) * _ ≤ _
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hQ]
      push_cast
      have : (0 : ℚ) ≤ P.c₁.L := by positivity
      linarith
    · rw [val_mix (aff_alignW P.g₁ cs u), val_align] at e
      exact e
    · rw [doomed_send]
      intro sl₁
      rw [doomed_check]
      intro hsl₁
      refine switch_doomed hcm β P.g₁ P.q₁ P.mp₁ c₁ i₁ k₁ f₁ _ _ sl₁ hε0 r₁ hεκ
        (fun b hb' e => hne b hb' ?_) fun G eG hGw hD => hε A G eA eG hAw hGw (Or.inr hD)
      rw [ext_bitsTab, ← e]
      exact hsl₁.symm

end Aggregate.Iop.Inner.Open
