import Ml87.Glaze.Game.Statement.Parted
import Ml87.Glaze.Game.Proof.Seeded.Cells
import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.PartsTable
-- A copy of `Glaze.Game.Proof.Parts.Fair` at the constants of ML-DSA-87.
/-! # The parts of the cuts are independent -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Subgaussian Function Classical Seeding
open Finset hiding image
open scoped ENNReal
variable {V W I : Type}

theorem two_apply (p : PMF V) (p' : PMF W) (x : V × W) : (p.bind fun a => p'.map (a, ·)) x = p x.1 * p' x.2 := by
  rw [PMF.bind_apply, tsum_eq_single x.1, PMF.map_apply, tsum_eq_single x.2, if_pos rfl]
  · exact fun b hb => if_neg fun e => hb (congrArg Prod.snd e).symm
  · intro a ha
    refine mul_eq_zero_of_right _ ((PMF.map_apply ..).trans (ENNReal.tsum_eq_zero.2 fun b => if_neg fun e => ha ?_))
    exact (congrArg Prod.fst e).symm
theorem mean_pi_split [Fintype I] {B : I → Type} (P : ∀ i, PMF (B i)) (i : I) (g : (∀ i, B i) → ℝ≥0∞) :
    mean (pi P) g = mean (P i) fun b => mean (pi fun j : {j // j ≠ i} => P j) fun w => g ((Equiv.piSplitAt i B).symm (b, w)) := by
  have : pi P = ((P i).bind fun b => (pi fun j : {j // j ≠ i} => P j).map (b, ·)).map (Equiv.piSplitAt i B).symm := by
    ext y
    rw [map_equiv_apply, two_apply, pi_apply, pi_apply, ← mul_prod_erase _ _ (mem_univ i)]
    exact congrArg _ (prod_subtype (p := (· ≠ i)) _ (by simp) fun j => P j (y j))
  rw [this, mean_map, mean_bind]
  simp only [mean_map]

namespace Cut
/-- The mass of a value is the product of the masses of its parts. -/
def Product (σ : Cut V) (μ : PMF V) : Prop := ∀ v, μ v = ∏ i, σ.β i (σ.e v i)
theorem Product.fair {σ : Cut V} {μ : PMF V} (h : σ.Product μ) : σ.Fair μ := fun i => by
  have e : μ = (pi σ.β).map σ.e.symm := PMF.ext fun v => by rw [map_equiv_apply, h, pi_apply]; rfl
  refine ext_mean fun g => ?_
  simp only [e, mean_bind, mean_map, Equiv.apply_symm_apply, mean_pi_split σ.β i]
  refine mean_congr _ fun b _ => ((mean_const (σ.β i) _).symm.trans (mean_congr _ fun b' _ => mean_congr _ fun w _ => ?_))
  refine congrArg (fun x => g (σ.e.symm x)) (funext fun j => ?_)
  by_cases c : j = i
  · subst c; simp
  · simp [c, Equiv.piSplitAt]
theorem product_one (μ : PMF V) : (one μ).Product μ := fun v => (Fintype.prod_unique (ι := Unit) fun _ => μ v).symm
theorem Product.both {σ : Cut V} {τ : Cut W} {μ ν} (h : σ.Product μ) (h' : τ.Product ν) :
    (σ.both τ).Product (μ.bind fun a => ν.map (a, ·)) := fun v => by
  rw [two_apply, h, h']; exact (Fintype.prod_sum_type fun i => (σ.both τ).β i ((σ.both τ).e v i)).symm
theorem product_all [Fintype I] {σ : I → Cut V} {μ : I → PMF V} (h : ∀ i, (σ i).Product (μ i)) : (all σ).Product (pi μ) := fun v => by
  rw [pi_apply, prod_congr rfl fun i _ => h i (v i)]
  exact (Fintype.prod_sigma fun y => (all σ).β y ((all σ).e v y)).symm
theorem Product.along {σ : Cut W} {ν} (h : σ.Product ν) (e : V ≃ W) : (σ.along e).Product (ν.map e.symm) := fun v => by
  rw [map_equiv_apply]; exact h _
theorem Product.of_mean {σ : Cut V} {μ ν} (h : σ.Product ν) (e : ∀ g, mean μ g = mean ν g) : σ.Product μ := ext_mean e ▸ h
theorem fair_one (μ : PMF V) : (one μ).Fair μ := (product_one μ).fair
theorem product_each {n : ℕ} {σ : Fin n → Cut V} {μ : Fin n → PMF V} (h : ∀ i, (σ i).Product (μ i)) : (all σ).Product (each n μ) :=
  pi_eq_each μ ▸ product_all h
theorem product_unif [Fintype I] [Fintype V] [Nonempty V] [Fintype (I → V)] :
    (all fun _ : I => one (Common.unif V)).Product (Common.unif (I → V)) := pi_unif (ι := I) (β := V) ▸ product_all fun _ => product_one _
theorem fair_both {σ : Cut V} {τ : Cut W} {μ ν} (h : σ.Fair μ) (h' : τ.Fair ν) : (σ.both τ).Fair (μ.bind fun a => ν.map (a, ·)) := fun i => by
  refine ext_mean fun g => ?_
  simp only [mean_bind, mean_map]
  rcases i with i | i
  · rw [h.mean i]
    refine mean_congr _ fun b _ => mean_congr _ fun v _ => mean_congr _ fun w _ => congrArg g ((σ.both τ).e.injective ?_)
    rw [Equiv.apply_symm_apply]
    funext j
    rcases j with j | j
    · by_cases c : j = i
      · subst c; simp [both]
      · simp [both, c]
    · simp [both]
  · rw [funext fun v => h'.mean i fun w => g (v, w), mean_comm]
    refine mean_congr _ fun b _ => mean_congr _ fun v _ => mean_congr _ fun w _ => congrArg g ((σ.both τ).e.injective ?_)
    rw [Equiv.apply_symm_apply]
    funext j
    rcases j with j | j
    · simp [both]
    · by_cases c : j = i
      · subst c; simp [both]
      · simp [both, c]
theorem fair_along {σ : Cut W} {ν} (h : σ.Fair ν) (e : V ≃ W) : (σ.along e).Fair (ν.map e.symm) := fun i => by
  refine ext_mean fun g => ?_
  simp only [mean_bind, mean_map]
  rw [h.mean i]
  exact mean_congr _ fun b _ => mean_congr _ fun v _ => congrArg g (by simp [along])
theorem fair_of_mean {σ : Cut V} {μ ν} (h : σ.Fair ν) (e : ∀ g, mean μ g = mean ν g) : σ.Fair μ := ext_mean e ▸ h
theorem fair_blocks (k : ℕ) : (blocks k).Fair (Common.unif _) :=
  (unif_map_equiv ((finProdFinEquiv.symm.arrowCongr (.refl (Fin 256))).trans (.curry (Fin k) (Fin 136) _)).symm) ▸ (product_unif.along _).fair
end Cut
open Cut

variable {Γ : Setting} {ρ : Row}
theorem Ora₄.product (z : Ora₄ ρ) : z.cut.Product z.law := by
  cases z
  case stream => exact (product_unif.both (product_one _)).of_mean fun g => by rw [← unif_prod]; rfl
  case whole =>
    refine (((product_all fun _ => product_one _).both (product_all fun _ => product_one _)).along _).of_mean fun g => ?_
    simp only [Ora₄.law, deal, mean_bind', mean_pure', mean_map, mean_bind, indep_pi]
    refine congrArg _ (funext fun p => ?_)
    have e (G : Finset (Party ρ)) : ((ρ.noise G).elim (pure 0) fun a => (∑ U with Disjoint U.1 G, p U + ·) <$> wide ρ a) =
        ((ρ.noise G).elim (pure 0) fun a => wide ρ a).map (· + ρ.under p G) := by
      rw [Row.under]
      rcases ρ.noise G with _ | a
      · exact ext_mean fun φ => by simp
      · exact congrArg (PMF.map · _) (funext fun y => add_comm ..)
    simp only [e, pi_map, mean_map]; rfl
  all_goals exact product_one _
namespace Streams
variable {P : Routine Γ.Δ Γ.R} {N : Tapes P.draws} {τ : Cut N.Tape}
theorem cut_fair (h : τ.Fair N.law) (z : Ora₅ Γ) : (cut N τ z).Fair (law N z) := by
  cases z
  case pool =>
    refine (((product_each fun _ => product_one _).both (product_unif.both (product_unif.both (product_one _)))).of_mean fun g => ?_).fair
    simp only [law, mean_bind', mean_pure', mean_map, mean_bind]
  case commit => exact h
  case block =>
    refine ((((product_one _).both ((product_one _).both ((product_one _).both product_unif))).along _).of_mean fun g => ?_).fair
    simp only [law, sealing, mean_bind', mean_pure', mean_map, mean_bind]; rfl
  all_goals exact fair_one _
theorem tries_product (P : Routine Γ.Δ Γ.R) : (triesCut P).Product (tries P).law :=
  ((product_one _).both (product_each fun _ => (product_one _).both (product_each fun _ =>
    (product_each fun _ => product_one _).both product_unif))).of_mean
    fun g => rfl
end Streams

namespace OnParts
theorem vectors_fair : vectors.Fair Rotation.spec.law := by
  have := (product_all (μ := Spec.kept) fun t => product_one (Spec.kept t)).fair
  rwa [← indep_pi] at this
theorem twist_fair {ω : Cut Γ.R.Word} (h : ω.Fair Γ.R.law) : (twistCut ω).Fair Γ.R.twist := by
  refine fair_of_mean (fair_along (fair_both h (product_unif.both (product_one _)).fair) _) fun g => ?_
  simp only [Rotation.twist, mean_bind', mean_pure', mean_map, mean_bind, unif_prod]; rfl
theorem glaze_fair {ω : Cut Γ.R.Word} (h : ω.Fair Γ.R.law) (z) : (glazeCut ω z).Fair ((OnEngine.glaze Γ).ν z) := by
  rcases z with z | (z | z) | z
  case inr.inl.inr => cases z <;> first | exact twist_fair h | exact fair_one _
  all_goals exact fair_one _
theorem step_refused {P : Routine Γ.Δ Γ.R} {N : Tapes P.draws} (u : Streams.Supply N) (i run id b) (s : State₂ Γ) (t)
    (h : ¬ ∃ p ∈ s.1.2.1.pools id, p.tag ≠ none ∧ b < p.blocks ∧ p.stage b = .fresh) :
    Streams.step₂ u i run (.inr (.commit id b)) s t = pure ((.inner .refused, s), t) := by
  have e : control s.1.1 i run (.inr (.commit id b)) s.1.2.1 = pure (.refused, s.1.2.1) := by
    simp only [control]
    split
    · next p e => exact if_neg fun k => h ⟨p, e, k⟩
    · rfl
  show Prog.bind (_ <$> ((control s.1.1 i run (.inr (.commit id b)) s.1.2.1).serve _ _).serve _ _) _ = _
  rw [e]; rfl
theorem checked_early {P : Routine Γ.Δ Γ.R} (N : Tapes P.draws) (oneKey d) :
    Early (Streams.protocol N oneKey d).scheme (Streams.checked N oneKey d) := by
  rintro i run (x | ⟨x, os⟩) c s y hy
  · exact nomatch (show y ∈ none from hy)
  have no {y} (h : y ∈ (none : Option ((Streams.protocol N oneKey d).scheme.Out × List (Common.Threshold.Note (types Γ))))) : False := nomatch h
  cases x
  case' pool1 | pool2 | pool3 | pool4 | pool5 | pool6 | pool7 | reveal | score | prove | answer => exact (no hy).elim
  next id b =>
  by_cases h : ∃ p ∈ s.1.1.1.1.2.1.pools id, p.tag ≠ none ∧ b < p.blocks ∧ p.stage b = .fresh
  · exact (no ((if_pos h).symm.trans hy).symm.symm).elim
  obtain rfl : _ = y := Option.some.inj ((if_neg h).symm.trans hy)
  refine ⟨.ask (.inl (.inr (.commit c (id, i, b)))) fun _ => .ret (), ?_⟩
  show _ <$> Prog.via _ (if Empty₃ (.inr (.commit id b, os)) then _ else _) = _
  rw [if_neg (by simp [Empty₃])]
  refine congrArg (Prog.ask _) (funext fun v => ?_)
  show Prog.bind (Prog.via _ (_ <$> (Streams.step₂ _ i run (.inr (.commit id b)) s.1.1.1 s.1.2).serve _ _)) _ = _
  rw [step_refused _ _ _ _ _ _ _ h]; rfl
theorem cutsFair : CutsFair := ⟨fun _ z => z.product.fair, vectors_fair, fair_blocks, fun _ => ⟨fun _ => twist_fair,
  fun P => ⟨(Streams.tries_product P).fair, fun N => ⟨fun _ => Streams.cut_fair, checked_early N⟩⟩⟩⟩
theorem all_fair {ω : Cut Γ.R.Word} (h : ω.Fair Γ.R.law) (D : Draws Γ.Δ Γ.R) (oneKey d) :
    ∀ z, (All.cuts ω D oneKey d z).Fair ((All.protocol D oneKey d).ν z)
  | .inl z => glaze_fair h z
  | .inr z => z.product.fair
theorem streams_fair {ω : Cut Γ.R.Word} (h : ω.Fair Γ.R.law) {P : Routine Γ.Δ Γ.R} {N : Tapes P.draws} {τ : Cut N.Tape} (h' : τ.Fair N.law)
    (oneKey d) : ∀ z, (Streams.cuts ω N τ oneKey d z).Fair ((Streams.protocol N oneKey d).ν z)
  | .inl (.inl z) => glaze_fair h z
  | .inl (.inr z) => Streams.cut_fair h' z
  | .inr z => z.product.fair
end OnParts

end Glaze.Game
