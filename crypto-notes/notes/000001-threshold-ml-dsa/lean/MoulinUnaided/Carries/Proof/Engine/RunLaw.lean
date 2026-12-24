import Moulin.Proof.Engine.RunLaw
import MoulinUnaided.Carries.Proof.Model.Rules
open Common Common.Coin Shared.Circuit Shared.Circuit.Stock Moulin.Base
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α β γ : Type} (H : Bytes → Out) (U : Upper F)

variable (ρ : Rules G) (s : Crs G) (μ : Mode F)
def lawMoveC (x : Move F) (w : World G) (u : U.σ) : PMF ((x.Reply × World G) × U.σ) := lawU H U (answerC ρ s μ x w) u
def earnsC (φ : Payoff U α) (A : Att F α) (w : World G) (u : U.σ) : ℝ≥0∞ :=
  mean (lawU H U (A.serve (answerC ρ s μ) w) u) fun r => φ r.1.1 r.1.2 r.2
variable (φ : Payoff U α)
theorem earns_retC (f : α) (w : World G) (u : U.σ) : earnsC H U ρ s μ φ (.ret f) w u = φ f w u :=
  mean_pure _ _
theorem earns_coinC (n : ℕ) (k : Fin (n + 1) → Att F α) (w : World G) (u : U.σ) : earnsC H U ρ s μ φ (.coin n k) w u =
    mean (PMF.uniformOfFintype (Fin (n + 1))) fun i => earnsC H U ρ s μ φ (k i) w u := by
  show mean (lawU H U (.coin n fun i => (k i).serve _ w) u) _ = _
  rw [lawU_coin, mean_bind]; rfl
theorem earns_askC (x : Move F) (K : x.Reply → Att F α) (w : World G) (u : U.σ) : earnsC H U ρ s μ φ (.ask x K) w u =
    mean (lawMoveC H U ρ s μ x w u) fun r => earnsC H U ρ s μ φ (K r.1.1) r.1.2 r.2 := by
  show mean (lawU H U (answerC ρ s μ x w >>= fun r => (K r.1).serve _ r.2) u) _ = _
  rw [lawU_bind, mean_bind]; rfl
theorem earns_addC (φ' : Payoff U α) (A : Att F α) (w : World G) (u : U.σ) :
    earnsC H U ρ s μ (fun f w u => φ f w u + φ' f w u) A w u = earnsC H U ρ s μ φ A w u + earnsC H U ρ s μ φ' A w u :=
  mean_add _ _ _
theorem earns_le_oneC (h : ∀ f w u, φ f w u ≤ 1) (A : Att F α) (w : World G) (u : U.σ) : earnsC H U ρ s μ φ A w u ≤ 1 :=
  mean_le_one _ fun _ => h _ _ _

variable (𝒜 : Adv F α) (event : α → U.σ → Prop)
def onPlantC (μ : Crs G → Trapdoor G → Mode F) (φ : Payoff U α) (s : Crs G) : ℝ≥0∞ :=
  mean (distM H U.init) fun r => mean (plantLaw G) fun π =>
    earnsC H U ρ (s.withTrapdoor π) (μ (s.withTrapdoor π) π) φ (𝒜 r.1 (s.withTrapdoor π)) .empty r.2
theorem Frame.mean_playC (μ : Crs G → Trapdoor G → Mode F) (g : (α × World G) × U.σ → ℝ≥0∞) :
    mean (distM H (U.play fun k => do let π ← trapdoor; runsC ρ (s.withTrapdoor π) (μ (s.withTrapdoor π) π) 𝒜 k)) g =
      mean (distM H U.init) fun r => mean (plantLaw G) fun π =>
        mean (lawU H U ((𝒜 r.1 (s.withTrapdoor π)).serve (answerC ρ (s.withTrapdoor π) (μ (s.withTrapdoor π) π)) .empty) r.2) g := by
  rw [Upper.play, lawM_bind, mean_bind]
  refine congrArg _ (funext fun r => ?_)
  show mean (lawU H U (trapdoor >>= _) r.2) g = _
  rw [lawU_bind, lawU_plant, PMF.bind_map, mean_bind]; rfl
theorem solve_eqC (i : ℕ) (back : Bool) (own : Code G) : distM H (solveC ρ 𝒜 U event i back s own) true =
    onPlantC H U ρ 𝒜 (fun s π => hybridC ρ s π i own back) (fun f w u => if event f u ∧ i ∈ w.passed then 1 else 0) s := by
  rw [solveC, Frame.lawM_true]
  have := Frame.mean_playC H U ρ s 𝒜 (fun s π => hybridC ρ s π i own back)
    (fun r => if event r.1.1 r.2 ∧ i ∈ r.1.2.passed then 1 else 0)
  refine (Eq.trans ?_ this).trans rfl
  congr 1; funext r; obtain ⟨⟨f, v⟩, w⟩ := r; exact Frame.lawM_pure_true H _
theorem won_eqC (i : ℕ) (back : Bool) (own : Code G) : wonC H ρ 𝒜 U event i back own = (mean (lawH 0 crs)
    (onPlantC H U ρ 𝒜 (fun s π => hybridC ρ s π i own back) fun f w u => if event f u ∧ i ∈ w.passed then 1 else 0)).toReal := by
  rw [wonC, PrM, Frame.lawM_true, lawM_string]
  exact congrArg _ (congrArg _ (funext fun s => solve_eqC H U ρ s 𝒜 event i back own))
theorem planted_eqC (μ : Crs G → Trapdoor G → Mode F) : plantedC H ρ 𝒜 U event μ =
    (mean (lawH 0 crs) (onPlantC H U ρ 𝒜 μ fun f _ u => if event f u then 1 else 0)).toReal := by
  rw [plantedC, PrM, Frame.lawM_true, lawM_string]
  refine congrArg _ (congrArg _ (funext fun s => ?_))
  rw [Frame.lawM_true]
  refine (Eq.trans ?_ (Frame.mean_playC H U ρ s 𝒜 μ fun r => if event r.1.1 r.2 then 1 else 0)).trans rfl
  congr 1; funext r; obtain ⟨⟨f, v⟩, w⟩ := r; exact Frame.lawM_pure_true H _
end Moulin.Engine
