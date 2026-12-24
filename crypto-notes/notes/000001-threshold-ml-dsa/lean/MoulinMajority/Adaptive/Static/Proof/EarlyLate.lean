-- Counterpart under static corruption: `MoulinMajority.Proof.EarlyLate`.
import Moulin.Proof.Majority.Early.Mix
import Moulin.Proof.Majority.Early.Reply
import MoulinMajority.Adaptive.Static.Proof.FlowBase
import MoulinMajority.Adaptive.Static.Proof.PostPlan
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.Check (val_mix avg_congr_on avg_swap)
open MoulinMajority.Check.Early (Mix)
open scoped ENNReal
variable {G : Setup} {V α β γ : Type} {U : Above G} (ρ : Task G → Plan)

theorem early_run_bind (p : Laws U β) (f : β → Laws U γ) (s : U.σ) : (p >>= f) s = (p s).bind fun y => f y.1 y.2 := rfl
theorem early_run_pure (b : β) (s : U.σ) : (pure b : Laws U β) s = .pure (b, s) := rfl
theorem early_run_map (f : β → γ) (p : Laws U β) (s : U.σ) : (f <$> p) s = (p s).bind fun y => .pure (f y.1, y.2) := rfl
theorem pick_bind (q : PMF β) (f : β → Laws U γ) (s : U.σ) : (U.pick q >>= f) s = q.bind fun b => f b s := by
  rw [early_run_bind, Above.pick, PMF.bind_map]; rfl

structure DrawsLate (ν : PMF V) (M : World G → Prop) (μ : Mode G (Laws U)) (μ' : V → Mode G (Laws U)) : Prop where
  stay : ∀ (w : World G) x y, w.Sane ρ → Moves ρ w x y → M w → M y.2
  mix : ∀ x (w : World G) (s : U.σ), w.Sane ρ →
    Mix ν (fun y : (x.Reply × World G) × U.σ => ¬ M w ∧ M y.1.2) (answer ρ μ x w s) fun v => answer ρ (μ' v) x w s
variable {ρ} {ν : PMF V} {M : World G → Prop} {μ : Mode G (Laws U)} {μ' : V → Mode G (Laws U)}
theorem DrawsLate.worth (L : DrawsLate ρ ν M μ μ') (hK : Keeps) (hG : G.Ok) (hρ : Fitting ρ) (pay : Pay U α) (A) (s : U.σ) :
    MoulinMajority.Adaptive.worth ρ μ pay A s = avg ν fun v => MoulinMajority.Adaptive.worth ρ (μ' v) pay A s := by
  obtain ⟨k0, k1, k2⟩ := hK G ρ hG hρ
  have keep (μ : Mode G (Laws U)) (x z) (e : z.1.Sane ρ) : ∀ r ∈ (step ρ μ x z).support, r.2.1.Sane ρ :=
    fun r hr => k1 x z.1 _ e (k2 U μ x z r hr)
  have mix (x) (z : World G × U.σ) (e : z.1.Sane ρ) :
      Mix ν (fun r => ¬ M z.1 ∧ M r.2.1) (step ρ μ x z) fun v => step ρ (μ' v) x z :=
    (L.mix x z.1 z.2 e).map _ fun _ h => h
  exact val_mix ν _ (·.1.Sane ρ) (M ·.1) (keep μ) (fun v => keep (μ' v))
    (fun x z e m r hr => L.stay _ _ _ e (k2 U μ x z r hr) m)
    (fun v x z e m => (mix x z e).eq (fun _ h => h.1 m) v) (fun x z e _ => (mix x z e).1)
    (fun x z e _ v v' r n => (mix x z e).2 v v' r fun h => n h.2) A _ k0
end MoulinMajority.Adaptive
