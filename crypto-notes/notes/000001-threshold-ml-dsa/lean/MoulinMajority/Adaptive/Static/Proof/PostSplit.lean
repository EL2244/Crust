-- Counterpart under static corruption: `MoulinMajority.Proof.PostSplit`.
import MoulinMajority.Adaptive.Static.Proof.Invariants.Grow
import MoulinMajority.Adaptive.Static.Proof.PostBack
import MoulinMajority.Adaptive.Static.Proof.PostTidy
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.Check.Post (Splits)
variable {G : Setup} {ρ : Task G → Plan} {U : Above G} {k : ℕ} {f₁ f₂ : First U}

def World.Shut (w : World G) (k : ℕ) : Prop := w.Dead k ∨ w.PassedAt k
theorem shut_put (w : World G) (ω : Draw G) : (w.put k ω).Shut k ↔ w.Shut k := by
  simp only [World.Shut, put_dead, passedAt_put]
structure MoveForm (ρ : Task G → Plan) (U : Above G) (k : ℕ) (f₁ f₂ : First U) (x : Move G) (w : World G) (s : U.σ) where
  Z : Type
  pre : PMF Z
  R : Draw G → Z → x.Reply
  W : Draw G → Z → World G
  t : Z → U.σ
  law : ∀ ω, (w.put k ω).Sane ρ →
    step ρ ((withFirst ρ f₁).given k ω) x (w.put k ω, s) = pre.map (fun ζ => (R ω ζ, (W ω ζ).put k ω, t ζ)) ∧
    step ρ ((withFirst ρ f₂).given k ω) x (w.put k ω, s) = pre.map (fun ζ => (R ω ζ, (W ω ζ).put k ω, t ζ))
  same : ∀ ζ ∈ pre.support, ∀ ω ω', (w.put k ω).Sane ρ → (w.put k ω').Sane ρ → ¬ (W ω ζ).Shut k →
    ((W ω ζ).put k ω').Seen → R ω' ζ = R ω ζ ∧ (W ω' ζ).put k ω' = (W ω ζ).put k ω'
theorem splits_of_form (hK : Keeps) (hG : G.Ok) (hρ : Fitting ρ) {x : Move G} {w₀ : World G} {s : U.σ} {ω₀ : Draw G}
    (e₀ : w₀.Explains ρ k ω₀) (F : MoveForm ρ U k f₁ f₂ x (w₀.put k ω₀) s) :
    Splits (fun ω : Draw G => step ρ ((withFirst ρ f₁).given k ω)) (fun ω => step ρ ((withFirst ρ f₂).given k ω))
      (fun ω z => (z.1.put k ω, z.2)) (fun z ω => z.1.Explains ρ k ω) (fun z => z.1.Shut k) x (w₀, s) := by
  have pp (ω : Draw G) : w₀.put k ω = (w₀.put k ω₀).put k ω := (put_put ..).symm
  have ee (ω : Draw G) : w₀.Explains ρ k ω ↔ ((w₀.put k ω₀).put k ω).Sane ρ := by rw [World.Explains, pp]
  have mem (ζ) (hζ : ζ ∈ F.pre.support) (ω) (e : w₀.Explains ρ k ω) : Moves ρ ((w₀.put k ω₀).put k ω) x
      (F.R ω ζ, (F.W ω ζ).put k ω) := by
    have m : (F.R ω ζ, (F.W ω ζ).put k ω, F.t ζ) ∈ (step ρ ((withFirst ρ f₁).given k ω) x ((w₀.put k ω₀).put k ω, s)).support := by
      rw [(F.law ω ((ee ω).1 e)).1, PMF.support_map]; exact ⟨ζ, hζ, rfl⟩
    exact (hK G ρ hG hρ).2.2 U _ x _ _ m
  have sane (ζ) (hζ : ζ ∈ F.pre.support) (ω) (e : w₀.Explains ρ k ω) : ((F.W ω ζ).put k ω).Sane ρ :=
    (hK G ρ hG hρ).2.1 x _ _ ((ee ω).1 e) (mem ζ hζ ω e)
  refine ⟨F.Z, F.pre, fun ω ζ => (F.R ω ζ, (F.W ω ζ).put k ω, F.t ζ), fun ω e => ?_, fun ζ hζ ω e => ?_⟩
  · dsimp only; rw [pp]; exact F.law ω ((ee ω).1 e)
  dsimp only
  refine ⟨by rw [put_put], by rw [World.Explains, put_put]; exact sane ζ hζ ω e, ?_⟩
  by_cases sh : (F.W ω ζ).Shut k
  · exact .inl ((shut_put _ ω).2 sh)
  refine .inr fun ω' => ⟨fun e' => ?_, fun ⟨e', eq⟩ => ?_⟩
  · rw [World.Explains, put_put] at e'
    have t₀ : ((w₀.put k ω₀).put k ω).Tidy ρ := ((ee ω).1 e).toTidy
    have tw : ((w₀.put k ω₀).put k ω').Tidy ρ := by have := tidy_put k ω' hG t₀; rwa [put_put] at this
    have g : ((w₀.put k ω₀).put k ω').Grows ((F.W ω ζ).put k ω') := by
      have := grows_put k ω' t₀ (grows_move hG hρ ((ee ω).1 e) (mem ζ hζ ω e))
      simp only [put_put] at this ⊢; exact this
    have e'' : w₀.Explains ρ k ω' := (ee ω').2 ⟨tw, seen_back hG hρ tw g e'⟩
    obtain ⟨r, wq⟩ := F.same ζ hζ ω ω' ((ee ω).1 e) ((ee ω').1 e'') sh e'.seen
    refine ⟨e'', ?_⟩
    simp only [r, wq, put_put]
  · simp only [Prod.mk.injEq, put_put] at eq
    rw [World.Explains, put_put, ← eq.2.1]
    exact sane ζ hζ ω' e'
end MoulinMajority.Adaptive
