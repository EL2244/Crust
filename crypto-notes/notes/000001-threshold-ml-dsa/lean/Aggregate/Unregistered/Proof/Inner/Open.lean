import Aggregate.Inner.Proof.Opening.Live
import Aggregate.Inner.Proof.Opening.Main
import Aggregate.Unregistered.Statement.Inner.Open
open Aggregate.Iop.Inner.Open

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Inner.Any.Open

open Aggregate.Iop.Inner.Open (Pins ext)

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E]

def pad (cs : Fin 7 → Claim E) (t : Fin 9) : Claim E := if h : t.val < 7 then cs ⟨t, h⟩ else ⟨0, 0, 0, 0⟩

omit [Fintype E] in
theorem sum_pad (cs : Fin 7 → Claim E) (f : ℕ → Claim E → E) (h : ∀ t, f t ⟨0, 0, 0, 0⟩ = 0) :
    ∑ t : Fin 9, f t (pad cs t) = ∑ t : Fin 7, f t (cs t) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp [pad, h]

theorem opening_eq (β : Module.Basis (Fin 64) (ZMod 2) K) (cm : ℕ → K) (P : Pins) (f₀ f₁ : Tab K)
    (c : PointClaim E) (cs : Fin 7 → Claim E) :
    opening β cm P f₀ f₁ c cs = Inner.Open.opening β cm P f₀ f₁ c (pad cs) := by
  have h1 : ∀ u : E, ∑ t : Fin 9, u ^ (t : ℕ) * (pad cs t).val = ∑ t : Fin 7, u ^ (t : ℕ) * (cs t).val :=
    fun u => sum_pad cs (fun t x => u ^ t * x.val) fun _ => by simp
  have h2 : ∀ (u : E) (pr pc pt : ℕ → E), ∑ t : Fin 9, u ^ (t : ℕ) * eqPt P.g₁.logMsg (pad cs t).prow pr *
      Open.ext P.g₁.kappa (pad cs t).wcol pc * Open.ext 6 (pad cs t).wbit pt =
      ∑ t : Fin 7, u ^ (t : ℕ) * eqPt P.g₁.logMsg (cs t).prow pr * Open.ext P.g₁.kappa (cs t).wcol pc *
        Open.ext 6 (cs t).wbit pt := fun u pr pc pt =>
    sum_pad cs (fun t x => u ^ t * eqPt P.g₁.logMsg x.prow pr * Open.ext P.g₁.kappa x.wcol pc * Open.ext 6 x.wbit pt)
      fun _ => by simp [Open.ext]
  unfold opening Inner.Open.opening
  simp only [h1, h2]

omit [Algebra K E] [Fintype E] in
theorem pad_holds (β : Module.Basis (Fin 64) (ZMod 2) K) (g : Group) (cs : Fin 7 → Claim E) (b : Tab K) :
    (∀ i, (pad cs i).Holds β g b) ↔ ∀ i, (cs i).Holds β g b := by
  refine ⟨fun h i => by simpa [pad] using h ⟨i, by omega⟩, fun h i => ?_⟩
  unfold pad
  split_ifs
  · exact h _
  · simp [Claim.Holds]

theorem open_sound : OpenStmt := by
  intro K E _ _ _ _ _ _ β cm P κ hc hP f₀ f₁ c cs h
  rw [opening_eq]
  exact Inner.Open.open_sound K E β cm P κ hc hP f₀ f₁ c _ fun a ha b hb hh =>
    h a ha b hb ⟨hh.1, (pad_holds β _ cs b).1 hh.2⟩

theorem open_live : OpenLiveStmt := by
  intro K E _ _ _ _ _ _ β cm P κ δ a hc hP h0 h1 h2 ha hne b f₀ f₁ c cs hb hf₀ hf₁ hcl hcs
  rw [opening_eq]
  exact Inner.Open.open_live K E β cm P κ δ a hc hP h0 h1 h2 ha hne b f₀ f₁ c _ hb hf₀ hf₁ hcl
    ((pad_holds β _ cs b).2 hcs)

end Aggregate.Iop.Inner.Any.Open
