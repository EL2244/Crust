import Moulin.Proof.Engine.RunHub
import MoulinUnaided.Carries.Proof.Engine.RunLaw
open Common
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α : Type}
variable (H : Bytes → Out) (U : Upper F) (ρ : Rules G) (i : ℕ)
section
variable (s : Crs G) (μ : Mode F)
def awaitsC : Att F α → World G → U.σ → PMF (Got G × Option (Paused U α))
  | .ret _, _, _ => .pure (noGot, none)
  | .coin n k, w, u => (PMF.uniformOfFintype (Fin (n + 1))).bind fun c => awaitsC (k c) w u
  | .ask x K, w, u => if x.Touches i then touch H U i s μ x K w u else
    (lawMoveC H U ρ s μ x w u).bind fun r => awaitsC (K r.1.1) r.1.2 r.2
def beforeC : Att F α → World G → U.σ → PMF (Option (Begun U α))
  | .ret _, _, _ => .pure none
  | .coin n k, w, u => (PMF.uniformOfFintype (Fin (n + 1))).bind fun c => beforeC (k c) w u
  | .ask x K, w, u => (begins U ρ i s μ x K w u).elim
    ((lawMoveC H U ρ s μ x w u).bind fun r => beforeC (K r.1.1) r.1.2 r.2) fun y => .pure (some y)
end
def hubAtC : Network G (Option (Paused U α))
  | _, none => .pure (noGot, none)
  | m, some y => let z := y.w.after y.μ i y.a (.inr (m, noCont)); awaitsC H U ρ i y.s y.μ (y.K z.1) z.2 y.u
def endingC (φ : Payoff U α) (kept : Kept G) : Option (Paused U α) → ℝ≥0∞
  | none => 0
  | some y => let z := y.w.after y.μ i y.a (.inl (some kept)); earnsC H U ρ y.s y.μ φ (y.K z.1) z.2 y.u
variable {H U ρ i} {s : Crs G} {μ : Mode F}
theorem before_supportC {A : Att F α} {w u y} (h : some y ∈ (beforeC H U ρ i s μ A w u).support) :
    ∃ t : Task G, t.Ok ∧ (honest t.old).head? = some y.2.1 ∧ y.1 = scene ρ s t := by
  induction A generalizing w u with
  | ret f => cases (PMF.mem_support_pure_iff _ _).1 h
  | coin n k ih => obtain ⟨c, -, hc⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; exact ih c hc
  | ask x K ih =>
    rw [beforeC] at h
    cases hb : begins U ρ i s μ x K w u with
    | none => rw [hb] at h; obtain ⟨r, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; exact ih _ hr
    | some z =>
      rw [hb] at h
      cases (PMF.mem_support_pure_iff _ _).1 h
      cases x with
      | start j t =>
        rw [begins] at hb
        split at hb
        next hs => cases hb; exact ⟨t, hs.2.1.1, hs.2.2, rfl⟩
        next => cases hb
      | _ => cases hb
end Moulin.Engine
