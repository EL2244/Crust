import Sylvanite.Proof.Math.Uc.Closed
import Sylvanite.Proof.Math.Uc.Sealed
/-! The sealed simulation theorem in closed form from the cores, and its transfer under a change of leakage. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Model Bridge
variable {F Leak : Type} [Field F] [DecidableEq F] {S : Scheme Bytes (RB Bytes Block) Leak}
  {C : S.ClientSim} {P : Shape S C Digest F} {U : Aux P} {free : Bytes → Prop}
  {Z : Suite} [Nonempty (Fin Z.P.m)] {D : Z.Setup} {k : Numbers}
  {red : ℕ → Final.Rom.Adv Srv (Srv.Ans Leak) Scheme.Forgery → Z.OmuAdv}

namespace Cores
variable (h : Cores U free D k red)
include h

theorem simulatesSealed : SimulatesSealed (free := free) (fun lim E => real S lim E true) S
    (P.simulator encD) D (fun lim u qH m E => red u (forger P encD U.tools lim qH m E)) k := by
  intro m lim E n g T hm w hg hu hT
  obtain ⟨w, hg⟩ := within_sealed (m := m) w hg
  obtain ⟨f₁, f₂, f₃, f₄, f₅, f₆⟩ := forger_bound (lim := lim) (m := m) h.setting (bound_of w hg)
  have c₀ := (counts h.nOut hT).1
  have o := h.omu _ _ T (atServers f₁ f₂ f₃ f₄ f₅ f₆) hu rfl rfl rfl
    (by simp only [Count.work]; omega)
  refine ⟨(adv_le_of_close (h.before_mauls (v := false) (εD := 0) nofun hm w hg
    (fun x hx => (mauled_sealed E x hx).imp_right .inr) hT (d := 0) zero_le)).trans
    ((add_le_add o.1 le_rfl).trans (le_of_eq ?_)), o.2⟩
  simp only [bound, add_assoc, add_zero]

end Cores

section
variable {Leak' : Type} {real : ℕ∞ → Env Final.Rom free Leak Bool → ℝ≥0∞}
  {real' : ℕ∞ → Env Final.Rom free Leak' Bool → ℝ≥0∞} {S' : Scheme Bytes (RB Bytes Block) Leak}
  {X : Simulator Final.Rom World.strings Leak} {r : ℕ∞ → ℕ → ℕ → ℕ → Env Final.Rom free Leak Bool → Z.OmuAdv}
  (f : Leak → Leak') (a : S.reqId = S'.reqId) (b : S.nOut = S'.nOut)
  (e : ∀ lim E, real' lim E = real lim (seeing (Call.relabel f) E))
include a b e

theorem SimulatesSealed.mapLeak (h : SimulatesSealed real S X D r k) :
    SimulatesSealed real' (S'.mapLeak f) (X.mapLeak f) D
      (fun lim u qH m E => r lim u qH m (seeing (Call.relabel f) E)) k := fun m lim E n g T hm w hg hu hT => by
  have b' : S.nOut = (S'.mapLeak f).nOut := b
  rw [e, ideal_mapLeak, ← ideal_congr a b, ← b']
  simp only [seeing_sealed]
  exact h m lim _ n g T (b' ▸ hm) (w.seeing _) (hg.seeing _) hu hT
end

end Sylvanite.Final.Uc
