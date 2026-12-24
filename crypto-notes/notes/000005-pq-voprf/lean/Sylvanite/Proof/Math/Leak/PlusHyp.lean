import Sylvanite.Proof.Math.Leak.Plus
import Sylvanite.Proof.Math.Live.RateDefs
import Sylvanite.Proof.Math.Protocol.Final
/-! What the client theorems ask of a suite carries over to the suite that hands out its leakage. -/
open ENNReal
namespace Sylvanite
open Privacy Suite
open _root_.Sylvanite.Comp hiding pure bind

/-! ### Another prover over the same queries and masks -/

namespace Suite
variable (S : Suite) {Pf : Type}
  (pr : ClSt S.H → S.P.FullKey → S.P.ClWit → S.cl.Mask → Comp S.cl.Q S.cl.R (Option Pf))
  (vf : ClSt S.H → S.P.FullKey → Pf → Comp S.cl.Q S.cl.R Bool)

noncomputable abbrev withCl : Suite :=
  { S with cl := { Q := S.cl.Q, R := S.cl.R, Mask := S.cl.Mask, Proof := Pf
                   decP := Classical.decEq _, prove := pr, verify := vf } }

variable {S pr vf}
def toEnc (c : S.Enc) : (S.withCl pr vf).Enc := ⟨c.w, c.β, c.r, c.e₀, c.mask⟩
def ofKey (k : (S.withCl pr vf).ClientKey) : S.ClientKey := ⟨k.kid, k.K⟩

theorem muOf_withCl (xs γ) : (S.withCl pr vf).muOf xs γ = S.muOf xs γ := by
  funext j; unfold muOf; cases xs j <;> rfl

theorem blindOf_withCl (xs γ) : (S.withCl pr vf).blindOf xs γ = S.blindOf xs γ := by
  funext j; unfold blindOf; cases xs j <;> rfl

theorem encCoins_withCl (h xs) :
    (S.withCl pr vf).encCoins h xs = (S.encCoins h xs).map (Option.map toEnc) := by
  classical
  simp only [encCoins, Bind.bind, PMF.map_bind, muOf_withCl]
  refine congrArg _ (funext fun w => ?_)
  split_ifs
  · exact (PMF.pure_map (Option.map toEnc) none).symm
  · simp only [PMF.map_bind, Pure.pure, PMF.pure_map]; rfl

/-- A simulator that reads the same projection. -/
abbrev simOf (X : S.cl.Sim) (sim : ClSt S.H → S.P.FullKey → X.Chal → X.Z → S.cl.L →
    PMF (Option Pf × S.cl.L)) : (S.withCl pr vf).cl.Sim := ⟨X.Chal, X.Z, X.Dchal, X.proj, sim⟩

theorem view_withCl (X : S.cl.Sim) (sim) (ck tag h xs z) :
    (S.withCl pr vf).view (simOf X sim) ck tag h xs z =
      S.view X (ofKey ck) tag h xs fun c => z (toEnc c) := by
  unfold view
  rw [encCoins_withCl, PMF.bind_map]
  refine congrArg _ (funext fun o => ?_)
  cases o <;> rfl

variable {X : S.cl.Sim} {Good : S.P.PkWit → Prop}

theorem ViewHides.withCl {ε} (h : S.ViewHides X Good ε) (sim) :
    (S.withCl pr vf).ViewHides (simOf X sim) Good ε := fun ck tag hh w xs a b c d => by
  unfold dummyView
  rw [view_withCl, view_withCl]
  exact h (ofKey ck) tag hh w xs a b c d

theorem ShortWhp.withCl {ε} (h : S.ShortWhp ε) : (S.withCl pr vf).ShortWhp ε :=
  fun K hh xs a => by
    rw [encCoins_withCl, Pr_map]
    refine le_trans (Pr_mono _ fun o _ ⟨c, e, hc⟩ => ?_) (h K hh xs a)
    obtain ⟨c', rfl, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨c', rfl, hc⟩

theorem ClientHyp.withCl {cp cvk δ εpk ε₁ ε₂ εx εT}
    (h : S.ClientHyp X Good cp cvk δ εpk ε₁ ε₂ εx εT) {sim cv}
    (hC : (S.withCl pr vf).cl.Costs cp cv)
    (hZ : (simOf (pr := pr) (vf := vf) X sim).ZK (fun _ _ _ => True) cp δ) :
    (S.withCl pr vf).ClientHyp (simOf X sim) Good cp cvk δ εpk ε₁ ε₂ εx εT :=
  ⟨⟨cv, hC⟩, h.pkCosts, hZ, h.view.withCl sim, h.short.withCl, h.extracts, h.spread⟩

end Suite

end Sylvanite
