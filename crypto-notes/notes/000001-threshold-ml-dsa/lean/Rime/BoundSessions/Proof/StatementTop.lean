import Rime.BoundSessions.Statement
import Rime.Proof.Top
import Rime.BoundSessions.Proof.LateKeys
import Rime.BoundSessions.Proof.LateKeys.Count
import Rime.BoundSessions.Proof.Identity.Game.Rows
import Rime.BoundSessions.Proof.Game.ClosedAll
import Rime.BoundSessions.Proof.Game.All
import Rime.BoundSessions.Proof.Top
/-! # Rime with bound sessions: from the claims of the proof to those of the statement -/
noncomputable section
namespace Rime.BoundSessions
open Classical Finset Function Common Statement
open Rime.Model (setting)
variable {ρ : Row} {W : World ρ.n}

theorem classical_of (H : Model.Identity.Counted) : ClassicalBound := fun ρ hρ W U i w k δ s p g y ok weak A qH qM calls moves =>
  (((H ρ hρ W U i y p.fit ok δ s checks k weak (Gains.counted qH) qM g (Or.inl rfl) p.counts).2 w p.wired).2
    A ⟨qH, rfl, calls⟩ moves).2
theorem quantum_of (H : Model.Identity.Quantum) : QuantumBound := fun ρ hρ W U i w k δ s p g y ok weak F q d h qM caps moves =>
  (((H ρ hρ W U i y p.fit ok δ s checks k weak (Gains.quantum q d h) qM g (Or.inl rfl) p.counts).2 w p.wired).2
    F.shadow ⟨F, q, d, h, rfl, rfl, caps⟩ moves).2

/-- The advantages over Common, as the numbers that the closed bound reads. -/
def advantages (weak : Bool) (U : PieceSet (setting ρ W)) (i : Fin ρ.n) (B : Inner ρ W) (ε id : ℝ) : Rime.Model.Closed.Advantages where
  identity := id
  kem r := ∑ j ∈ range (ρ.n ^ 2), ∑ l : Fin W.qRun, ccaAdv W.kem (kemDistinguisherLate weak U i r j l B)
  prf r := ∑ κ, prfAdv W.prf (prfDistinguisher weak U i r κ B)
  mlwe r := mlweAdv ρ.dist.exact (mlweDistinguisher 480 weak U i r B)
  last r := endTerm U i r B ε
theorem side_eq (weak : Bool) (U : PieceSet (setting ρ W)) (i : Fin ρ.n) (B : Inner ρ W) (ε id : ℝ) :
    Rime.Model.Closed.side ρ W weak ε (advantages weak U i B ε id) = partyTerms weak U i B ε id := by
  unfold Rime.Model.Closed.side partyTerms
  refine congrArg₂ _ rfl (sum_congr rfl fun r _ => ?_)
  rw [power_eq, one_div_mul_eq_div]; rfl
/-- The sum of the advantages in EUF-CMA. -/
def hedgedSum (d : W.identity.Sig) (B : Inner ρ W) : ℝ := ∑ l, (identityAdv W.identity (Model.Identity.hedgedForger l d B) +
  identityAdv W.identity (Model.Identity.hedgedForgerHeads l d B))
theorem covers (weak : Bool) (U : PieceSet (setting ρ W)) (i : Fin ρ.n) (B : Inner ρ W) (ε : ℝ) :
    Model.Closed.Covers U i weak B ε (advantages weak U i B ε (namedRndTerms B)) where
  identity := sum_add_distrib.symm.le
  kem _ := sum_le_sum fun _ _ => sum_le_sum fun _ _ => ((kem_late _ _ _ _ _ _ _).trans (cca_eq _ _)).le
  prf _ := sum_le_sum fun _ _ => (prf_eq _ _).le
  mlwe _ := (mlweAt_eq _ _).le
  last r := by
    rw [power_eq, selfTarget_eq]
    rcases min_choice (stmsisAdv (selfTargetSolver 480 U i r B) ^ power)
      (nmaAdv (keyOnlyForger 480 U i r B) ^ power + stockMlweAdv (keyOnlyForger 480 U i r B) ^ power + ε) with e | e
    · exact .inl e.ge
    · refine .inr (le_trans (add_le_add ?_ le_rfl) e.ge)
      exact (Real.rpow_le_rpow (forge_nonneg _ _) (forge_le _) power_mem.1).trans
        (Real.rpow_add_le_add_rpow (nmaAdv_nonneg _) (abs_nonneg _) power_mem.1 power_mem.2)
theorem named_of (H : Model.Closed.Claim) : NumbersNamedRnd := fun ρ hρ W U i w k p c weak A qH qM calls moves => by
  obtain ⟨a, b⟩ := H ρ hρ W U i p.fit ⟨c.runs, c.offers, c.commits, c.sessions⟩ checks k weak qH qM w A (Or.inl rfl) p.counts
    p.wired calls moves
  refine ⟨(a (fun h => advantages (W := Rime.Model.counting W h) weak U i (inner h A) (unit ρ qH qM) (namedRndTerms (inner h A)))
    fun h _ => covers (W := Rime.Model.counting W h) weak U i _ _).trans (sum_congr rfl fun h _ => ?_).le,
    (b _ (covers weak U i (direct A) _)).trans (side_eq weak U i _ _ _).le⟩
  exact side_eq (W := Rime.Model.counting W h) weak U i _ _ _
theorem covers_hedged (d : W.identity.Sig) (weak : Bool) (U : PieceSet (setting ρ W)) (i : Fin ρ.n) (B : Inner ρ W) (ε : ℝ) :
    Model.Identity.Covers d U i weak B ε (advantages weak U i B ε (hedgedSum d B)) :=
  have c := covers weak U i B ε
  ⟨sum_add_distrib.symm.le, c.kem, c.prf, c.mlwe, c.last⟩
theorem side_added (δ : ℝ) (d : W.identity.Sig) (weak : Bool) (U : PieceSet (setting ρ W)) (i : Fin ρ.n) (B : Inner ρ W) (ε : ℝ) (qM : ℕ) :
    Rime.Model.Closed.side ρ W weak ε (advantages weak U i B ε (hedgedSum d B)) + Rime.Model.Identity.added ρ W qM δ ε =
      partyTerms weak U i B ε (identityTerms δ d B ε qM) := by
  rw [side_eq]; unfold partyTerms identityTerms hedgedSum Rime.Model.Identity.added; ring
theorem numbers_of (H : Model.Identity.Closed) : Numbers := fun ρ hρ W U i w k δ d p c g weak A qH qM calls moves => by
  obtain ⟨a, b⟩ := H ρ hρ W U i p.fit ⟨c.runs, c.offers, c.commits, c.sessions⟩ δ d checks k weak qH qM w A g (Or.inl rfl)
    p.counts p.wired calls moves
  refine ⟨(a (fun h => advantages (W := Rime.Model.counting W h) weak U i (inner h A) (unit ρ qH qM)
      (hedgedSum (W := Rime.Model.counting W h) d (inner h A)))
    fun h _ => covers_hedged (W := Rime.Model.counting W h) d weak U i _ _).trans (sum_congr rfl fun h _ => ?_).le,
    (b _ (covers_hedged d weak U i (direct A) _)).trans (side_added δ d weak U i _ _ _).le⟩
  exact side_added (W := Rime.Model.counting W h) δ d weak U i _ _ _
theorem unforgeable : Claim :=
  ⟨numbers_of Model.Identity.all.2.2.2.2.2.2.2.1, named_of Model.Closed.claim, classical_of Model.Identity.all.2.2.2.2.1,
    quantum_of Model.Identity.all.2.2.2.2.2.1,
    fun _ _ _ _ _ _ _ _ _ => (kem_late _ _ _ _ _ _ _).trans (cca_eq _ _), Model.claims.2.2.2.2.2.1, Model.claims.2.2.2.2.2.2,
    claims.2.2.1.2.2.2.2.2, claims.2.2.1.2.2.2.1, claims.2.2.2.2.2, Model.Identity.forgers, lateRows, Costs.decapsLate⟩
end Rime.BoundSessions
