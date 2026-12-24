import Rime.Estimates.Statement
import Rime.Proof.Top
import Rime.Estimates.Repair.Proof.Forgery.HedgedAll
import Rime.Estimates.Repair.Proof.Forgery.MoveTop
import Rime.Estimates.Repair.Proof.Closed.SolverRows
import Rime.Estimates.Repair.Proof.Slip
import Rime.Estimates.Repair.Proof.Bound.SmallIdle
/-! # Suites 7 and 11: from the claims of the proof to those of the statement -/
noncomputable section
namespace Rime.Estimates
open Classical Finset Function Common
open Repair.Model (Counts setting counting)
variable {ρ : Row} {W : World ρ.n}

theorem Premises.fit {U i w k} (p : Premises (W := W) U i w k) : Bound.Fit U i := ⟨p.honest, p.covers, p.deals, p.runs, p.sound⟩
theorem classical_of (H : Repair.Model.Hedged.Counted Repair.Wide.tested) : ClassicalBound :=
  fun ρ hρ W U i w k δ s p g y ok c A qH qM calls moves =>
    ((H ρ hρ W U i y p.fit ok δ s k c (Gains.counted qH) qM g p.counts).2 w p.encodes A ⟨qH, rfl, calls⟩ moves).2
theorem quantum_of (H : Repair.Model.Hedged.Quantum Repair.Wide.tested) : QuantumBound :=
  fun ρ hρ W U i w k δ s p g y ok c F q d h qM caps moves =>
    ((H ρ hρ W U i y p.fit ok δ s k c (Gains.quantum q d h) qM g p.counts).2 w p.encodes F.shadow
      ⟨F, q, d, h, rfl, rfl, caps⟩ moves).2
theorem piece_eq (ρ : Row) (D : Grid.Instance → Closed Bool) : Piece.problem ρ.dist ρ.family D = pieceAdv ρ D := by
  unfold pieceAdv Piece.problem
  cases ρ.dist
  · rfl
  · exact (mlweAt_eq _ _).trans (by rw [stockKey_eq])
theorem msis_eq (B : Mat → P (Vec 5 Fq × Vec 6 Fq)) : Shared.Games.Strong.msis B = msisAdv B :=
  (Ladder.rom_matrix fun A => B A >>= fun y => pure ((y.1, y.2) ≠ 0 ∧ A.app y.1 + y.2 = 0 ∧ size (centred y.1) ≤ 1048182 ∧
    size (centred y.2) ≤ 1047554)).symm

section
variable (k : Counts) (c : Win) (U : PieceSet (setting ρ W)) (i : Fin ρ.n) (γ : ℝ) (B : Inner ρ W) (ε : ℝ)
/-- The advantages of the statement, as the numbers that the closed bound reads. -/
def advantages (id : ℝ) : Repair.Closed.Advantages := letI := k.caps
  { identity := id
    repair := repairTerms k c γ B
    kem r := ∑ j ∈ range (ρ.n ^ 2), ∑ l : Fin W.qRun, ccaAdv W.kem (kemDistinguisher c U i r j l B)
    prf r := ∑ κ, prfAdv W.prf (prfDistinguisher c U i r κ B)
    mlwe r := pieceAdv ρ (mlweDistinguisher 512 c U i r B)
    last r := endTerm k U i r B ε
    msis r := msisAdv (msisSolver U i r B) }
theorem side_eq (id : ℝ) : letI := k.caps
    Repair.Closed.side ρ W c ε (advantages k c U i γ B ε id) = partyTerms k c U i γ B ε id := by
  unfold Repair.Closed.side partyTerms
  refine congrArg₂ _ rfl (sum_congr rfl fun r _ => ?_)
  rw [power_eq]; rfl
/-- The sum of the advantages in EUF-CMA. -/
def hedgedSum (d : W.identity.Sig) : ℝ := letI := k.caps
  ∑ l, (identityAdv W.identity (Repair.Identity.hedgedForger l d B) + identityAdv W.identity (Repair.Identity.hedgedForgerHeads l d B))
variable {U i γ} in
theorem covers (hρ : ρ ∈ rows) (f : Bound.Fit U i) (s : Repair.Slip.Spread W.kem γ) (d : W.identity.Sig) : letI := k.caps
    Repair.Identity.Covers d U i c B ε (advantages k c U i γ B ε (hedgedSum k B d)) := letI := k.caps
  { identity := sum_add_distrib.symm.le
    repair := sum_le_sum fun l _ => sum_le_sum fun j _ => add_le_add (cca_eq _ _).le
      (Repair.Slip.claims.2.1 ρ hρ W U i Bound.chosen f (by norm_num [Bound.Choice.Ok, Bound.chosen]) c l j (keyStage B) γ s).1
    kem _ := sum_le_sum fun _ _ => sum_le_sum fun _ _ => (cca_eq _ _).le
    prf _ := sum_le_sum fun _ _ => (prf_eq _ _).le
    mlwe _ := (piece_eq _ _).le
    last r := by
      rw [power_eq, selfTarget_eq]
      rcases min_choice (stmsisAdv (selfTargetSolver 512 U i r B) ^ power)
        (nmaAdv (keyOnlyForger 512 U i r B) ^ power + stockMlweAdv (keyOnlyForger 512 U i r B) ^ power + ε) with e | e
      · exact .inl e.ge
      · refine .inr (le_trans (add_le_add ?_ le_rfl) e.ge)
        exact (Real.rpow_le_rpow (forge_nonneg _ _) (forge_le _) power_mem.1).trans
          (Real.rpow_add_le_add_rpow (nmaAdv_nonneg _) (abs_nonneg _) power_mem.1 power_mem.2)
    msis _ := (msis_eq _).le }
theorem side_added (δ : ℝ) (d : W.identity.Sig) (qM : ℕ) : letI := k.caps
    Repair.Closed.side ρ W c ε (advantages k c U i γ B ε (hedgedSum k B d)) + Repair.Identity.added ρ W (2 * qM) δ ε =
      partyTerms k c U i γ B ε (identityTerms k δ d B ε qM) := by
  rw [side_eq]; unfold partyTerms identityTerms hedgedSum Repair.Identity.added; push_cast; ring
end
theorem numbers_of (H : Repair.Model.Hedged.ClosedForm) : Numbers := fun ρ hρ W U i w k δ d γ p c g s x A qH qM calls moves => by
  obtain ⟨a, b⟩ := H ρ hρ W U i k p.fit ⟨⟨c.runs, c.offers, c.commits, c.sessions⟩, c.devices, c.messages, c.restores⟩ p.counts
    δ d x qH qM w A (unit ρ qH qM) g p.encodes calls moves le_rfl
  refine ⟨(a (fun h => advantages (W := counting W h) k x U i γ (Repair.Model.inner h A) (unit ρ qH qM)
      (hedgedSum (W := counting W h) k (Repair.Model.inner h A) d))
    fun h hh => covers (W := counting W h) k x _ _ hρ ⟨hh, p.covers, p.deals, p.runs, p.sound⟩ s d).trans
      (sum_congr rfl fun h _ => ?_).le, (b _ (covers k x (own A) _ hρ p.fit s d)).trans (side_added k x U i γ _ _ δ d qM).le⟩
  exact side_added (W := counting W h) k x U i γ _ _ δ d qM
theorem marked [Repair.Caps] (rel : Repair.Model.Relayed) {w : Encoding.Wire (setting ρ W)} {A : Adversary w} {N : ℕ} {v : Gains}
    (m : Moves A N) (b : v.Bounds Sum.isLeft A) :
    Sends (Wide.Ask.isOra Repair.Whole.Ask.isOra) (Repair.Model.inBoth A) (2 * N) ∧ Sends Repair.Wide.mark (own A) (2 * N) ∧
      Sends Repair.Call.isOra (keyStage (own A)) (2 * N) :=
  have s := Repair.Model.pass_both rel A
  ⟨s.2.1 N m, (((Repair.Wide.passing tools Repair.Wide.holds).2 _ _).1 _ _ v _ (s.1 v b) (s.2.1 N m)).2,
    (Repair.Identity.both_pass (s.1 v b) (s.2.1 N m)).2⟩
theorem below (rel : Repair.Model.Relayed) : Below := fun _ _ =>
  ⟨fun A => (Repair.Model.pass_typed rel A).2.1, fun _ A => (Repair.Model.pass_both rel A).2.1,
    fun _ _ A => (Repair.Model.pass_bytes rel A).2.1,
    fun _ => ⟨_, (inferInstance : Nonempty Wide.Full), rfl⟩, ⟨fun _ _ _ _ f z => by
      rcases z with z | z
      exacts [⟨_, (inferInstance : Nonempty Wide.Full), rfl⟩, f z],
    fun _ A N _ m b => (Repair.Identity.both_pass b ((Repair.Model.pass_both rel A).2.1 N m)).2,
    fun _ A N v m b => ⟨(marked rel m b).2.1, fun h => marked (W := counting _ h) (A := Repair.Model.moved h A) rel
      (Repair.Model.Shift.move_sends h A N m) (Repair.Model.Shift.move_bounds h A v b)⟩⟩⟩
end Rime.Estimates
