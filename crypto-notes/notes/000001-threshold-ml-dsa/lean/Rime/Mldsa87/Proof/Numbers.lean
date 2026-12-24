import Rime.Mldsa87.Proof.End.Faces.All
import Rime.Mldsa87.Proof.Flags.All
import Rime.Mldsa87.Proof.Identity.Game.All
import Rime.Mldsa87.Proof.LateKeys
import Rime.Mldsa87.Statement.Numbers
open Rime.Mldsa87.End Rime.Mldsa87.MaskedForm.Model Rime.Mldsa87.MaskedForm.Model.Closed
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Numbers
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.Keygen Rime.Mldsa87.MaskedForm Rime.Mldsa87.MaskedForm.Model.Closed
variable {ρ : Row} {W : World ρ.n}
def advantages (weak : Bool) (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (B : Inner ρ W) (ε id : ℝ) : Advantages where
  identity := id
  kem r := ∑ j ∈ range (ρ.n ^ 2), ∑ l : Fin W.qRun, cca W.kem (kemDistinguisherLate weak C' ld r j l B)
  prf r := ∑ κ, prf W.prf (prfDistinguisher weak C' ld r κ B)
  mlwe r := mlweAt ρ.dist.exact (mlweDistinguisher 480 weak C' ld r B)
  last r := endTerm C' ld r B ε
theorem covers (weak : Bool) (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (B : Inner ρ W) (ε : ℝ) :
    Covers C' ld weak B ε (advantages weak C' ld B ε (namedRndTerms B)) where
  identity := sum_add_distrib.symm.le
  kem _ := sum_le_sum fun _ _ => sum_le_sum fun _ _ => (kem_late _ _ _ _ _ _ _).le
  prf _ := le_rfl
  mlwe _ := le_rfl
  last r := by
    obtain ⟨p0, p1, -⟩ := expo_mem ρ
    rcases min_choice (selfTarget (selfTargetSolver 480 C' ld r B) ^ expo ρ)
      (nma (keyOnlyForger 480 C' ld r B) ^ expo ρ + stockMlwe (keyOnlyForger 480 C' ld r B) ^ expo ρ + ε) with e | e
    · exact .inl e.ge
    · refine .inr (le_trans (add_le_add ?_ le_rfl) e.ge)
      exact (Real.rpow_le_rpow ENNReal.toReal_nonneg (hides stockKey _) p0).trans
        (Real.rpow_add_le_add_rpow ENNReal.toReal_nonneg (abs_nonneg _) p0 p1)
theorem side_eq (weak : Bool) (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (B : Inner ρ W) (ε id : ℝ) :
    Closed.side ρ W weak ε (advantages weak C' ld B ε id) = partyTerms weak C' ld B ε id := by
  unfold Closed.side partyTerms
  refine congrArg₂ _ rfl (sum_congr rfl fun r _ => ?_)
  rw [one_div_mul_eq_div]; rfl
theorem namedRnd : NamedRnd := fun ρ hρ W C' ld f c x k weak q N w whole A ok u hw calls moves => by
  obtain ⟨a, b⟩ := Closed.claims.1 ρ hρ W C' ld f c x k weak q N w whole A ok u hw calls moves
  refine ⟨(a (fun h => advantages (W := counting W h) weak C' ld (inner h A) (eps (Closed.size ρ W whole q N)) (namedRndTerms (inner h A)))
    fun h _ => covers (W := counting W h) weak C' ld _ _).trans (sum_congr rfl fun h _ => ?_).le,
    (b _ (covers weak C' ld (direct A) _)).trans (side_eq weak C' ld _ _ _).le⟩
  exact side_eq (W := counting W h) weak C' ld _ _ _
theorem flagsNamedRnd : FlagsNamedRnd := fun ρ h W C' ld f cap x k weak q N w whole A ok u hw c n => by
  have st := (steadies ρ W).2 w (Whole.Wired.flags hw) whole
  have p := Flags.passes ρ W _ _ A
  simp only [Flags.chance_eq st]
  exact namedRnd ρ h W C' ld f cap x k weak q N w whole _ ok u (Whole.Wired.flags hw) (p.2.2 q c) (p.2.1 N n)
def hedgedSum (d : W.identity.Sig) (B : Inner ρ W) : ℝ := ∑ l, (Identity.hedged W.identity (Identity.hedgedForger l d B) +
  Identity.hedged W.identity (Identity.hedgedForgerHeads l d B))
theorem covers_hedged (d : W.identity.Sig) (weak : Bool) (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (B : Inner ρ W) (ε : ℝ) :
    Identity.Covers d C' ld weak B ε (advantages weak C' ld B ε (hedgedSum d B)) :=
  have c := covers weak C' ld B ε
  ⟨sum_add_distrib.symm.le, c.kem, c.prf, c.mlwe, c.last⟩
theorem side_added (δ : ℝ) (d : W.identity.Sig) (weak : Bool) (C' : PieceSet (setting ρ W)) (ld : Fin ρ.n) (B : Inner ρ W) (ε : ℝ) (N : ℕ) :
    Closed.side ρ W weak ε (advantages weak C' ld B ε (hedgedSum d B)) + Identity.added ρ W N δ ε =
      partyTerms weak C' ld B ε (identityTerms δ d B ε N) := by
  rw [side_eq]; unfold partyTerms identityTerms hedgedSum Identity.added; ring
theorem hedged : Hedged := fun ρ hρ W C' ld f c δ d x k weak q N w whole A g ok u hw calls moves => by
  obtain ⟨a, b⟩ := Identity.closed ρ hρ W C' ld f c δ d x k weak q N w whole A g ok u hw calls moves
  refine ⟨(a (fun h => advantages (W := counting W h) weak C' ld (inner h A) (eps (Closed.size ρ W whole q N))
      (hedgedSum (W := counting W h) d (inner h A)))
    fun h _ => covers_hedged (W := counting W h) d weak C' ld _ _).trans (sum_congr rfl fun h _ => ?_).le,
    (b _ (covers_hedged d weak C' ld (direct A) _)).trans (side_added δ d weak C' ld _ _ _).le⟩
  exact side_added (W := counting W h) δ d weak C' ld _ _ _
theorem flagsHedged : FlagsHedged := fun ρ h W C' ld f cap δ d x k weak q N w whole A g ok u hw c n => by
  have st := (steadies ρ W).2 w (Whole.Wired.flags hw) whole
  have p := Flags.passes ρ W _ _ A
  simp only [Flags.chance_eq st]
  exact hedged ρ h W C' ld f cap δ d x k weak q N w whole _ g ok u (Whole.Wired.flags hw) (p.2.2 q c) (p.2.1 N n)
theorem solvers : Solvers :=
  ⟨⟨Model.claims.2.2.2.2.2.1, Model.claims.2.2.2.2.2.2, Flags.claims.2.2.2.2.2.2.2.2.2.1, Flags.claims.2.2.2.2.2.2.2.2.2.2⟩,
    Joined.claims.2.2.2.2.1, faces.2.1.1, Identity.rows, lateRows⟩
theorem claims : Claims := ⟨⟨hedged, flagsHedged⟩, ⟨namedRnd, flagsNamedRnd⟩, ⟨Closed.figures, ⟨rfl, Constants.Stock.given_eq⟩, passes⟩, solvers⟩
end Rime.Mldsa87.MaskedForm.Numbers
