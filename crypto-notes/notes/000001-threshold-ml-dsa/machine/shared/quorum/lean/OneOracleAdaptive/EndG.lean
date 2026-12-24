import OneOracleAdaptive.End
import OneOracleAdaptive.FewStmt
import ByRun.End
import ByRun.EndS
/-! The end theorems with g / m for g, for SelfTargetMSIS with one oracle. -/
namespace Threshold.Moulin.OneOracle
open Skel Processor
open On (refines_opened within_wrap)
theorem sameF : SecureP dual = Moulin.ByRun.Secure ∧ SecurePQ dualQ = Moulin.ByRun.SecureQ ∧ SecureG dual = Moulin.SecureG ∧ SecureTG dual = Moulin.SecureTG ∧
    @SecurePOn dual = @Moulin.ByRun.SecureOn ∧ @SecurePOnQ dualQ = @Moulin.ByRun.SecureOnQ ∧ @SecureOnG dual = @Moulin.SecureOnG ∧ @SecureOnTG dual = @Moulin.SecureOnTG := by
  delta SecureP SecurePQ SecureG SecureTG SecurePOn SecurePOnQ SecureOnG SecureOnTG Bounded BoundedQ Bounds dual dualQ
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
section
variable {code : Entry → Lang.Proc} {Rep} (hR : Refines code fits Rep) (m : Nat) {W : Num → Com} {q n ν : Nat} (k r g : Nat) {z : Size} {γ : Rat}
theorem redG_few {B b c} (h : E2E.AX.WithinA B (z.q + 2 ^ 32 * z.n) b (2 * z.n) c)
    (hr : ∀ xa, RP none' False none' (z.q + 2 * 2 ^ 31 * z.n) fun sb => B ⟨xa, sb⟩) :
    FewA (z.per m) (redG (E2E.AG.simP K) E2E.AG.simB m W z B).solve := by
  have e : (z.per m).q = z.q ∧ (z.per m).n = z.n := ⟨rfl, rfl⟩
  have f := forgerA_few (W := W) (z := z.per m) (B := B) (b := b) (c := c) (by rw [e.1, e.2]; exact h) (by rw [e.1, e.2]; exact hr)
  dsimp only [redG, redOf]; exact f
include hR
theorem per_few {A} (hn : n ≤ 2 ^ 59) (a : A.Budget Cmd.isXof q) (b : A.Budget Cmd.isCall n) :
    Few q n (Moulin.ByRun.reduce code fits m W A n k r g).solve := by
  have h := reduce_few hR W k r (g / m) hn a b
  dsimp only [Moulin.reduce, Moulin.ByRun.reduce] at h ⊢; exact h
theorem perQ_few {G A} (a : A.Budget Cmd.isXof 1 q) (b : A.Budget Cmd.isCall 0 n) :
    ∀ t t', FewQ q n ((Moulin.ByRun.reduceQ code fits m G W A n k r g).solve t t') := by
  have h := reduceQ_few hR W k r (g / m) a b
  dsimp only [Moulin.reduceQ, Moulin.ByRun.reduceQ] at h ⊢; exact h
theorem lateG_few {A} (h : Within some W A z ν γ) : FewA (z.per m) (Moulin.Few.reduce code m W A z).solve :=
  redG_few m (advF_within hR h) fun xa => advLate_rp xa fits hR.cost_le h _
theorem lateTG_few {C A} (h : Within Timed.cmd W A z ν γ) : FewA (z.per m) (Moulin.Few.reduceT code m W C A z).solve :=
  redG_few m (E2E.AC.hopTimed K C.model _ _ _ _ _ _ (advLT_within hR.cost h _)).2 fun xa =>
    clockedA_rp xa _ (advLT_rp xa fits hR.cost_le C h _)
end
/-- **On the program text.** -/
theorem secureP (c : Bool) : SecureP (way c) JCode.entry Moulin.ByRun.reduction := fun m W A q n k r g γ a s b d e f i j l o =>
  .of (refines.elim fun _ h => per_few h.1 m k r g e f i) (back sameF.1 Moulin.ByRun.secure m W A q n k r g γ a s b d e f i j l o)
theorem securePQ : SecurePQ wayQ JCode.entry Moulin.ByRun.reductionQ := fun m G W A q n k r g γ a s b d e p f i j l o =>
  .of (refines.elim fun _ h => perQ_few h.1 m k r g f i) (back sameF.2.1 Moulin.ByRun.secureQ m G W A q n k r g γ a s b d e p f i j l o)
theorem secureG (c : Bool) : SecureG (way c) JCode.entry Moulin.Few.reduction := fun m W A z ν γ s w =>
  .of (refines.elim fun _ h => lateG_few h.1 m w) (back sameF.2.2.1 Moulin.Few.secure m W A z ν γ s w)
theorem secureTG (c : Bool) : SecureTG (way c) JCode.entry Moulin.Few.reductionT := fun m W C A z ν γ s o w =>
  .of (refines.elim fun _ h => lateTG_few h.1 m w) (back sameF.2.2.2.1 Moulin.Few.secureT m W C A z ν γ s o w)
/-- **On machine code.** -/
theorem securePOn (c : Bool) : SecurePOn (way c) (moulin JCode.entry) JCode.entry Moulin.ByRun.reductionOn := fun m W A q n k r g γ a s b d e z f i j l o =>
  .of (refines.elim fun _ h => per_few (refines_opened h.1) m k r g e (On.budget_wrap f) (On.budget_wrap i))
    (back (congrFun (congrFun sameF.2.2.2.2.1 _) _) Moulin.ByRun.secureOn m W A q n k r g γ a s b d e z f i j l o)
theorem securePOnQ : SecurePOnQ wayQ (moulin JCode.entry) JCode.entry Moulin.ByRun.reductionOnQ := fun m G W A x q n k r g γ a s b d e p z f i j l o =>
  .of (refines.elim fun _ h => perQ_few (refines_opened h.1) m k r g (On.budgetQ_wrap f) (On.budgetQ_wrap i))
    (back (congrFun (congrFun sameF.2.2.2.2.2.1 _) _) Moulin.ByRun.secureOnQ m G W A x q n k r g γ a s b d e p z f i j l o)
theorem secureOnG (c : Bool) : SecureOnG (way c) (moulin JCode.entry) JCode.entry Moulin.Few.reductionOn := fun m W A z ν γ s w b =>
  .of (refines.elim fun _ h => lateG_few (refines_opened h.1) m (within_wrap id w))
    (back (congrFun (congrFun sameF.2.2.2.2.2.2.1 _) _) Moulin.Few.secureOn m W A z ν γ s w b)
theorem secureOnTG (c : Bool) : SecureOnTG (way c) (moulin JCode.entry) JCode.entry Moulin.Few.reductionOnT := fun m W C A z ν γ s o w b =>
  .of (refines.elim fun _ h => lateTG_few (refines_opened h.1) m (within_wrap id w))
    (back (congrFun (congrFun sameF.2.2.2.2.2.2.2 _) _) Moulin.Few.secureOnT m W C A z ν γ s o w b)
end Threshold.Moulin.OneOracle
