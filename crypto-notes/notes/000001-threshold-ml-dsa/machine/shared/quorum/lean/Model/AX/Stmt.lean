import Model.AX.Game
import Model.AK.Stmt
import Model.SK.Chain
/-! From the real store to the ideal store with labels. -/
namespace E2E.AX
open MM Fields Classical Skel E2E E2E.RO E2E.AK
variable {K : Kem1}

def CountsA (T : AP K Bool) (qR qM : Nat) : Prop :=
  T.Budget (BQA.cost BQ.isCheck 0) (256 * qM) ∧ T.Budget (BQA.cost BQ.isCall 1) (qR + 2 ^ 15 * qM) ∧
    T.Budget (BQA.cost isKem 0) (510 * qM) ∧ T.Budget isCorruption (255 * qM)
def StmtFairA (K : Kem1) : Prop := ∀ (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (named : Bool) (pr : Setup → RWorld K → Prop)
    (α : Type) (A : RAdvA K α) (fin : EndA K α) (E : Env), OnlyHA fin →
  ((rprogA U cap np named pr A fin E).out (boxRA K cd nk cm)).Pr id ≤ ((fairT cd (rprogA U cap np named pr A fin E)).out (boxRA K cd nk cm)).Pr id
def StmtCountA (K : Kem1) : Prop := ∀ (U : Setup) (cap : Caps) (np : Nat) (named : Bool) (pr : Setup → RWorld K → Prop)
    (α : Type) (A : RAdvA K α) (fin : EndA K α) (E : Env) (qR qM : Nat), OnlyHA fin → (A E).Budget (RCmdA.cost RCmd.isRo 0) qR →
  (A E).Budget (RCmdA.cost RCmd.isMsg 1) qM → CountsA (rprogA U cap np named pr A fin E) qR qM
def StmtCutsA (K : Kem1) : Prop := ∀ (U : Setup) (cap : Caps) (np : Nat) (named : Bool) (α : Type) (A : RAdvA K α) (fin : EndA K α) (E : Env),
  OnlyHA fin → CutsA (rprogA U cap np named BorneA A fin E) (rprogA U cap np named BorneA (fun E => stopA (A E)) (orCutA fin) E)
/-- **The adversary against the KEM**: adversary, parties and the store with names. It stops at a cut and runs no end. -/
noncomputable def kemA (cd : Codec) (U : Setup) (cap : Caps) (np : Nat) (named : Bool) {α : Type} (A : RAdvA K α) : Prog (OQ K) (OA K) Unit :=
  kemProgA cd (.coin envLaw fun E => ((stopA (A E)).via (rctrlA cap E np named) { U := U }).map fun _ => false)
def roLossA (c : Caps2) (γ : Rat) (qR qM : Nat) : Rat :=
  δAlias γ (c.nk * c.cm) (510 * qM) (qR + 2 ^ 15 * qM) + δBox γ (256 * qM) (2 * (qR + 2 ^ 15 * qM)) (2 * (qR + 2 ^ 15 * qM))
def StmtStoreA (K : Kem1) : Prop := ∀ (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (named : Bool) (qH qR qM qA : Nat) (α : Type)
    (A : RAdvA K α), WithinA A qH qR qM qA →
  (∀ (δ γ : Rat) (fin : EndA K α), K.toKem.Good δ γ → c.np ≤ 2 ^ 120 → OnlyHA fin →
    rplayA U cap c.np named BorneA A fin (boxRA K cd c.nk c.cm) ≤ rplayA U cap c.np named BorneA A fin (boxLE K cd c.nk c.cm) +
      (advOpen K c.nk c.cm (kemA cd U cap c.np named A) + roLossA c γ qR qM)) ∧
  (kemA cd U cap c.np named A).Budget OQ.isUse (255 * qM) ∧ (kemA cd U cap c.np named A).Budget OQ.isTest (qR + 2 ^ 15 * qM)

end E2E.AX
