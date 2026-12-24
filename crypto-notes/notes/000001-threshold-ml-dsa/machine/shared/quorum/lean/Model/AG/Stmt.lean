import Model.AX.Stmt
import Model.AL.Stmt
import Model.AW.Stmt
/-! The two hops with simulators, and the adversaries below them. -/
namespace E2E.AG
open MM Fields Classical Skel E2E E2E.RO E2E.AK E2E.AX E2E.AL E2E.AD

abbrev Out := Key × Bytes × Bytes
abbrev SimR (K : Kem1) := Codec → Setup → Caps → (np nk cm : Nat) → Bool → {α : Type} → RAdvA K α → AdvA α
abbrev SimB := Env → Nat → {α : Type} → Prog VQA VAA α → AW.AdvS Job PF2.Sg
def StmtRefA (K : Kem1) (sim : SimR K) : Prop := ∀ (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (named : Bool), np ≤ 2 ^ 120 →
  ∀ (G : End) (A : RAdvA K Out), rplayA U cap np named BorneA A (rforgedN G) (boxLE K cd nk cm) ≤
    succUFA G (wide U cap) cap false (sim cd U cap np nk cm named A)
def StmtRefB (K : Kem1) (sim : SimR K) : Prop := ∀ (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (named : Bool) (α : Type)
  (A : RAdvA K α) (qH qR qM qA : Nat), WithinA A qH qR qM qA → WithinI (sim cd U cap np nk cm named A) (qH + 600 * qM) (2 ^ 19 * qM)
def StmtBA (S : Sys NQ EA) (sim : SimB) : Prop := ∀ (G : End) (E : Env) (nC : Nat) (cap : Caps) (j : Nat) (α : Type) (T : Prog VQA VAA α),
  wonA G E nC cap (vaultSysA G E S cap.run) j T ≤ AW.succFS cap.run E cap.blk (finishN G E) (sim E j T)
def StmtBB (sim : SimB) : Prop := ∀ (E : Env) (j : Nat) (α : Type) (T : Prog VQA VAA α) (a b : Nat),
  T.Budget VQA.isHash a → T.Budget VQA.isMsg b → (sim E j T).Budget AW.QS.isHash (a + 3) ∧ (sim E j T).Budget AW.QS.isMsg (4 * b)
/-- The callers of the functionality with the call chalIx, one for each key generation. -/
noncomputable def adv2 (sim : SimB) (U : Setup) (cap : Caps) {α : Type} (A : AdvA α) (fin : FinA α) (j : Nat) (E : Env) : Adv2 :=
  AW.twoS cap.run E (sim E j (progA U cap false A fin E))

end E2E.AG
