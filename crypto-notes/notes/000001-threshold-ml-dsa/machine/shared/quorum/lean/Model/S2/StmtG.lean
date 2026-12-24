import Model.S2.BoxG
import Model.SK.NoHit
namespace E2E.RO
open MM Fields Classical Skel E2E

def StmtRefG (K : Kem1) [Tb K] (sim : Codec → (U : Setup) → Caps → (np nk cm : Nat) → Bool → {α : Type} → RAdv K α → Adv α) : Prop :=
  ∀ (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (named : Bool), np ≤ 2 ^ 120 →
    (∀ A, rplay U cap np named (Borne U) A (rforged (RSigned U)) (boxFSys K cd nk cm) ≤
      succUF (wide U cap) cap false (Signed (wide U cap)) (sim cd U cap np nk cm named A)) ∧
    (∀ A, rplay U cap np named (Borne U) A rkeyed (boxFSys K cd nk cm) ≤
      succKey (wide U cap) cap (sim cd U cap np nk cm named A)) ∧
    ∀ (α : Type) (A : RAdv K α) E qH qM, Prog.Budget RCmd.isHash (A E) qH → Prog.Budget RCmd.isMsg (A E) qM →
      Prog.Budget Cmd.isHash (sim cd U cap np nk cm named A E) (qH + 600 * qM) ∧
      Prog.Budget Cmd.isMsg (sim cd U cap np nk cm named A E) (2 ^ 18 * qM)
def StmtRefSG (K : Kem1) [Tb K] (simS : Codec → (U : Setup) → Caps → (np nk cm : Nat) → RAdv K ((Party × Nat) × Vec) → Adv (Party × Vec)) :
    Prop := ∀ (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (A : RAdv K ((Party × Nat) × Vec)), np ≤ 2 ^ 120 →
  rplay U cap np false (Borne U) A rguessed (boxFSys K cd nk cm) ≤ succShare (wide U cap) cap (simS cd U cap np nk cm A) ∧
  ∀ E qH qM, Prog.Budget RCmd.isHash (A E) qH → Prog.Budget RCmd.isMsg (A E) qM →
    Prog.Budget Cmd.isHash (simS cd U cap np nk cm A E) (qH + 600 * qM) ∧ Prog.Budget Cmd.isMsg (simS cd U cap np nk cm A E) (2 ^ 18 * qM)

end E2E.RO
