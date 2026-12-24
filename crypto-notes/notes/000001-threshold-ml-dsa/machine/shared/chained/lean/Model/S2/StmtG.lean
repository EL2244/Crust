import Model.S2.BoxG
import Model.SK.NoHit
namespace E2E.RO
open MM Fields Classical Skel E2E

def StmtGoodG (K : Kem1) [Tb K] : Prop := ∀ (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (named : Bool) (α : Type) (A : RAdv K α)
    (fin : Env → α → RWorld K → BP K Bool),
  rplay U cap np named (HoldsGood U) A fin (boxGSys K cd nk cm true false) ≤
    rplay U cap np named (Borne U) A fin (boxGSys K cd nk cm true false) ∧
  ∀ S, rplay U cap np named (FewHits U) A fin S ≤ rplay U cap np named (HoldsGood U) A fin S
def StmtRLG (K : Kem1) [Tb K] : Prop := ∀ (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (pr : RWorld K → Prop)
    (A : RAdv K (Key × Bytes × Bytes)),
  (∀ named, rplay U cap np named pr A (rforged (RLevel1 U)) (boxGSys K cd nk cm true false) ≤
    rplay U cap np named pr A (rforged (RSigned U)) (boxGSys K cd nk cm true false)) ∧
  rplay U cap np true pr A (rforged (RLevel4 U)) (boxGSys K cd nk cm true false) ≤
    rplay U cap np true pr A (rforged (RSigned U)) (boxGSys K cd nk cm true false)

def StmtRefG (K : Kem1) [Tb K] (sim : Codec → (U : Setup) → Caps → (np nk cm : Nat) → Bool → {α : Type} → RAdv K α → Adv α) : Prop :=
  ∀ (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (named : Bool), np ≤ 2 ^ 120 →
    (∀ A, rplay U cap np named (Borne U) A (rforged (RSigned U)) (boxGSys K cd nk cm true false) ≤
      succUF (wide U cap) cap false (Signed (wide U cap)) (sim cd U cap np nk cm named A)) ∧
    (∀ A, rplay U cap np named (Borne U) A rkeyed (boxGSys K cd nk cm true false) ≤
      succKey (wide U cap) cap (sim cd U cap np nk cm named A)) ∧
    ∀ (α : Type) (A : RAdv K α) E qH qM, Prog.Budget RCmd.isHash (A E) qH → Prog.Budget RCmd.isMsg (A E) qM →
      Prog.Budget Cmd.isHash (sim cd U cap np nk cm named A E) (qH + 600 * qM) ∧
      Prog.Budget Cmd.isMsg (sim cd U cap np nk cm named A E) (2 ^ 18 * qM)
def StmtRefSG (K : Kem1) [Tb K] (simS : Codec → (U : Setup) → Caps → (np nk cm : Nat) → RAdv K ((Party × Nat) × Vec) → Adv (Party × Vec)) :
    Prop := ∀ (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (A : RAdv K ((Party × Nat) × Vec)), np ≤ 2 ^ 120 →
  rplay U cap np false (Borne U) A rguessed (boxGSys K cd nk cm true false) ≤ succShare (wide U cap) cap (simS cd U cap np nk cm A) ∧
  ∀ E qH qM, Prog.Budget RCmd.isHash (A E) qH → Prog.Budget RCmd.isMsg (A E) qM →
    Prog.Budget Cmd.isHash (simS cd U cap np nk cm A E) (qH + 600 * qM) ∧ Prog.Budget Cmd.isMsg (simS cd U cap np nk cm A E) (2 ^ 18 * qM)

def StmtNoHitG (K : Kem1) [Tb K] : Prop := ∀ (cd : Codec) (U : Setup) (cap : Caps) (np nk cm : Nat) (named : Bool) (α : Type) (A : RAdv K α)
    (fin : Env → α → RWorld K → BP K Bool), NoHit A →
  rplay U cap np named (fun _ => True) A fin (boxGSys K cd nk cm true false) ≤
    rplay U cap np named (Borne U) A fin (boxGSys K cd nk cm true false)

end E2E.RO
