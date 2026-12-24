import Model.QM.SeedNum
import Model.PK.Five
namespace E2E.QM
open MM Fields Classical Skel Skel.Q

variable {R : HReg}
abbrev QAdv (R : HReg) (α : Type) := Env → QP R Cmd Ans α
noncomputable def QAdv.den {α : Type} (A : QAdv R α) : Adv α := fun E => (A E).den liftC
def Within {α : Type} (A : QAdv R α) (qH qM : Nat) : Prop :=
  ∀ E, (A E).Budget Cmd.isHash 1 qH ∧ (A E).Budget Cmd.isMsg 0 qM

noncomputable def progQ (U : Setup) (cap : Caps) (named : Bool) {α : Type} (A : QAdv R α) (fin : α → World → Prog VQ VA Bool)
    (E : Env) : QP R VQ VA Bool := ((A E).via (ctrl U cap E named) (fun _ => []) {}).bind fun r => .ofProg (fin r.1 r.2)
noncomputable def simQ (E : Env) (j : Nat) {α : Type} (T : QP R VQ VA α) : QF R :=
  (T.via (sim E j) (fun _ => []) {}).bind fun r => match r.2.out with | some o => .ret o | none => .ofProg Prog.fail
noncomputable def forgerQ (U : Setup) (cap : Caps) (H : AnaL) (named : Bool) {α : Type} (A : QAdv R α)
    (fin : α → World → Prog VQ VA Bool) : QForger R := fun sb M =>
  .coin (Dist.unif (List.range cap.kg)) fun j => koQ H cap.blk (fun E => simQ E j (progQ U cap named A fin E)) sb M
noncomputable def keyToForgeQ (A : QAdv R (Key × (Nat → Int))) : QAdv R (Key × Bytes × Bytes) := fun E =>
  ((A E).via noteReq (fun _ => []) []).bind fun r => .ofProg ((liftC (signZero E r.1.1 r.1.2 r.2)).map fun o => (r.1.1, o))
def Five (v : {R : HReg} → QForger R → Rat) (H : AnaL) (N : Nat) (κ a : Rat) : Prop :=
  ∀ (R : HReg) (U : Setup) (cap : Caps) (qH qM : Nat), cap.blk ≤ N → qH ≤ 2 ^ 170 → qM ≤ 2 ^ 100 →
    (∀ named (A : QAdv R _), Within A qH qM →
      succUF U cap named (Signed U) A.den ≤
        cap.kg * (κ * (v (forgerQ U cap H named A (forged (Signed U))) + coll cap.blk qH qM) + a) + cap.run * (1 / 2 ^ 249) ∧
      succUF U cap named (Level1 U) A.den ≤
        cap.kg * (κ * (v (forgerQ U cap H named A (forged (Signed U))) + coll cap.blk qH qM) + a) + cap.run * (1 / 2 ^ 249) ∧
      succUF U cap true (Level4 U) A.den ≤
        cap.kg * (κ * (v (forgerQ U cap H true A (forged (Signed U))) + coll cap.blk qH qM) + a) + cap.run * (1 / 2 ^ 249)) ∧
    (∀ A : QAdv R _, Within A qH qM → succShare U cap A.den ≤
        cap.kg * (κ * (v (forgerQ U cap H false A guessed) + coll cap.blk qH qM) + a) + cap.run * (1 / 2 ^ 249)) ∧
    ∀ A : QAdv R _, Within A qH qM → succKey U cap A.den ≤
        cap.kg * (κ * (v (forgerQ U cap H false (keyToForgeQ A) (forged (Signed U))) + coll cap.blk qH qM) + a) + cap.run * (1 / 2 ^ 249)
def Both (H : AnaL) (N : Nat) (κ a : Rat) : Prop := Five succKLq H N κ a ∧ Five hardQ H N κ a
def Final : Prop := Both Fig.a1025 (2 ^ 62) (137 / 100) (1 / 2 ^ 130)
def Calls : Prop := ∀ (R : HReg) (U : Setup) (cap : Caps) (H : AnaL) (named : Bool) (qH qM : Nat) (E : Env) (M : Mat) (t : List Fq),
  (∀ (A : QAdv R _), Within A qH qM →
    (mlweQ (forgerQ U cap H named A (forged (Signed U))) E M t).Budget (fun _ => 1) 1 (qH + 1248 * qM + 10) ∧
    (stmQ (forgerQ U cap H named A (forged (Signed U))) E M t).Budget (fun _ => 1) 1 (qH + 1248 * qM + 10)) ∧
  (∀ (A : QAdv R _), Within A qH qM →
    (mlweQ (forgerQ U cap H named A guessed) E M t).Budget (fun _ => 1) 1 (qH + 1248 * qM + 10) ∧
    (stmQ (forgerQ U cap H named A guessed) E M t).Budget (fun _ => 1) 1 (qH + 1248 * qM + 10)) ∧
  ∀ (A : QAdv R _), Within A qH qM →
    (mlweQ (forgerQ U cap H named (keyToForgeQ A) (forged (Signed U))) E M t).Budget (fun _ => 1) 1 (qH + 1248 * qM + 10) ∧
    (stmQ (forgerQ U cap H named (keyToForgeQ A) (forged (Signed U))) E M t).Budget (fun _ => 1) 1 (qH + 1248 * qM + 10)

end E2E.QM
