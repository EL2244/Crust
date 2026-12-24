import Signer.RedDef
import Quant.Usual
import Quant.Count.Stmt
/-! The quantum solvers in standard form: usual registers, and no entries written over the oracle. -/
namespace MlDsa.Signer
open Skel Skel.Q Classical Quant
open Problems (Y Mat Sb Sol advMLWE succSTM)
open Modular (Fq)

/-- The registers G are an answer register and a rest C. The rest names the point, and a call adds its value to the answer. -/
structure Split (G : Reg XQ Y) : Type 1 where
  C : Type
  [fin : FinSum.FinT C]
  join : C → Y → G.B
  part : G.B → C × Y
  part_join : ∀ c y, part (join c y) = (c, y)
  join_part : ∀ b, join (part b).1 (part b).2 = b
  p : C → XQ
  pt_join : ∀ c y, G.pt (join c y) = p c
  act_join : ∀ c y a, G.act a (join c y) = join c (xorY y a)
attribute [instance] Split.fin

namespace Split
variable {G : Reg XQ Y} (S : Split G) {Q A α : Type}
/-- Usual registers for the rest and the answer, with a second answer register as workspace. -/
noncomputable def wide : Reg XQ Y := usual S.p (S.part G.b0).1 (fun _ => 0 : Y)
/-- The two answer registers change places at points of the tables and at points with an entry in u. -/
def swap (u : Table XQ Y) (b : S.C × Y × Y) : S.C × Y × Y :=
  if held (S.p b.1) || (look u (S.p b.1)).isSome then (b.1, b.2.2, b.2.1) else b
/-- The entry of u is added to the answer. -/
def write (u : Table XQ Y) (b : S.C × Y × Y) : S.C × Y × Y :=
  if held (S.p b.1) then b else (look u (S.p b.1)).elim b fun a => (b.1, xorY b.2.1 a, b.2.2)
/-- Each call is one usual call. Where the oracle must not act, its value goes to the second register, which stays uniform. -/
noncomputable def steps : QP (reg G) Q A α → QP S.wide Q A α
  | .ret x => .ret x
  | .ask q k => .ask q fun a => steps (k a)
  | .coin d k => .coin d fun b => steps (k b)
  | .meas I k => .meas (insOf I.l fun o b b' => if b'.2.2 = b.2.2 then I.M o (S.join b.1 b.2.1) (S.join b'.1 b'.2.1) else 0)
      fun o => steps (k o)
  | .qry u k => .meas (perm (S.swap u)) fun _ => .qry [] <| .meas (perm (S.swap u)) fun _ => .meas (perm (S.write u)) fun _ => steps k
/-- First the state of G and the uniform state of the second register are prepared. -/
noncomputable def standard (T : QP (reg G) Q A α) : QP S.wide Q A α :=
  .meas (insOf [()] fun _ b b' => if b' = S.wide.b0 ∧ S.join b.1 b.2.1 = G.b0 then 1 / 2 ^ 256 else 0) fun _ => S.steps T
noncomputable def solvers (dist : Mat → List Fq → QP (reg G) XQ Y Bool) (solve : Sb → Mat → List Fq → QP (reg G) XQ Y Sol)
    (short : Mat → QP (reg G) XQ Y (Nat → Int)) : QRed where
  X := XQ
  inH := inH
  R := S.wide
  dist M t := S.standard (dist M t)
  solve sb M t := S.standard (solve sb M t)
  short M := S.standard (short M)
end Split

/-- B' writes no entries over the oracle, has the advantages of B, and asks no more queries. -/
def Standard (B B' : QRed) : Prop :=
  (∀ M, Plain (B'.short M) ∧ ∀ t, Plain (B'.dist M t) ∧ ∀ sb, Plain (B'.solve sb M t)) ∧
  (advMLWE B'.den.dist = advMLWE B.den.dist ∧ succSTM B'.den.solve = succSTM B.den.solve ∧ succMSIS B'.den.short = succMSIS B.den.short) ∧
  ∀ c M, ((B.short M).Budget (fun _ => 1) 1 c → (B'.short M).Budget (fun _ => 1) 1 c) ∧
    ∀ t, ((B.dist M t).Budget (fun _ => 1) 1 c → (B'.dist M t).Budget (fun _ => 1) 1 c) ∧
      ∀ sb, (B.solve sb M t).Budget (fun _ => 1) 1 c → (B'.solve sb M t).Budget (fun _ => 1) 1 c
end MlDsa.Signer
