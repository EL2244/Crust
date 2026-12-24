import WordProgramProof.LinkCheck
import LedgerRules.EightWordTest
/-! L in the form that checkBind reads, with the binder BK: c_r on words 169..172, c_0 on words 176..179 of block 0. THE CHECK. -/
/-- BK: unless row r is a member's, zeta = H_206(z, tk_r); z stands in the row's key word, which nothing else then reads -/
def LedgerRules.ChainCircuits.OIn.bk {W N B : Type} (A : LedgerRules.ChainCircuits.Alg W N B) (i : LedgerRules.ChainCircuits.OIn W N B) : LedgerRules.ChainCircuits.Cks W N B := match i.2.2 with
  | h :: r :: l => let y := l.getLastD r
    [(.slot 61, .eqW (A.not (if l = [] then i.2.1.hd else A.and i.2.1.hd (A.lt (A.cN (.ofNat l.length)) (h.ns.headD (A.cN 0))))) i.2.1.z (A.H 206 [y.key A, y.tk A]))]
  | _ => []
namespace CompiledCircuits
open LedgerRules.ChainCircuits TowerField Leaf
def eB (P : LedgerRules.ChainCircuits.Par) (r d : Nat) : Rel Ck := relOf P .oin (OIn.blank P r d) (fun A i => OIn.cksE A P d i ++ i.bk A) (fun A _ => A.z) fun A i => OIn.blocks A i
/-- chain, and the chain over the first two blocks as port -/
def Rel.chainQ (R : Rel ν) (cv : Nat → Dg) (k : Dg) : Stm := { R.chain cv k with port := (chn (callT 64 0) (mapD cs k) ((R.port (tmAlg cv) vars).take 4)).l }
/-- the advice, but words 176..179 are the variables of anS -/
def Adv.q1 (a : Adv) : Adv := { a with isb := fun k i => k != 1 && a.isb k i, fr := fun x => if 176 ≤ x ∧ x < 180 then vr (256 * (x - 176) + (200 + 1)) else a.fr x }
namespace Cfg
variable (c : Cfg)
def LQ (P : LedgerRules.ChainCircuits.Par) : Stm := (eB P c.r c.d).chainQ c.cv (c.cv 202)
def sndQ (ex : ByteArray) (p : Prog) (L : Lay) : Bool := let x := parse ex; let T := table x 8192; (exact ex && p.port.map (·.2) = [176, 177, 178, 179]) && CompiledCircuits.check T x.NB (c.LQ c.P) (index T).find p L
def fulQ (ex : ByteArray) (p : Prog) (a : Adv) : Bool := full (table (parse ex) 8192) [(c.LQ c.P, p), (anS, anP)] a.q1
/-- checkE for this form -/
def checkBind (c0 ex : ByteArray) (p : Prog) (L : Lay) (a : Adv) : Bool :=
  c.ok && (0 < c.r ∧ c.r ≤ 12) && ((parse ex).NI ≤ 13 && loads c0 (parse ex) 8192) && c.sndQ ex p L && c.fulQ ex p a
end Cfg
end CompiledCircuits
