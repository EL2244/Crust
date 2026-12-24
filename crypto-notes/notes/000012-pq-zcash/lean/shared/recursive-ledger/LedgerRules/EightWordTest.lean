import LedgerRules.HiddenChildClosedTest
/-! V in the eight-word form (eight public words): D on words 169..172, the anchor unhashed on words 176..179 of block 0. The closed test. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits
/-- the checks of V; the public word is D; the anchor follows the words shown to the child -/
def Cut.RQ {P : Par} {Hs : Hist} (u : Cut P Hs) : Rel Ck := ⟨u.R.cks, fun A v => (u.inp v).1.D A, fun A v => u.R.port A v ++ [(u.inp v).1.anc]⟩
/-- four words and no check, with the fixed op list and layout that put them on 176..179 -/
def anS : Stm := ⟨[], [], [ap (.var 0) [], ap (.var 1) [], ap (.var 2) [], ap (.var 3) []]⟩
def anP : Prog := ⟨#[.app (.var 0) [], .app (.var 1) [], .app (.var 2) [], .app (.var 3) []], [], [], [(0, 176), (1, 177), (2, 178), (3, 179)]⟩
def anL : Lay := ⟨fun i => vr (176 + i), fun _ => 0, fun _ _ => []⟩
/-- the advice, but words 176..179 are those four variables -/
def Adv.q8 (a : Adv) : Adv := { a with isb := fun k i => k != 2 && a.isb k i, fr := fun x => if 176 ≤ x ∧ x < 180 then vr (256 * (x - 176) + (200 + 2)) else a.fr x }
namespace Cfg
variable (c : Cfg) (c0 ex : ByteArray) (p : Prog) (L : Lay) (g : Prog × Lay) (a : Adv)
/-- checkP for the eight-word form -/
def checkPWide : Bool := c.ok && ((parse ex).NI ≤ 13 && loads c0 (parse ex) 8192) && [c.ts, c.dQuad, c.m, c.K] = [1, 13, 8, 16384] &&
    c.cut.RQ.checkL c.cv [c.H, anS] ex 8192 p L [g, (anP, anL)] && c.cut.RQ.fullL c.cv ex 8192 p [(c.H, g.1), (anS, anP)] a.q8
/-- The closed test, checkC for the eight-word form; p, L, g, a, m, e are advice -/
def checkCWide (m : HiddenVerifierText.Map) (e : Prog × Lay) : Bool := let T := table (parse ex) 8192; let i := index T
  c.checkPWide c0 ex p L g a && HiddenChild.checkAsk c.child T (parse ex).NB i.find (g.1.port.map (·.2)) m e.1 e.2 && (List.range 55).all (fun j => g.2.var (193 + j) = vr (m.c (193 + j))) && HiddenChild.okAll c.child.chid && CompiledPolyTest.omOk c.child
end Cfg
end CompiledCircuits
