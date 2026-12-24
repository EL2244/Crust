import LedgerRules.UpgradeSchedule
import LedgerRules.BranchTable
import LedgerRules.SeedSpendable
import LedgerRules.StampNode
/-! The numeric premises of whole_N, whole_live, whole_seed hold at the standard dials. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam
def cL : Cfg := ⟨1, 4, 12, 512, 511, 25, 65536, 32, 4095, 0, 1, 1, 0, 0, 0, 2, 0, 3, 0, 16384, 13, 8, 1, 2, 4, 2⟩
-- cL is what the parser reads from the standard line
#guard toString (repr (Cfg.read "dQuad=13,m=8,ts=1,K=16384,r=2,d=4,sc=2,two=0,lag=511,C=4,own=0,win=2")) == toString (repr (some cL))
theorem nx : ∀ _t : Nat, cL.next cL = true := fun _ => by decide
def kL := Cfg.dials (cs := fun _ => cL) nx
theorem at_eq (Kp t) : (famQ cL.nt cL.chid cL.chid Kp 4 kL).at' t = cL.P := (Cfg.next_el (cs := fun _ => cL) nx t).2.2.1
theorem at_standard (Kp t) : let Q := (famQ cL.nt cL.chid cL.chid Kp 4 kL).at' t
    Q.Wide ∧ Q.C ≤ cL.dial.m ∧ cL.dial.p.room ≤ wideQuad cL.P false cL.dial.d ∧ Q.own = false ∧ 2 ≤ Q.maxN ∧ Q.win.toNat < 2 ^ 63 ∧ 0 < cL.dial.r := by
  rw [at_eq]; exact ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide, by decide⟩
#guard (wideQuad cL.P false 13, LedgerRules.ChainCircuits.start cL.P cL.Hs) == (196607, true)
-- the table reader on rows near the standard dials; it passes maxN = 0, which the premise 2 ≤ maxN excludes
#guard (table? [(0, ex ""), (9, ex ",branch=2,maxN=0")]).isSome
#guard (table? [(0, ex ""), (9, ⟨"dQuad=13,m=8,ts=1,K=16384,r=2,sc=2,two=0,lag=511,C=9,branch=2", "", 1024⟩)]).isNone
#guard (table? [(0, ex ""), (9, ⟨"dQuad=13,m=8,ts=1,K=16384,r=2,sc=2,two=0,lag=511,C=8,branch=2", "", 1024⟩)]).isSome
#guard (table? [(0, ex ",room=200000"), (9, ex ",branch=2")]).isNone
#guard (table? [(0, ex ""), (9, ⟨"dQuad=13,m=8,ts=1,K=16384,r=2,sc=1,two=0,lag=511,C=4,branch=2", "", 1024⟩)]).isSome
end CompiledCircuits
#print axioms CompiledCircuits.at_standard
