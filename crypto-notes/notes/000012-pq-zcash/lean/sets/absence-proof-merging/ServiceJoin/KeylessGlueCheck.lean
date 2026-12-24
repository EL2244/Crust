import LedgerRules.CachedGlueRows
/-! Join: the glue check with one free-key call, the last block of Nf. No keyed step. -/
namespace CompiledCircuits
open TowerField RowChecker Leaf LedgerRules.ChainCircuits
def tmJ (cv : Nat → Dg) : Alg (D Tm) Tm Tm := { tmAlg cv with H := fun | 68, [k, j] => callT 32 10 k ⟨j.a, cs 0, cs 0, cs 0⟩ (mapD cs Z) | t, xs => HT cv t xs }
def Rel.stmJ (R : Rel ν) (cv : Nat → Dg) : Stm := ⟨(R.cks (tmJ cv) vars).flatMap (zeros ·.2), (R.out (tmJ cv) vars).l, (R.port (tmJ cv) vars).flatMap D.l⟩
def Rel.checkGJ (R : Rel ν) (cv : Nat → Dg) (b : ByteArray) (cap : Nat) (bs : List Nat) (ds : List Dv) (es : List Dw) (p : Prog) (L : Lay) : Bool := let T := tabX b bs ds es; CompiledCircuits.check T cap (R.stmJ cv) (index T).find p L
end CompiledCircuits
