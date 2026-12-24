import LedgerRules.RowBackendRelations
import LedgerRules.LoadedCircuitFile
/-! The check on the bytes of a whole circuit of the recursive back end (its matrices, verifier and all): the relation's rows are among the circuit's rows. -/
namespace CompiledCircuits
open TowerField RowChecker Leaf
def tableC (b : ByteArray) : Array RowChecker.Row := (⟨[], []⟩ :: (rowsG (glueC b)).flatMap parts).toArray
/-- b = the circuit's bytes, cap = its blocks, pc = columns of the ports; p, L are advice -/
def Rel.checkC (R : Rel ν) (cv : Nat → Dg) (b : ByteArray) (cap : Nat) (pc : List Nat) (p : Prog) (L : Lay) : Bool :=
  let T := tableC b; p.port.map (·.2) == pc && CompiledCircuits.check T cap (R.stm cv) (index T).find p L
/-- a leaf under R: the public word is the free variable j; the first port is the root: the item (variable j + 1), or H_it(item, 0) in the S lane -/
def Rel.moved (R : Rel LedgerRules.ChainCircuits.Ck) (j : Nat) (s : Bool) : Rel LedgerRules.ChainCircuits.Ck := ⟨fun A v => R.cks A v ++ [(.slot 0, .eqW A.tt (v.w (j + 1)) (R.out A v))], fun _ v => v.w j,
  fun A v => (if s then A.H LedgerRules.ChainCircuits.DomainTagNumber.it [v.w (j + 1), A.z] else v.w (j + 1)) :: R.port A v⟩
/-- and the further port columns meet the verifiers Gs -/
def Rel.checkCL (R : Rel LedgerRules.ChainCircuits.Ck) (cv : Nat → Dg) (Gs : List Stm) (b : ByteArray) (cap j : Nat) (s : Bool) (p : Prog) (L : Lay) (gs : List (Prog × Lay)) : Bool :=
  let T := tableC b; let pc := p.port.map (·.2); (R.moved j s).checkC cv b cap pc p L && parts' T cap (index T).find Gs (pc.drop 4) gs
end CompiledCircuits
