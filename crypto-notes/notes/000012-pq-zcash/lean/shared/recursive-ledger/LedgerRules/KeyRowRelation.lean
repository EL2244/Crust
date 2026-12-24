import LedgerRules.LeafRelations
import LedgerRules.AuthorityOrdering
/-! L as a relation, the key row (ak = H_ak(kap, enc h), BLAKE3's tree on 100 words) as a closed statement, and the places that the link lane (either-order signing, lattice form) reads. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits TowerField Leaf
def ordR (P : LedgerRules.ChainCircuits.Par) (T d : Nat) (alg : UInt64 := 1) : Rel Ck := relOf P .oin (OIn.blankL P T d) (fun A i => OIn.cks A P d alg i) (fun A i => itemS A i.1) fun A i => OIn.ports A i
namespace KeyRowHash
def call (t n fl : Nat) (k p q : D Tm) : D Tm := outs (ap (.call n fl false) (cs (n64 t) :: (k.l ++ p.l ++ q.l)))
/-- full blocks of chunk t; f = 1 on its first block -/
def chunk (t : Nat) : Nat → D Tm → List (D Tm) → D Tm
  | f, k, [a, b] => call t 64 (2 + f) k a b
  | f, k, a :: b :: l => chunk t 0 (call t 64 f k a b) l
  | _, k, _ => k
def iv : D Tm := mapD cs (encW LedgerRules.ChainCircuits.ByteBridge.IV)
def wd (i : Nat) : D Tm := let v := fun j => ap (.var (4 * i + j)) []; ⟨v 0, v 1, v 2, v 3⟩
def ws (a n : Nat) : List (D Tm) := (List.range' a n).map wd
/-- words: 0 ak, 1 unread, 2-3 kap, 4-99 the 12 planes of h; cv = state after the tag block -/
def out (cv : Dg) : D Tm := call 0 64 12 iv (call 0 64 4 iv (chunk 0 0 (mapD cs cv) (ws 2 30)) (chunk 1 1 iv (ws 32 32))) (call 0 64 4 iv (chunk 2 1 iv (ws 64 32)) (chunk 3 1 iv (ws 96 4)))
def stm (cv : Dg) : Stm := ⟨(zip x2 (wd 0) (out cv)).l, [], (wd 0).l ++ (wd 1).l⟩
/-- limb j of the planes is message word j mod 8 of the named block j / 8 -/
def placed (L : Lay) (b : List Nat) : Bool := b.length = 48 && (List.range 384).all fun j => L.var (16 + j) == vr (256 * b.getD (j / 8) 0 + 168 + j % 8)
end KeyRowHash
/-- The check for L: the rows of ex give the relation and one key row a port, and each copy j's planes sit in the blocks xb j that the lane names -/
def checkW (P : LedgerRules.ChainCircuits.Par) (T d : Nat) (cv : Nat → Dg) (ex : ByteArray) (n : Nat) (p : Prog) (L : Lay) (gs : List (Prog × Lay)) (xb : List (List Nat)) : Bool :=
  (ordR P T d).checkL cv (.replicate T (KeyRowHash.stm (cv LedgerRules.ChainCircuits.DomainTagNumber.ak))) ex n p L gs && gs.length = T && xb.length = T && (gs.zip xb).all fun x => KeyRowHash.placed x.1.2 x.2
end CompiledCircuits
