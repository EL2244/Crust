import LedgerRules.SigSetCircuit
/-! The variables of the SC row for a signature, and the signer's window condition. -/
namespace ByteSigSet
open TowerField RowChecker Leaf CompiledCircuits
/-- a row: input, tag, option -/
abbrev RV := L K × K × Nat
variable (g : Bool → Bool → K → L K → L K) (d : Nat) (y : L K)
def chain (t : K) (o : Nat) : Nat → L K → List RV
  | 0, _ => []
  | p + 1, v => (v, t, if p = 0 then o else 15) :: chain t o p (g (p == 1) (p == 2) t v)
/-- chain i starts at row j -/
def plan : Nat → Nat → List (L K) → List RV
  | _, _, [] => []
  | i, j, v :: l => chain g (.twoPow 64 i) ((i - base d (j + digit y i - 1)) % 16) (digit y i) v ++ plan (i + 1) (j + digit y i) l
/-- each chain ends within the window of its last row, and there are d rows -/
def win : Nat → Nat → Nat → Bool
  | _, j, 0 => j == d
  | i, j, n + 1 => (digit y i == 0 || base d (j + digit y i - 1) ≤ i && i < base d (j + digit y i - 1) + 15) && win (i + 1) (j + digit y i) n
def fwd (c : Cf) (k : Dg) (sb : List Bool) : List (Lay K) → List Bool → L K → List (Lay K × List RV × Bool)
  | [], _, _ => []
  | z :: r, bs, x => let bs := if r.length = 0 then sb else bs; let s := if r.length = 0 then [] else sb; let m := msg (kL c) k r.length bs s x z.ctr
      let f := step (kL c) k r.length bs s; let e := ends f m z.vs
      (⟨z.ctr, e, z.path⟩, plan f d m 0 0 z.vs, win d m 0 0 63) :: fwd c k sb r (bs.drop z.path.length) (up (kL c) k r.length bs s e z.path)
def trace (S : Set) (c : Cf) (ak m : Dg) (s : Sig K Bool) := let k := key (kL c) S ak; let h := digest (kL c) k S ak m s
  let ib := (bitsOf h.a).take S.hs.tail.sum; fwd S.d c k s.slot s.lays ib (fors (kL c) k S.a ib (([h.b, h.c, h.d].flatMap bitsOf).take (S.a * S.k + S.g)) s)
def windowed (S : Set) (c : Cf) (ak m : Dg) (s : Sig K Bool) : Bool := (trace S c ak m s).all (·.2.2)
def rowW (r : RV) : List K := [r.1.1, r.1.2, r.2.1, bitK (r.2.2.testBit 0), bitK (r.2.2.testBit 1), bitK (r.2.2.testBit 2), bitK (r.2.2.testBit 3)]
def varsOf (S : Set) (c : Cf) (ak m : Dg) (s : Sig K Bool) : List K := let t := trace S c ak m s
  (ak.l ++ m.l) ++ (s.slot.map bitK ++ ((s.r.l ++ [s.ctr]) ++ (s.fors.flatMap (fun u => flat (u.1 :: u.2)) ++
    (t.flatMap (fun u => u.1.ctr :: (flat u.1.vs ++ flat u.1.path)) ++ t.flatMap (·.2.1.flatMap rowW)))))
end ByteSigSet
