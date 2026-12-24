import LedgerRules.SigBytesVerifier
/-! The variables of the SC row for a signature, and the signer's window condition. -/
namespace ChainSigSet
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
def fwd (c : Cf) (k : Dg) : List (Lay K) → List Bool → Dg → List (Lay K × List RV × Bool)
  | [], _, _ => []
  | z :: r, bs, x => let m := msg (kL c) k r.length bs x z.ctr; let f := step (kL c) k r.length bs; let e := ends f m z.vs
      (⟨z.ctr, e, z.path⟩, plan f d m 0 0 z.vs, win d m 0 0 64) :: fwd c k r (bs.drop z.path.length) (up (kL c) k r.length bs e z.path)
def trace (S : Set) (c : Cf) (ak m : Dg) (s : Sig K) := let k := key (kL c) S s.p; let u := draw S (digest (kL c) k ak m s.r)
  fwd S.d c k s.lays u.1 (fors (kL c) k S.a u.1 u.2 s.fors)
def windowed (S : Set) (c : Cf) (ak m : Dg) (s : Sig K) : Bool := (trace S c ak m s).all (·.2.2)
def rowW (r : RV) : List K := [r.1.1, r.1.2, r.2.1, bitK (r.2.2.testBit 0), bitK (r.2.2.testBit 1), bitK (r.2.2.testBit 2), bitK (r.2.2.testBit 3)]
def varsOf (S : Set) (c : Cf) (ak m : Dg) (s : Sig K) : List K := let t := trace S c ak m s
  (ak.l ++ m.l ++ s.p.l ++ s.r.l) ++ (s.fors.flatMap (fun u => flat (u.1 :: u.2)) ++
    (t.flatMap (fun u => u.1.ctr :: (flat u.1.vs ++ flat u.1.path)) ++ t.flatMap (·.2.1.flatMap rowW)))
end ChainSigSet
