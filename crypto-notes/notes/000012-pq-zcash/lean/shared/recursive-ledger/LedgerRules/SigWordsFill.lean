import LedgerRules.GroundSigSet
/-! The variables of the SC row for a signature, and the signer's window condition. -/
namespace WordSigSet
open TowerField RowChecker Leaf CompiledCircuits
open ChainSigSet (kL)
/-- a row: input, tag, option -/
abbrev RV := L K × (K × K) × Nat
variable (g : Bool → Bool → K × K → L K → L K) (v d : Nat) (y : Dg)
def chain (t : K × K) (o : Nat) : Nat → L K → List RV
  | 0, _ => []
  | p + 1, x => (x, t, if p = 0 then o else 15) :: chain t o p (g (p == 1) (p == 2) t x)
/-- chain i starts at row j -/
def plan : Nat → Nat → List (L K) → List RV
  | _, _, [] => []
  | i, j, x :: l => chain g (tg i) ((i - base v d (j + digit y i - 1)) % 16) (digit y i) x ++ plan (i + 1) (j + digit y i) l
/-- each chain ends within the window of its last row, and there are d rows -/
def win : Nat → Nat → Nat → Bool
  | _, j, 0 => j == d
  | i, j, n + 1 => (digit y i == 0 || base v d (j + digit y i - 1) ≤ i && i < base v d (j + digit y i - 1) + 15) && win (i + 1) (j + digit y i) n
/-- by layer: counter, ends, path; the last digit; rows; windowed -/
def fwd (c : Cf) (k : Dg) : List (Lay K) → List Bool → List K → List (Lay K × ((Bool × Bool) × List RV) × Bool)
  | [], _, _ => []
  | z :: r, bs, x => let m := msg c k v d r.length bs x z.ctr; let f := step (kL c) k r.length bs; let e := ends f m z.vs
      (⟨z.ctr, e, z.path⟩, ((m.c.getLsbD (v - 65), m.d.getLsbD (v - 65)), plan f v d m 0 0 z.vs), win v d m 0 0 v) :: fwd c k r (bs.drop z.path.length) (up (kL c) k r.length bs e z.path)
def trace (S : Set) (c : Cf) (m : Dg) (s : Sig K) := let k := key (kL c) S s.p; let u := draw S (digest c k m s.r)
  fwd S.v S.d c k s.lays u.1 (fors (kL c) k S.a u.1 u.2 s.fors)
def windowed (S : Set) (c : Cf) (m : Dg) (s : Sig K) : Bool := (trace S c m s).all (·.2.2)
def rowW (r : RV) : List K := [r.1.1, r.1.2.1, r.1.2.2, r.2.1.1, r.2.1.2, bitK (r.2.2.testBit 0), bitK (r.2.2.testBit 1), bitK (r.2.2.testBit 2), bitK (r.2.2.testBit 3)]
def varsOf (S : Set) (c : Cf) (ak m : Dg) (s : Sig K) : List K := let t := trace S c m s
  (ak.l ++ m.l ++ s.p.l ++ s.r.l) ++ (s.fors.flatMap (fun u => flat (u.1 :: u.2)) ++
    (t.flatMap (fun u => u.1.ctr :: (flat u.1.vs ++ flat u.1.path)) ++ t.flatMap fun u => bitK u.2.1.1.1 :: bitK u.2.1.1.2 :: u.2.1.2.flatMap rowW))
end WordSigSet
