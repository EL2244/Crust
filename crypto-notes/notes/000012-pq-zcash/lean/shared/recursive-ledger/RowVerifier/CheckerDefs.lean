import WordProgramProof.RowChecker
/-! The checker: u = H_202(al, H_201(ask)), both calls from constant chaining values. -/
namespace TowerProofs.SlotPrograms.Prog
open LedgerRules.ChainCircuits
variable (P : Prog)
/-- the four sums of constants that the program folds, as rows on new constants x -/
def pad (x : List Nat) : Prog := let c := P.NW + P.NP + P.cst.length
  { P with cst := P.cst ++ x, rows := (List.range 4).flatMap (fun i => [(c + 3 * i, 0), (c + 3 * i + 1, 1), (c + 3 * i + 2, 2)] :: (P.rows.drop (5 * i)).take 5) ++ P.rows.drop 20 }
def padOk (x : List Nat) : Bool := (P.pad x).rows.all fun r => r ∈ P.rows ∧ (r.all (·.1 < P.NW + P.NP + P.cst.length)) ∨ r.all (P.NW + P.NP ≤ ·.1) ∧
  let e := (P.pad x).env (fun _ => 0) fun _ => 0; P.op 0 e r &&& P.op 1 e r = P.op 2 e r
def sB (k c : W4) : SF := let s := ByteBridge.un k ⟨LedgerRules.ChainCircuits.ByteBridge.IV.a, LedgerRules.ChainCircuits.ByteBridge.IV.b, 0, 0⟩; let t := ByteBridge.un c c
  ⟨two s.v0 t.v0, two s.v1 t.v1, two s.v2 t.v2, two s.v3 t.v3, two s.v4 t.v4, two s.v5 t.v5, two s.v6 t.v6, two s.v7 t.v7, two s.v8 s.v8, two s.v9 s.v9, two s.v10 s.v10, two s.v11 s.v11, two 0 0, two 0 0, two 64 64, two 10 10⟩
def tie (l : List (Nat × Pc)) : Bool := l.all fun t => (t.2.f = 8 ∨ t.2.f = 15) ∧ .ofNat 64 t.2.m1 = M1 ∧ .ofNat 64 t.2.m2 = BitVec.allOnes 64
/-- a form that row n makes 0 -/
def zO (n : Nat) : O := P.rows[n]?.bind fun r => let l := P.pcs r; if tie l then some ((P.part 15 l).x (P.part 8 l)) else none
def outB (o i : Nat) (a b : O) : Bool := xO (xO (xO a b) (some (0, [(o + 8 + i, 32, LO), P.pu i]))) (P.zO (336 + i)) = some (0, [])
def checkQ (o : Nat) (k c : W4) : Bool := let s := P.rndsF 7 0 (sB k c) (m0 o)
  (o + 16 ≤ P.NW ∧ P.NP = 4) && (P.outB o 0 s.v0 s.v8 && P.outB o 1 s.v1 s.v9 && P.outB o 2 s.v2 s.v10 && P.outB o 3 s.v3 s.v11 && P.outB o 4 s.v4 s.v12 && P.outB o 5 s.v5 s.v13 && P.outB o 6 s.v6 s.v14 && P.outB o 7 s.v7 s.v15)
def sums (k c : W4) : List Nat := let s := ByteBridge.un k k; let t := ByteBridge.un c c
  [(s.v0, s.v4, t.v0, t.v4), (s.v1, s.v5, t.v1, t.v5), (s.v2, s.v6, t.v2, t.v6), (s.v3, s.v7, t.v3, t.v7)].flatMap fun (a, b, d, e) => [ByteBridge.pk (a + b) (d + e), ByteBridge.pk a d, ByteBridge.pk b e].map (·.toNat)
/-- The check; k, c = chaining values after the tag blocks of 201, 202 -/
def checkB (o : Nat) (k c : W4) : Bool := P.padOk (sums k c) && (P.pad (sums k c)).checkQ o k c
end TowerProofs.SlotPrograms.Prog
