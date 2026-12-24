import NistP.Cores.P384Ifma256.Target
/-! # The routine for a point in Jacobian coordinates: model and flow -/
namespace NistP.P384Ifma256.Scaled
open Sched OverScript

/-- From (X, Y, Z) to the state (w, t, s, eta) of the slope plane. -/
def enter : Slp := ⟨3, [
  .sq (.var 2),
  .mul (.smul 2 (.var 1)) (.var 2),
  .mul (.sub (.var 0) (.var 3)) (.smul 3 (.add (.var 0) (.var 3))),
  .sq (.smul 2 (.var 1)),
  .sq (.var 5),
  .mul (.var 0) (.var 6),
  .sq (.var 6),
  .sub (.smul 3 (.var 8)) (.var 7),
  .mul (.var 5) (.var 10),
  .sq (.var 10),
  .sub (.smul 2 (.var 11)) (.var 9),
  .mul (.smul 2 (.var 11)) (.var 13),
  .sq (.var 13),
  .mul (.var 12) (.var 10),
  .mul (.var 4) (.var 13),
  .sub (.sub (.var 14) (.var 16)) (.var 15)], [18, 15, 16, 17]⟩

def dblApp (i : Nat) : Slp × List Expr := (planeDbl, [.var (3 + 4 * i + 0), .var (3 + 4 * i + 1), .var (3 + 4 * i + 2), .var (3 + 4 * i + 3)])

def triples : List (Nat × Nat × Nat) := (List.range 3).flatMap fun g => (List.range 4).flatMap fun q => (List.range 4).map fun j => (g, q, j)

/-- The entry, 290 doublings and the table. -/
def tableChain : Chain := ⟨3, ((enter, [.var 0, .var 1, .var 2]) :: (List.range 290).map dblApp) ++
  [(table, triples.map fun t => .var (3 + 4 * (96 * t.2.2 + t.1) + t.2.1))], (List.range table.outs.length).map fun i => .var (1167 + i)⟩

variable {R : Type} [Add R] [Sub R] [Neg R] [Mul R] [IntCast R]

/-- `[k](X, Y, Z)` as (X, Y, Z). -/
def coreMulF (k : Nat) (x y z : R) : List R :=
  let T := tableChain.eval [x, y, z]
  let picked := picks (fun j i => T.getD (16 * j + i) ((0 : Int) : R)) (fun j i => T.getD (16 * j + 8 + i) ((0 : Int) : R))
    (signs k) p384_ifma256_mul_signed.steps
  mulFinish.eval (hornerChain.eval (picked ++ T.drop 64) ++
    [flag ((makeOdd params384.n k).1 == K0), flag (k % 2 == 1)])

def mulFlowOf (table horner : Chain) : Flow :=
  let T := table.outsAt (194 + ·) 197
  let a := 197 + table.width
  let picks := (List.range 96).flatMap fun q =>
    [Item.pick 0 3 (.var q) ((T.drop (16 * (q % 4))).take 8), .pick 0 3 (.var q) ((T.drop (16 * (q % 4) + 8)).take 8),
      .pick 0 1 (.var (96 + q)) [.var (a + 3 * q + 1), .neg (.var (a + 3 * q + 1))]]
  let b1 := Item.app ⟨4, [], [0, 1, 2, 3]⟩ (T.drop 64)
  let ρ := fun i => if i < 192 then a + 3 * (i / 2) + 2 * (i % 2) else a + 288 + (i - 192)
  let n := a + 292 + horner.width
  let H := fun i => (horner.outsAt ρ (a + 292)).getD i (.const 0)
  ⟨197, table.itemsAt (194 + ·) 197 ++ picks ++ [b1] ++ horner.itemsAt ρ (a + 292) ++
      [.pick 0 1 (.var 192) [H 2, H 5], .pick 0 1 (.var 192) [H 0, H 3], .pick 0 1 (.var 192) [H 1, H 4],
        .pick 0 1 (.var 193) [.var (n + 2), .neg (.var (n + 2))], .app mulEnd [.var (n + 1), .var (n + 3), .var n, H 6]],
    [.var (n + 4), .var (n + 5), .var (n + 6)]⟩

/-- The inputs are the digits, then X, Y and Z. -/
def mulFlow : Flow := mulFlowOf tableChain hornerChain

end NistP.P384Ifma256.Scaled
