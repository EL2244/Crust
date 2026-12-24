import NistP.Scalar.ExactCheck
import NistP.Protocol.KeyTableExec
/-! # Combinations of the points that a number picks from four comb tables do not vanish: the check -/
namespace NistP.Cores
open NistP.Sched

/-- The lookup for place `i`: the bits of its column select an entry of table `i % 4`. -/
def apartLook (cols : Nat) (teeth : List Nat) (flips i : Nat) : Step :=
  let sel := fun u =>
    let p := cols * ((teeth.take (i % 4)).sum + u) + (cols - 1 - i / 4)
    if flips.testBit (i / 4) then Sel.nbit p else Sel.bit p
  .look (i % 4) (sel (teeth.getD (i % 4) 0 - 1)) ((List.range (teeth.getD (i % 4) 0 - 1)).map sel)

/-- The four comb tables, all lookups, and a last step that needs the combinations `nz` to be nonzero. -/
def apartSchedule (cols : Nat) (teeth : List Nat) (flips : Nat) (nz : List Lin) : Schedule :=
  ⟨(List.range 4).map fun s => Api.comb cols (teeth.take s).sum (teeth.getD s 0),
    (List.range (4 * cols)).map (apartLook cols teeth flips) ++ [.lin [] nz], 4 * cols⟩

def apartOn (S : Schedule) (n : Nat) (R : Range) : Bool :=
  S.decide n 1 R ⟨0, 0, 0, 0⟩ 0 == .exact [] || S.accepts n R ⟨0, 0, 0, 0⟩ []

/-- No combination in `nz` vanishes, for all numbers of `High`. -/
def apartOk (n cols : Nat) (teeth : List Nat) (flips : Nat) (nz : List Lin) : Bool :=
  let B := cols * teeth.sum
  let S := apartSchedule cols teeth flips nz
  (List.range 4).all (fun s => 0 < teeth.getD s 0) && 0 < B &&
  apartOn S n ⟨(n + 2 ^ B + 1) / 2, n + 2 ^ (B - 1) - 1, n.log2 + 1⟩ && apartOn S n ⟨2 ^ (B - 1) - n, (2 ^ B - 2 - n) / 2, n.log2 + 1⟩

end NistP.Cores
