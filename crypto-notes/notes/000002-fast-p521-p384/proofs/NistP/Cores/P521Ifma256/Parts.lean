import NistP.Cores.P521Ifma256.Plain
import NistP.Cores.P521Ifma256.Bits
/-! # Where the parts of [k]P lie in its word function (a search; not trusted) -/
namespace NistP.Cores.P521Ifma256
open Isa NistP.Word NistP.Arith Std

/-- The words of the scalar `K`. -/
def shortWords (g : Fn) : List Nat :=
  let ctl := dependsOnly g (List.range 9)
  let m := stmtMap g
  (ctl.toList.filter fun i => match m[i]? with | some (.op .mux ..) => true | _ => false).mergeSort

def mulPatterns (g : Fn) : List Pattern × List Occ :=
  let m := stmtMap g
  let ws := HashSet.ofList (shortWords g ++ List.range 9)
  let word : Atom → Bool := fun | .n i => ws.contains i | _ => false
  let leaf (i : Nat) : Bool := match m[i]? with
    | some (.cat l) => l.any fun s => word s.src && s.len > 1
    | _ => ws.contains i
  withOrAnd g ((findPatterns g (dependsOnly g (List.range 9)) leaf).toOption.getD ([], []))

/-- The indices of the selections, over the results of `h` in place of `words`. -/
def indexCats (g : Fn) (words : List Nat) (h : Fn) : List (List Slice) :=
  let m := stmtMap g
  let idx := (g.body.filterMap fun | .sel (.n i) _ => some i | _ => none).eraseDups
  let ρ := HashMap.ofList (words.zip h.outs)
  idx.filterMap fun (i : Nat) => match m[i]? with
    | some (Stmt.cat l) => some (l.map fun s => match s.src with | .n k => { s with src := ρ.getD k (.c 0) } | _ => s)
    | _ => none

/-- The arguments `from .. from + 10` of the first call, as a function of nine inputs. -/
def enterFn (g : Fn) (input «from» : Nat) : Fn :=
  let args := (g.body.findSome? fun | .app _ a _ => some a | _ => none).getD []
  part g (List.range' input 9) ((args.drop «from»).take 11)

/-- Weights and widths of the words of a row. -/
def rowPos : List Nat := [143, 285, 427, 48, 190, 332, 474, 95, 237, 379, 0]
def rowWidth : List Nat := [47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48]

/-- From nine canonical limbs of 58 bits to a row, times `c`. -/
def enterSpec (m : Nat) (c : Int) : Spec where
  m := m
  inp := ⟨(List.range 9).map fun i => (i, ⟨0, if i < 8 then 2 ^ 58 - 1 else 2 ^ 57 - 1⟩), [],
    [(List.range 9).map fun i => (i, 2 ^ (58 * i))], [], []⟩
  out := ⟨rowWidth.zipIdx.map fun e => (e.2, ⟨0, 2 ^ e.1 - 1⟩), [], [rowPos.zipIdx.map fun e => (e.2, 2 ^ e.1)], [], []⟩
  prog := ⟨1, [.smul c (.var 0)], [1]⟩

end NistP.Cores.P521Ifma256
