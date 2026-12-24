import NistP.Small.Check.AnyIR
import NistP.Small.Check.Crate
import NistP.Small.Whole.Cases
/-! # Curve::new for all values of cpu: the driver (part of the statements), and the check that no case is missing -/
namespace NistP.Small.Rust
open NistP.Small.Text Lean Elab

/-- As Init.maker, with cpu from the input behind those of the work area but for the bits of mask, which are those of value.  The words CPU, MODE and PACE of the curve have to be what cpu gives; in their places the results have those of head. -/
def anyMaker (D : Dump) (head : List Nat × List Nat) (pad mask value objects : Nat) : String :=
  let at' := ((List.range head.1.length).find? fun j => (D.constants.take 100).isPrefixOf (head.1.drop j)).getD head.1.length      -- where the constants begin
  edits (Init.maker D 0 pad head.2.length curveRoom objects) [
    ("  int status =", s!"  uint64_t cpu = {Clang.cpuFrom (Init.workAt + workSize) mask value};
  W[23] = COLD + (uint64_t)((cpu & 64) != 0) + (uint64_t)((cpu & 128) != 0) * WIDE + (uint64_t)((cpu & 512) != 0) * SPACED, W[24] = cpu & 280;
  uint64_t want[] = \{cpu, W[23], W[24]};
  int status ="), (", g, 8, 0, ", ", g, 8, cpu, "),
    ("  return status;", String.join ([109, 119, 129].zipIdx.map fun (j, i) => s!"  alike(out + {at' + j}, want + {i}, 1), out[{at' + j}] = {head.1.getD (at' + j) 0}u;\n") ++ "  return status;")]
/-- Clang.anyShim for the two writers; COLD is set anew for the second. -/
def anyTwice (D : Dump) (symbol : String) (free : List Nat) : String :=
  edits (Clang.anyShim (Init.both D) symbol 0 free) [("pace = W[22] ?", s!"pace = W[22] && W[22] != {(D.pieces 0).length} ?")]

/-- `all_new F wide`: for each value of cpu that `cases_cover` or `routed_cover` lists the theorem on field F is there, without premises, on the text with these numbers,
and with the head of a cpu that has the same bits (of a plain curve, if the bit TUNED is set where no set is chosen). -/
elab "all_new " f:str wide:num : command => do
  let (env, f, wide) := (← getEnv, f.getString, wide.getNat)
  let space := `NistP.Small.Rust ++ Name.mkSimple (f ++ if wide == 0 then "384" else "521")
  let some e := [(x86Fields wide, ["Ifma", "Ifma128", "Avx2", "Mulx"]), (a64Fields wide, if wide == 0 then ["Neon", "Words", "Sve"] else ["Neon", "Sve"])].findSome? fun (l, names) => (names.zip l).lookup f | throwError f
  let halves (m v : ℕ) := if v.testBit 16 then [(m ||| 512, v), (m ||| 512, v + 512)] else [(m, v)]      -- for fields without sets, with SPACED and without
  for (m, v) in (e.2.2.flatMap (valued wide 1 e.2.1)).flatMap (halves (branching wide 1 e.2.1)) ++ routed e.1 do
    let t := (← getConstInfo (space.str s!"any_new{v}")).type
    let t := if t.isForall && t.bindingName! == `dg then t.bindingBody! else t
    let some src := (t.getAppArgs[3]?.bind (·.constName?)).bind fun p => (env.find? (p ++ `source)).bind (·.value?) | throwError "{v}"
    let [u, m', v'] := src.getAppArgs.toList.filterMap (·.nat?) | throwError "{v}"
    let tuned := src.isAppOf (space ++ `Tuned.anyNew)
    let head := mkApp (mkConst (space ++ if tuned then `Tuned.head else `head)) src.getAppArgs[0]!
    unless t.isAppOf `NistP.Small.Init.Makes && (tuned || src.isAppOf (space ++ `anyNew)) && m' == m && v' == v && (!tuned || u &&& m == v) && (t.getAppArgs[4]!.find? (· == head)).isSome do throwError "any_new{v}"

end NistP.Small.Rust
