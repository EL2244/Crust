import FaestRust.Funs
/-! lake env lean --run test/Run.lean FILE: runs the models on each line that src/main.rs prints and compares the result. -/
open Aeneas Aeneas.Std tf_core

/-- Cases run in a dedicated monad, since Aeneas gives `do` a narrower form at `Result`. -/
abbrev M := Except String
instance : MonadLift Result M :=
  ⟨fun r => match r.match with | .ok v => .ok v | .vis (.fail .undef) _ => .error "undefined" | .vis .. => .error "panic" | .div => .error "div"⟩

abbrev Bytes := List U8
def word (ty : UScalarTy) (n : Nat) : UScalar ty := ⟨.ofNat _ n⟩
def number (b : Bytes) : Nat := b.foldr (fun x n => 256 * n + x.val) 0
def bytes (k n : Nat) : Bytes := (List.range k).map fun i => word _ (n / 256 ^ i)
def slice {α : Type} (l : List α) : M (Slice α) := if h : l.length ≤ Usize.max then pure (.from l h) else throw "shape"
def array {α : Type} (n : Usize) (l : List α) : M (Std.Array α n) := if h : l.length = n.val then pure (.from l h) else throw "shape"
def chunks {α : Type} (k : Nat) (l : List α) : List (List α) := (List.range (l.length / k)).map fun i => (l.drop (k * i)).take k
def block (b : Bytes) : M gf128.Gf128 := gf128.Gf128.new (word _ (number b))
def unblock (x : gf128.Gf128) : M Bytes := do pure (bytes 16 (← x.to_u128).val)
def absorb (s : shake.Shake 168#usize) (b : Bytes) : M (shake.Shake 168#usize) := do
  let (s, back) ← s.absorb (← slice b)
  pure (back s)

def matrix (b : Bytes) : M bits.BitMatrix := do
  bits.BitMatrix.from_bytes (word _ (number (b.take 2))) (word _ (number ((b.drop 2).take 2))) (← slice (b.drop 4))
def unmatrix (m : bits.BitMatrix) : M Bytes := do pure (bytes 2 m.rows ++ bytes 2 m.lanes ++ (← m.to_bytes).val)
def index (b : Bytes) : Usize := word _ (number b)

open gf128.Gf128 gf128.Gf128.Insts in
def answer : String → List Bytes → M (List Bytes)
  | "zero", [] => do pure [← unblock (← ZERO), ← unblock (← CoreDefaultDefault.default), ← unblock (← ONE)]
  | "bytes", [a] => do pure [← unblock (← from_bytes (← array _ a)), (← to_bytes (← block a)).val]
  | "xor", [a, b] => do
    let sum ← CoreOpsBitBitXorAssignGf128.bitxor_assign (← CoreCloneClone.clone (← block a)) (← block b)
    pure [← unblock (← CoreOpsBitBitXorGf128Gf128.bitxor (← block a) (← block b)), ← unblock sum]
  | "mul", [a, b] => do
    let same ← CoreCmpPartialEqGf128.eq (← block a) (← block b)
    pure [← unblock (← CoreOpsArithMulGf128Gf128.mul (← block a) (← block b)), [if same then 1#u8 else 0#u8]]
  | "guard", [] => do guard.guarded_deep () ⟨fun _ _ => .fail .panic⟩ ()
  | "guard", [a, b] => do
    let call := ⟨fun (x, y) _ => CoreOpsBitBitXorGf128Gf128.bitxor x y⟩
    pure [← unblock (← guard.guarded_deep () call (← block a, ← block b))]
  | "barrier", [] => do guard.guarded () ⟨fun _ _ => .fail .panic⟩ ()
  | "barrier", [a, b] => do
    let call := ⟨fun (x, y) _ => CoreOpsBitBitXorGf128Gf128.bitxor x y⟩
    pure [← unblock (← guard.guarded () call (← core.hint.black_box (← block a), ← block b))]
  | "round", [a, b] => do pure [← unblock (← aes.round (← block a) (← block b)), ← unblock (← aes.last_round (← block a) (← block b))]
  | "empty", [rows, lanes] => do pure [← unmatrix (← bits.BitMatrix.zero (index rows) (index lanes))]
  | "inverse", [a] => do pure [← unblock (← inverse (← block a))]
  | "dot", [a, b] => do
    let vector (x : Bytes) := do array (word _ (a.length / 16)) (← (chunks 16 x).mapM block)
    pure [← unblock (← dot (← vector a) (← vector b))]
  | "aes", key :: blocks => do
    let cipher ← aes.Aes128.new (← block key)
    (← cipher.encrypt (← array (word _ blocks.length) (← blocks.mapM block))).val.mapM unblock
  | "once", key :: blocks => do
    (← aes.encrypt_once (← block key) (← array (word _ blocks.length) (← blocks.mapM block))).val.mapM unblock
  | "keys", [key] => do (← (← aes.Aes128.new (← block key)).round_keys).val.mapM unblock
  | "rcon", [] => do pure [(← aes.RCON).val]
  | "bit", [a] => [false, true].flatMapM fun bit => do
    pure [← unblock (← times_bit (← block a) bit), bytes 8 (← ct.mask bit).val]
  | "carryless", [a, b] => do (← carryless_mul (← block a) (← block b)).val.mapM unblock
  | "words", [a, b] => do pure [← unblock (← add_words (← block a) (← array _ ((chunks 4 b).map fun w => word _ (number w))))]
  | "matrix", [rows, lanes, b] => do pure [← unmatrix (← matrix (rows ++ lanes ++ b))]
  | "transpose", [m] => do pure [← unmatrix (← (← matrix m).transpose)]
  | "elements", [m] => do
    let elements ← (← matrix m).to_elements
    pure [← unmatrix (← bits.BitMatrix.from_elements elements.deref), (← elements.val.mapM unblock).flatten]
  | "row", [m, row] => do pure [(← (← matrix m).row_bytes (index row)).val]
  | "get", [m, row, lane] => do pure [[if ← (← matrix m).get (index row) (index lane) then 1#u8 else 0#u8]]
  | "add", [m, row, n, other] => do pure [← unmatrix (← (← matrix m).xor_row (index row) (← matrix n) (index other))]
  | "slice", [m, a, b] => do pure [← unmatrix (← (← matrix m).slice_lanes ⟨index a, index b⟩)]
  | "sum", [m, n] => do
    pure [← unmatrix (← bits.BitMatrix.Insts.CoreOpsBitBitXorShared0BitMatrixBitMatrix.bitxor (← matrix m) (← matrix n))]
  | "mix", [m, n] => do pure [← unmatrix (← (← matrix m).mix_rows (← matrix n))]
  | "cell", [a] => open std.sync.once_lock in do
    let cell ← OnceLock.new Bytes
    pure [← cell.get_or_init ⟨fun x _ => .ok x⟩ a, ← cell.get_or_init ⟨fun x _ => .ok x⟩ a]
  | "trailing", [x] => do pure [bytes 4 (← core.num.Usize.trailing_zeros (word _ (number x))).val]
  | "wipe", [b] => do
    let blocks ← ct.wipe ⟨{ clone := CoreCloneClone.clone }⟩ ⟨CoreDefaultDefault.default⟩ (← slice (← (chunks 16 b).mapM block))
    let shorts ← ct.wipe core.marker.CopyU16 core.default.DefaultU16 (← slice ((chunks 2 b).map fun w => word _ (number w)))
    let plain ← ct.wipe core.marker.CopyU8 core.default.DefaultU8 (← slice b)
    pure [shorts.val.flatMap fun x => bytes 2 x.val, (← blocks.val.mapM unblock).flatten, plain.val]
  | "keccak", [b] => do
    let state ← keccak.keccak_f (← array _ ((chunks 8 b).map fun w => word _ (number w)))
    pure [state.val.flatMap fun w => bytes 8 w.val]
  | "shake", reads :: parts => do
    let sponge ← parts.foldlM absorb (← shake.Shake.new 168#usize)
    let (stream, out) ← reads.foldlM (init := (← sponge.finish, [])) fun (stream, out) n => do
      let (stream, s) ← stream.fill (← slice (.replicate n.val 0xa5#u8))
      pure (stream, out ++ [s.val])
    let (_, out) ← [0, 2, 16, 32].foldlM (init := (stream, out)) fun (stream, out) n => do
      let (a, stream) ← stream.bytes (word _ n)
      pure (stream, out ++ [a.val])
    pure (out ++ [(← (← (← absorb (← shake.Shake.Insts.CoreCloneClone.clone sponge) [7#u8]).finish).bytes 200#usize).1.val])
  | "times8", n :: start :: parts => do
    let sponges ← (← absorb (← shake.Shake.new 168#usize) start).times8
    let sponges ← (chunks 8 parts).foldlM (init := sponges) fun s group => do
      let (s, back) ← s.absorb (← array _ (← group.mapM slice))
      pure (back s)
    pure ((← sponges.finish (word _ (number n))).val.map (·.val))
  | _, _ => throw "shape"
def labels := ["zero", "bytes", "xor", "mul", "guard", "inverse", "dot", "aes", "trailing", "wipe", "keccak", "shake", "times8",
  "once", "keys", "rcon", "bit", "carryless", "words", "matrix", "transpose", "elements", "row", "get", "add", "slice", "sum",
  "mix", "cell", "barrier", "round", "empty"]

/- Every model stands in a case, but for `drop`, which unreached.txt lists, and `clear_spare`, which no model calls. -/
open Lean in
run_cmd do
  let env ← getEnv
  let rec reach (seen : NameSet) : Nat → Name → NameSet
    | 0, _ => seen
    | k + 1, n => if seen.contains n then seen else
      let inner := if env.getModuleIdxFor? n = none then ((env.find? n).bind (·.value?)).elim #[] (·.getUsedConstants) else #[]
      inner.foldl (reach · k) (seen.insert n)
  let seen := reach {} 20 ``answer
  let modules := (env.header.moduleNames.zip env.header.moduleData).filter (·.1 ∈ [`TfCore.Funs, `TfCore.Field, `TfCore.Cipher, `TfCore.Matrix, `FaestRust.FunsExternal])
  for c in modules.flatMap (·.2.constants) do
    if c.isDefinition ∧ c.type.getForallBody.isAppOf ``Result ∧ !c.name.isInternalDetail ∧ !(`TfCore).isPrefixOf c.name ∧ !seen.contains c.name ∧
        ¬ [`drop, `clear_spare, `clear_spare.default].any (·.isSuffixOf c.name) then
      logError m!"no case for {c.name}"

def unhex (s : String) : Bytes := (chunks 2 (s.toList.drop 1)).map fun p =>
  word _ (p.foldl (fun n c => 16 * n + if c.isDigit then c.toNat - 48 else c.toNat - 87) 0)
def hex (b : Bytes) : String := "x" ++ .join (b.map fun x => .ofList [(x.val / 16).digitChar, (x.val % 16).digitChar])
def shown : M (List Bytes) → List String | .ok v => v.map hex | .error e => [e]

def main (args : List String) : IO UInt32 := do
  let lines := (← IO.FS.lines args.head!).toList.map fun l => (l.splitOn " ").filter (· ≠ "")
  let mut bad := 0
  for label in labels do
    let mine := lines.filter (·.head? == some label)
    let wrong := mine.filter fun w =>
      shown (answer label (((w.drop 1).takeWhile (· ≠ ":")).map unhex)) ≠ (w.dropWhile (· ≠ ":")).drop 1
    IO.println s!"{label} cases {mine.length} differ {wrong.length}"
    if mine = [] then bad := bad + 1
    bad := bad + wrong.length
  bad := bad + (lines.filter fun w => w.head! ∉ labels).length
  IO.println s!"cases {lines.length} faults {bad}"
  return if bad = 0 then 0 else 1
