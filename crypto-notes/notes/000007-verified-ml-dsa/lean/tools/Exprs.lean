import Lang.CDef
/-! Prints a C program that compares the semantics of C expressions with a compiler: all pairs of operators, and random trees on values at the borders of
the types, each with its type and value wherever the semantics gives one. exprs.sh runs it under the sanitizer for undefined behaviour. -/
open MlDsa.Lang MlDsa.Lang.C

def edges : Array Nat := #[0, 1, 2, 3, 7, 8, 15, 16, 31, 32, 33, 63, 64, 127, 128, 255, 256, 46341, 65535, 65536, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 32 - 1,
  2 ^ 32, 2 ^ 63, 2 ^ 64 - 1]
def types : Array Ty := #[.u8, .u16, .u32, .u64, .u128, .int]
instance : Inhabited Ty := ⟨.int⟩
instance : Inhabited B := ⟨.add⟩
def ops : Array B := #[.mul, .div, .mod, .add, .sub, .shl, .shr, .lt, .le, .eq, .ne, .and, .xor, .or, .land, .lor]
def draw (n : Nat) : StateM Nat Nat := modifyGet fun s => let s := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64; (s / 2 ^ 33 % n, s)
def pick {α : Type} [Inhabited α] (a : Array α) : StateM Nat α := return a[← draw a.size]!
/-- Variable x has the type types[x % 4] and a value near a border; a has four bytes, and t three words. -/
def value (x : Nat) : Nat := edges[x / 4]! % 2 ^ types[x % 4]!.bits
def state : St := ⟨.ofFn (n := 4 * edges.size) (value ·), #[#[0, 1, 200, 255]]⟩
def mix : Fn := ⟨"mix", .u16, [("x", .u8), ("y", .u32)], .bin .sub (.var "x" .u8 0) (.var "y" .u32 1)⟩

def tree : Nat → StateM Nat E
  | 0 => do
    let x ← draw (4 * edges.size)
    match ← draw 8 with
    | 0 => pure (.len "a_len" 0)
    | 1 | 2 => .lit <$> pick edges
    | _ => pure (.var s!"v{x}" types[x % 4]! x)
  | n + 1 => do
    let (a, b, c) := (← tree n, ← tree n, ← tree n)
    match ← draw 16 with
    | 0 => pure a
    | 1 => pure (.get "a" .u8 0 a)
    | 2 => pure (.tab "t" .u32 #[5, 2 ^ 31, 2 ^ 32 - 1] a)
    | 3 | 4 => return .cast (← pick types) a
    | 5 => pure (.not a)
    | 6 | 7 => pure (.cond a b c)
    | 8 => pure (mix.app [a, b])
    | _ => do
      let o ← pick ops
      pure (.bin o a (if o = .shl ∨ o = .shr then .bin .mod b (.lit 140) else b))

def main : IO Unit := do
  IO.println "#include <stdint.h>\n#include <stdio.h>\ntypedef unsigned __int128 mldsa_u128;\nstatic int bad;
#define CHECK(e, t, hi, lo) if (!_Generic((e), t: 1, default: 0) || (mldsa_u128)(e) != ((mldsa_u128)hi << 64 | lo)) bad = puts(#e)
static uint8_t a[4] = {0, 1, 200, 255};\nstatic uint64_t a_len = 4;\nstatic const uint32_t t[3] = {5, 0x80000000u, 0xffffffffu};"
  IO.println mix.text
  for x in [0:4 * edges.size] do IO.println s!"static {types[x % 4]!.text} v{x} = {value x}u;"
  let pairs := ops.toList.flatMap fun o => ops.toList.flatMap fun p => [(13, 6, 3), (1, 0, 2), (2, 3, 1), (0, 5, 4)].flatMap fun (x, y, z) =>
    [E.bin o (.bin p (.lit x) (.lit y)) (.lit z), .bin o (.lit x) (.bin p (.lit y) (.lit z))]
  let trees : List E := pairs ++ Id.run (((List.range 12000).mapM fun i => tree (1 + i % 3)).run' 1)
  let rows := trees.filterMap fun e => (e.eval state).map fun v =>
    let v := (v % 2 ^ 128).toNat
    s!"  CHECK({e.text}, {e.ty.text}, {v / 2 ^ 64}u, {v % 2 ^ 64}u);"
  IO.println s!"int main(void) \{\n{"\n".intercalate rows}\n  printf(\"{rows.length} of {trees.length} expressions have a value: %s\\n\", bad ? \"FAILED\" : \"PASSED\");
  return bad != 0;\n}"
