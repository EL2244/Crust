import NistP.Small.Check.Flat
import NistP.Small.Check.Taint
/-! # The caller for the statements on time (part of the statements) -/
namespace NistP.Small.Rust
open NistP.Edge NistP.Small.Text

/-- Words of W and bytes of B for the crate's local objects -/
def stackWords : Nat := 65536
def stackBytes : Nat := 8192

/-- Functions do not give back the room of their local objects, so that all they ever held last is seen. -/
def keeping : Code → Code
  | c@(.store 8 p (.get _)) => if p == Llvm.cell (.num 1) || p == Llvm.cell (.num 2) then .unset else c
  | .seq a b => .seq (keeping a) (keeping b)
  | .ite c a b => .ite c (keeping a) (keeping b)
  | .loop a b => .loop (keeping a) b
  | c => c
def lasting (P : Program) : Program := { P with funcs := P.funcs.map fun f => (f.1, { f.2 with body := keeping f.2.body }) }

/-- What stands before the machine is also given W and the address of the output. -/
def handing (symbol : String) : Code → Code
  | .call (.fn f) l => if f == symbol then .call (.fn f) (append l) else .call (.fn f) l
  | .seq a b => .seq (handing symbol a) (handing symbol b)
  | .ite c a b => .ite c (handing symbol a) (handing symbol b)
  | .loop a b => .loop (handing symbol a) b
  | .set x a => .set x (handing symbol a)
  | .ret a => .ret (handing symbol a)
  | c => c
where
  address : Code → Code
    | .ite _ (.narrow (.step _ _ (.call _ (.arg _ (.arg _ (.arg a _)))) o) _) _ | .ite _ (.step _ _ (.call _ (.arg _ (.arg _ (.arg a _)))) o) _ => Llvm.b64 .add a o
    | _ => .stop
  append : Code → Code
    | .arg a .nil => .arg a (.arg Llvm.W (.arg (address a) .nil))
    | .arg a r => .arg a (append r)
    | c => c
def handed (symbol : String) (P : Program) : Program := { P with funcs := P.funcs.map fun f => if f.1.front == '@' then (f.1, { f.2 with body := handing symbol f.2.body }) else f }

/-- What a driver does not allow, it answers by showing W[26], which holds a secret word, as the operand of a division: two such calls do not look alike. -/
def refusing : String := "static uint64_t show(uint64_t x) { return x / 3; }\n"
/-- Local objects beyond those that a driver shows -/
def beyond (words bytes : Nat) : String := s!"  if (W[1] / 8 > words_at + {words} || W[2] > bytes_at + {bytes}) show(W[26]);\n"

/-- Behind the inputs of entry: words for all of a curve, key or peer that the call is not given otherwise. -/
def freshWords : Nat := curveWords + keyRoom + 8
def freshAt (D : Dump) (a n : Nat) : Nat := ((entry D a n).objs.headD default).len / 8
/-- The store of the curve and the words of the peer hold such words before a driver of Flat writes to them. -/
def renewed (at' pad skew words : Nat) (text : String) : String :=
  text.replace "  unpack(p, in" s!"  copy(fastp_at(W, B, store), in + {at'}, {pad + curveRoom}), copy(fastp_at(W, B, words), in + {at' + curveWords}, {skew + words});\n  unpack(p, in"
def freshly (D : Dump) (curve programs : List Nat) (pad skew a n : Nat) (objects : Nat) : String :=
  renewed (freshAt D a n) pad skew (if a = 5 then peerRoom else keyRoom) (caller D curve programs pad skew a n false objects)

/-- As caller, on a stack of zeros; behind the output it shows the stack as the call leaves it. -/
def steady (D : Dump) (curve programs : List Nat) (pad skew a n : Nat) (objects : Nat) : String :=
  let k := cellsOf (outBytes D.form.size a)
  (((((freshly D curve programs pad skew a n objects).replace "int fastp_call" (refusing ++ "int fastp_call")).replace "uint64_t W[" s!"uint64_t W[{stackWords} + ").replace "uint8_t B[" s!"uint8_t B[{stackBytes} + ").replace "  int status = " s!"  uint64_t words_at = W[1] / 8, bytes_at = W[2];
  __builtin_memset(W + words_at, 0, {8 * stackWords}), __builtin_memset(B + bytes_at, 0, {stackBytes});
  W[25] = 0, W[26] = in[0];
  int status = ").replace "  return status;" s!"{beyond stackWords stackBytes}  copy(out + {k}, W + words_at, {stackWords});
  __builtin_memcpy(out + {k + stackWords}, B + bytes_at, {stackBytes});
  return status;"
/-- Before the machine: it writes to an output of the size of the function's, which is then copied.  One run has an output. -/
def gate (D : Dump) (symbol : String) (a : Nat) : String :=
  s!"int fastp_machine(const uint64_t *program, uint64_t *m, const uint64_t *tables, const uint8_t *in0, const uint8_t *in1, uint8_t *out);
int {symbol}(const uint64_t *program, uint64_t *m, const uint64_t *tables, const uint8_t *in0, const uint8_t *in1, uint8_t *out, uint64_t *W, uint64_t address) \{
  uint8_t o[{outBytes D.form.size a}] = \{0};
  if (!out) return fastp_machine(program, m, tables, in0, in1, 0);
  if (W[25]) show(W[26]);
  W[25] = 1;
  int status = fastp_machine(program, m, tables, in0, in1, o);
  for (int i = 0; i < {outBytes D.form.size a}; i++) out[i] = o[i];
  return status;
}\n"
def steadyIn (D : Dump) (a n : Nat) : Nat := 8 * (freshAt D a n + freshWords)
def steadyFirst (D : Dump) (a : Nat) : Nat := 8 * cellsOf (outBytes D.form.size a)
def steadyOut (D : Dump) (a : Nat) : Nat := steadyFirst D a + 8 * stackWords + stackBytes
/-- d, k and the digest are secret; so is all else, but for whether a peer is of the curve's field, and in ecdh the point, the seed and what the work area held (for the seed see Watch). -/
def told (a o : Nat) : Bool := a == 1 && 8 * 27 ≤ o || a == 5 && o / 8 == 63
def toldAt (a top : Nat) : List (Nat × Nat) := if a = 1 then [(8 * 27, top)] else if a = 5 then [(8 * 63, 8)] else []

end NistP.Small.Rust
