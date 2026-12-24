import NistP.Small.Extra.Watch
import NistP.Small.Text.Kernel
import NistP.Small.Check.AnyIR
/-! # fastp_extend as clang lowers it (statement) -/
namespace NistP.Small.Extra
open NistP.Edge NistP.Small.Llvm NistP.Small.Text

/-- In the form of extends'.  The words PACE, MODE, CHOICE and, but for the bits of mask, CPU are inputs.  The call is stuck if it changes the curve. -/
def extender (D : Dump) (head : List ℕ) (mask value objects : ℕ) : String :=
  Rust.declared ++ view ++ array "head" head ++ s!"int fastp_to_extend(uint64_t *W, uint8_t *B, uint64_t c, uint64_t e);
int fastp_extending(const uint64_t *in, uint64_t *out) \{
  uint64_t W[{32 + room + curveWords + extraWords + 4096}], was[{curveWords}];
  uint8_t B[8192];
  W[0] = {objects}, W[1] = {8 * (32 + room)}, W[2] = 0, W[15] = in[0];
  uint64_t c = fastp_born(W, B, {8 * curveWords}, 0), e = fastp_born(W, B, {8 * extraWords}, 0), *p = fastp_at(W, B, e);
  copy(was, in, {curveWords}), copy(was, head, {known D head});
  was[109] = {Clang.cpuFrom 109 mask value}, was[119] = in[119], was[129] = in[129], was[169] = in[169];
  copy(fastp_at(W, B, c), was, {curveWords}), copy(p, in + {curveWords}, {extraWords});
  int status = fastp_to_extend(W, B, c, e);
  alike(fastp_at(W, B, c), was, {curveWords});
  *out++ = p[0];
  if (status) return status;\n" ++ String.join (D.more.map (fun x => s!"  copy(out, p + {x.1}, {x.2.length}), out += {x.2.length};\n") ++ D.halves.map fun x => s!"  *out++ = half_of(p[{x.1 / 2}], {x.1});\n") ++ "  return status;\n}\n"
def extendIR (heads : List (String × String)) (lowered field : String) (D : Dump) (head : List ℕ) (mask value : ℕ) : Program :=
  let P := Init.program lowered field (heads ++ C.system) (extender D head mask value)
  { P with funcs := P.funcs ++ [("fastp_to_extend", ⟨4, 4, .ret (flat "@fastp_extend" [.get 2, k 0, .get 3, k 0])⟩)] }

/-- On a curve that begins with head and an extra that holds anything, the call ends with these words and this status. -/
def Extends (P : Program) (l : List Isa.Atom) : Prop :=
  SmallBase.Words.Acts P (extends' l.dropLast.length) fun x y => y = Isa.Fn.eval ⟨fun _ _ => [], fun _ _ => True⟩ ⟨0, [], l⟩ x

end NistP.Small.Extra
