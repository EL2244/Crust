import NistP.Small.Check.Clang
import NistP.Small.Check.Init
/-! # fastp_init as clang lowers it: strlen and the caller (part of the statements) -/
namespace NistP.Small.Init
open NistP.Edge NistP.Small.Llvm NistP.Small.Text

/-- As Clang.program, for fastp_init. -/
def program (lowered field : String) (heads : List (String × String)) (driver : Nat → String) : Program :=
  let read (g : Nat) := Llvm.read lowered g (fun c f => if f == "@strlen" then some (flat ".strlen") else Clang.views field c f) true 256
  let D := C.Program.ofC (C.switches "gcc13 x86 optimised __ELF__ !__APPLE__ !FIXED !__has_feature(safe_stack)") (("driver.c", driver (read 0).2.1) :: heads) 1
  let P := (read D.data.length).1
  if !Clang.unrestricted lowered then ⟨[], []⟩ else
  ⟨P.funcs.take helpers ++ [(".strlen", ⟨4, 5, seqs [.set 4 (k 0), .loop (.seq (.ite (.load 1 (at' (.get 2) (b64 .add (.get 3) (.get 4)))) .unset .brk) (.set 4 (b64 .add (.get 4) (k 1)))) .unset, .ret (.get 4)]⟩),
    ("fastp_to_init", ⟨6, 6, .ret (flat "@fastp_init" [.get 2, k 0, .get 3, k 0, .get 4, .get 5])⟩)] ++ D.funcs ++ Rust.counted D s!"fastp_run_{field}" (P.funcs.drop helpers), D.data ++ P.data⟩

/-- In the form of entry, with n words before the tables; the work area lies skew words behind a cache line. -/
def caller (D : Dump) (cpu skew n : Nat) (objects : Nat) : String :=
  Rust.declared ++ s!"int fastp_to_init(uint64_t *W, uint8_t *B, uint64_t c, uint64_t w, int bits, unsigned cpu);
int fastp_make(const uint64_t *in, uint64_t *out) \{
  uint64_t W[{32 + room + curveWords + 8 + workWords + 4096}];
  uint8_t B[8192];
  W[0] = {objects}, W[1] = {8 * (32 + room)}, W[2] = 0, W[22] = 0, W[15] = in[{workAt - 1}];
  uint64_t c = fastp_born(W, B, {8 * curveWords}, 2), w = fastp_born(W, B, {8 * (skew + workWords)}, 0), *work = fastp_at(W, B, w + {8 * skew});
  copy(fastp_at(W, B, c), in, {curveWords}), copy(work, in + {workAt}, {workWords});
  int status = fastp_to_init(W, B, c, w + {8 * skew}, {D.form.bits}, {cpu});
  copy(out, fastp_at(W, B, c), {n + up (Seam.words D 0) + Seam.words D 1});
  return status;
}\n"

end NistP.Small.Init
