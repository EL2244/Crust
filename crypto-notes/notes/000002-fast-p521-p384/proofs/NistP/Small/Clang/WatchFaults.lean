import NistP.Small.Clang.ReadFaults
import NistP.Small.Rust.Watch
import NistP.Small.Clang.Mulx384
import NistP.Small.Clang.Ifma384
import NistP.Small.Clang.Neon384
/-! # Controls of Watch on the C -/
namespace NistP.Small.Watch
open NistP.Edge NistP.Small.Text NistP.Small.Rust

def mulx384 := inC "mulx384" Text.Mulx384.dump [2]
def put (t at' lines : String) : String := t.replace at' (lines ++ "\n" ++ at')
def through (a n : ℕ) (t : String) (mode := Mode.kept) : Bool := t == Clang.x86 || passes mulx384 2 a n mode (c C384.heads Text.Mulx384.head t mulx384 2 a n mode)
/-- The text is changed and read, and it is refused. -/
def stopped (a n : ℕ) (t : String) (mode := Mode.kept) : Bool := Clang.stillRead Clang.x86 t && !through a n t mode
def body (f : String) : String := ((Clang.x86.splitOn s!" @{f}(").getD 1 "" |>.splitOn "\n}").headD ""
/-- Lines before the return of f -/
def last (f lines : String) : String := Clang.x86.replace (body f) (put (body f) "  ret i32 " lines)

/-- a byte of d in the work area, or SCALARS on d, after the run is refused, and a public byte there passes. -/
#control refused_mends : (stopped 0 0 (last "fastp_public_key" "  %f1 = load i8, ptr %d, align 1\n  %f2 = getelementptr i8, ptr %w, i64 56000\n  store i8 %f1, ptr %f2, align 1") &&
    through 0 0 (last "fastp_public_key" "  %f1 = load i8, ptr %storage, align 1\n  %f2 = getelementptr i8, ptr %w, i64 56000\n  store i8 %f1, ptr %f2, align 1") &&
    stopped 0 0 (last "fastp_public_key" "  %f0 = call ptr @memory_of(ptr %storage, ptr %w)\n  %f1 = call i32 @run(ptr %storage, i32 4, ptr %f0, ptr null, ptr %d, ptr %d, ptr null)")) = true

def store (x : String) := s!"  %f1 = load i8, ptr {x}, align 1\n  %f2 = getelementptr i8, ptr %w, i64 56000\n  store i8 %f1, ptr %f2, align 1"
def test (x : String) := s!"  %f1 = load i8, ptr {x}, align 1\n  %f2 = icmp eq i8 %f1, 5"
/-- calls that read a seed and do not end cleared, a byte of the seed in the work area, and a test of the seed or of the tables over it are refused. -/
#control refused_seed : (stopped 1 0 (Clang.x86.replace "  call void @clear(" "  ; ") && stopped 7 0 (Clang.x86.replace "  call void @clear(" "  ; ") &&
    stopped 7 0 (last "fastp_prepare_peer" (store "%seed")) && stopped 1 0 (last "fastp_ecdh" (store "%seed")) && stopped 1 0 (last "fastp_ecdh" (test "%seed")) &&
    stopped 7 0 (last "fastp_prepare_peer" (test "%to")) .derived && through 7 0 (last "fastp_prepare_peer" (test "%to")) && stopped 5 0 (last "fastp_ecdh_prepared" (test "%from")) .derived) = true

def into (x y : String) := s!"  %f1 = load i8, ptr {x}, align 1\n  %f2 = getelementptr i8, ptr {y}, i64 40\n  store i8 %f1, ptr %f2, align 1"
/-- k in the tail of the buffer that the machine writes to, if kept -/
def wide (kept : Bool) : String := Clang.x86.replace (body "fastp_sign") (((body "fastp_sign").replace "ptr noundef %signature)" "ptr noundef %f0)").replace "entry:\n" ("entry:\n  %f0 = alloca [200 x i8], align 1\n  %f3 = getelementptr i8, ptr %f0, i64 92\n" ++ (if kept then into "%k" "%f3" else "") ++ "\n"))
/-- a secret behind the output of the machine, in the curve, the peer or the point is refused, and so are zeros in place of clear. -/
#control refused_kept : (stopped 2 64 (wide true) && stopped 0 0 (last "fastp_public_key" (into "%d" "%storage")) &&
    stopped 5 0 (last "fastp_ecdh_prepared" (into "%d" "%from")) && stopped 1 0 (last "fastp_ecdh" (into "%d" "%point")) && stopped 7 0 (last "fastp_prepare_peer" (into "%seed" "%to")) &&
    (let t := Clang.x86.replace "@clear(ptr noundef %c, ptr noundef %m) #0 {\nentry:\n" "@clear(ptr noundef %c, ptr noundef %m) #0 {\nentry:\n  call void @llvm.memset.p0.i64(ptr align 8 %m, i8 0, i64 4032, i1 false)\n  ret void\nf0:\n"
     stopped 1 0 t && stopped 7 0 t)) = true

def drained (f : String) := if f == "fastp_prepare_peer" then "" else "  call void @drain()\n"
/-- Lines at the start of f and before its return -/
def around (f top lines : String) : String := Clang.x86.replace (body f) ((put (body f) "  ret i32 " lines).replace "entry:\n" ("entry:\n" ++ drained f ++ top ++ "\n"))
/-- The text is changed, its calls end, and it is refused. -/
def caught (a n : ℕ) (t : String) (mode := Mode.kept) : Bool :=
  stopped a n t mode && ending mulx384 2 a n mode (c C384.heads Text.Mulx384.head t mulx384 2 a n mode)
def behind (f at' lines : String) (top := "") : String := Clang.x86.replace (body f) (((body f).replace at' (at' ++ lines)).replace "entry:\n" ("entry:\n" ++ drained f ++ top ++ "\n"))
def comb (x : String) := around "fastp_ecdh" "  %f0 = alloca [4 x i64], align 16" s!"  %f1 = call ptr @memory_of(ptr %storage, ptr %w)\n  %f2 = getelementptr i8, ptr %f1, i64 1520
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %f2, ptr align 8 %f0, i64 32, i1 false)\n  %f3 = call i32 @run(ptr %storage, i32 14, ptr %f1, ptr null, ptr null, ptr null, ptr null)\n  %f4 = getelementptr i8, ptr %f1, i64 4800
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %f0, ptr align 8 %f4, i64 32, i1 false)\n  call void @clear(ptr %storage, ptr %f1)" |>.replace "  %f0 = alloca [4 x i64], align 16\n"
    s!"  %f0 = alloca [4 x i64], align 16\n  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %f0, ptr align 1 {x}, i64 32, i1 false)\n"
def big (n : ℕ) (x : String) := around "fastp_sign" s!"  %f0 = alloca [{n} x i8], align 1\n  %f3 = getelementptr i8, ptr %f0, i64 {n - 60}\n  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %f3, ptr align 1 {x}, i64 48, i1 false)" ""
def read (x : String) (o : ℕ) := s!"  %f1 = getelementptr i8, ptr {x}, i64 {o}\n  %f2 = load i8, ptr %f1, align 1"
/-- a second run on secrets is refused, also one whose status is tested in ecdh; so are a signature that goes to another place or is written to after the run, and a status that is not that of the run. -/
#control refused_again : (caught 2 64 (behind "fastp_sign" "%add.ptr, ptr noundef %d, ptr noundef %k, ptr noundef %signature)\n" "  %f1 = call ptr @memory_of(ptr %call, ptr %w)\n  %f2 = call i32 @run(ptr %call, i32 3, ptr %f1, ptr %add.ptr, ptr %f3, ptr %f3, ptr %f0)\n"
      "  %f0 = alloca [96 x i8], align 1\n  %f3 = alloca [48 x i8], align 1") &&
    caught 2 64 (behind "fastp_sign" "i64 noundef %length)\n" "  %f2 = call i32 @run(ptr %call, i32 3, ptr %call1, ptr %storage, ptr %d, ptr %k, ptr %signature)\n") &&
    caught 1 0 (last "fastp_ecdh" "  %f1 = call ptr @memory_of(ptr %storage, ptr %w)\n  %f2 = call i32 @run(ptr %storage, i32 1, ptr %f1, ptr %storage, ptr %point, ptr null, ptr %shared)\n  %f3 = icmp eq i32 %f2, 0") &&
    caught 2 64 (wide false) && caught 2 64 (last "fastp_sign" "  store i8 0, ptr %signature, align 1") &&
    stopped 0 0 (Clang.x86.replace (body "fastp_public_key") (((body "fastp_public_key").splitOn "  ret i32 ").headD "" ++ "  ret i32 0"))) = true
/-- d in place of the random scale of a comb and k far down the stack are refused, and so are reads of the seed, the peer's seed or d after the run that clears; public bytes in these places pass. -/
#control refused_late : (caught 1 0 (comb "%d") .known && through 1 0 (comb "%point") .known && caught 2 64 (big 8400 "%k") && caught 2 64 (big 400 "%k") && through 2 64 (big 400 "%storage") &&
    caught 7 0 (last "fastp_prepare_peer" (read "%seed" 0)) && caught 7 0 (last "fastp_prepare_peer" (read "%to" 82983)) && through 7 0 (last "fastp_prepare_peer" (read "%to" 82944)) &&
    caught 5 0 (last "fastp_ecdh_prepared" (read "%d" 0))) = true

def warm (f x : String) := around f s!"  %f1 = load i8, ptr {x}, align 1\n  %f2 = zext i8 %f1 to i64\n  %f4 = getelementptr i8, ptr %storage, i64 %f2\n  call void @llvm.prefetch.p0(ptr %f4, i32 0, i32 3, i32 1)" ""
def moved (f x y : String) (o : Int) := around f s!"  %f1 = load i8, ptr {x}, align 1\n  %f2 = getelementptr i8, ptr {y}, i64 {o}\n  store i8 %f1, ptr %f2, align 1" ""
def late := around "fastp_ecdh" "  %f0 = load i8, ptr %seed, align 1" "  %f1 = call ptr @memory_of(ptr %storage, ptr %w)\n  %f2 = getelementptr i8, ptr %f1, i64 1584\n  store i8 %f0, ptr %f2, align 1
  %f3 = call i32 @run(ptr %storage, i32 14, ptr %f1, ptr null, ptr null, ptr null, ptr null)\n  call void @llvm.memset.p0.i64(ptr align 8 %f2, i8 0, i64 8, i1 false)"
/-- a prefetch by d or the seed, a byte of the seed in the last word of T2 after the run that clears, a write to the shared secret after its run, a secret before the work area or in the buffer of another,
and a secret that is touched under a curve without its stamp or without a seed are refused. -/
#control refused_more : (caught 1 0 (warm "fastp_ecdh" "%d") && caught 7 0 (warm "fastp_prepare_peer" "%seed") && through 1 0 (warm "fastp_ecdh" "%storage") && caught 1 0 late &&
    caught 5 0 (last "fastp_ecdh_prepared" "  store i8 7, ptr %shared, align 1") && caught 0 0 (moved "fastp_public_key" "%d" "%w" (-8)) && caught 2 64 (moved "fastp_sign" "%k" "%digest" 60) &&
    caught 2 64 (moved "fastp_sign" "%k" "%d" 3) && caught 0 0 (around "fastp_public_key" (read "%d" 0) "") .unfit && through 0 0 (around "fastp_public_key" (read "%d" 0) "") &&
    caught 1 0 (around "fastp_ecdh" (read "%d" 0) "") .null && caught 7 0 (around "fastp_prepare_peer" (read "%to" 82952) "") .null) = true

def atop (f : String) (dump : ℕ → Dump) (head : ℕ → List ℕ) (cpu a n : ℕ) (mode : Mode) (t : String) : Bool := passes (inC f dump [cpu]) cpu a n mode (c C384.heads head t (inC f dump [cpu]) cpu a n mode)
def without (t f line : String) : String := "\ndefine ".intercalate ((t.splitOn "\ndefine ").map fun b =>
  if (((b.splitOn "\n").headD "").splitOn s!" @{f}(").length > 1 then "\n".intercalate ((b.splitOn "\n").filter (!·.startsWith line)) else b)
def paced (x : String) := s!"  %f1 = load i64, ptr {x}, align 8\n  %f2 = and i64 %f1, 2\n  %f3 = getelementptr i8, ptr %call5, i64 952\n  %f4 = load i64, ptr %f3, align 8\n  %f5 = or i64 %f4, %f2\n  store i64 %f5, ptr %f3, align 8\n"
/-- A changed text for AArch64 if it is read, else the text itself -/
def kept (t : String) : String := if Clang.stillRead Clang.a64 t then t else Clang.a64
/-- elements that are not wiped, PACE from a table of the peer, no drain, an empty one, a late one, none behind the digest, and x18 not cleared are refused; the texts pass. -/
#control refused_steps : [!stopped 7 0 (without Clang.x86 "fastp_prepare_peer" "  call void @llvm.memset.p0.i64(ptr align 8 %add.ptr") .derived,
    !stopped 5 0 (behind "fastp_ecdh_prepared" "  call void @factor(" "" |>.replace "  call void @factor(ptr noundef %call" (paced "%from" ++ "  call void @factor(ptr noundef %call")) .derived,
    !stopped 0 0 (without Clang.x86 "fastp_public_key" "  call void @drain"), !stopped 1 0 (without Clang.x86 "drain" "  call void asm"),
    !stopped 0 0 ((without Clang.x86 "fastp_public_key" "  call void @drain").replace "  %call1 = call ptr @memory_for_base" "  call void @drain()\n  %call1 = call ptr @memory_for_base"),
    !stopped 2 64 (without Clang.x86 "digest_of" "  call void @drain"),
    atop "neon384" Text.Neon384.dump Text.Neon384.head 4 1 0 .kept (kept (Clang.a64.replace " \"zero-call-used-regs\"=\"all-gpr\"" "")),
    atop "neon384" Text.Neon384.dump Text.Neon384.head 4 0 0 .kept (kept (without Clang.a64 "execute" "  call void @fastp_clear_x18")), atop "neon384" Text.Neon384.dump Text.Neon384.head 4 7 0 .kept (kept (without Clang.a64 "fastp_flush" "  call void @fastp_clear_x18")),
    !atop "neon384" Text.Neon384.dump Text.Neon384.head 4 1 0 .kept Clang.a64, !atop "neon384" Text.Neon384.dump Text.Neon384.head 4 7 0 .kept Clang.a64, !atop "ifma384" Text.Ifma384.dump Text.Ifma384.head 579 7 0 .null Clang.x86].any id = false

end NistP.Small.Watch
