import NistP.Small.Clang.WatchFaults
/-! # Controls of Watch in C: carries, the output, other stamps, long digests -/
namespace NistP.Small.Watch
open NistP.Edge NistP.Small.Text NistP.Small.Rust

/-- %f5 is the carry out of the top bit of the byte at x. -/
def carry (x : String) (o := "uadd") := s!"  %f1 = load i8, ptr {x}, align 1\n  %f2 = zext i8 %f1 to i64\n  %f3 = shl i64 %f2, 56
  %f4 = call \{ i64, i1 } @llvm.{o}.with.overflow.i64(i64 %f3, i64 -9223372036854775808)\n  %f5 = extractvalue \{ i64, i1 } %f4, 1\n  %f6 = zext i1 %f5 to i64\n"
def fetched := "  %f7 = getelementptr i64, ptr %storage, i64 %f6\n  call void @llvm.prefetch.p0(ptr %f7, i32 0, i32 3, i32 1)"
def stored (x : String) := s!"  %f7 = getelementptr i8, ptr %w, i64 56000\n  store i64 {x}, ptr %f7, align 8"
/-- in C, a prefetch by a carry out of d, k or the seed is refused, and so are such a carry in the work area and d there if a public word carries; a public carry there passes. -/
#control refused_carry : (caught 1 0 (around "fastp_ecdh" (carry "%d" ++ fetched) "") && caught 1 0 (around "fastp_ecdh" (carry "%seed" ++ fetched) "") && caught 2 64 (around "fastp_sign" (carry "%k" ++ fetched) "") &&
    caught 2 64 (around "fastp_sign" (carry "%k" ++ stored "%f6") "") && caught 7 0 (around "fastp_prepare_peer" (carry "%seed" ++ fetched) "") && caught 1 0 (around "fastp_ecdh" (carry "%d" "sadd" ++ fetched) "") &&
    caught 1 0 (around "fastp_ecdh" (carry "%point" ++ "  %f8 = load i8, ptr %d, align 1\n  %f9 = zext i8 %f8 to i64\n  %f0 = select i1 %f5, i64 %f9, i64 0\n" ++ stored "%f0") "") &&
    through 1 0 (around "fastp_ecdh" (carry "%point" ++ stored "%f6") "") && through 1 0 (around "fastp_ecdh" (carry "%storage" ++ fetched) "")) = true

def clears := "  %f1 = call ptr @memory_of(ptr %storage, ptr %w)\n  call void @clear(ptr %storage, ptr %f1)\n"
/-- Before all else in f but drain: lines, if word o at x compares so with y -/
def given (f x : String) (o : ℕ) (how y lines : String) : String := Clang.x86.replace (body f) ((body f).replace "entry:\n"
  s!"f.top:\n{drained f}  %f1 = getelementptr i64, ptr {x}, i64 {o}\n  %f2 = load i64, ptr %f1, align 8\n  %f3 = icmp {how} i64 %f2, {y}\n  br i1 %f3, label %f.yes, label %entry\nf.yes:\n{lines}\nentry:\n")
def copied (x y : String) (status : ℕ) := s!"  call void @llvm.memcpy.p0.p0.i64(ptr align 1 {x}, ptr align 1 {y}, i64 48, i1 false)\n  ret i32 {status}"
def left (x : String) := s!"  %f4 = load i8, ptr {x}, align 1\n  %f5 = getelementptr i8, ptr %w, i64 56000\n  store i8 %f4, ptr %f5, align 1\n  br label %entry"
def stamp : ℕ := (Text.Mulx384.head 2).getD stampAt 0
/-- in C, a write to the output after the run and a clear is refused, and so are success without a run and a refusal with d in the output; the clear alone and a refusal with public bytes there pass. -/
#control refused_output : (caught 2 64 (around "fastp_sign" "  %f0 = load i8, ptr %k, align 1" (clears ++ "  store i8 %f0, ptr %signature, align 1")) &&
    caught 1 0 (last "fastp_ecdh" (clears ++ "  store i8 7, ptr %shared, align 1")) && through 1 0 (last "fastp_ecdh" clears) &&
    caught 2 64 (given "fastp_sign" "%w" 8400 "eq" "7" (copied "%signature" "%k" 0)) && caught 2 64 (given "fastp_sign" "%w" 8400 "eq" "7" (copied "%signature" "%storage" 0)) &&
    caught 5 0 (given "fastp_ecdh_prepared" "%from" peerTables "ne" s!"{stamp}" (copied "%shared" "%d" 1)) &&
    through 5 0 (given "fastp_ecdh_prepared" "%from" peerTables "ne" s!"{stamp}" (copied "%shared" "%storage" 1))) = true
/-- in C, a secret that is left only if an unused word of the curve or the peer has some value is refused, and so is a stamp compared under a mask; public bytes pass. -/
#control refused_unused : (caught 0 0 (given "fastp_public_key" "%storage" 2000 "eq" "77" (left "%d")) && through 0 0 (given "fastp_public_key" "%storage" 2000 "eq" "77" (left "%storage")) &&
    caught 1 0 (given "fastp_ecdh" "%storage" 37000 "eq" "77" (left "%d")) && caught 7 0 (given "fastp_prepare_peer" "%storage" 2000 "eq" "77" (left "%seed")) &&
    caught 5 0 (given "fastp_ecdh_prepared" "%from" (peerTables - 1) "eq" "77" (left "%d")) &&
    caught 0 0 (given "fastp_public_key" "%storage" stampAt "eq" s!"{stamp ^^^ 2 ^ 27}" (left "%d")) .unfit) = true

/-- in C, a secret that is left under a peer with another stamp, or read under a curve with another stamp or field, is refused; so is byte 72 of a digest in the work area. -/
#control refused_stamps : (caught 5 0 (given "fastp_ecdh_prepared" "%from" peerTables "eq" "77" (left "%d")) && through 5 0 (given "fastp_ecdh_prepared" "%from" peerTables "eq" "77" (left "%storage")) &&
    [(stampAt, 0), (stampAt, stamp ^^^ 1), (stampAt, stamp ^^^ 2 ^ 63), (numberAt, 384 * 2 ^ 32)].all (fun x : ℕ × ℕ => let t := given "fastp_sign" "%storage" x.1 "eq" s!"{x.2}" (left "%k")
      caught 2 64 t .unfit && through 2 64 t) &&
    caught 7 0 (given "fastp_prepare_peer" "%storage" stampAt "eq" s!"{stamp ^^^ 1}" (left "%seed")) .unfit &&
    caught 2 128 (around "fastp_sign" ("  %f0 = getelementptr i8, ptr %digest, i64 72\n" ++ store "%f0") "")) = true

end NistP.Small.Watch
