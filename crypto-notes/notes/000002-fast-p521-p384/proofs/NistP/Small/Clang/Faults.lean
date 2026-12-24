import NistP.Small.Clang.ReadFaults
import NistP.Small.Clang.Mulx384
import NistP.Small.Prep.Mulx384
import NistP.Small.Prep.Ifma384
import NistP.Kernel.Written
import NistP.Small.Clang.Ifma384
/-! # Controls: faults put into the lowered text -/
namespace NistP.Small.Clang
open NistP.Small.Text Text.Mulx384

/-- The text does not have a, or with b in its place it is not read or the check passes. -/
def seeded (i : ℕ) (a b : String) : Bool := (x86.splitOn a).length < 2 || !stillRead x86 (x86.replace a b) || Prep.Mulx384.check 2 (Mulx384.writer 2 3 i none (Text.Mulx384.head 2) (x86.replace a b)) [] i

/-- refused is a point off the curve that is taken where the last word of the scratch, or of the memory, held 77. -/
#control unmarked : [503, 7703].all (fun j =>
    let t := x86.replace "  %call33 = call i32 @run(" s!"  %at = getelementptr inbounds i64, ptr %m, i64 {j}\n  %was = load i64, ptr %at, align 8\n  %hit = icmp eq i64 %was, 77\n  %call33 = call i32 @run("
    let u := t.replace "%lnot = xor i1 %tobool38, true" "%either = or i1 %tobool38, %hit\n  %lnot = xor i1 %either, true"
    t != x86 && u != t && stillRead x86 u && !Prep.Mulx384.check 2 (Mulx384.writer 2 3 3 none (Text.Mulx384.head 2) u) [] 3) = true

/-- refused are a stamp after a failure, tests left out or against n, half a point kept, x for y, entries out of place, another program, the piece on the memory, a turned status,
a signed overflow, a shift by the width, a piece without END, and a random scale without the seed. -/
#control refused : [seeded 0 "%cond = phi i64 [ 0, %cond.true ], [ %1, %cond.false ]" "%cond = phi i64 [ 1, %cond.true ], [ %1, %cond.false ]",
    seeded 3 "%lnot = xor i1 %tobool38, true" "%lnot = xor i1 %tobool38, %tobool38",
    seeded 3 "br i1 %tobool13, label %if.end, label %if.then" "br label %if.end",
    seeded 0 "%add.ptr11 = getelementptr inbounds i64, ptr %arraydecay10, i64 0\n  %call12 = call i64 @fastp_sub" "%add.ptr11 = getelementptr inbounds i64, ptr %arraydecay10, i64 40\n  %call12 = call i64 @fastp_sub",
    seeded 0 "%mul = mul i64 2, %conv\n  call void @llvm.memmove" "%mul = mul i64 1, %conv\n  call void @llvm.memmove",
    seeded 3 "ptr noundef %add.ptr3, ptr noundef %add.ptr5," "ptr noundef %add.ptr3, ptr noundef %point,",
    seeded 3 "ptr noundef %add.ptr, i32 noundef %index, i32 noundef %call6" "ptr noundef %add.ptr, i32 noundef %m, i32 noundef %call6",
    seeded 3 "@run(ptr noundef %c, i32 noundef 13," "@run(ptr noundef %c, i32 noundef 12,",
    seeded 3 "%piece = getelementptr inbounds %struct.memory, ptr %m, i32 0, i32 2" "%piece = getelementptr inbounds %struct.memory, ptr %m, i32 0, i32 0",
    seeded 3 "%lnot = xor i1 %tobool26, true" "%lnot = xor i1 %tobool26, false",
    seeded 3 "%div = sdiv i32 %sub, %2" "%big = add nsw i32 2147483647, %2\n  %div = sdiv i32 %sub, %2",
    seeded 3 "%div = sdiv i32 %sub, %2" "%far = shl i32 %2, 32\n  %div = sdiv i32 %sub, %2",
    seeded 3 "store i64 0, ptr %arrayidx, align 8, !tbaa !5\n  call void @fastp_clear_x18" "store i64 1, ptr %arrayidx, align 8, !tbaa !5\n  call void @fastp_clear_x18",
    seeded 3 "call void @factor(ptr noundef %m, ptr noundef %seed)" "call void @factor(ptr noundef %m, ptr noundef null)"].any id = false

def stale := x86.replace "store i64 0, ptr %stamp, align 8, !tbaa !18\n  %tobool = icmp ne ptr %call, null" "%tobool = icmp ne ptr %call, null"
/-- a key that keeps its stamp under a refused curve is refused, and so is the claim for a curve that is usable. -/
#control kept : (stale == x86 || !stillRead x86 stale || refusesOk (Mulx384.writer 2 1 0 none (List.replicate 300 0) stale) (dump 2) 0 || refusesOk (Mulx384.writer 2 1 3 none) (dump 2) 3) = false

def inside (j : ℕ) (a b : String) : Bool := (x86.splitOn a).length < 2 || !stillRead x86 (x86.replace a b) || Prep.Mulx384.check 2 (Mulx384.writer 2 3 0 (some j) (Text.Mulx384.head 2) (x86.replace a b)) [] 0
def call6 := "%tobool7 = icmp ne i32 %call6, 0\n  br i1 %tobool7, label %cond.true"
def status := "%stamp25 = getelementptr inbounds %struct.peer, ptr %to, i32 0, i32 1"
def kept' := "%point1 = getelementptr inbounds %struct.key, ptr %to, i32 0, i32 2"
/-- refused are a value that was never set, an object that was never written, memcpy on a point that overlaps its place, restrict, a write to the curve or to the point,
and a test of the combs of G. -/
#control refused_more : [seeded 0 call6 "%or = or i32 undef, %call6\n  %tobool7 = icmp ne i32 %or, 0\n  br i1 %tobool7, label %cond.true",
    seeded 0 call6 "%f1 = alloca i32, align 4\n  %f2 = load i32, ptr %f1, align 4\n  %or = or i32 %f2, %call6\n  %tobool7 = icmp ne i32 %or, 0\n  br i1 %tobool7, label %cond.true",
    inside (keyTables + 2) "@llvm.memmove.p0.p0.i64" "@llvm.memcpy.p0.p0.i64",
    seeded 0 "@fastp_prepare_key(ptr noundef %storage, ptr noundef %w, ptr noundef %to, ptr noundef %point)" "@fastp_prepare_key(ptr noundef %storage, ptr noundef %w, ptr noalias noundef %to, ptr noalias noundef %point)",
    seeded 3 status ("%f1 = getelementptr i8, ptr %storage, i64 16\n  %f2 = load i64, ptr %f1, align 8\n  %f3 = xor i64 %f2, 1\n  store i64 %f3, ptr %f1, align 8\n  " ++ status),
    seeded 3 status ("%f1 = getelementptr i8, ptr %storage, i64 200000\n  store i64 0, ptr %f1, align 8\n  " ++ status),
    seeded 3 status ("store i8 0, ptr %point, align 1\n  " ++ status),
    seeded 0 kept' ("%f1 = getelementptr i8, ptr %storage, i64 200000\n  %f2 = load i64, ptr %f1, align 8\n  %f3 = icmp ne i64 %f2, 0\n  br i1 %f3, label %f4, label %f5\nf4:\n  ret i32 1\nf5:\n  " ++ kept')].any id = false

/-- a refused peer that keeps its seed, and so under a curve that is refused. -/
#control seed_kept : (let t := "\n".intercalate ((x86.splitOn "\n").filter fun l => !(l.startsWith "  call void @llvm.memset" && l.endsWith "i8 0, i64 32, i1 false)"))
    t == x86 || !stillRead x86 t || Prep.Mulx384.check 2 (Mulx384.writer 2 3 3 none (Text.Mulx384.head 2) t) [] 3 || refusesOk (Mulx384.writer 2 1 3 none (List.replicate 300 0) t) (dump 2) 3) = false

/-- COLD after the first run, or another word PACE, over ifma384. -/
#control paced : [("%and = and i64 %1, -5", "%and = and i64 %1, -1"), ("i32 64, i32 0", "i32 64, i32 0")].map (fun e => !stillRead x86 (x86.replace e.1 e.2) || Prep.Ifma384.check 579 (Ifma384.writer 579 3 3 none (Text.Ifma384.head 579) (x86.replace e.1 e.2)) [] 3) ++
    [Prep.Ifma384.check 579 (Ifma384.writer 579 3 3 none ((Text.Ifma384.head 579).set 119 4)) [] 3] = [false, true, false]

end NistP.Small.Clang
