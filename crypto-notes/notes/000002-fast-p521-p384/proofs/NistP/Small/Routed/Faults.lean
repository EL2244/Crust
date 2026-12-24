import NistP.Small.Clang.ReadFaults
import NistP.Small.Clang.WatchFaults
import NistP.Small.Rust.AnyWatch
import NistP.Small.Whole.Mulx384
import NistP.Small.Whole.Sve384
import NistP.Small.Rust.TunedMulx384
/-! # Controls of the watcher on curves with routines -/
namespace NistP.Small.Watch
open NistP.Edge NistP.Small.Text NistP.Small.Rust

def routedMulx := inC "mulx384" (fun _ => Text.Mulx384.Tuned.dump 65538) []
def by' (a n : ℕ) (t : String) (mode := Mode.kept) : Program := c C384.heads Text.Mulx384.Tuned.head (texted 0 t) routedMulx 65538 a n mode
def refused (a n : ℕ) (t : String) (mode := Mode.kept) : Bool := t != Clang.x86 && Clang.stillRead Clang.x86 t && 9 ≤ (by' a n t mode).funcs.length && !passes routedMulx 65538 a n mode (by' a n t mode)
def before' (at' lines : String) : String := put Clang.x86 at' lines
def key := "  %call6 = call i32 @run(ptr noundef %call, i32 noundef 18"
def checked := "  %call16 = call i32 @run_if("

/-- the texts pass; the program without the routine, a byte of d in the work area or a test of it on the way to the routine, d given to POINT_CHECK, a test of the seed before it, and a refusal by it that does not clear are refused. -/
#control by_routines : ([(0, 0), (1, 0), (2, 64)].all (fun x => passes routedMulx 65538 x.1 x.2 .kept (by' x.1 x.2 Clang.x86)) &&
    refused 0 0 (Clang.x86.replace key "  %call6 = call i32 @run(ptr noundef %call, i32 noundef 0") && refused 0 0 (before' key (store "%d")) && refused 0 0 (before' key (test "%d")) &&
    refused 1 0 (before' checked "  %f1 = getelementptr i8, ptr %cond, i64 2000\n  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %f1, ptr align 1 %d, i64 8, i1 false)") &&
    refused 1 0 (before' checked (test "%seed")) && refused 1 0 (without Clang.x86 "fastp_ecdh" "  call void @clear(") && refused 0 0 (before' "  call void @drain()\n  %call = call ptr @usable_by(" (read "%d" 0)) .unfit) = true

def n3 := inC "sve384" (fun _ => Text.Sve384.Tuned.dump 67588) []
def loading (words : ℕ) (t := Clang.a64) : Bool := passes n3 67588 0 0 .kept (c C384.heads Text.Sve384.Tuned.head (texted words t) n3 67588 0 0 .kept)
/-- the text that BASE loads has to have its words, and d does not stand in its place. -/
#control text : (loading (Text.Sve384.Tuned.dump 67588).ahead && !loading ((Text.Sve384.Tuned.dump 67588).ahead - 1) &&
    let t := Clang.a64.replace "ptr noundef %call5, ptr noundef %d, ptr noundef null, ptr noundef %point" "ptr noundef %d, ptr noundef %d, ptr noundef null, ptr noundef %point"; t != Clang.a64 && Clang.stillRead Clang.a64 t && !loading (Text.Sve384.Tuned.dump 67588).ahead t) = true

def gated (t : String) : Bool := Step.accepts (anyC C384.heads (Text.Mulx384.Tuned.head 65538) (texted 0 t) routedMulx 65538 3 0 0 .kept) (anyLook routedMulx 65538 0 0 .kept (anyC C384.heads (Text.Mulx384.Tuned.head 65538) (texted 0 t) routedMulx 65538 3 0 0 .kept))
/-- A test of d under a bit of cpu -/
def under (bit : ℕ) := before' key s!"  %f0 = getelementptr i8, ptr %call1, i64 872\n  %f1 = load i64, ptr %f0, align 8\n  %f2 = lshr i64 %f1, {bit}\n  %f3 = load i8, ptr %d, align 1\n  %f4 = zext i8 %f3 to i64\n  %f5 = and i64 %f2, %f4\n  %f6 = icmp eq i64 %f5, 1"
#control any_cpu : (gated Clang.x86 && Clang.stillRead Clang.x86 (under 7) && !gated (under 7)) = true

/-- after the run that clears, prepare_peer may not read an element or make a run, nor test T3 after a piece; CHOICE is not to be changed. -/
#control peer : (caught 7 0 (put Clang.x86 "  %w23 = getelementptr inbounds %struct.memory, ptr %call8" "  %f1 = call i32 @run(ptr %call, i32 13, ptr %call8, ptr null, ptr null, ptr null, ptr null)") &&
    refused 0 0 (before' key "  %f1 = getelementptr i8, ptr %call1, i64 1352\n  store i8 1, ptr %f1, align 1") && caught 7 0 (put Clang.x86 "  %w23 = getelementptr inbounds %struct.memory, ptr %call8" (read "%call8" 8000)) .derived &&
    caught 7 0 (Clang.x86.replace "  call void @fastp_flush(ptr noundef %70)\n  br label %for.cond101" "  call void @fastp_flush(ptr noundef %70)\n  %f0 = getelementptr inbounds %struct.program, ptr %70, i32 0, i32 2\n  %f1 = load ptr, ptr %f0, align 8\n  %f2 = getelementptr inbounds i64, ptr %f1, i64 200\n  %f3 = load i64, ptr %f2, align 8\n  %f4 = icmp eq i64 %f3, 0\n  br i1 %f4, label %for.cond101, label %for.cond101") .derived) = true

def crated (a n : ℕ) (x y : String) : Bool :=
  let (b, t) := (Rust.Mulx384.tuned 65538, (Rust.Mulx384.tuned 65538).lowered)
  passes b 69634 a n .kept (rust b 69634 a n .kept (t.replace x y)) && b.passes 69634 a n (b.text 69634 a n (t.replace x y))
/-- the crate passes over the curve that new makes for this cpu, and not over the one without routines. -/
#control crate_by : ([(0, 0), (1, 0), (2, 64)].all (fun x => crated x.1 x.2 "§" "§") &&
    !passes (Rust.Mulx384.tuned 65538) 69634 0 0 .kept (rust (Rust.Mulx384.tuned 65538) 69634 0 0 .kept (head := Rust.Mulx384.head 4098))) = true

end NistP.Small.Watch
