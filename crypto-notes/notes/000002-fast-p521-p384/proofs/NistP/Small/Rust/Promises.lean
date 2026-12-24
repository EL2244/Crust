import NistP.Small.Check.LlvmRun
import NistP.Small.Check.Walk
import NistP.Kernel.Written
/-! # Tests of the IR parser: promises that are kept and broken (promises.txt, by test/control.py) -/
namespace NistP.Small.Llvm
open NistP.Edge

/-- f(a, 3) shows nothing of word 15 of W, of which junk consists. -/
def unseen (text : String) (a : Nat) : Bool :=
  let R := read (text ++ "!loud = !{}\n") 0 (fun _ _ => none) false 257
  let inner := seqs [.store 8 W (k R.2.1), .store 8 (cell (k 1)) (k (8 * (32 + room))), .store 8 (cell (k 2)) (k 0), .store 8 (cell (k 15)) (.load 8 (.get 2)), b64 .div (flat "@f" [k a, k 3]) (k 3)]
  let P : Program := ⟨("go", ⟨2, 4, .scope 2 (k (8 * (288 + room))) 8 (.scope 3 (k 2048) 1 (calls "in" [.get 2, .get 3, .get 0]))⟩) :: ("in", ⟨3, 3, inner⟩) :: R.1.funcs, R.1.data⟩
  Step.accepts P [Step.alike P "none" false "go" 8 8 8 []]
/-- A value, which LLVM's interpreter gives; stuck; stuck if aliases are read; junk is seen; or nothing is said. -/
def meets (text : String) (a : Nat) (how : String) : Bool :=
  let r (junk : Nat) (aliases : Bool) (more := "") := outcome (read (text ++ more) 0 (fun _ _ => none) false junk aliases) "@f" [a, 3] 256
  let all := [r 0 false, r 165 false, r 0 false "!loud = !{}\n"]
  if how.isNat then all.all (· == how.toNat?) else if how == "stuck" then (r 0 true :: all).all (·.isNone) else if how == "aliases" then (r 0 true).isNone else how != "junk" || !unseen text a
def promised : List (List String × String) := ((include_str "promises.txt").splitOn "=== ").tail.map fun x =>
  let l := x.splitOn "\n"; ((l.headD "").splitOn " ", "\n".intercalate l.tail)

/-- f(0, 3) keeps the promise, and f(1, 3) breaks it. -/
#control promises : (promised.length > 500 && promised.all fun x => match x.1 with | [_, p, q] => meets x.2 0 p && meets x.2 1 q | _ => false) = true

/-- %s is secret, and %i one bit of it; %m and %n are objects of 16 bytes. -/
def around (body : String) : String := (layout ++ "@t = constant [2 x ptr] [ptr @g, ptr @h], align 8\ndefine void @g() {\n  ret void\n}\ndefine void @h() {\n  ret void\n}\n" ++
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  %u = alloca [8 x i8], align 8\n  %m = alloca [16 x i8], align 8\n  %n = alloca [16 x i8], align 8\n  %s = load i64, ptr %u, align 8\n  %i = and i64 %s, 1\n" ++
  "  %c = trunc i64 %s to i1\n  " ++ body.replace "; " "\n  " ++ "\n  ret i64 0\n}\n")
def observed (body : String) : Bool := !unseen (around body) 0
def ends (body : String) : Bool := outcome (read (around body) 0 (fun _ _ => none) false 165) "@f" [0, 3] 256 == some 0
def leaks : List String := ["br i1 %c, label %x, label %x; x:", "switch i64 %i, label %x [; i64 0, label %x; ]; x:", "%x = select i1 %c, i64 %a, i64 %b", "%x = select i1 %c, ptr %m, ptr %n",
  "%p = getelementptr i64, ptr %m, i64 %i; %x = load i64, ptr %p, align 8", "%p = getelementptr i8, ptr %m, i64 %i; %x = load i8, ptr %p, align 1", "%p = getelementptr i64, ptr %m, i64 %i; store i64 1, ptr %p, align 8",
  "%p = getelementptr i8, ptr %m, i64 %i; store i8 1, ptr %p, align 1", "%p = getelementptr i8, ptr %m, i64 %i; store i32 1, ptr %p, align 1", "call void @llvm.memcpy.p0.p0.i64(ptr %m, ptr %n, i64 %i, i1 false)",
  "%p = getelementptr i8, ptr %n, i64 %i; call void @llvm.memcpy.p0.p0.i64(ptr %m, ptr %p, i64 8, i1 false)", "%p = getelementptr i8, ptr %m, i64 %i; call void @llvm.memmove.p0.p0.i64(ptr %p, ptr %n, i64 8, i1 false)",
  "call void @llvm.memset.p0.i64(ptr %m, i8 0, i64 %i, i1 false)", "%p = getelementptr i8, ptr %m, i64 %i; call void @llvm.prefetch.p0(ptr %p, i32 0, i32 3, i32 1)",
  "%p = getelementptr ptr, ptr @t, i64 %i; %q = load ptr, ptr %p, align 8; call void %q()", "%x = udiv i64 %s, 3", "%x = urem i64 %s, 3", "%x = sdiv i64 %s, 3", "%x = srem i64 %s, 3", "%y = or i64 %s, 1; %x = udiv i64 %b, %y",
  "%x = shl i64 %b, %i", "%x = lshr i64 %b, %i", "%x = ashr i64 %b, %i", "%y = zext i64 %i to i128; %x = shl i128 1, %y", "%x = icmp eq i64 %s, 0", "%x = icmp ult i64 %s, %b", "%x = icmp sgt i64 %b, %s",
  "%y = or i64 %s, 8; %x = call i64 @llvm.cttz.i64(i64 %y, i1 false)", "%x = call i64 @llvm.umin.i64(i64 %s, i64 %b)", "%x = call i64 @llvm.umax.i64(i64 %b, i64 %s)", "%x = call i64 @llvm.usub.sat.i64(i64 %s, i64 %b)",
  "call void @llvm.assume(i1 %c)", "store i64 %s, ptr %m, align 8; call void @llvm.memcpy.p0.p0.i64(ptr %n, ptr %m, i64 8, i1 false); %y = load i64, ptr %n, align 8; %x = udiv i64 %y, 3",
  "%y = insertvalue { i64, i64 } zeroinitializer, i64 %s, 1; %z = extractvalue { i64, i64 } %y, 1; %x = udiv i64 %z, 3", "%y = call i64 asm \"/* $" ++ "{0} */\", \"=&r,0\"(i64 %s); %x = udiv i64 %y, 3"]
def quiet : List String := ["%x = add i64 %s, %b", "%x = sub i64 %b, %s", "%x = mul i64 %s, %s", "%x = xor i64 %s, -1", "%x = or i64 %s, %b", "%x = shl i64 %s, 3", "%x = lshr i64 %s, %b", "%x = ashr i64 %s, 63",
  "%x = sext i1 %c to i64", "%y = zext i64 %s to i128; %x = mul i128 %y, %y", "store i64 %s, ptr %m, align 8; call void @llvm.memcpy.p0.p0.i64(ptr %n, ptr %m, i64 16, i1 false)", "%x = udiv i64 %b, 3", "call void @g()"]
/-- what depends on a secret is shown where time may depend on it, and not elsewhere. -/
#control observer : (leaks.all (fun x => observed x && ends x) && !quiet.any observed) = true

end NistP.Small.Llvm
