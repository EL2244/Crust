import NistP.Small.Check.LlvmRun
import NistP.Small.Check.Clang
import NistP.Small.Check.Carry
import NistP.Kernel.Written
/-! # Tests of the IR parser: texts with their values, and texts on which a run is stuck -/
namespace NistP.Small.Llvm

def valued : List (String × Nat × Nat × Nat) := [
  ("@g = constant <{ i8, { i8, i32 } }> <{ i8 1, { i8, i32 } { i8 2, i32 5 } }>\ndefine i64 @f(i64 %a, i64 %b) {\nstart:\n  %x = load i8, ptr getelementptr inbounds (i8, ptr @g, i64 5), align 1\n  %y = zext i8 %x to i64\n  ret i64 %y\n}\n", 0, 0, 5),
  ("define void @g(ptr byval({ i64, i8 }) align 8 %p) {\n  store i64 9, ptr %p, align 8\n  ret void\n}\ndefine i64 @f(i64 %a, i64 %b) {\nstart:\n  %p = alloca { i64, i8 }, align 8\n  store i64 %a, ptr %p, align 8\n  call void @g(ptr byval({ i64, i8 }) align 8 %p)\n  %x = load i64, ptr %p, align 8\n  ret i64 %x\n}\n", 4, 0, 4),
  ("@g = constant [2 x i32] [i32 1, i32 -2]\ndefine i64 @f(i64 %a, i64 %b) {\nstart:\n  %x = load i32, ptr getelementptr inbounds ([2 x i32], ptr @g, i64 0, i64 1), align 4\n  %y = sext i32 %x to i64\n  ret i64 %y\n}\n", 0, 0, 18446744073709551614),
  ("define i64 @f(i64 %a, i64 %b) {\nstart:\n  %c = icmp eq i64 %a, 0\n  %x = select i1 %c, i128 -1, i128 0\n  %y = lshr i128 %x, 100\n  %z = trunc i128 %y to i64\n  ret i64 %z\n}\n", 0, 0, 268435455),
  ("define i64 @f(i64 %a, i64 %b) {\nstart:\n  %x = sub i64 %a, %b\n  ret i64 %x\n}\n", 1, 2, 18446744073709551615),
  ("define i64 @f(i64 %a, i64 %b) {\nstart:\n  %x = trunc i64 %a to i8\n  %y = add i8 %x, -1\n  %z = sext i8 %y to i64\n  ret i64 %z\n}\n", 256, 0, 18446744073709551615),
  ("define i64 @f(i64 %a, i64 %b) {\nstart:\n  %x = trunc i64 %a to i32\n  %y = ashr i32 %x, 4\n  %z = zext i32 %y to i64\n  ret i64 %z\n}\n", 2147483648, 0, 4160749568),
  ("define i64 @f(i64 %a, i64 %b) {\nstart:\n  %x = icmp slt i64 %a, %b\n  %z = zext i1 %x to i64\n  ret i64 %z\n}\n", 18446744073709551615, 0, 1),
  ("define i64 @f(i64 %a, i64 %b) {\nstart:\n  %x = icmp uge i64 %a, %b\n  %z = select i1 %x, i64 0, i64 1\n  ret i64 %z\n}\n", 1, 2, 1),
  ("define i64 @f(i64 %a, i64 %b) {\nstart:\n  %x = icmp sle i64 %a, %b\n  %z = sext i1 %x to i64\n  ret i64 %z\n}\n", 2, 2, 18446744073709551615),
  ("define i64 @f(i64 %a, i64 %b) {\nstart:\n  %x = zext i64 %a to i128\n  %y = mul i128 %x, %x\n  %z = lshr i128 %y, 64\n  %w = trunc i128 %z to i64\n  ret i64 %w\n}\n", 18446744073709551615, 0, 18446744073709551614),
  ("define i64 @f(i64 %a, i64 %b) {\nstart:\n  %x = sdiv i64 %a, %b\n  %y = srem i64 %a, %b\n  %z = add i64 %x, %y\n  ret i64 %z\n}\n", 18446744073709551609, 2, 18446744073709551612),
  ("define i64 @f(i64 %a, i64 %b) {\nstart:\n  br label %l\nl:\n  %x = phi i64 [ %a, %start ], [ %y, %l ]\n  %y = phi i64 [ %b, %start ], [ %x, %l ]\n  %i = phi i64 [ 0, %start ], [ %j, %l ]\n  %j = add i64 %i, 1\n  %c = icmp ult i64 %j, 4\n  br i1 %c, label %l, label %e\ne:\n  ret i64 %x\n}\n", 5, 9, 9),
  ("define i64 @f(i64 %a, i64 %b) {\nstart:\n  switch i64 %a, label %d [\n  i64 1, label %x\n  i64 -1, label %y\n  ]\nx:\n  ret i64 10\ny:\n  ret i64 11\nd:\n  ret i64 12\n}\n", 18446744073709551615, 0, 11),
  ("define i64 @f(i64 %a, i64 %b) {\nstart:\n  %p = alloca [16 x i8], align 8\n  store i64 %a, ptr %p, align 8\n  %q = getelementptr inbounds i8, ptr %p, i64 2\n  store i16 -1, ptr %q, align 2\n  %x = load i64, ptr %p, align 8\n  ret i64 %x\n}\n", 0, 0, 4294901760),
  ("define i64 @f(i64 %a, i64 %b) {\nstart:\n  %p = alloca [9 x i8], align 1\n  %q = getelementptr inbounds i8, ptr %p, i64 1\n  store i64 %a, ptr %q, align 1\n  %r = getelementptr inbounds i8, ptr %q, i64 4\n  %x = load i32, ptr %r, align 1\n  %y = zext i32 %x to i64\n  ret i64 %y\n}\n", 1234605616436508552, 0, 287454020),
  ("%s = type { i8, i32, [2 x i64], i8 }\ndefine i64 @f(i64 %a, i64 %b) {\nstart:\n  %p = getelementptr %s, ptr null, i64 1, i32 2, i64 1\n  %x = ptrtoint ptr %p to i64\n  ret i64 %x\n}\n", 0, 0, 48),
  ("define i64 @f(i64 %a, i64 %b) {\nstart:\n  %p = getelementptr <{ i8, i64 }>, ptr null, i64 1, i32 1\n  %x = ptrtoint ptr %p to i64\n  ret i64 %x\n}\n", 0, 0, 10),
  ("define i64 @f(i64 %a, i64 %b) {\nstart:\n  %p = getelementptr { i8, i128 }, ptr null, i64 1\n  %x = ptrtoint ptr %p to i64\n  ret i64 %x\n}\n", 0, 0, 32),
  ("define i64 @f(i64 %a, i64 %b) {\nstart:\n  %p = alloca [16 x i8], align 8\n  %q = getelementptr i8, ptr %p, i64 16\n  %s = alloca [8 x i8], align 8\n  store ptr %q, ptr %s, align 8\n  %r = load ptr, ptr %s, align 8\n  %t = getelementptr i64, ptr %r, i64 -1\n  store i64 %a, ptr %t, align 8\n  %u = getelementptr i8, ptr %p, i64 8\n  %x = load i64, ptr %u, align 8\n  ret i64 %x\n}\n", 7, 0, 7),
  ("@g = private constant <{ ptr, [8 x i8] }> <{ ptr @g, [8 x i8] c\"\\\\\\22;\\00\\00\\00\\00\\01\" }>, align 8\ndefine i64 @f(i64 %a, i64 %b) {\nstart:\n  %x = load i64, ptr getelementptr inbounds (i8, ptr @g, i64 8), align 8\n  ret i64 %x\n}\n", 0, 0, 72057594041803356),
  ("@g = constant [2 x i8] c\"ab\"\n@e = constant ptr getelementptr (i8, ptr @g, i64 2)\n@h = constant ptr getelementptr (i8, ptr @g, i64 1)\ndefine i64 @f(i64 %a, i64 %b) {\nstart:\n  %p = load ptr, ptr @h, align 8\n  %x = load i8, ptr %p, align 1\n  %y = zext i8 %x to i64\n  ret i64 %y\n}\n", 0, 0, 98),
  ("define { ptr, i64, i8 } @g(i64 %a) {\n  %1 = insertvalue { ptr, i64, i8 } { ptr null, i64 poison, i8 3 }, i64 %a, 1\n  ret { ptr, i64, i8 } %1\n}\ndefine i64 @f(i64 %a, i64 %b) {\nstart:\n  %v = call { ptr, i64, i8 } @g(i64 %a)\n  %x = extractvalue { ptr, i64, i8 } %v, 1\n  %y = extractvalue { ptr, i64, i8 } %v, 2\n  %z = zext i8 %y to i64\n  %w = add i64 %x, %z\n  ret i64 %w\n}\n", 4, 0, 7),
  ("@t = constant [2 x ptr] [ptr @u, ptr @v]\ndefine i64 @u(i64 %a) {\n  ret i64 1\n}\ndefine i64 @v(i64 %a) {\n  ret i64 %a\n}\ndefine i64 @f(i64 %a, i64 %b) {\nstart:\n  %p = getelementptr ptr, ptr @t, i64 %a\n  %g = load ptr, ptr %p, align 8\n  %x = call i64 %g(i64 %b)\n  ret i64 %x\n}\n", 1, 9, 9),
  ("define i64 @f(i64 %a, i64 %0) {\n  br label %2\n2:\n  %3 = phi i64 [ %0, %1 ]\n  ret i64 %3\n}\n", 1, 5, 5),
  ("define i64 @f(i64 %a, i64 %b) {\nstart:\n  %p = alloca [24 x i8], align 8\n  call void @llvm.memset.p0.i64(ptr align 8 %p, i8 1, i64 24, i1 false)\n  %q = getelementptr i8, ptr %p, i64 8\n  store i64 %a, ptr %p, align 8\n  call void @llvm.memmove.p0.p0.i64(ptr align 8 %q, ptr align 8 %p, i64 16, i1 false)\n  %r = getelementptr i8, ptr %p, i64 16\n  %x = load i64, ptr %r, align 8\n  ret i64 %x\n}\n", 5, 0, 72340172838076673),
  ("define i64 @f(i64 %a, i64 %b) {\nstart:\n  %v = call { i8, i64 } @llvm.x86.addcarry.64(i8 2, i64 %a, i64 %b)\n  %c = extractvalue { i8, i64 } %v, 0\n  %x = extractvalue { i8, i64 } %v, 1\n  %d = zext i8 %c to i64\n  %y = add i64 %x, %d\n  ret i64 %y\n}\n", 18446744073709551615, 5, 6),
  ("define i64 @f(i64 %a, i64 %b) {\nstart:\n  %v = call { i8, i64 } @llvm.x86.subborrow.64(i8 1, i64 %a, i64 %b)\n  %c = extractvalue { i8, i64 } %v, 0\n  %d = zext i8 %c to i64\n  ret i64 %d\n}\n", 5, 5, 1),
  ("define i64 @f(i64 %a, i64 %b) {\nstart:\n  %x = call i64 asm \"/* ${0} */\", \"=&r,0\"(i64 %a)\n  ret i64 %x\n}\n", 5, 0, 5),
  ("define i64 @f(i64 %a, i64 %b) {\nstart:\n  %p = alloca [16 x i8], align 16\n  %x = zext i64 %a to i128\n  %y = shl i128 %x, 64\n  store i128 %y, ptr %p, align 16\n  %q = getelementptr i64, ptr %p, i64 1\n  %z = load i64, ptr %q, align 8\n  ret i64 %z\n}\n", 5, 0, 5),
  ("@g = constant [1 x i8] c\"a\"\n@h = constant [1 x i8] c\"b\"\ndefine i64 @f(i64 %a, i64 %b) {\nstart:\n  %c = icmp eq i64 %a, 0\n  %p = select i1 %c, ptr @g, ptr @h\n  %x = load i8, ptr %p, align 1\n  %y = zext i8 %x to i64\n  ret i64 %y\n}\n", 1, 0, 98)]

def halted : List String := [
  "declare void @s()\ndefine i64 @f(i64 %a, i64 %b) {\nstart:\n  call void asm \"/* ${0} */\", \"s\"(ptr @s)\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  call void asm \"/* ${0} $(*$|*$)/ nop /$(*$|*$) */\", \"r,~{memory}\"(i64 %a)\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  %p = alloca [8 x i8], align 8\n  %q = getelementptr i8, ptr %p, i64 8\n  %x = load i64, ptr %q, align 8\n  ret i64 %x\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  %p = alloca [3 x i8], align 1\n  %x = load i32, ptr %p, align 1\n  ret i64 0\n}\n",
  "define ptr @g() {\n  %p = alloca [8 x i8], align 8\n  ret ptr %p\n}\ndefine i64 @f(i64 %a, i64 %b) {\nstart:\n  %p = call ptr @g()\n  %x = load i64, ptr %p, align 8\n  ret i64 %x\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  %x = load i64, ptr null, align 8\n  ret i64 %x\n}\n",
  "@g = constant [8 x i8] zeroinitializer, align 8\ndefine i64 @f(i64 %a, i64 %b) {\nstart:\n  store i8 1, ptr @g, align 1\n  ret i64 0\n}\n",
  "@g = global i64 0\ndefine i64 @f(i64 %a, i64 %b) {\nstart:\n  %x = load i64, ptr @g, align 8\n  ret i64 %x\n}\n",
  "@g = external constant i64\ndefine i64 @f(i64 %a, i64 %b) {\nstart:\n  %x = load i64, ptr @g, align 8\n  ret i64 %x\n}\n",
  "@g = constant [2 x i8] c\"a\"\ndefine i64 @f(i64 %a, i64 %b) {\nstart:\n  %x = load i8, ptr @g, align 1\n  ret i64 0\n}\n",
  "@g = constant { double, i64 } { double 1.0, i64 1 }\ndefine i64 @f(i64 %a, i64 %b) {\nstart:\n  %x = load i64, ptr @g, align 8\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  %v = call { i64, i1 } @llvm.uadd.with.overflow.i64(i64 %a, i64 -1)\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  %v = call { i64, i1 } @llvm.usub.with.overflow.i64(i64 %a, i64 %b)\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  %x = udiv i64 %a, 0\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  %x = shl i64 %a, 64\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  call void @llvm.assume(i1 false)\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  unreachable\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  call void @llvm.trap()\n  ret i64 0\n}\n",
  "declare void @g()\ndefine i64 @f(i64 %a, i64 %b) {\nstart:\n  call void @g()\n  ret i64 0\n}\n",
  "define void @g(ptr %p) {\n  ret void\n}\ndefine i64 @f(i64 %a, i64 %b) {\nstart:\n  %p = alloca [8 x i8], align 8\n  call void @g(ptr byval(i64) %p)\n  ret i64 0\n}\n",
  "define void @g(ptr inalloca(i64) %p) {\n  ret void\n}\ndefine i64 @f(i64 %a, i64 %b) {\nstart:\n  %p = alloca [8 x i8], align 8\n  call void @g(ptr inalloca(i64) %p)\n  ret i64 0\n}\n",
  "@g = constant [2 x double] zeroinitializer\ndefine i64 @f(i64 %a, i64 %b) {\nstart:\n  %p = ptrtoint ptr getelementptr ([2 x double], ptr @g, i64 0, i64 1) to i64\n  ret i64 0\n}\n",
  "define void @g(ptr byval(i64) %p) {\n  ret void\n}\ndefine i64 @f(i64 %a, i64 %b) {\nstart:\n  %p = alloca [8 x i8], align 8\n  call void @g(ptr %p)\n  ret i64 0\n}\n",
  "define weak void @g() {\n  ret void\n}\ndefine i64 @f(i64 %a, i64 %b) {\nstart:\n  call void @g()\n  ret i64 0\n}\n",
  "define void @g() prologue i8 0 {\n  ret void\n}\ndefine i64 @f(i64 %a, i64 %b) {\nstart:\n  call void @g()\n  ret i64 0\n}\n",
  "define i64 @g(i64 %a) {\n  ret i64 0\n}\ndefine i64 @f(i64 %a, i64 %b) {\nstart:\n  %x = call i64 @g(i32 1)\n  ret i64 0\n}\n",
  "define i64 @g(i64 %a, ...) {\n  ret i64 0\n}\ndefine i64 @f(i64 %a, i64 %b) {\nstart:\n  %x = call i64 (i64, ...) @g(i64 1)\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  %p = alloca [8 x i8], align 8\n  %x = load atomic i64, ptr %p seq_cst, align 8\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  %p = alloca [8 x i8], align 8\n  store atomic i64 0, ptr %p seq_cst, align 8\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  %p = alloca [8 x i8], align 8\n  %x = atomicrmw add ptr %p, i64 1 seq_cst\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  fence seq_cst\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  %p = alloca i64, i64 %b, align 8\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  %p = alloca { double, i64 }, align 8\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  %p = alloca <2 x i64>, align 16\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  %p = getelementptr { float, i64 }, ptr null, i64 1\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  %p = getelementptr i256, ptr null, i64 1\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  %i = trunc i64 %a to i32\n  %p = getelementptr i8, ptr null, i32 %i\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  %p = getelementptr i8, ptr null, i32 -1\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  %p = alloca [8 x i8], align 8\n  %x = load i24, ptr %p, align 4\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  %p = alloca [8 x i8], align 8\n  %x = load i1, ptr %p, align 1\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  %p = alloca [8 x i8], align 8\n  %x = load double, ptr %p, align 8\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  %x = bitcast i64 %a to double\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  %x = add <2 x i64> zeroinitializer, zeroinitializer\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  %x = icmp eq <2 x i64> zeroinitializer, zeroinitializer\n  ret i64 0\n}\n",
  "@g = constant i8 0\ndefine i64 @f(i64 %a, i64 %b) {\nstart:\n  %x = add i64 ptrtoint (ptr @g to i64), 1\n  ret i64 0\n}\n",
  "@g = constant i8 0\ndefine i64 @f(i64 %a, i64 %b) {\nstart:\n  %x = load i8, ptr inttoptr (i64 ptrtoint (ptr @g to i64) to ptr), align 1\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  %x = call i64 @llvm.ctpop.i64(i64 %a)\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  %x = call i64 @llvm.cttz.i64(i64 0, i1 false)\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  call void asm sideeffect \"nop\", \"\"()\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  call void asm \"/* $0 */ nop /* */\", \"r\"(i64 %a)\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  %x = call i64 asm \"/* ${0} */\", \"=r,r\"(i64 %a)\n  ret i64 0\n}\n",
  "@t = constant ptr @u\ndefine i64 @u(i64 %a) {\n  ret i64 1\n}\ndefine i64 @f(i64 %a, i64 %b) {\nstart:\n  %g = inttoptr i64 %a to ptr\n  %x = call i64 %g(i64 %b)\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  %x = extractvalue { { i64, i64 }, i64 } zeroinitializer, 0, 1\n  ret i64 0\n}\n",
  "define i64 @g() {\n  ret i64 1\n}\ndefine i64 @f(i64 %a, i64 %b) {\nstart:\n  %x = invoke i64 @g() to label %y unwind label %y\ny:\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  %p = alloca [9 x i8], align 8\n  %q = getelementptr i8, ptr %p, i64 1\n  call void @llvm.memmove.p0.p0.i64(ptr %q, ptr %p, i64 8, i1 false)\n  ret i64 0\n}\n",
  "define i64 @f(i64 %a, i64 %b) {\nstart:\n  %p = alloca [8 x i8], align 8\n  %x = load i64, ptr addrspace(1) %p, align 8\n  ret i64 0\n}\n"]

/-- forms that are read, and forms that are not. -/
#control forms : (valued.all (fun t => tried t.1 t.2.1 t.2.2.1 == some t.2.2.2) && halted.all (tried · 1 2 == none)) = true

/-- what objects are born with, undef, and layouts that are refused. -/
#control junk : (tried "define i64 @f(i64 %a, i64 %b) {\n  %p = alloca [8 x i8], align 8\n  %x = load i64, ptr %p, align 8\n  %y = zext i8 undef to i64\n  %z = sub i64 %x, %y\n  ret i64 %z\n}\n" 0 0 165 true == some 0xa5a5a5a5a5a5a500 &&
    ["E-i64:64-i128:128", "e-i64:32-i128:128", "e-i64:64", "e-p:32:32-i64:64-i128:128"].all fun l => (read s!"target datalayout = \"{l}\"\n" 0 fun _ _ => none).1.funcs.isEmpty) = true

/-- signed overflow and long shifts are refused. -/
#control strictly : ["add nsw i32 2147483647, 1", "mul nuw nsw i32 65536, 65536", "shl i32 1, 32", "lshr i32 1, 33"].all (fun x =>
    let t := "define i64 @f(i64 %a, i64 %b) {\n  %x = " ++ x ++ "\n  ret i64 0\n}\n"; tried t 0 0 == none && tried t 0 0 0 true == none) = true

/-- a broken promise calls the function outside, and goes on if that returns; nuw does so only if the text is loud, as carried marks it. -/
#control undefined : (let go (t : String) := outcome (read (layout ++ t) 0 fun _ _ => none) "@f" [255, 1] 256 fun _ _ m => some (.int 0, m)
    let f (x : String) := "define i64 @f(i64 %a, i64 %b) {\n  %x = " ++ x ++ "\n  ret i64 7\n}\n"
    go (f "trunc nuw i64 %a to i1") == some 7 && go (f "sub nuw i64 %b, %a") == none && go (carried (f "sub nuw i64 %b, %a")) == some 7 && tried (carried (f "sub nuw i64 %b, %a")) 255 1 == none) = true

/-- clang's empty assembly has one operand. -/
#control opaque' : ((Clang.views "" "@opaque" "\"\"\"=r,0\"").isSome && (Clang.views "" "@opaque" "\"\"\"=r,0,r\"").isNone) = true

end NistP.Small.Llvm
