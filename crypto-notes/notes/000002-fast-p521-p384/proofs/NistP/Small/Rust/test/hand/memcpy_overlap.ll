declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
define i64 @f(i64 %a, i64 %b) {
start:
  %p = alloca [24 x i8], align 8
  store i64 %a, ptr %p, align 8
  %q = getelementptr i8, ptr %p, i64 8
  store i64 %b, ptr %q, align 8
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %q, ptr align 8 %p, i64 16, i1 false)
  %r = getelementptr i8, ptr %p, i64 16
  %x = load i64, ptr %r, align 8
  ret i64 %x
}
