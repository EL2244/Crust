@g = constant i64 5
@h = constant i64 6
define i64 @f(i64 %a, i64 %b) {
start:
  %s = alloca [8 x i8], align 8
  %p = getelementptr inbounds i8, ptr @g, i64 4294967296
  store ptr %p, ptr %s, align 8
  %q = load ptr, ptr %s, align 8
  %x = load i64, ptr %q, align 8
  ret i64 %x
}
