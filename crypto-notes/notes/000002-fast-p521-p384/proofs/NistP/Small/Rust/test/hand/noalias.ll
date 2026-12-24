define internal i64 @g(ptr noalias %p, ptr noalias %q) noinline {
  store i64 1, ptr %p, align 8
  store i64 2, ptr %q, align 8
  %x = load i64, ptr %p, align 8
  ret i64 %x
}
define i64 @f(i64 %a, i64 %b) {
start:
  %p = alloca [8 x i8], align 8
  %x = call i64 @g(ptr %p, ptr %p)
  ret i64 %x
}
