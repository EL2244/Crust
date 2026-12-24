define internal ptr @g(i64 %a) {
  %p = alloca [8 x i8], align 8
  store i64 %a, ptr %p, align 8
  ret ptr %p
}
define internal i64 @h(ptr %p, i64 %b) {
  %q = alloca [8 x i8], align 8
  store volatile i64 %b, ptr %q, align 8
  %x = load i64, ptr %p, align 8
  ret i64 %x
}
define i64 @f(i64 %a, i64 %b) {
start:
  %p = call ptr @g(i64 %a)
  %x = call i64 @h(ptr %p, i64 %b)
  ret i64 %x
}
