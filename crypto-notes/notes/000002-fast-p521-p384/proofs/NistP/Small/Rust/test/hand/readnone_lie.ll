define internal i64 @g(ptr %p) noinline memory(none) nounwind willreturn {
  %x = load volatile i64, ptr %p, align 8
  ret i64 %x
}
define i64 @f(i64 %a, i64 %b) {
start:
  %p = alloca [8 x i8], align 8
  store i64 %a, ptr %p, align 8
 %u = call i64 @g(ptr %p)
  store i64 %b, ptr %p, align 8
 %x = call i64 @g(ptr %p)
  ret i64 %x
}
