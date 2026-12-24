@g = private unnamed_addr constant i64 7
@h = private unnamed_addr constant i64 7
define internal i1 @e(ptr %p, ptr %q) noinline {
  %c = icmp eq ptr %p, %q
  ret i1 %c
}
define i64 @f(i64 %a, i64 %b) {
start:
  %c = call i1 @e(ptr @g, ptr @h)
  %x = zext i1 %c to i64
  ret i64 %x
}
