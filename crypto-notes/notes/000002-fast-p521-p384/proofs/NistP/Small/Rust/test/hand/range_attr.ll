define internal nonnull ptr @g(i64 %a) noinline {
  %z = sub i64 %a, 1
 %p = inttoptr i64 %z to ptr
  ret ptr %p
}
define i64 @f(i64 %a, i64 %b) {
start:
  %p = call ptr @g(i64 %a)
  %c = icmp eq ptr %p, null
  %y = zext i1 %c to i64
  ret i64 %y
}
