define internal fastcc i64 @g(i64 %a) noinline {
  ret i64 %a
}
define i64 @f(i64 %a, i64 %b) {
start:
  %x = call i64 @g(i64 %b)
  ret i64 %x
}
