define i64 @f(i64 %a, i64 %b) {
start:
  %t = trunc i64 %b to i8
  %u = udiv exact i8 %t, 2
  %v = mul i8 %u, 2
  %y = zext i8 %v to i64
  ret i64 %y
}
