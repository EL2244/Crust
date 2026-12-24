define i64 @f(i64 %a, i64 %b) {
start:
  %t = trunc i64 %a to i33
  %u = sub i33 0, %t
  %v = ashr i33 %u, 1
  %y = zext i33 %v to i64
  ret i64 %y
}
