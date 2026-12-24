define i64 @f(i64 %a, i64 %b) {
start:
  %t = zext i64 %a to i96
  %u = sub i96 0, %t
  %v = lshr i96 %u, 64
  %y = trunc i96 %v to i64
  ret i64 %y
}
