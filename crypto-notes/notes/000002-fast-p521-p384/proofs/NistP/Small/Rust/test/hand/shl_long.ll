define i64 @f(i64 %a, i64 %b) {
start:
  %t = trunc i64 %a to i32
  %s = trunc i64 %b to i32
  %m = mul i32 %s, 11
  %u = shl i32 %t, %m
  %y = zext i32 %u to i64
  ret i64 %y
}
