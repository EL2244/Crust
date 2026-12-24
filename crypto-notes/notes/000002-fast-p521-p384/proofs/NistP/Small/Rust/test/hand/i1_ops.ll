define i64 @f(i64 %a, i64 %b) {
start:
  %c = trunc i64 %a to i1
  %d = trunc i64 %b to i1
  %e = add i1 %c, %d
  %f = icmp slt i1 %c, %e
  %g = sub i1 %e, %c
 %h = zext i1 %g to i64
 %i = zext i1 %f to i64
 %j = shl i64 %i, 1
 %k = or i64 %h, %j
  ret i64 %k
}
