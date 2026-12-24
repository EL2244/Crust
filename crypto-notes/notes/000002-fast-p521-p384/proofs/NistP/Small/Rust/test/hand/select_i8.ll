define i64 @f(i64 %a, i64 %b) {
start:
  %c = icmp eq i64 %a, 1
  %s = select i1 %c, i1 true, i1 false
 %t = select i1 %s, i8 1, i8 0
  %u = sub i8 0, %t
 %y = sext i8 %u to i64
  ret i64 %y
}
