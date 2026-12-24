define i64 @f(i64 %a, i64 %b) {
start:
  %x = add nuw i64 %a, -1
  %c = icmp ult i64 %x, %a
  %y = zext i1 %c to i64
  ret i64 %y
}
