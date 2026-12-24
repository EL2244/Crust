define i64 @f(i64 %a, i64 %b) {
start:
  %p = alloca [3 x i8], align 1
  %q = alloca [3 x i8], align 1
  store volatile i8 0, ptr %p, align 1
  store volatile i8 0, ptr %q, align 1
  %i = ptrtoint ptr %p to i64
  %j = ptrtoint ptr %q to i64
  %o = or i64 %i, %j
  %m = and i64 %o, 4095
  %c = icmp eq i64 %m, 0
  %y = zext i1 %c to i64
  ret i64 %y
}
