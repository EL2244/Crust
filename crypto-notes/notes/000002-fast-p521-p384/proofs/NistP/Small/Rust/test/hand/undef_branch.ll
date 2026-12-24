define i64 @f(i64 %a, i64 %b) {
start:
  %p = alloca [8 x i8], align 8
  %x = load i64, ptr %p, align 8
  %c = icmp eq i64 %x, 0
  br i1 %c, label %y, label %n
y:
  ret i64 1
n:
  ret i64 2
}
