@g = weak constant i64 5
define i64 @f(i64 %a, i64 %b) {
start:
  %x = load i64, ptr @g, align 8
  ret i64 %x
}
