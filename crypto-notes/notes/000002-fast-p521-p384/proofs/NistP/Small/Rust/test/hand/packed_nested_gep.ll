@g = constant <{ i8, { i64, i64 } }> <{ i8 1, { i64, i64 } { i64 2, i64 3 } }>
define i64 @f(i64 %a, i64 %b) {
start:
  %p = getelementptr <{ i8, { i64, i64 } }>, ptr @g, i64 0, i32 1
  %q = getelementptr { i64, i64 }, ptr %p, i64 0, i32 1
  %x = load i64, ptr %q, align 1
  ret i64 %x
}
