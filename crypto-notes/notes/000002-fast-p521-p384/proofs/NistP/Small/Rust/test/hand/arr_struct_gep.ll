%s = type { i8, [2 x { i16, i64 }] }
define i64 @f(i64 %a, i64 %b) {
start:
  %p = getelementptr %s, ptr null, i64 1, i32 1, i64 1
  %x = ptrtoint ptr %p to i64
  ret i64 %x
}
