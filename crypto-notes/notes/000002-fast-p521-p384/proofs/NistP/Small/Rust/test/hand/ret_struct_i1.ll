define internal { i1, i8, i128 } @g(i64 %a) {
  %1 = insertvalue { i1, i8, i128 } { i1 true, i8 -1, i128 poison }, i128 -1, 2
  ret { i1, i8, i128 } %1
}
define i64 @f(i64 %a, i64 %b) {
start:
  %v = call { i1, i8, i128 } @g(i64 %a)
  %y = extractvalue { i1, i8, i128 } %v, 1
 %z = sext i8 %y to i64
  ret i64 %z
}
