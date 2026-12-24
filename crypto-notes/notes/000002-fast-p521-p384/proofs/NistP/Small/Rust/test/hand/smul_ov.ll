declare { i8, i1 } @llvm.smul.with.overflow.i8(i8, i8)
define i64 @f(i64 %a, i64 %b) {
start:
  %v = call { i8, i1 } @llvm.smul.with.overflow.i8(i8 -8, i8 16)
 %x = extractvalue { i8, i1 } %v, 0
 %y = sext i8 %x to i64
  ret i64 %y
}
