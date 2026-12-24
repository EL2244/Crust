declare void @llvm.assume(i1)
define i64 @f(i64 %a, i64 %b) {
start:
  %p = inttoptr i64 %b to ptr
  call void @llvm.assume(i1 true) [ "align"(ptr %p, i64 8) ]
  %i = ptrtoint ptr %p to i64
  %m = and i64 %i, 7
  ret i64 %m
}
