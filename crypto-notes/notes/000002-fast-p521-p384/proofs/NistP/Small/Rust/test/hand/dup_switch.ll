define i64 @f(i64 %a, i64 %b) {
start:
  switch i64 %a, label %d [
    i64 1, label %d
    i64 2, label %d
  ]
d:
  %x = phi i64 [ %b, %start ], [ %b, %start ], [ %b, %start ]
  ret i64 %x
}
