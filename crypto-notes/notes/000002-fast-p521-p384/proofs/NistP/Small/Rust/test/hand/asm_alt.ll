define i64 @f(i64 %a, i64 %b) {
start:
  %x = call i64 asm "/* ${0} *$(/$) add ${0}, ${0}, 1 /$(*$) */", "=&r,0"(i64 %a)
  ret i64 %x
}
