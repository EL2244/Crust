define noundef i64 @f(i64 noundef %a, i64 noundef %_b) unnamed_addr #0 !guid !4 {
start:
  %v = alloca [8 x i8], align 8
  store i64 %a, ptr %v, align 8
  call void asm sideeffect "/* ${0:c} */", "s,{x8},~{memory}"(ptr @"x */ str xzr, [x8] /* y", ptr %v)
  %_0 = load i64, ptr %v, align 8
  ret i64 %_0
}
