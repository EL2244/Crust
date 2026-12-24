target datalayout = "e-m:e-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128"
target triple = "aarch64-unknown-linux-gnu"
define dso_local i32 @fastp_cpu() #0 {
  %1 = call i64 @getauxval(i64 noundef 16) #3
  %2 = lshr i64 %1, 11
  %3 = and i64 %2, 1
  %4 = icmp ne i64 %3, 0
  br i1 %4, label %5, label %7
5:
  %6 = call i64 asm "mrs $0, midr_el1", "=r"() #4, !srcloc !6
  br label %7
7:
  %.0 = phi i64 [ %6, %5 ], [ 0, %0 ]
  %8 = and i64 %.0, 4278255600
  %9 = icmp eq i64 %8, 1090573552
  br i1 %9, label %10, label %14
10:
  %11 = call i32 (i32, ...) @prctl(i32 noundef 51, i64 noundef 0, i64 noundef 0, i64 noundef 0, i64 noundef 0) #3
  %12 = and i32 %11, 65535
  %13 = icmp eq i32 %12, 16
  br label %14
14:
  %15 = phi i1 [ false, %7 ], [ %13, %10 ]
  %16 = zext i1 %15 to i32
  %17 = icmp eq i64 %8, 1090574560
  %18 = zext i1 %17 to i32
  %19 = icmp eq i64 %8, 1090573312
  %20 = zext i1 %19 to i32
  %21 = or i32 %20, %16
  %22 = or i32 %21, %18
  %23 = mul nsw i32 %22, 65536
  %24 = or i32 %20, %16
  %25 = mul nsw i32 %24, 262144
  %26 = or i32 %23, %25
  %27 = or i32 %26, 4
  %28 = sext i32 %27 to i64
  %29 = lshr i64 %1, 24
  %30 = and i64 %29, 1
  %31 = mul i64 %30, 264
  %32 = or i64 %28, %31
  %33 = lshr i64 %1, 29
  %34 = and i64 %33, 1
  %35 = mul i64 %34, 16
  %36 = or i64 %32, %35
  %37 = lshr i64 %1, 22
  %38 = call i64 @getauxval(i64 noundef 26) #3
  %39 = lshr i64 %38, 1
  %40 = and i64 %37, %39
  %41 = and i64 %40, 1
  %42 = mul i64 %41, 2048
  %43 = or i64 %36, %42
  %44 = trunc i64 %43 to i32
  ret i32 %44
}
declare void @llvm.lifetime.start.p0(i64 immarg, ptr nocapture) #1
declare i64 @getauxval(i64 noundef) #2
declare i32 @prctl(i32 noundef, ...) #2
declare void @llvm.lifetime.end.p0(i64 immarg, ptr nocapture) #1
define dso_local i32 @fastp_store_bypass(i32 noundef %0) #0 {
  %2 = icmp ne i32 %0, 0
  %3 = zext i1 %2 to i64
  %4 = select i1 %2, i64 2, i64 4
  %5 = call i32 (i32, ...) @prctl(i32 noundef 53, i64 noundef 0, i64 noundef %4, i64 noundef 0, i64 noundef 0) #3
  %6 = icmp ne i32 %5, 0
  %7 = zext i1 %6 to i32
  ret i32 %7
}
attributes #0 = { nounwind uwtable "frame-pointer"="non-leaf" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="generic" "target-features"="+fp-armv8,+neon,+outline-atomics,+v8a,-fmv" }
attributes #1 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { nounwind "frame-pointer"="non-leaf" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="generic" "target-features"="+fp-armv8,+neon,+outline-atomics,+v8a,-fmv" }
attributes #3 = { nounwind }
attributes #4 = { nounwind memory(none) }
!llvm.module.flags = !{!0, !1, !2, !3, !4}
!llvm.ident = !{!5}
!0 = !{i32 1, !"wchar_size", i32 4}
!1 = !{i32 8, !"PIC Level", i32 2}
!2 = !{i32 7, !"PIE Level", i32 2}
!3 = !{i32 7, !"uwtable", i32 2}
!4 = !{i32 7, !"frame-pointer", i32 1}
!5 = !{!"Ubuntu clang version 18.1.3 (1ubuntu1)"}
!6 = !{i64 0}
