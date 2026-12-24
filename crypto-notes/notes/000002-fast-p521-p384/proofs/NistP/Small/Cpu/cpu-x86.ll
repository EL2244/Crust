target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
define dso_local i32 @fastp_cpu() #0 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  %4 = alloca i32, align 4
  %5 = alloca i32, align 4
  call void @llvm.lifetime.start.p0(i64 4, ptr %1) #4
  call void @llvm.lifetime.start.p0(i64 4, ptr %2) #4
  call void @llvm.lifetime.start.p0(i64 4, ptr %3) #4
  call void @llvm.lifetime.start.p0(i64 4, ptr %4) #4
  call void @llvm.lifetime.start.p0(i64 4, ptr %5) #4
  %6 = call i32 @__get_cpuid(i32 noundef 0, ptr noundef %1, ptr noundef %2, ptr noundef %3, ptr noundef %4)
  %7 = icmp ne i32 %6, 0
  br i1 %7, label %8, label %11
8:
  %9 = load i32, ptr %2, align 4, !tbaa !5
  %10 = icmp eq i32 %9, 1752462657
  br label %11
11:
  %12 = phi i1 [ false, %0 ], [ %10, %8 ]
  %13 = zext i1 %12 to i32
  %14 = call i32 @__get_cpuid(i32 noundef 1, ptr noundef %5, ptr noundef %2, ptr noundef %3, ptr noundef %4)
  %15 = icmp ne i32 %14, 0
  br i1 %15, label %16, label %24
16:
  %17 = load i32, ptr %3, align 4, !tbaa !5
  %18 = and i32 %17, 134217728
  %19 = icmp ne i32 %18, 0
  br i1 %19, label %20, label %24
20:
  %21 = load i32, ptr %3, align 4, !tbaa !5
  %22 = and i32 %21, 268435456
  %23 = icmp ne i32 %22, 0
  br i1 %23, label %25, label %24
24:
  br label %131
25:
  %26 = load i32, ptr %3, align 4, !tbaa !5
  %27 = and i32 %26, 4096
  %28 = call i32 @__get_cpuid_count(i32 noundef 7, i32 noundef 0, ptr noundef %1, ptr noundef %2, ptr noundef %3, ptr noundef %4)
  %29 = icmp ne i32 %28, 0
  br i1 %29, label %31, label %30
30:
  br label %130
31:
  %32 = call { i32, i32 } asm sideeffect "xgetbv", "={ax},={dx},{cx},~{dirflag},~{fpsr},~{flags}"(i32 0) #4, !srcloc !9
  %33 = extractvalue { i32, i32 } %32, 0
  %34 = extractvalue { i32, i32 } %32, 1
  store i32 %34, ptr %4, align 4, !tbaa !5
  %35 = and i32 %33, 6
  %36 = icmp ne i32 %35, 6
  br i1 %36, label %41, label %37
37:
  %38 = load i32, ptr %2, align 4, !tbaa !5
  %39 = and i32 %38, 524584
  %40 = icmp ne i32 %39, 524584
  br i1 %40, label %41, label %42
41:
  br label %129
42:
  %43 = and i32 %33, 230
  %44 = icmp eq i32 %43, 230
  br i1 %44, label %45, label %55
45:
  %46 = load i32, ptr %2, align 4, !tbaa !5
  %47 = and i32 %46, -1071448064
  %48 = icmp eq i32 %47, -1071448064
  br i1 %48, label %49, label %55
49:
  %50 = load i32, ptr %3, align 4, !tbaa !5
  %51 = and i32 %50, 64
  %52 = icmp ne i32 %51, 0
  br i1 %52, label %53, label %55
53:
  %54 = or i32 2, 65537
  br label %55
55:
  %.0 = phi i32 [ %54, %53 ], [ 2, %49 ], [ 2, %45 ], [ 2, %42 ]
  %56 = icmp ne i32 %13, 0
  br i1 %56, label %66, label %57
57:
  %58 = and i32 %.0, 1
  %59 = icmp ne i32 %58, 0
  br i1 %59, label %60, label %66
60:
  %61 = load i32, ptr %5, align 4, !tbaa !5
  %62 = lshr i32 %61, 4
  %63 = icmp ne i32 %62, 24682
  br i1 %63, label %64, label %66
64:
  %65 = or i32 %.0, 512
  br label %66
66:
  %.1 = phi i32 [ %.0, %55 ], [ %65, %64 ], [ %.0, %60 ], [ %.0, %57 ]
  %67 = icmp ne i32 %13, 0
  br i1 %67, label %68, label %70
68:
  %69 = or i32 %.1, 32
  br label %70
70:
  %.2 = phi i32 [ %69, %68 ], [ %.1, %66 ]
  %71 = icmp ne i32 %13, 0
  br i1 %71, label %72, label %78
72:
  %73 = load i32, ptr %5, align 4, !tbaa !5
  %74 = lshr i32 %73, 20
  %75 = icmp uge i32 %74, 11
  br i1 %75, label %76, label %78
76:
  %77 = or i32 %.2, 128
  br label %78
78:
  %.3 = phi i32 [ %77, %76 ], [ %.2, %72 ], [ %.2, %70 ]
  %79 = icmp ne i32 %13, 0
  br i1 %79, label %80, label %86
80:
  %81 = load i32, ptr %5, align 4, !tbaa !5
  %82 = lshr i32 %81, 16
  %83 = icmp uge i32 %82, 131
  br i1 %83, label %84, label %86
84:
  %85 = or i32 %.3, 65536
  br label %86
86:
  %.4 = phi i32 [ %85, %84 ], [ %.3, %80 ], [ %.3, %78 ]
  %87 = icmp ne i32 %13, 0
  br i1 %87, label %88, label %98
88:
  %89 = load i32, ptr %5, align 4, !tbaa !5
  %90 = lshr i32 %89, 16
  %91 = icmp uge i32 %90, 131
  br i1 %91, label %92, label %98
92:
  %93 = load i32, ptr %5, align 4, !tbaa !5
  %94 = lshr i32 %93, 20
  %95 = icmp eq i32 %94, 8
  br i1 %95, label %96, label %98
96:
  %97 = or i32 %.4, 256
  br label %98
98:
  %.5 = phi i32 [ %97, %96 ], [ %.4, %92 ], [ %.4, %88 ], [ %.4, %86 ]
  %99 = load i32, ptr %5, align 4, !tbaa !5
  %100 = lshr i32 %99, 4
  %101 = icmp eq i32 %100, 20581
  br i1 %101, label %102, label %104
102:
  %103 = or i32 %.5, 65536
  br label %104
104:
  %.6 = phi i32 [ %103, %102 ], [ %.5, %98 ]
  %105 = load i32, ptr %5, align 4, !tbaa !5
  %106 = lshr i32 %105, 4
  %107 = icmp eq i32 %106, 32879
  br i1 %107, label %108, label %110
108:
  %109 = or i32 %.6, 64
  br label %110
110:
  %.7 = phi i32 [ %109, %108 ], [ %.6, %104 ]
  %111 = load i32, ptr %5, align 4, !tbaa !5
  %112 = lshr i32 %111, 4
  %113 = icmp eq i32 %112, 49263
  br i1 %113, label %114, label %116
114:
  %115 = or i32 %.7, 8192
  br label %116
116:
  %.8 = phi i32 [ %115, %114 ], [ %.7, %110 ]
  %117 = load i32, ptr %5, align 4, !tbaa !5
  %118 = lshr i32 %117, 4
  %119 = icmp eq i32 %118, 41069
  br i1 %119, label %120, label %122
120:
  %121 = or i32 %.8, 1024
  br label %122
122:
  %.9 = phi i32 [ %121, %120 ], [ %.8, %116 ]
  %123 = icmp ne i32 %27, 0
  %124 = xor i1 %123, true
  %125 = zext i1 %124 to i32
  %126 = mul nsw i32 %125, 65536
  %127 = xor i32 %126, -1
  %128 = and i32 %.9, %127
  br label %129
129:
  %.021 = phi i32 [ 0, %41 ], [ %128, %122 ]
  br label %130
130:
  %.122 = phi i32 [ %.021, %129 ], [ 0, %30 ]
  br label %131
131:
  %.223 = phi i32 [ %.122, %130 ], [ 0, %24 ]
  call void @llvm.lifetime.end.p0(i64 4, ptr %5) #4
  call void @llvm.lifetime.end.p0(i64 4, ptr %4) #4
  call void @llvm.lifetime.end.p0(i64 4, ptr %3) #4
  call void @llvm.lifetime.end.p0(i64 4, ptr %2) #4
  call void @llvm.lifetime.end.p0(i64 4, ptr %1) #4
  ret i32 %.223
}
declare void @llvm.lifetime.start.p0(i64 immarg, ptr nocapture) #1
define internal i32 @__get_cpuid(i32 noundef %0, ptr noundef %1, ptr noundef %2, ptr noundef %3, ptr noundef %4) #2 {
  %6 = and i32 %0, -2147483648
  %7 = call i32 @__get_cpuid_max(i32 noundef %6, ptr noundef null)
  %8 = icmp eq i32 %7, 0
  br i1 %8, label %11, label %9
9:
  %10 = icmp ult i32 %7, %0
  br i1 %10, label %11, label %12
11:
  br label %18
12:
  %13 = call { i32, i32, i32, i32 } asm "  xchgq  %rbx,${1:q}\0A  cpuid\0A  xchgq  %rbx,${1:q}", "={ax},=r,={cx},={dx},0,~{dirflag},~{fpsr},~{flags}"(i32 %0) #5, !srcloc !10
  %14 = extractvalue { i32, i32, i32, i32 } %13, 0
  %15 = extractvalue { i32, i32, i32, i32 } %13, 1
  %16 = extractvalue { i32, i32, i32, i32 } %13, 2
  %17 = extractvalue { i32, i32, i32, i32 } %13, 3
  store i32 %14, ptr %1, align 4, !tbaa !5
  store i32 %15, ptr %2, align 4, !tbaa !5
  store i32 %16, ptr %3, align 4, !tbaa !5
  store i32 %17, ptr %4, align 4, !tbaa !5
  br label %18
18:
  %.0 = phi i32 [ 0, %11 ], [ 1, %12 ]
  ret i32 %.0
}
define internal i32 @__get_cpuid_count(i32 noundef %0, i32 noundef %1, ptr noundef %2, ptr noundef %3, ptr noundef %4, ptr noundef %5) #2 {
  %7 = and i32 %0, -2147483648
  %8 = call i32 @__get_cpuid_max(i32 noundef %7, ptr noundef null)
  %9 = icmp eq i32 %8, 0
  br i1 %9, label %12, label %10
10:
  %11 = icmp ult i32 %8, %0
  br i1 %11, label %12, label %13
12:
  br label %19
13:
  %14 = call { i32, i32, i32, i32 } asm "  xchgq  %rbx,${1:q}\0A  cpuid\0A  xchgq  %rbx,${1:q}", "={ax},=r,={cx},={dx},0,2,~{dirflag},~{fpsr},~{flags}"(i32 %0, i32 %1) #5, !srcloc !11
  %15 = extractvalue { i32, i32, i32, i32 } %14, 0
  %16 = extractvalue { i32, i32, i32, i32 } %14, 1
  %17 = extractvalue { i32, i32, i32, i32 } %14, 2
  %18 = extractvalue { i32, i32, i32, i32 } %14, 3
  store i32 %15, ptr %2, align 4, !tbaa !5
  store i32 %16, ptr %3, align 4, !tbaa !5
  store i32 %17, ptr %4, align 4, !tbaa !5
  store i32 %18, ptr %5, align 4, !tbaa !5
  br label %19
19:
  %.0 = phi i32 [ 0, %12 ], [ 1, %13 ]
  ret i32 %.0
}
declare void @llvm.lifetime.end.p0(i64 immarg, ptr nocapture) #1
define dso_local i32 @fastp_store_bypass(i32 noundef %0) #0 {
  %2 = icmp ne i32 %0, 0
  %3 = zext i1 %2 to i64
  %4 = select i1 %2, i64 2, i64 4
  %5 = call i32 (i32, ...) @prctl(i32 noundef 53, i64 noundef 0, i64 noundef %4, i64 noundef 0, i64 noundef 0) #4
  %6 = icmp ne i32 %5, 0
  %7 = zext i1 %6 to i32
  ret i32 %7
}
declare i32 @prctl(i32 noundef, ...) #3
define internal i32 @__get_cpuid_max(i32 noundef %0, ptr noundef %1) #2 {
  %3 = call { i32, i32, i32, i32 } asm "  xchgq  %rbx,${1:q}\0A  cpuid\0A  xchgq  %rbx,${1:q}", "={ax},=r,={cx},={dx},0,~{dirflag},~{fpsr},~{flags}"(i32 %0) #5, !srcloc !12
  %4 = extractvalue { i32, i32, i32, i32 } %3, 0
  %5 = extractvalue { i32, i32, i32, i32 } %3, 1
  %6 = extractvalue { i32, i32, i32, i32 } %3, 2
  %7 = extractvalue { i32, i32, i32, i32 } %3, 3
  %8 = icmp ne ptr %1, null
  br i1 %8, label %9, label %10
9:
  store i32 %5, ptr %1, align 4, !tbaa !5
  br label %10
10:
  ret i32 %4
}
attributes #0 = { nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #1 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #2 = { inlinehint nounwind uwtable "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #3 = { nounwind "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="x86-64" "target-features"="+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87" "tune-cpu"="generic" }
attributes #4 = { nounwind }
attributes #5 = { nounwind memory(none) }
!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}
!0 = !{i32 1, !"wchar_size", i32 4}
!1 = !{i32 8, !"PIC Level", i32 2}
!2 = !{i32 7, !"PIE Level", i32 2}
!3 = !{i32 7, !"uwtable", i32 2}
!4 = !{!"Ubuntu clang version 18.1.3 (1ubuntu1)"}
!5 = !{!6, !6, i64 0}
!6 = !{!"int", !7, i64 0}
!7 = !{!"omnipotent char", !8, i64 0}
!8 = !{!"Simple C/C++ TBAA"}
!9 = !{i64 0}
!10 = !{i64 0}
!11 = !{i64 0}
!12 = !{i64 0}
