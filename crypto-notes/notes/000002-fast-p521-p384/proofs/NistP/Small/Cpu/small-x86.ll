target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
@vtable.0 = private unnamed_addr constant <{ [24 x i8], ptr }> <{ [24 x i8] c"\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\01\00\00\00\00\00\00\00", ptr @"_ZN67_$LT$core..array..TryFromSliceError$u20$as$u20$core..fmt..Debug$GT$3fmt17hcdda29a05ff1a90bE" }>, align 8
@alloc_00ae4b301f7fab8ac9617c03fcbd7274 = private unnamed_addr constant [43 x i8] c"called `Result::unwrap()` on an `Err` value", align 1
@alloc_ae6dc619079e3c3b08144a35532ecff7 = private unnamed_addr constant [2 x i8] c"()", align 1
@vtable.1 = private unnamed_addr constant <{ [24 x i8], ptr }> <{ [24 x i8] c"\00\00\00\00\00\00\00\00\08\00\00\00\00\00\00\00\08\00\00\00\00\00\00\00", ptr @"<&() as core::fmt::Debug>::fmt" }>, align 8
@alloc_48318ba683a5a3255a282af33b7a5e80 = private unnamed_addr constant [17 x i8] c"TryFromSliceError", align 1
@anon.2f5a4fe644d11563170ddde5ae385c15.3 = private unnamed_addr constant <{ [71425 x i8], [7 x i8], [17 x i8], [39 x i8] }> <{ [71425 x i8] zeroinitializer, [7 x i8] undef, [17 x i8] zeroinitializer, [39 x i8] undef }>, align 64
@alloc_4282b12ed0dad3d95bd6374826a1f201 = private unnamed_addr constant [18 x i8] c"rust/src/curve.rs\00", align 1
@alloc_69243a177595628b0d39fc81f3cbe0a7 = private unnamed_addr constant [18 x i8] c"rust/src/field.rs\00", align 1
@alloc_64f99bf657ab3ea62beec0f0f67ca934 = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_69243a177595628b0d39fc81f3cbe0a7, [16 x i8] c"\12\00\00\00\00\00\00\001\00\00\00\12\00\00\00" }>, align 8
@alloc_afb2bc934e0727f53b1cfbd0d014ea71 = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_69243a177595628b0d39fc81f3cbe0a7, [16 x i8] c"\12\00\00\00\00\00\00\00.\00\00\00*\00\00\00" }>, align 8
@alloc_a49483133a2625e14535382d6ac801ed = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_69243a177595628b0d39fc81f3cbe0a7, [16 x i8] c"\12\00\00\00\00\00\00\00)\00\00\00(\00\00\00" }>, align 8
@alloc_a4af80abdcadab71c4f79593bcea4d87 = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_69243a177595628b0d39fc81f3cbe0a7, [16 x i8] c"\12\00\00\00\00\00\00\00,\00\00\00;\00\00\00" }>, align 8
@alloc_6286e7f154f296b019d9cdb0d4c0e022 = private unnamed_addr constant [8 x i8] c"\1B\00\00\00\1C\00\00\00", align 4
@alloc_fee8f9451f4957e1f9c91846d5d186b4 = private unnamed_addr constant [8 x i8] c"\01\00\00\00\02\00\00\00", align 4
@alloc_e1c2e510a97abe318c7860f877f17b8c = private unnamed_addr constant [16 x i8] c"\03\00\00\00\05\00\00\00\08\00\00\00\13\00\00\00", align 4
@alloc_2a9bddbdfff31f68a84464b6f201fa03 = private unnamed_addr constant [20 x i8] c"\01\00\00\00\02\00\00\00\05\00\00\00\06\00\00\00\07\00\00\00", align 4
@alloc_2a0c668b6eef71bc54eb7bdc85420a17 = private unnamed_addr constant [4 x i8] c"\10\00\00\00", align 4
@alloc_a7249a302ac89313fd8eef688c4d3365 = private unnamed_addr constant [16 x i8] c"\11\00\00\00\15\00\00\00\1E\00\00\00\1F\00\00\00", align 4
@alloc_23cd3c8b5d61033fcc842cf3d9439bee = private unnamed_addr constant [4 x i8] c"\06\00\00\00", align 4
@alloc_f8b46f3a382aaaddffaa62e223be0dcc = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_4282b12ed0dad3d95bd6374826a1f201, [16 x i8] c"\12\00\00\00\00\00\00\00y\00\00\00\01\00\00\00" }>, align 8
@alloc_4e9e6836f1c35ae9e6b2c314e49cf28c = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_4282b12ed0dad3d95bd6374826a1f201, [16 x i8] c"\12\00\00\00\00\00\00\00z\00\00\00\01\00\00\00" }>, align 8
define internal noundef zeroext i1 @"<&() as core::fmt::Debug>::fmt"(ptr noalias noundef readonly align 8 dereferenceable(8) %self, ptr noalias noundef align 8 dereferenceable(24) %f) unnamed_addr #0 {
start:
  call void @llvm.experimental.noalias.scope.decl(metadata !3)
  %_0.i = call noundef zeroext i1 @_ZN4core3fmt9Formatter3pad17hc784607861ff6ba9E(ptr noalias noundef align 8 dereferenceable(24) %f, ptr noalias noundef nonnull readonly align 1 @alloc_ae6dc619079e3c3b08144a35532ecff7, i64 noundef 2)
  ret i1 %_0.i
}
define internal void @"<fastp::curve::Error as core::convert::From<fastp::curve::Error>>::from"() unnamed_addr #1 {
start:
  ret void
}
define internal noundef zeroext i1 @"_ZN67_$LT$core..array..TryFromSliceError$u20$as$u20$core..fmt..Debug$GT$3fmt17hcdda29a05ff1a90bE"(ptr noalias noundef nonnull readonly align 1 %self, ptr noalias noundef align 8 dereferenceable(24) %f) unnamed_addr #0 {
start:
  %_5 = alloca [8 x i8], align 8
  call void @llvm.lifetime.start.p0(i64 8, ptr %_5)
  store ptr %self, ptr %_5, align 8
  %_0 = call noundef zeroext i1 @_ZN4core3fmt9Formatter25debug_tuple_field1_finish17h262e6421f0e66e33E(ptr noalias noundef align 8 dereferenceable(24) %f, ptr noalias noundef nonnull readonly align 1 @alloc_48318ba683a5a3255a282af33b7a5e80, i64 noundef 17, ptr noundef nonnull align 1 %_5, ptr noalias noundef readonly align 8 dereferenceable(32) @vtable.1)
  call void @llvm.lifetime.end.p0(i64 8, ptr %_5)
  ret i1 %_0
}
define internal void @"<fastp::curve::Work>::new"(ptr dead_on_unwind noalias nocapture noundef writable sret([71488 x i8]) align 64 dereferenceable(71488) %_0) unnamed_addr #1 {
start:
  call void @llvm.memcpy.p0.p0.i64(ptr align 64 %_0, ptr align 64 @anon.2f5a4fe644d11563170ddde5ae385c15.3, i64 71488, i1 false)
  ret void
}
define internal void @"<fastp::curve::Work as core::default::Default>::default"(ptr dead_on_unwind noalias nocapture noundef writable sret([71488 x i8]) align 64 dereferenceable(71488) %_0) unnamed_addr #1 {
start:
  call void @"<fastp::curve::Work>::new"(ptr noalias nocapture noundef sret([71488 x i8]) align 64 dereferenceable(71488) %_0)
  ret void
}
define internal void @"<fastp::curve::Peer<48, &mut [u64]> as core::ops::drop::Drop>::drop"(ptr noalias noundef align 8 dereferenceable(40) %self) unnamed_addr #1 {
start:
  call void @llvm.experimental.noalias.scope.decl(metadata !6)
  %_2.0.i = load ptr, ptr %self, align 8, !alias.scope !6, !nonnull !9, !align !10, !noundef !9
  %0 = getelementptr inbounds i8, ptr %self, i64 8
  %_2.1.i = load i64, ptr %0, align 8, !alias.scope !6, !noundef !9
  call void @llvm.experimental.noalias.scope.decl(metadata !11)
  call void @"fastp::system::wipe::<u64>"(ptr noalias noundef nonnull align 8 %_2.0.i, i64 noundef %_2.1.i)
  ret void
}
define internal void @"<fastp::curve::Peer<66, &mut [u64]> as core::ops::drop::Drop>::drop"(ptr noalias noundef align 8 dereferenceable(40) %self) unnamed_addr #1 {
start:
  call void @llvm.experimental.noalias.scope.decl(metadata !14)
  %_2.0.i = load ptr, ptr %self, align 8, !alias.scope !14, !nonnull !9, !align !10, !noundef !9
  %0 = getelementptr inbounds i8, ptr %self, i64 8
  %_2.1.i = load i64, ptr %0, align 8, !alias.scope !14, !noundef !9
  call void @llvm.experimental.noalias.scope.decl(metadata !17)
  call void @"fastp::system::wipe::<u64>"(ptr noalias noundef nonnull align 8 %_2.0.i, i64 noundef %_2.1.i)
  ret void
}
define internal noundef zeroext i1 @"fastp::curve::check"(i1 noundef zeroext %ok) unnamed_addr #1 {
start:
  br i1 %ok, label %bb1, label %bb2
bb2:
  br label %bb3
bb1:
  br label %bb3
bb3:
  %_0.sroa.0.0 = phi i8 [ 0, %bb1 ], [ 1, %bb2 ]
  %0 = trunc nuw i8 %_0.sroa.0.0 to i1
  ret i1 %0
}
define noundef i64 @detect() unnamed_addr #2 personality ptr @rust_eh_personality {
start:
  %_2 = call noundef i32 @"<fastp::system::Cpu>::detect"()
  br label %bb1
bb1:
  %_0 = zext i32 %_2 to i64
  ret i64 %_0
}
define noundef i64 @only(i64 noundef %cpu, i64 noundef %mask) unnamed_addr #2 personality ptr @rust_eh_personality {
start:
  %_6 = trunc i64 %cpu to i32
  %_7 = trunc i64 %mask to i32
  %_4 = call noundef i32 @"<fastp::system::Cpu>::only"(i32 noundef %_6, i32 noundef %_7)
  br label %bb1
bb1:
  %_0 = zext i32 %_4 to i64
  ret i64 %_0
}
define noundef i64 @prefer(i64 noundef %cpu, i64 noundef %bits) unnamed_addr #2 personality ptr @rust_eh_personality {
start:
  %_6 = trunc i64 %cpu to i32
  %_7 = trunc i64 %bits to i32
  %_4 = call noundef i32 @"<fastp::system::Cpu>::prefer"(i32 noundef %_6, i32 noundef %_7)
  br label %bb1
bb1:
  %_0 = zext i32 %_4 to i64
  ret i64 %_0
}
define noundef i64 @chosen(i64 noundef %bits, i64 noundef %cpu) unnamed_addr #2 personality ptr @rust_eh_personality {
start:
  %_4 = alloca [72 x i8], align 8
  call void @llvm.lifetime.start.p0(i64 72, ptr %_4)
  %_7 = trunc i64 %cpu to i32
  call void @"<fastp::field::Field>::choose"(ptr noalias nocapture noundef sret([72 x i8]) align 8 dereferenceable(72) %_4, i64 noundef %bits, i32 noundef %_7)
  br label %bb1
bb1:
  %0 = getelementptr inbounds i8, ptr %_4, i64 64
  %_3 = load i8, ptr %0, align 8, !range !20, !noundef !9
  %_8 = zext i8 %_3 to i64
  call void @llvm.lifetime.end.p0(i64 72, ptr %_4)
  ret i64 %_8
}
define noundef i64 @routines(i64 noundef %bits, i64 noundef %cpu) unnamed_addr #2 personality ptr @rust_eh_personality {
start:
  %_4 = alloca [72 x i8], align 8
  call void @llvm.lifetime.start.p0(i64 72, ptr %_4)
  %_7 = trunc i64 %cpu to i32
  call void @"<fastp::field::Field>::choose"(ptr noalias nocapture noundef sret([72 x i8]) align 8 dereferenceable(72) %_4, i64 noundef %bits, i32 noundef %_7)
  br label %bb1
bb1:
  %0 = getelementptr inbounds i8, ptr %_4, i64 56
  %_3 = load i64, ptr %0, align 8, !noundef !9
  call void @llvm.lifetime.end.p0(i64 72, ptr %_4)
  ret i64 %_3
}
define internal noundef i64 @"fastp::curve::driver::through::<48>"(i64 noundef %kind, ptr noundef %from, i64 noundef %n, ptr noundef %0) unnamed_addr #1 personality ptr @rust_eh_personality {
start:
  %_7.i2 = alloca [96 x i8], align 1
  %t.i3 = alloca [96 x i8], align 1
  %_7.i = alloca [96 x i8], align 1
  %t.i = alloca [96 x i8], align 1
  %_11 = alloca [97 x i8], align 1
  %_8 = alloca [97 x i8], align 1
  %1 = icmp eq i64 %kind, 0
  br i1 %1, label %bb3, label %bb2
bb3:
  call void @llvm.lifetime.start.p0(i64 97, ptr %_8)
  call void @"<fastp::curve::Point<48> as core::convert::TryFrom<&[u8]>>::try_from"(ptr noalias nocapture noundef sret([97 x i8]) align 1 dereferenceable(97) %_8, ptr noalias noundef nonnull readonly align 1 %from, i64 noundef %n)
  call void @llvm.experimental.noalias.scope.decl(metadata !21)
  call void @llvm.experimental.noalias.scope.decl(metadata !24)
  call void @llvm.lifetime.start.p0(i64 96, ptr %t.i)
  %2 = load i8, ptr %_8, align 1, !range !26, !alias.scope !21, !noalias !24, !noundef !9
  %3 = trunc nuw i8 %2 to i1
  br i1 %3, label %bb2.i, label %bb3.i
bb2.i:
  br label %bb5.i
bb3.i:
  %4 = getelementptr inbounds i8, ptr %_8, i64 1
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %t.i, ptr align 1 %4, i64 96, i1 false), !noalias !24
  call void @llvm.lifetime.start.p0(i64 96, ptr %_7.i), !noalias !27
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_7.i, ptr align 1 %t.i, i64 96, i1 false), !noalias !27
  call void @llvm.experimental.noalias.scope.decl(metadata !28)
  call void @llvm.experimental.noalias.scope.decl(metadata !31)
  %5 = call { ptr, i64 } @"<fastp::curve::Point<48> as core::convert::AsRef<[u8]>>::as_ref"(ptr noalias noundef readonly align 1 dereferenceable(96) %_7.i), !noalias !33
  %_4.0.i = extractvalue { ptr, i64 } %5, 0
  %_4.1.i = extractvalue { ptr, i64 } %5, 1
  call void @llvm.experimental.noalias.scope.decl(metadata !34), !noalias !21
  call void @llvm.experimental.noalias.scope.decl(metadata !37), !noalias !21
  call void @llvm.experimental.noalias.scope.decl(metadata !39), !noalias !21
  call void @llvm.memmove.p0.p0.i64(ptr align 1 %0, ptr nonnull readonly align 1 %_4.0.i, i64 %_4.1.i, i1 false), !noalias !42
  call void @llvm.lifetime.end.p0(i64 96, ptr %_7.i), !noalias !27
  br i1 true, label %bb8.i, label %bb5.i
bb5.i:
  %_0.i.sroa.0.0 = phi i64 [ 0, %bb2.i ], [ %_4.1.i, %bb8.i ], [ %_4.1.i, %bb3.i ]
  %6 = load i8, ptr %_8, align 1, !range !26, !alias.scope !21, !noalias !24, !noundef !9
  %7 = trunc nuw i8 %6 to i1
  br i1 %7, label %bb10.i, label %"<core::result::Result<fastp::curve::Point<48>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<48>::{closure#1}>.exit"
bb8.i:
  br label %bb5.i
bb10.i:
  br label %"<core::result::Result<fastp::curve::Point<48>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<48>::{closure#1}>.exit"
"<core::result::Result<fastp::curve::Point<48>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<48>::{closure#1}>.exit":
  call void @llvm.lifetime.end.p0(i64 96, ptr %t.i)
  call void @llvm.lifetime.end.p0(i64 97, ptr %_8)
  br label %bb8
bb2:
  call void @llvm.lifetime.start.p0(i64 97, ptr %_11)
  call void @"<fastp::curve::Signature<48> as core::convert::TryFrom<&[u8]>>::try_from"(ptr noalias nocapture noundef sret([97 x i8]) align 1 dereferenceable(97) %_11, ptr noalias noundef nonnull readonly align 1 %from, i64 noundef %n)
  call void @llvm.experimental.noalias.scope.decl(metadata !43)
  call void @llvm.experimental.noalias.scope.decl(metadata !46)
  call void @llvm.lifetime.start.p0(i64 96, ptr %t.i3)
  %8 = load i8, ptr %_11, align 1, !range !26, !alias.scope !43, !noalias !46, !noundef !9
  %9 = trunc nuw i8 %8 to i1
  br i1 %9, label %bb2.i11, label %bb3.i6
bb2.i11:
  br label %bb5.i7
bb3.i6:
  %10 = getelementptr inbounds i8, ptr %_11, i64 1
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %t.i3, ptr align 1 %10, i64 96, i1 false), !noalias !46
  call void @llvm.lifetime.start.p0(i64 96, ptr %_7.i2), !noalias !48
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_7.i2, ptr align 1 %t.i3, i64 96, i1 false), !noalias !48
  call void @llvm.experimental.noalias.scope.decl(metadata !49)
  call void @llvm.experimental.noalias.scope.decl(metadata !52)
  %11 = call { ptr, i64 } @"<fastp::curve::Signature<48> as core::convert::AsRef<[u8]>>::as_ref"(ptr noalias noundef readonly align 1 dereferenceable(96) %_7.i2), !noalias !54
  %_4.0.i13 = extractvalue { ptr, i64 } %11, 0
  %_4.1.i14 = extractvalue { ptr, i64 } %11, 1
  call void @llvm.experimental.noalias.scope.decl(metadata !55), !noalias !43
  call void @llvm.experimental.noalias.scope.decl(metadata !58), !noalias !43
  call void @llvm.experimental.noalias.scope.decl(metadata !60), !noalias !43
  call void @llvm.memmove.p0.p0.i64(ptr align 1 %0, ptr nonnull readonly align 1 %_4.0.i13, i64 %_4.1.i14, i1 false), !noalias !63
  call void @llvm.lifetime.end.p0(i64 96, ptr %_7.i2), !noalias !48
  br i1 true, label %bb8.i10, label %bb5.i7
bb5.i7:
  %_0.i4.sroa.0.0 = phi i64 [ 0, %bb2.i11 ], [ %_4.1.i14, %bb8.i10 ], [ %_4.1.i14, %bb3.i6 ]
  %12 = load i8, ptr %_11, align 1, !range !26, !alias.scope !43, !noalias !46, !noundef !9
  %13 = trunc nuw i8 %12 to i1
  br i1 %13, label %bb10.i9, label %"<core::result::Result<fastp::curve::Signature<48>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<48>::{closure#2}>.exit"
bb8.i10:
  br label %bb5.i7
bb10.i9:
  br label %"<core::result::Result<fastp::curve::Signature<48>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<48>::{closure#2}>.exit"
"<core::result::Result<fastp::curve::Signature<48>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<48>::{closure#2}>.exit":
  call void @llvm.lifetime.end.p0(i64 96, ptr %t.i3)
  call void @llvm.lifetime.end.p0(i64 97, ptr %_11)
  br label %bb8
bb8:
  %_0.sroa.0.0 = phi i64 [ %_0.i.sroa.0.0, %"<core::result::Result<fastp::curve::Point<48>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<48>::{closure#1}>.exit" ], [ %_0.i4.sroa.0.0, %"<core::result::Result<fastp::curve::Signature<48>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<48>::{closure#2}>.exit" ]
  ret i64 %_0.sroa.0.0
}
define internal noundef i64 @"fastp::curve::driver::through::<66>"(i64 noundef %kind, ptr noundef %from, i64 noundef %n, ptr noundef %0) unnamed_addr #1 personality ptr @rust_eh_personality {
start:
  %_7.i2 = alloca [132 x i8], align 1
  %t.i3 = alloca [132 x i8], align 1
  %_7.i = alloca [132 x i8], align 1
  %t.i = alloca [132 x i8], align 1
  %_11 = alloca [133 x i8], align 1
  %_8 = alloca [133 x i8], align 1
  %1 = icmp eq i64 %kind, 0
  br i1 %1, label %bb3, label %bb2
bb3:
  call void @llvm.lifetime.start.p0(i64 133, ptr %_8)
  call void @"<fastp::curve::Point<66> as core::convert::TryFrom<&[u8]>>::try_from"(ptr noalias nocapture noundef sret([133 x i8]) align 1 dereferenceable(133) %_8, ptr noalias noundef nonnull readonly align 1 %from, i64 noundef %n)
  call void @llvm.experimental.noalias.scope.decl(metadata !64)
  call void @llvm.experimental.noalias.scope.decl(metadata !67)
  call void @llvm.lifetime.start.p0(i64 132, ptr %t.i)
  %2 = load i8, ptr %_8, align 1, !range !26, !alias.scope !64, !noalias !67, !noundef !9
  %3 = trunc nuw i8 %2 to i1
  br i1 %3, label %bb2.i, label %bb3.i
bb2.i:
  br label %bb5.i
bb3.i:
  %4 = getelementptr inbounds i8, ptr %_8, i64 1
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %t.i, ptr align 1 %4, i64 132, i1 false), !noalias !67
  call void @llvm.lifetime.start.p0(i64 132, ptr %_7.i), !noalias !69
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_7.i, ptr align 1 %t.i, i64 132, i1 false), !noalias !69
  call void @llvm.experimental.noalias.scope.decl(metadata !70)
  call void @llvm.experimental.noalias.scope.decl(metadata !73)
  %5 = call { ptr, i64 } @"<fastp::curve::Point<66> as core::convert::AsRef<[u8]>>::as_ref"(ptr noalias noundef readonly align 1 dereferenceable(132) %_7.i), !noalias !75
  %_4.0.i = extractvalue { ptr, i64 } %5, 0
  %_4.1.i = extractvalue { ptr, i64 } %5, 1
  call void @llvm.experimental.noalias.scope.decl(metadata !76), !noalias !64
  call void @llvm.experimental.noalias.scope.decl(metadata !79), !noalias !64
  call void @llvm.experimental.noalias.scope.decl(metadata !81), !noalias !64
  call void @llvm.memmove.p0.p0.i64(ptr align 1 %0, ptr nonnull readonly align 1 %_4.0.i, i64 %_4.1.i, i1 false), !noalias !84
  call void @llvm.lifetime.end.p0(i64 132, ptr %_7.i), !noalias !69
  br i1 true, label %bb8.i, label %bb5.i
bb5.i:
  %_0.i.sroa.0.0 = phi i64 [ 0, %bb2.i ], [ %_4.1.i, %bb8.i ], [ %_4.1.i, %bb3.i ]
  %6 = load i8, ptr %_8, align 1, !range !26, !alias.scope !64, !noalias !67, !noundef !9
  %7 = trunc nuw i8 %6 to i1
  br i1 %7, label %bb10.i, label %"<core::result::Result<fastp::curve::Point<66>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<66>::{closure#1}>.exit"
bb8.i:
  br label %bb5.i
bb10.i:
  br label %"<core::result::Result<fastp::curve::Point<66>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<66>::{closure#1}>.exit"
"<core::result::Result<fastp::curve::Point<66>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<66>::{closure#1}>.exit":
  call void @llvm.lifetime.end.p0(i64 132, ptr %t.i)
  call void @llvm.lifetime.end.p0(i64 133, ptr %_8)
  br label %bb8
bb2:
  call void @llvm.lifetime.start.p0(i64 133, ptr %_11)
  call void @"<fastp::curve::Signature<66> as core::convert::TryFrom<&[u8]>>::try_from"(ptr noalias nocapture noundef sret([133 x i8]) align 1 dereferenceable(133) %_11, ptr noalias noundef nonnull readonly align 1 %from, i64 noundef %n)
  call void @llvm.experimental.noalias.scope.decl(metadata !85)
  call void @llvm.experimental.noalias.scope.decl(metadata !88)
  call void @llvm.lifetime.start.p0(i64 132, ptr %t.i3)
  %8 = load i8, ptr %_11, align 1, !range !26, !alias.scope !85, !noalias !88, !noundef !9
  %9 = trunc nuw i8 %8 to i1
  br i1 %9, label %bb2.i11, label %bb3.i6
bb2.i11:
  br label %bb5.i7
bb3.i6:
  %10 = getelementptr inbounds i8, ptr %_11, i64 1
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %t.i3, ptr align 1 %10, i64 132, i1 false), !noalias !88
  call void @llvm.lifetime.start.p0(i64 132, ptr %_7.i2), !noalias !90
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_7.i2, ptr align 1 %t.i3, i64 132, i1 false), !noalias !90
  call void @llvm.experimental.noalias.scope.decl(metadata !91)
  call void @llvm.experimental.noalias.scope.decl(metadata !94)
  %11 = call { ptr, i64 } @"<fastp::curve::Signature<66> as core::convert::AsRef<[u8]>>::as_ref"(ptr noalias noundef readonly align 1 dereferenceable(132) %_7.i2), !noalias !96
  %_4.0.i13 = extractvalue { ptr, i64 } %11, 0
  %_4.1.i14 = extractvalue { ptr, i64 } %11, 1
  call void @llvm.experimental.noalias.scope.decl(metadata !97), !noalias !85
  call void @llvm.experimental.noalias.scope.decl(metadata !100), !noalias !85
  call void @llvm.experimental.noalias.scope.decl(metadata !102), !noalias !85
  call void @llvm.memmove.p0.p0.i64(ptr align 1 %0, ptr nonnull readonly align 1 %_4.0.i13, i64 %_4.1.i14, i1 false), !noalias !105
  call void @llvm.lifetime.end.p0(i64 132, ptr %_7.i2), !noalias !90
  br i1 true, label %bb8.i10, label %bb5.i7
bb5.i7:
  %_0.i4.sroa.0.0 = phi i64 [ 0, %bb2.i11 ], [ %_4.1.i14, %bb8.i10 ], [ %_4.1.i14, %bb3.i6 ]
  %12 = load i8, ptr %_11, align 1, !range !26, !alias.scope !85, !noalias !88, !noundef !9
  %13 = trunc nuw i8 %12 to i1
  br i1 %13, label %bb10.i9, label %"<core::result::Result<fastp::curve::Signature<66>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<66>::{closure#2}>.exit"
bb8.i10:
  br label %bb5.i7
bb10.i9:
  br label %"<core::result::Result<fastp::curve::Signature<66>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<66>::{closure#2}>.exit"
"<core::result::Result<fastp::curve::Signature<66>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<66>::{closure#2}>.exit":
  call void @llvm.lifetime.end.p0(i64 132, ptr %t.i3)
  call void @llvm.lifetime.end.p0(i64 133, ptr %_11)
  br label %bb8
bb8:
  %_0.sroa.0.0 = phi i64 [ %_0.i.sroa.0.0, %"<core::result::Result<fastp::curve::Point<66>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<66>::{closure#1}>.exit" ], [ %_0.i4.sroa.0.0, %"<core::result::Result<fastp::curve::Signature<66>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<66>::{closure#2}>.exit" ]
  ret i64 %_0.sroa.0.0
}
define internal noundef i64 @"fastp::curve::driver::small::<48>"(i64 noundef %kind, ptr noundef %from, i64 noundef %n, ptr noundef %to) unnamed_addr #1 {
start:
  %_14.sroa.8 = alloca [7 x i8], align 1
  %_13 = alloca [40 x i8], align 8
  %_12 = alloca [71488 x i8], align 64
  %_10 = alloca [71488 x i8], align 64
  %_8 = alloca [48 x i8], align 1
  switch i64 %kind, label %bb1 [
    i64 0, label %bb6
    i64 1, label %bb6
    i64 2, label %bb5
    i64 3, label %bb4
    i64 4, label %bb3
    i64 5, label %bb2
  ]
bb1:
  call void @llvm.lifetime.start.p0(i64 40, ptr %_13)
  call void @llvm.lifetime.start.p0(i64 7, ptr %_14.sroa.8)
  %_17 = udiv i64 %n, 8
  store ptr %to, ptr %_13, align 8
  %_14.sroa.4.0._13.sroa_idx = getelementptr inbounds i8, ptr %_13, i64 8
  store i64 %_17, ptr %_14.sroa.4.0._13.sroa_idx, align 8
  %_14.sroa.5.0._13.sroa_idx = getelementptr inbounds i8, ptr %_13, i64 16
  store i64 0, ptr %_14.sroa.5.0._13.sroa_idx, align 8
  %_14.sroa.6.0._13.sroa_idx = getelementptr inbounds i8, ptr %_13, i64 24
  store i64 0, ptr %_14.sroa.6.0._13.sroa_idx, align 8
  %_14.sroa.7.0._13.sroa_idx = getelementptr inbounds i8, ptr %_13, i64 32
  store i8 0, ptr %_14.sroa.7.0._13.sroa_idx, align 8
  %_14.sroa.8.0._13.sroa_idx = getelementptr inbounds i8, ptr %_13, i64 33
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_14.sroa.8.0._13.sroa_idx, ptr align 1 %_14.sroa.8, i64 7, i1 false)
  call void @llvm.lifetime.end.p0(i64 7, ptr %_14.sroa.8)
  call void @llvm.experimental.noalias.scope.decl(metadata !106)
  call void @llvm.experimental.noalias.scope.decl(metadata !109)
  call void @"<fastp::curve::Peer<48, &mut [u64]> as core::ops::drop::Drop>::drop"(ptr noalias noundef align 8 dereferenceable(40) %_13)
  call void @llvm.lifetime.end.p0(i64 40, ptr %_13)
  br label %bb21
bb6:
  %0 = call noundef i64 @"fastp::curve::driver::through::<48>"(i64 noundef %kind, ptr noundef %from, i64 noundef %n, ptr noundef %to)
  br label %bb22
bb5:
  call void @llvm.experimental.noalias.scope.decl(metadata !112)
  call void @"<fastp::system::Secret<48> as core::ops::drop::Drop>::drop"(ptr noalias noundef align 1 dereferenceable(48) %to)
  br label %bb21
bb4:
  call void @llvm.lifetime.start.p0(i64 48, ptr %_8)
  call void @"<fastp::system::Secret<48>>::zero"(ptr noalias nocapture noundef sret([48 x i8]) align 1 dereferenceable(48) %_8)
  call void @llvm.experimental.noalias.scope.decl(metadata !115)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %to, ptr align 1 dereferenceable(48) %_8, i64 48, i1 false)
  call void @llvm.lifetime.end.p0(i64 48, ptr %_8)
  br label %bb21
bb3:
  call void @llvm.lifetime.start.p0(i64 71488, ptr %_10)
  call void @"<fastp::curve::Work>::new"(ptr noalias nocapture noundef sret([71488 x i8]) align 64 dereferenceable(71488) %_10)
  call void @llvm.experimental.noalias.scope.decl(metadata !118)
  call void @llvm.memcpy.p0.p0.i64(ptr align 64 %to, ptr align 64 dereferenceable(71488) %_10, i64 71488, i1 false)
  call void @llvm.lifetime.end.p0(i64 71488, ptr %_10)
  br label %bb21
bb2:
  call void @llvm.lifetime.start.p0(i64 71488, ptr %_12)
  call void @"<fastp::curve::Work as core::default::Default>::default"(ptr noalias nocapture noundef sret([71488 x i8]) align 64 dereferenceable(71488) %_12)
  call void @llvm.experimental.noalias.scope.decl(metadata !121)
  call void @llvm.memcpy.p0.p0.i64(ptr align 64 %to, ptr align 64 dereferenceable(71488) %_12, i64 71488, i1 false)
  call void @llvm.lifetime.end.p0(i64 71488, ptr %_12)
  br label %bb21
bb22:
  %_0.sroa.0.0 = phi i64 [ 0, %bb21 ], [ %0, %bb6 ]
  ret i64 %_0.sroa.0.0
bb21:
  br label %bb22
}
define internal noundef i64 @"fastp::curve::driver::small::<66>"(i64 noundef %kind, ptr noundef %from, i64 noundef %n, ptr noundef %to) unnamed_addr #1 {
start:
  %_14.sroa.8 = alloca [7 x i8], align 1
  %_13 = alloca [40 x i8], align 8
  %_12 = alloca [71488 x i8], align 64
  %_10 = alloca [71488 x i8], align 64
  %_8 = alloca [66 x i8], align 1
  switch i64 %kind, label %bb1 [
    i64 0, label %bb6
    i64 1, label %bb6
    i64 2, label %bb5
    i64 3, label %bb4
    i64 4, label %bb3
    i64 5, label %bb2
  ]
bb1:
  call void @llvm.lifetime.start.p0(i64 40, ptr %_13)
  call void @llvm.lifetime.start.p0(i64 7, ptr %_14.sroa.8)
  %_17 = udiv i64 %n, 8
  store ptr %to, ptr %_13, align 8
  %_14.sroa.4.0._13.sroa_idx = getelementptr inbounds i8, ptr %_13, i64 8
  store i64 %_17, ptr %_14.sroa.4.0._13.sroa_idx, align 8
  %_14.sroa.5.0._13.sroa_idx = getelementptr inbounds i8, ptr %_13, i64 16
  store i64 0, ptr %_14.sroa.5.0._13.sroa_idx, align 8
  %_14.sroa.6.0._13.sroa_idx = getelementptr inbounds i8, ptr %_13, i64 24
  store i64 0, ptr %_14.sroa.6.0._13.sroa_idx, align 8
  %_14.sroa.7.0._13.sroa_idx = getelementptr inbounds i8, ptr %_13, i64 32
  store i8 0, ptr %_14.sroa.7.0._13.sroa_idx, align 8
  %_14.sroa.8.0._13.sroa_idx = getelementptr inbounds i8, ptr %_13, i64 33
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_14.sroa.8.0._13.sroa_idx, ptr align 1 %_14.sroa.8, i64 7, i1 false)
  call void @llvm.lifetime.end.p0(i64 7, ptr %_14.sroa.8)
  call void @llvm.experimental.noalias.scope.decl(metadata !124)
  call void @llvm.experimental.noalias.scope.decl(metadata !127)
  call void @"<fastp::curve::Peer<66, &mut [u64]> as core::ops::drop::Drop>::drop"(ptr noalias noundef align 8 dereferenceable(40) %_13)
  call void @llvm.lifetime.end.p0(i64 40, ptr %_13)
  br label %bb21
bb6:
  %0 = call noundef i64 @"fastp::curve::driver::through::<66>"(i64 noundef %kind, ptr noundef %from, i64 noundef %n, ptr noundef %to)
  br label %bb22
bb5:
  call void @llvm.experimental.noalias.scope.decl(metadata !130)
  call void @"<fastp::system::Secret<66> as core::ops::drop::Drop>::drop"(ptr noalias noundef align 1 dereferenceable(66) %to)
  br label %bb21
bb4:
  call void @llvm.lifetime.start.p0(i64 66, ptr %_8)
  call void @"<fastp::system::Secret<66>>::zero"(ptr noalias nocapture noundef sret([66 x i8]) align 1 dereferenceable(66) %_8)
  call void @llvm.experimental.noalias.scope.decl(metadata !133)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %to, ptr align 1 dereferenceable(66) %_8, i64 66, i1 false)
  call void @llvm.lifetime.end.p0(i64 66, ptr %_8)
  br label %bb21
bb3:
  call void @llvm.lifetime.start.p0(i64 71488, ptr %_10)
  call void @"<fastp::curve::Work>::new"(ptr noalias nocapture noundef sret([71488 x i8]) align 64 dereferenceable(71488) %_10)
  call void @llvm.experimental.noalias.scope.decl(metadata !136)
  call void @llvm.memcpy.p0.p0.i64(ptr align 64 %to, ptr align 64 dereferenceable(71488) %_10, i64 71488, i1 false)
  call void @llvm.lifetime.end.p0(i64 71488, ptr %_10)
  br label %bb21
bb2:
  call void @llvm.lifetime.start.p0(i64 71488, ptr %_12)
  call void @"<fastp::curve::Work as core::default::Default>::default"(ptr noalias nocapture noundef sret([71488 x i8]) align 64 dereferenceable(71488) %_12)
  call void @llvm.experimental.noalias.scope.decl(metadata !139)
  call void @llvm.memcpy.p0.p0.i64(ptr align 64 %to, ptr align 64 dereferenceable(71488) %_12, i64 71488, i1 false)
  call void @llvm.lifetime.end.p0(i64 71488, ptr %_12)
  br label %bb21
bb22:
  %_0.sroa.0.0 = phi i64 [ 0, %bb21 ], [ %0, %bb6 ]
  ret i64 %_0.sroa.0.0
bb21:
  br label %bb22
}
define noundef i64 @small48(i64 noundef %kind, ptr noundef %from, i64 noundef %n, ptr noundef %to) unnamed_addr #2 personality ptr @rust_eh_personality {
start:
  %_0 = call noundef i64 @"fastp::curve::driver::small::<48>"(i64 noundef %kind, ptr noundef %from, i64 noundef %n, ptr noundef %to)
  br label %bb1
bb1:
  ret i64 %_0
}
define noundef i64 @small66(i64 noundef %kind, ptr noundef %from, i64 noundef %n, ptr noundef %to) unnamed_addr #2 personality ptr @rust_eh_personality {
start:
  %_0 = call noundef i64 @"fastp::curve::driver::small::<66>"(i64 noundef %kind, ptr noundef %from, i64 noundef %n, ptr noundef %to)
  br label %bb1
bb1:
  ret i64 %_0
}
define internal noundef i64 @"fastp::field::choose_set"(i8 noundef range(i8 0, 16) %kind, i32 noundef %cpu) unnamed_addr #1 {
start:
  %_28 = alloca [16 x i8], align 8
  %_21 = alloca [16 x i8], align 8
  %_15 = alloca [16 x i8], align 8
  %_5 = alloca [16 x i8], align 8
  %_4 = and i32 %cpu, 65536
  %0 = icmp eq i32 %_4, 0
  br i1 %0, label %bb13, label %bb14
bb13:
  br label %bb44
bb14:
  %_3 = zext i8 %kind to i64
  switch i64 %_3, label %bb7 [
    i64 6, label %bb8
    i64 7, label %bb8
    i64 8, label %bb11
    i64 9, label %bb10
    i64 10, label %bb12
    i64 11, label %bb12
    i64 12, label %bb9
  ]
bb44:
  %_0.sroa.0.0 = phi i64 [ 0, %bb13 ], [ 0, %bb1 ], [ 9, %bb3 ], [ 11, %bb39 ], [ 8, %bb6 ], [ 0, %bb37 ], [ %21, %bb28 ], [ 7, %bb21 ], [ %19, %bb15 ], [ 0, %bb16 ], [ %12, %bb36 ], [ 13, %bb34 ], [ 12, %bb32 ], [ %14, %bb31 ]
  ret i64 %_0.sroa.0.0
bb7:
  %_33 = and i32 %cpu, 512
  %1 = icmp eq i32 %_33, 0
  br i1 %1, label %bb38, label %bb37
bb8:
  %_20 = and i32 %cpu, 32
  %2 = icmp eq i32 %_20, 0
  br i1 %2, label %bb30, label %bb29
bb11:
  %_10 = and i32 %cpu, 256
  %3 = icmp eq i32 %_10, 0
  br i1 %3, label %bb17, label %bb18
bb10:
  %_11 = and i32 %cpu, 256
  %4 = icmp eq i32 %_11, 0
  br i1 %4, label %bb19, label %bb20
bb12:
  call void @llvm.lifetime.start.p0(i64 16, ptr %_5)
  store i64 1, ptr %_5, align 8
  %5 = getelementptr inbounds nuw i64, ptr %_5, i64 1
  store i64 2, ptr %5, align 8
  %_8 = and i32 %cpu, 262144
  %_7 = icmp ne i32 %_8, 0
  %_6 = zext i1 %_7 to i64
  br i1 true, label %bb15, label %panic2
bb9:
  %_14 = and i32 %cpu, 262144
  %6 = icmp eq i32 %_14, 0
  br i1 %6, label %bb27, label %bb26
bb30:
  %_26 = and i32 %cpu, 1024
  %7 = icmp eq i32 %_26, 0
  br i1 %7, label %bb33, label %bb32
bb29:
  call void @llvm.lifetime.start.p0(i64 16, ptr %_21)
  store i64 5, ptr %_21, align 8
  %8 = getelementptr inbounds nuw i64, ptr %_21, i64 1
  store i64 6, ptr %8, align 8
  %_24 = and i32 %cpu, 128
  %_23 = icmp ne i32 %_24, 0
  %_22 = zext i1 %_23 to i64
  br i1 true, label %bb31, label %panic1
bb33:
  %_27 = and i32 %cpu, 64
  %9 = icmp eq i32 %_27, 0
  br i1 %9, label %bb35, label %bb34
bb32:
  br label %bb44
bb35:
  call void @llvm.lifetime.start.p0(i64 16, ptr %_28)
  store i64 10, ptr %_28, align 8
  %10 = getelementptr inbounds nuw i64, ptr %_28, i64 1
  store i64 4, ptr %10, align 8
  %_31 = and i32 %cpu, 8192
  %_30 = icmp ne i32 %_31, 0
  %_29 = zext i1 %_30 to i64
  br i1 true, label %bb36, label %panic
bb34:
  br label %bb44
bb36:
  %11 = getelementptr inbounds nuw i64, ptr %_28, i64 %_29
  %12 = load i64, ptr %11, align 8, !noundef !9
  call void @llvm.lifetime.end.p0(i64 16, ptr %_28)
  br label %bb44
panic:
  call void @_ZN4core9panicking18panic_bounds_check17hfa2ac8420ad021dcE(i64 noundef %_29, i64 noundef 2, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_64f99bf657ab3ea62beec0f0f67ca934) #13
  unreachable
bb31:
  %13 = getelementptr inbounds nuw i64, ptr %_21, i64 %_22
  %14 = load i64, ptr %13, align 8, !noundef !9
  call void @llvm.lifetime.end.p0(i64 16, ptr %_21)
  br label %bb44
panic1:
  call void @_ZN4core9panicking18panic_bounds_check17hfa2ac8420ad021dcE(i64 noundef %_22, i64 noundef 2, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_afb2bc934e0727f53b1cfbd0d014ea71) #13
  unreachable
bb17:
  br label %bb16
bb18:
  %_12 = and i32 %cpu, 262144
  %15 = icmp eq i32 %_12, 0
  br i1 %15, label %bb23, label %bb22
bb16:
  br label %bb44
bb23:
  br label %bb2
bb22:
  br label %bb21
bb2:
  call void @llvm.lifetime.start.p0(i64 16, ptr %_15)
  store i64 14, ptr %_15, align 8
  %16 = getelementptr inbounds nuw i64, ptr %_15, i64 1
  store i64 3, ptr %16, align 8
  %_18 = and i32 %cpu, 128
  %_17 = icmp ne i32 %_18, 0
  %_16 = zext i1 %_17 to i64
  br i1 true, label %bb28, label %panic3
bb21:
  br label %bb44
bb19:
  br label %bb16
bb20:
  %_13 = and i32 %cpu, 262144
  %17 = icmp eq i32 %_13, 0
  br i1 %17, label %bb25, label %bb24
bb25:
  br label %bb2
bb24:
  br label %bb21
bb15:
  %18 = getelementptr inbounds nuw i64, ptr %_5, i64 %_6
  %19 = load i64, ptr %18, align 8, !noundef !9
  call void @llvm.lifetime.end.p0(i64 16, ptr %_5)
  br label %bb44
panic2:
  call void @_ZN4core9panicking18panic_bounds_check17hfa2ac8420ad021dcE(i64 noundef %_6, i64 noundef 2, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_a49483133a2625e14535382d6ac801ed) #13
  unreachable
bb27:
  br label %bb2
bb26:
  br label %bb21
bb28:
  %20 = getelementptr inbounds nuw i64, ptr %_15, i64 %_16
  %21 = load i64, ptr %20, align 8, !noundef !9
  call void @llvm.lifetime.end.p0(i64 16, ptr %_15)
  br label %bb44
panic3:
  call void @_ZN4core9panicking18panic_bounds_check17hfa2ac8420ad021dcE(i64 noundef %_16, i64 noundef 2, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_a4af80abdcadab71c4f79593bcea4d87) #13
  unreachable
bb38:
  switch i64 %_3, label %bb1 [
    i64 2, label %bb6
    i64 3, label %bb6
    i64 4, label %bb5
    i64 5, label %bb4
  ]
bb37:
  br label %bb44
bb1:
  br label %bb44
bb6:
  br label %bb44
bb5:
  %_34 = and i32 %cpu, 256
  %22 = icmp eq i32 %_34, 0
  br i1 %22, label %bb41, label %bb40
bb4:
  %_35 = and i32 %cpu, 256
  %23 = icmp eq i32 %_35, 0
  br i1 %23, label %bb43, label %bb42
bb41:
  br label %bb3
bb40:
  br label %bb39
bb3:
  br label %bb44
bb39:
  br label %bb44
bb43:
  br label %bb3
bb42:
  br label %bb39
}
define internal void @"<fastp::field::Field>::choose"(ptr dead_on_unwind noalias nocapture noundef writable sret([72 x i8]) align 8 dereferenceable(72) %_0, i64 noundef %bits, i32 noundef %cpu) unnamed_addr #1 {
start:
  %has = and i32 %cpu, 35
  %_6 = and i32 %has, 1
  %ifma = icmp ne i32 %_6, 0
  %_8 = and i32 %has, 2
  %mulx = icmp ne i32 %_8, 0
  %_10 = and i32 %has, 32
  %avx2 = icmp ne i32 %_10, 0
  %0 = icmp eq i64 %bits, 384
  br i1 %0, label %bb4, label %bb3
bb4:
  br i1 %ifma, label %bb5, label %bb1
bb3:
  br i1 %ifma, label %bb18, label %bb2
bb1:
  br i1 %mulx, label %bb8, label %bb10
bb5:
  %_20 = and i32 %cpu, 16384
  %1 = icmp eq i32 %_20, 0
  br i1 %1, label %bb7, label %bb6
bb10:
  br i1 false, label %bb12, label %bb14
bb8:
  br i1 %avx2, label %bb9, label %bb11
bb14:
  br label %bb29
bb12:
  br i1 false, label %bb13, label %bb15
bb29:
  %_35.sroa.0.0 = phi i64 [ 24, %bb7 ], [ 24, %bb6 ], [ 22, %bb9 ], [ 22, %bb11 ], [ 30, %bb13 ], [ 30, %bb17 ], [ 22, %bb16 ], [ 21, %bb14 ], [ 24, %bb20 ], [ 24, %bb19 ], [ 22, %bb22 ], [ 22, %bb24 ], [ 29, %bb26 ], [ 29, %bb28 ], [ 21, %bb27 ]
  %_34.sroa.0.0 = phi i64 [ 8, %bb7 ], [ 8, %bb6 ], [ 4, %bb9 ], [ 4, %bb11 ], [ 8, %bb13 ], [ 8, %bb17 ], [ 8, %bb16 ], [ 4, %bb14 ], [ 8, %bb20 ], [ 8, %bb19 ], [ 4, %bb22 ], [ 4, %bb24 ], [ 8, %bb26 ], [ 8, %bb28 ], [ 4, %bb27 ]
  %_33.sroa.0.0 = phi i64 [ 16, %bb7 ], [ 16, %bb6 ], [ 16, %bb9 ], [ 12, %bb11 ], [ 16, %bb13 ], [ 16, %bb17 ], [ 12, %bb16 ], [ 12, %bb14 ], [ 22, %bb20 ], [ 22, %bb19 ], [ 18, %bb22 ], [ 18, %bb24 ], [ 18, %bb26 ], [ 18, %bb28 ], [ 18, %bb27 ]
  %_32.sroa.0.0 = phi i64 [ 1, %bb7 ], [ 1, %bb6 ], [ 1, %bb9 ], [ 6, %bb11 ], [ 8, %bb13 ], [ 8, %bb17 ], [ 6, %bb16 ], [ 6, %bb14 ], [ 1, %bb20 ], [ 1, %bb19 ], [ 1, %bb22 ], [ 12, %bb24 ], [ 9, %bb26 ], [ 9, %bb28 ], [ 9, %bb27 ]
  %_31.sroa.0.0 = phi i8 [ 6, %bb7 ], [ 13, %bb6 ], [ 4, %bb9 ], [ 2, %bb11 ], [ 10, %bb13 ], [ 8, %bb17 ], [ 12, %bb16 ], [ 0, %bb14 ], [ 7, %bb20 ], [ 14, %bb19 ], [ 5, %bb22 ], [ 3, %bb24 ], [ 11, %bb26 ], [ 9, %bb28 ], [ 1, %bb27 ]
  %_26 = mul i64 129, %bits
  %_25 = sub i64 %_26, 110
  call void @llvm.experimental.noalias.scope.decl(metadata !142)
  %d.i2 = udiv i64 %_25, 56
  %r.i3 = urem i64 %_25, 56
  %_6.i4 = icmp ugt i64 %r.i3, 0
  br i1 %_6.i4, label %bb3.i6, label %bb4.i5
bb4.i5:
  br label %"_ZN4core3num23_$LT$impl$u20$usize$GT$8div_ceil17ha9820d06cea317e5E.exit7"
bb3.i6:
  %2 = add i64 %d.i2, 1
  br label %"_ZN4core3num23_$LT$impl$u20$usize$GT$8div_ceil17ha9820d06cea317e5E.exit7"
"_ZN4core3num23_$LT$impl$u20$usize$GT$8div_ceil17ha9820d06cea317e5E.exit7":
  %_0.i1.sroa.0.0 = phi i64 [ %2, %bb3.i6 ], [ %d.i2, %bb4.i5 ]
  call void @llvm.experimental.noalias.scope.decl(metadata !145)
  %d.i = udiv i64 %_0.i1.sroa.0.0, 60
  %r.i = urem i64 %_0.i1.sroa.0.0, 60
  %_6.i = icmp ugt i64 %r.i, 0
  br i1 %_6.i, label %bb3.i, label %bb4.i
bb4.i:
  br label %"_ZN4core3num23_$LT$impl$u20$usize$GT$8div_ceil17ha9820d06cea317e5E.exit"
bb3.i:
  %3 = add i64 %d.i, 1
  br label %"_ZN4core3num23_$LT$impl$u20$usize$GT$8div_ceil17ha9820d06cea317e5E.exit"
"_ZN4core3num23_$LT$impl$u20$usize$GT$8div_ceil17ha9820d06cea317e5E.exit":
  %_0.i.sroa.0.0 = phi i64 [ %3, %bb3.i ], [ %d.i, %bb4.i ]
  %_29 = add i64 %bits, 6
  %_28 = udiv i64 %_29, 60
  %_27 = add i64 %_28, 1
  %_30 = call noundef i64 @"fastp::field::choose_set"(i8 noundef %_31.sroa.0.0, i32 noundef %cpu)
  %4 = getelementptr inbounds i8, ptr %_0, i64 64
  store i8 %_31.sroa.0.0, ptr %4, align 8
  store i64 %_32.sroa.0.0, ptr %_0, align 8
  %5 = getelementptr inbounds i8, ptr %_0, i64 8
  store i64 %_33.sroa.0.0, ptr %5, align 8
  %6 = getelementptr inbounds i8, ptr %_0, i64 16
  store i64 %_34.sroa.0.0, ptr %6, align 8
  %7 = getelementptr inbounds i8, ptr %_0, i64 24
  store i64 %_35.sroa.0.0, ptr %7, align 8
  %8 = getelementptr inbounds i8, ptr %_0, i64 32
  store i64 %bits, ptr %8, align 8
  %9 = getelementptr inbounds i8, ptr %_0, i64 40
  store i64 %_27, ptr %9, align 8
  %10 = getelementptr inbounds i8, ptr %_0, i64 48
  store i64 %_0.i.sroa.0.0, ptr %10, align 8
  %11 = getelementptr inbounds i8, ptr %_0, i64 56
  store i64 %_30, ptr %11, align 8
  ret void
bb15:
  %_21 = and i32 %cpu, 256
  %12 = icmp eq i32 %_21, 0
  br i1 %12, label %bb17, label %bb16
bb13:
  br label %bb29
bb17:
  br label %bb29
bb16:
  br label %bb29
bb11:
  br label %bb29
bb9:
  br label %bb29
bb7:
  br label %bb29
bb6:
  br label %bb29
bb2:
  br i1 %mulx, label %bb21, label %bb23
bb18:
  %_22 = and i32 %cpu, 16384
  %13 = icmp eq i32 %_22, 0
  br i1 %13, label %bb20, label %bb19
bb23:
  br i1 false, label %bb25, label %bb27
bb21:
  br i1 %avx2, label %bb22, label %bb24
bb27:
  br label %bb29
bb25:
  br i1 false, label %bb26, label %bb28
bb28:
  br label %bb29
bb26:
  br label %bb29
bb24:
  br label %bb29
bb22:
  br label %bb29
bb20:
  br label %bb29
bb19:
  br label %bb29
}
define internal void @"fastp::system::wipe::<u8>"(ptr noalias noundef nonnull align 1 %x.0, i64 noundef %x.1) unnamed_addr #1 {
start:
  call void @llvm.experimental.noalias.scope.decl(metadata !148)
  call void @llvm.experimental.noalias.scope.decl(metadata !151)
  %0 = getelementptr inbounds nuw i8, ptr %x.0, i64 %x.1
  br label %bb1.i
bb1.i:
  %iter.i.sroa.0.0 = phi ptr [ %x.0, %start ], [ %iter.i.sroa.0.1, %bb4.i ]
  call void @llvm.experimental.noalias.scope.decl(metadata !154)
  %_7.i.i = icmp eq ptr %iter.i.sroa.0.0, %0
  br i1 %_7.i.i, label %bb5.i.i, label %bb6.i.i
bb6.i.i:
  %_20.i.i = getelementptr inbounds nuw i8, ptr %iter.i.sroa.0.0, i64 1
  br label %"<core::slice::iter::IterMut<u8> as core::iter::traits::iterator::Iterator>::next.exit.i"
bb5.i.i:
  br label %"<core::slice::iter::IterMut<u8> as core::iter::traits::iterator::Iterator>::next.exit.i"
"<core::slice::iter::IterMut<u8> as core::iter::traits::iterator::Iterator>::next.exit.i":
  %_0.i.i.sroa.0.0 = phi ptr [ null, %bb5.i.i ], [ %iter.i.sroa.0.0, %bb6.i.i ]
  %iter.i.sroa.0.1 = phi ptr [ %iter.i.sroa.0.0, %bb5.i.i ], [ %_20.i.i, %bb6.i.i ]
  %1 = ptrtoint ptr %_0.i.i.sroa.0.0 to i64
  %2 = icmp eq i64 %1, 0
  %_7.i = select i1 %2, i64 0, i64 1
  %3 = trunc nuw i64 %_7.i to i1
  br i1 %3, label %bb4.i, label %"<[u8] as core::slice::specialize::SpecFill<u8>>::spec_fill.exit"
bb4.i:
  %4 = icmp ne ptr %_0.i.i.sroa.0.0, null
  call void @llvm.assume(i1 %4)
  store i8 0, ptr %_0.i.i.sroa.0.0, align 1
  br label %bb1.i
"<[u8] as core::slice::specialize::SpecFill<u8>>::spec_fill.exit":
  call void @"fastp::arch::escape::<u8>"(ptr noalias noundef nonnull align 1 %x.0, i64 noundef %x.1)
  ret void
}
define internal void @"fastp::system::wipe::<u64>"(ptr noalias noundef nonnull align 8 %x.0, i64 noundef %x.1) unnamed_addr #1 {
start:
  call void @llvm.experimental.noalias.scope.decl(metadata !157)
  call void @llvm.experimental.noalias.scope.decl(metadata !160)
  %0 = getelementptr inbounds nuw i64, ptr %x.0, i64 %x.1
  br label %bb1.i
bb1.i:
  %iter.i.sroa.0.0 = phi ptr [ %x.0, %start ], [ %iter.i.sroa.0.1, %bb4.i ]
  call void @llvm.experimental.noalias.scope.decl(metadata !163)
  %_7.i.i = icmp eq ptr %iter.i.sroa.0.0, %0
  br i1 %_7.i.i, label %bb5.i.i, label %bb6.i.i
bb6.i.i:
  %_20.i.i = getelementptr inbounds nuw i64, ptr %iter.i.sroa.0.0, i64 1
  br label %"<core::slice::iter::IterMut<u64> as core::iter::traits::iterator::Iterator>::next.exit.i"
bb5.i.i:
  br label %"<core::slice::iter::IterMut<u64> as core::iter::traits::iterator::Iterator>::next.exit.i"
"<core::slice::iter::IterMut<u64> as core::iter::traits::iterator::Iterator>::next.exit.i":
  %_0.i.i.sroa.0.0 = phi ptr [ null, %bb5.i.i ], [ %iter.i.sroa.0.0, %bb6.i.i ]
  %iter.i.sroa.0.1 = phi ptr [ %iter.i.sroa.0.0, %bb5.i.i ], [ %_20.i.i, %bb6.i.i ]
  %1 = ptrtoint ptr %_0.i.i.sroa.0.0 to i64
  %2 = icmp eq i64 %1, 0
  %_7.i = select i1 %2, i64 0, i64 1
  %3 = trunc nuw i64 %_7.i to i1
  br i1 %3, label %bb4.i, label %"<[u64] as core::slice::specialize::SpecFill<u64>>::spec_fill.exit"
bb4.i:
  %4 = icmp ne ptr %_0.i.i.sroa.0.0, null
  call void @llvm.assume(i1 %4)
  store i64 0, ptr %_0.i.i.sroa.0.0, align 8
  br label %bb1.i
"<[u64] as core::slice::specialize::SpecFill<u64>>::spec_fill.exit":
  call void @"fastp::arch::escape::<u64>"(ptr noalias noundef nonnull align 8 %x.0, i64 noundef %x.1)
  ret void
}
define internal void @"<fastp::system::Secret<48>>::zero"(ptr dead_on_unwind noalias nocapture noundef writable sret([48 x i8]) align 1 dereferenceable(48) %_0) unnamed_addr #1 {
start:
  %_1 = alloca [48 x i8], align 1
  call void @llvm.lifetime.start.p0(i64 48, ptr %_1)
  call void @llvm.memset.p0.i64(ptr align 1 %_1, i8 0, i64 48, i1 false)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_0, ptr align 1 %_1, i64 48, i1 false)
  call void @llvm.lifetime.end.p0(i64 48, ptr %_1)
  ret void
}
define internal void @"<fastp::system::Secret<66>>::zero"(ptr dead_on_unwind noalias nocapture noundef writable sret([66 x i8]) align 1 dereferenceable(66) %_0) unnamed_addr #1 {
start:
  %_1 = alloca [66 x i8], align 1
  call void @llvm.lifetime.start.p0(i64 66, ptr %_1)
  call void @llvm.memset.p0.i64(ptr align 1 %_1, i8 0, i64 66, i1 false)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_0, ptr align 1 %_1, i64 66, i1 false)
  call void @llvm.lifetime.end.p0(i64 66, ptr %_1)
  ret void
}
define internal void @"<fastp::system::Secret<48> as core::ops::drop::Drop>::drop"(ptr noalias noundef align 1 dereferenceable(48) %self) unnamed_addr #1 {
start:
  call void @"fastp::system::wipe::<u8>"(ptr noalias noundef nonnull align 1 %self, i64 noundef 48)
  ret void
}
define internal void @"<fastp::system::Secret<66> as core::ops::drop::Drop>::drop"(ptr noalias noundef align 1 dereferenceable(66) %self) unnamed_addr #1 {
start:
  call void @"fastp::system::wipe::<u8>"(ptr noalias noundef nonnull align 1 %self, i64 noundef 66)
  ret void
}
define internal noundef i32 @"<fastp::system::Cpu>::detect"() unnamed_addr #1 {
start:
  %_1 = call noundef i32 @"fastp::arch::detect"()
  ret i32 %_1
}
define internal noundef i32 @"<fastp::system::Cpu>::only"(i32 noundef %self, i32 noundef %mask) unnamed_addr #1 {
start:
  %_8 = or i32 %mask, 8
  %_7 = or i32 %_8, 16
  %_6 = or i32 %_7, 4096
  %_5 = or i32 %_6, 512
  %_3 = and i32 %self, %_5
  ret i32 %_3
}
define internal noundef i32 @"<fastp::system::Cpu>::prefer"(i32 noundef %self, i32 noundef %bits) unnamed_addr #1 {
start:
  %_8 = and i32 %self, 4
  %0 = icmp eq i32 %_8, 0
  br i1 %0, label %bb1, label %bb2
bb1:
  br label %bb3
bb2:
  br label %bb3
bb3:
  %_7.sroa.0.0 = phi i32 [ 26336, %bb1 ], [ 0, %bb2 ]
  %_6 = or i32 %_7.sroa.0.0, 256
  %_5 = and i32 %bits, %_6
  %_3 = or i32 %self, %_5
  ret i32 %_3
}
define internal void @"fastp::arch::escape::<u8>"(ptr noalias noundef nonnull align 1 %x.0, i64 noundef %x.1) unnamed_addr #1 {
start:
  call void @llvm.experimental.noalias.scope.decl(metadata !166)
  call void asm sideeffect inteldialect "/* ${0:q} */", "r,~{memory}"(ptr %x.0), !srcloc !169
  ret void
}
define internal void @"fastp::arch::escape::<u64>"(ptr noalias noundef nonnull align 8 %x.0, i64 noundef %x.1) unnamed_addr #1 {
start:
  call void @llvm.experimental.noalias.scope.decl(metadata !170)
  call void asm sideeffect inteldialect "/* ${0:q} */", "r,~{memory}"(ptr %x.0), !srcloc !169
  ret void
}
define internal noundef i32 @"fastp::arch::detect"() unnamed_addr #1 personality ptr @rust_eh_personality {
start:
  %all = alloca [88 x i8], align 4
  call void @llvm.experimental.noalias.scope.decl(metadata !173)
  %0 = call { i32, i32, i32, i32 } asm sideeffect inteldialect "mov ${0:q}, rbx\0Acpuid\0Axchg ${0:q}, rbx", "=&r,=&{ax},=&{cx},=&{dx},1,2,~{memory}"(i32 0, i32 0), !noalias !173, !srcloc !176
  %1 = extractvalue { i32, i32, i32, i32 } %0, 0
  %2 = extractvalue { i32, i32, i32, i32 } %0, 1
  call void @llvm.experimental.noalias.scope.decl(metadata !177)
  %3 = call { i32, i32, i32, i32 } asm sideeffect inteldialect "mov ${0:q}, rbx\0Acpuid\0Axchg ${0:q}, rbx", "=&r,=&{ax},=&{cx},=&{dx},1,2,~{memory}"(i32 1, i32 0), !noalias !177, !srcloc !176
  %4 = extractvalue { i32, i32, i32, i32 } %3, 1
  %5 = extractvalue { i32, i32, i32, i32 } %3, 2
  %_4 = icmp ult i32 %2, 7
  br i1 %_4, label %bb7, label %bb3
bb3:
  %_8 = zext i32 %5 to i64
  call void @llvm.experimental.noalias.scope.decl(metadata !180)
  call void @llvm.experimental.noalias.scope.decl(metadata !183)
  call void @llvm.experimental.noalias.scope.decl(metadata !186)
  call void @llvm.experimental.noalias.scope.decl(metadata !189)
  br i1 false, label %bb4.i.i, label %bb5.i.i
bb5.i.i:
  br label %bb10.i.i
bb4.i.i:
  br label %"fastp::arch::detect::{closure#0}.exit"
bb10.i.i:
  %acc.i.i.sroa.0.0 = phi i8 [ 1, %bb5.i.i ], [ %8, %bb13.i.i ]
  %i.i.i.sroa.0.0 = phi i64 [ 0, %bb5.i.i ], [ %_28.i.i, %bb13.i.i ]
  %_22.i.i = trunc nuw i8 %acc.i.i.sroa.0.0 to i1
  %_38.i.i = getelementptr inbounds nuw i32, ptr @alloc_6286e7f154f296b019d9cdb0d4c0e022, i64 %i.i.i.sroa.0.0
  call void @llvm.experimental.noalias.scope.decl(metadata !192)
  call void @llvm.experimental.noalias.scope.decl(metadata !195)
  call void @llvm.experimental.noalias.scope.decl(metadata !197)
  %other1.i.i298 = load i32, ptr %_38.i.i, align 4, !alias.scope !200, !noalias !192, !noundef !9
  %6 = and i32 %other1.i.i298, 63
  %7 = zext i32 %6 to i64
  %_0.i.i300 = lshr i64 %_8, %7
  %_5.i301 = and i64 %_0.i.i300, 1
  %_4.i302 = icmp eq i64 %_5.i301, 1
  %_0.i303 = and i1 %_22.i.i, %_4.i302
  %8 = zext i1 %_0.i303 to i8
  %_28.i.i = add nuw i64 %i.i.i.sroa.0.0, 1
  %_30.i.i = icmp eq i64 %_28.i.i, 2
  br i1 %_30.i.i, label %bb12.i.i, label %bb13.i.i
bb13.i.i:
  br label %bb10.i.i
bb12.i.i:
  %9 = zext i1 %_0.i303 to i8
  br label %"fastp::arch::detect::{closure#0}.exit"
"fastp::arch::detect::{closure#0}.exit":
  %_0.i.i.sroa.0.0 = phi i8 [ 1, %bb4.i.i ], [ %9, %bb12.i.i ]
  %10 = trunc nuw i8 %_0.i.i.sroa.0.0 to i1
  br i1 %10, label %bb5, label %bb6
bb7:
  br label %bb20
bb6:
  br label %bb7
bb5:
  call void @llvm.experimental.noalias.scope.decl(metadata !201)
  %11 = call { i32, i32, i32, i32 } asm sideeffect inteldialect "mov ${0:q}, rbx\0Acpuid\0Axchg ${0:q}, rbx", "=&r,=&{ax},=&{cx},=&{dx},1,2,~{memory}"(i32 7, i32 0), !noalias !201, !srcloc !176
  %12 = extractvalue { i32, i32, i32, i32 } %11, 0
  %13 = extractvalue { i32, i32, i32, i32 } %11, 2
  %_2.i = call noundef i64 @llvm.x86.xgetbv(i32 noundef 0) #9
  %b = zext i32 %12 to i64
  call void @llvm.experimental.noalias.scope.decl(metadata !204)
  call void @llvm.experimental.noalias.scope.decl(metadata !207)
  call void @llvm.experimental.noalias.scope.decl(metadata !210)
  call void @llvm.experimental.noalias.scope.decl(metadata !213)
  br i1 false, label %bb4.i.i59, label %bb5.i.i42
bb5.i.i42:
  br label %bb10.i.i46
bb4.i.i59:
  br label %"fastp::arch::detect::{closure#0}.exit60"
bb10.i.i46:
  %acc.i.i28.sroa.0.0 = phi i8 [ 1, %bb5.i.i42 ], [ %16, %bb13.i.i57 ]
  %i.i.i27.sroa.0.0 = phi i64 [ 0, %bb5.i.i42 ], [ %_28.i.i53, %bb13.i.i57 ]
  %_22.i.i47 = trunc nuw i8 %acc.i.i28.sroa.0.0 to i1
  %_38.i.i50 = getelementptr inbounds nuw i32, ptr @alloc_fee8f9451f4957e1f9c91846d5d186b4, i64 %i.i.i27.sroa.0.0
  call void @llvm.experimental.noalias.scope.decl(metadata !216)
  call void @llvm.experimental.noalias.scope.decl(metadata !219)
  call void @llvm.experimental.noalias.scope.decl(metadata !221)
  %other1.i.i290 = load i32, ptr %_38.i.i50, align 4, !alias.scope !224, !noalias !216, !noundef !9
  %14 = and i32 %other1.i.i290, 63
  %15 = zext i32 %14 to i64
  %_0.i.i292 = lshr i64 %_2.i, %15
  %_5.i293 = and i64 %_0.i.i292, 1
  %_4.i294 = icmp eq i64 %_5.i293, 1
  %_0.i295 = and i1 %_22.i.i47, %_4.i294
  %16 = zext i1 %_0.i295 to i8
  %_28.i.i53 = add nuw i64 %i.i.i27.sroa.0.0, 1
  %_30.i.i56 = icmp eq i64 %_28.i.i53, 2
  br i1 %_30.i.i56, label %bb12.i.i58, label %bb13.i.i57
bb13.i.i57:
  br label %bb10.i.i46
bb12.i.i58:
  %17 = zext i1 %_0.i295 to i8
  br label %"fastp::arch::detect::{closure#0}.exit60"
"fastp::arch::detect::{closure#0}.exit60":
  %_0.i.i31.sroa.0.0 = phi i8 [ 1, %bb4.i.i59 ], [ %17, %bb12.i.i58 ]
  %18 = trunc nuw i8 %_0.i.i31.sroa.0.0 to i1
  call void @llvm.experimental.noalias.scope.decl(metadata !225)
  call void @llvm.experimental.noalias.scope.decl(metadata !228)
  call void @llvm.experimental.noalias.scope.decl(metadata !231)
  call void @llvm.experimental.noalias.scope.decl(metadata !234)
  br i1 false, label %bb4.i.i97, label %bb5.i.i80
bb5.i.i80:
  br label %bb10.i.i84
bb4.i.i97:
  br label %"fastp::arch::detect::{closure#0}.exit98"
bb10.i.i84:
  %acc.i.i66.sroa.0.0 = phi i8 [ 1, %bb5.i.i80 ], [ %21, %bb13.i.i95 ]
  %i.i.i65.sroa.0.0 = phi i64 [ 0, %bb5.i.i80 ], [ %_28.i.i91, %bb13.i.i95 ]
  %_22.i.i85 = trunc nuw i8 %acc.i.i66.sroa.0.0 to i1
  %_38.i.i88 = getelementptr inbounds nuw i32, ptr @alloc_e1c2e510a97abe318c7860f877f17b8c, i64 %i.i.i65.sroa.0.0
  call void @llvm.experimental.noalias.scope.decl(metadata !237)
  call void @llvm.experimental.noalias.scope.decl(metadata !240)
  call void @llvm.experimental.noalias.scope.decl(metadata !242)
  %other1.i.i282 = load i32, ptr %_38.i.i88, align 4, !alias.scope !245, !noalias !237, !noundef !9
  %19 = and i32 %other1.i.i282, 63
  %20 = zext i32 %19 to i64
  %_0.i.i284 = lshr i64 %b, %20
  %_5.i285 = and i64 %_0.i.i284, 1
  %_4.i286 = icmp eq i64 %_5.i285, 1
  %_0.i287 = and i1 %_22.i.i85, %_4.i286
  %21 = zext i1 %_0.i287 to i8
  %_28.i.i91 = add nuw i64 %i.i.i65.sroa.0.0, 1
  %_30.i.i94 = icmp eq i64 %_28.i.i91, 4
  br i1 %_30.i.i94, label %bb12.i.i96, label %bb13.i.i95
bb13.i.i95:
  br label %bb10.i.i84
bb12.i.i96:
  %22 = zext i1 %_0.i287 to i8
  br label %"fastp::arch::detect::{closure#0}.exit98"
"fastp::arch::detect::{closure#0}.exit98":
  %_0.i.i69.sroa.0.0 = phi i8 [ 1, %bb4.i.i97 ], [ %22, %bb12.i.i96 ]
  %23 = trunc nuw i8 %_0.i.i69.sroa.0.0 to i1
  %mulx = and i1 %18, %23
  call void @llvm.experimental.noalias.scope.decl(metadata !246)
  call void @llvm.experimental.noalias.scope.decl(metadata !249)
  call void @llvm.experimental.noalias.scope.decl(metadata !252)
  call void @llvm.experimental.noalias.scope.decl(metadata !255)
  br i1 false, label %bb4.i.i135, label %bb5.i.i118
bb5.i.i118:
  br label %bb10.i.i122
bb4.i.i135:
  br label %"fastp::arch::detect::{closure#0}.exit136"
bb10.i.i122:
  %acc.i.i104.sroa.0.0 = phi i8 [ 1, %bb5.i.i118 ], [ %26, %bb13.i.i133 ]
  %i.i.i103.sroa.0.0 = phi i64 [ 0, %bb5.i.i118 ], [ %_28.i.i129, %bb13.i.i133 ]
  %_22.i.i123 = trunc nuw i8 %acc.i.i104.sroa.0.0 to i1
  %_38.i.i126 = getelementptr inbounds nuw i32, ptr @alloc_2a9bddbdfff31f68a84464b6f201fa03, i64 %i.i.i103.sroa.0.0
  call void @llvm.experimental.noalias.scope.decl(metadata !258)
  call void @llvm.experimental.noalias.scope.decl(metadata !261)
  call void @llvm.experimental.noalias.scope.decl(metadata !263)
  %other1.i.i274 = load i32, ptr %_38.i.i126, align 4, !alias.scope !266, !noalias !258, !noundef !9
  %24 = and i32 %other1.i.i274, 63
  %25 = zext i32 %24 to i64
  %_0.i.i276 = lshr i64 %_2.i, %25
  %_5.i277 = and i64 %_0.i.i276, 1
  %_4.i278 = icmp eq i64 %_5.i277, 1
  %_0.i279 = and i1 %_22.i.i123, %_4.i278
  %26 = zext i1 %_0.i279 to i8
  %_28.i.i129 = add nuw i64 %i.i.i103.sroa.0.0, 1
  %_30.i.i132 = icmp eq i64 %_28.i.i129, 5
  br i1 %_30.i.i132, label %bb12.i.i134, label %bb13.i.i133
bb13.i.i133:
  br label %bb10.i.i122
bb12.i.i134:
  %27 = zext i1 %_0.i279 to i8
  br label %"fastp::arch::detect::{closure#0}.exit136"
"fastp::arch::detect::{closure#0}.exit136":
  %_0.i.i107.sroa.0.0 = phi i8 [ 1, %bb4.i.i135 ], [ %27, %bb12.i.i134 ]
  %28 = trunc nuw i8 %_0.i.i107.sroa.0.0 to i1
  call void @llvm.experimental.noalias.scope.decl(metadata !267)
  call void @llvm.experimental.noalias.scope.decl(metadata !270)
  call void @llvm.experimental.noalias.scope.decl(metadata !273)
  call void @llvm.experimental.noalias.scope.decl(metadata !276)
  br i1 false, label %bb4.i.i173, label %bb5.i.i156
bb5.i.i156:
  br label %bb10.i.i160
bb4.i.i173:
  br label %"fastp::arch::detect::{closure#0}.exit174"
bb10.i.i160:
  %acc.i.i142.sroa.0.0 = phi i8 [ 1, %bb5.i.i156 ], [ %31, %bb13.i.i171 ]
  %i.i.i141.sroa.0.0 = phi i64 [ 0, %bb5.i.i156 ], [ %_28.i.i167, %bb13.i.i171 ]
  %_22.i.i161 = trunc nuw i8 %acc.i.i142.sroa.0.0 to i1
  %_38.i.i164 = getelementptr inbounds nuw i32, ptr @alloc_2a0c668b6eef71bc54eb7bdc85420a17, i64 %i.i.i141.sroa.0.0
  call void @llvm.experimental.noalias.scope.decl(metadata !279)
  call void @llvm.experimental.noalias.scope.decl(metadata !282)
  call void @llvm.experimental.noalias.scope.decl(metadata !284)
  %other1.i.i266 = load i32, ptr %_38.i.i164, align 4, !alias.scope !287, !noalias !279, !noundef !9
  %29 = and i32 %other1.i.i266, 63
  %30 = zext i32 %29 to i64
  %_0.i.i268 = lshr i64 %b, %30
  %_5.i269 = and i64 %_0.i.i268, 1
  %_4.i270 = icmp eq i64 %_5.i269, 1
  %_0.i271 = and i1 %_22.i.i161, %_4.i270
  %31 = zext i1 %_0.i271 to i8
  %_28.i.i167 = add nuw i64 %i.i.i141.sroa.0.0, 1
  %_30.i.i170 = icmp eq i64 %_28.i.i167, 1
  br i1 %_30.i.i170, label %bb12.i.i172, label %bb13.i.i171
bb13.i.i171:
  br label %bb10.i.i160
bb12.i.i172:
  %32 = zext i1 %_0.i271 to i8
  br label %"fastp::arch::detect::{closure#0}.exit174"
"fastp::arch::detect::{closure#0}.exit174":
  %_0.i.i145.sroa.0.0 = phi i8 [ 1, %bb4.i.i173 ], [ %32, %bb12.i.i172 ]
  %33 = trunc nuw i8 %_0.i.i145.sroa.0.0 to i1
  %avx512 = and i1 %28, %33
  %_33 = and i1 %mulx, %avx512
  call void @llvm.experimental.noalias.scope.decl(metadata !288)
  call void @llvm.experimental.noalias.scope.decl(metadata !291)
  call void @llvm.experimental.noalias.scope.decl(metadata !294)
  call void @llvm.experimental.noalias.scope.decl(metadata !297)
  br i1 false, label %bb4.i.i211, label %bb5.i.i194
bb5.i.i194:
  br label %bb10.i.i198
bb4.i.i211:
  br label %"fastp::arch::detect::{closure#0}.exit212"
bb10.i.i198:
  %acc.i.i180.sroa.0.0 = phi i8 [ 1, %bb5.i.i194 ], [ %36, %bb13.i.i209 ]
  %i.i.i179.sroa.0.0 = phi i64 [ 0, %bb5.i.i194 ], [ %_28.i.i205, %bb13.i.i209 ]
  %_22.i.i199 = trunc nuw i8 %acc.i.i180.sroa.0.0 to i1
  %_38.i.i202 = getelementptr inbounds nuw i32, ptr @alloc_a7249a302ac89313fd8eef688c4d3365, i64 %i.i.i179.sroa.0.0
  call void @llvm.experimental.noalias.scope.decl(metadata !300)
  call void @llvm.experimental.noalias.scope.decl(metadata !303)
  call void @llvm.experimental.noalias.scope.decl(metadata !305)
  %other1.i.i258 = load i32, ptr %_38.i.i202, align 4, !alias.scope !308, !noalias !300, !noundef !9
  %34 = and i32 %other1.i.i258, 63
  %35 = zext i32 %34 to i64
  %_0.i.i260 = lshr i64 %b, %35
  %_5.i261 = and i64 %_0.i.i260, 1
  %_4.i262 = icmp eq i64 %_5.i261, 1
  %_0.i263 = and i1 %_22.i.i199, %_4.i262
  %36 = zext i1 %_0.i263 to i8
  %_28.i.i205 = add nuw i64 %i.i.i179.sroa.0.0, 1
  %_30.i.i208 = icmp eq i64 %_28.i.i205, 4
  br i1 %_30.i.i208, label %bb12.i.i210, label %bb13.i.i209
bb13.i.i209:
  br label %bb10.i.i198
bb12.i.i210:
  %37 = zext i1 %_0.i263 to i8
  br label %"fastp::arch::detect::{closure#0}.exit212"
"fastp::arch::detect::{closure#0}.exit212":
  %_0.i.i183.sroa.0.0 = phi i8 [ 1, %bb4.i.i211 ], [ %37, %bb12.i.i210 ]
  %38 = trunc nuw i8 %_0.i.i183.sroa.0.0 to i1
  %_32 = and i1 %_33, %38
  %_41 = zext i32 %13 to i64
  call void @llvm.experimental.noalias.scope.decl(metadata !309)
  call void @llvm.experimental.noalias.scope.decl(metadata !312)
  call void @llvm.experimental.noalias.scope.decl(metadata !315)
  call void @llvm.experimental.noalias.scope.decl(metadata !318)
  br i1 false, label %bb4.i.i249, label %bb5.i.i232
bb5.i.i232:
  br label %bb10.i.i236
bb4.i.i249:
  br label %"fastp::arch::detect::{closure#0}.exit250"
bb10.i.i236:
  %acc.i.i218.sroa.0.0 = phi i8 [ 1, %bb5.i.i232 ], [ %41, %bb13.i.i247 ]
  %i.i.i217.sroa.0.0 = phi i64 [ 0, %bb5.i.i232 ], [ %_28.i.i243, %bb13.i.i247 ]
  %_22.i.i237 = trunc nuw i8 %acc.i.i218.sroa.0.0 to i1
  %_38.i.i240 = getelementptr inbounds nuw i32, ptr @alloc_23cd3c8b5d61033fcc842cf3d9439bee, i64 %i.i.i217.sroa.0.0
  call void @llvm.experimental.noalias.scope.decl(metadata !321)
  call void @llvm.experimental.noalias.scope.decl(metadata !324)
  call void @llvm.experimental.noalias.scope.decl(metadata !326)
  %other1.i.i = load i32, ptr %_38.i.i240, align 4, !alias.scope !329, !noalias !321, !noundef !9
  %39 = and i32 %other1.i.i, 63
  %40 = zext i32 %39 to i64
  %_0.i.i254 = lshr i64 %_41, %40
  %_5.i = and i64 %_0.i.i254, 1
  %_4.i = icmp eq i64 %_5.i, 1
  %_0.i255 = and i1 %_22.i.i237, %_4.i
  %41 = zext i1 %_0.i255 to i8
  %_28.i.i243 = add nuw i64 %i.i.i217.sroa.0.0, 1
  %_30.i.i246 = icmp eq i64 %_28.i.i243, 1
  br i1 %_30.i.i246, label %bb12.i.i248, label %bb13.i.i247
bb13.i.i247:
  br label %bb10.i.i236
bb12.i.i248:
  %42 = zext i1 %_0.i255 to i8
  br label %"fastp::arch::detect::{closure#0}.exit250"
"fastp::arch::detect::{closure#0}.exit250":
  %_0.i.i221.sroa.0.0 = phi i8 [ 1, %bb4.i.i249 ], [ %42, %bb12.i.i248 ]
  %43 = trunc nuw i8 %_0.i.i221.sroa.0.0 to i1
  %ifma = and i1 %_32, %43
  %amd = icmp eq i32 %1, 1752462657
  %_49 = lshr i32 %5, 12
  %_48 = and i32 %_49, 1
  %fma = icmp eq i32 %_48, 1
  %_52 = lshr i32 %4, 16
  %_51 = icmp uge i32 %_52, 131
  %zen2 = and i1 %amd, %_51
  call void @llvm.lifetime.start.p0(i64 88, ptr %all)
  %_59 = or i1 %ifma, %zen2
  %_61 = lshr i32 %4, 4
  %_60 = icmp eq i32 %_61, 20581
  %_58 = or i1 %_59, %_60
  %_57 = and i1 %fma, %_58
  %_65 = lshr i32 %4, 20
  %_64 = icmp eq i32 %_65, 8
  %_63 = and i1 %zen2, %_64
  %_70 = xor i1 %amd, true
  %_69 = and i1 %_70, %ifma
  %_71 = icmp ne i32 %_61, 24682
  %_68 = and i1 %_69, %_71
  %_75 = icmp uge i32 %_65, 11
  %_74 = and i1 %amd, %_75
  %_77 = icmp eq i32 %_61, 32879
  %_79 = icmp eq i32 %_61, 49263
  %_81 = icmp eq i32 %_61, 41069
  %44 = zext i1 %mulx to i8
  store i8 %44, ptr %all, align 4
  %45 = getelementptr inbounds i8, ptr %all, i64 4
  store i32 2, ptr %45, align 4
  %46 = getelementptr inbounds nuw { i8, [3 x i8], i32 }, ptr %all, i64 1
  %47 = zext i1 %ifma to i8
  store i8 %47, ptr %46, align 4
  %48 = getelementptr inbounds i8, ptr %46, i64 4
  store i32 1, ptr %48, align 4
  %49 = getelementptr inbounds nuw { i8, [3 x i8], i32 }, ptr %all, i64 2
  %50 = zext i1 %_57 to i8
  store i8 %50, ptr %49, align 4
  %51 = getelementptr inbounds i8, ptr %49, i64 4
  store i32 65536, ptr %51, align 4
  %52 = getelementptr inbounds nuw { i8, [3 x i8], i32 }, ptr %all, i64 3
  %53 = zext i1 %_63 to i8
  store i8 %53, ptr %52, align 4
  %54 = getelementptr inbounds i8, ptr %52, i64 4
  store i32 256, ptr %54, align 4
  %55 = getelementptr inbounds nuw { i8, [3 x i8], i32 }, ptr %all, i64 4
  %56 = zext i1 %avx512 to i8
  store i8 %56, ptr %55, align 4
  %57 = getelementptr inbounds i8, ptr %55, i64 4
  store i32 4096, ptr %57, align 4
  %58 = getelementptr inbounds nuw { i8, [3 x i8], i32 }, ptr %all, i64 5
  %59 = zext i1 %_68 to i8
  store i8 %59, ptr %58, align 4
  %60 = getelementptr inbounds i8, ptr %58, i64 4
  store i32 512, ptr %60, align 4
  %61 = getelementptr inbounds nuw { i8, [3 x i8], i32 }, ptr %all, i64 6
  %62 = zext i1 %amd to i8
  store i8 %62, ptr %61, align 4
  %63 = getelementptr inbounds i8, ptr %61, i64 4
  store i32 32, ptr %63, align 4
  %64 = getelementptr inbounds nuw { i8, [3 x i8], i32 }, ptr %all, i64 7
  %65 = zext i1 %_74 to i8
  store i8 %65, ptr %64, align 4
  %66 = getelementptr inbounds i8, ptr %64, i64 4
  store i32 128, ptr %66, align 4
  %67 = getelementptr inbounds nuw { i8, [3 x i8], i32 }, ptr %all, i64 8
  %68 = zext i1 %_77 to i8
  store i8 %68, ptr %67, align 4
  %69 = getelementptr inbounds i8, ptr %67, i64 4
  store i32 64, ptr %69, align 4
  %70 = getelementptr inbounds nuw { i8, [3 x i8], i32 }, ptr %all, i64 9
  %71 = zext i1 %_79 to i8
  store i8 %71, ptr %70, align 4
  %72 = getelementptr inbounds i8, ptr %70, i64 4
  store i32 8192, ptr %72, align 4
  %73 = getelementptr inbounds nuw { i8, [3 x i8], i32 }, ptr %all, i64 10
  %74 = zext i1 %_81 to i8
  store i8 %74, ptr %73, align 4
  %75 = getelementptr inbounds i8, ptr %73, i64 4
  store i32 1024, ptr %75, align 4
  call void @llvm.experimental.noalias.scope.decl(metadata !330)
  call void @llvm.experimental.noalias.scope.decl(metadata !333)
  br i1 false, label %bb4.i.i.i, label %bb5.i.i.i
bb5.i.i.i:
  br label %bb10.i.i.i
bb4.i.i.i:
  br label %"<core::iter::adapters::map::Map<core::slice::iter::Iter<(bool, u32)>, fastp::arch::detect::{closure#1}> as core::iter::traits::iterator::Iterator>::sum::<u32>.exit"
bb10.i.i.i:
  %acc.i.i.i.sroa.0.0 = phi i32 [ 0, %bb5.i.i.i ], [ %_4.0.i, %bb13.i.i.i ]
  %i.i.i.i.sroa.0.0 = phi i64 [ 0, %bb5.i.i.i ], [ %_28.i.i.i, %bb13.i.i.i ]
  %_38.i.i.i = getelementptr inbounds nuw { i8, [3 x i8], i32 }, ptr %all, i64 %i.i.i.i.sroa.0.0
  call void @llvm.experimental.noalias.scope.decl(metadata !336)
  call void @llvm.experimental.noalias.scope.decl(metadata !339)
  call void @llvm.experimental.noalias.scope.decl(metadata !341)
  %76 = load i8, ptr %_38.i.i.i, align 4, !range !26, !alias.scope !341, !noundef !9
  %on.i = trunc nuw i8 %76 to i1
  %77 = getelementptr inbounds i8, ptr %_38.i.i.i, i64 4
  %bit.i = load i32, ptr %77, align 4, !alias.scope !341, !noundef !9
  %_5.i304 = zext i1 %on.i to i32
  %_0.i305 = mul i32 %_5.i304, %bit.i
  %78 = call { i32, i1 } @llvm.uadd.with.overflow.i32(i32 %acc.i.i.i.sroa.0.0, i32 %_0.i305)
  %_4.0.i = extractvalue { i32, i1 } %78, 0
  %_28.i.i.i = add nuw i64 %i.i.i.i.sroa.0.0, 1
  %_30.i.i.i = icmp eq i64 %_28.i.i.i, 11
  br i1 %_30.i.i.i, label %bb12.i.i.i, label %bb13.i.i.i
bb13.i.i.i:
  br label %bb10.i.i.i
bb12.i.i.i:
  br label %"<core::iter::adapters::map::Map<core::slice::iter::Iter<(bool, u32)>, fastp::arch::detect::{closure#1}> as core::iter::traits::iterator::Iterator>::sum::<u32>.exit"
"<core::iter::adapters::map::Map<core::slice::iter::Iter<(bool, u32)>, fastp::arch::detect::{closure#1}> as core::iter::traits::iterator::Iterator>::sum::<u32>.exit":
  %_0.i1.i.i.sroa.0.0 = phi i32 [ 0, %bb4.i.i.i ], [ %_4.0.i, %bb12.i.i.i ]
  call void @llvm.lifetime.end.p0(i64 88, ptr %all)
  br label %bb20
bb20:
  %_0.sroa.0.0 = phi i32 [ 0, %bb7 ], [ %_0.i1.i.i.sroa.0.0, %"<core::iter::adapters::map::Map<core::slice::iter::Iter<(bool, u32)>, fastp::arch::detect::{closure#1}> as core::iter::traits::iterator::Iterator>::sum::<u32>.exit" ]
  ret i32 %_0.sroa.0.0
}
define internal void @"<fastp::curve::Point<48> as core::convert::TryFrom<&[u8]>>::try_from"(ptr dead_on_unwind noalias nocapture noundef writable sret([97 x i8]) align 1 dereferenceable(97) %_0, ptr noalias noundef nonnull readonly align 1 %b.0, i64 noundef %b.1) unnamed_addr #1 personality ptr @rust_eh_personality {
start:
  %v.i10 = alloca [48 x i8], align 1
  %v.i = alloca [48 x i8], align 1
  %e.i1 = alloca [0 x i8], align 1
  %e.i = alloca [0 x i8], align 1
  %_15.sroa.5 = alloca [48 x i8], align 1
  %_14 = alloca [48 x i8], align 1
  %_11.sroa.5 = alloca [48 x i8], align 1
  %_10 = alloca [48 x i8], align 1
  %_9 = alloca [96 x i8], align 1
  %_8 = alloca [96 x i8], align 1
  %_4 = icmp eq i64 %b.1, 96
  %_3 = call noundef zeroext i1 @"fastp::curve::check"(i1 noundef zeroext %_4)
  br i1 %_3, label %bb2.i22, label %bb3.i
bb2.i22:
  br label %"<core::result::Result<(), fastp::curve::Error> as core::ops::try_trait::Try>::branch.exit"
bb3.i:
  br label %"<core::result::Result<(), fastp::curve::Error> as core::ops::try_trait::Try>::branch.exit"
"<core::result::Result<(), fastp::curve::Error> as core::ops::try_trait::Try>::branch.exit":
  %_0.i.sroa.0.0 = phi i8 [ 1, %bb2.i22 ], [ 0, %bb3.i ]
  %0 = trunc nuw i8 %_0.i.sroa.0.0 to i1
  br i1 %0, label %bb5, label %bb4
bb5:
  call void @llvm.experimental.noalias.scope.decl(metadata !344)
  call void @"<fastp::curve::Error as core::convert::From<fastp::curve::Error>>::from"(), !noalias !344
  store i8 1, ptr %_0, align 1, !alias.scope !344
  br label %bb13
bb4:
  call void @llvm.lifetime.start.p0(i64 96, ptr %_8)
  call void @llvm.lifetime.start.p0(i64 96, ptr %_9)
  call void @llvm.lifetime.start.p0(i64 48, ptr %_10)
  call void @llvm.lifetime.start.p0(i64 48, ptr %_11.sroa.5)
  call void @llvm.experimental.noalias.scope.decl(metadata !347)
  call void @llvm.experimental.noalias.scope.decl(metadata !350)
  call void @llvm.experimental.noalias.scope.decl(metadata !352)
  call void @llvm.experimental.noalias.scope.decl(metadata !355)
  call void @llvm.experimental.noalias.scope.decl(metadata !357)
  call void @llvm.experimental.noalias.scope.decl(metadata !360)
  br i1 false, label %bb3.i.i, label %bb4.i.i, !prof !362
bb4.i.i:
  %_8.i.i = icmp ugt i64 48, %b.1
  br i1 %_8.i.i, label %bb1.i.i, label %"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index.exit", !prof !362
bb3.i.i:
  call void @_ZN4core5slice5index22slice_index_order_fail17h7a48bcbdaef81cf2E(i64 noundef 0, i64 noundef 48, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_f8b46f3a382aaaddffaa62e223be0dcc) #13, !noalias !363
  unreachable
bb1.i.i:
  call void @_ZN4core5slice5index24slice_end_index_len_fail17heb50b9bbe4663132E(i64 noundef 48, i64 noundef %b.1, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_f8b46f3a382aaaddffaa62e223be0dcc) #13, !noalias !363
  unreachable
"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index.exit":
  call void @llvm.experimental.noalias.scope.decl(metadata !364)
  call void @llvm.experimental.noalias.scope.decl(metadata !367)
  call void @llvm.experimental.noalias.scope.decl(metadata !369)
  call void @llvm.experimental.noalias.scope.decl(metadata !372)
  br i1 true, label %bb1.i, label %bb2.i9
bb2.i9:
  call void @llvm.lifetime.start.p0(i64 48, ptr %v.i)
  br label %"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from.exit"
bb1.i:
  call void @llvm.lifetime.start.p0(i64 48, ptr %v.i)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %v.i, ptr align 1 %b.0, i64 48, i1 false), !noalias !369
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_11.sroa.5, ptr align 1 %v.i, i64 48, i1 false), !noalias !372
  br label %"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from.exit"
"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from.exit":
  %_11.sroa.0.0 = phi i8 [ 0, %bb1.i ], [ 1, %bb2.i9 ]
  call void @llvm.lifetime.end.p0(i64 48, ptr %v.i)
  call void @llvm.experimental.noalias.scope.decl(metadata !374)
  call void @llvm.experimental.noalias.scope.decl(metadata !377)
  call void @llvm.experimental.noalias.scope.decl(metadata !379)
  call void @llvm.lifetime.start.p0(i64 0, ptr %e.i1)
  %1 = trunc nuw i8 %_11.sroa.0.0 to i1
  br i1 %1, label %bb2.i3, label %"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap.exit4", !prof !362
bb2.i3:
  call void @_ZN4core6result13unwrap_failed17h9e4c136384b1cfa3E(ptr noalias noundef nonnull readonly align 1 @alloc_00ae4b301f7fab8ac9617c03fcbd7274, i64 noundef 43, ptr noundef nonnull align 1 %e.i1, ptr noalias noundef readonly align 8 dereferenceable(32) @vtable.0, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_f8b46f3a382aaaddffaa62e223be0dcc) #13, !noalias !381
  unreachable
"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap.exit4":
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_10, ptr align 1 %_11.sroa.5, i64 48, i1 false), !alias.scope !381, !noalias !379
  call void @llvm.lifetime.end.p0(i64 0, ptr %e.i1)
  call void @llvm.lifetime.end.p0(i64 48, ptr %_11.sroa.5)
  call void @llvm.lifetime.start.p0(i64 48, ptr %_14)
  call void @llvm.lifetime.start.p0(i64 48, ptr %_15.sroa.5)
  call void @llvm.experimental.noalias.scope.decl(metadata !382)
  call void @llvm.experimental.noalias.scope.decl(metadata !385)
  call void @llvm.experimental.noalias.scope.decl(metadata !387)
  call void @llvm.experimental.noalias.scope.decl(metadata !390)
  %_3.i = icmp ugt i64 48, %b.1
  br i1 %_3.i, label %bb1.i20, label %"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index.exit", !prof !362
bb1.i20:
  call void @_ZN4core5slice5index26slice_start_index_len_fail17h1f1e39c09f57820bE(i64 noundef 48, i64 noundef %b.1, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_f8b46f3a382aaaddffaa62e223be0dcc) #13, !noalias !387
  unreachable
"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index.exit":
  %new_len.i = sub nuw i64 %b.1, 48
  %_13.i = getelementptr inbounds nuw i8, ptr %b.0, i64 48
  call void @llvm.experimental.noalias.scope.decl(metadata !392)
  call void @llvm.experimental.noalias.scope.decl(metadata !395)
  call void @llvm.experimental.noalias.scope.decl(metadata !397)
  call void @llvm.experimental.noalias.scope.decl(metadata !400)
  %_4.i13 = icmp eq i64 %new_len.i, 48
  br i1 %_4.i13, label %bb1.i15, label %bb2.i14
bb2.i14:
  call void @llvm.lifetime.start.p0(i64 48, ptr %v.i10)
  br label %"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from.exit18"
bb1.i15:
  call void @llvm.lifetime.start.p0(i64 48, ptr %v.i10)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %v.i10, ptr align 1 %_13.i, i64 48, i1 false), !noalias !397
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_15.sroa.5, ptr align 1 %v.i10, i64 48, i1 false), !noalias !400
  br label %"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from.exit18"
"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from.exit18":
  %_15.sroa.0.0 = phi i8 [ 0, %bb1.i15 ], [ 1, %bb2.i14 ]
  call void @llvm.lifetime.end.p0(i64 48, ptr %v.i10)
  call void @llvm.experimental.noalias.scope.decl(metadata !402)
  call void @llvm.experimental.noalias.scope.decl(metadata !405)
  call void @llvm.experimental.noalias.scope.decl(metadata !407)
  call void @llvm.lifetime.start.p0(i64 0, ptr %e.i)
  %2 = trunc nuw i8 %_15.sroa.0.0 to i1
  br i1 %2, label %bb2.i, label %"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap.exit", !prof !362
bb2.i:
  call void @_ZN4core6result13unwrap_failed17h9e4c136384b1cfa3E(ptr noalias noundef nonnull readonly align 1 @alloc_00ae4b301f7fab8ac9617c03fcbd7274, i64 noundef 43, ptr noundef nonnull align 1 %e.i, ptr noalias noundef readonly align 8 dereferenceable(32) @vtable.0, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_f8b46f3a382aaaddffaa62e223be0dcc) #13, !noalias !409
  unreachable
"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap.exit":
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_14, ptr align 1 %_15.sroa.5, i64 48, i1 false), !alias.scope !409, !noalias !407
  call void @llvm.lifetime.end.p0(i64 0, ptr %e.i)
  call void @llvm.lifetime.end.p0(i64 48, ptr %_15.sroa.5)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_9, ptr align 1 %_10, i64 48, i1 false)
  %3 = getelementptr inbounds nuw [48 x i8], ptr %_9, i64 1
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %3, ptr align 1 %_14, i64 48, i1 false)
  call void @llvm.lifetime.end.p0(i64 48, ptr %_14)
  call void @llvm.lifetime.end.p0(i64 48, ptr %_10)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_8, ptr align 1 %_9, i64 96, i1 false)
  call void @llvm.lifetime.end.p0(i64 96, ptr %_9)
  %4 = getelementptr inbounds i8, ptr %_0, i64 1
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %4, ptr align 1 %_8, i64 96, i1 false)
  store i8 0, ptr %_0, align 1
  call void @llvm.lifetime.end.p0(i64 96, ptr %_8)
  br label %bb13
bb13:
  ret void
}
define internal void @"<fastp::curve::Point<66> as core::convert::TryFrom<&[u8]>>::try_from"(ptr dead_on_unwind noalias nocapture noundef writable sret([133 x i8]) align 1 dereferenceable(133) %_0, ptr noalias noundef nonnull readonly align 1 %b.0, i64 noundef %b.1) unnamed_addr #1 personality ptr @rust_eh_personality {
start:
  %v.i10 = alloca [66 x i8], align 1
  %v.i = alloca [66 x i8], align 1
  %e.i1 = alloca [0 x i8], align 1
  %e.i = alloca [0 x i8], align 1
  %_15.sroa.5 = alloca [66 x i8], align 1
  %_14 = alloca [66 x i8], align 1
  %_11.sroa.5 = alloca [66 x i8], align 1
  %_10 = alloca [66 x i8], align 1
  %_9 = alloca [132 x i8], align 1
  %_8 = alloca [132 x i8], align 1
  %_4 = icmp eq i64 %b.1, 132
  %_3 = call noundef zeroext i1 @"fastp::curve::check"(i1 noundef zeroext %_4)
  br i1 %_3, label %bb2.i22, label %bb3.i
bb2.i22:
  br label %"<core::result::Result<(), fastp::curve::Error> as core::ops::try_trait::Try>::branch.exit"
bb3.i:
  br label %"<core::result::Result<(), fastp::curve::Error> as core::ops::try_trait::Try>::branch.exit"
"<core::result::Result<(), fastp::curve::Error> as core::ops::try_trait::Try>::branch.exit":
  %_0.i.sroa.0.0 = phi i8 [ 1, %bb2.i22 ], [ 0, %bb3.i ]
  %0 = trunc nuw i8 %_0.i.sroa.0.0 to i1
  br i1 %0, label %bb5, label %bb4
bb5:
  call void @llvm.experimental.noalias.scope.decl(metadata !410)
  call void @"<fastp::curve::Error as core::convert::From<fastp::curve::Error>>::from"(), !noalias !410
  store i8 1, ptr %_0, align 1, !alias.scope !410
  br label %bb13
bb4:
  call void @llvm.lifetime.start.p0(i64 132, ptr %_8)
  call void @llvm.lifetime.start.p0(i64 132, ptr %_9)
  call void @llvm.lifetime.start.p0(i64 66, ptr %_10)
  call void @llvm.lifetime.start.p0(i64 66, ptr %_11.sroa.5)
  call void @llvm.experimental.noalias.scope.decl(metadata !413)
  call void @llvm.experimental.noalias.scope.decl(metadata !416)
  call void @llvm.experimental.noalias.scope.decl(metadata !418)
  call void @llvm.experimental.noalias.scope.decl(metadata !421)
  call void @llvm.experimental.noalias.scope.decl(metadata !423)
  call void @llvm.experimental.noalias.scope.decl(metadata !426)
  br i1 false, label %bb3.i.i, label %bb4.i.i, !prof !362
bb4.i.i:
  %_8.i.i = icmp ugt i64 66, %b.1
  br i1 %_8.i.i, label %bb1.i.i, label %"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index.exit", !prof !362
bb3.i.i:
  call void @_ZN4core5slice5index22slice_index_order_fail17h7a48bcbdaef81cf2E(i64 noundef 0, i64 noundef 66, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_f8b46f3a382aaaddffaa62e223be0dcc) #13, !noalias !428
  unreachable
bb1.i.i:
  call void @_ZN4core5slice5index24slice_end_index_len_fail17heb50b9bbe4663132E(i64 noundef 66, i64 noundef %b.1, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_f8b46f3a382aaaddffaa62e223be0dcc) #13, !noalias !428
  unreachable
"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index.exit":
  call void @llvm.experimental.noalias.scope.decl(metadata !429)
  call void @llvm.experimental.noalias.scope.decl(metadata !432)
  call void @llvm.experimental.noalias.scope.decl(metadata !434)
  call void @llvm.experimental.noalias.scope.decl(metadata !437)
  br i1 true, label %bb1.i, label %bb2.i9
bb2.i9:
  call void @llvm.lifetime.start.p0(i64 66, ptr %v.i)
  br label %"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from.exit"
bb1.i:
  call void @llvm.lifetime.start.p0(i64 66, ptr %v.i)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %v.i, ptr align 1 %b.0, i64 66, i1 false), !noalias !434
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_11.sroa.5, ptr align 1 %v.i, i64 66, i1 false), !noalias !437
  br label %"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from.exit"
"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from.exit":
  %_11.sroa.0.0 = phi i8 [ 0, %bb1.i ], [ 1, %bb2.i9 ]
  call void @llvm.lifetime.end.p0(i64 66, ptr %v.i)
  call void @llvm.experimental.noalias.scope.decl(metadata !439)
  call void @llvm.experimental.noalias.scope.decl(metadata !442)
  call void @llvm.experimental.noalias.scope.decl(metadata !444)
  call void @llvm.lifetime.start.p0(i64 0, ptr %e.i1)
  %1 = trunc nuw i8 %_11.sroa.0.0 to i1
  br i1 %1, label %bb2.i3, label %"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap.exit4", !prof !362
bb2.i3:
  call void @_ZN4core6result13unwrap_failed17h9e4c136384b1cfa3E(ptr noalias noundef nonnull readonly align 1 @alloc_00ae4b301f7fab8ac9617c03fcbd7274, i64 noundef 43, ptr noundef nonnull align 1 %e.i1, ptr noalias noundef readonly align 8 dereferenceable(32) @vtable.0, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_f8b46f3a382aaaddffaa62e223be0dcc) #13, !noalias !446
  unreachable
"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap.exit4":
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_10, ptr align 1 %_11.sroa.5, i64 66, i1 false), !alias.scope !446, !noalias !444
  call void @llvm.lifetime.end.p0(i64 0, ptr %e.i1)
  call void @llvm.lifetime.end.p0(i64 66, ptr %_11.sroa.5)
  call void @llvm.lifetime.start.p0(i64 66, ptr %_14)
  call void @llvm.lifetime.start.p0(i64 66, ptr %_15.sroa.5)
  call void @llvm.experimental.noalias.scope.decl(metadata !447)
  call void @llvm.experimental.noalias.scope.decl(metadata !450)
  call void @llvm.experimental.noalias.scope.decl(metadata !452)
  call void @llvm.experimental.noalias.scope.decl(metadata !455)
  %_3.i = icmp ugt i64 66, %b.1
  br i1 %_3.i, label %bb1.i20, label %"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index.exit", !prof !362
bb1.i20:
  call void @_ZN4core5slice5index26slice_start_index_len_fail17h1f1e39c09f57820bE(i64 noundef 66, i64 noundef %b.1, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_f8b46f3a382aaaddffaa62e223be0dcc) #13, !noalias !452
  unreachable
"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index.exit":
  %new_len.i = sub nuw i64 %b.1, 66
  %_13.i = getelementptr inbounds nuw i8, ptr %b.0, i64 66
  call void @llvm.experimental.noalias.scope.decl(metadata !457)
  call void @llvm.experimental.noalias.scope.decl(metadata !460)
  call void @llvm.experimental.noalias.scope.decl(metadata !462)
  call void @llvm.experimental.noalias.scope.decl(metadata !465)
  %_4.i13 = icmp eq i64 %new_len.i, 66
  br i1 %_4.i13, label %bb1.i15, label %bb2.i14
bb2.i14:
  call void @llvm.lifetime.start.p0(i64 66, ptr %v.i10)
  br label %"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from.exit18"
bb1.i15:
  call void @llvm.lifetime.start.p0(i64 66, ptr %v.i10)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %v.i10, ptr align 1 %_13.i, i64 66, i1 false), !noalias !462
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_15.sroa.5, ptr align 1 %v.i10, i64 66, i1 false), !noalias !465
  br label %"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from.exit18"
"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from.exit18":
  %_15.sroa.0.0 = phi i8 [ 0, %bb1.i15 ], [ 1, %bb2.i14 ]
  call void @llvm.lifetime.end.p0(i64 66, ptr %v.i10)
  call void @llvm.experimental.noalias.scope.decl(metadata !467)
  call void @llvm.experimental.noalias.scope.decl(metadata !470)
  call void @llvm.experimental.noalias.scope.decl(metadata !472)
  call void @llvm.lifetime.start.p0(i64 0, ptr %e.i)
  %2 = trunc nuw i8 %_15.sroa.0.0 to i1
  br i1 %2, label %bb2.i, label %"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap.exit", !prof !362
bb2.i:
  call void @_ZN4core6result13unwrap_failed17h9e4c136384b1cfa3E(ptr noalias noundef nonnull readonly align 1 @alloc_00ae4b301f7fab8ac9617c03fcbd7274, i64 noundef 43, ptr noundef nonnull align 1 %e.i, ptr noalias noundef readonly align 8 dereferenceable(32) @vtable.0, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_f8b46f3a382aaaddffaa62e223be0dcc) #13, !noalias !474
  unreachable
"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap.exit":
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_14, ptr align 1 %_15.sroa.5, i64 66, i1 false), !alias.scope !474, !noalias !472
  call void @llvm.lifetime.end.p0(i64 0, ptr %e.i)
  call void @llvm.lifetime.end.p0(i64 66, ptr %_15.sroa.5)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_9, ptr align 1 %_10, i64 66, i1 false)
  %3 = getelementptr inbounds nuw [66 x i8], ptr %_9, i64 1
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %3, ptr align 1 %_14, i64 66, i1 false)
  call void @llvm.lifetime.end.p0(i64 66, ptr %_14)
  call void @llvm.lifetime.end.p0(i64 66, ptr %_10)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_8, ptr align 1 %_9, i64 132, i1 false)
  call void @llvm.lifetime.end.p0(i64 132, ptr %_9)
  %4 = getelementptr inbounds i8, ptr %_0, i64 1
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %4, ptr align 1 %_8, i64 132, i1 false)
  store i8 0, ptr %_0, align 1
  call void @llvm.lifetime.end.p0(i64 132, ptr %_8)
  br label %bb13
bb13:
  ret void
}
define internal { ptr, i64 } @"<fastp::curve::Point<48> as core::convert::AsRef<[u8]>>::as_ref"(ptr noalias noundef readonly align 1 dereferenceable(96) %self) unnamed_addr #1 {
start:
  call void @llvm.experimental.noalias.scope.decl(metadata !475)
  %0 = insertvalue { ptr, i64 } poison, ptr %self, 0
  %1 = insertvalue { ptr, i64 } %0, i64 96, 1
  ret { ptr, i64 } %1
}
define internal { ptr, i64 } @"<fastp::curve::Point<66> as core::convert::AsRef<[u8]>>::as_ref"(ptr noalias noundef readonly align 1 dereferenceable(132) %self) unnamed_addr #1 {
start:
  call void @llvm.experimental.noalias.scope.decl(metadata !478)
  %0 = insertvalue { ptr, i64 } poison, ptr %self, 0
  %1 = insertvalue { ptr, i64 } %0, i64 132, 1
  ret { ptr, i64 } %1
}
define internal void @"<fastp::curve::Signature<48> as core::convert::TryFrom<&[u8]>>::try_from"(ptr dead_on_unwind noalias nocapture noundef writable sret([97 x i8]) align 1 dereferenceable(97) %_0, ptr noalias noundef nonnull readonly align 1 %b.0, i64 noundef %b.1) unnamed_addr #1 personality ptr @rust_eh_personality {
start:
  %v.i10 = alloca [48 x i8], align 1
  %v.i = alloca [48 x i8], align 1
  %e.i1 = alloca [0 x i8], align 1
  %e.i = alloca [0 x i8], align 1
  %_15.sroa.5 = alloca [48 x i8], align 1
  %_14 = alloca [48 x i8], align 1
  %_11.sroa.5 = alloca [48 x i8], align 1
  %_10 = alloca [48 x i8], align 1
  %_9 = alloca [96 x i8], align 1
  %_8 = alloca [96 x i8], align 1
  %_4 = icmp eq i64 %b.1, 96
  %_3 = call noundef zeroext i1 @"fastp::curve::check"(i1 noundef zeroext %_4)
  br i1 %_3, label %bb2.i22, label %bb3.i
bb2.i22:
  br label %"<core::result::Result<(), fastp::curve::Error> as core::ops::try_trait::Try>::branch.exit"
bb3.i:
  br label %"<core::result::Result<(), fastp::curve::Error> as core::ops::try_trait::Try>::branch.exit"
"<core::result::Result<(), fastp::curve::Error> as core::ops::try_trait::Try>::branch.exit":
  %_0.i.sroa.0.0 = phi i8 [ 1, %bb2.i22 ], [ 0, %bb3.i ]
  %0 = trunc nuw i8 %_0.i.sroa.0.0 to i1
  br i1 %0, label %bb5, label %bb4
bb5:
  call void @llvm.experimental.noalias.scope.decl(metadata !481)
  call void @"<fastp::curve::Error as core::convert::From<fastp::curve::Error>>::from"(), !noalias !481
  store i8 1, ptr %_0, align 1, !alias.scope !481
  br label %bb13
bb4:
  call void @llvm.lifetime.start.p0(i64 96, ptr %_8)
  call void @llvm.lifetime.start.p0(i64 96, ptr %_9)
  call void @llvm.lifetime.start.p0(i64 48, ptr %_10)
  call void @llvm.lifetime.start.p0(i64 48, ptr %_11.sroa.5)
  call void @llvm.experimental.noalias.scope.decl(metadata !484)
  call void @llvm.experimental.noalias.scope.decl(metadata !487)
  call void @llvm.experimental.noalias.scope.decl(metadata !489)
  call void @llvm.experimental.noalias.scope.decl(metadata !492)
  call void @llvm.experimental.noalias.scope.decl(metadata !494)
  call void @llvm.experimental.noalias.scope.decl(metadata !497)
  br i1 false, label %bb3.i.i, label %bb4.i.i, !prof !362
bb4.i.i:
  %_8.i.i = icmp ugt i64 48, %b.1
  br i1 %_8.i.i, label %bb1.i.i, label %"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index.exit", !prof !362
bb3.i.i:
  call void @_ZN4core5slice5index22slice_index_order_fail17h7a48bcbdaef81cf2E(i64 noundef 0, i64 noundef 48, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_4e9e6836f1c35ae9e6b2c314e49cf28c) #13, !noalias !499
  unreachable
bb1.i.i:
  call void @_ZN4core5slice5index24slice_end_index_len_fail17heb50b9bbe4663132E(i64 noundef 48, i64 noundef %b.1, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_4e9e6836f1c35ae9e6b2c314e49cf28c) #13, !noalias !499
  unreachable
"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index.exit":
  call void @llvm.experimental.noalias.scope.decl(metadata !500)
  call void @llvm.experimental.noalias.scope.decl(metadata !503)
  call void @llvm.experimental.noalias.scope.decl(metadata !505)
  call void @llvm.experimental.noalias.scope.decl(metadata !508)
  br i1 true, label %bb1.i, label %bb2.i9
bb2.i9:
  call void @llvm.lifetime.start.p0(i64 48, ptr %v.i)
  br label %"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from.exit"
bb1.i:
  call void @llvm.lifetime.start.p0(i64 48, ptr %v.i)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %v.i, ptr align 1 %b.0, i64 48, i1 false), !noalias !505
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_11.sroa.5, ptr align 1 %v.i, i64 48, i1 false), !noalias !508
  br label %"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from.exit"
"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from.exit":
  %_11.sroa.0.0 = phi i8 [ 0, %bb1.i ], [ 1, %bb2.i9 ]
  call void @llvm.lifetime.end.p0(i64 48, ptr %v.i)
  call void @llvm.experimental.noalias.scope.decl(metadata !510)
  call void @llvm.experimental.noalias.scope.decl(metadata !513)
  call void @llvm.experimental.noalias.scope.decl(metadata !515)
  call void @llvm.lifetime.start.p0(i64 0, ptr %e.i1)
  %1 = trunc nuw i8 %_11.sroa.0.0 to i1
  br i1 %1, label %bb2.i3, label %"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap.exit4", !prof !362
bb2.i3:
  call void @_ZN4core6result13unwrap_failed17h9e4c136384b1cfa3E(ptr noalias noundef nonnull readonly align 1 @alloc_00ae4b301f7fab8ac9617c03fcbd7274, i64 noundef 43, ptr noundef nonnull align 1 %e.i1, ptr noalias noundef readonly align 8 dereferenceable(32) @vtable.0, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_4e9e6836f1c35ae9e6b2c314e49cf28c) #13, !noalias !517
  unreachable
"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap.exit4":
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_10, ptr align 1 %_11.sroa.5, i64 48, i1 false), !alias.scope !517, !noalias !515
  call void @llvm.lifetime.end.p0(i64 0, ptr %e.i1)
  call void @llvm.lifetime.end.p0(i64 48, ptr %_11.sroa.5)
  call void @llvm.lifetime.start.p0(i64 48, ptr %_14)
  call void @llvm.lifetime.start.p0(i64 48, ptr %_15.sroa.5)
  call void @llvm.experimental.noalias.scope.decl(metadata !518)
  call void @llvm.experimental.noalias.scope.decl(metadata !521)
  call void @llvm.experimental.noalias.scope.decl(metadata !523)
  call void @llvm.experimental.noalias.scope.decl(metadata !526)
  %_3.i = icmp ugt i64 48, %b.1
  br i1 %_3.i, label %bb1.i20, label %"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index.exit", !prof !362
bb1.i20:
  call void @_ZN4core5slice5index26slice_start_index_len_fail17h1f1e39c09f57820bE(i64 noundef 48, i64 noundef %b.1, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_4e9e6836f1c35ae9e6b2c314e49cf28c) #13, !noalias !523
  unreachable
"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index.exit":
  %new_len.i = sub nuw i64 %b.1, 48
  %_13.i = getelementptr inbounds nuw i8, ptr %b.0, i64 48
  call void @llvm.experimental.noalias.scope.decl(metadata !528)
  call void @llvm.experimental.noalias.scope.decl(metadata !531)
  call void @llvm.experimental.noalias.scope.decl(metadata !533)
  call void @llvm.experimental.noalias.scope.decl(metadata !536)
  %_4.i13 = icmp eq i64 %new_len.i, 48
  br i1 %_4.i13, label %bb1.i15, label %bb2.i14
bb2.i14:
  call void @llvm.lifetime.start.p0(i64 48, ptr %v.i10)
  br label %"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from.exit18"
bb1.i15:
  call void @llvm.lifetime.start.p0(i64 48, ptr %v.i10)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %v.i10, ptr align 1 %_13.i, i64 48, i1 false), !noalias !533
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_15.sroa.5, ptr align 1 %v.i10, i64 48, i1 false), !noalias !536
  br label %"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from.exit18"
"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from.exit18":
  %_15.sroa.0.0 = phi i8 [ 0, %bb1.i15 ], [ 1, %bb2.i14 ]
  call void @llvm.lifetime.end.p0(i64 48, ptr %v.i10)
  call void @llvm.experimental.noalias.scope.decl(metadata !538)
  call void @llvm.experimental.noalias.scope.decl(metadata !541)
  call void @llvm.experimental.noalias.scope.decl(metadata !543)
  call void @llvm.lifetime.start.p0(i64 0, ptr %e.i)
  %2 = trunc nuw i8 %_15.sroa.0.0 to i1
  br i1 %2, label %bb2.i, label %"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap.exit", !prof !362
bb2.i:
  call void @_ZN4core6result13unwrap_failed17h9e4c136384b1cfa3E(ptr noalias noundef nonnull readonly align 1 @alloc_00ae4b301f7fab8ac9617c03fcbd7274, i64 noundef 43, ptr noundef nonnull align 1 %e.i, ptr noalias noundef readonly align 8 dereferenceable(32) @vtable.0, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_4e9e6836f1c35ae9e6b2c314e49cf28c) #13, !noalias !545
  unreachable
"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap.exit":
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_14, ptr align 1 %_15.sroa.5, i64 48, i1 false), !alias.scope !545, !noalias !543
  call void @llvm.lifetime.end.p0(i64 0, ptr %e.i)
  call void @llvm.lifetime.end.p0(i64 48, ptr %_15.sroa.5)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_9, ptr align 1 %_10, i64 48, i1 false)
  %3 = getelementptr inbounds nuw [48 x i8], ptr %_9, i64 1
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %3, ptr align 1 %_14, i64 48, i1 false)
  call void @llvm.lifetime.end.p0(i64 48, ptr %_14)
  call void @llvm.lifetime.end.p0(i64 48, ptr %_10)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_8, ptr align 1 %_9, i64 96, i1 false)
  call void @llvm.lifetime.end.p0(i64 96, ptr %_9)
  %4 = getelementptr inbounds i8, ptr %_0, i64 1
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %4, ptr align 1 %_8, i64 96, i1 false)
  store i8 0, ptr %_0, align 1
  call void @llvm.lifetime.end.p0(i64 96, ptr %_8)
  br label %bb13
bb13:
  ret void
}
define internal void @"<fastp::curve::Signature<66> as core::convert::TryFrom<&[u8]>>::try_from"(ptr dead_on_unwind noalias nocapture noundef writable sret([133 x i8]) align 1 dereferenceable(133) %_0, ptr noalias noundef nonnull readonly align 1 %b.0, i64 noundef %b.1) unnamed_addr #1 personality ptr @rust_eh_personality {
start:
  %v.i10 = alloca [66 x i8], align 1
  %v.i = alloca [66 x i8], align 1
  %e.i1 = alloca [0 x i8], align 1
  %e.i = alloca [0 x i8], align 1
  %_15.sroa.5 = alloca [66 x i8], align 1
  %_14 = alloca [66 x i8], align 1
  %_11.sroa.5 = alloca [66 x i8], align 1
  %_10 = alloca [66 x i8], align 1
  %_9 = alloca [132 x i8], align 1
  %_8 = alloca [132 x i8], align 1
  %_4 = icmp eq i64 %b.1, 132
  %_3 = call noundef zeroext i1 @"fastp::curve::check"(i1 noundef zeroext %_4)
  br i1 %_3, label %bb2.i22, label %bb3.i
bb2.i22:
  br label %"<core::result::Result<(), fastp::curve::Error> as core::ops::try_trait::Try>::branch.exit"
bb3.i:
  br label %"<core::result::Result<(), fastp::curve::Error> as core::ops::try_trait::Try>::branch.exit"
"<core::result::Result<(), fastp::curve::Error> as core::ops::try_trait::Try>::branch.exit":
  %_0.i.sroa.0.0 = phi i8 [ 1, %bb2.i22 ], [ 0, %bb3.i ]
  %0 = trunc nuw i8 %_0.i.sroa.0.0 to i1
  br i1 %0, label %bb5, label %bb4
bb5:
  call void @llvm.experimental.noalias.scope.decl(metadata !546)
  call void @"<fastp::curve::Error as core::convert::From<fastp::curve::Error>>::from"(), !noalias !546
  store i8 1, ptr %_0, align 1, !alias.scope !546
  br label %bb13
bb4:
  call void @llvm.lifetime.start.p0(i64 132, ptr %_8)
  call void @llvm.lifetime.start.p0(i64 132, ptr %_9)
  call void @llvm.lifetime.start.p0(i64 66, ptr %_10)
  call void @llvm.lifetime.start.p0(i64 66, ptr %_11.sroa.5)
  call void @llvm.experimental.noalias.scope.decl(metadata !549)
  call void @llvm.experimental.noalias.scope.decl(metadata !552)
  call void @llvm.experimental.noalias.scope.decl(metadata !554)
  call void @llvm.experimental.noalias.scope.decl(metadata !557)
  call void @llvm.experimental.noalias.scope.decl(metadata !559)
  call void @llvm.experimental.noalias.scope.decl(metadata !562)
  br i1 false, label %bb3.i.i, label %bb4.i.i, !prof !362
bb4.i.i:
  %_8.i.i = icmp ugt i64 66, %b.1
  br i1 %_8.i.i, label %bb1.i.i, label %"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index.exit", !prof !362
bb3.i.i:
  call void @_ZN4core5slice5index22slice_index_order_fail17h7a48bcbdaef81cf2E(i64 noundef 0, i64 noundef 66, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_4e9e6836f1c35ae9e6b2c314e49cf28c) #13, !noalias !564
  unreachable
bb1.i.i:
  call void @_ZN4core5slice5index24slice_end_index_len_fail17heb50b9bbe4663132E(i64 noundef 66, i64 noundef %b.1, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_4e9e6836f1c35ae9e6b2c314e49cf28c) #13, !noalias !564
  unreachable
"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index.exit":
  call void @llvm.experimental.noalias.scope.decl(metadata !565)
  call void @llvm.experimental.noalias.scope.decl(metadata !568)
  call void @llvm.experimental.noalias.scope.decl(metadata !570)
  call void @llvm.experimental.noalias.scope.decl(metadata !573)
  br i1 true, label %bb1.i, label %bb2.i9
bb2.i9:
  call void @llvm.lifetime.start.p0(i64 66, ptr %v.i)
  br label %"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from.exit"
bb1.i:
  call void @llvm.lifetime.start.p0(i64 66, ptr %v.i)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %v.i, ptr align 1 %b.0, i64 66, i1 false), !noalias !570
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_11.sroa.5, ptr align 1 %v.i, i64 66, i1 false), !noalias !573
  br label %"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from.exit"
"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from.exit":
  %_11.sroa.0.0 = phi i8 [ 0, %bb1.i ], [ 1, %bb2.i9 ]
  call void @llvm.lifetime.end.p0(i64 66, ptr %v.i)
  call void @llvm.experimental.noalias.scope.decl(metadata !575)
  call void @llvm.experimental.noalias.scope.decl(metadata !578)
  call void @llvm.experimental.noalias.scope.decl(metadata !580)
  call void @llvm.lifetime.start.p0(i64 0, ptr %e.i1)
  %1 = trunc nuw i8 %_11.sroa.0.0 to i1
  br i1 %1, label %bb2.i3, label %"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap.exit4", !prof !362
bb2.i3:
  call void @_ZN4core6result13unwrap_failed17h9e4c136384b1cfa3E(ptr noalias noundef nonnull readonly align 1 @alloc_00ae4b301f7fab8ac9617c03fcbd7274, i64 noundef 43, ptr noundef nonnull align 1 %e.i1, ptr noalias noundef readonly align 8 dereferenceable(32) @vtable.0, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_4e9e6836f1c35ae9e6b2c314e49cf28c) #13, !noalias !582
  unreachable
"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap.exit4":
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_10, ptr align 1 %_11.sroa.5, i64 66, i1 false), !alias.scope !582, !noalias !580
  call void @llvm.lifetime.end.p0(i64 0, ptr %e.i1)
  call void @llvm.lifetime.end.p0(i64 66, ptr %_11.sroa.5)
  call void @llvm.lifetime.start.p0(i64 66, ptr %_14)
  call void @llvm.lifetime.start.p0(i64 66, ptr %_15.sroa.5)
  call void @llvm.experimental.noalias.scope.decl(metadata !583)
  call void @llvm.experimental.noalias.scope.decl(metadata !586)
  call void @llvm.experimental.noalias.scope.decl(metadata !588)
  call void @llvm.experimental.noalias.scope.decl(metadata !591)
  %_3.i = icmp ugt i64 66, %b.1
  br i1 %_3.i, label %bb1.i20, label %"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index.exit", !prof !362
bb1.i20:
  call void @_ZN4core5slice5index26slice_start_index_len_fail17h1f1e39c09f57820bE(i64 noundef 66, i64 noundef %b.1, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_4e9e6836f1c35ae9e6b2c314e49cf28c) #13, !noalias !588
  unreachable
"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index.exit":
  %new_len.i = sub nuw i64 %b.1, 66
  %_13.i = getelementptr inbounds nuw i8, ptr %b.0, i64 66
  call void @llvm.experimental.noalias.scope.decl(metadata !593)
  call void @llvm.experimental.noalias.scope.decl(metadata !596)
  call void @llvm.experimental.noalias.scope.decl(metadata !598)
  call void @llvm.experimental.noalias.scope.decl(metadata !601)
  %_4.i13 = icmp eq i64 %new_len.i, 66
  br i1 %_4.i13, label %bb1.i15, label %bb2.i14
bb2.i14:
  call void @llvm.lifetime.start.p0(i64 66, ptr %v.i10)
  br label %"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from.exit18"
bb1.i15:
  call void @llvm.lifetime.start.p0(i64 66, ptr %v.i10)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %v.i10, ptr align 1 %_13.i, i64 66, i1 false), !noalias !598
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_15.sroa.5, ptr align 1 %v.i10, i64 66, i1 false), !noalias !601
  br label %"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from.exit18"
"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from.exit18":
  %_15.sroa.0.0 = phi i8 [ 0, %bb1.i15 ], [ 1, %bb2.i14 ]
  call void @llvm.lifetime.end.p0(i64 66, ptr %v.i10)
  call void @llvm.experimental.noalias.scope.decl(metadata !603)
  call void @llvm.experimental.noalias.scope.decl(metadata !606)
  call void @llvm.experimental.noalias.scope.decl(metadata !608)
  call void @llvm.lifetime.start.p0(i64 0, ptr %e.i)
  %2 = trunc nuw i8 %_15.sroa.0.0 to i1
  br i1 %2, label %bb2.i, label %"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap.exit", !prof !362
bb2.i:
  call void @_ZN4core6result13unwrap_failed17h9e4c136384b1cfa3E(ptr noalias noundef nonnull readonly align 1 @alloc_00ae4b301f7fab8ac9617c03fcbd7274, i64 noundef 43, ptr noundef nonnull align 1 %e.i, ptr noalias noundef readonly align 8 dereferenceable(32) @vtable.0, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_4e9e6836f1c35ae9e6b2c314e49cf28c) #13, !noalias !610
  unreachable
"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap.exit":
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_14, ptr align 1 %_15.sroa.5, i64 66, i1 false), !alias.scope !610, !noalias !608
  call void @llvm.lifetime.end.p0(i64 0, ptr %e.i)
  call void @llvm.lifetime.end.p0(i64 66, ptr %_15.sroa.5)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_9, ptr align 1 %_10, i64 66, i1 false)
  %3 = getelementptr inbounds nuw [66 x i8], ptr %_9, i64 1
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %3, ptr align 1 %_14, i64 66, i1 false)
  call void @llvm.lifetime.end.p0(i64 66, ptr %_14)
  call void @llvm.lifetime.end.p0(i64 66, ptr %_10)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_8, ptr align 1 %_9, i64 132, i1 false)
  call void @llvm.lifetime.end.p0(i64 132, ptr %_9)
  %4 = getelementptr inbounds i8, ptr %_0, i64 1
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %4, ptr align 1 %_8, i64 132, i1 false)
  store i8 0, ptr %_0, align 1
  call void @llvm.lifetime.end.p0(i64 132, ptr %_8)
  br label %bb13
bb13:
  ret void
}
define internal { ptr, i64 } @"<fastp::curve::Signature<48> as core::convert::AsRef<[u8]>>::as_ref"(ptr noalias noundef readonly align 1 dereferenceable(96) %self) unnamed_addr #1 {
start:
  call void @llvm.experimental.noalias.scope.decl(metadata !611)
  %0 = insertvalue { ptr, i64 } poison, ptr %self, 0
  %1 = insertvalue { ptr, i64 } %0, i64 96, 1
  ret { ptr, i64 } %1
}
define internal { ptr, i64 } @"<fastp::curve::Signature<66> as core::convert::AsRef<[u8]>>::as_ref"(ptr noalias noundef readonly align 1 dereferenceable(132) %self) unnamed_addr #1 {
start:
  call void @llvm.experimental.noalias.scope.decl(metadata !614)
  %0 = insertvalue { ptr, i64 } poison, ptr %self, 0
  %1 = insertvalue { ptr, i64 } %0, i64 132, 1
  ret { ptr, i64 } %1
}
declare i32 @rust_eh_personality(...) unnamed_addr #3
declare void @llvm.memcpy.p0.p0.i64(ptr noalias nocapture writeonly, ptr noalias nocapture readonly, i64, i1 immarg) #4
declare void @llvm.lifetime.start.p0(i64 immarg, ptr nocapture) #5
declare void @llvm.lifetime.end.p0(i64 immarg, ptr nocapture) #5
declare void @llvm.memmove.p0.p0.i64(ptr nocapture writeonly, ptr nocapture readonly, i64, i1 immarg) #4
declare void @llvm.assume(i1 noundef) #6
declare { i32, i1 } @llvm.uadd.with.overflow.i32(i32, i32) #7
declare void @_ZN4core6result13unwrap_failed17h9e4c136384b1cfa3E(ptr noalias noundef nonnull readonly align 1, i64 noundef, ptr noundef nonnull align 1, ptr noalias noundef readonly align 8 dereferenceable(32), ptr noalias noundef readonly align 8 dereferenceable(24)) unnamed_addr #8
declare void @_ZN4core5slice5index24slice_end_index_len_fail17heb50b9bbe4663132E(i64 noundef, i64 noundef, ptr noalias noundef readonly align 8 dereferenceable(24)) unnamed_addr #8
declare void @_ZN4core5slice5index22slice_index_order_fail17h7a48bcbdaef81cf2E(i64 noundef, i64 noundef, ptr noalias noundef readonly align 8 dereferenceable(24)) unnamed_addr #8
declare void @_ZN4core5slice5index26slice_start_index_len_fail17h1f1e39c09f57820bE(i64 noundef, i64 noundef, ptr noalias noundef readonly align 8 dereferenceable(24)) unnamed_addr #8
declare noundef zeroext i1 @_ZN4core3fmt9Formatter3pad17hc784607861ff6ba9E(ptr noalias noundef align 8 dereferenceable(24), ptr noalias noundef nonnull readonly align 1, i64 noundef) unnamed_addr #1
declare i64 @llvm.x86.xgetbv(i32) unnamed_addr #9
declare noundef zeroext i1 @_ZN4core3fmt9Formatter25debug_tuple_field1_finish17h262e6421f0e66e33E(ptr noalias noundef align 8 dereferenceable(24), ptr noalias noundef nonnull readonly align 1, i64 noundef, ptr noundef nonnull align 1, ptr noalias noundef readonly align 8 dereferenceable(32)) unnamed_addr #1
declare void @_ZN4core9panicking18panic_bounds_check17hfa2ac8420ad021dcE(i64 noundef, i64 noundef, ptr noalias noundef readonly align 8 dereferenceable(24)) unnamed_addr #10
declare void @llvm.memset.p0.i64(ptr nocapture writeonly, i8, i64, i1 immarg) #11
declare void @llvm.experimental.noalias.scope.decl(metadata) #12
attributes #0 = { alwaysinline nonlazybind uwtable "probe-stack"="inline-asm" "target-cpu"="x86-64" }
attributes #1 = { nonlazybind uwtable "probe-stack"="inline-asm" "target-cpu"="x86-64" }
attributes #2 = { nounwind nonlazybind uwtable "probe-stack"="inline-asm" "target-cpu"="x86-64" }
attributes #3 = { nonlazybind "target-cpu"="x86-64" }
attributes #4 = { nocallback nofree nounwind willreturn memory(argmem: readwrite) }
attributes #5 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #6 = { nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write) }
attributes #7 = { nocallback nofree nosync nounwind speculatable willreturn memory(none) }
attributes #8 = { cold noinline noreturn nonlazybind uwtable "probe-stack"="inline-asm" "target-cpu"="x86-64" }
attributes #9 = { nounwind }
attributes #10 = { cold minsize noinline noreturn nonlazybind optsize uwtable "probe-stack"="inline-asm" "target-cpu"="x86-64" }
attributes #11 = { nocallback nofree nounwind willreturn memory(argmem: write) }
attributes #12 = { nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: readwrite) }
attributes #13 = { noreturn }
!llvm.module.flags = !{!0, !1}
!llvm.ident = !{!2}
!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{i32 2, !"RtLibUseGOT", i32 1}
!2 = !{!"rustc version 1.89.0 (29483883e 2025-08-04)"}
!3 = !{!4}
!4 = distinct !{!4, !5, !"_ZN45_$LT$$LP$$RP$$u20$as$u20$core..fmt..Debug$GT$3fmt17h19012004e231d240E: %f"}
!5 = distinct !{!5, !"_ZN45_$LT$$LP$$RP$$u20$as$u20$core..fmt..Debug$GT$3fmt17h19012004e231d240E"}
!6 = !{!7}
!7 = distinct !{!7, !8, !"<&mut [u64] as core::convert::AsMut<[u64]>>::as_mut: %self"}
!8 = distinct !{!8, !"<&mut [u64] as core::convert::AsMut<[u64]>>::as_mut"}
!9 = !{}
!10 = !{i64 8}
!11 = !{!12}
!12 = distinct !{!12, !13, !"<[u64] as core::convert::AsMut<[u64]>>::as_mut: %self.0"}
!13 = distinct !{!13, !"<[u64] as core::convert::AsMut<[u64]>>::as_mut"}
!14 = !{!15}
!15 = distinct !{!15, !16, !"<&mut [u64] as core::convert::AsMut<[u64]>>::as_mut: %self"}
!16 = distinct !{!16, !"<&mut [u64] as core::convert::AsMut<[u64]>>::as_mut"}
!17 = !{!18}
!18 = distinct !{!18, !19, !"<[u64] as core::convert::AsMut<[u64]>>::as_mut: %self.0"}
!19 = distinct !{!19, !"<[u64] as core::convert::AsMut<[u64]>>::as_mut"}
!20 = !{i8 0, i8 16}
!21 = !{!22}
!22 = distinct !{!22, !23, !"<core::result::Result<fastp::curve::Point<48>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<48>::{closure#1}>: %self"}
!23 = distinct !{!23, !"<core::result::Result<fastp::curve::Point<48>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<48>::{closure#1}>"}
!24 = !{!25}
!25 = distinct !{!25, !23, !"<core::result::Result<fastp::curve::Point<48>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<48>::{closure#1}>: %f"}
!26 = !{i8 0, i8 2}
!27 = !{!22, !25}
!28 = !{!29}
!29 = distinct !{!29, !30, !"fastp::curve::driver::through::<48>::{closure#1}: %_1"}
!30 = distinct !{!30, !"fastp::curve::driver::through::<48>::{closure#1}"}
!31 = !{!32}
!32 = distinct !{!32, !30, !"fastp::curve::driver::through::<48>::{closure#1}: %x"}
!33 = !{!29, !22}
!34 = !{!35}
!35 = distinct !{!35, !36, !"fastp::curve::driver::through::<48>::{closure#0}: %_1"}
!36 = distinct !{!36, !"fastp::curve::driver::through::<48>::{closure#0}"}
!37 = !{!38}
!38 = distinct !{!38, !36, !"fastp::curve::driver::through::<48>::{closure#0}: %b.0"}
!39 = !{!40}
!40 = distinct !{!40, !41, !"<[u8]>::as_ptr: %self.0"}
!41 = distinct !{!41, !"<[u8]>::as_ptr"}
!42 = !{!35, !22}
!43 = !{!44}
!44 = distinct !{!44, !45, !"<core::result::Result<fastp::curve::Signature<48>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<48>::{closure#2}>: %self"}
!45 = distinct !{!45, !"<core::result::Result<fastp::curve::Signature<48>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<48>::{closure#2}>"}
!46 = !{!47}
!47 = distinct !{!47, !45, !"<core::result::Result<fastp::curve::Signature<48>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<48>::{closure#2}>: %f"}
!48 = !{!44, !47}
!49 = !{!50}
!50 = distinct !{!50, !51, !"fastp::curve::driver::through::<48>::{closure#2}: %_1"}
!51 = distinct !{!51, !"fastp::curve::driver::through::<48>::{closure#2}"}
!52 = !{!53}
!53 = distinct !{!53, !51, !"fastp::curve::driver::through::<48>::{closure#2}: %x"}
!54 = !{!50, !44}
!55 = !{!56}
!56 = distinct !{!56, !57, !"fastp::curve::driver::through::<48>::{closure#0}: %_1"}
!57 = distinct !{!57, !"fastp::curve::driver::through::<48>::{closure#0}"}
!58 = !{!59}
!59 = distinct !{!59, !57, !"fastp::curve::driver::through::<48>::{closure#0}: %b.0"}
!60 = !{!61}
!61 = distinct !{!61, !62, !"<[u8]>::as_ptr: %self.0"}
!62 = distinct !{!62, !"<[u8]>::as_ptr"}
!63 = !{!56, !44}
!64 = !{!65}
!65 = distinct !{!65, !66, !"<core::result::Result<fastp::curve::Point<66>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<66>::{closure#1}>: %self"}
!66 = distinct !{!66, !"<core::result::Result<fastp::curve::Point<66>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<66>::{closure#1}>"}
!67 = !{!68}
!68 = distinct !{!68, !66, !"<core::result::Result<fastp::curve::Point<66>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<66>::{closure#1}>: %f"}
!69 = !{!65, !68}
!70 = !{!71}
!71 = distinct !{!71, !72, !"fastp::curve::driver::through::<66>::{closure#1}: %_1"}
!72 = distinct !{!72, !"fastp::curve::driver::through::<66>::{closure#1}"}
!73 = !{!74}
!74 = distinct !{!74, !72, !"fastp::curve::driver::through::<66>::{closure#1}: %x"}
!75 = !{!71, !65}
!76 = !{!77}
!77 = distinct !{!77, !78, !"fastp::curve::driver::through::<66>::{closure#0}: %_1"}
!78 = distinct !{!78, !"fastp::curve::driver::through::<66>::{closure#0}"}
!79 = !{!80}
!80 = distinct !{!80, !78, !"fastp::curve::driver::through::<66>::{closure#0}: %b.0"}
!81 = !{!82}
!82 = distinct !{!82, !83, !"<[u8]>::as_ptr: %self.0"}
!83 = distinct !{!83, !"<[u8]>::as_ptr"}
!84 = !{!77, !65}
!85 = !{!86}
!86 = distinct !{!86, !87, !"<core::result::Result<fastp::curve::Signature<66>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<66>::{closure#2}>: %self"}
!87 = distinct !{!87, !"<core::result::Result<fastp::curve::Signature<66>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<66>::{closure#2}>"}
!88 = !{!89}
!89 = distinct !{!89, !87, !"<core::result::Result<fastp::curve::Signature<66>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<66>::{closure#2}>: %f"}
!90 = !{!86, !89}
!91 = !{!92}
!92 = distinct !{!92, !93, !"fastp::curve::driver::through::<66>::{closure#2}: %_1"}
!93 = distinct !{!93, !"fastp::curve::driver::through::<66>::{closure#2}"}
!94 = !{!95}
!95 = distinct !{!95, !93, !"fastp::curve::driver::through::<66>::{closure#2}: %x"}
!96 = !{!92, !86}
!97 = !{!98}
!98 = distinct !{!98, !99, !"fastp::curve::driver::through::<66>::{closure#0}: %_1"}
!99 = distinct !{!99, !"fastp::curve::driver::through::<66>::{closure#0}"}
!100 = !{!101}
!101 = distinct !{!101, !99, !"fastp::curve::driver::through::<66>::{closure#0}: %b.0"}
!102 = !{!103}
!103 = distinct !{!103, !104, !"<[u8]>::as_ptr: %self.0"}
!104 = distinct !{!104, !"<[u8]>::as_ptr"}
!105 = !{!98, !86}
!106 = !{!107}
!107 = distinct !{!107, !108, !"core::mem::drop::<fastp::curve::Peer<48, &mut [u64]>>: %_x"}
!108 = distinct !{!108, !"core::mem::drop::<fastp::curve::Peer<48, &mut [u64]>>"}
!109 = !{!110}
!110 = distinct !{!110, !111, !"core::ptr::drop_in_place::<fastp::curve::Peer<48, &mut [u64]>>: %_1"}
!111 = distinct !{!111, !"core::ptr::drop_in_place::<fastp::curve::Peer<48, &mut [u64]>>"}
!112 = !{!113}
!113 = distinct !{!113, !114, !"core::ptr::drop_in_place::<fastp::system::Secret<48>>: %_1"}
!114 = distinct !{!114, !"core::ptr::drop_in_place::<fastp::system::Secret<48>>"}
!115 = !{!116}
!116 = distinct !{!116, !117, !"<*mut fastp::system::Secret<48>>::write: %val"}
!117 = distinct !{!117, !"<*mut fastp::system::Secret<48>>::write"}
!118 = !{!119}
!119 = distinct !{!119, !120, !"<*mut fastp::curve::Work>::write: %val"}
!120 = distinct !{!120, !"<*mut fastp::curve::Work>::write"}
!121 = !{!122}
!122 = distinct !{!122, !123, !"<*mut fastp::curve::Work>::write: %val"}
!123 = distinct !{!123, !"<*mut fastp::curve::Work>::write"}
!124 = !{!125}
!125 = distinct !{!125, !126, !"core::mem::drop::<fastp::curve::Peer<66, &mut [u64]>>: %_x"}
!126 = distinct !{!126, !"core::mem::drop::<fastp::curve::Peer<66, &mut [u64]>>"}
!127 = !{!128}
!128 = distinct !{!128, !129, !"core::ptr::drop_in_place::<fastp::curve::Peer<66, &mut [u64]>>: %_1"}
!129 = distinct !{!129, !"core::ptr::drop_in_place::<fastp::curve::Peer<66, &mut [u64]>>"}
!130 = !{!131}
!131 = distinct !{!131, !132, !"core::ptr::drop_in_place::<fastp::system::Secret<66>>: %_1"}
!132 = distinct !{!132, !"core::ptr::drop_in_place::<fastp::system::Secret<66>>"}
!133 = !{!134}
!134 = distinct !{!134, !135, !"<*mut fastp::system::Secret<66>>::write: %val"}
!135 = distinct !{!135, !"<*mut fastp::system::Secret<66>>::write"}
!136 = !{!137}
!137 = distinct !{!137, !138, !"<*mut fastp::curve::Work>::write: %val"}
!138 = distinct !{!138, !"<*mut fastp::curve::Work>::write"}
!139 = !{!140}
!140 = distinct !{!140, !141, !"<*mut fastp::curve::Work>::write: %val"}
!141 = distinct !{!141, !"<*mut fastp::curve::Work>::write"}
!142 = !{!143}
!143 = distinct !{!143, !144, !"_ZN4core3num23_$LT$impl$u20$usize$GT$8div_ceil17ha9820d06cea317e5E: argument 0"}
!144 = distinct !{!144, !"_ZN4core3num23_$LT$impl$u20$usize$GT$8div_ceil17ha9820d06cea317e5E"}
!145 = !{!146}
!146 = distinct !{!146, !147, !"_ZN4core3num23_$LT$impl$u20$usize$GT$8div_ceil17ha9820d06cea317e5E: argument 0"}
!147 = distinct !{!147, !"_ZN4core3num23_$LT$impl$u20$usize$GT$8div_ceil17ha9820d06cea317e5E"}
!148 = !{!149}
!149 = distinct !{!149, !150, !"<[u8]>::fill: %self.0"}
!150 = distinct !{!150, !"<[u8]>::fill"}
!151 = !{!152}
!152 = distinct !{!152, !153, !"<[u8] as core::slice::specialize::SpecFill<u8>>::spec_fill: %self.0"}
!153 = distinct !{!153, !"<[u8] as core::slice::specialize::SpecFill<u8>>::spec_fill"}
!154 = !{!155}
!155 = distinct !{!155, !156, !"<core::slice::iter::IterMut<u8> as core::iter::traits::iterator::Iterator>::next: %self"}
!156 = distinct !{!156, !"<core::slice::iter::IterMut<u8> as core::iter::traits::iterator::Iterator>::next"}
!157 = !{!158}
!158 = distinct !{!158, !159, !"<[u64]>::fill: %self.0"}
!159 = distinct !{!159, !"<[u64]>::fill"}
!160 = !{!161}
!161 = distinct !{!161, !162, !"<[u64] as core::slice::specialize::SpecFill<u64>>::spec_fill: %self.0"}
!162 = distinct !{!162, !"<[u64] as core::slice::specialize::SpecFill<u64>>::spec_fill"}
!163 = !{!164}
!164 = distinct !{!164, !165, !"<core::slice::iter::IterMut<u64> as core::iter::traits::iterator::Iterator>::next: %self"}
!165 = distinct !{!165, !"<core::slice::iter::IterMut<u64> as core::iter::traits::iterator::Iterator>::next"}
!166 = !{!167}
!167 = distinct !{!167, !168, !"<[u8]>::as_mut_ptr: %self.0"}
!168 = distinct !{!168, !"<[u8]>::as_mut_ptr"}
!169 = !{i64 0}
!170 = !{!171}
!171 = distinct !{!171, !172, !"<[u64]>::as_mut_ptr: %self.0"}
!172 = distinct !{!172, !"<[u64]>::as_mut_ptr"}
!173 = !{!174}
!174 = distinct !{!174, !175, !"_ZN4core9core_arch3x865cpuid7__cpuid17h855d8d14d1b46e28E: %_0"}
!175 = distinct !{!175, !"_ZN4core9core_arch3x865cpuid7__cpuid17h855d8d14d1b46e28E"}
!176 = !{i64 0}
!177 = !{!178}
!178 = distinct !{!178, !179, !"_ZN4core9core_arch3x865cpuid7__cpuid17h855d8d14d1b46e28E: %_0"}
!179 = distinct !{!179, !"_ZN4core9core_arch3x865cpuid7__cpuid17h855d8d14d1b46e28E"}
!180 = !{!181}
!181 = distinct !{!181, !182, !"fastp::arch::detect::{closure#0}: %bits.0"}
!182 = distinct !{!182, !"fastp::arch::detect::{closure#0}"}
!183 = !{!184}
!184 = distinct !{!184, !185, !"<[u32]>::iter: %self.0"}
!185 = distinct !{!185, !"<[u32]>::iter"}
!186 = !{!187}
!187 = distinct !{!187, !188, !"<core::slice::iter::Iter<u32>>::new: %slice.0"}
!188 = distinct !{!188, !"<core::slice::iter::Iter<u32>>::new"}
!189 = !{!190}
!190 = distinct !{!190, !191, !"<core::slice::iter::Iter<u32> as core::iter::traits::iterator::Iterator>::fold::<bool, fastp::arch::detect::{closure#0}::{closure#0}>: argument 0"}
!191 = distinct !{!191, !"<core::slice::iter::Iter<u32> as core::iter::traits::iterator::Iterator>::fold::<bool, fastp::arch::detect::{closure#0}::{closure#0}>"}
!192 = !{!193}
!193 = distinct !{!193, !194, !"fastp::arch::detect::{closure#0}::{closure#0}: %_1"}
!194 = distinct !{!194, !"fastp::arch::detect::{closure#0}::{closure#0}"}
!195 = !{!196}
!196 = distinct !{!196, !194, !"fastp::arch::detect::{closure#0}::{closure#0}: %b"}
!197 = !{!198}
!198 = distinct !{!198, !199, !"_ZN58_$LT$u64$u20$as$u20$core..ops..bit..Shr$LT$$RF$u32$GT$$GT$3shr17h1ece0d0fe8c13105E: %other"}
!199 = distinct !{!199, !"_ZN58_$LT$u64$u20$as$u20$core..ops..bit..Shr$LT$$RF$u32$GT$$GT$3shr17h1ece0d0fe8c13105E"}
!200 = !{!198, !196}
!201 = !{!202}
!202 = distinct !{!202, !203, !"_ZN4core9core_arch3x865cpuid13__cpuid_count17h2d5e0f18087ed3c1E: %_0"}
!203 = distinct !{!203, !"_ZN4core9core_arch3x865cpuid13__cpuid_count17h2d5e0f18087ed3c1E"}
!204 = !{!205}
!205 = distinct !{!205, !206, !"fastp::arch::detect::{closure#0}: %bits.0"}
!206 = distinct !{!206, !"fastp::arch::detect::{closure#0}"}
!207 = !{!208}
!208 = distinct !{!208, !209, !"<[u32]>::iter: %self.0"}
!209 = distinct !{!209, !"<[u32]>::iter"}
!210 = !{!211}
!211 = distinct !{!211, !212, !"<core::slice::iter::Iter<u32>>::new: %slice.0"}
!212 = distinct !{!212, !"<core::slice::iter::Iter<u32>>::new"}
!213 = !{!214}
!214 = distinct !{!214, !215, !"<core::slice::iter::Iter<u32> as core::iter::traits::iterator::Iterator>::fold::<bool, fastp::arch::detect::{closure#0}::{closure#0}>: argument 0"}
!215 = distinct !{!215, !"<core::slice::iter::Iter<u32> as core::iter::traits::iterator::Iterator>::fold::<bool, fastp::arch::detect::{closure#0}::{closure#0}>"}
!216 = !{!217}
!217 = distinct !{!217, !218, !"fastp::arch::detect::{closure#0}::{closure#0}: %_1"}
!218 = distinct !{!218, !"fastp::arch::detect::{closure#0}::{closure#0}"}
!219 = !{!220}
!220 = distinct !{!220, !218, !"fastp::arch::detect::{closure#0}::{closure#0}: %b"}
!221 = !{!222}
!222 = distinct !{!222, !223, !"_ZN58_$LT$u64$u20$as$u20$core..ops..bit..Shr$LT$$RF$u32$GT$$GT$3shr17h1ece0d0fe8c13105E: %other"}
!223 = distinct !{!223, !"_ZN58_$LT$u64$u20$as$u20$core..ops..bit..Shr$LT$$RF$u32$GT$$GT$3shr17h1ece0d0fe8c13105E"}
!224 = !{!222, !220}
!225 = !{!226}
!226 = distinct !{!226, !227, !"fastp::arch::detect::{closure#0}: %bits.0"}
!227 = distinct !{!227, !"fastp::arch::detect::{closure#0}"}
!228 = !{!229}
!229 = distinct !{!229, !230, !"<[u32]>::iter: %self.0"}
!230 = distinct !{!230, !"<[u32]>::iter"}
!231 = !{!232}
!232 = distinct !{!232, !233, !"<core::slice::iter::Iter<u32>>::new: %slice.0"}
!233 = distinct !{!233, !"<core::slice::iter::Iter<u32>>::new"}
!234 = !{!235}
!235 = distinct !{!235, !236, !"<core::slice::iter::Iter<u32> as core::iter::traits::iterator::Iterator>::fold::<bool, fastp::arch::detect::{closure#0}::{closure#0}>: argument 0"}
!236 = distinct !{!236, !"<core::slice::iter::Iter<u32> as core::iter::traits::iterator::Iterator>::fold::<bool, fastp::arch::detect::{closure#0}::{closure#0}>"}
!237 = !{!238}
!238 = distinct !{!238, !239, !"fastp::arch::detect::{closure#0}::{closure#0}: %_1"}
!239 = distinct !{!239, !"fastp::arch::detect::{closure#0}::{closure#0}"}
!240 = !{!241}
!241 = distinct !{!241, !239, !"fastp::arch::detect::{closure#0}::{closure#0}: %b"}
!242 = !{!243}
!243 = distinct !{!243, !244, !"_ZN58_$LT$u64$u20$as$u20$core..ops..bit..Shr$LT$$RF$u32$GT$$GT$3shr17h1ece0d0fe8c13105E: %other"}
!244 = distinct !{!244, !"_ZN58_$LT$u64$u20$as$u20$core..ops..bit..Shr$LT$$RF$u32$GT$$GT$3shr17h1ece0d0fe8c13105E"}
!245 = !{!243, !241}
!246 = !{!247}
!247 = distinct !{!247, !248, !"fastp::arch::detect::{closure#0}: %bits.0"}
!248 = distinct !{!248, !"fastp::arch::detect::{closure#0}"}
!249 = !{!250}
!250 = distinct !{!250, !251, !"<[u32]>::iter: %self.0"}
!251 = distinct !{!251, !"<[u32]>::iter"}
!252 = !{!253}
!253 = distinct !{!253, !254, !"<core::slice::iter::Iter<u32>>::new: %slice.0"}
!254 = distinct !{!254, !"<core::slice::iter::Iter<u32>>::new"}
!255 = !{!256}
!256 = distinct !{!256, !257, !"<core::slice::iter::Iter<u32> as core::iter::traits::iterator::Iterator>::fold::<bool, fastp::arch::detect::{closure#0}::{closure#0}>: argument 0"}
!257 = distinct !{!257, !"<core::slice::iter::Iter<u32> as core::iter::traits::iterator::Iterator>::fold::<bool, fastp::arch::detect::{closure#0}::{closure#0}>"}
!258 = !{!259}
!259 = distinct !{!259, !260, !"fastp::arch::detect::{closure#0}::{closure#0}: %_1"}
!260 = distinct !{!260, !"fastp::arch::detect::{closure#0}::{closure#0}"}
!261 = !{!262}
!262 = distinct !{!262, !260, !"fastp::arch::detect::{closure#0}::{closure#0}: %b"}
!263 = !{!264}
!264 = distinct !{!264, !265, !"_ZN58_$LT$u64$u20$as$u20$core..ops..bit..Shr$LT$$RF$u32$GT$$GT$3shr17h1ece0d0fe8c13105E: %other"}
!265 = distinct !{!265, !"_ZN58_$LT$u64$u20$as$u20$core..ops..bit..Shr$LT$$RF$u32$GT$$GT$3shr17h1ece0d0fe8c13105E"}
!266 = !{!264, !262}
!267 = !{!268}
!268 = distinct !{!268, !269, !"fastp::arch::detect::{closure#0}: %bits.0"}
!269 = distinct !{!269, !"fastp::arch::detect::{closure#0}"}
!270 = !{!271}
!271 = distinct !{!271, !272, !"<[u32]>::iter: %self.0"}
!272 = distinct !{!272, !"<[u32]>::iter"}
!273 = !{!274}
!274 = distinct !{!274, !275, !"<core::slice::iter::Iter<u32>>::new: %slice.0"}
!275 = distinct !{!275, !"<core::slice::iter::Iter<u32>>::new"}
!276 = !{!277}
!277 = distinct !{!277, !278, !"<core::slice::iter::Iter<u32> as core::iter::traits::iterator::Iterator>::fold::<bool, fastp::arch::detect::{closure#0}::{closure#0}>: argument 0"}
!278 = distinct !{!278, !"<core::slice::iter::Iter<u32> as core::iter::traits::iterator::Iterator>::fold::<bool, fastp::arch::detect::{closure#0}::{closure#0}>"}
!279 = !{!280}
!280 = distinct !{!280, !281, !"fastp::arch::detect::{closure#0}::{closure#0}: %_1"}
!281 = distinct !{!281, !"fastp::arch::detect::{closure#0}::{closure#0}"}
!282 = !{!283}
!283 = distinct !{!283, !281, !"fastp::arch::detect::{closure#0}::{closure#0}: %b"}
!284 = !{!285}
!285 = distinct !{!285, !286, !"_ZN58_$LT$u64$u20$as$u20$core..ops..bit..Shr$LT$$RF$u32$GT$$GT$3shr17h1ece0d0fe8c13105E: %other"}
!286 = distinct !{!286, !"_ZN58_$LT$u64$u20$as$u20$core..ops..bit..Shr$LT$$RF$u32$GT$$GT$3shr17h1ece0d0fe8c13105E"}
!287 = !{!285, !283}
!288 = !{!289}
!289 = distinct !{!289, !290, !"fastp::arch::detect::{closure#0}: %bits.0"}
!290 = distinct !{!290, !"fastp::arch::detect::{closure#0}"}
!291 = !{!292}
!292 = distinct !{!292, !293, !"<[u32]>::iter: %self.0"}
!293 = distinct !{!293, !"<[u32]>::iter"}
!294 = !{!295}
!295 = distinct !{!295, !296, !"<core::slice::iter::Iter<u32>>::new: %slice.0"}
!296 = distinct !{!296, !"<core::slice::iter::Iter<u32>>::new"}
!297 = !{!298}
!298 = distinct !{!298, !299, !"<core::slice::iter::Iter<u32> as core::iter::traits::iterator::Iterator>::fold::<bool, fastp::arch::detect::{closure#0}::{closure#0}>: argument 0"}
!299 = distinct !{!299, !"<core::slice::iter::Iter<u32> as core::iter::traits::iterator::Iterator>::fold::<bool, fastp::arch::detect::{closure#0}::{closure#0}>"}
!300 = !{!301}
!301 = distinct !{!301, !302, !"fastp::arch::detect::{closure#0}::{closure#0}: %_1"}
!302 = distinct !{!302, !"fastp::arch::detect::{closure#0}::{closure#0}"}
!303 = !{!304}
!304 = distinct !{!304, !302, !"fastp::arch::detect::{closure#0}::{closure#0}: %b"}
!305 = !{!306}
!306 = distinct !{!306, !307, !"_ZN58_$LT$u64$u20$as$u20$core..ops..bit..Shr$LT$$RF$u32$GT$$GT$3shr17h1ece0d0fe8c13105E: %other"}
!307 = distinct !{!307, !"_ZN58_$LT$u64$u20$as$u20$core..ops..bit..Shr$LT$$RF$u32$GT$$GT$3shr17h1ece0d0fe8c13105E"}
!308 = !{!306, !304}
!309 = !{!310}
!310 = distinct !{!310, !311, !"fastp::arch::detect::{closure#0}: %bits.0"}
!311 = distinct !{!311, !"fastp::arch::detect::{closure#0}"}
!312 = !{!313}
!313 = distinct !{!313, !314, !"<[u32]>::iter: %self.0"}
!314 = distinct !{!314, !"<[u32]>::iter"}
!315 = !{!316}
!316 = distinct !{!316, !317, !"<core::slice::iter::Iter<u32>>::new: %slice.0"}
!317 = distinct !{!317, !"<core::slice::iter::Iter<u32>>::new"}
!318 = !{!319}
!319 = distinct !{!319, !320, !"<core::slice::iter::Iter<u32> as core::iter::traits::iterator::Iterator>::fold::<bool, fastp::arch::detect::{closure#0}::{closure#0}>: argument 0"}
!320 = distinct !{!320, !"<core::slice::iter::Iter<u32> as core::iter::traits::iterator::Iterator>::fold::<bool, fastp::arch::detect::{closure#0}::{closure#0}>"}
!321 = !{!322}
!322 = distinct !{!322, !323, !"fastp::arch::detect::{closure#0}::{closure#0}: %_1"}
!323 = distinct !{!323, !"fastp::arch::detect::{closure#0}::{closure#0}"}
!324 = !{!325}
!325 = distinct !{!325, !323, !"fastp::arch::detect::{closure#0}::{closure#0}: %b"}
!326 = !{!327}
!327 = distinct !{!327, !328, !"_ZN58_$LT$u64$u20$as$u20$core..ops..bit..Shr$LT$$RF$u32$GT$$GT$3shr17h1ece0d0fe8c13105E: %other"}
!328 = distinct !{!328, !"_ZN58_$LT$u64$u20$as$u20$core..ops..bit..Shr$LT$$RF$u32$GT$$GT$3shr17h1ece0d0fe8c13105E"}
!329 = !{!327, !325}
!330 = !{!331}
!331 = distinct !{!331, !332, !"<[(bool, u32)]>::iter: %self.0"}
!332 = distinct !{!332, !"<[(bool, u32)]>::iter"}
!333 = !{!334}
!334 = distinct !{!334, !335, !"<core::slice::iter::Iter<(bool, u32)>>::new: %slice.0"}
!335 = distinct !{!335, !"<core::slice::iter::Iter<(bool, u32)>>::new"}
!336 = !{!337}
!337 = distinct !{!337, !338, !"core::iter::adapters::map::map_fold::<&(bool, u32), u32, u32, fastp::arch::detect::{closure#1}, <u32 as core::iter::traits::accum::Sum>::sum<core::iter::adapters::map::Map<core::slice::iter::Iter<(bool, u32)>, fastp::arch::detect::{closure#1}>>::{closure#0}>::{closure#0}: %_1"}
!338 = distinct !{!338, !"core::iter::adapters::map::map_fold::<&(bool, u32), u32, u32, fastp::arch::detect::{closure#1}, <u32 as core::iter::traits::accum::Sum>::sum<core::iter::adapters::map::Map<core::slice::iter::Iter<(bool, u32)>, fastp::arch::detect::{closure#1}>>::{closure#0}>::{closure#0}"}
!339 = !{!340}
!340 = distinct !{!340, !338, !"core::iter::adapters::map::map_fold::<&(bool, u32), u32, u32, fastp::arch::detect::{closure#1}, <u32 as core::iter::traits::accum::Sum>::sum<core::iter::adapters::map::Map<core::slice::iter::Iter<(bool, u32)>, fastp::arch::detect::{closure#1}>>::{closure#0}>::{closure#0}: %elt"}
!341 = !{!342}
!342 = distinct !{!342, !343, !"fastp::arch::detect::{closure#1}: %_2"}
!343 = distinct !{!343, !"fastp::arch::detect::{closure#1}"}
!344 = !{!345}
!345 = distinct !{!345, !346, !"<core::result::Result<fastp::curve::Point<48>, fastp::curve::Error> as core::ops::try_trait::FromResidual<core::result::Result<core::convert::Infallible, fastp::curve::Error>>>::from_residual: %_0"}
!346 = distinct !{!346, !"<core::result::Result<fastp::curve::Point<48>, fastp::curve::Error> as core::ops::try_trait::FromResidual<core::result::Result<core::convert::Infallible, fastp::curve::Error>>>::from_residual"}
!347 = !{!348}
!348 = distinct !{!348, !349, !"<[u8] as core::ops::index::Index<core::ops::range::RangeTo<usize>>>::index: %self.0"}
!349 = distinct !{!349, !"<[u8] as core::ops::index::Index<core::ops::range::RangeTo<usize>>>::index"}
!350 = !{!351}
!351 = distinct !{!351, !349, !"<[u8] as core::ops::index::Index<core::ops::range::RangeTo<usize>>>::index: argument 1"}
!352 = !{!353}
!353 = distinct !{!353, !354, !"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index: %slice.0"}
!354 = distinct !{!354, !"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index"}
!355 = !{!356}
!356 = distinct !{!356, !354, !"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index: argument 1"}
!357 = !{!358}
!358 = distinct !{!358, !359, !"<core::ops::range::Range<usize> as core::slice::index::SliceIndex<[u8]>>::index: %slice.0"}
!359 = distinct !{!359, !"<core::ops::range::Range<usize> as core::slice::index::SliceIndex<[u8]>>::index"}
!360 = !{!361}
!361 = distinct !{!361, !359, !"<core::ops::range::Range<usize> as core::slice::index::SliceIndex<[u8]>>::index: argument 1"}
!362 = !{!"branch_weights", !"expected", i32 1, i32 2000}
!363 = !{!358, !353}
!364 = !{!365}
!365 = distinct !{!365, !366, !"<&[u8] as core::convert::TryInto<[u8; 48]>>::try_into: %_0"}
!366 = distinct !{!366, !"<&[u8] as core::convert::TryInto<[u8; 48]>>::try_into"}
!367 = !{!368}
!368 = distinct !{!368, !366, !"<&[u8] as core::convert::TryInto<[u8; 48]>>::try_into: %self.0"}
!369 = !{!370}
!370 = distinct !{!370, !371, !"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from: %_0"}
!371 = distinct !{!371, !"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from"}
!372 = !{!373}
!373 = distinct !{!373, !371, !"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from: %slice.0"}
!374 = !{!375}
!375 = distinct !{!375, !376, !"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap: %t"}
!376 = distinct !{!376, !"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap"}
!377 = !{!378}
!378 = distinct !{!378, !376, !"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap: %self"}
!379 = !{!380}
!380 = distinct !{!380, !376, !"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap: argument 2"}
!381 = !{!375, !378}
!382 = !{!383}
!383 = distinct !{!383, !384, !"<[u8] as core::ops::index::Index<core::ops::range::RangeFrom<usize>>>::index: %self.0"}
!384 = distinct !{!384, !"<[u8] as core::ops::index::Index<core::ops::range::RangeFrom<usize>>>::index"}
!385 = !{!386}
!386 = distinct !{!386, !384, !"<[u8] as core::ops::index::Index<core::ops::range::RangeFrom<usize>>>::index: argument 1"}
!387 = !{!388}
!388 = distinct !{!388, !389, !"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index: %slice.0"}
!389 = distinct !{!389, !"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index"}
!390 = !{!391}
!391 = distinct !{!391, !389, !"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index: argument 1"}
!392 = !{!393}
!393 = distinct !{!393, !394, !"<&[u8] as core::convert::TryInto<[u8; 48]>>::try_into: %_0"}
!394 = distinct !{!394, !"<&[u8] as core::convert::TryInto<[u8; 48]>>::try_into"}
!395 = !{!396}
!396 = distinct !{!396, !394, !"<&[u8] as core::convert::TryInto<[u8; 48]>>::try_into: %self.0"}
!397 = !{!398}
!398 = distinct !{!398, !399, !"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from: %_0"}
!399 = distinct !{!399, !"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from"}
!400 = !{!401}
!401 = distinct !{!401, !399, !"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from: %slice.0"}
!402 = !{!403}
!403 = distinct !{!403, !404, !"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap: %t"}
!404 = distinct !{!404, !"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap"}
!405 = !{!406}
!406 = distinct !{!406, !404, !"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap: %self"}
!407 = !{!408}
!408 = distinct !{!408, !404, !"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap: argument 2"}
!409 = !{!403, !406}
!410 = !{!411}
!411 = distinct !{!411, !412, !"<core::result::Result<fastp::curve::Point<66>, fastp::curve::Error> as core::ops::try_trait::FromResidual<core::result::Result<core::convert::Infallible, fastp::curve::Error>>>::from_residual: %_0"}
!412 = distinct !{!412, !"<core::result::Result<fastp::curve::Point<66>, fastp::curve::Error> as core::ops::try_trait::FromResidual<core::result::Result<core::convert::Infallible, fastp::curve::Error>>>::from_residual"}
!413 = !{!414}
!414 = distinct !{!414, !415, !"<[u8] as core::ops::index::Index<core::ops::range::RangeTo<usize>>>::index: %self.0"}
!415 = distinct !{!415, !"<[u8] as core::ops::index::Index<core::ops::range::RangeTo<usize>>>::index"}
!416 = !{!417}
!417 = distinct !{!417, !415, !"<[u8] as core::ops::index::Index<core::ops::range::RangeTo<usize>>>::index: argument 1"}
!418 = !{!419}
!419 = distinct !{!419, !420, !"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index: %slice.0"}
!420 = distinct !{!420, !"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index"}
!421 = !{!422}
!422 = distinct !{!422, !420, !"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index: argument 1"}
!423 = !{!424}
!424 = distinct !{!424, !425, !"<core::ops::range::Range<usize> as core::slice::index::SliceIndex<[u8]>>::index: %slice.0"}
!425 = distinct !{!425, !"<core::ops::range::Range<usize> as core::slice::index::SliceIndex<[u8]>>::index"}
!426 = !{!427}
!427 = distinct !{!427, !425, !"<core::ops::range::Range<usize> as core::slice::index::SliceIndex<[u8]>>::index: argument 1"}
!428 = !{!424, !419}
!429 = !{!430}
!430 = distinct !{!430, !431, !"<&[u8] as core::convert::TryInto<[u8; 66]>>::try_into: %_0"}
!431 = distinct !{!431, !"<&[u8] as core::convert::TryInto<[u8; 66]>>::try_into"}
!432 = !{!433}
!433 = distinct !{!433, !431, !"<&[u8] as core::convert::TryInto<[u8; 66]>>::try_into: %self.0"}
!434 = !{!435}
!435 = distinct !{!435, !436, !"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from: %_0"}
!436 = distinct !{!436, !"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from"}
!437 = !{!438}
!438 = distinct !{!438, !436, !"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from: %slice.0"}
!439 = !{!440}
!440 = distinct !{!440, !441, !"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap: %t"}
!441 = distinct !{!441, !"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap"}
!442 = !{!443}
!443 = distinct !{!443, !441, !"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap: %self"}
!444 = !{!445}
!445 = distinct !{!445, !441, !"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap: argument 2"}
!446 = !{!440, !443}
!447 = !{!448}
!448 = distinct !{!448, !449, !"<[u8] as core::ops::index::Index<core::ops::range::RangeFrom<usize>>>::index: %self.0"}
!449 = distinct !{!449, !"<[u8] as core::ops::index::Index<core::ops::range::RangeFrom<usize>>>::index"}
!450 = !{!451}
!451 = distinct !{!451, !449, !"<[u8] as core::ops::index::Index<core::ops::range::RangeFrom<usize>>>::index: argument 1"}
!452 = !{!453}
!453 = distinct !{!453, !454, !"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index: %slice.0"}
!454 = distinct !{!454, !"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index"}
!455 = !{!456}
!456 = distinct !{!456, !454, !"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index: argument 1"}
!457 = !{!458}
!458 = distinct !{!458, !459, !"<&[u8] as core::convert::TryInto<[u8; 66]>>::try_into: %_0"}
!459 = distinct !{!459, !"<&[u8] as core::convert::TryInto<[u8; 66]>>::try_into"}
!460 = !{!461}
!461 = distinct !{!461, !459, !"<&[u8] as core::convert::TryInto<[u8; 66]>>::try_into: %self.0"}
!462 = !{!463}
!463 = distinct !{!463, !464, !"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from: %_0"}
!464 = distinct !{!464, !"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from"}
!465 = !{!466}
!466 = distinct !{!466, !464, !"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from: %slice.0"}
!467 = !{!468}
!468 = distinct !{!468, !469, !"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap: %t"}
!469 = distinct !{!469, !"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap"}
!470 = !{!471}
!471 = distinct !{!471, !469, !"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap: %self"}
!472 = !{!473}
!473 = distinct !{!473, !469, !"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap: argument 2"}
!474 = !{!468, !471}
!475 = !{!476}
!476 = distinct !{!476, !477, !"<[[u8; 48]]>::as_flattened: %self.0"}
!477 = distinct !{!477, !"<[[u8; 48]]>::as_flattened"}
!478 = !{!479}
!479 = distinct !{!479, !480, !"<[[u8; 66]]>::as_flattened: %self.0"}
!480 = distinct !{!480, !"<[[u8; 66]]>::as_flattened"}
!481 = !{!482}
!482 = distinct !{!482, !483, !"<core::result::Result<fastp::curve::Signature<48>, fastp::curve::Error> as core::ops::try_trait::FromResidual<core::result::Result<core::convert::Infallible, fastp::curve::Error>>>::from_residual: %_0"}
!483 = distinct !{!483, !"<core::result::Result<fastp::curve::Signature<48>, fastp::curve::Error> as core::ops::try_trait::FromResidual<core::result::Result<core::convert::Infallible, fastp::curve::Error>>>::from_residual"}
!484 = !{!485}
!485 = distinct !{!485, !486, !"<[u8] as core::ops::index::Index<core::ops::range::RangeTo<usize>>>::index: %self.0"}
!486 = distinct !{!486, !"<[u8] as core::ops::index::Index<core::ops::range::RangeTo<usize>>>::index"}
!487 = !{!488}
!488 = distinct !{!488, !486, !"<[u8] as core::ops::index::Index<core::ops::range::RangeTo<usize>>>::index: argument 1"}
!489 = !{!490}
!490 = distinct !{!490, !491, !"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index: %slice.0"}
!491 = distinct !{!491, !"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index"}
!492 = !{!493}
!493 = distinct !{!493, !491, !"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index: argument 1"}
!494 = !{!495}
!495 = distinct !{!495, !496, !"<core::ops::range::Range<usize> as core::slice::index::SliceIndex<[u8]>>::index: %slice.0"}
!496 = distinct !{!496, !"<core::ops::range::Range<usize> as core::slice::index::SliceIndex<[u8]>>::index"}
!497 = !{!498}
!498 = distinct !{!498, !496, !"<core::ops::range::Range<usize> as core::slice::index::SliceIndex<[u8]>>::index: argument 1"}
!499 = !{!495, !490}
!500 = !{!501}
!501 = distinct !{!501, !502, !"<&[u8] as core::convert::TryInto<[u8; 48]>>::try_into: %_0"}
!502 = distinct !{!502, !"<&[u8] as core::convert::TryInto<[u8; 48]>>::try_into"}
!503 = !{!504}
!504 = distinct !{!504, !502, !"<&[u8] as core::convert::TryInto<[u8; 48]>>::try_into: %self.0"}
!505 = !{!506}
!506 = distinct !{!506, !507, !"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from: %_0"}
!507 = distinct !{!507, !"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from"}
!508 = !{!509}
!509 = distinct !{!509, !507, !"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from: %slice.0"}
!510 = !{!511}
!511 = distinct !{!511, !512, !"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap: %t"}
!512 = distinct !{!512, !"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap"}
!513 = !{!514}
!514 = distinct !{!514, !512, !"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap: %self"}
!515 = !{!516}
!516 = distinct !{!516, !512, !"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap: argument 2"}
!517 = !{!511, !514}
!518 = !{!519}
!519 = distinct !{!519, !520, !"<[u8] as core::ops::index::Index<core::ops::range::RangeFrom<usize>>>::index: %self.0"}
!520 = distinct !{!520, !"<[u8] as core::ops::index::Index<core::ops::range::RangeFrom<usize>>>::index"}
!521 = !{!522}
!522 = distinct !{!522, !520, !"<[u8] as core::ops::index::Index<core::ops::range::RangeFrom<usize>>>::index: argument 1"}
!523 = !{!524}
!524 = distinct !{!524, !525, !"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index: %slice.0"}
!525 = distinct !{!525, !"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index"}
!526 = !{!527}
!527 = distinct !{!527, !525, !"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index: argument 1"}
!528 = !{!529}
!529 = distinct !{!529, !530, !"<&[u8] as core::convert::TryInto<[u8; 48]>>::try_into: %_0"}
!530 = distinct !{!530, !"<&[u8] as core::convert::TryInto<[u8; 48]>>::try_into"}
!531 = !{!532}
!532 = distinct !{!532, !530, !"<&[u8] as core::convert::TryInto<[u8; 48]>>::try_into: %self.0"}
!533 = !{!534}
!534 = distinct !{!534, !535, !"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from: %_0"}
!535 = distinct !{!535, !"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from"}
!536 = !{!537}
!537 = distinct !{!537, !535, !"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from: %slice.0"}
!538 = !{!539}
!539 = distinct !{!539, !540, !"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap: %t"}
!540 = distinct !{!540, !"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap"}
!541 = !{!542}
!542 = distinct !{!542, !540, !"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap: %self"}
!543 = !{!544}
!544 = distinct !{!544, !540, !"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap: argument 2"}
!545 = !{!539, !542}
!546 = !{!547}
!547 = distinct !{!547, !548, !"<core::result::Result<fastp::curve::Signature<66>, fastp::curve::Error> as core::ops::try_trait::FromResidual<core::result::Result<core::convert::Infallible, fastp::curve::Error>>>::from_residual: %_0"}
!548 = distinct !{!548, !"<core::result::Result<fastp::curve::Signature<66>, fastp::curve::Error> as core::ops::try_trait::FromResidual<core::result::Result<core::convert::Infallible, fastp::curve::Error>>>::from_residual"}
!549 = !{!550}
!550 = distinct !{!550, !551, !"<[u8] as core::ops::index::Index<core::ops::range::RangeTo<usize>>>::index: %self.0"}
!551 = distinct !{!551, !"<[u8] as core::ops::index::Index<core::ops::range::RangeTo<usize>>>::index"}
!552 = !{!553}
!553 = distinct !{!553, !551, !"<[u8] as core::ops::index::Index<core::ops::range::RangeTo<usize>>>::index: argument 1"}
!554 = !{!555}
!555 = distinct !{!555, !556, !"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index: %slice.0"}
!556 = distinct !{!556, !"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index"}
!557 = !{!558}
!558 = distinct !{!558, !556, !"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index: argument 1"}
!559 = !{!560}
!560 = distinct !{!560, !561, !"<core::ops::range::Range<usize> as core::slice::index::SliceIndex<[u8]>>::index: %slice.0"}
!561 = distinct !{!561, !"<core::ops::range::Range<usize> as core::slice::index::SliceIndex<[u8]>>::index"}
!562 = !{!563}
!563 = distinct !{!563, !561, !"<core::ops::range::Range<usize> as core::slice::index::SliceIndex<[u8]>>::index: argument 1"}
!564 = !{!560, !555}
!565 = !{!566}
!566 = distinct !{!566, !567, !"<&[u8] as core::convert::TryInto<[u8; 66]>>::try_into: %_0"}
!567 = distinct !{!567, !"<&[u8] as core::convert::TryInto<[u8; 66]>>::try_into"}
!568 = !{!569}
!569 = distinct !{!569, !567, !"<&[u8] as core::convert::TryInto<[u8; 66]>>::try_into: %self.0"}
!570 = !{!571}
!571 = distinct !{!571, !572, !"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from: %_0"}
!572 = distinct !{!572, !"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from"}
!573 = !{!574}
!574 = distinct !{!574, !572, !"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from: %slice.0"}
!575 = !{!576}
!576 = distinct !{!576, !577, !"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap: %t"}
!577 = distinct !{!577, !"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap"}
!578 = !{!579}
!579 = distinct !{!579, !577, !"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap: %self"}
!580 = !{!581}
!581 = distinct !{!581, !577, !"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap: argument 2"}
!582 = !{!576, !579}
!583 = !{!584}
!584 = distinct !{!584, !585, !"<[u8] as core::ops::index::Index<core::ops::range::RangeFrom<usize>>>::index: %self.0"}
!585 = distinct !{!585, !"<[u8] as core::ops::index::Index<core::ops::range::RangeFrom<usize>>>::index"}
!586 = !{!587}
!587 = distinct !{!587, !585, !"<[u8] as core::ops::index::Index<core::ops::range::RangeFrom<usize>>>::index: argument 1"}
!588 = !{!589}
!589 = distinct !{!589, !590, !"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index: %slice.0"}
!590 = distinct !{!590, !"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index"}
!591 = !{!592}
!592 = distinct !{!592, !590, !"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index: argument 1"}
!593 = !{!594}
!594 = distinct !{!594, !595, !"<&[u8] as core::convert::TryInto<[u8; 66]>>::try_into: %_0"}
!595 = distinct !{!595, !"<&[u8] as core::convert::TryInto<[u8; 66]>>::try_into"}
!596 = !{!597}
!597 = distinct !{!597, !595, !"<&[u8] as core::convert::TryInto<[u8; 66]>>::try_into: %self.0"}
!598 = !{!599}
!599 = distinct !{!599, !600, !"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from: %_0"}
!600 = distinct !{!600, !"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from"}
!601 = !{!602}
!602 = distinct !{!602, !600, !"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from: %slice.0"}
!603 = !{!604}
!604 = distinct !{!604, !605, !"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap: %t"}
!605 = distinct !{!605, !"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap"}
!606 = !{!607}
!607 = distinct !{!607, !605, !"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap: %self"}
!608 = !{!609}
!609 = distinct !{!609, !605, !"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap: argument 2"}
!610 = !{!604, !607}
!611 = !{!612}
!612 = distinct !{!612, !613, !"<[[u8; 48]]>::as_flattened: %self.0"}
!613 = distinct !{!613, !"<[[u8; 48]]>::as_flattened"}
!614 = !{!615}
!615 = distinct !{!615, !616, !"<[[u8; 66]]>::as_flattened: %self.0"}
!616 = distinct !{!616, !"<[[u8; 66]]>::as_flattened"}
