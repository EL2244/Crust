target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "aarch64-unknown-linux-gnu"
@vtable.0 = private unnamed_addr constant <{ [24 x i8], ptr }> <{ [24 x i8] c"\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\00\01\00\00\00\00\00\00\00", ptr @"_ZN67_$LT$core..array..TryFromSliceError$u20$as$u20$core..fmt..Debug$GT$3fmt17h0dd1adb1a1c0ce06E" }>, align 8
@alloc_00ae4b301f7fab8ac9617c03fcbd7274 = private unnamed_addr constant [43 x i8] c"called `Result::unwrap()` on an `Err` value", align 1
@alloc_ae6dc619079e3c3b08144a35532ecff7 = private unnamed_addr constant [2 x i8] c"()", align 1
@vtable.1 = private unnamed_addr constant <{ [24 x i8], ptr }> <{ [24 x i8] c"\00\00\00\00\00\00\00\00\08\00\00\00\00\00\00\00\08\00\00\00\00\00\00\00", ptr @"<&() as core::fmt::Debug>::fmt" }>, align 8
@alloc_48318ba683a5a3255a282af33b7a5e80 = private unnamed_addr constant [17 x i8] c"TryFromSliceError", align 1
@anon.0df0c7f42ef16ffbdf74777996a21751.3 = private unnamed_addr constant <{ [71425 x i8], [7 x i8], [17 x i8], [39 x i8] }> <{ [71425 x i8] zeroinitializer, [7 x i8] undef, [17 x i8] zeroinitializer, [39 x i8] undef }>, align 64
@alloc_4282b12ed0dad3d95bd6374826a1f201 = private unnamed_addr constant [18 x i8] c"rust/src/curve.rs\00", align 1
@alloc_69243a177595628b0d39fc81f3cbe0a7 = private unnamed_addr constant [18 x i8] c"rust/src/field.rs\00", align 1
@alloc_64f99bf657ab3ea62beec0f0f67ca934 = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_69243a177595628b0d39fc81f3cbe0a7, [16 x i8] c"\12\00\00\00\00\00\00\001\00\00\00\12\00\00\00" }>, align 8
@alloc_afb2bc934e0727f53b1cfbd0d014ea71 = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_69243a177595628b0d39fc81f3cbe0a7, [16 x i8] c"\12\00\00\00\00\00\00\00.\00\00\00*\00\00\00" }>, align 8
@alloc_a49483133a2625e14535382d6ac801ed = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_69243a177595628b0d39fc81f3cbe0a7, [16 x i8] c"\12\00\00\00\00\00\00\00)\00\00\00(\00\00\00" }>, align 8
@alloc_a4af80abdcadab71c4f79593bcea4d87 = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_69243a177595628b0d39fc81f3cbe0a7, [16 x i8] c"\12\00\00\00\00\00\00\00,\00\00\00;\00\00\00" }>, align 8
@alloc_f8b46f3a382aaaddffaa62e223be0dcc = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_4282b12ed0dad3d95bd6374826a1f201, [16 x i8] c"\12\00\00\00\00\00\00\00y\00\00\00\01\00\00\00" }>, align 8
@alloc_4e9e6836f1c35ae9e6b2c314e49cf28c = private unnamed_addr constant <{ ptr, [16 x i8] }> <{ ptr @alloc_4282b12ed0dad3d95bd6374826a1f201, [16 x i8] c"\12\00\00\00\00\00\00\00z\00\00\00\01\00\00\00" }>, align 8
define internal noundef zeroext i1 @"<&() as core::fmt::Debug>::fmt"(ptr noalias noundef readonly align 8 dereferenceable(8) %self, ptr noalias noundef align 8 dereferenceable(24) %f) unnamed_addr #0 {
start:
  call void @llvm.experimental.noalias.scope.decl(metadata !2)
  %_0.i = call noundef zeroext i1 @_ZN4core3fmt9Formatter3pad17h79e8a562491f5977E(ptr noalias noundef align 8 dereferenceable(24) %f, ptr noalias noundef nonnull readonly align 1 @alloc_ae6dc619079e3c3b08144a35532ecff7, i64 noundef 2)
  ret i1 %_0.i
}
define internal void @"<fastp::curve::Error as core::convert::From<fastp::curve::Error>>::from"() unnamed_addr #1 {
start:
  ret void
}
define internal noundef zeroext i1 @"_ZN67_$LT$core..array..TryFromSliceError$u20$as$u20$core..fmt..Debug$GT$3fmt17h0dd1adb1a1c0ce06E"(ptr noalias noundef nonnull readonly align 1 %self, ptr noalias noundef align 8 dereferenceable(24) %f) unnamed_addr #0 {
start:
  %_5 = alloca [8 x i8], align 8
  call void @llvm.lifetime.start.p0(i64 8, ptr %_5)
  store ptr %self, ptr %_5, align 8
  %_0 = call noundef zeroext i1 @_ZN4core3fmt9Formatter25debug_tuple_field1_finish17hfeb31ad357376716E(ptr noalias noundef align 8 dereferenceable(24) %f, ptr noalias noundef nonnull readonly align 1 @alloc_48318ba683a5a3255a282af33b7a5e80, i64 noundef 17, ptr noundef nonnull align 1 %_5, ptr noalias noundef readonly align 8 dereferenceable(32) @vtable.1)
  call void @llvm.lifetime.end.p0(i64 8, ptr %_5)
  ret i1 %_0
}
define internal void @"<fastp::curve::Work>::new"(ptr dead_on_unwind noalias nocapture noundef writable sret([71488 x i8]) align 64 dereferenceable(71488) %_0) unnamed_addr #1 {
start:
  call void @llvm.memcpy.p0.p0.i64(ptr align 64 %_0, ptr align 64 @anon.0df0c7f42ef16ffbdf74777996a21751.3, i64 71488, i1 false)
  ret void
}
define internal void @"<fastp::curve::Work as core::default::Default>::default"(ptr dead_on_unwind noalias nocapture noundef writable sret([71488 x i8]) align 64 dereferenceable(71488) %_0) unnamed_addr #1 {
start:
  call void @"<fastp::curve::Work>::new"(ptr noalias nocapture noundef sret([71488 x i8]) align 64 dereferenceable(71488) %_0)
  ret void
}
define internal void @"<fastp::curve::Peer<48, &mut [u64]> as core::ops::drop::Drop>::drop"(ptr noalias noundef align 8 dereferenceable(40) %self) unnamed_addr #1 {
start:
  call void @llvm.experimental.noalias.scope.decl(metadata !5)
  %_2.0.i = load ptr, ptr %self, align 8, !alias.scope !5, !nonnull !8, !align !9, !noundef !8
  %0 = getelementptr inbounds i8, ptr %self, i64 8
  %_2.1.i = load i64, ptr %0, align 8, !alias.scope !5, !noundef !8
  call void @llvm.experimental.noalias.scope.decl(metadata !10)
  call void @"fastp::system::wipe::<u64>"(ptr noalias noundef nonnull align 8 %_2.0.i, i64 noundef %_2.1.i)
  ret void
}
define internal void @"<fastp::curve::Peer<66, &mut [u64]> as core::ops::drop::Drop>::drop"(ptr noalias noundef align 8 dereferenceable(40) %self) unnamed_addr #1 {
start:
  call void @llvm.experimental.noalias.scope.decl(metadata !13)
  %_2.0.i = load ptr, ptr %self, align 8, !alias.scope !13, !nonnull !8, !align !9, !noundef !8
  %0 = getelementptr inbounds i8, ptr %self, i64 8
  %_2.1.i = load i64, ptr %0, align 8, !alias.scope !13, !noundef !8
  call void @llvm.experimental.noalias.scope.decl(metadata !16)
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
  %_3 = load i8, ptr %0, align 8, !range !19, !noundef !8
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
  %_3 = load i64, ptr %0, align 8, !noundef !8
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
  call void @llvm.experimental.noalias.scope.decl(metadata !20)
  call void @llvm.experimental.noalias.scope.decl(metadata !23)
  call void @llvm.lifetime.start.p0(i64 96, ptr %t.i)
  %2 = load i8, ptr %_8, align 1, !range !25, !alias.scope !20, !noalias !23, !noundef !8
  %3 = trunc nuw i8 %2 to i1
  br i1 %3, label %bb2.i, label %bb3.i
bb2.i:
  br label %bb5.i
bb3.i:
  %4 = getelementptr inbounds i8, ptr %_8, i64 1
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %t.i, ptr align 1 %4, i64 96, i1 false), !noalias !23
  call void @llvm.lifetime.start.p0(i64 96, ptr %_7.i), !noalias !26
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_7.i, ptr align 1 %t.i, i64 96, i1 false), !noalias !26
  call void @llvm.experimental.noalias.scope.decl(metadata !27)
  call void @llvm.experimental.noalias.scope.decl(metadata !30)
  %5 = call { ptr, i64 } @"<fastp::curve::Point<48> as core::convert::AsRef<[u8]>>::as_ref"(ptr noalias noundef readonly align 1 dereferenceable(96) %_7.i), !noalias !32
  %_4.0.i = extractvalue { ptr, i64 } %5, 0
  %_4.1.i = extractvalue { ptr, i64 } %5, 1
  call void @llvm.experimental.noalias.scope.decl(metadata !33), !noalias !20
  call void @llvm.experimental.noalias.scope.decl(metadata !36), !noalias !20
  call void @llvm.experimental.noalias.scope.decl(metadata !38), !noalias !20
  call void @llvm.memmove.p0.p0.i64(ptr align 1 %0, ptr nonnull readonly align 1 %_4.0.i, i64 %_4.1.i, i1 false), !noalias !41
  call void @llvm.lifetime.end.p0(i64 96, ptr %_7.i), !noalias !26
  br i1 true, label %bb8.i, label %bb5.i
bb5.i:
  %_0.i.sroa.0.0 = phi i64 [ 0, %bb2.i ], [ %_4.1.i, %bb8.i ], [ %_4.1.i, %bb3.i ]
  %6 = load i8, ptr %_8, align 1, !range !25, !alias.scope !20, !noalias !23, !noundef !8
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
  call void @llvm.experimental.noalias.scope.decl(metadata !42)
  call void @llvm.experimental.noalias.scope.decl(metadata !45)
  call void @llvm.lifetime.start.p0(i64 96, ptr %t.i3)
  %8 = load i8, ptr %_11, align 1, !range !25, !alias.scope !42, !noalias !45, !noundef !8
  %9 = trunc nuw i8 %8 to i1
  br i1 %9, label %bb2.i11, label %bb3.i6
bb2.i11:
  br label %bb5.i7
bb3.i6:
  %10 = getelementptr inbounds i8, ptr %_11, i64 1
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %t.i3, ptr align 1 %10, i64 96, i1 false), !noalias !45
  call void @llvm.lifetime.start.p0(i64 96, ptr %_7.i2), !noalias !47
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_7.i2, ptr align 1 %t.i3, i64 96, i1 false), !noalias !47
  call void @llvm.experimental.noalias.scope.decl(metadata !48)
  call void @llvm.experimental.noalias.scope.decl(metadata !51)
  %11 = call { ptr, i64 } @"<fastp::curve::Signature<48> as core::convert::AsRef<[u8]>>::as_ref"(ptr noalias noundef readonly align 1 dereferenceable(96) %_7.i2), !noalias !53
  %_4.0.i13 = extractvalue { ptr, i64 } %11, 0
  %_4.1.i14 = extractvalue { ptr, i64 } %11, 1
  call void @llvm.experimental.noalias.scope.decl(metadata !54), !noalias !42
  call void @llvm.experimental.noalias.scope.decl(metadata !57), !noalias !42
  call void @llvm.experimental.noalias.scope.decl(metadata !59), !noalias !42
  call void @llvm.memmove.p0.p0.i64(ptr align 1 %0, ptr nonnull readonly align 1 %_4.0.i13, i64 %_4.1.i14, i1 false), !noalias !62
  call void @llvm.lifetime.end.p0(i64 96, ptr %_7.i2), !noalias !47
  br i1 true, label %bb8.i10, label %bb5.i7
bb5.i7:
  %_0.i4.sroa.0.0 = phi i64 [ 0, %bb2.i11 ], [ %_4.1.i14, %bb8.i10 ], [ %_4.1.i14, %bb3.i6 ]
  %12 = load i8, ptr %_11, align 1, !range !25, !alias.scope !42, !noalias !45, !noundef !8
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
  call void @llvm.experimental.noalias.scope.decl(metadata !63)
  call void @llvm.experimental.noalias.scope.decl(metadata !66)
  call void @llvm.lifetime.start.p0(i64 132, ptr %t.i)
  %2 = load i8, ptr %_8, align 1, !range !25, !alias.scope !63, !noalias !66, !noundef !8
  %3 = trunc nuw i8 %2 to i1
  br i1 %3, label %bb2.i, label %bb3.i
bb2.i:
  br label %bb5.i
bb3.i:
  %4 = getelementptr inbounds i8, ptr %_8, i64 1
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %t.i, ptr align 1 %4, i64 132, i1 false), !noalias !66
  call void @llvm.lifetime.start.p0(i64 132, ptr %_7.i), !noalias !68
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_7.i, ptr align 1 %t.i, i64 132, i1 false), !noalias !68
  call void @llvm.experimental.noalias.scope.decl(metadata !69)
  call void @llvm.experimental.noalias.scope.decl(metadata !72)
  %5 = call { ptr, i64 } @"<fastp::curve::Point<66> as core::convert::AsRef<[u8]>>::as_ref"(ptr noalias noundef readonly align 1 dereferenceable(132) %_7.i), !noalias !74
  %_4.0.i = extractvalue { ptr, i64 } %5, 0
  %_4.1.i = extractvalue { ptr, i64 } %5, 1
  call void @llvm.experimental.noalias.scope.decl(metadata !75), !noalias !63
  call void @llvm.experimental.noalias.scope.decl(metadata !78), !noalias !63
  call void @llvm.experimental.noalias.scope.decl(metadata !80), !noalias !63
  call void @llvm.memmove.p0.p0.i64(ptr align 1 %0, ptr nonnull readonly align 1 %_4.0.i, i64 %_4.1.i, i1 false), !noalias !83
  call void @llvm.lifetime.end.p0(i64 132, ptr %_7.i), !noalias !68
  br i1 true, label %bb8.i, label %bb5.i
bb5.i:
  %_0.i.sroa.0.0 = phi i64 [ 0, %bb2.i ], [ %_4.1.i, %bb8.i ], [ %_4.1.i, %bb3.i ]
  %6 = load i8, ptr %_8, align 1, !range !25, !alias.scope !63, !noalias !66, !noundef !8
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
  call void @llvm.experimental.noalias.scope.decl(metadata !84)
  call void @llvm.experimental.noalias.scope.decl(metadata !87)
  call void @llvm.lifetime.start.p0(i64 132, ptr %t.i3)
  %8 = load i8, ptr %_11, align 1, !range !25, !alias.scope !84, !noalias !87, !noundef !8
  %9 = trunc nuw i8 %8 to i1
  br i1 %9, label %bb2.i11, label %bb3.i6
bb2.i11:
  br label %bb5.i7
bb3.i6:
  %10 = getelementptr inbounds i8, ptr %_11, i64 1
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %t.i3, ptr align 1 %10, i64 132, i1 false), !noalias !87
  call void @llvm.lifetime.start.p0(i64 132, ptr %_7.i2), !noalias !89
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_7.i2, ptr align 1 %t.i3, i64 132, i1 false), !noalias !89
  call void @llvm.experimental.noalias.scope.decl(metadata !90)
  call void @llvm.experimental.noalias.scope.decl(metadata !93)
  %11 = call { ptr, i64 } @"<fastp::curve::Signature<66> as core::convert::AsRef<[u8]>>::as_ref"(ptr noalias noundef readonly align 1 dereferenceable(132) %_7.i2), !noalias !95
  %_4.0.i13 = extractvalue { ptr, i64 } %11, 0
  %_4.1.i14 = extractvalue { ptr, i64 } %11, 1
  call void @llvm.experimental.noalias.scope.decl(metadata !96), !noalias !84
  call void @llvm.experimental.noalias.scope.decl(metadata !99), !noalias !84
  call void @llvm.experimental.noalias.scope.decl(metadata !101), !noalias !84
  call void @llvm.memmove.p0.p0.i64(ptr align 1 %0, ptr nonnull readonly align 1 %_4.0.i13, i64 %_4.1.i14, i1 false), !noalias !104
  call void @llvm.lifetime.end.p0(i64 132, ptr %_7.i2), !noalias !89
  br i1 true, label %bb8.i10, label %bb5.i7
bb5.i7:
  %_0.i4.sroa.0.0 = phi i64 [ 0, %bb2.i11 ], [ %_4.1.i14, %bb8.i10 ], [ %_4.1.i14, %bb3.i6 ]
  %12 = load i8, ptr %_11, align 1, !range !25, !alias.scope !84, !noalias !87, !noundef !8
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
  %_14.sroa.8 = alloca [7 x i8], align 4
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
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_14.sroa.8.0._13.sroa_idx, ptr align 4 %_14.sroa.8, i64 7, i1 false)
  call void @llvm.lifetime.end.p0(i64 7, ptr %_14.sroa.8)
  call void @llvm.experimental.noalias.scope.decl(metadata !105)
  call void @llvm.experimental.noalias.scope.decl(metadata !108)
  call void @"<fastp::curve::Peer<48, &mut [u64]> as core::ops::drop::Drop>::drop"(ptr noalias noundef align 8 dereferenceable(40) %_13)
  call void @llvm.lifetime.end.p0(i64 40, ptr %_13)
  br label %bb21
bb6:
  %0 = call noundef i64 @"fastp::curve::driver::through::<48>"(i64 noundef %kind, ptr noundef %from, i64 noundef %n, ptr noundef %to)
  br label %bb22
bb5:
  call void @llvm.experimental.noalias.scope.decl(metadata !111)
  call void @"<fastp::system::Secret<48> as core::ops::drop::Drop>::drop"(ptr noalias noundef align 1 dereferenceable(48) %to)
  br label %bb21
bb4:
  call void @llvm.lifetime.start.p0(i64 48, ptr %_8)
  call void @"<fastp::system::Secret<48>>::zero"(ptr noalias nocapture noundef sret([48 x i8]) align 1 dereferenceable(48) %_8)
  call void @llvm.experimental.noalias.scope.decl(metadata !114)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %to, ptr align 1 dereferenceable(48) %_8, i64 48, i1 false)
  call void @llvm.lifetime.end.p0(i64 48, ptr %_8)
  br label %bb21
bb3:
  call void @llvm.lifetime.start.p0(i64 71488, ptr %_10)
  call void @"<fastp::curve::Work>::new"(ptr noalias nocapture noundef sret([71488 x i8]) align 64 dereferenceable(71488) %_10)
  call void @llvm.experimental.noalias.scope.decl(metadata !117)
  call void @llvm.memcpy.p0.p0.i64(ptr align 64 %to, ptr align 64 dereferenceable(71488) %_10, i64 71488, i1 false)
  call void @llvm.lifetime.end.p0(i64 71488, ptr %_10)
  br label %bb21
bb2:
  call void @llvm.lifetime.start.p0(i64 71488, ptr %_12)
  call void @"<fastp::curve::Work as core::default::Default>::default"(ptr noalias nocapture noundef sret([71488 x i8]) align 64 dereferenceable(71488) %_12)
  call void @llvm.experimental.noalias.scope.decl(metadata !120)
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
  %_14.sroa.8 = alloca [7 x i8], align 4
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
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_14.sroa.8.0._13.sroa_idx, ptr align 4 %_14.sroa.8, i64 7, i1 false)
  call void @llvm.lifetime.end.p0(i64 7, ptr %_14.sroa.8)
  call void @llvm.experimental.noalias.scope.decl(metadata !123)
  call void @llvm.experimental.noalias.scope.decl(metadata !126)
  call void @"<fastp::curve::Peer<66, &mut [u64]> as core::ops::drop::Drop>::drop"(ptr noalias noundef align 8 dereferenceable(40) %_13)
  call void @llvm.lifetime.end.p0(i64 40, ptr %_13)
  br label %bb21
bb6:
  %0 = call noundef i64 @"fastp::curve::driver::through::<66>"(i64 noundef %kind, ptr noundef %from, i64 noundef %n, ptr noundef %to)
  br label %bb22
bb5:
  call void @llvm.experimental.noalias.scope.decl(metadata !129)
  call void @"<fastp::system::Secret<66> as core::ops::drop::Drop>::drop"(ptr noalias noundef align 1 dereferenceable(66) %to)
  br label %bb21
bb4:
  call void @llvm.lifetime.start.p0(i64 66, ptr %_8)
  call void @"<fastp::system::Secret<66>>::zero"(ptr noalias nocapture noundef sret([66 x i8]) align 1 dereferenceable(66) %_8)
  call void @llvm.experimental.noalias.scope.decl(metadata !132)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %to, ptr align 1 dereferenceable(66) %_8, i64 66, i1 false)
  call void @llvm.lifetime.end.p0(i64 66, ptr %_8)
  br label %bb21
bb3:
  call void @llvm.lifetime.start.p0(i64 71488, ptr %_10)
  call void @"<fastp::curve::Work>::new"(ptr noalias nocapture noundef sret([71488 x i8]) align 64 dereferenceable(71488) %_10)
  call void @llvm.experimental.noalias.scope.decl(metadata !135)
  call void @llvm.memcpy.p0.p0.i64(ptr align 64 %to, ptr align 64 dereferenceable(71488) %_10, i64 71488, i1 false)
  call void @llvm.lifetime.end.p0(i64 71488, ptr %_10)
  br label %bb21
bb2:
  call void @llvm.lifetime.start.p0(i64 71488, ptr %_12)
  call void @"<fastp::curve::Work as core::default::Default>::default"(ptr noalias nocapture noundef sret([71488 x i8]) align 64 dereferenceable(71488) %_12)
  call void @llvm.experimental.noalias.scope.decl(metadata !138)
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
  %12 = load i64, ptr %11, align 8, !noundef !8
  call void @llvm.lifetime.end.p0(i64 16, ptr %_28)
  br label %bb44
panic:
  call void @_ZN4core9panicking18panic_bounds_check17h043f840754224996E(i64 noundef %_29, i64 noundef 2, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_64f99bf657ab3ea62beec0f0f67ca934) #11
  unreachable
bb31:
  %13 = getelementptr inbounds nuw i64, ptr %_21, i64 %_22
  %14 = load i64, ptr %13, align 8, !noundef !8
  call void @llvm.lifetime.end.p0(i64 16, ptr %_21)
  br label %bb44
panic1:
  call void @_ZN4core9panicking18panic_bounds_check17h043f840754224996E(i64 noundef %_22, i64 noundef 2, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_afb2bc934e0727f53b1cfbd0d014ea71) #11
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
  %19 = load i64, ptr %18, align 8, !noundef !8
  call void @llvm.lifetime.end.p0(i64 16, ptr %_5)
  br label %bb44
panic2:
  call void @_ZN4core9panicking18panic_bounds_check17h043f840754224996E(i64 noundef %_6, i64 noundef 2, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_a49483133a2625e14535382d6ac801ed) #11
  unreachable
bb27:
  br label %bb2
bb26:
  br label %bb21
bb28:
  %20 = getelementptr inbounds nuw i64, ptr %_15, i64 %_16
  %21 = load i64, ptr %20, align 8, !noundef !8
  call void @llvm.lifetime.end.p0(i64 16, ptr %_15)
  br label %bb44
panic3:
  call void @_ZN4core9panicking18panic_bounds_check17h043f840754224996E(i64 noundef %_16, i64 noundef 2, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_a4af80abdcadab71c4f79593bcea4d87) #11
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
  %has = and i32 %cpu, 2052
  %_12 = and i32 %has, 4
  %a64 = icmp ne i32 %_12, 0
  %_14 = and i32 %has, 2048
  %sve2 = icmp ne i32 %_14, 0
  %0 = icmp eq i64 %bits, 384
  br i1 %0, label %bb4, label %bb3
bb4:
  br i1 false, label %bb5, label %bb1
bb3:
  br i1 false, label %bb18, label %bb2
bb1:
  br i1 false, label %bb8, label %bb10
bb5:
  %_20 = and i32 %cpu, 16384
  %1 = icmp eq i32 %_20, 0
  br i1 %1, label %bb7, label %bb6
bb10:
  br i1 %a64, label %bb12, label %bb14
bb8:
  br i1 false, label %bb9, label %bb11
bb14:
  br label %bb29
bb12:
  br i1 %sve2, label %bb13, label %bb15
bb29:
  %_35.sroa.0.0 = phi i64 [ 24, %bb7 ], [ 24, %bb6 ], [ 22, %bb9 ], [ 22, %bb11 ], [ 30, %bb13 ], [ 30, %bb17 ], [ 22, %bb16 ], [ 21, %bb14 ], [ 24, %bb20 ], [ 24, %bb19 ], [ 22, %bb22 ], [ 22, %bb24 ], [ 29, %bb26 ], [ 29, %bb28 ], [ 21, %bb27 ]
  %_34.sroa.0.0 = phi i64 [ 8, %bb7 ], [ 8, %bb6 ], [ 4, %bb9 ], [ 4, %bb11 ], [ 8, %bb13 ], [ 8, %bb17 ], [ 8, %bb16 ], [ 4, %bb14 ], [ 8, %bb20 ], [ 8, %bb19 ], [ 4, %bb22 ], [ 4, %bb24 ], [ 8, %bb26 ], [ 8, %bb28 ], [ 4, %bb27 ]
  %_33.sroa.0.0 = phi i64 [ 16, %bb7 ], [ 16, %bb6 ], [ 16, %bb9 ], [ 12, %bb11 ], [ 16, %bb13 ], [ 16, %bb17 ], [ 12, %bb16 ], [ 12, %bb14 ], [ 22, %bb20 ], [ 22, %bb19 ], [ 18, %bb22 ], [ 18, %bb24 ], [ 18, %bb26 ], [ 18, %bb28 ], [ 18, %bb27 ]
  %_32.sroa.0.0 = phi i64 [ 1, %bb7 ], [ 1, %bb6 ], [ 1, %bb9 ], [ 6, %bb11 ], [ 8, %bb13 ], [ 8, %bb17 ], [ 6, %bb16 ], [ 6, %bb14 ], [ 1, %bb20 ], [ 1, %bb19 ], [ 1, %bb22 ], [ 12, %bb24 ], [ 9, %bb26 ], [ 9, %bb28 ], [ 9, %bb27 ]
  %_31.sroa.0.0 = phi i8 [ 6, %bb7 ], [ 13, %bb6 ], [ 4, %bb9 ], [ 2, %bb11 ], [ 10, %bb13 ], [ 8, %bb17 ], [ 12, %bb16 ], [ 0, %bb14 ], [ 7, %bb20 ], [ 14, %bb19 ], [ 5, %bb22 ], [ 3, %bb24 ], [ 11, %bb26 ], [ 9, %bb28 ], [ 1, %bb27 ]
  %_26 = mul i64 129, %bits
  %_25 = sub i64 %_26, 110
  call void @llvm.experimental.noalias.scope.decl(metadata !141)
  %d.i2 = udiv i64 %_25, 56
  %r.i3 = urem i64 %_25, 56
  %_6.i4 = icmp ugt i64 %r.i3, 0
  br i1 %_6.i4, label %bb3.i6, label %bb4.i5
bb4.i5:
  br label %"_ZN4core3num23_$LT$impl$u20$usize$GT$8div_ceil17h80c56c1e1d0e032dE.exit7"
bb3.i6:
  %2 = add i64 %d.i2, 1
  br label %"_ZN4core3num23_$LT$impl$u20$usize$GT$8div_ceil17h80c56c1e1d0e032dE.exit7"
"_ZN4core3num23_$LT$impl$u20$usize$GT$8div_ceil17h80c56c1e1d0e032dE.exit7":
  %_0.i1.sroa.0.0 = phi i64 [ %2, %bb3.i6 ], [ %d.i2, %bb4.i5 ]
  call void @llvm.experimental.noalias.scope.decl(metadata !144)
  %d.i = udiv i64 %_0.i1.sroa.0.0, 60
  %r.i = urem i64 %_0.i1.sroa.0.0, 60
  %_6.i = icmp ugt i64 %r.i, 0
  br i1 %_6.i, label %bb3.i, label %bb4.i
bb4.i:
  br label %"_ZN4core3num23_$LT$impl$u20$usize$GT$8div_ceil17h80c56c1e1d0e032dE.exit"
bb3.i:
  %3 = add i64 %d.i, 1
  br label %"_ZN4core3num23_$LT$impl$u20$usize$GT$8div_ceil17h80c56c1e1d0e032dE.exit"
"_ZN4core3num23_$LT$impl$u20$usize$GT$8div_ceil17h80c56c1e1d0e032dE.exit":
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
  br i1 false, label %bb21, label %bb23
bb18:
  %_22 = and i32 %cpu, 16384
  %13 = icmp eq i32 %_22, 0
  br i1 %13, label %bb20, label %bb19
bb23:
  br i1 %a64, label %bb25, label %bb27
bb21:
  br i1 false, label %bb22, label %bb24
bb27:
  br label %bb29
bb25:
  br i1 %sve2, label %bb26, label %bb28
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
  call void @llvm.experimental.noalias.scope.decl(metadata !147)
  call void @llvm.experimental.noalias.scope.decl(metadata !150)
  %0 = getelementptr inbounds nuw i8, ptr %x.0, i64 %x.1
  br label %bb1.i
bb1.i:
  %iter.i.sroa.0.0 = phi ptr [ %x.0, %start ], [ %iter.i.sroa.0.1, %bb4.i ]
  call void @llvm.experimental.noalias.scope.decl(metadata !153)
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
  call void @llvm.experimental.noalias.scope.decl(metadata !156)
  call void @llvm.experimental.noalias.scope.decl(metadata !159)
  %0 = getelementptr inbounds nuw i64, ptr %x.0, i64 %x.1
  br label %bb1.i
bb1.i:
  %iter.i.sroa.0.0 = phi ptr [ %x.0, %start ], [ %iter.i.sroa.0.1, %bb4.i ]
  call void @llvm.experimental.noalias.scope.decl(metadata !162)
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
  call void @llvm.experimental.noalias.scope.decl(metadata !165)
  call void asm sideeffect "/* ${0} */", "r,~{memory}"(ptr %x.0), !srcloc !168
  ret void
}
define internal void @"fastp::arch::escape::<u64>"(ptr noalias noundef nonnull align 8 %x.0, i64 noundef %x.1) unnamed_addr #1 {
start:
  call void @llvm.experimental.noalias.scope.decl(metadata !169)
  call void asm sideeffect "/* ${0} */", "r,~{memory}"(ptr %x.0), !srcloc !168
  ret void
}
define internal noundef i32 @"fastp::arch::detect"() unnamed_addr #1 {
start:
  %_2 = call noundef i64 @getauxval(i64 noundef 16) #12
  %hw = trunc i64 %_2 to i32
  %_4 = call noundef i64 @getauxval(i64 noundef 26) #12
  %hw2 = trunc i64 %_4 to i32
  %_6 = lshr i32 %hw, 22
  %sve = and i32 %_6, 1
  %_8 = lshr i32 %hw, 24
  %dit = and i32 %_8, 1
  %_10 = lshr i32 %hw, 29
  %sb = and i32 %_10, 1
  %_12 = lshr i32 %hw2, 1
  %sve2 = and i32 %_12, 1
  %_15 = lshr i32 %hw, 11
  %_14 = and i32 %_15, 1
  %0 = icmp eq i32 %_14, 1
  br i1 %0, label %bb3, label %bb4
bb3:
  %1 = call i64 asm sideeffect "mrs ${0}, midr_el1", "=&r"() #13, !srcloc !172
  br label %bb5
bb4:
  br label %bb5
bb5:
  %midr.sroa.0.0 = phi i64 [ %1, %bb3 ], [ 0, %bb4 ]
  %_17 = and i64 %midr.sroa.0.0, 4278255600
  %2 = icmp eq i64 %_17, 1090573552
  br i1 %2, label %bb6, label %bb7
bb6:
  %_20 = call noundef i32 (i32, ...) @prctl(i32 noundef 51, i64 noundef 0, i64 noundef 0, i64 noundef 0, i64 noundef 0) #12
  %_19 = and i32 %_20, 65535
  %3 = icmp eq i32 %_19, 16
  br i1 %3, label %bb9, label %bb10
bb7:
  br label %bb10
bb10:
  %_23 = and i64 %midr.sroa.0.0, 4278255600
  %4 = icmp eq i64 %_23, 1090573312
  %5 = zext i1 %4 to i8
  br i1 %4, label %bb11, label %bb12
bb9:
  br label %bb11
bb11:
  %lanes.sroa.0.0 = phi i8 [ 1, %bb9 ], [ %5, %bb10 ]
  br label %bb13
bb12:
  %_30 = and i64 %midr.sroa.0.0, 4278255600
  %6 = icmp eq i64 %_30, 1090574560
  %7 = zext i1 %6 to i8
  br label %bb13
bb13:
  %_28.sroa.0.0 = phi i8 [ 1, %bb11 ], [ %7, %bb12 ]
  %lanes.sroa.0.1 = phi i8 [ %lanes.sroa.0.0, %bb11 ], [ %5, %bb12 ]
  %8 = trunc nuw i8 %_28.sroa.0.0 to i1
  %_27 = zext i1 %8 to i32
  %_26 = mul i32 %_27, 65536
  %_34 = trunc nuw i8 %lanes.sroa.0.1 to i1
  %_33 = zext i1 %_34 to i32
  %_32 = mul i32 %_33, 262144
  %tuned = add i32 %_26, %_32
  %_38 = mul i32 %dit, 264
  %_37 = add i32 4, %_38
  %_39 = mul i32 %sb, 16
  %_36 = add i32 %_37, %_39
  %_41 = and i32 %sve, %sve2
  %_40 = mul i32 %_41, 2048
  %_35 = add i32 %_36, %_40
  %_0 = add i32 %_35, %tuned
  ret i32 %_0
}
define internal void @"<fastp::curve::Point<48> as core::convert::TryFrom<&[u8]>>::try_from"(ptr dead_on_unwind noalias nocapture noundef writable sret([97 x i8]) align 1 dereferenceable(97) %_0, ptr noalias noundef nonnull readonly align 1 %b.0, i64 noundef %b.1) unnamed_addr #1 personality ptr @rust_eh_personality {
start:
  %v.i10 = alloca [48 x i8], align 1
  %v.i = alloca [48 x i8], align 1
  %e.i1 = alloca [0 x i8], align 1
  %e.i = alloca [0 x i8], align 1
  %_15.sroa.5 = alloca [48 x i8], align 4
  %_14 = alloca [48 x i8], align 1
  %_11.sroa.5 = alloca [48 x i8], align 4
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
  call void @llvm.experimental.noalias.scope.decl(metadata !173)
  call void @"<fastp::curve::Error as core::convert::From<fastp::curve::Error>>::from"(), !noalias !173
  store i8 1, ptr %_0, align 1, !alias.scope !173
  br label %bb13
bb4:
  call void @llvm.lifetime.start.p0(i64 96, ptr %_8)
  call void @llvm.lifetime.start.p0(i64 96, ptr %_9)
  call void @llvm.lifetime.start.p0(i64 48, ptr %_10)
  call void @llvm.lifetime.start.p0(i64 48, ptr %_11.sroa.5)
  call void @llvm.experimental.noalias.scope.decl(metadata !176)
  call void @llvm.experimental.noalias.scope.decl(metadata !179)
  call void @llvm.experimental.noalias.scope.decl(metadata !181)
  call void @llvm.experimental.noalias.scope.decl(metadata !184)
  call void @llvm.experimental.noalias.scope.decl(metadata !186)
  call void @llvm.experimental.noalias.scope.decl(metadata !189)
  br i1 false, label %bb3.i.i, label %bb4.i.i, !prof !191
bb4.i.i:
  %_8.i.i = icmp ugt i64 48, %b.1
  br i1 %_8.i.i, label %bb1.i.i, label %"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index.exit", !prof !191
bb3.i.i:
  call void @_ZN4core5slice5index22slice_index_order_fail17h9796a5080cd72b85E(i64 noundef 0, i64 noundef 48, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_f8b46f3a382aaaddffaa62e223be0dcc) #11, !noalias !192
  unreachable
bb1.i.i:
  call void @_ZN4core5slice5index24slice_end_index_len_fail17h20c6ca882efa6803E(i64 noundef 48, i64 noundef %b.1, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_f8b46f3a382aaaddffaa62e223be0dcc) #11, !noalias !192
  unreachable
"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index.exit":
  call void @llvm.experimental.noalias.scope.decl(metadata !193)
  call void @llvm.experimental.noalias.scope.decl(metadata !196)
  call void @llvm.experimental.noalias.scope.decl(metadata !198)
  call void @llvm.experimental.noalias.scope.decl(metadata !201)
  br i1 true, label %bb1.i, label %bb2.i9
bb2.i9:
  call void @llvm.lifetime.start.p0(i64 48, ptr %v.i)
  br label %"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from.exit"
bb1.i:
  call void @llvm.lifetime.start.p0(i64 48, ptr %v.i)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %v.i, ptr align 1 %b.0, i64 48, i1 false), !noalias !198
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %_11.sroa.5, ptr align 1 %v.i, i64 48, i1 false), !noalias !201
  br label %"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from.exit"
"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from.exit":
  %_11.sroa.0.0 = phi i8 [ 0, %bb1.i ], [ 1, %bb2.i9 ]
  call void @llvm.lifetime.end.p0(i64 48, ptr %v.i)
  call void @llvm.experimental.noalias.scope.decl(metadata !203)
  call void @llvm.experimental.noalias.scope.decl(metadata !206)
  call void @llvm.experimental.noalias.scope.decl(metadata !208)
  call void @llvm.lifetime.start.p0(i64 0, ptr %e.i1)
  %1 = trunc nuw i8 %_11.sroa.0.0 to i1
  br i1 %1, label %bb2.i3, label %"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap.exit4", !prof !191
bb2.i3:
  call void @_ZN4core6result13unwrap_failed17h43c107ec66a0a6a3E(ptr noalias noundef nonnull readonly align 1 @alloc_00ae4b301f7fab8ac9617c03fcbd7274, i64 noundef 43, ptr noundef nonnull align 1 %e.i1, ptr noalias noundef readonly align 8 dereferenceable(32) @vtable.0, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_f8b46f3a382aaaddffaa62e223be0dcc) #11, !noalias !210
  unreachable
"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap.exit4":
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_10, ptr align 4 %_11.sroa.5, i64 48, i1 false), !alias.scope !210, !noalias !208
  call void @llvm.lifetime.end.p0(i64 0, ptr %e.i1)
  call void @llvm.lifetime.end.p0(i64 48, ptr %_11.sroa.5)
  call void @llvm.lifetime.start.p0(i64 48, ptr %_14)
  call void @llvm.lifetime.start.p0(i64 48, ptr %_15.sroa.5)
  call void @llvm.experimental.noalias.scope.decl(metadata !211)
  call void @llvm.experimental.noalias.scope.decl(metadata !214)
  call void @llvm.experimental.noalias.scope.decl(metadata !216)
  call void @llvm.experimental.noalias.scope.decl(metadata !219)
  %_3.i = icmp ugt i64 48, %b.1
  br i1 %_3.i, label %bb1.i20, label %"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index.exit", !prof !191
bb1.i20:
  call void @_ZN4core5slice5index26slice_start_index_len_fail17h7ebdbbeffe7beffcE(i64 noundef 48, i64 noundef %b.1, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_f8b46f3a382aaaddffaa62e223be0dcc) #11, !noalias !216
  unreachable
"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index.exit":
  %new_len.i = sub nuw i64 %b.1, 48
  %_13.i = getelementptr inbounds nuw i8, ptr %b.0, i64 48
  call void @llvm.experimental.noalias.scope.decl(metadata !221)
  call void @llvm.experimental.noalias.scope.decl(metadata !224)
  call void @llvm.experimental.noalias.scope.decl(metadata !226)
  call void @llvm.experimental.noalias.scope.decl(metadata !229)
  %_4.i13 = icmp eq i64 %new_len.i, 48
  br i1 %_4.i13, label %bb1.i15, label %bb2.i14
bb2.i14:
  call void @llvm.lifetime.start.p0(i64 48, ptr %v.i10)
  br label %"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from.exit18"
bb1.i15:
  call void @llvm.lifetime.start.p0(i64 48, ptr %v.i10)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %v.i10, ptr align 1 %_13.i, i64 48, i1 false), !noalias !226
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %_15.sroa.5, ptr align 1 %v.i10, i64 48, i1 false), !noalias !229
  br label %"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from.exit18"
"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from.exit18":
  %_15.sroa.0.0 = phi i8 [ 0, %bb1.i15 ], [ 1, %bb2.i14 ]
  call void @llvm.lifetime.end.p0(i64 48, ptr %v.i10)
  call void @llvm.experimental.noalias.scope.decl(metadata !231)
  call void @llvm.experimental.noalias.scope.decl(metadata !234)
  call void @llvm.experimental.noalias.scope.decl(metadata !236)
  call void @llvm.lifetime.start.p0(i64 0, ptr %e.i)
  %2 = trunc nuw i8 %_15.sroa.0.0 to i1
  br i1 %2, label %bb2.i, label %"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap.exit", !prof !191
bb2.i:
  call void @_ZN4core6result13unwrap_failed17h43c107ec66a0a6a3E(ptr noalias noundef nonnull readonly align 1 @alloc_00ae4b301f7fab8ac9617c03fcbd7274, i64 noundef 43, ptr noundef nonnull align 1 %e.i, ptr noalias noundef readonly align 8 dereferenceable(32) @vtable.0, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_f8b46f3a382aaaddffaa62e223be0dcc) #11, !noalias !238
  unreachable
"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap.exit":
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_14, ptr align 4 %_15.sroa.5, i64 48, i1 false), !alias.scope !238, !noalias !236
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
  %_15.sroa.5 = alloca [66 x i8], align 4
  %_14 = alloca [66 x i8], align 1
  %_11.sroa.5 = alloca [66 x i8], align 4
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
  call void @llvm.experimental.noalias.scope.decl(metadata !239)
  call void @"<fastp::curve::Error as core::convert::From<fastp::curve::Error>>::from"(), !noalias !239
  store i8 1, ptr %_0, align 1, !alias.scope !239
  br label %bb13
bb4:
  call void @llvm.lifetime.start.p0(i64 132, ptr %_8)
  call void @llvm.lifetime.start.p0(i64 132, ptr %_9)
  call void @llvm.lifetime.start.p0(i64 66, ptr %_10)
  call void @llvm.lifetime.start.p0(i64 66, ptr %_11.sroa.5)
  call void @llvm.experimental.noalias.scope.decl(metadata !242)
  call void @llvm.experimental.noalias.scope.decl(metadata !245)
  call void @llvm.experimental.noalias.scope.decl(metadata !247)
  call void @llvm.experimental.noalias.scope.decl(metadata !250)
  call void @llvm.experimental.noalias.scope.decl(metadata !252)
  call void @llvm.experimental.noalias.scope.decl(metadata !255)
  br i1 false, label %bb3.i.i, label %bb4.i.i, !prof !191
bb4.i.i:
  %_8.i.i = icmp ugt i64 66, %b.1
  br i1 %_8.i.i, label %bb1.i.i, label %"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index.exit", !prof !191
bb3.i.i:
  call void @_ZN4core5slice5index22slice_index_order_fail17h9796a5080cd72b85E(i64 noundef 0, i64 noundef 66, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_f8b46f3a382aaaddffaa62e223be0dcc) #11, !noalias !257
  unreachable
bb1.i.i:
  call void @_ZN4core5slice5index24slice_end_index_len_fail17h20c6ca882efa6803E(i64 noundef 66, i64 noundef %b.1, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_f8b46f3a382aaaddffaa62e223be0dcc) #11, !noalias !257
  unreachable
"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index.exit":
  call void @llvm.experimental.noalias.scope.decl(metadata !258)
  call void @llvm.experimental.noalias.scope.decl(metadata !261)
  call void @llvm.experimental.noalias.scope.decl(metadata !263)
  call void @llvm.experimental.noalias.scope.decl(metadata !266)
  br i1 true, label %bb1.i, label %bb2.i9
bb2.i9:
  call void @llvm.lifetime.start.p0(i64 66, ptr %v.i)
  br label %"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from.exit"
bb1.i:
  call void @llvm.lifetime.start.p0(i64 66, ptr %v.i)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %v.i, ptr align 1 %b.0, i64 66, i1 false), !noalias !263
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %_11.sroa.5, ptr align 1 %v.i, i64 66, i1 false), !noalias !266
  br label %"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from.exit"
"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from.exit":
  %_11.sroa.0.0 = phi i8 [ 0, %bb1.i ], [ 1, %bb2.i9 ]
  call void @llvm.lifetime.end.p0(i64 66, ptr %v.i)
  call void @llvm.experimental.noalias.scope.decl(metadata !268)
  call void @llvm.experimental.noalias.scope.decl(metadata !271)
  call void @llvm.experimental.noalias.scope.decl(metadata !273)
  call void @llvm.lifetime.start.p0(i64 0, ptr %e.i1)
  %1 = trunc nuw i8 %_11.sroa.0.0 to i1
  br i1 %1, label %bb2.i3, label %"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap.exit4", !prof !191
bb2.i3:
  call void @_ZN4core6result13unwrap_failed17h43c107ec66a0a6a3E(ptr noalias noundef nonnull readonly align 1 @alloc_00ae4b301f7fab8ac9617c03fcbd7274, i64 noundef 43, ptr noundef nonnull align 1 %e.i1, ptr noalias noundef readonly align 8 dereferenceable(32) @vtable.0, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_f8b46f3a382aaaddffaa62e223be0dcc) #11, !noalias !275
  unreachable
"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap.exit4":
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_10, ptr align 4 %_11.sroa.5, i64 66, i1 false), !alias.scope !275, !noalias !273
  call void @llvm.lifetime.end.p0(i64 0, ptr %e.i1)
  call void @llvm.lifetime.end.p0(i64 66, ptr %_11.sroa.5)
  call void @llvm.lifetime.start.p0(i64 66, ptr %_14)
  call void @llvm.lifetime.start.p0(i64 66, ptr %_15.sroa.5)
  call void @llvm.experimental.noalias.scope.decl(metadata !276)
  call void @llvm.experimental.noalias.scope.decl(metadata !279)
  call void @llvm.experimental.noalias.scope.decl(metadata !281)
  call void @llvm.experimental.noalias.scope.decl(metadata !284)
  %_3.i = icmp ugt i64 66, %b.1
  br i1 %_3.i, label %bb1.i20, label %"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index.exit", !prof !191
bb1.i20:
  call void @_ZN4core5slice5index26slice_start_index_len_fail17h7ebdbbeffe7beffcE(i64 noundef 66, i64 noundef %b.1, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_f8b46f3a382aaaddffaa62e223be0dcc) #11, !noalias !281
  unreachable
"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index.exit":
  %new_len.i = sub nuw i64 %b.1, 66
  %_13.i = getelementptr inbounds nuw i8, ptr %b.0, i64 66
  call void @llvm.experimental.noalias.scope.decl(metadata !286)
  call void @llvm.experimental.noalias.scope.decl(metadata !289)
  call void @llvm.experimental.noalias.scope.decl(metadata !291)
  call void @llvm.experimental.noalias.scope.decl(metadata !294)
  %_4.i13 = icmp eq i64 %new_len.i, 66
  br i1 %_4.i13, label %bb1.i15, label %bb2.i14
bb2.i14:
  call void @llvm.lifetime.start.p0(i64 66, ptr %v.i10)
  br label %"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from.exit18"
bb1.i15:
  call void @llvm.lifetime.start.p0(i64 66, ptr %v.i10)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %v.i10, ptr align 1 %_13.i, i64 66, i1 false), !noalias !291
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %_15.sroa.5, ptr align 1 %v.i10, i64 66, i1 false), !noalias !294
  br label %"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from.exit18"
"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from.exit18":
  %_15.sroa.0.0 = phi i8 [ 0, %bb1.i15 ], [ 1, %bb2.i14 ]
  call void @llvm.lifetime.end.p0(i64 66, ptr %v.i10)
  call void @llvm.experimental.noalias.scope.decl(metadata !296)
  call void @llvm.experimental.noalias.scope.decl(metadata !299)
  call void @llvm.experimental.noalias.scope.decl(metadata !301)
  call void @llvm.lifetime.start.p0(i64 0, ptr %e.i)
  %2 = trunc nuw i8 %_15.sroa.0.0 to i1
  br i1 %2, label %bb2.i, label %"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap.exit", !prof !191
bb2.i:
  call void @_ZN4core6result13unwrap_failed17h43c107ec66a0a6a3E(ptr noalias noundef nonnull readonly align 1 @alloc_00ae4b301f7fab8ac9617c03fcbd7274, i64 noundef 43, ptr noundef nonnull align 1 %e.i, ptr noalias noundef readonly align 8 dereferenceable(32) @vtable.0, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_f8b46f3a382aaaddffaa62e223be0dcc) #11, !noalias !303
  unreachable
"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap.exit":
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_14, ptr align 4 %_15.sroa.5, i64 66, i1 false), !alias.scope !303, !noalias !301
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
  call void @llvm.experimental.noalias.scope.decl(metadata !304)
  %0 = insertvalue { ptr, i64 } poison, ptr %self, 0
  %1 = insertvalue { ptr, i64 } %0, i64 96, 1
  ret { ptr, i64 } %1
}
define internal { ptr, i64 } @"<fastp::curve::Point<66> as core::convert::AsRef<[u8]>>::as_ref"(ptr noalias noundef readonly align 1 dereferenceable(132) %self) unnamed_addr #1 {
start:
  call void @llvm.experimental.noalias.scope.decl(metadata !307)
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
  %_15.sroa.5 = alloca [48 x i8], align 4
  %_14 = alloca [48 x i8], align 1
  %_11.sroa.5 = alloca [48 x i8], align 4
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
  call void @llvm.experimental.noalias.scope.decl(metadata !310)
  call void @"<fastp::curve::Error as core::convert::From<fastp::curve::Error>>::from"(), !noalias !310
  store i8 1, ptr %_0, align 1, !alias.scope !310
  br label %bb13
bb4:
  call void @llvm.lifetime.start.p0(i64 96, ptr %_8)
  call void @llvm.lifetime.start.p0(i64 96, ptr %_9)
  call void @llvm.lifetime.start.p0(i64 48, ptr %_10)
  call void @llvm.lifetime.start.p0(i64 48, ptr %_11.sroa.5)
  call void @llvm.experimental.noalias.scope.decl(metadata !313)
  call void @llvm.experimental.noalias.scope.decl(metadata !316)
  call void @llvm.experimental.noalias.scope.decl(metadata !318)
  call void @llvm.experimental.noalias.scope.decl(metadata !321)
  call void @llvm.experimental.noalias.scope.decl(metadata !323)
  call void @llvm.experimental.noalias.scope.decl(metadata !326)
  br i1 false, label %bb3.i.i, label %bb4.i.i, !prof !191
bb4.i.i:
  %_8.i.i = icmp ugt i64 48, %b.1
  br i1 %_8.i.i, label %bb1.i.i, label %"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index.exit", !prof !191
bb3.i.i:
  call void @_ZN4core5slice5index22slice_index_order_fail17h9796a5080cd72b85E(i64 noundef 0, i64 noundef 48, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_4e9e6836f1c35ae9e6b2c314e49cf28c) #11, !noalias !328
  unreachable
bb1.i.i:
  call void @_ZN4core5slice5index24slice_end_index_len_fail17h20c6ca882efa6803E(i64 noundef 48, i64 noundef %b.1, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_4e9e6836f1c35ae9e6b2c314e49cf28c) #11, !noalias !328
  unreachable
"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index.exit":
  call void @llvm.experimental.noalias.scope.decl(metadata !329)
  call void @llvm.experimental.noalias.scope.decl(metadata !332)
  call void @llvm.experimental.noalias.scope.decl(metadata !334)
  call void @llvm.experimental.noalias.scope.decl(metadata !337)
  br i1 true, label %bb1.i, label %bb2.i9
bb2.i9:
  call void @llvm.lifetime.start.p0(i64 48, ptr %v.i)
  br label %"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from.exit"
bb1.i:
  call void @llvm.lifetime.start.p0(i64 48, ptr %v.i)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %v.i, ptr align 1 %b.0, i64 48, i1 false), !noalias !334
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %_11.sroa.5, ptr align 1 %v.i, i64 48, i1 false), !noalias !337
  br label %"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from.exit"
"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from.exit":
  %_11.sroa.0.0 = phi i8 [ 0, %bb1.i ], [ 1, %bb2.i9 ]
  call void @llvm.lifetime.end.p0(i64 48, ptr %v.i)
  call void @llvm.experimental.noalias.scope.decl(metadata !339)
  call void @llvm.experimental.noalias.scope.decl(metadata !342)
  call void @llvm.experimental.noalias.scope.decl(metadata !344)
  call void @llvm.lifetime.start.p0(i64 0, ptr %e.i1)
  %1 = trunc nuw i8 %_11.sroa.0.0 to i1
  br i1 %1, label %bb2.i3, label %"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap.exit4", !prof !191
bb2.i3:
  call void @_ZN4core6result13unwrap_failed17h43c107ec66a0a6a3E(ptr noalias noundef nonnull readonly align 1 @alloc_00ae4b301f7fab8ac9617c03fcbd7274, i64 noundef 43, ptr noundef nonnull align 1 %e.i1, ptr noalias noundef readonly align 8 dereferenceable(32) @vtable.0, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_4e9e6836f1c35ae9e6b2c314e49cf28c) #11, !noalias !346
  unreachable
"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap.exit4":
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_10, ptr align 4 %_11.sroa.5, i64 48, i1 false), !alias.scope !346, !noalias !344
  call void @llvm.lifetime.end.p0(i64 0, ptr %e.i1)
  call void @llvm.lifetime.end.p0(i64 48, ptr %_11.sroa.5)
  call void @llvm.lifetime.start.p0(i64 48, ptr %_14)
  call void @llvm.lifetime.start.p0(i64 48, ptr %_15.sroa.5)
  call void @llvm.experimental.noalias.scope.decl(metadata !347)
  call void @llvm.experimental.noalias.scope.decl(metadata !350)
  call void @llvm.experimental.noalias.scope.decl(metadata !352)
  call void @llvm.experimental.noalias.scope.decl(metadata !355)
  %_3.i = icmp ugt i64 48, %b.1
  br i1 %_3.i, label %bb1.i20, label %"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index.exit", !prof !191
bb1.i20:
  call void @_ZN4core5slice5index26slice_start_index_len_fail17h7ebdbbeffe7beffcE(i64 noundef 48, i64 noundef %b.1, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_4e9e6836f1c35ae9e6b2c314e49cf28c) #11, !noalias !352
  unreachable
"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index.exit":
  %new_len.i = sub nuw i64 %b.1, 48
  %_13.i = getelementptr inbounds nuw i8, ptr %b.0, i64 48
  call void @llvm.experimental.noalias.scope.decl(metadata !357)
  call void @llvm.experimental.noalias.scope.decl(metadata !360)
  call void @llvm.experimental.noalias.scope.decl(metadata !362)
  call void @llvm.experimental.noalias.scope.decl(metadata !365)
  %_4.i13 = icmp eq i64 %new_len.i, 48
  br i1 %_4.i13, label %bb1.i15, label %bb2.i14
bb2.i14:
  call void @llvm.lifetime.start.p0(i64 48, ptr %v.i10)
  br label %"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from.exit18"
bb1.i15:
  call void @llvm.lifetime.start.p0(i64 48, ptr %v.i10)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %v.i10, ptr align 1 %_13.i, i64 48, i1 false), !noalias !362
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %_15.sroa.5, ptr align 1 %v.i10, i64 48, i1 false), !noalias !365
  br label %"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from.exit18"
"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from.exit18":
  %_15.sroa.0.0 = phi i8 [ 0, %bb1.i15 ], [ 1, %bb2.i14 ]
  call void @llvm.lifetime.end.p0(i64 48, ptr %v.i10)
  call void @llvm.experimental.noalias.scope.decl(metadata !367)
  call void @llvm.experimental.noalias.scope.decl(metadata !370)
  call void @llvm.experimental.noalias.scope.decl(metadata !372)
  call void @llvm.lifetime.start.p0(i64 0, ptr %e.i)
  %2 = trunc nuw i8 %_15.sroa.0.0 to i1
  br i1 %2, label %bb2.i, label %"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap.exit", !prof !191
bb2.i:
  call void @_ZN4core6result13unwrap_failed17h43c107ec66a0a6a3E(ptr noalias noundef nonnull readonly align 1 @alloc_00ae4b301f7fab8ac9617c03fcbd7274, i64 noundef 43, ptr noundef nonnull align 1 %e.i, ptr noalias noundef readonly align 8 dereferenceable(32) @vtable.0, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_4e9e6836f1c35ae9e6b2c314e49cf28c) #11, !noalias !374
  unreachable
"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap.exit":
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_14, ptr align 4 %_15.sroa.5, i64 48, i1 false), !alias.scope !374, !noalias !372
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
  %_15.sroa.5 = alloca [66 x i8], align 4
  %_14 = alloca [66 x i8], align 1
  %_11.sroa.5 = alloca [66 x i8], align 4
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
  call void @llvm.experimental.noalias.scope.decl(metadata !375)
  call void @"<fastp::curve::Error as core::convert::From<fastp::curve::Error>>::from"(), !noalias !375
  store i8 1, ptr %_0, align 1, !alias.scope !375
  br label %bb13
bb4:
  call void @llvm.lifetime.start.p0(i64 132, ptr %_8)
  call void @llvm.lifetime.start.p0(i64 132, ptr %_9)
  call void @llvm.lifetime.start.p0(i64 66, ptr %_10)
  call void @llvm.lifetime.start.p0(i64 66, ptr %_11.sroa.5)
  call void @llvm.experimental.noalias.scope.decl(metadata !378)
  call void @llvm.experimental.noalias.scope.decl(metadata !381)
  call void @llvm.experimental.noalias.scope.decl(metadata !383)
  call void @llvm.experimental.noalias.scope.decl(metadata !386)
  call void @llvm.experimental.noalias.scope.decl(metadata !388)
  call void @llvm.experimental.noalias.scope.decl(metadata !391)
  br i1 false, label %bb3.i.i, label %bb4.i.i, !prof !191
bb4.i.i:
  %_8.i.i = icmp ugt i64 66, %b.1
  br i1 %_8.i.i, label %bb1.i.i, label %"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index.exit", !prof !191
bb3.i.i:
  call void @_ZN4core5slice5index22slice_index_order_fail17h9796a5080cd72b85E(i64 noundef 0, i64 noundef 66, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_4e9e6836f1c35ae9e6b2c314e49cf28c) #11, !noalias !393
  unreachable
bb1.i.i:
  call void @_ZN4core5slice5index24slice_end_index_len_fail17h20c6ca882efa6803E(i64 noundef 66, i64 noundef %b.1, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_4e9e6836f1c35ae9e6b2c314e49cf28c) #11, !noalias !393
  unreachable
"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index.exit":
  call void @llvm.experimental.noalias.scope.decl(metadata !394)
  call void @llvm.experimental.noalias.scope.decl(metadata !397)
  call void @llvm.experimental.noalias.scope.decl(metadata !399)
  call void @llvm.experimental.noalias.scope.decl(metadata !402)
  br i1 true, label %bb1.i, label %bb2.i9
bb2.i9:
  call void @llvm.lifetime.start.p0(i64 66, ptr %v.i)
  br label %"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from.exit"
bb1.i:
  call void @llvm.lifetime.start.p0(i64 66, ptr %v.i)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %v.i, ptr align 1 %b.0, i64 66, i1 false), !noalias !399
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %_11.sroa.5, ptr align 1 %v.i, i64 66, i1 false), !noalias !402
  br label %"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from.exit"
"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from.exit":
  %_11.sroa.0.0 = phi i8 [ 0, %bb1.i ], [ 1, %bb2.i9 ]
  call void @llvm.lifetime.end.p0(i64 66, ptr %v.i)
  call void @llvm.experimental.noalias.scope.decl(metadata !404)
  call void @llvm.experimental.noalias.scope.decl(metadata !407)
  call void @llvm.experimental.noalias.scope.decl(metadata !409)
  call void @llvm.lifetime.start.p0(i64 0, ptr %e.i1)
  %1 = trunc nuw i8 %_11.sroa.0.0 to i1
  br i1 %1, label %bb2.i3, label %"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap.exit4", !prof !191
bb2.i3:
  call void @_ZN4core6result13unwrap_failed17h43c107ec66a0a6a3E(ptr noalias noundef nonnull readonly align 1 @alloc_00ae4b301f7fab8ac9617c03fcbd7274, i64 noundef 43, ptr noundef nonnull align 1 %e.i1, ptr noalias noundef readonly align 8 dereferenceable(32) @vtable.0, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_4e9e6836f1c35ae9e6b2c314e49cf28c) #11, !noalias !411
  unreachable
"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap.exit4":
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_10, ptr align 4 %_11.sroa.5, i64 66, i1 false), !alias.scope !411, !noalias !409
  call void @llvm.lifetime.end.p0(i64 0, ptr %e.i1)
  call void @llvm.lifetime.end.p0(i64 66, ptr %_11.sroa.5)
  call void @llvm.lifetime.start.p0(i64 66, ptr %_14)
  call void @llvm.lifetime.start.p0(i64 66, ptr %_15.sroa.5)
  call void @llvm.experimental.noalias.scope.decl(metadata !412)
  call void @llvm.experimental.noalias.scope.decl(metadata !415)
  call void @llvm.experimental.noalias.scope.decl(metadata !417)
  call void @llvm.experimental.noalias.scope.decl(metadata !420)
  %_3.i = icmp ugt i64 66, %b.1
  br i1 %_3.i, label %bb1.i20, label %"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index.exit", !prof !191
bb1.i20:
  call void @_ZN4core5slice5index26slice_start_index_len_fail17h7ebdbbeffe7beffcE(i64 noundef 66, i64 noundef %b.1, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_4e9e6836f1c35ae9e6b2c314e49cf28c) #11, !noalias !417
  unreachable
"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index.exit":
  %new_len.i = sub nuw i64 %b.1, 66
  %_13.i = getelementptr inbounds nuw i8, ptr %b.0, i64 66
  call void @llvm.experimental.noalias.scope.decl(metadata !422)
  call void @llvm.experimental.noalias.scope.decl(metadata !425)
  call void @llvm.experimental.noalias.scope.decl(metadata !427)
  call void @llvm.experimental.noalias.scope.decl(metadata !430)
  %_4.i13 = icmp eq i64 %new_len.i, 66
  br i1 %_4.i13, label %bb1.i15, label %bb2.i14
bb2.i14:
  call void @llvm.lifetime.start.p0(i64 66, ptr %v.i10)
  br label %"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from.exit18"
bb1.i15:
  call void @llvm.lifetime.start.p0(i64 66, ptr %v.i10)
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %v.i10, ptr align 1 %_13.i, i64 66, i1 false), !noalias !427
  call void @llvm.memcpy.p0.p0.i64(ptr align 4 %_15.sroa.5, ptr align 1 %v.i10, i64 66, i1 false), !noalias !430
  br label %"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from.exit18"
"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from.exit18":
  %_15.sroa.0.0 = phi i8 [ 0, %bb1.i15 ], [ 1, %bb2.i14 ]
  call void @llvm.lifetime.end.p0(i64 66, ptr %v.i10)
  call void @llvm.experimental.noalias.scope.decl(metadata !432)
  call void @llvm.experimental.noalias.scope.decl(metadata !435)
  call void @llvm.experimental.noalias.scope.decl(metadata !437)
  call void @llvm.lifetime.start.p0(i64 0, ptr %e.i)
  %2 = trunc nuw i8 %_15.sroa.0.0 to i1
  br i1 %2, label %bb2.i, label %"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap.exit", !prof !191
bb2.i:
  call void @_ZN4core6result13unwrap_failed17h43c107ec66a0a6a3E(ptr noalias noundef nonnull readonly align 1 @alloc_00ae4b301f7fab8ac9617c03fcbd7274, i64 noundef 43, ptr noundef nonnull align 1 %e.i, ptr noalias noundef readonly align 8 dereferenceable(32) @vtable.0, ptr noalias noundef readonly align 8 dereferenceable(24) @alloc_4e9e6836f1c35ae9e6b2c314e49cf28c) #11, !noalias !439
  unreachable
"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap.exit":
  call void @llvm.memcpy.p0.p0.i64(ptr align 1 %_14, ptr align 4 %_15.sroa.5, i64 66, i1 false), !alias.scope !439, !noalias !437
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
  call void @llvm.experimental.noalias.scope.decl(metadata !440)
  %0 = insertvalue { ptr, i64 } poison, ptr %self, 0
  %1 = insertvalue { ptr, i64 } %0, i64 96, 1
  ret { ptr, i64 } %1
}
define internal { ptr, i64 } @"<fastp::curve::Signature<66> as core::convert::AsRef<[u8]>>::as_ref"(ptr noalias noundef readonly align 1 dereferenceable(132) %self) unnamed_addr #1 {
start:
  call void @llvm.experimental.noalias.scope.decl(metadata !443)
  %0 = insertvalue { ptr, i64 } poison, ptr %self, 0
  %1 = insertvalue { ptr, i64 } %0, i64 132, 1
  ret { ptr, i64 } %1
}
declare i32 @rust_eh_personality(...) unnamed_addr #3
declare void @llvm.memcpy.p0.p0.i64(ptr noalias nocapture writeonly, ptr noalias nocapture readonly, i64, i1 immarg) #4
declare void @llvm.lifetime.start.p0(i64 immarg, ptr nocapture) #5
declare void @llvm.lifetime.end.p0(i64 immarg, ptr nocapture) #5
declare void @llvm.memmove.p0.p0.i64(ptr nocapture writeonly, ptr nocapture readonly, i64, i1 immarg) #4
declare void @_ZN4core6result13unwrap_failed17h43c107ec66a0a6a3E(ptr noalias noundef nonnull readonly align 1, i64 noundef, ptr noundef nonnull align 1, ptr noalias noundef readonly align 8 dereferenceable(32), ptr noalias noundef readonly align 8 dereferenceable(24)) unnamed_addr #6
declare void @_ZN4core5slice5index24slice_end_index_len_fail17h20c6ca882efa6803E(i64 noundef, i64 noundef, ptr noalias noundef readonly align 8 dereferenceable(24)) unnamed_addr #6
declare void @_ZN4core5slice5index22slice_index_order_fail17h9796a5080cd72b85E(i64 noundef, i64 noundef, ptr noalias noundef readonly align 8 dereferenceable(24)) unnamed_addr #6
declare void @llvm.assume(i1 noundef) #7
declare void @_ZN4core5slice5index26slice_start_index_len_fail17h7ebdbbeffe7beffcE(i64 noundef, i64 noundef, ptr noalias noundef readonly align 8 dereferenceable(24)) unnamed_addr #6
declare noundef zeroext i1 @_ZN4core3fmt9Formatter3pad17h79e8a562491f5977E(ptr noalias noundef align 8 dereferenceable(24), ptr noalias noundef nonnull readonly align 1, i64 noundef) unnamed_addr #1
declare noundef zeroext i1 @_ZN4core3fmt9Formatter25debug_tuple_field1_finish17hfeb31ad357376716E(ptr noalias noundef align 8 dereferenceable(24), ptr noalias noundef nonnull readonly align 1, i64 noundef, ptr noundef nonnull align 1, ptr noalias noundef readonly align 8 dereferenceable(32)) unnamed_addr #1
declare void @_ZN4core9panicking18panic_bounds_check17h043f840754224996E(i64 noundef, i64 noundef, ptr noalias noundef readonly align 8 dereferenceable(24)) unnamed_addr #8
declare void @llvm.memset.p0.i64(ptr nocapture writeonly, i8, i64, i1 immarg) #9
declare noundef i32 @prctl(i32 noundef, ...) unnamed_addr #2
declare noundef i64 @getauxval(i64 noundef) unnamed_addr #2
declare void @llvm.experimental.noalias.scope.decl(metadata) #10
attributes #0 = { alwaysinline uwtable "frame-pointer"="non-leaf" "probe-stack"="inline-asm" "target-cpu"="generic" }
attributes #1 = { uwtable "frame-pointer"="non-leaf" "probe-stack"="inline-asm" "target-cpu"="generic" "target-features"="+v8a,+outline-atomics" }
attributes #2 = { nounwind uwtable "frame-pointer"="non-leaf" "probe-stack"="inline-asm" "target-cpu"="generic" "target-features"="+v8a,+outline-atomics" }
attributes #3 = { "target-cpu"="generic" }
attributes #4 = { nocallback nofree nounwind willreturn memory(argmem: readwrite) }
attributes #5 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #6 = { cold noinline noreturn uwtable "frame-pointer"="non-leaf" "probe-stack"="inline-asm" "target-cpu"="generic" "target-features"="+v8a,+outline-atomics" }
attributes #7 = { nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: write) }
attributes #8 = { cold minsize noinline noreturn optsize uwtable "frame-pointer"="non-leaf" "probe-stack"="inline-asm" "target-cpu"="generic" "target-features"="+v8a,+outline-atomics" }
attributes #9 = { nocallback nofree nounwind willreturn memory(argmem: write) }
attributes #10 = { nocallback nofree nosync nounwind willreturn memory(inaccessiblemem: readwrite) }
attributes #11 = { noreturn }
attributes #12 = { nounwind }
attributes #13 = { memory(inaccessiblemem: readwrite) }
!llvm.module.flags = !{!0}
!llvm.ident = !{!1}
!0 = !{i32 8, !"PIC Level", i32 2}
!1 = !{!"rustc version 1.89.0 (29483883e 2025-08-04)"}
!2 = !{!3}
!3 = distinct !{!3, !4, !"_ZN45_$LT$$LP$$RP$$u20$as$u20$core..fmt..Debug$GT$3fmt17h490b8ed71f2febacE: %f"}
!4 = distinct !{!4, !"_ZN45_$LT$$LP$$RP$$u20$as$u20$core..fmt..Debug$GT$3fmt17h490b8ed71f2febacE"}
!5 = !{!6}
!6 = distinct !{!6, !7, !"<&mut [u64] as core::convert::AsMut<[u64]>>::as_mut: %self"}
!7 = distinct !{!7, !"<&mut [u64] as core::convert::AsMut<[u64]>>::as_mut"}
!8 = !{}
!9 = !{i64 8}
!10 = !{!11}
!11 = distinct !{!11, !12, !"<[u64] as core::convert::AsMut<[u64]>>::as_mut: %self.0"}
!12 = distinct !{!12, !"<[u64] as core::convert::AsMut<[u64]>>::as_mut"}
!13 = !{!14}
!14 = distinct !{!14, !15, !"<&mut [u64] as core::convert::AsMut<[u64]>>::as_mut: %self"}
!15 = distinct !{!15, !"<&mut [u64] as core::convert::AsMut<[u64]>>::as_mut"}
!16 = !{!17}
!17 = distinct !{!17, !18, !"<[u64] as core::convert::AsMut<[u64]>>::as_mut: %self.0"}
!18 = distinct !{!18, !"<[u64] as core::convert::AsMut<[u64]>>::as_mut"}
!19 = !{i8 0, i8 16}
!20 = !{!21}
!21 = distinct !{!21, !22, !"<core::result::Result<fastp::curve::Point<48>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<48>::{closure#1}>: %self"}
!22 = distinct !{!22, !"<core::result::Result<fastp::curve::Point<48>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<48>::{closure#1}>"}
!23 = !{!24}
!24 = distinct !{!24, !22, !"<core::result::Result<fastp::curve::Point<48>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<48>::{closure#1}>: %f"}
!25 = !{i8 0, i8 2}
!26 = !{!21, !24}
!27 = !{!28}
!28 = distinct !{!28, !29, !"fastp::curve::driver::through::<48>::{closure#1}: %_1"}
!29 = distinct !{!29, !"fastp::curve::driver::through::<48>::{closure#1}"}
!30 = !{!31}
!31 = distinct !{!31, !29, !"fastp::curve::driver::through::<48>::{closure#1}: %x"}
!32 = !{!28, !21}
!33 = !{!34}
!34 = distinct !{!34, !35, !"fastp::curve::driver::through::<48>::{closure#0}: %_1"}
!35 = distinct !{!35, !"fastp::curve::driver::through::<48>::{closure#0}"}
!36 = !{!37}
!37 = distinct !{!37, !35, !"fastp::curve::driver::through::<48>::{closure#0}: %b.0"}
!38 = !{!39}
!39 = distinct !{!39, !40, !"<[u8]>::as_ptr: %self.0"}
!40 = distinct !{!40, !"<[u8]>::as_ptr"}
!41 = !{!34, !21}
!42 = !{!43}
!43 = distinct !{!43, !44, !"<core::result::Result<fastp::curve::Signature<48>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<48>::{closure#2}>: %self"}
!44 = distinct !{!44, !"<core::result::Result<fastp::curve::Signature<48>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<48>::{closure#2}>"}
!45 = !{!46}
!46 = distinct !{!46, !44, !"<core::result::Result<fastp::curve::Signature<48>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<48>::{closure#2}>: %f"}
!47 = !{!43, !46}
!48 = !{!49}
!49 = distinct !{!49, !50, !"fastp::curve::driver::through::<48>::{closure#2}: %_1"}
!50 = distinct !{!50, !"fastp::curve::driver::through::<48>::{closure#2}"}
!51 = !{!52}
!52 = distinct !{!52, !50, !"fastp::curve::driver::through::<48>::{closure#2}: %x"}
!53 = !{!49, !43}
!54 = !{!55}
!55 = distinct !{!55, !56, !"fastp::curve::driver::through::<48>::{closure#0}: %_1"}
!56 = distinct !{!56, !"fastp::curve::driver::through::<48>::{closure#0}"}
!57 = !{!58}
!58 = distinct !{!58, !56, !"fastp::curve::driver::through::<48>::{closure#0}: %b.0"}
!59 = !{!60}
!60 = distinct !{!60, !61, !"<[u8]>::as_ptr: %self.0"}
!61 = distinct !{!61, !"<[u8]>::as_ptr"}
!62 = !{!55, !43}
!63 = !{!64}
!64 = distinct !{!64, !65, !"<core::result::Result<fastp::curve::Point<66>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<66>::{closure#1}>: %self"}
!65 = distinct !{!65, !"<core::result::Result<fastp::curve::Point<66>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<66>::{closure#1}>"}
!66 = !{!67}
!67 = distinct !{!67, !65, !"<core::result::Result<fastp::curve::Point<66>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<66>::{closure#1}>: %f"}
!68 = !{!64, !67}
!69 = !{!70}
!70 = distinct !{!70, !71, !"fastp::curve::driver::through::<66>::{closure#1}: %_1"}
!71 = distinct !{!71, !"fastp::curve::driver::through::<66>::{closure#1}"}
!72 = !{!73}
!73 = distinct !{!73, !71, !"fastp::curve::driver::through::<66>::{closure#1}: %x"}
!74 = !{!70, !64}
!75 = !{!76}
!76 = distinct !{!76, !77, !"fastp::curve::driver::through::<66>::{closure#0}: %_1"}
!77 = distinct !{!77, !"fastp::curve::driver::through::<66>::{closure#0}"}
!78 = !{!79}
!79 = distinct !{!79, !77, !"fastp::curve::driver::through::<66>::{closure#0}: %b.0"}
!80 = !{!81}
!81 = distinct !{!81, !82, !"<[u8]>::as_ptr: %self.0"}
!82 = distinct !{!82, !"<[u8]>::as_ptr"}
!83 = !{!76, !64}
!84 = !{!85}
!85 = distinct !{!85, !86, !"<core::result::Result<fastp::curve::Signature<66>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<66>::{closure#2}>: %self"}
!86 = distinct !{!86, !"<core::result::Result<fastp::curve::Signature<66>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<66>::{closure#2}>"}
!87 = !{!88}
!88 = distinct !{!88, !86, !"<core::result::Result<fastp::curve::Signature<66>, fastp::curve::Error>>::map_or::<u64, fastp::curve::driver::through<66>::{closure#2}>: %f"}
!89 = !{!85, !88}
!90 = !{!91}
!91 = distinct !{!91, !92, !"fastp::curve::driver::through::<66>::{closure#2}: %_1"}
!92 = distinct !{!92, !"fastp::curve::driver::through::<66>::{closure#2}"}
!93 = !{!94}
!94 = distinct !{!94, !92, !"fastp::curve::driver::through::<66>::{closure#2}: %x"}
!95 = !{!91, !85}
!96 = !{!97}
!97 = distinct !{!97, !98, !"fastp::curve::driver::through::<66>::{closure#0}: %_1"}
!98 = distinct !{!98, !"fastp::curve::driver::through::<66>::{closure#0}"}
!99 = !{!100}
!100 = distinct !{!100, !98, !"fastp::curve::driver::through::<66>::{closure#0}: %b.0"}
!101 = !{!102}
!102 = distinct !{!102, !103, !"<[u8]>::as_ptr: %self.0"}
!103 = distinct !{!103, !"<[u8]>::as_ptr"}
!104 = !{!97, !85}
!105 = !{!106}
!106 = distinct !{!106, !107, !"core::mem::drop::<fastp::curve::Peer<48, &mut [u64]>>: %_x"}
!107 = distinct !{!107, !"core::mem::drop::<fastp::curve::Peer<48, &mut [u64]>>"}
!108 = !{!109}
!109 = distinct !{!109, !110, !"core::ptr::drop_in_place::<fastp::curve::Peer<48, &mut [u64]>>: %_1"}
!110 = distinct !{!110, !"core::ptr::drop_in_place::<fastp::curve::Peer<48, &mut [u64]>>"}
!111 = !{!112}
!112 = distinct !{!112, !113, !"core::ptr::drop_in_place::<fastp::system::Secret<48>>: %_1"}
!113 = distinct !{!113, !"core::ptr::drop_in_place::<fastp::system::Secret<48>>"}
!114 = !{!115}
!115 = distinct !{!115, !116, !"<*mut fastp::system::Secret<48>>::write: %val"}
!116 = distinct !{!116, !"<*mut fastp::system::Secret<48>>::write"}
!117 = !{!118}
!118 = distinct !{!118, !119, !"<*mut fastp::curve::Work>::write: %val"}
!119 = distinct !{!119, !"<*mut fastp::curve::Work>::write"}
!120 = !{!121}
!121 = distinct !{!121, !122, !"<*mut fastp::curve::Work>::write: %val"}
!122 = distinct !{!122, !"<*mut fastp::curve::Work>::write"}
!123 = !{!124}
!124 = distinct !{!124, !125, !"core::mem::drop::<fastp::curve::Peer<66, &mut [u64]>>: %_x"}
!125 = distinct !{!125, !"core::mem::drop::<fastp::curve::Peer<66, &mut [u64]>>"}
!126 = !{!127}
!127 = distinct !{!127, !128, !"core::ptr::drop_in_place::<fastp::curve::Peer<66, &mut [u64]>>: %_1"}
!128 = distinct !{!128, !"core::ptr::drop_in_place::<fastp::curve::Peer<66, &mut [u64]>>"}
!129 = !{!130}
!130 = distinct !{!130, !131, !"core::ptr::drop_in_place::<fastp::system::Secret<66>>: %_1"}
!131 = distinct !{!131, !"core::ptr::drop_in_place::<fastp::system::Secret<66>>"}
!132 = !{!133}
!133 = distinct !{!133, !134, !"<*mut fastp::system::Secret<66>>::write: %val"}
!134 = distinct !{!134, !"<*mut fastp::system::Secret<66>>::write"}
!135 = !{!136}
!136 = distinct !{!136, !137, !"<*mut fastp::curve::Work>::write: %val"}
!137 = distinct !{!137, !"<*mut fastp::curve::Work>::write"}
!138 = !{!139}
!139 = distinct !{!139, !140, !"<*mut fastp::curve::Work>::write: %val"}
!140 = distinct !{!140, !"<*mut fastp::curve::Work>::write"}
!141 = !{!142}
!142 = distinct !{!142, !143, !"_ZN4core3num23_$LT$impl$u20$usize$GT$8div_ceil17h80c56c1e1d0e032dE: argument 0"}
!143 = distinct !{!143, !"_ZN4core3num23_$LT$impl$u20$usize$GT$8div_ceil17h80c56c1e1d0e032dE"}
!144 = !{!145}
!145 = distinct !{!145, !146, !"_ZN4core3num23_$LT$impl$u20$usize$GT$8div_ceil17h80c56c1e1d0e032dE: argument 0"}
!146 = distinct !{!146, !"_ZN4core3num23_$LT$impl$u20$usize$GT$8div_ceil17h80c56c1e1d0e032dE"}
!147 = !{!148}
!148 = distinct !{!148, !149, !"<[u8]>::fill: %self.0"}
!149 = distinct !{!149, !"<[u8]>::fill"}
!150 = !{!151}
!151 = distinct !{!151, !152, !"<[u8] as core::slice::specialize::SpecFill<u8>>::spec_fill: %self.0"}
!152 = distinct !{!152, !"<[u8] as core::slice::specialize::SpecFill<u8>>::spec_fill"}
!153 = !{!154}
!154 = distinct !{!154, !155, !"<core::slice::iter::IterMut<u8> as core::iter::traits::iterator::Iterator>::next: %self"}
!155 = distinct !{!155, !"<core::slice::iter::IterMut<u8> as core::iter::traits::iterator::Iterator>::next"}
!156 = !{!157}
!157 = distinct !{!157, !158, !"<[u64]>::fill: %self.0"}
!158 = distinct !{!158, !"<[u64]>::fill"}
!159 = !{!160}
!160 = distinct !{!160, !161, !"<[u64] as core::slice::specialize::SpecFill<u64>>::spec_fill: %self.0"}
!161 = distinct !{!161, !"<[u64] as core::slice::specialize::SpecFill<u64>>::spec_fill"}
!162 = !{!163}
!163 = distinct !{!163, !164, !"<core::slice::iter::IterMut<u64> as core::iter::traits::iterator::Iterator>::next: %self"}
!164 = distinct !{!164, !"<core::slice::iter::IterMut<u64> as core::iter::traits::iterator::Iterator>::next"}
!165 = !{!166}
!166 = distinct !{!166, !167, !"<[u8]>::as_mut_ptr: %self.0"}
!167 = distinct !{!167, !"<[u8]>::as_mut_ptr"}
!168 = !{i64 0}
!169 = !{!170}
!170 = distinct !{!170, !171, !"<[u64]>::as_mut_ptr: %self.0"}
!171 = distinct !{!171, !"<[u64]>::as_mut_ptr"}
!172 = !{i64 0}
!173 = !{!174}
!174 = distinct !{!174, !175, !"<core::result::Result<fastp::curve::Point<48>, fastp::curve::Error> as core::ops::try_trait::FromResidual<core::result::Result<core::convert::Infallible, fastp::curve::Error>>>::from_residual: %_0"}
!175 = distinct !{!175, !"<core::result::Result<fastp::curve::Point<48>, fastp::curve::Error> as core::ops::try_trait::FromResidual<core::result::Result<core::convert::Infallible, fastp::curve::Error>>>::from_residual"}
!176 = !{!177}
!177 = distinct !{!177, !178, !"<[u8] as core::ops::index::Index<core::ops::range::RangeTo<usize>>>::index: %self.0"}
!178 = distinct !{!178, !"<[u8] as core::ops::index::Index<core::ops::range::RangeTo<usize>>>::index"}
!179 = !{!180}
!180 = distinct !{!180, !178, !"<[u8] as core::ops::index::Index<core::ops::range::RangeTo<usize>>>::index: argument 1"}
!181 = !{!182}
!182 = distinct !{!182, !183, !"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index: %slice.0"}
!183 = distinct !{!183, !"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index"}
!184 = !{!185}
!185 = distinct !{!185, !183, !"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index: argument 1"}
!186 = !{!187}
!187 = distinct !{!187, !188, !"<core::ops::range::Range<usize> as core::slice::index::SliceIndex<[u8]>>::index: %slice.0"}
!188 = distinct !{!188, !"<core::ops::range::Range<usize> as core::slice::index::SliceIndex<[u8]>>::index"}
!189 = !{!190}
!190 = distinct !{!190, !188, !"<core::ops::range::Range<usize> as core::slice::index::SliceIndex<[u8]>>::index: argument 1"}
!191 = !{!"branch_weights", !"expected", i32 1, i32 2000}
!192 = !{!187, !182}
!193 = !{!194}
!194 = distinct !{!194, !195, !"<&[u8] as core::convert::TryInto<[u8; 48]>>::try_into: %_0"}
!195 = distinct !{!195, !"<&[u8] as core::convert::TryInto<[u8; 48]>>::try_into"}
!196 = !{!197}
!197 = distinct !{!197, !195, !"<&[u8] as core::convert::TryInto<[u8; 48]>>::try_into: %self.0"}
!198 = !{!199}
!199 = distinct !{!199, !200, !"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from: %_0"}
!200 = distinct !{!200, !"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from"}
!201 = !{!202}
!202 = distinct !{!202, !200, !"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from: %slice.0"}
!203 = !{!204}
!204 = distinct !{!204, !205, !"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap: %t"}
!205 = distinct !{!205, !"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap"}
!206 = !{!207}
!207 = distinct !{!207, !205, !"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap: %self"}
!208 = !{!209}
!209 = distinct !{!209, !205, !"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap: argument 2"}
!210 = !{!204, !207}
!211 = !{!212}
!212 = distinct !{!212, !213, !"<[u8] as core::ops::index::Index<core::ops::range::RangeFrom<usize>>>::index: %self.0"}
!213 = distinct !{!213, !"<[u8] as core::ops::index::Index<core::ops::range::RangeFrom<usize>>>::index"}
!214 = !{!215}
!215 = distinct !{!215, !213, !"<[u8] as core::ops::index::Index<core::ops::range::RangeFrom<usize>>>::index: argument 1"}
!216 = !{!217}
!217 = distinct !{!217, !218, !"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index: %slice.0"}
!218 = distinct !{!218, !"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index"}
!219 = !{!220}
!220 = distinct !{!220, !218, !"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index: argument 1"}
!221 = !{!222}
!222 = distinct !{!222, !223, !"<&[u8] as core::convert::TryInto<[u8; 48]>>::try_into: %_0"}
!223 = distinct !{!223, !"<&[u8] as core::convert::TryInto<[u8; 48]>>::try_into"}
!224 = !{!225}
!225 = distinct !{!225, !223, !"<&[u8] as core::convert::TryInto<[u8; 48]>>::try_into: %self.0"}
!226 = !{!227}
!227 = distinct !{!227, !228, !"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from: %_0"}
!228 = distinct !{!228, !"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from"}
!229 = !{!230}
!230 = distinct !{!230, !228, !"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from: %slice.0"}
!231 = !{!232}
!232 = distinct !{!232, !233, !"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap: %t"}
!233 = distinct !{!233, !"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap"}
!234 = !{!235}
!235 = distinct !{!235, !233, !"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap: %self"}
!236 = !{!237}
!237 = distinct !{!237, !233, !"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap: argument 2"}
!238 = !{!232, !235}
!239 = !{!240}
!240 = distinct !{!240, !241, !"<core::result::Result<fastp::curve::Point<66>, fastp::curve::Error> as core::ops::try_trait::FromResidual<core::result::Result<core::convert::Infallible, fastp::curve::Error>>>::from_residual: %_0"}
!241 = distinct !{!241, !"<core::result::Result<fastp::curve::Point<66>, fastp::curve::Error> as core::ops::try_trait::FromResidual<core::result::Result<core::convert::Infallible, fastp::curve::Error>>>::from_residual"}
!242 = !{!243}
!243 = distinct !{!243, !244, !"<[u8] as core::ops::index::Index<core::ops::range::RangeTo<usize>>>::index: %self.0"}
!244 = distinct !{!244, !"<[u8] as core::ops::index::Index<core::ops::range::RangeTo<usize>>>::index"}
!245 = !{!246}
!246 = distinct !{!246, !244, !"<[u8] as core::ops::index::Index<core::ops::range::RangeTo<usize>>>::index: argument 1"}
!247 = !{!248}
!248 = distinct !{!248, !249, !"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index: %slice.0"}
!249 = distinct !{!249, !"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index"}
!250 = !{!251}
!251 = distinct !{!251, !249, !"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index: argument 1"}
!252 = !{!253}
!253 = distinct !{!253, !254, !"<core::ops::range::Range<usize> as core::slice::index::SliceIndex<[u8]>>::index: %slice.0"}
!254 = distinct !{!254, !"<core::ops::range::Range<usize> as core::slice::index::SliceIndex<[u8]>>::index"}
!255 = !{!256}
!256 = distinct !{!256, !254, !"<core::ops::range::Range<usize> as core::slice::index::SliceIndex<[u8]>>::index: argument 1"}
!257 = !{!253, !248}
!258 = !{!259}
!259 = distinct !{!259, !260, !"<&[u8] as core::convert::TryInto<[u8; 66]>>::try_into: %_0"}
!260 = distinct !{!260, !"<&[u8] as core::convert::TryInto<[u8; 66]>>::try_into"}
!261 = !{!262}
!262 = distinct !{!262, !260, !"<&[u8] as core::convert::TryInto<[u8; 66]>>::try_into: %self.0"}
!263 = !{!264}
!264 = distinct !{!264, !265, !"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from: %_0"}
!265 = distinct !{!265, !"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from"}
!266 = !{!267}
!267 = distinct !{!267, !265, !"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from: %slice.0"}
!268 = !{!269}
!269 = distinct !{!269, !270, !"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap: %t"}
!270 = distinct !{!270, !"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap"}
!271 = !{!272}
!272 = distinct !{!272, !270, !"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap: %self"}
!273 = !{!274}
!274 = distinct !{!274, !270, !"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap: argument 2"}
!275 = !{!269, !272}
!276 = !{!277}
!277 = distinct !{!277, !278, !"<[u8] as core::ops::index::Index<core::ops::range::RangeFrom<usize>>>::index: %self.0"}
!278 = distinct !{!278, !"<[u8] as core::ops::index::Index<core::ops::range::RangeFrom<usize>>>::index"}
!279 = !{!280}
!280 = distinct !{!280, !278, !"<[u8] as core::ops::index::Index<core::ops::range::RangeFrom<usize>>>::index: argument 1"}
!281 = !{!282}
!282 = distinct !{!282, !283, !"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index: %slice.0"}
!283 = distinct !{!283, !"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index"}
!284 = !{!285}
!285 = distinct !{!285, !283, !"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index: argument 1"}
!286 = !{!287}
!287 = distinct !{!287, !288, !"<&[u8] as core::convert::TryInto<[u8; 66]>>::try_into: %_0"}
!288 = distinct !{!288, !"<&[u8] as core::convert::TryInto<[u8; 66]>>::try_into"}
!289 = !{!290}
!290 = distinct !{!290, !288, !"<&[u8] as core::convert::TryInto<[u8; 66]>>::try_into: %self.0"}
!291 = !{!292}
!292 = distinct !{!292, !293, !"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from: %_0"}
!293 = distinct !{!293, !"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from"}
!294 = !{!295}
!295 = distinct !{!295, !293, !"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from: %slice.0"}
!296 = !{!297}
!297 = distinct !{!297, !298, !"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap: %t"}
!298 = distinct !{!298, !"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap"}
!299 = !{!300}
!300 = distinct !{!300, !298, !"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap: %self"}
!301 = !{!302}
!302 = distinct !{!302, !298, !"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap: argument 2"}
!303 = !{!297, !300}
!304 = !{!305}
!305 = distinct !{!305, !306, !"<[[u8; 48]]>::as_flattened: %self.0"}
!306 = distinct !{!306, !"<[[u8; 48]]>::as_flattened"}
!307 = !{!308}
!308 = distinct !{!308, !309, !"<[[u8; 66]]>::as_flattened: %self.0"}
!309 = distinct !{!309, !"<[[u8; 66]]>::as_flattened"}
!310 = !{!311}
!311 = distinct !{!311, !312, !"<core::result::Result<fastp::curve::Signature<48>, fastp::curve::Error> as core::ops::try_trait::FromResidual<core::result::Result<core::convert::Infallible, fastp::curve::Error>>>::from_residual: %_0"}
!312 = distinct !{!312, !"<core::result::Result<fastp::curve::Signature<48>, fastp::curve::Error> as core::ops::try_trait::FromResidual<core::result::Result<core::convert::Infallible, fastp::curve::Error>>>::from_residual"}
!313 = !{!314}
!314 = distinct !{!314, !315, !"<[u8] as core::ops::index::Index<core::ops::range::RangeTo<usize>>>::index: %self.0"}
!315 = distinct !{!315, !"<[u8] as core::ops::index::Index<core::ops::range::RangeTo<usize>>>::index"}
!316 = !{!317}
!317 = distinct !{!317, !315, !"<[u8] as core::ops::index::Index<core::ops::range::RangeTo<usize>>>::index: argument 1"}
!318 = !{!319}
!319 = distinct !{!319, !320, !"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index: %slice.0"}
!320 = distinct !{!320, !"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index"}
!321 = !{!322}
!322 = distinct !{!322, !320, !"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index: argument 1"}
!323 = !{!324}
!324 = distinct !{!324, !325, !"<core::ops::range::Range<usize> as core::slice::index::SliceIndex<[u8]>>::index: %slice.0"}
!325 = distinct !{!325, !"<core::ops::range::Range<usize> as core::slice::index::SliceIndex<[u8]>>::index"}
!326 = !{!327}
!327 = distinct !{!327, !325, !"<core::ops::range::Range<usize> as core::slice::index::SliceIndex<[u8]>>::index: argument 1"}
!328 = !{!324, !319}
!329 = !{!330}
!330 = distinct !{!330, !331, !"<&[u8] as core::convert::TryInto<[u8; 48]>>::try_into: %_0"}
!331 = distinct !{!331, !"<&[u8] as core::convert::TryInto<[u8; 48]>>::try_into"}
!332 = !{!333}
!333 = distinct !{!333, !331, !"<&[u8] as core::convert::TryInto<[u8; 48]>>::try_into: %self.0"}
!334 = !{!335}
!335 = distinct !{!335, !336, !"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from: %_0"}
!336 = distinct !{!336, !"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from"}
!337 = !{!338}
!338 = distinct !{!338, !336, !"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from: %slice.0"}
!339 = !{!340}
!340 = distinct !{!340, !341, !"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap: %t"}
!341 = distinct !{!341, !"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap"}
!342 = !{!343}
!343 = distinct !{!343, !341, !"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap: %self"}
!344 = !{!345}
!345 = distinct !{!345, !341, !"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap: argument 2"}
!346 = !{!340, !343}
!347 = !{!348}
!348 = distinct !{!348, !349, !"<[u8] as core::ops::index::Index<core::ops::range::RangeFrom<usize>>>::index: %self.0"}
!349 = distinct !{!349, !"<[u8] as core::ops::index::Index<core::ops::range::RangeFrom<usize>>>::index"}
!350 = !{!351}
!351 = distinct !{!351, !349, !"<[u8] as core::ops::index::Index<core::ops::range::RangeFrom<usize>>>::index: argument 1"}
!352 = !{!353}
!353 = distinct !{!353, !354, !"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index: %slice.0"}
!354 = distinct !{!354, !"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index"}
!355 = !{!356}
!356 = distinct !{!356, !354, !"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index: argument 1"}
!357 = !{!358}
!358 = distinct !{!358, !359, !"<&[u8] as core::convert::TryInto<[u8; 48]>>::try_into: %_0"}
!359 = distinct !{!359, !"<&[u8] as core::convert::TryInto<[u8; 48]>>::try_into"}
!360 = !{!361}
!361 = distinct !{!361, !359, !"<&[u8] as core::convert::TryInto<[u8; 48]>>::try_into: %self.0"}
!362 = !{!363}
!363 = distinct !{!363, !364, !"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from: %_0"}
!364 = distinct !{!364, !"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from"}
!365 = !{!366}
!366 = distinct !{!366, !364, !"<[u8; 48] as core::convert::TryFrom<&[u8]>>::try_from: %slice.0"}
!367 = !{!368}
!368 = distinct !{!368, !369, !"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap: %t"}
!369 = distinct !{!369, !"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap"}
!370 = !{!371}
!371 = distinct !{!371, !369, !"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap: %self"}
!372 = !{!373}
!373 = distinct !{!373, !369, !"<core::result::Result<[u8; 48], core::array::TryFromSliceError>>::unwrap: argument 2"}
!374 = !{!368, !371}
!375 = !{!376}
!376 = distinct !{!376, !377, !"<core::result::Result<fastp::curve::Signature<66>, fastp::curve::Error> as core::ops::try_trait::FromResidual<core::result::Result<core::convert::Infallible, fastp::curve::Error>>>::from_residual: %_0"}
!377 = distinct !{!377, !"<core::result::Result<fastp::curve::Signature<66>, fastp::curve::Error> as core::ops::try_trait::FromResidual<core::result::Result<core::convert::Infallible, fastp::curve::Error>>>::from_residual"}
!378 = !{!379}
!379 = distinct !{!379, !380, !"<[u8] as core::ops::index::Index<core::ops::range::RangeTo<usize>>>::index: %self.0"}
!380 = distinct !{!380, !"<[u8] as core::ops::index::Index<core::ops::range::RangeTo<usize>>>::index"}
!381 = !{!382}
!382 = distinct !{!382, !380, !"<[u8] as core::ops::index::Index<core::ops::range::RangeTo<usize>>>::index: argument 1"}
!383 = !{!384}
!384 = distinct !{!384, !385, !"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index: %slice.0"}
!385 = distinct !{!385, !"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index"}
!386 = !{!387}
!387 = distinct !{!387, !385, !"<core::ops::range::RangeTo<usize> as core::slice::index::SliceIndex<[u8]>>::index: argument 1"}
!388 = !{!389}
!389 = distinct !{!389, !390, !"<core::ops::range::Range<usize> as core::slice::index::SliceIndex<[u8]>>::index: %slice.0"}
!390 = distinct !{!390, !"<core::ops::range::Range<usize> as core::slice::index::SliceIndex<[u8]>>::index"}
!391 = !{!392}
!392 = distinct !{!392, !390, !"<core::ops::range::Range<usize> as core::slice::index::SliceIndex<[u8]>>::index: argument 1"}
!393 = !{!389, !384}
!394 = !{!395}
!395 = distinct !{!395, !396, !"<&[u8] as core::convert::TryInto<[u8; 66]>>::try_into: %_0"}
!396 = distinct !{!396, !"<&[u8] as core::convert::TryInto<[u8; 66]>>::try_into"}
!397 = !{!398}
!398 = distinct !{!398, !396, !"<&[u8] as core::convert::TryInto<[u8; 66]>>::try_into: %self.0"}
!399 = !{!400}
!400 = distinct !{!400, !401, !"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from: %_0"}
!401 = distinct !{!401, !"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from"}
!402 = !{!403}
!403 = distinct !{!403, !401, !"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from: %slice.0"}
!404 = !{!405}
!405 = distinct !{!405, !406, !"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap: %t"}
!406 = distinct !{!406, !"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap"}
!407 = !{!408}
!408 = distinct !{!408, !406, !"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap: %self"}
!409 = !{!410}
!410 = distinct !{!410, !406, !"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap: argument 2"}
!411 = !{!405, !408}
!412 = !{!413}
!413 = distinct !{!413, !414, !"<[u8] as core::ops::index::Index<core::ops::range::RangeFrom<usize>>>::index: %self.0"}
!414 = distinct !{!414, !"<[u8] as core::ops::index::Index<core::ops::range::RangeFrom<usize>>>::index"}
!415 = !{!416}
!416 = distinct !{!416, !414, !"<[u8] as core::ops::index::Index<core::ops::range::RangeFrom<usize>>>::index: argument 1"}
!417 = !{!418}
!418 = distinct !{!418, !419, !"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index: %slice.0"}
!419 = distinct !{!419, !"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index"}
!420 = !{!421}
!421 = distinct !{!421, !419, !"<core::ops::range::RangeFrom<usize> as core::slice::index::SliceIndex<[u8]>>::index: argument 1"}
!422 = !{!423}
!423 = distinct !{!423, !424, !"<&[u8] as core::convert::TryInto<[u8; 66]>>::try_into: %_0"}
!424 = distinct !{!424, !"<&[u8] as core::convert::TryInto<[u8; 66]>>::try_into"}
!425 = !{!426}
!426 = distinct !{!426, !424, !"<&[u8] as core::convert::TryInto<[u8; 66]>>::try_into: %self.0"}
!427 = !{!428}
!428 = distinct !{!428, !429, !"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from: %_0"}
!429 = distinct !{!429, !"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from"}
!430 = !{!431}
!431 = distinct !{!431, !429, !"<[u8; 66] as core::convert::TryFrom<&[u8]>>::try_from: %slice.0"}
!432 = !{!433}
!433 = distinct !{!433, !434, !"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap: %t"}
!434 = distinct !{!434, !"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap"}
!435 = !{!436}
!436 = distinct !{!436, !434, !"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap: %self"}
!437 = !{!438}
!438 = distinct !{!438, !434, !"<core::result::Result<[u8; 66], core::array::TryFromSliceError>>::unwrap: argument 2"}
!439 = !{!433, !436}
!440 = !{!441}
!441 = distinct !{!441, !442, !"<[[u8; 48]]>::as_flattened: %self.0"}
!442 = distinct !{!442, !"<[[u8; 48]]>::as_flattened"}
!443 = !{!444}
!444 = distinct !{!444, !445, !"<[[u8; 66]]>::as_flattened: %self.0"}
!445 = distinct !{!445, !"<[[u8; 66]]>::as_flattened"}
