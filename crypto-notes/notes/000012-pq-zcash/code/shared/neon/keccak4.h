// written by gen_keccak4.py
#pragma once
#ifdef __cplusplus
extern "C" {
#endif
void keccak4(const void *state, void *out, long n), keccak4_12(const void *state, void *out, long n);
#ifdef __cplusplus
}
#endif
__asm__(R"(
.text
.p2align 6
.weak keccak4
.hidden keccak4
.type keccak4,%function
keccak4:
hint #34
sub sp,sp,#208
stp x19,x20,[sp,#48]
stp x21,x22,[sp,#64]
stp x23,x24,[sp,#80]
stp x25,x26,[sp,#96]
stp x27,x28,[sp,#112]
stp x29,x30,[sp,#128]
stp d8,d9,[sp,#144]
stp d10,d11,[sp,#160]
stp d12,d13,[sp,#176]
stp d14,d15,[sp,#192]
adr x3,.Lkeccak4
stp x3,x0,[sp,#8]
stp x1,x2,[sp,#24]
ldr q0,[x0,#0]
ldr q1,[x0,#64]
ldr q2,[x0,#128]
ldr q3,[x0,#192]
ldr q4,[x0,#256]
ldr q5,[x0,#320]
ldr q6,[x0,#384]
ldr q7,[x0,#448]
ldr q8,[x0,#512]
ldr q9,[x0,#576]
ldr q10,[x0,#640]
ldr q11,[x0,#704]
ldr q12,[x0,#768]
ldr q13,[x0,#832]
ldr q14,[x0,#896]
ldr q15,[x0,#960]
ldr q16,[x0,#1024]
ldr q17,[x0,#1088]
ldr q18,[x0,#1152]
ldr q19,[x0,#1216]
ldr q20,[x0,#1280]
ldr q21,[x0,#1344]
ldr q22,[x0,#1408]
ldr q23,[x0,#1472]
ldr q24,[x0,#1536]
1:
ldr x26,[sp,#16]
ldr x0,[x26,#16]
ldr x1,[x26,#80]
ldr x2,[x26,#144]
ldr x3,[x26,#208]
ldr x4,[x26,#272]
ldr x5,[x26,#336]
ldr x6,[x26,#400]
ldr x7,[x26,#464]
ldr x8,[x26,#528]
ldr x9,[x26,#592]
ldr x10,[x26,#656]
ldr x11,[x26,#720]
ldr x12,[x26,#784]
ldr x13,[x26,#848]
ldr x14,[x26,#912]
ldr x15,[x26,#976]
ldr x16,[x26,#1040]
ldr x17,[x26,#1104]
ldr x19,[x26,#1168]
ldr x20,[x26,#1232]
ldr x21,[x26,#1296]
ldr x22,[x26,#1360]
ldr x23,[x26,#1424]
ldr x24,[x26,#1488]
ldr x25,[x26,#1552]
add x26,x26,#8
str x26,[sp,#16]
str x1,[sp,#0]
eor v25.16b,v0.16b,v5.16b
eor x26,x0,x5
eor v26.16b,v1.16b,v6.16b
eor x27,x1,x6
eor v27.16b,v2.16b,v7.16b
eor x28,x2,x7
eor x29,x3,x8
eor v28.16b,v3.16b,v8.16b
eor x30,x4,x9
eor v29.16b,v4.16b,v9.16b
eor x26,x26,x10
eor v25.16b,v25.16b,v10.16b
eor x27,x27,x11
eor x28,x28,x12
eor v26.16b,v26.16b,v11.16b
eor x29,x29,x13
eor v27.16b,v27.16b,v12.16b
eor x30,x30,x14
eor v28.16b,v28.16b,v13.16b
eor x26,x26,x15
eor x27,x27,x16
eor v29.16b,v29.16b,v14.16b
eor x28,x28,x17
eor v25.16b,v25.16b,v15.16b
eor x29,x29,x19
eor v26.16b,v26.16b,v16.16b
eor x30,x30,x20
eor x26,x26,x21
eor v27.16b,v27.16b,v17.16b
eor x27,x27,x22
eor v28.16b,v28.16b,v18.16b
eor x28,x28,x23
eor v29.16b,v29.16b,v19.16b
eor x29,x29,x24
eor x30,x30,x25
eor v25.16b,v25.16b,v20.16b
eor x1,x30,x27,ror #63
eor v26.16b,v26.16b,v21.16b
eor x27,x27,x29,ror #63
eor v27.16b,v27.16b,v22.16b
eor x29,x29,x26,ror #63
eor x26,x26,x28,ror #63
eor v28.16b,v28.16b,v23.16b
eor x28,x28,x30,ror #63
eor v29.16b,v29.16b,v24.16b
eor x0,x1,x0
add v30.2d,v26.2d,v26.2d
mov x30,x1
eor x1,x26,x6
sri v30.2d,v26.2d,#63
eor x6,x29,x9
eor v30.16b,v29.16b,v30.16b
eor x9,x27,x23
eor x23,x29,x14
add v31.2d,v28.2d,v28.2d
eor x14,x30,x21
sri v31.2d,v28.2d,#63
eor x21,x27,x2
eor v26.16b,v26.16b,v31.16b
eor x2,x27,x12
eor x12,x28,x13
add v31.2d,v25.2d,v25.2d
eor x13,x29,x20
sri v31.2d,v25.2d,#63
eor x20,x28,x24
eor v28.16b,v28.16b,v31.16b
eor x24,x30,x15
eor x15,x29,x4
add v31.2d,v27.2d,v27.2d
eor x4,x29,x25
sri v31.2d,v27.2d,#63
eor x25,x26,x22
eor v25.16b,v25.16b,v31.16b
eor x22,x28,x8
eor x8,x26,x16
add v31.2d,v29.2d,v29.2d
eor x16,x30,x5
sri v31.2d,v29.2d,#63
eor x5,x28,x3
eor v27.16b,v27.16b,v31.16b
eor x3,x28,x19
eor x19,x27,x17
eor v31.16b,v8.16b,v27.16b
eor x17,x26,x11
eor v16.16b,v16.16b,v25.16b
eor x11,x27,x7
eor v5.16b,v5.16b,v30.16b
eor x7,x30,x10
ldr x10,[sp,#0]
shl v8.2d,v16.2d,#45
eor x10,x26,x10
eor v3.16b,v3.16b,v27.16b
ldr x29,[sp,#8]
sri v8.2d,v16.2d,#19
bic x26,x2,x1,ror #63
bic x27,x3,x2,ror #42
eor v18.16b,v18.16b,v27.16b
bic x28,x4,x3,ror #57
shl v16.2d,v5.2d,#36
eor x2,x28,x2,ror #35
eor v17.16b,v17.16b,v26.16b
bic x28,x0,x4,ror #50
eor x3,x28,x3,ror #43
sri v16.2d,v5.2d,#28
bic x28,x1,x0,ror #44
eor v11.16b,v11.16b,v25.16b
eor x0,x0,x26,ror #21
eor x1,x27,x1,ror #41
shl v5.2d,v3.2d,#28
eor x4,x28,x4,ror #30
eor v7.16b,v7.16b,v26.16b
bic x26,x7,x6,ror #47
sri v5.2d,v3.2d,#36
bic x27,x8,x7,ror #42
bic x28,x9,x8,ror #16
eor v10.16b,v10.16b,v30.16b
eor x7,x28,x7,ror #58
shl v3.2d,v18.2d,#21
bic x28,x5,x9,ror #31
eor v1.16b,v1.16b,v25.16b
eor x8,x28,x8,ror #47
bic x28,x6,x5,ror #56
sri v3.2d,v18.2d,#43
eor x5,x26,x5,ror #39
eor v6.16b,v6.16b,v25.16b
eor x6,x27,x6,ror #25
shl v18.2d,v17.2d,#15
eor x9,x28,x9,ror #23
ldr x30,[x29,#0]
eor v9.16b,v9.16b,v28.16b
bic x26,x12,x11,ror #19
sri v18.2d,v17.2d,#49
bic x27,x13,x12,ror #47
eor v22.16b,v22.16b,v26.16b
bic x28,x14,x13,ror #10
eor x12,x28,x12,ror #57
shl v17.2d,v11.2d,#10
bic x28,x10,x14,ror #47
eor v14.16b,v14.16b,v28.16b
eor x13,x28,x13,ror #57
sri v17.2d,v11.2d,#54
bic x28,x11,x10,ror #5
eor x10,x26,x10,ror #24
eor v20.16b,v20.16b,v30.16b
eor x11,x27,x11,ror #2
shl v11.2d,v7.2d,#6
eor x14,x28,x14,ror #52
eor v2.16b,v2.16b,v26.16b
eor x0,x0,x30
bic x26,x17,x16,ror #38
sri v11.2d,v7.2d,#58
bic x27,x19,x17,ror #5
eor v12.16b,v12.16b,v26.16b
bic x28,x20,x19,ror #41
shl v7.2d,v10.2d,#3
eor x17,x28,x17,ror #46
bic x28,x15,x20,ror #35
eor v13.16b,v13.16b,v27.16b
eor x19,x28,x19,ror #12
sri v7.2d,v10.2d,#61
bic x28,x16,x15,ror #9
eor x15,x26,x15,ror #47
eor v19.16b,v19.16b,v28.16b
eor x16,x27,x16,ror #43
shl v10.2d,v1.2d,#1
eor x20,x28,x20,ror #44
eor v23.16b,v23.16b,v27.16b
bic x26,x23,x22,ror #48
bic x27,x24,x23,ror #2
sri v10.2d,v1.2d,#63
bic x28,x25,x24,ror #25
eor v15.16b,v15.16b,v30.16b
eor x23,x28,x23,ror #27
shl v1.2d,v6.2d,#44
bic x28,x21,x25,ror #60
eor x24,x28,x24,ror #21
eor v4.16b,v4.16b,v28.16b
bic x28,x22,x21,ror #57
sri v1.2d,v6.2d,#20
eor x21,x26,x21,ror #41
eor v24.16b,v24.16b,v28.16b
eor x22,x27,x22,ror #50
eor x25,x28,x25,ror #53
shl v6.2d,v9.2d,#20
str x1,[sp,#0]
eor v21.16b,v21.16b,v25.16b
eor x26,x0,x5,ror #61
sri v6.2d,v9.2d,#44
eor x27,x11,x16,ror #57
eor x28,x23,x2,ror #52
eor v0.16b,v0.16b,v30.16b
eor x29,x3,x13,ror #63
shl v9.2d,v22.2d,#61
eor x30,x14,x9,ror #50
sri v9.2d,v22.2d,#3
eor x26,x26,x15,ror #54
eor x27,x27,x1,ror #51
shl v22.2d,v14.2d,#39
eor x28,x28,x12,ror #48
bic v25.16b,v7.16b,v6.16b
eor x29,x29,x19,ror #37
sri v22.2d,v14.2d,#25
eor x30,x30,x20,ror #34
eor x26,x26,x10,ror #39
bic v26.16b,v8.16b,v7.16b
eor x27,x27,x22,ror #31
shl v14.2d,v20.2d,#18
eor x28,x28,x17,ror #10
bic v27.16b,v9.16b,v8.16b
eor x29,x29,x8,ror #36
eor x30,x30,x4,ror #26
sri v14.2d,v20.2d,#46
eor x26,x26,x21,ror #25
bic v28.16b,v5.16b,v9.16b
eor x27,x27,x6,ror #27
eor x28,x28,x7,ror #5
shl v20.2d,v2.2d,#62
eor x29,x29,x24,ror #2
bic v29.16b,v6.16b,v5.16b
eor x30,x30,x25,ror #15
sri v20.2d,v2.2d,#2
eor x1,x30,x27,ror #61
eor x27,x27,x29,ror #7
eor v5.16b,v5.16b,v25.16b
eor x29,x29,x26,ror #63
shl v2.2d,v12.2d,#43
eor x26,x26,x28,ror #61
eor v6.16b,v6.16b,v26.16b
eor x28,x28,x30,ror #59
eor x0,x1,x0,ror #6
sri v2.2d,v12.2d,#21
mov x30,x1
eor v7.16b,v7.16b,v27.16b
eor x1,x26,x6,ror #19
shl v12.2d,v13.2d,#25
eor x6,x29,x9,ror #44
eor x9,x27,x23,ror #6
eor v8.16b,v8.16b,v28.16b
eor x23,x29,x14,ror #58
sri v12.2d,v13.2d,#39
eor x14,x30,x21,ror #31
eor v9.16b,v9.16b,v29.16b
eor x21,x27,x2,ror #58
eor x2,x27,x12,ror #54
shl v13.2d,v19.2d,#8
eor x12,x28,x13,ror #1
sri v13.2d,v19.2d,#56
eor x13,x29,x20,ror #28
shl v19.2d,v23.2d,#56
eor x20,x28,x24,ror #4
eor x24,x30,x15,ror #60
bic v25.16b,v12.16b,v11.16b
eor x15,x29,x4,ror #20
sri v19.2d,v23.2d,#8
eor x4,x29,x25,ror #9
bic v26.16b,v13.16b,v12.16b
eor x25,x26,x22,ror #23
eor x22,x28,x8,ror #38
shl v23.2d,v15.2d,#41
eor x8,x26,x16,ror #49
bic v27.16b,v14.16b,v13.16b
eor x16,x30,x5,ror #3
sri v23.2d,v15.2d,#23
eor x5,x28,x3,ror #2
eor x3,x28,x19,ror #39
bic v28.16b,v10.16b,v14.16b
eor x19,x27,x17,ror #16
shl v15.2d,v4.2d,#27
eor x17,x26,x11,ror #56
eor x11,x27,x7,ror #11
bic v29.16b,v11.16b,v10.16b
eor x7,x30,x10,ror #45
sri v15.2d,v4.2d,#37
ldr x10,[sp,#0]
eor v10.16b,v10.16b,v25.16b
eor x10,x26,x10,ror #43
ldr x29,[sp,#8]
shl v4.2d,v24.2d,#14
bic x26,x2,x1,ror #7
eor v11.16b,v11.16b,v26.16b
bic x27,x3,x2,ror #36
sri v4.2d,v24.2d,#50
bic x28,x4,x3,ror #55
eor x2,x28,x2,ror #27
eor v12.16b,v12.16b,v27.16b
bic x28,x0,x4,ror #56
shl v24.2d,v21.2d,#2
eor x3,x28,x3,ror #47
eor v13.16b,v13.16b,v28.16b
bic x28,x1,x0,ror #38
eor x0,x0,x26,ror #19
sri v24.2d,v21.2d,#62
eor x1,x27,x1,ror #43
eor v14.16b,v14.16b,v29.16b
eor x4,x28,x4,ror #30
shl v21.2d,v31.2d,#55
bic x26,x7,x6,ror #53
bic x27,x8,x7,ror #36
bic v25.16b,v17.16b,v16.16b
bic x28,x9,x8,ror #24
sri v21.2d,v31.2d,#9
eor x7,x28,x7,ror #60
bic v26.16b,v18.16b,v17.16b
bic x28,x5,x9,ror #25
eor x8,x28,x8,ror #49
bic v27.16b,v19.16b,v18.16b
bic x28,x6,x5,ror #54
bic v28.16b,v15.16b,v19.16b
eor x5,x26,x5,ror #43
bic v29.16b,v16.16b,v15.16b
eor x6,x27,x6,ror #25
eor x9,x28,x9,ror #15
eor v15.16b,v15.16b,v25.16b
ldr x30,[x29,#8]
eor v16.16b,v16.16b,v26.16b
bic x26,x12,x11,ror #13
eor v17.16b,v17.16b,v27.16b
bic x27,x13,x12,ror #45
bic x28,x14,x13,ror #16
eor v18.16b,v18.16b,v28.16b
eor x12,x28,x12,ror #61
eor v19.16b,v19.16b,v29.16b
bic x28,x10,x14,ror #41
eor x13,x28,x13,ror #57
bic v25.16b,v2.16b,v1.16b
bic x28,x11,x10,ror #13
bic v26.16b,v3.16b,v2.16b
eor x10,x26,x10,ror #26
bic v27.16b,v4.16b,v3.16b
eor x11,x27,x11,ror #58
eor x14,x28,x14,ror #54
bic v28.16b,v0.16b,v4.16b
eor x0,x0,x30,ror #6
bic v29.16b,v1.16b,v0.16b
bic x26,x17,x16,ror #32
eor v0.16b,v0.16b,v25.16b
bic x27,x19,x17,ror #13
bic x28,x20,x19,ror #35
eor v1.16b,v1.16b,v26.16b
eor x17,x28,x17,ror #48
eor v2.16b,v2.16b,v27.16b
bic x28,x15,x20,ror #33
eor v3.16b,v3.16b,v28.16b
eor x19,x28,x19,ror #4
bic x28,x16,x15,ror #15
eor v4.16b,v4.16b,v29.16b
eor x15,x26,x15,ror #47
bic v25.16b,v22.16b,v21.16b
ldr q30,[x29,#32]
bic v26.16b,v23.16b,v22.16b
eor x16,x27,x16,ror #45
eor x20,x28,x20,ror #48
bic v27.16b,v24.16b,v23.16b
bic x26,x23,x22,ror #46
bic v28.16b,v20.16b,v24.16b
bic x27,x24,x23,ror #8
bic v29.16b,v21.16b,v20.16b
bic x28,x25,x24,ror #19
eor x23,x28,x23,ror #27
eor v20.16b,v20.16b,v25.16b
bic x28,x21,x25,ror #4
eor v21.16b,v21.16b,v26.16b
eor x24,x28,x24,ror #23
eor v22.16b,v22.16b,v27.16b
bic x28,x22,x21,ror #51
eor x21,x26,x21,ror #33
eor v23.16b,v23.16b,v28.16b
eor x22,x27,x22,ror #54
eor v24.16b,v24.16b,v29.16b
eor x25,x28,x25,ror #55
eor v0.16b,v0.16b,v30.16b
str x1,[sp,#0]
eor v25.16b,v0.16b,v5.16b
eor x26,x0,x5,ror #61
eor v26.16b,v1.16b,v6.16b
eor x27,x11,x1,ror #49
eor v27.16b,v2.16b,v7.16b
eor x28,x23,x7,ror #61
eor x29,x13,x3,ror #59
eor v28.16b,v3.16b,v8.16b
eor x30,x14,x9,ror #58
eor v29.16b,v4.16b,v9.16b
eor x26,x26,x15,ror #60
eor x27,x27,x16,ror #49
eor v25.16b,v25.16b,v10.16b
eor x28,x28,x2,ror #52
eor v26.16b,v26.16b,v11.16b
eor x29,x29,x24,ror #59
eor v27.16b,v27.16b,v12.16b
eor x30,x30,x20,ror #36
eor x26,x26,x10,ror #43
eor v28.16b,v28.16b,v13.16b
eor x27,x27,x6,ror #27
eor v29.16b,v29.16b,v14.16b
eor x28,x28,x12,ror #42
eor x29,x29,x19,ror #38
eor v25.16b,v25.16b,v15.16b
eor x30,x30,x4,ror #34
eor v26.16b,v26.16b,v16.16b
eor x26,x26,x21,ror #31
eor v27.16b,v27.16b,v17.16b
eor x27,x27,x22,ror #25
eor x28,x28,x17,ror #8
eor v28.16b,v28.16b,v18.16b
eor x29,x29,x8,ror #35
eor v29.16b,v29.16b,v19.16b
eor x30,x30,x25,ror #21
eor x1,x30,x27,ror #5
eor v25.16b,v25.16b,v20.16b
eor x27,x27,x29,ror #6
eor v26.16b,v26.16b,v21.16b
eor x29,x29,x26,ror #58
eor v27.16b,v27.16b,v22.16b
eor x26,x26,x28,ror #3
eor x28,x28,x30,ror #51
eor v28.16b,v28.16b,v23.16b
eor x0,x1,x0,ror #8
eor v29.16b,v29.16b,v24.16b
mov x30,x1
eor x1,x26,x6,ror #25
add v30.2d,v26.2d,v26.2d
eor x6,x29,x9,ror #45
sri v30.2d,v26.2d,#63
eor x9,x27,x23,ror #6
eor v30.16b,v29.16b,v30.16b
eor x23,x29,x14,ror #51
eor x14,x30,x21,ror #39
add v31.2d,v28.2d,v28.2d
eor x21,x27,x2,ror #58
sri v31.2d,v28.2d,#63
eor x2,x27,x12,ror #48
eor x12,x28,x13,ror #1
eor v26.16b,v26.16b,v31.16b
eor x13,x29,x20,ror #23
add v31.2d,v25.2d,v25.2d
eor x20,x28,x24,ror #60
sri v31.2d,v25.2d,#63
eor x24,x30,x15,ror #4
eor x15,x29,x4,ror #21
eor v28.16b,v28.16b,v31.16b
eor x4,x29,x25,ror #8
add v31.2d,v27.2d,v27.2d
eor x25,x26,x22,ror #23
eor x22,x28,x8,ror #36
sri v31.2d,v27.2d,#63
eor x8,x26,x16,ror #47
eor v25.16b,v25.16b,v31.16b
eor x16,x30,x5,ror #5
add v31.2d,v29.2d,v29.2d
eor x5,x28,x3,ror #60
eor x3,x28,x19,ror #39
sri v31.2d,v29.2d,#63
eor x19,x27,x17,ror #14
eor v27.16b,v27.16b,v31.16b
eor x17,x26,x11,ror #62
eor x11,x27,x7,ror #3
eor v31.16b,v8.16b,v27.16b
eor x7,x30,x10,ror #51
eor v16.16b,v16.16b,v25.16b
ldr x10,[sp,#0]
eor v5.16b,v5.16b,v30.16b
eor x10,x26,x10,ror #47
ldr x29,[sp,#8]
shl v8.2d,v16.2d,#45
bic x26,x2,x1,ror #1
eor v3.16b,v3.16b,v27.16b
bic x27,x3,x2,ror #36
bic x28,x4,x3,ror #56
sri v8.2d,v16.2d,#19
eor x2,x28,x2,ror #28
eor v18.16b,v18.16b,v27.16b
bic x28,x0,x4,ror #63
eor x3,x28,x3,ror #55
shl v16.2d,v5.2d,#36
bic x28,x1,x0,ror #36
eor v17.16b,v17.16b,v26.16b
eor x0,x0,x26,ror #27
sri v16.2d,v5.2d,#28
eor x1,x27,x1,ror #37
eor x4,x28,x4,ror #35
eor v11.16b,v11.16b,v25.16b
bic x26,x7,x6,ror #60
shl v5.2d,v3.2d,#28
bic x27,x8,x7,ror #34
bic x28,x9,x8,ror #18
eor v7.16b,v7.16b,v26.16b
eor x7,x28,x7,ror #52
sri v5.2d,v3.2d,#36
bic x28,x5,x9,ror #25
eor v10.16b,v10.16b,v30.16b
eor x8,x28,x8,ror #43
bic x28,x6,x5,ror #55
shl v3.2d,v18.2d,#21
eor x5,x26,x5,ror #51
eor v1.16b,v1.16b,v25.16b
eor x6,x27,x6,ror #30
eor x9,x28,x9,ror #16
sri v3.2d,v18.2d,#43
ldr x30,[x29,#16]
eor v6.16b,v6.16b,v25.16b
bic x26,x12,x11,ror #13
shl v18.2d,v17.2d,#15
bic x27,x13,x12,ror #46
bic x28,x14,x13,ror #23
eor v9.16b,v9.16b,v28.16b
eor x12,x28,x12,ror #5
sri v18.2d,v17.2d,#49
bic x28,x10,x14,ror #39
eor x13,x28,x13,ror #62
eor v22.16b,v22.16b,v26.16b
bic x28,x11,x10,ror #7
shl v17.2d,v11.2d,#10
eor x10,x26,x10,ror #20
eor v14.16b,v14.16b,v28.16b
eor x11,x27,x11,ror #59
eor x14,x28,x14,ror #46
sri v17.2d,v11.2d,#54
eor x0,x0,x30,ror #14
eor v20.16b,v20.16b,v30.16b
bic x26,x17,x16,ror #30
bic x27,x19,x17,ror #7
shl v11.2d,v7.2d,#6
bic x28,x20,x19,ror #35
eor v2.16b,v2.16b,v26.16b
eor x17,x28,x17,ror #42
sri v11.2d,v7.2d,#58
bic x28,x15,x20,ror #34
eor x19,x28,x19,ror #5
eor v12.16b,v12.16b,v26.16b
bic x28,x16,x15,ror #22
shl v7.2d,v10.2d,#3
eor x15,x26,x15,ror #52
eor x16,x27,x16,ror #37
eor v13.16b,v13.16b,v27.16b
eor x20,x28,x20,ror #56
sri v7.2d,v10.2d,#61
bic x26,x23,x22,ror #47
eor v19.16b,v19.16b,v28.16b
bic x27,x24,x23,ror #15
bic x28,x25,x24,ror #17
shl v10.2d,v1.2d,#1
eor x23,x28,x23,ror #32
eor v23.16b,v23.16b,v27.16b
bic x28,x21,x25,ror #62
eor x24,x28,x24,ror #15
sri v10.2d,v1.2d,#63
bic x28,x22,x21,ror #51
eor v15.16b,v15.16b,v30.16b
eor x21,x26,x21,ror #34
shl v1.2d,v6.2d,#44
eor x22,x27,x22,ror #62
eor x25,x28,x25,ror #49
eor v4.16b,v4.16b,v28.16b
str x1,[sp,#0]
sri v1.2d,v6.2d,#20
eor x26,x0,x15,ror #62
eor x27,x11,x1,ror #50
eor v24.16b,v24.16b,v28.16b
eor x28,x7,x23,ror #61
shl v6.2d,v9.2d,#20
eor x29,x24,x13,ror #63
eor x30,x14,x9,ror #57
eor v21.16b,v21.16b,v25.16b
eor x26,x26,x5,ror #61
sri v6.2d,v9.2d,#44
eor x27,x27,x16,ror #50
eor v0.16b,v0.16b,v30.16b
eor x28,x28,x2,ror #54
eor x29,x29,x3,ror #56
shl v9.2d,v22.2d,#61
eor x30,x30,x4,ror #28
sri v9.2d,v22.2d,#3
eor x26,x26,x10,ror #51
eor x27,x27,x6,ror #22
shl v22.2d,v14.2d,#39
eor x28,x28,x12,ror #37
bic v25.16b,v7.16b,v6.16b
eor x29,x29,x19,ror #42
sri v22.2d,v14.2d,#25
eor x30,x30,x20,ror #28
eor x26,x26,x21,ror #38
bic v26.16b,v8.16b,v7.16b
eor x27,x27,x22,ror #18
shl v14.2d,v20.2d,#18
eor x28,x28,x17,ror #11
eor x29,x29,x8,ror #40
bic v27.16b,v9.16b,v8.16b
eor x30,x30,x25,ror #21
sri v14.2d,v20.2d,#46
ror x26,x26,#50
bic v28.16b,v5.16b,v9.16b
ror x27,x27,#55
ror x28,x28,#59
shl v20.2d,v2.2d,#62
ror x29,x29,#58
bic v29.16b,v6.16b,v5.16b
ror x30,x30,#50
eor x1,x30,x27,ror #63
sri v20.2d,v2.2d,#2
eor x27,x27,x29,ror #63
eor v5.16b,v5.16b,v25.16b
eor x29,x29,x26,ror #63
shl v2.2d,v12.2d,#43
eor x26,x26,x28,ror #63
eor x28,x28,x30,ror #63
eor v6.16b,v6.16b,v26.16b
eor x0,x1,x0,ror #50
sri v2.2d,v12.2d,#21
mov x30,x1
eor x1,x26,x6,ror #13
eor v7.16b,v7.16b,v27.16b
eor x6,x29,x9,ror #43
shl v12.2d,v13.2d,#25
eor x9,x27,x23,ror #56
eor v8.16b,v8.16b,v28.16b
eor x23,x29,x14,ror #50
eor x14,x30,x21,ror #24
sri v12.2d,v13.2d,#39
eor x21,x27,x2,ror #49
eor v9.16b,v9.16b,v29.16b
eor x2,x27,x12,ror #32
eor x12,x28,x13,ror #57
shl v13.2d,v19.2d,#8
eor x13,x29,x20,ror #14
sri v13.2d,v19.2d,#56
eor x20,x28,x24,ror #58
shl v19.2d,v23.2d,#56
eor x24,x30,x15,ror #48
eor x15,x29,x4,ror #14
bic v25.16b,v12.16b,v11.16b
eor x4,x29,x25,ror #7
sri v19.2d,v23.2d,#8
eor x25,x26,x22,ror #9
eor x22,x28,x8,ror #34
bic v26.16b,v13.16b,v12.16b
eor x8,x26,x16,ror #41
shl v23.2d,v15.2d,#41
eor x16,x30,x5,ror #47
bic v27.16b,v14.16b,v13.16b
eor x5,x28,x3,ror #50
eor x3,x28,x19,ror #36
sri v23.2d,v15.2d,#23
eor x19,x27,x17,ror #6
bic v28.16b,v10.16b,v14.16b
eor x17,x26,x11,ror #55
eor x11,x27,x7,ror #59
shl v15.2d,v4.2d,#27
eor x7,x30,x10,ror #37
bic v29.16b,v11.16b,v10.16b
ldr x10,[sp,#0]
sri v15.2d,v4.2d,#37
eor x10,x26,x10,ror #41
ldr x29,[sp,#8]
eor v10.16b,v10.16b,v25.16b
bic x26,x2,x1,ror #63
shl v4.2d,v24.2d,#14
bic x27,x3,x2,ror #42
bic x28,x4,x3,ror #57
eor v11.16b,v11.16b,v26.16b
eor x2,x28,x2,ror #35
sri v4.2d,v24.2d,#50
bic x28,x0,x4,ror #50
eor x3,x28,x3,ror #43
eor v12.16b,v12.16b,v27.16b
bic x28,x1,x0,ror #44
shl v24.2d,v21.2d,#2
eor x0,x0,x26,ror #21
eor v13.16b,v13.16b,v28.16b
eor x1,x27,x1,ror #41
eor x4,x28,x4,ror #30
sri v24.2d,v21.2d,#62
bic x26,x7,x6,ror #47
eor v14.16b,v14.16b,v29.16b
bic x27,x8,x7,ror #42
bic x28,x9,x8,ror #16
shl v21.2d,v31.2d,#55
eor x7,x28,x7,ror #58
bic v25.16b,v17.16b,v16.16b
bic x28,x5,x9,ror #31
sri v21.2d,v31.2d,#9
eor x8,x28,x8,ror #47
bic x28,x6,x5,ror #56
bic v26.16b,v18.16b,v17.16b
eor x5,x26,x5,ror #39
bic v27.16b,v19.16b,v18.16b
eor x6,x27,x6,ror #25
eor x9,x28,x9,ror #23
bic v28.16b,v15.16b,v19.16b
ldr x30,[x29,#24]
bic v29.16b,v16.16b,v15.16b
bic x26,x12,x11,ror #19
eor v15.16b,v15.16b,v25.16b
bic x27,x13,x12,ror #47
bic x28,x14,x13,ror #10
eor v16.16b,v16.16b,v26.16b
eor x12,x28,x12,ror #57
eor v17.16b,v17.16b,v27.16b
bic x28,x10,x14,ror #47
eor x13,x28,x13,ror #57
eor v18.16b,v18.16b,v28.16b
bic x28,x11,x10,ror #5
eor v19.16b,v19.16b,v29.16b
eor x10,x26,x10,ror #24
bic v25.16b,v2.16b,v1.16b
eor x11,x27,x11,ror #2
eor x14,x28,x14,ror #52
bic v26.16b,v3.16b,v2.16b
eor x0,x0,x30
bic v27.16b,v4.16b,v3.16b
bic x26,x17,x16,ror #38
bic x27,x19,x17,ror #5
bic v28.16b,v0.16b,v4.16b
bic x28,x20,x19,ror #41
bic v29.16b,v1.16b,v0.16b
eor x17,x28,x17,ror #46
eor v0.16b,v0.16b,v25.16b
bic x28,x15,x20,ror #35
eor x19,x28,x19,ror #12
eor v1.16b,v1.16b,v26.16b
bic x28,x16,x15,ror #9
eor v2.16b,v2.16b,v27.16b
eor x15,x26,x15,ror #47
ldr q30,[x29,#48]
eor v3.16b,v3.16b,v28.16b
eor x16,x27,x16,ror #43
eor v4.16b,v4.16b,v29.16b
eor x20,x28,x20,ror #44
bic v25.16b,v22.16b,v21.16b
bic x26,x23,x22,ror #48
bic x27,x24,x23,ror #2
bic v26.16b,v23.16b,v22.16b
ldr x30,[x29,#64]
bic v27.16b,v24.16b,v23.16b
add x29,x29,#80
str x29,[sp,#8]
bic v28.16b,v20.16b,v24.16b
bic x28,x25,x24,ror #25
bic v29.16b,v21.16b,v20.16b
eor x23,x28,x23,ror #27
eor v20.16b,v20.16b,v25.16b
bic x28,x21,x25,ror #60
eor x24,x28,x24,ror #21
eor v21.16b,v21.16b,v26.16b
bic x28,x22,x21,ror #57
eor v22.16b,v22.16b,v27.16b
eor x21,x26,x21,ror #41
eor x22,x27,x22,ror #50
eor v23.16b,v23.16b,v28.16b
eor x25,x28,x25,ror #53
eor v24.16b,v24.16b,v29.16b
cmp x30,#1
eor v0.16b,v0.16b,v30.16b
2:
str x1,[sp,#0]
eor v25.16b,v0.16b,v5.16b
eor x26,x0,x5,ror #61
eor v26.16b,v1.16b,v6.16b
eor x27,x11,x16,ror #57
eor v27.16b,v2.16b,v7.16b
eor x28,x23,x2,ror #52
eor x29,x3,x13,ror #63
eor v28.16b,v3.16b,v8.16b
eor x30,x14,x9,ror #50
eor v29.16b,v4.16b,v9.16b
eor x26,x26,x15,ror #54
eor v25.16b,v25.16b,v10.16b
eor x27,x27,x1,ror #51
eor x28,x28,x12,ror #48
eor v26.16b,v26.16b,v11.16b
eor x29,x29,x19,ror #37
eor v27.16b,v27.16b,v12.16b
eor x30,x30,x20,ror #34
eor v28.16b,v28.16b,v13.16b
eor x26,x26,x10,ror #39
eor x27,x27,x22,ror #31
eor v29.16b,v29.16b,v14.16b
eor x28,x28,x17,ror #10
eor v25.16b,v25.16b,v15.16b
eor x29,x29,x8,ror #36
eor v26.16b,v26.16b,v16.16b
eor x30,x30,x4,ror #26
eor x26,x26,x21,ror #25
eor v27.16b,v27.16b,v17.16b
eor x27,x27,x6,ror #27
eor v28.16b,v28.16b,v18.16b
eor x28,x28,x7,ror #5
eor v29.16b,v29.16b,v19.16b
eor x29,x29,x24,ror #2
eor x30,x30,x25,ror #15
eor v25.16b,v25.16b,v20.16b
eor x1,x30,x27,ror #61
eor v26.16b,v26.16b,v21.16b
eor x27,x27,x29,ror #7
eor v27.16b,v27.16b,v22.16b
eor x29,x29,x26,ror #63
eor x26,x26,x28,ror #61
eor v28.16b,v28.16b,v23.16b
eor x28,x28,x30,ror #59
eor v29.16b,v29.16b,v24.16b
eor x0,x1,x0,ror #6
add v30.2d,v26.2d,v26.2d
mov x30,x1
eor x1,x26,x6,ror #19
sri v30.2d,v26.2d,#63
eor x6,x29,x9,ror #44
eor v30.16b,v29.16b,v30.16b
eor x9,x27,x23,ror #6
eor x23,x29,x14,ror #58
add v31.2d,v28.2d,v28.2d
eor x14,x30,x21,ror #31
sri v31.2d,v28.2d,#63
eor x21,x27,x2,ror #58
eor v26.16b,v26.16b,v31.16b
eor x2,x27,x12,ror #54
eor x12,x28,x13,ror #1
add v31.2d,v25.2d,v25.2d
eor x13,x29,x20,ror #28
sri v31.2d,v25.2d,#63
eor x20,x28,x24,ror #4
eor v28.16b,v28.16b,v31.16b
eor x24,x30,x15,ror #60
eor x15,x29,x4,ror #20
add v31.2d,v27.2d,v27.2d
eor x4,x29,x25,ror #9
sri v31.2d,v27.2d,#63
eor x25,x26,x22,ror #23
eor v25.16b,v25.16b,v31.16b
eor x22,x28,x8,ror #38
eor x8,x26,x16,ror #49
add v31.2d,v29.2d,v29.2d
eor x16,x30,x5,ror #3
sri v31.2d,v29.2d,#63
eor x5,x28,x3,ror #2
eor v27.16b,v27.16b,v31.16b
eor x3,x28,x19,ror #39
eor x19,x27,x17,ror #16
eor v31.16b,v8.16b,v27.16b
eor x17,x26,x11,ror #56
eor v16.16b,v16.16b,v25.16b
eor x11,x27,x7,ror #11
eor v5.16b,v5.16b,v30.16b
eor x7,x30,x10,ror #45
ldr x10,[sp,#0]
shl v8.2d,v16.2d,#45
eor x10,x26,x10,ror #43
eor v3.16b,v3.16b,v27.16b
ldr x29,[sp,#8]
sri v8.2d,v16.2d,#19
bic x26,x2,x1,ror #7
bic x27,x3,x2,ror #36
eor v18.16b,v18.16b,v27.16b
bic x28,x4,x3,ror #55
shl v16.2d,v5.2d,#36
eor x2,x28,x2,ror #27
eor v17.16b,v17.16b,v26.16b
bic x28,x0,x4,ror #56
eor x3,x28,x3,ror #47
sri v16.2d,v5.2d,#28
bic x28,x1,x0,ror #38
eor v11.16b,v11.16b,v25.16b
eor x0,x0,x26,ror #19
eor x1,x27,x1,ror #43
shl v5.2d,v3.2d,#28
eor x4,x28,x4,ror #30
eor v7.16b,v7.16b,v26.16b
bic x26,x7,x6,ror #53
sri v5.2d,v3.2d,#36
bic x27,x8,x7,ror #36
bic x28,x9,x8,ror #24
eor v10.16b,v10.16b,v30.16b
eor x7,x28,x7,ror #60
shl v3.2d,v18.2d,#21
bic x28,x5,x9,ror #25
eor v1.16b,v1.16b,v25.16b
eor x8,x28,x8,ror #49
bic x28,x6,x5,ror #54
sri v3.2d,v18.2d,#43
eor x5,x26,x5,ror #43
eor v6.16b,v6.16b,v25.16b
eor x6,x27,x6,ror #25
shl v18.2d,v17.2d,#15
eor x9,x28,x9,ror #15
ldr x30,[x29,#0]
eor v9.16b,v9.16b,v28.16b
bic x26,x12,x11,ror #13
sri v18.2d,v17.2d,#49
bic x27,x13,x12,ror #45
eor v22.16b,v22.16b,v26.16b
bic x28,x14,x13,ror #16
eor x12,x28,x12,ror #61
shl v17.2d,v11.2d,#10
bic x28,x10,x14,ror #41
eor v14.16b,v14.16b,v28.16b
eor x13,x28,x13,ror #57
sri v17.2d,v11.2d,#54
bic x28,x11,x10,ror #13
eor x10,x26,x10,ror #26
eor v20.16b,v20.16b,v30.16b
eor x11,x27,x11,ror #58
shl v11.2d,v7.2d,#6
eor x14,x28,x14,ror #54
eor v2.16b,v2.16b,v26.16b
eor x0,x0,x30,ror #6
bic x26,x17,x16,ror #32
sri v11.2d,v7.2d,#58
bic x27,x19,x17,ror #13
eor v12.16b,v12.16b,v26.16b
bic x28,x20,x19,ror #35
shl v7.2d,v10.2d,#3
eor x17,x28,x17,ror #48
bic x28,x15,x20,ror #33
eor v13.16b,v13.16b,v27.16b
eor x19,x28,x19,ror #4
sri v7.2d,v10.2d,#61
bic x28,x16,x15,ror #15
eor x15,x26,x15,ror #47
eor v19.16b,v19.16b,v28.16b
eor x16,x27,x16,ror #45
shl v10.2d,v1.2d,#1
eor x20,x28,x20,ror #48
eor v23.16b,v23.16b,v27.16b
bic x26,x23,x22,ror #46
bic x27,x24,x23,ror #8
sri v10.2d,v1.2d,#63
bic x28,x25,x24,ror #19
eor v15.16b,v15.16b,v30.16b
eor x23,x28,x23,ror #27
shl v1.2d,v6.2d,#44
bic x28,x21,x25,ror #4
eor x24,x28,x24,ror #23
eor v4.16b,v4.16b,v28.16b
bic x28,x22,x21,ror #51
sri v1.2d,v6.2d,#20
eor x21,x26,x21,ror #33
eor v24.16b,v24.16b,v28.16b
eor x22,x27,x22,ror #54
eor x25,x28,x25,ror #55
shl v6.2d,v9.2d,#20
str x1,[sp,#0]
eor v21.16b,v21.16b,v25.16b
eor x26,x0,x5,ror #61
sri v6.2d,v9.2d,#44
eor x27,x11,x1,ror #49
eor x28,x23,x7,ror #61
eor v0.16b,v0.16b,v30.16b
eor x29,x13,x3,ror #59
shl v9.2d,v22.2d,#61
eor x30,x14,x9,ror #58
sri v9.2d,v22.2d,#3
eor x26,x26,x15,ror #60
eor x27,x27,x16,ror #49
shl v22.2d,v14.2d,#39
eor x28,x28,x2,ror #52
bic v25.16b,v7.16b,v6.16b
eor x29,x29,x24,ror #59
sri v22.2d,v14.2d,#25
eor x30,x30,x20,ror #36
eor x26,x26,x10,ror #43
bic v26.16b,v8.16b,v7.16b
eor x27,x27,x6,ror #27
shl v14.2d,v20.2d,#18
eor x28,x28,x12,ror #42
bic v27.16b,v9.16b,v8.16b
eor x29,x29,x19,ror #38
eor x30,x30,x4,ror #34
sri v14.2d,v20.2d,#46
eor x26,x26,x21,ror #31
bic v28.16b,v5.16b,v9.16b
eor x27,x27,x22,ror #25
eor x28,x28,x17,ror #8
shl v20.2d,v2.2d,#62
eor x29,x29,x8,ror #35
bic v29.16b,v6.16b,v5.16b
eor x30,x30,x25,ror #21
sri v20.2d,v2.2d,#2
eor x1,x30,x27,ror #5
eor x27,x27,x29,ror #6
eor v5.16b,v5.16b,v25.16b
eor x29,x29,x26,ror #58
shl v2.2d,v12.2d,#43
eor x26,x26,x28,ror #3
eor v6.16b,v6.16b,v26.16b
eor x28,x28,x30,ror #51
eor x0,x1,x0,ror #8
sri v2.2d,v12.2d,#21
mov x30,x1
eor v7.16b,v7.16b,v27.16b
eor x1,x26,x6,ror #25
shl v12.2d,v13.2d,#25
eor x6,x29,x9,ror #45
eor x9,x27,x23,ror #6
eor v8.16b,v8.16b,v28.16b
eor x23,x29,x14,ror #51
sri v12.2d,v13.2d,#39
eor x14,x30,x21,ror #39
eor v9.16b,v9.16b,v29.16b
eor x21,x27,x2,ror #58
eor x2,x27,x12,ror #48
shl v13.2d,v19.2d,#8
eor x12,x28,x13,ror #1
sri v13.2d,v19.2d,#56
eor x13,x29,x20,ror #23
shl v19.2d,v23.2d,#56
eor x20,x28,x24,ror #60
eor x24,x30,x15,ror #4
bic v25.16b,v12.16b,v11.16b
eor x15,x29,x4,ror #21
sri v19.2d,v23.2d,#8
eor x4,x29,x25,ror #8
bic v26.16b,v13.16b,v12.16b
eor x25,x26,x22,ror #23
eor x22,x28,x8,ror #36
shl v23.2d,v15.2d,#41
eor x8,x26,x16,ror #47
bic v27.16b,v14.16b,v13.16b
eor x16,x30,x5,ror #5
sri v23.2d,v15.2d,#23
eor x5,x28,x3,ror #60
eor x3,x28,x19,ror #39
bic v28.16b,v10.16b,v14.16b
eor x19,x27,x17,ror #14
shl v15.2d,v4.2d,#27
eor x17,x26,x11,ror #62
eor x11,x27,x7,ror #3
bic v29.16b,v11.16b,v10.16b
eor x7,x30,x10,ror #51
sri v15.2d,v4.2d,#37
ldr x10,[sp,#0]
eor v10.16b,v10.16b,v25.16b
eor x10,x26,x10,ror #47
ldr x29,[sp,#8]
shl v4.2d,v24.2d,#14
bic x26,x2,x1,ror #1
eor v11.16b,v11.16b,v26.16b
bic x27,x3,x2,ror #36
sri v4.2d,v24.2d,#50
bic x28,x4,x3,ror #56
eor x2,x28,x2,ror #28
eor v12.16b,v12.16b,v27.16b
bic x28,x0,x4,ror #63
shl v24.2d,v21.2d,#2
eor x3,x28,x3,ror #55
eor v13.16b,v13.16b,v28.16b
bic x28,x1,x0,ror #36
eor x0,x0,x26,ror #27
sri v24.2d,v21.2d,#62
eor x1,x27,x1,ror #37
eor v14.16b,v14.16b,v29.16b
eor x4,x28,x4,ror #35
shl v21.2d,v31.2d,#55
bic x26,x7,x6,ror #60
bic x27,x8,x7,ror #34
bic v25.16b,v17.16b,v16.16b
bic x28,x9,x8,ror #18
sri v21.2d,v31.2d,#9
eor x7,x28,x7,ror #52
bic v26.16b,v18.16b,v17.16b
bic x28,x5,x9,ror #25
eor x8,x28,x8,ror #43
bic v27.16b,v19.16b,v18.16b
bic x28,x6,x5,ror #55
bic v28.16b,v15.16b,v19.16b
eor x5,x26,x5,ror #51
bic v29.16b,v16.16b,v15.16b
eor x6,x27,x6,ror #30
eor x9,x28,x9,ror #16
eor v15.16b,v15.16b,v25.16b
ldr x30,[x29,#8]
eor v16.16b,v16.16b,v26.16b
bic x26,x12,x11,ror #13
eor v17.16b,v17.16b,v27.16b
bic x27,x13,x12,ror #46
bic x28,x14,x13,ror #23
eor v18.16b,v18.16b,v28.16b
eor x12,x28,x12,ror #5
eor v19.16b,v19.16b,v29.16b
bic x28,x10,x14,ror #39
eor x13,x28,x13,ror #62
bic v25.16b,v2.16b,v1.16b
bic x28,x11,x10,ror #7
bic v26.16b,v3.16b,v2.16b
eor x10,x26,x10,ror #20
bic v27.16b,v4.16b,v3.16b
eor x11,x27,x11,ror #59
eor x14,x28,x14,ror #46
bic v28.16b,v0.16b,v4.16b
eor x0,x0,x30,ror #14
bic v29.16b,v1.16b,v0.16b
bic x26,x17,x16,ror #30
eor v0.16b,v0.16b,v25.16b
bic x27,x19,x17,ror #7
bic x28,x20,x19,ror #35
eor v1.16b,v1.16b,v26.16b
eor x17,x28,x17,ror #42
eor v2.16b,v2.16b,v27.16b
bic x28,x15,x20,ror #34
eor v3.16b,v3.16b,v28.16b
eor x19,x28,x19,ror #5
bic x28,x16,x15,ror #22
eor v4.16b,v4.16b,v29.16b
eor x15,x26,x15,ror #52
bic v25.16b,v22.16b,v21.16b
ldr q30,[x29,#32]
bic v26.16b,v23.16b,v22.16b
eor x16,x27,x16,ror #37
eor x20,x28,x20,ror #56
bic v27.16b,v24.16b,v23.16b
bic x26,x23,x22,ror #47
bic v28.16b,v20.16b,v24.16b
bic x27,x24,x23,ror #15
bic v29.16b,v21.16b,v20.16b
bic x28,x25,x24,ror #17
eor x23,x28,x23,ror #32
eor v20.16b,v20.16b,v25.16b
bic x28,x21,x25,ror #62
eor v21.16b,v21.16b,v26.16b
eor x24,x28,x24,ror #15
eor v22.16b,v22.16b,v27.16b
bic x28,x22,x21,ror #51
eor x21,x26,x21,ror #34
eor v23.16b,v23.16b,v28.16b
eor x22,x27,x22,ror #62
eor v24.16b,v24.16b,v29.16b
eor x25,x28,x25,ror #49
eor v0.16b,v0.16b,v30.16b
str x1,[sp,#0]
eor v25.16b,v0.16b,v5.16b
eor x26,x0,x15,ror #62
eor v26.16b,v1.16b,v6.16b
eor x27,x11,x1,ror #50
eor v27.16b,v2.16b,v7.16b
eor x28,x7,x23,ror #61
eor x29,x24,x13,ror #63
eor v28.16b,v3.16b,v8.16b
eor x30,x14,x9,ror #57
eor v29.16b,v4.16b,v9.16b
eor x26,x26,x5,ror #61
eor x27,x27,x16,ror #50
eor v25.16b,v25.16b,v10.16b
eor x28,x28,x2,ror #54
eor v26.16b,v26.16b,v11.16b
eor x29,x29,x3,ror #56
eor v27.16b,v27.16b,v12.16b
eor x30,x30,x4,ror #28
eor x26,x26,x10,ror #51
eor v28.16b,v28.16b,v13.16b
eor x27,x27,x6,ror #22
eor v29.16b,v29.16b,v14.16b
eor x28,x28,x12,ror #37
eor x29,x29,x19,ror #42
eor v25.16b,v25.16b,v15.16b
eor x30,x30,x20,ror #28
eor v26.16b,v26.16b,v16.16b
eor x26,x26,x21,ror #38
eor v27.16b,v27.16b,v17.16b
eor x27,x27,x22,ror #18
eor x28,x28,x17,ror #11
eor v28.16b,v28.16b,v18.16b
eor x29,x29,x8,ror #40
eor v29.16b,v29.16b,v19.16b
eor x30,x30,x25,ror #21
eor x1,x30,x27,ror #4
eor v25.16b,v25.16b,v20.16b
eor x27,x27,x29,ror #2
eor v26.16b,v26.16b,v21.16b
eor x29,x29,x26,ror #55
eor v27.16b,v27.16b,v22.16b
eor x26,x26,x28,ror #8
eor x28,x28,x30,ror #54
eor v28.16b,v28.16b,v23.16b
eor x0,x1,x0
eor v29.16b,v29.16b,v24.16b
mov x30,x1
eor x1,x26,x6,ror #27
add v30.2d,v26.2d,v26.2d
eor x6,x29,x9,ror #49
sri v30.2d,v26.2d,#63
eor x9,x27,x23,ror #1
eor v30.16b,v29.16b,v30.16b
eor x23,x29,x14,ror #56
eor x14,x30,x21,ror #38
add v31.2d,v28.2d,v28.2d
eor x21,x27,x2,ror #58
sri v31.2d,v28.2d,#63
eor x2,x27,x12,ror #41
eor x12,x28,x13,ror #62
eor v26.16b,v26.16b,v31.16b
eor x13,x29,x20,ror #20
add v31.2d,v25.2d,v25.2d
eor x20,x28,x24,ror #63
sri v31.2d,v25.2d,#63
eor x24,x30,x15,ror #62
eor x15,x29,x4,ror #20
eor v28.16b,v28.16b,v31.16b
eor x4,x29,x25,ror #13
add v31.2d,v27.2d,v27.2d
eor x25,x26,x22,ror #23
eor x22,x28,x8,ror #39
sri v31.2d,v27.2d,#63
eor x8,x26,x16,ror #55
eor v25.16b,v25.16b,v31.16b
eor x16,x30,x5,ror #61
add v31.2d,v29.2d,v29.2d
eor x5,x28,x3,ror #55
eor x3,x28,x19,ror #41
sri v31.2d,v29.2d,#63
eor x19,x27,x17,ror #15
eor v27.16b,v27.16b,v31.16b
eor x17,x26,x11,ror #5
eor x11,x27,x7,ror #4
eor v31.16b,v8.16b,v27.16b
eor x7,x30,x10,ror #51
eor v16.16b,v16.16b,v25.16b
ldr x10,[sp,#0]
eor v5.16b,v5.16b,v30.16b
eor x10,x26,x10,ror #55
ldr x29,[sp,#8]
shl v8.2d,v16.2d,#45
bic x26,x2,x1,ror #58
eor v3.16b,v3.16b,v27.16b
bic x27,x3,x2,ror #38
bic x28,x4,x3,ror #58
sri v8.2d,v16.2d,#19
eor x2,x28,x2,ror #32
eor v18.16b,v18.16b,v27.16b
bic x28,x0,x4,ror #58
eor x3,x28,x3,ror #52
shl v16.2d,v5.2d,#36
bic x28,x1,x0,ror #44
eor v17.16b,v17.16b,v26.16b
eor x0,x0,x26,ror #26
sri v16.2d,v5.2d,#28
eor x1,x27,x1,ror #32
eor x4,x28,x4,ror #38
eor v11.16b,v11.16b,v25.16b
bic x26,x7,x6,ror #55
shl v5.2d,v3.2d,#28
bic x27,x8,x7,ror #42
bic x28,x9,x8,ror #11
eor v7.16b,v7.16b,v26.16b
eor x7,x28,x7,ror #53
sri v5.2d,v3.2d,#36
bic x28,x5,x9,ror #27
eor v10.16b,v10.16b,v30.16b
eor x8,x28,x8,ror #38
bic x28,x6,x5,ror #57
shl v3.2d,v18.2d,#21
eor x5,x26,x5,ror #48
eor v1.16b,v1.16b,v25.16b
eor x6,x27,x6,ror #33
eor x9,x28,x9,ror #20
sri v3.2d,v18.2d,#43
ldr x30,[x29,#16]
eor v6.16b,v6.16b,v25.16b
bic x26,x12,x11,ror #15
shl v18.2d,v17.2d,#15
bic x27,x13,x12,ror #48
bic x28,x14,x13,ror #18
eor v9.16b,v9.16b,v28.16b
eor x12,x28,x12,ror #2
sri v18.2d,v17.2d,#49
bic x28,x10,x14,ror #47
eor x13,x28,x13,ror #1
eor v22.16b,v22.16b,v26.16b
bic x28,x11,x10
shl v17.2d,v11.2d,#10
eor x10,x26,x10,ror #15
eor v14.16b,v14.16b,v28.16b
eor x11,x27,x11,ror #63
eor x14,x28,x14,ror #47
sri v17.2d,v11.2d,#54
eor x0,x0,x30,ror #14
eor v20.16b,v20.16b,v30.16b
bic x26,x17,x16,ror #38
bic x27,x19,x17
shl v11.2d,v7.2d,#6
bic x28,x20,x19,ror #37
eor v2.16b,v2.16b,v26.16b
eor x17,x28,x17,ror #37
sri v11.2d,v7.2d,#58
bic x28,x15,x20,ror #36
eor x19,x28,x19,ror #9
eor v12.16b,v12.16b,v26.16b
bic x28,x16,x15,ror #17
shl v7.2d,v10.2d,#3
eor x15,x26,x15,ror #55
eor x16,x27,x16,ror #38
eor v13.16b,v13.16b,v27.16b
eor x20,x28,x20,ror #53
sri v7.2d,v10.2d,#61
bic x26,x23,x22,ror #49
eor v19.16b,v19.16b,v28.16b
bic x27,x24,x23,ror #10
bic x28,x25,x24,ror #25
shl v10.2d,v1.2d,#1
eor x23,x28,x23,ror #35
eor v23.16b,v23.16b,v27.16b
bic x28,x21,x25,ror #55
eor x24,x28,x24,ror #16
sri v10.2d,v1.2d,#63
bic x28,x22,x21,ror #53
eor v15.16b,v15.16b,v30.16b
eor x21,x26,x21,ror #38
shl v1.2d,v6.2d,#44
eor x22,x27,x22,ror #59
eor x25,x28,x25,ror #44
eor v4.16b,v4.16b,v28.16b
str x1,[sp,#0]
sri v1.2d,v6.2d,#20
eor x26,x0,x5,ror #61
eor x27,x11,x16,ror #54
eor v24.16b,v24.16b,v28.16b
eor x28,x7,x23,ror #54
shl v6.2d,v9.2d,#20
eor x29,x24,x3,ror #57
eor x30,x14,x9,ror #53
eor v21.16b,v21.16b,v25.16b
eor x26,x26,x15,ror #54
sri v6.2d,v9.2d,#44
eor x27,x27,x1,ror #52
eor v0.16b,v0.16b,v30.16b
eor x28,x28,x2,ror #50
eor x29,x29,x13,ror #56
shl v9.2d,v22.2d,#61
eor x30,x30,x20,ror #29
sri v9.2d,v22.2d,#3
eor x26,x26,x10,ror #48
eor x27,x27,x22,ror #23
shl v22.2d,v14.2d,#39
eor x28,x28,x12,ror #38
bic v25.16b,v7.16b,v6.16b
eor x29,x29,x8,ror #38
sri v22.2d,v14.2d,#25
eor x30,x30,x4,ror #21
eor x26,x26,x21,ror #33
bic v26.16b,v8.16b,v7.16b
eor x27,x27,x6,ror #19
shl v14.2d,v20.2d,#18
eor x28,x28,x17,ror #9
eor x29,x29,x19,ror #38
bic v27.16b,v9.16b,v8.16b
eor x30,x30,x25,ror #19
sri v14.2d,v20.2d,#46
ror x26,x26,#50
bic v28.16b,v5.16b,v9.16b
ror x27,x27,#50
ror x28,x28,#58
shl v20.2d,v2.2d,#62
ror x29,x29,#57
bic v29.16b,v6.16b,v5.16b
ror x30,x30,#49
eor x1,x30,x27,ror #63
sri v20.2d,v2.2d,#2
eor x27,x27,x29,ror #63
eor v5.16b,v5.16b,v25.16b
eor x29,x29,x26,ror #63
shl v2.2d,v12.2d,#43
eor x26,x26,x28,ror #63
eor x28,x28,x30,ror #63
eor v6.16b,v6.16b,v26.16b
eor x0,x1,x0,ror #50
sri v2.2d,v12.2d,#21
mov x30,x1
eor x1,x26,x6,ror #5
eor v7.16b,v7.16b,v27.16b
eor x6,x29,x9,ror #38
shl v12.2d,v13.2d,#25
eor x9,x27,x23,ror #48
eor v8.16b,v8.16b,v28.16b
eor x23,x29,x14,ror #49
eor x14,x30,x21,ror #19
sri v12.2d,v13.2d,#39
eor x21,x27,x2,ror #44
eor v9.16b,v9.16b,v29.16b
eor x2,x27,x12,ror #32
eor x12,x28,x13,ror #49
shl v13.2d,v19.2d,#8
eor x13,x29,x20,ror #14
sri v13.2d,v19.2d,#56
eor x20,x28,x24,ror #57
shl v19.2d,v23.2d,#56
eor x24,x30,x15,ror #40
eor x15,x29,x4,ror #6
bic v25.16b,v12.16b,v11.16b
eor x4,x29,x25,ror #4
sri v19.2d,v23.2d,#8
eor x25,x26,x22,ror #9
eor x22,x28,x8,ror #31
bic v26.16b,v13.16b,v12.16b
eor x8,x26,x16,ror #40
shl v23.2d,v15.2d,#41
eor x16,x30,x5,ror #47
bic v27.16b,v14.16b,v13.16b
eor x5,x28,x3,ror #50
eor x3,x28,x19,ror #31
sri v23.2d,v15.2d,#23
eor x19,x27,x17,ror #3
bic v28.16b,v10.16b,v14.16b
eor x17,x26,x11,ror #50
eor x11,x27,x7,ror #58
shl v15.2d,v4.2d,#27
eor x7,x30,x10,ror #34
bic v29.16b,v11.16b,v10.16b
ldr x10,[sp,#0]
sri v15.2d,v4.2d,#37
eor x10,x26,x10,ror #38
ldr x29,[sp,#8]
eor v10.16b,v10.16b,v25.16b
bic x26,x2,x1,ror #63
shl v4.2d,v24.2d,#14
bic x27,x3,x2,ror #42
bic x28,x4,x3,ror #57
eor v11.16b,v11.16b,v26.16b
eor x2,x28,x2,ror #35
sri v4.2d,v24.2d,#50
bic x28,x0,x4,ror #50
eor x3,x28,x3,ror #43
eor v12.16b,v12.16b,v27.16b
bic x28,x1,x0,ror #44
shl v24.2d,v21.2d,#2
eor x0,x0,x26,ror #21
eor v13.16b,v13.16b,v28.16b
eor x1,x27,x1,ror #41
eor x4,x28,x4,ror #30
sri v24.2d,v21.2d,#62
bic x26,x7,x6,ror #47
eor v14.16b,v14.16b,v29.16b
bic x27,x8,x7,ror #42
bic x28,x9,x8,ror #16
shl v21.2d,v31.2d,#55
eor x7,x28,x7,ror #58
bic v25.16b,v17.16b,v16.16b
bic x28,x5,x9,ror #31
sri v21.2d,v31.2d,#9
eor x8,x28,x8,ror #47
bic x28,x6,x5,ror #56
bic v26.16b,v18.16b,v17.16b
eor x5,x26,x5,ror #39
bic v27.16b,v19.16b,v18.16b
eor x6,x27,x6,ror #25
eor x9,x28,x9,ror #23
bic v28.16b,v15.16b,v19.16b
ldr x30,[x29,#24]
bic v29.16b,v16.16b,v15.16b
bic x26,x12,x11,ror #19
eor v15.16b,v15.16b,v25.16b
bic x27,x13,x12,ror #47
bic x28,x14,x13,ror #10
eor v16.16b,v16.16b,v26.16b
eor x12,x28,x12,ror #57
eor v17.16b,v17.16b,v27.16b
bic x28,x10,x14,ror #47
eor x13,x28,x13,ror #57
eor v18.16b,v18.16b,v28.16b
bic x28,x11,x10,ror #5
eor v19.16b,v19.16b,v29.16b
eor x10,x26,x10,ror #24
bic v25.16b,v2.16b,v1.16b
eor x11,x27,x11,ror #2
eor x14,x28,x14,ror #52
bic v26.16b,v3.16b,v2.16b
eor x0,x0,x30
bic v27.16b,v4.16b,v3.16b
bic x26,x17,x16,ror #38
bic x27,x19,x17,ror #5
bic v28.16b,v0.16b,v4.16b
bic x28,x20,x19,ror #41
bic v29.16b,v1.16b,v0.16b
eor x17,x28,x17,ror #46
eor v0.16b,v0.16b,v25.16b
bic x28,x15,x20,ror #35
eor x19,x28,x19,ror #12
eor v1.16b,v1.16b,v26.16b
bic x28,x16,x15,ror #9
eor v2.16b,v2.16b,v27.16b
eor x15,x26,x15,ror #47
ldr q30,[x29,#48]
eor v3.16b,v3.16b,v28.16b
eor x16,x27,x16,ror #43
eor v4.16b,v4.16b,v29.16b
eor x20,x28,x20,ror #44
bic v25.16b,v22.16b,v21.16b
bic x26,x23,x22,ror #48
bic x27,x24,x23,ror #2
bic v26.16b,v23.16b,v22.16b
ldr x30,[x29,#64]
bic v27.16b,v24.16b,v23.16b
add x29,x29,#80
str x29,[sp,#8]
bic v28.16b,v20.16b,v24.16b
bic x28,x25,x24,ror #25
bic v29.16b,v21.16b,v20.16b
eor x23,x28,x23,ror #27
eor v20.16b,v20.16b,v25.16b
bic x28,x21,x25,ror #60
eor x24,x28,x24,ror #21
eor v21.16b,v21.16b,v26.16b
bic x28,x22,x21,ror #57
eor v22.16b,v22.16b,v27.16b
eor x21,x26,x21,ror #41
eor x22,x27,x22,ror #50
eor v23.16b,v23.16b,v28.16b
eor x25,x28,x25,ror #53
eor v24.16b,v24.16b,v29.16b
cmp x30,#1
eor v0.16b,v0.16b,v30.16b
b.lo 2b
ldp x26,x27,[sp,#24]
str x0,[x26,#16]
ror x1,x1,#43
str x1,[x26,#80]
ror x2,x2,#50
str x2,[x26,#144]
str x3,[x26,#208]
tbnz x27,#2,3f
ror x4,x4,#20
str x4,[x26,#272]
ror x5,x5,#61
str x5,[x26,#336]
ror x6,x6,#19
str x6,[x26,#400]
ror x7,x7,#3
str x7,[x26,#464]
ror x8,x8,#36
str x8,[x26,#528]
ror x9,x9,#44
str x9,[x26,#592]
ror x10,x10,#39
str x10,[x26,#656]
ror x11,x11,#56
str x11,[x26,#720]
ror x12,x12,#46
str x12,[x26,#784]
ror x13,x13,#63
str x13,[x26,#848]
ror x14,x14,#58
str x14,[x26,#912]
ror x15,x15,#54
str x15,[x26,#976]
ror x16,x16,#49
str x16,[x26,#1040]
ror x17,x17,#8
str x17,[x26,#1104]
ror x19,x19,#37
str x19,[x26,#1168]
ror x20,x20,#28
str x20,[x26,#1232]
ror x21,x21,#25
str x21,[x26,#1296]
ror x22,x22,#23
str x22,[x26,#1360]
ror x23,x23,#62
str x23,[x26,#1424]
ror x24,x24,#2
str x24,[x26,#1488]
ror x25,x25,#9
str x25,[x26,#1552]
3:
add x26,x26,#8
str x26,[sp,#24]
b.eq 1b
sub x26,x26,#16
str q0,[x26,#0]
str q1,[x26,#64]
str q2,[x26,#128]
str q3,[x26,#192]
tbnz x27,#2,4f
str q4,[x26,#256]
str q5,[x26,#320]
str q6,[x26,#384]
str q7,[x26,#448]
str q8,[x26,#512]
str q9,[x26,#576]
str q10,[x26,#640]
str q11,[x26,#704]
str q12,[x26,#768]
str q13,[x26,#832]
str q14,[x26,#896]
str q15,[x26,#960]
str q16,[x26,#1024]
str q17,[x26,#1088]
str q18,[x26,#1152]
str q19,[x26,#1216]
str q20,[x26,#1280]
str q21,[x26,#1344]
str q22,[x26,#1408]
str q23,[x26,#1472]
str q24,[x26,#1536]
4:
ldp x19,x20,[sp,#48]
ldp x21,x22,[sp,#64]
ldp x23,x24,[sp,#80]
ldp x25,x26,[sp,#96]
ldp x27,x28,[sp,#112]
ldp x29,x30,[sp,#128]
ldp d8,d9,[sp,#144]
ldp d10,d11,[sp,#160]
ldp d12,d13,[sp,#176]
ldp d14,d15,[sp,#192]
add sp,sp,#208
ret
.size keccak4,.-keccak4
.p2align 4
.Lkeccak4:
.quad 0x1
.quad 0x8082
.quad 0x800000000000808a
.quad 0x8000000080008000
.quad 0x1
.quad 0x1
.quad 0x8082
.quad 0x8082
.quad 0x0
.quad 0x0
.quad 0x808b
.quad 0x80000001
.quad 0x8000000080008081
.quad 0x8000000000008009
.quad 0x800000000000808a
.quad 0x800000000000808a
.quad 0x8000000080008000
.quad 0x8000000080008000
.quad 0x0
.quad 0x0
.quad 0x8a
.quad 0x88
.quad 0x80008009
.quad 0x8000000a
.quad 0x808b
.quad 0x808b
.quad 0x80000001
.quad 0x80000001
.quad 0x0
.quad 0x0
.quad 0x8000808b
.quad 0x800000000000008b
.quad 0x8000000000008089
.quad 0x8000000000008003
.quad 0x8000000080008081
.quad 0x8000000080008081
.quad 0x8000000000008009
.quad 0x8000000000008009
.quad 0x0
.quad 0x0
.quad 0x8000000000008002
.quad 0x8000000000000080
.quad 0x800a
.quad 0x800000008000000a
.quad 0x8a
.quad 0x8a
.quad 0x88
.quad 0x88
.quad 0x0
.quad 0x0
.quad 0x8000000080008081
.quad 0x8000000000008080
.quad 0x80000001
.quad 0x8000000080008008
.quad 0x80008009
.quad 0x80008009
.quad 0x8000000a
.quad 0x8000000a
.quad 0x1
.quad 0x0
.quad 0x1
.quad 0x8082
.quad 0x800000000000808a
.quad 0x8000000080008000
.quad 0x8000808b
.quad 0x8000808b
.quad 0x800000000000008b
.quad 0x800000000000008b
.quad 0x0
.quad 0x0
.quad 0x808b
.quad 0x80000001
.quad 0x8000000080008081
.quad 0x8000000000008009
.quad 0x8000000000008089
.quad 0x8000000000008089
.quad 0x8000000000008003
.quad 0x8000000000008003
.quad 0x0
.quad 0x0
.quad 0x8a
.quad 0x88
.quad 0x80008009
.quad 0x8000000a
.quad 0x8000000000008002
.quad 0x8000000000008002
.quad 0x8000000000000080
.quad 0x8000000000000080
.quad 0x0
.quad 0x0
.quad 0x8000808b
.quad 0x800000000000008b
.quad 0x8000000000008089
.quad 0x8000000000008003
.quad 0x800a
.quad 0x800a
.quad 0x800000008000000a
.quad 0x800000008000000a
.quad 0x0
.quad 0x0
.quad 0x8000000000008002
.quad 0x8000000000000080
.quad 0x800a
.quad 0x800000008000000a
.quad 0x8000000080008081
.quad 0x8000000080008081
.quad 0x8000000000008080
.quad 0x8000000000008080
.quad 0x0
.quad 0x0
.quad 0x8000000080008081
.quad 0x8000000000008080
.quad 0x80000001
.quad 0x8000000080008008
.quad 0x80000001
.quad 0x80000001
.quad 0x8000000080008008
.quad 0x8000000080008008
.quad 0x2
.quad 0x0
.p2align 6
.weak keccak4_12
.hidden keccak4_12
.type keccak4_12,%function
keccak4_12:
hint #34
sub sp,sp,#208
stp x19,x20,[sp,#48]
stp x21,x22,[sp,#64]
stp x23,x24,[sp,#80]
stp x25,x26,[sp,#96]
stp x27,x28,[sp,#112]
stp x29,x30,[sp,#128]
stp d8,d9,[sp,#144]
stp d10,d11,[sp,#160]
stp d12,d13,[sp,#176]
stp d14,d15,[sp,#192]
adr x3,.Lkeccak4_12
stp x3,x0,[sp,#8]
stp x1,x2,[sp,#24]
ldr q0,[x0,#0]
ldr q1,[x0,#64]
ldr q2,[x0,#128]
ldr q3,[x0,#192]
ldr q4,[x0,#256]
ldr q5,[x0,#320]
ldr q6,[x0,#384]
ldr q7,[x0,#448]
ldr q8,[x0,#512]
ldr q9,[x0,#576]
ldr q10,[x0,#640]
ldr q11,[x0,#704]
ldr q12,[x0,#768]
ldr q13,[x0,#832]
ldr q14,[x0,#896]
ldr q15,[x0,#960]
ldr q16,[x0,#1024]
ldr q17,[x0,#1088]
ldr q18,[x0,#1152]
ldr q19,[x0,#1216]
ldr q20,[x0,#1280]
ldr q21,[x0,#1344]
ldr q22,[x0,#1408]
ldr q23,[x0,#1472]
ldr q24,[x0,#1536]
1:
ldr x26,[sp,#16]
ldr x0,[x26,#16]
ldr x1,[x26,#80]
ldr x2,[x26,#144]
ldr x3,[x26,#208]
ldr x4,[x26,#272]
ldr x5,[x26,#336]
ldr x6,[x26,#400]
ldr x7,[x26,#464]
ldr x8,[x26,#528]
ldr x9,[x26,#592]
ldr x10,[x26,#656]
ldr x11,[x26,#720]
ldr x12,[x26,#784]
ldr x13,[x26,#848]
ldr x14,[x26,#912]
ldr x15,[x26,#976]
ldr x16,[x26,#1040]
ldr x17,[x26,#1104]
ldr x19,[x26,#1168]
ldr x20,[x26,#1232]
ldr x21,[x26,#1296]
ldr x22,[x26,#1360]
ldr x23,[x26,#1424]
ldr x24,[x26,#1488]
ldr x25,[x26,#1552]
add x26,x26,#8
str x26,[sp,#16]
str x1,[sp,#0]
eor v25.16b,v0.16b,v5.16b
eor x26,x0,x5
eor v26.16b,v1.16b,v6.16b
eor x27,x1,x6
eor v27.16b,v2.16b,v7.16b
eor x28,x2,x7
eor x29,x3,x8
eor v28.16b,v3.16b,v8.16b
eor x30,x4,x9
eor v29.16b,v4.16b,v9.16b
eor x26,x26,x10
eor v25.16b,v25.16b,v10.16b
eor x27,x27,x11
eor x28,x28,x12
eor v26.16b,v26.16b,v11.16b
eor x29,x29,x13
eor v27.16b,v27.16b,v12.16b
eor x30,x30,x14
eor v28.16b,v28.16b,v13.16b
eor x26,x26,x15
eor x27,x27,x16
eor v29.16b,v29.16b,v14.16b
eor x28,x28,x17
eor v25.16b,v25.16b,v15.16b
eor x29,x29,x19
eor v26.16b,v26.16b,v16.16b
eor x30,x30,x20
eor x26,x26,x21
eor v27.16b,v27.16b,v17.16b
eor x27,x27,x22
eor v28.16b,v28.16b,v18.16b
eor x28,x28,x23
eor v29.16b,v29.16b,v19.16b
eor x29,x29,x24
eor x30,x30,x25
eor v25.16b,v25.16b,v20.16b
eor x1,x30,x27,ror #63
eor v26.16b,v26.16b,v21.16b
eor x27,x27,x29,ror #63
eor v27.16b,v27.16b,v22.16b
eor x29,x29,x26,ror #63
eor x26,x26,x28,ror #63
eor v28.16b,v28.16b,v23.16b
eor x28,x28,x30,ror #63
eor v29.16b,v29.16b,v24.16b
eor x0,x1,x0
add v30.2d,v26.2d,v26.2d
mov x30,x1
eor x1,x26,x6
sri v30.2d,v26.2d,#63
eor x6,x29,x9
eor v30.16b,v29.16b,v30.16b
eor x9,x27,x23
eor x23,x29,x14
add v31.2d,v28.2d,v28.2d
eor x14,x30,x21
sri v31.2d,v28.2d,#63
eor x21,x27,x2
eor v26.16b,v26.16b,v31.16b
eor x2,x27,x12
eor x12,x28,x13
add v31.2d,v25.2d,v25.2d
eor x13,x29,x20
sri v31.2d,v25.2d,#63
eor x20,x28,x24
eor v28.16b,v28.16b,v31.16b
eor x24,x30,x15
eor x15,x29,x4
add v31.2d,v27.2d,v27.2d
eor x4,x29,x25
sri v31.2d,v27.2d,#63
eor x25,x26,x22
eor v25.16b,v25.16b,v31.16b
eor x22,x28,x8
eor x8,x26,x16
add v31.2d,v29.2d,v29.2d
eor x16,x30,x5
sri v31.2d,v29.2d,#63
eor x5,x28,x3
eor v27.16b,v27.16b,v31.16b
eor x3,x28,x19
eor x19,x27,x17
eor v31.16b,v8.16b,v27.16b
eor x17,x26,x11
eor v16.16b,v16.16b,v25.16b
eor x11,x27,x7
eor v5.16b,v5.16b,v30.16b
eor x7,x30,x10
ldr x10,[sp,#0]
shl v8.2d,v16.2d,#45
eor x10,x26,x10
eor v3.16b,v3.16b,v27.16b
ldr x29,[sp,#8]
sri v8.2d,v16.2d,#19
bic x26,x2,x1,ror #63
bic x27,x3,x2,ror #42
eor v18.16b,v18.16b,v27.16b
bic x28,x4,x3,ror #57
shl v16.2d,v5.2d,#36
eor x2,x28,x2,ror #35
eor v17.16b,v17.16b,v26.16b
bic x28,x0,x4,ror #50
eor x3,x28,x3,ror #43
sri v16.2d,v5.2d,#28
bic x28,x1,x0,ror #44
eor v11.16b,v11.16b,v25.16b
eor x0,x0,x26,ror #21
eor x1,x27,x1,ror #41
shl v5.2d,v3.2d,#28
eor x4,x28,x4,ror #30
eor v7.16b,v7.16b,v26.16b
bic x26,x7,x6,ror #47
sri v5.2d,v3.2d,#36
bic x27,x8,x7,ror #42
bic x28,x9,x8,ror #16
eor v10.16b,v10.16b,v30.16b
eor x7,x28,x7,ror #58
shl v3.2d,v18.2d,#21
bic x28,x5,x9,ror #31
eor v1.16b,v1.16b,v25.16b
eor x8,x28,x8,ror #47
bic x28,x6,x5,ror #56
sri v3.2d,v18.2d,#43
eor x5,x26,x5,ror #39
eor v6.16b,v6.16b,v25.16b
eor x6,x27,x6,ror #25
shl v18.2d,v17.2d,#15
eor x9,x28,x9,ror #23
ldr x30,[x29,#0]
eor v9.16b,v9.16b,v28.16b
bic x26,x12,x11,ror #19
sri v18.2d,v17.2d,#49
bic x27,x13,x12,ror #47
eor v22.16b,v22.16b,v26.16b
bic x28,x14,x13,ror #10
eor x12,x28,x12,ror #57
shl v17.2d,v11.2d,#10
bic x28,x10,x14,ror #47
eor v14.16b,v14.16b,v28.16b
eor x13,x28,x13,ror #57
sri v17.2d,v11.2d,#54
bic x28,x11,x10,ror #5
eor x10,x26,x10,ror #24
eor v20.16b,v20.16b,v30.16b
eor x11,x27,x11,ror #2
shl v11.2d,v7.2d,#6
eor x14,x28,x14,ror #52
eor v2.16b,v2.16b,v26.16b
eor x0,x0,x30
bic x26,x17,x16,ror #38
sri v11.2d,v7.2d,#58
bic x27,x19,x17,ror #5
eor v12.16b,v12.16b,v26.16b
bic x28,x20,x19,ror #41
shl v7.2d,v10.2d,#3
eor x17,x28,x17,ror #46
bic x28,x15,x20,ror #35
eor v13.16b,v13.16b,v27.16b
eor x19,x28,x19,ror #12
sri v7.2d,v10.2d,#61
bic x28,x16,x15,ror #9
eor x15,x26,x15,ror #47
eor v19.16b,v19.16b,v28.16b
eor x16,x27,x16,ror #43
shl v10.2d,v1.2d,#1
eor x20,x28,x20,ror #44
eor v23.16b,v23.16b,v27.16b
bic x26,x23,x22,ror #48
bic x27,x24,x23,ror #2
sri v10.2d,v1.2d,#63
bic x28,x25,x24,ror #25
eor v15.16b,v15.16b,v30.16b
eor x23,x28,x23,ror #27
shl v1.2d,v6.2d,#44
bic x28,x21,x25,ror #60
eor x24,x28,x24,ror #21
eor v4.16b,v4.16b,v28.16b
bic x28,x22,x21,ror #57
sri v1.2d,v6.2d,#20
eor x21,x26,x21,ror #41
eor v24.16b,v24.16b,v28.16b
eor x22,x27,x22,ror #50
eor x25,x28,x25,ror #53
shl v6.2d,v9.2d,#20
str x1,[sp,#0]
eor v21.16b,v21.16b,v25.16b
eor x26,x0,x5,ror #61
sri v6.2d,v9.2d,#44
eor x27,x11,x16,ror #57
eor x28,x23,x2,ror #52
eor v0.16b,v0.16b,v30.16b
eor x29,x3,x13,ror #63
shl v9.2d,v22.2d,#61
eor x30,x14,x9,ror #50
sri v9.2d,v22.2d,#3
eor x26,x26,x15,ror #54
eor x27,x27,x1,ror #51
shl v22.2d,v14.2d,#39
eor x28,x28,x12,ror #48
bic v25.16b,v7.16b,v6.16b
eor x29,x29,x19,ror #37
sri v22.2d,v14.2d,#25
eor x30,x30,x20,ror #34
eor x26,x26,x10,ror #39
bic v26.16b,v8.16b,v7.16b
eor x27,x27,x22,ror #31
shl v14.2d,v20.2d,#18
eor x28,x28,x17,ror #10
bic v27.16b,v9.16b,v8.16b
eor x29,x29,x8,ror #36
eor x30,x30,x4,ror #26
sri v14.2d,v20.2d,#46
eor x26,x26,x21,ror #25
bic v28.16b,v5.16b,v9.16b
eor x27,x27,x6,ror #27
eor x28,x28,x7,ror #5
shl v20.2d,v2.2d,#62
eor x29,x29,x24,ror #2
bic v29.16b,v6.16b,v5.16b
eor x30,x30,x25,ror #15
sri v20.2d,v2.2d,#2
eor x1,x30,x27,ror #61
eor x27,x27,x29,ror #7
eor v5.16b,v5.16b,v25.16b
eor x29,x29,x26,ror #63
shl v2.2d,v12.2d,#43
eor x26,x26,x28,ror #61
eor v6.16b,v6.16b,v26.16b
eor x28,x28,x30,ror #59
eor x0,x1,x0,ror #6
sri v2.2d,v12.2d,#21
mov x30,x1
eor v7.16b,v7.16b,v27.16b
eor x1,x26,x6,ror #19
shl v12.2d,v13.2d,#25
eor x6,x29,x9,ror #44
eor x9,x27,x23,ror #6
eor v8.16b,v8.16b,v28.16b
eor x23,x29,x14,ror #58
sri v12.2d,v13.2d,#39
eor x14,x30,x21,ror #31
eor v9.16b,v9.16b,v29.16b
eor x21,x27,x2,ror #58
eor x2,x27,x12,ror #54
shl v13.2d,v19.2d,#8
eor x12,x28,x13,ror #1
sri v13.2d,v19.2d,#56
eor x13,x29,x20,ror #28
shl v19.2d,v23.2d,#56
eor x20,x28,x24,ror #4
eor x24,x30,x15,ror #60
bic v25.16b,v12.16b,v11.16b
eor x15,x29,x4,ror #20
sri v19.2d,v23.2d,#8
eor x4,x29,x25,ror #9
bic v26.16b,v13.16b,v12.16b
eor x25,x26,x22,ror #23
eor x22,x28,x8,ror #38
shl v23.2d,v15.2d,#41
eor x8,x26,x16,ror #49
bic v27.16b,v14.16b,v13.16b
eor x16,x30,x5,ror #3
sri v23.2d,v15.2d,#23
eor x5,x28,x3,ror #2
eor x3,x28,x19,ror #39
bic v28.16b,v10.16b,v14.16b
eor x19,x27,x17,ror #16
shl v15.2d,v4.2d,#27
eor x17,x26,x11,ror #56
eor x11,x27,x7,ror #11
bic v29.16b,v11.16b,v10.16b
eor x7,x30,x10,ror #45
sri v15.2d,v4.2d,#37
ldr x10,[sp,#0]
eor v10.16b,v10.16b,v25.16b
eor x10,x26,x10,ror #43
ldr x29,[sp,#8]
shl v4.2d,v24.2d,#14
bic x26,x2,x1,ror #7
eor v11.16b,v11.16b,v26.16b
bic x27,x3,x2,ror #36
sri v4.2d,v24.2d,#50
bic x28,x4,x3,ror #55
eor x2,x28,x2,ror #27
eor v12.16b,v12.16b,v27.16b
bic x28,x0,x4,ror #56
shl v24.2d,v21.2d,#2
eor x3,x28,x3,ror #47
eor v13.16b,v13.16b,v28.16b
bic x28,x1,x0,ror #38
eor x0,x0,x26,ror #19
sri v24.2d,v21.2d,#62
eor x1,x27,x1,ror #43
eor v14.16b,v14.16b,v29.16b
eor x4,x28,x4,ror #30
shl v21.2d,v31.2d,#55
bic x26,x7,x6,ror #53
bic x27,x8,x7,ror #36
bic v25.16b,v17.16b,v16.16b
bic x28,x9,x8,ror #24
sri v21.2d,v31.2d,#9
eor x7,x28,x7,ror #60
bic v26.16b,v18.16b,v17.16b
bic x28,x5,x9,ror #25
eor x8,x28,x8,ror #49
bic v27.16b,v19.16b,v18.16b
bic x28,x6,x5,ror #54
bic v28.16b,v15.16b,v19.16b
eor x5,x26,x5,ror #43
bic v29.16b,v16.16b,v15.16b
eor x6,x27,x6,ror #25
eor x9,x28,x9,ror #15
eor v15.16b,v15.16b,v25.16b
ldr x30,[x29,#8]
eor v16.16b,v16.16b,v26.16b
bic x26,x12,x11,ror #13
eor v17.16b,v17.16b,v27.16b
bic x27,x13,x12,ror #45
bic x28,x14,x13,ror #16
eor v18.16b,v18.16b,v28.16b
eor x12,x28,x12,ror #61
eor v19.16b,v19.16b,v29.16b
bic x28,x10,x14,ror #41
eor x13,x28,x13,ror #57
bic v25.16b,v2.16b,v1.16b
bic x28,x11,x10,ror #13
bic v26.16b,v3.16b,v2.16b
eor x10,x26,x10,ror #26
bic v27.16b,v4.16b,v3.16b
eor x11,x27,x11,ror #58
eor x14,x28,x14,ror #54
bic v28.16b,v0.16b,v4.16b
eor x0,x0,x30,ror #6
bic v29.16b,v1.16b,v0.16b
bic x26,x17,x16,ror #32
eor v0.16b,v0.16b,v25.16b
bic x27,x19,x17,ror #13
bic x28,x20,x19,ror #35
eor v1.16b,v1.16b,v26.16b
eor x17,x28,x17,ror #48
eor v2.16b,v2.16b,v27.16b
bic x28,x15,x20,ror #33
eor v3.16b,v3.16b,v28.16b
eor x19,x28,x19,ror #4
bic x28,x16,x15,ror #15
eor v4.16b,v4.16b,v29.16b
eor x15,x26,x15,ror #47
bic v25.16b,v22.16b,v21.16b
ldr q30,[x29,#32]
bic v26.16b,v23.16b,v22.16b
eor x16,x27,x16,ror #45
eor x20,x28,x20,ror #48
bic v27.16b,v24.16b,v23.16b
bic x26,x23,x22,ror #46
bic v28.16b,v20.16b,v24.16b
bic x27,x24,x23,ror #8
bic v29.16b,v21.16b,v20.16b
bic x28,x25,x24,ror #19
eor x23,x28,x23,ror #27
eor v20.16b,v20.16b,v25.16b
bic x28,x21,x25,ror #4
eor v21.16b,v21.16b,v26.16b
eor x24,x28,x24,ror #23
eor v22.16b,v22.16b,v27.16b
bic x28,x22,x21,ror #51
eor x21,x26,x21,ror #33
eor v23.16b,v23.16b,v28.16b
eor x22,x27,x22,ror #54
eor v24.16b,v24.16b,v29.16b
eor x25,x28,x25,ror #55
eor v0.16b,v0.16b,v30.16b
str x1,[sp,#0]
eor v25.16b,v0.16b,v5.16b
eor x26,x0,x5,ror #61
eor v26.16b,v1.16b,v6.16b
eor x27,x11,x1,ror #49
eor v27.16b,v2.16b,v7.16b
eor x28,x23,x7,ror #61
eor x29,x13,x3,ror #59
eor v28.16b,v3.16b,v8.16b
eor x30,x14,x9,ror #58
eor v29.16b,v4.16b,v9.16b
eor x26,x26,x15,ror #60
eor x27,x27,x16,ror #49
eor v25.16b,v25.16b,v10.16b
eor x28,x28,x2,ror #52
eor v26.16b,v26.16b,v11.16b
eor x29,x29,x24,ror #59
eor v27.16b,v27.16b,v12.16b
eor x30,x30,x20,ror #36
eor x26,x26,x10,ror #43
eor v28.16b,v28.16b,v13.16b
eor x27,x27,x6,ror #27
eor v29.16b,v29.16b,v14.16b
eor x28,x28,x12,ror #42
eor x29,x29,x19,ror #38
eor v25.16b,v25.16b,v15.16b
eor x30,x30,x4,ror #34
eor v26.16b,v26.16b,v16.16b
eor x26,x26,x21,ror #31
eor v27.16b,v27.16b,v17.16b
eor x27,x27,x22,ror #25
eor x28,x28,x17,ror #8
eor v28.16b,v28.16b,v18.16b
eor x29,x29,x8,ror #35
eor v29.16b,v29.16b,v19.16b
eor x30,x30,x25,ror #21
eor x1,x30,x27,ror #5
eor v25.16b,v25.16b,v20.16b
eor x27,x27,x29,ror #6
eor v26.16b,v26.16b,v21.16b
eor x29,x29,x26,ror #58
eor v27.16b,v27.16b,v22.16b
eor x26,x26,x28,ror #3
eor x28,x28,x30,ror #51
eor v28.16b,v28.16b,v23.16b
eor x0,x1,x0,ror #8
eor v29.16b,v29.16b,v24.16b
mov x30,x1
eor x1,x26,x6,ror #25
add v30.2d,v26.2d,v26.2d
eor x6,x29,x9,ror #45
sri v30.2d,v26.2d,#63
eor x9,x27,x23,ror #6
eor v30.16b,v29.16b,v30.16b
eor x23,x29,x14,ror #51
eor x14,x30,x21,ror #39
add v31.2d,v28.2d,v28.2d
eor x21,x27,x2,ror #58
sri v31.2d,v28.2d,#63
eor x2,x27,x12,ror #48
eor x12,x28,x13,ror #1
eor v26.16b,v26.16b,v31.16b
eor x13,x29,x20,ror #23
add v31.2d,v25.2d,v25.2d
eor x20,x28,x24,ror #60
sri v31.2d,v25.2d,#63
eor x24,x30,x15,ror #4
eor x15,x29,x4,ror #21
eor v28.16b,v28.16b,v31.16b
eor x4,x29,x25,ror #8
add v31.2d,v27.2d,v27.2d
eor x25,x26,x22,ror #23
eor x22,x28,x8,ror #36
sri v31.2d,v27.2d,#63
eor x8,x26,x16,ror #47
eor v25.16b,v25.16b,v31.16b
eor x16,x30,x5,ror #5
add v31.2d,v29.2d,v29.2d
eor x5,x28,x3,ror #60
eor x3,x28,x19,ror #39
sri v31.2d,v29.2d,#63
eor x19,x27,x17,ror #14
eor v27.16b,v27.16b,v31.16b
eor x17,x26,x11,ror #62
eor x11,x27,x7,ror #3
eor v31.16b,v8.16b,v27.16b
eor x7,x30,x10,ror #51
eor v16.16b,v16.16b,v25.16b
ldr x10,[sp,#0]
eor v5.16b,v5.16b,v30.16b
eor x10,x26,x10,ror #47
ldr x29,[sp,#8]
shl v8.2d,v16.2d,#45
bic x26,x2,x1,ror #1
eor v3.16b,v3.16b,v27.16b
bic x27,x3,x2,ror #36
bic x28,x4,x3,ror #56
sri v8.2d,v16.2d,#19
eor x2,x28,x2,ror #28
eor v18.16b,v18.16b,v27.16b
bic x28,x0,x4,ror #63
eor x3,x28,x3,ror #55
shl v16.2d,v5.2d,#36
bic x28,x1,x0,ror #36
eor v17.16b,v17.16b,v26.16b
eor x0,x0,x26,ror #27
sri v16.2d,v5.2d,#28
eor x1,x27,x1,ror #37
eor x4,x28,x4,ror #35
eor v11.16b,v11.16b,v25.16b
bic x26,x7,x6,ror #60
shl v5.2d,v3.2d,#28
bic x27,x8,x7,ror #34
bic x28,x9,x8,ror #18
eor v7.16b,v7.16b,v26.16b
eor x7,x28,x7,ror #52
sri v5.2d,v3.2d,#36
bic x28,x5,x9,ror #25
eor v10.16b,v10.16b,v30.16b
eor x8,x28,x8,ror #43
bic x28,x6,x5,ror #55
shl v3.2d,v18.2d,#21
eor x5,x26,x5,ror #51
eor v1.16b,v1.16b,v25.16b
eor x6,x27,x6,ror #30
eor x9,x28,x9,ror #16
sri v3.2d,v18.2d,#43
ldr x30,[x29,#16]
eor v6.16b,v6.16b,v25.16b
bic x26,x12,x11,ror #13
shl v18.2d,v17.2d,#15
bic x27,x13,x12,ror #46
bic x28,x14,x13,ror #23
eor v9.16b,v9.16b,v28.16b
eor x12,x28,x12,ror #5
sri v18.2d,v17.2d,#49
bic x28,x10,x14,ror #39
eor x13,x28,x13,ror #62
eor v22.16b,v22.16b,v26.16b
bic x28,x11,x10,ror #7
shl v17.2d,v11.2d,#10
eor x10,x26,x10,ror #20
eor v14.16b,v14.16b,v28.16b
eor x11,x27,x11,ror #59
eor x14,x28,x14,ror #46
sri v17.2d,v11.2d,#54
eor x0,x0,x30,ror #14
eor v20.16b,v20.16b,v30.16b
bic x26,x17,x16,ror #30
bic x27,x19,x17,ror #7
shl v11.2d,v7.2d,#6
bic x28,x20,x19,ror #35
eor v2.16b,v2.16b,v26.16b
eor x17,x28,x17,ror #42
sri v11.2d,v7.2d,#58
bic x28,x15,x20,ror #34
eor x19,x28,x19,ror #5
eor v12.16b,v12.16b,v26.16b
bic x28,x16,x15,ror #22
shl v7.2d,v10.2d,#3
eor x15,x26,x15,ror #52
eor x16,x27,x16,ror #37
eor v13.16b,v13.16b,v27.16b
eor x20,x28,x20,ror #56
sri v7.2d,v10.2d,#61
bic x26,x23,x22,ror #47
eor v19.16b,v19.16b,v28.16b
bic x27,x24,x23,ror #15
bic x28,x25,x24,ror #17
shl v10.2d,v1.2d,#1
eor x23,x28,x23,ror #32
eor v23.16b,v23.16b,v27.16b
bic x28,x21,x25,ror #62
eor x24,x28,x24,ror #15
sri v10.2d,v1.2d,#63
bic x28,x22,x21,ror #51
eor v15.16b,v15.16b,v30.16b
eor x21,x26,x21,ror #34
shl v1.2d,v6.2d,#44
eor x22,x27,x22,ror #62
eor x25,x28,x25,ror #49
eor v4.16b,v4.16b,v28.16b
str x1,[sp,#0]
sri v1.2d,v6.2d,#20
eor x26,x0,x15,ror #62
eor x27,x11,x1,ror #50
eor v24.16b,v24.16b,v28.16b
eor x28,x7,x23,ror #61
shl v6.2d,v9.2d,#20
eor x29,x24,x13,ror #63
eor x30,x14,x9,ror #57
eor v21.16b,v21.16b,v25.16b
eor x26,x26,x5,ror #61
sri v6.2d,v9.2d,#44
eor x27,x27,x16,ror #50
eor v0.16b,v0.16b,v30.16b
eor x28,x28,x2,ror #54
eor x29,x29,x3,ror #56
shl v9.2d,v22.2d,#61
eor x30,x30,x4,ror #28
sri v9.2d,v22.2d,#3
eor x26,x26,x10,ror #51
eor x27,x27,x6,ror #22
shl v22.2d,v14.2d,#39
eor x28,x28,x12,ror #37
bic v25.16b,v7.16b,v6.16b
eor x29,x29,x19,ror #42
sri v22.2d,v14.2d,#25
eor x30,x30,x20,ror #28
eor x26,x26,x21,ror #38
bic v26.16b,v8.16b,v7.16b
eor x27,x27,x22,ror #18
shl v14.2d,v20.2d,#18
eor x28,x28,x17,ror #11
eor x29,x29,x8,ror #40
bic v27.16b,v9.16b,v8.16b
eor x30,x30,x25,ror #21
sri v14.2d,v20.2d,#46
ror x26,x26,#50
bic v28.16b,v5.16b,v9.16b
ror x27,x27,#55
ror x28,x28,#59
shl v20.2d,v2.2d,#62
ror x29,x29,#58
bic v29.16b,v6.16b,v5.16b
ror x30,x30,#50
eor x1,x30,x27,ror #63
sri v20.2d,v2.2d,#2
eor x27,x27,x29,ror #63
eor v5.16b,v5.16b,v25.16b
eor x29,x29,x26,ror #63
shl v2.2d,v12.2d,#43
eor x26,x26,x28,ror #63
eor x28,x28,x30,ror #63
eor v6.16b,v6.16b,v26.16b
eor x0,x1,x0,ror #50
sri v2.2d,v12.2d,#21
mov x30,x1
eor x1,x26,x6,ror #13
eor v7.16b,v7.16b,v27.16b
eor x6,x29,x9,ror #43
shl v12.2d,v13.2d,#25
eor x9,x27,x23,ror #56
eor v8.16b,v8.16b,v28.16b
eor x23,x29,x14,ror #50
eor x14,x30,x21,ror #24
sri v12.2d,v13.2d,#39
eor x21,x27,x2,ror #49
eor v9.16b,v9.16b,v29.16b
eor x2,x27,x12,ror #32
eor x12,x28,x13,ror #57
shl v13.2d,v19.2d,#8
eor x13,x29,x20,ror #14
sri v13.2d,v19.2d,#56
eor x20,x28,x24,ror #58
shl v19.2d,v23.2d,#56
eor x24,x30,x15,ror #48
eor x15,x29,x4,ror #14
bic v25.16b,v12.16b,v11.16b
eor x4,x29,x25,ror #7
sri v19.2d,v23.2d,#8
eor x25,x26,x22,ror #9
eor x22,x28,x8,ror #34
bic v26.16b,v13.16b,v12.16b
eor x8,x26,x16,ror #41
shl v23.2d,v15.2d,#41
eor x16,x30,x5,ror #47
bic v27.16b,v14.16b,v13.16b
eor x5,x28,x3,ror #50
eor x3,x28,x19,ror #36
sri v23.2d,v15.2d,#23
eor x19,x27,x17,ror #6
bic v28.16b,v10.16b,v14.16b
eor x17,x26,x11,ror #55
eor x11,x27,x7,ror #59
shl v15.2d,v4.2d,#27
eor x7,x30,x10,ror #37
bic v29.16b,v11.16b,v10.16b
ldr x10,[sp,#0]
sri v15.2d,v4.2d,#37
eor x10,x26,x10,ror #41
ldr x29,[sp,#8]
eor v10.16b,v10.16b,v25.16b
bic x26,x2,x1,ror #63
shl v4.2d,v24.2d,#14
bic x27,x3,x2,ror #42
bic x28,x4,x3,ror #57
eor v11.16b,v11.16b,v26.16b
eor x2,x28,x2,ror #35
sri v4.2d,v24.2d,#50
bic x28,x0,x4,ror #50
eor x3,x28,x3,ror #43
eor v12.16b,v12.16b,v27.16b
bic x28,x1,x0,ror #44
shl v24.2d,v21.2d,#2
eor x0,x0,x26,ror #21
eor v13.16b,v13.16b,v28.16b
eor x1,x27,x1,ror #41
eor x4,x28,x4,ror #30
sri v24.2d,v21.2d,#62
bic x26,x7,x6,ror #47
eor v14.16b,v14.16b,v29.16b
bic x27,x8,x7,ror #42
bic x28,x9,x8,ror #16
shl v21.2d,v31.2d,#55
eor x7,x28,x7,ror #58
bic v25.16b,v17.16b,v16.16b
bic x28,x5,x9,ror #31
sri v21.2d,v31.2d,#9
eor x8,x28,x8,ror #47
bic x28,x6,x5,ror #56
bic v26.16b,v18.16b,v17.16b
eor x5,x26,x5,ror #39
bic v27.16b,v19.16b,v18.16b
eor x6,x27,x6,ror #25
eor x9,x28,x9,ror #23
bic v28.16b,v15.16b,v19.16b
ldr x30,[x29,#24]
bic v29.16b,v16.16b,v15.16b
bic x26,x12,x11,ror #19
eor v15.16b,v15.16b,v25.16b
bic x27,x13,x12,ror #47
bic x28,x14,x13,ror #10
eor v16.16b,v16.16b,v26.16b
eor x12,x28,x12,ror #57
eor v17.16b,v17.16b,v27.16b
bic x28,x10,x14,ror #47
eor x13,x28,x13,ror #57
eor v18.16b,v18.16b,v28.16b
bic x28,x11,x10,ror #5
eor v19.16b,v19.16b,v29.16b
eor x10,x26,x10,ror #24
bic v25.16b,v2.16b,v1.16b
eor x11,x27,x11,ror #2
eor x14,x28,x14,ror #52
bic v26.16b,v3.16b,v2.16b
eor x0,x0,x30
bic v27.16b,v4.16b,v3.16b
bic x26,x17,x16,ror #38
bic x27,x19,x17,ror #5
bic v28.16b,v0.16b,v4.16b
bic x28,x20,x19,ror #41
bic v29.16b,v1.16b,v0.16b
eor x17,x28,x17,ror #46
eor v0.16b,v0.16b,v25.16b
bic x28,x15,x20,ror #35
eor x19,x28,x19,ror #12
eor v1.16b,v1.16b,v26.16b
bic x28,x16,x15,ror #9
eor v2.16b,v2.16b,v27.16b
eor x15,x26,x15,ror #47
ldr q30,[x29,#48]
eor v3.16b,v3.16b,v28.16b
eor x16,x27,x16,ror #43
eor v4.16b,v4.16b,v29.16b
eor x20,x28,x20,ror #44
bic v25.16b,v22.16b,v21.16b
bic x26,x23,x22,ror #48
bic x27,x24,x23,ror #2
bic v26.16b,v23.16b,v22.16b
ldr x30,[x29,#64]
bic v27.16b,v24.16b,v23.16b
add x29,x29,#80
str x29,[sp,#8]
bic v28.16b,v20.16b,v24.16b
bic x28,x25,x24,ror #25
bic v29.16b,v21.16b,v20.16b
eor x23,x28,x23,ror #27
eor v20.16b,v20.16b,v25.16b
bic x28,x21,x25,ror #60
eor x24,x28,x24,ror #21
eor v21.16b,v21.16b,v26.16b
bic x28,x22,x21,ror #57
eor v22.16b,v22.16b,v27.16b
eor x21,x26,x21,ror #41
eor x22,x27,x22,ror #50
eor v23.16b,v23.16b,v28.16b
eor x25,x28,x25,ror #53
eor v24.16b,v24.16b,v29.16b
cmp x30,#1
eor v0.16b,v0.16b,v30.16b
2:
str x1,[sp,#0]
eor v25.16b,v0.16b,v5.16b
eor x26,x0,x5,ror #61
eor v26.16b,v1.16b,v6.16b
eor x27,x11,x16,ror #57
eor v27.16b,v2.16b,v7.16b
eor x28,x23,x2,ror #52
eor x29,x3,x13,ror #63
eor v28.16b,v3.16b,v8.16b
eor x30,x14,x9,ror #50
eor v29.16b,v4.16b,v9.16b
eor x26,x26,x15,ror #54
eor v25.16b,v25.16b,v10.16b
eor x27,x27,x1,ror #51
eor x28,x28,x12,ror #48
eor v26.16b,v26.16b,v11.16b
eor x29,x29,x19,ror #37
eor v27.16b,v27.16b,v12.16b
eor x30,x30,x20,ror #34
eor v28.16b,v28.16b,v13.16b
eor x26,x26,x10,ror #39
eor x27,x27,x22,ror #31
eor v29.16b,v29.16b,v14.16b
eor x28,x28,x17,ror #10
eor v25.16b,v25.16b,v15.16b
eor x29,x29,x8,ror #36
eor v26.16b,v26.16b,v16.16b
eor x30,x30,x4,ror #26
eor x26,x26,x21,ror #25
eor v27.16b,v27.16b,v17.16b
eor x27,x27,x6,ror #27
eor v28.16b,v28.16b,v18.16b
eor x28,x28,x7,ror #5
eor v29.16b,v29.16b,v19.16b
eor x29,x29,x24,ror #2
eor x30,x30,x25,ror #15
eor v25.16b,v25.16b,v20.16b
eor x1,x30,x27,ror #61
eor v26.16b,v26.16b,v21.16b
eor x27,x27,x29,ror #7
eor v27.16b,v27.16b,v22.16b
eor x29,x29,x26,ror #63
eor x26,x26,x28,ror #61
eor v28.16b,v28.16b,v23.16b
eor x28,x28,x30,ror #59
eor v29.16b,v29.16b,v24.16b
eor x0,x1,x0,ror #6
add v30.2d,v26.2d,v26.2d
mov x30,x1
eor x1,x26,x6,ror #19
sri v30.2d,v26.2d,#63
eor x6,x29,x9,ror #44
eor v30.16b,v29.16b,v30.16b
eor x9,x27,x23,ror #6
eor x23,x29,x14,ror #58
add v31.2d,v28.2d,v28.2d
eor x14,x30,x21,ror #31
sri v31.2d,v28.2d,#63
eor x21,x27,x2,ror #58
eor v26.16b,v26.16b,v31.16b
eor x2,x27,x12,ror #54
eor x12,x28,x13,ror #1
add v31.2d,v25.2d,v25.2d
eor x13,x29,x20,ror #28
sri v31.2d,v25.2d,#63
eor x20,x28,x24,ror #4
eor v28.16b,v28.16b,v31.16b
eor x24,x30,x15,ror #60
eor x15,x29,x4,ror #20
add v31.2d,v27.2d,v27.2d
eor x4,x29,x25,ror #9
sri v31.2d,v27.2d,#63
eor x25,x26,x22,ror #23
eor v25.16b,v25.16b,v31.16b
eor x22,x28,x8,ror #38
eor x8,x26,x16,ror #49
add v31.2d,v29.2d,v29.2d
eor x16,x30,x5,ror #3
sri v31.2d,v29.2d,#63
eor x5,x28,x3,ror #2
eor v27.16b,v27.16b,v31.16b
eor x3,x28,x19,ror #39
eor x19,x27,x17,ror #16
eor v31.16b,v8.16b,v27.16b
eor x17,x26,x11,ror #56
eor v16.16b,v16.16b,v25.16b
eor x11,x27,x7,ror #11
eor v5.16b,v5.16b,v30.16b
eor x7,x30,x10,ror #45
ldr x10,[sp,#0]
shl v8.2d,v16.2d,#45
eor x10,x26,x10,ror #43
eor v3.16b,v3.16b,v27.16b
ldr x29,[sp,#8]
sri v8.2d,v16.2d,#19
bic x26,x2,x1,ror #7
bic x27,x3,x2,ror #36
eor v18.16b,v18.16b,v27.16b
bic x28,x4,x3,ror #55
shl v16.2d,v5.2d,#36
eor x2,x28,x2,ror #27
eor v17.16b,v17.16b,v26.16b
bic x28,x0,x4,ror #56
eor x3,x28,x3,ror #47
sri v16.2d,v5.2d,#28
bic x28,x1,x0,ror #38
eor v11.16b,v11.16b,v25.16b
eor x0,x0,x26,ror #19
eor x1,x27,x1,ror #43
shl v5.2d,v3.2d,#28
eor x4,x28,x4,ror #30
eor v7.16b,v7.16b,v26.16b
bic x26,x7,x6,ror #53
sri v5.2d,v3.2d,#36
bic x27,x8,x7,ror #36
bic x28,x9,x8,ror #24
eor v10.16b,v10.16b,v30.16b
eor x7,x28,x7,ror #60
shl v3.2d,v18.2d,#21
bic x28,x5,x9,ror #25
eor v1.16b,v1.16b,v25.16b
eor x8,x28,x8,ror #49
bic x28,x6,x5,ror #54
sri v3.2d,v18.2d,#43
eor x5,x26,x5,ror #43
eor v6.16b,v6.16b,v25.16b
eor x6,x27,x6,ror #25
shl v18.2d,v17.2d,#15
eor x9,x28,x9,ror #15
ldr x30,[x29,#0]
eor v9.16b,v9.16b,v28.16b
bic x26,x12,x11,ror #13
sri v18.2d,v17.2d,#49
bic x27,x13,x12,ror #45
eor v22.16b,v22.16b,v26.16b
bic x28,x14,x13,ror #16
eor x12,x28,x12,ror #61
shl v17.2d,v11.2d,#10
bic x28,x10,x14,ror #41
eor v14.16b,v14.16b,v28.16b
eor x13,x28,x13,ror #57
sri v17.2d,v11.2d,#54
bic x28,x11,x10,ror #13
eor x10,x26,x10,ror #26
eor v20.16b,v20.16b,v30.16b
eor x11,x27,x11,ror #58
shl v11.2d,v7.2d,#6
eor x14,x28,x14,ror #54
eor v2.16b,v2.16b,v26.16b
eor x0,x0,x30,ror #6
bic x26,x17,x16,ror #32
sri v11.2d,v7.2d,#58
bic x27,x19,x17,ror #13
eor v12.16b,v12.16b,v26.16b
bic x28,x20,x19,ror #35
shl v7.2d,v10.2d,#3
eor x17,x28,x17,ror #48
bic x28,x15,x20,ror #33
eor v13.16b,v13.16b,v27.16b
eor x19,x28,x19,ror #4
sri v7.2d,v10.2d,#61
bic x28,x16,x15,ror #15
eor x15,x26,x15,ror #47
eor v19.16b,v19.16b,v28.16b
eor x16,x27,x16,ror #45
shl v10.2d,v1.2d,#1
eor x20,x28,x20,ror #48
eor v23.16b,v23.16b,v27.16b
bic x26,x23,x22,ror #46
bic x27,x24,x23,ror #8
sri v10.2d,v1.2d,#63
bic x28,x25,x24,ror #19
eor v15.16b,v15.16b,v30.16b
eor x23,x28,x23,ror #27
shl v1.2d,v6.2d,#44
bic x28,x21,x25,ror #4
eor x24,x28,x24,ror #23
eor v4.16b,v4.16b,v28.16b
bic x28,x22,x21,ror #51
sri v1.2d,v6.2d,#20
eor x21,x26,x21,ror #33
eor v24.16b,v24.16b,v28.16b
eor x22,x27,x22,ror #54
eor x25,x28,x25,ror #55
shl v6.2d,v9.2d,#20
str x1,[sp,#0]
eor v21.16b,v21.16b,v25.16b
eor x26,x0,x5,ror #61
sri v6.2d,v9.2d,#44
eor x27,x11,x1,ror #49
eor x28,x23,x7,ror #61
eor v0.16b,v0.16b,v30.16b
eor x29,x13,x3,ror #59
shl v9.2d,v22.2d,#61
eor x30,x14,x9,ror #58
sri v9.2d,v22.2d,#3
eor x26,x26,x15,ror #60
eor x27,x27,x16,ror #49
shl v22.2d,v14.2d,#39
eor x28,x28,x2,ror #52
bic v25.16b,v7.16b,v6.16b
eor x29,x29,x24,ror #59
sri v22.2d,v14.2d,#25
eor x30,x30,x20,ror #36
eor x26,x26,x10,ror #43
bic v26.16b,v8.16b,v7.16b
eor x27,x27,x6,ror #27
shl v14.2d,v20.2d,#18
eor x28,x28,x12,ror #42
bic v27.16b,v9.16b,v8.16b
eor x29,x29,x19,ror #38
eor x30,x30,x4,ror #34
sri v14.2d,v20.2d,#46
eor x26,x26,x21,ror #31
bic v28.16b,v5.16b,v9.16b
eor x27,x27,x22,ror #25
eor x28,x28,x17,ror #8
shl v20.2d,v2.2d,#62
eor x29,x29,x8,ror #35
bic v29.16b,v6.16b,v5.16b
eor x30,x30,x25,ror #21
sri v20.2d,v2.2d,#2
eor x1,x30,x27,ror #5
eor x27,x27,x29,ror #6
eor v5.16b,v5.16b,v25.16b
eor x29,x29,x26,ror #58
shl v2.2d,v12.2d,#43
eor x26,x26,x28,ror #3
eor v6.16b,v6.16b,v26.16b
eor x28,x28,x30,ror #51
eor x0,x1,x0,ror #8
sri v2.2d,v12.2d,#21
mov x30,x1
eor v7.16b,v7.16b,v27.16b
eor x1,x26,x6,ror #25
shl v12.2d,v13.2d,#25
eor x6,x29,x9,ror #45
eor x9,x27,x23,ror #6
eor v8.16b,v8.16b,v28.16b
eor x23,x29,x14,ror #51
sri v12.2d,v13.2d,#39
eor x14,x30,x21,ror #39
eor v9.16b,v9.16b,v29.16b
eor x21,x27,x2,ror #58
eor x2,x27,x12,ror #48
shl v13.2d,v19.2d,#8
eor x12,x28,x13,ror #1
sri v13.2d,v19.2d,#56
eor x13,x29,x20,ror #23
shl v19.2d,v23.2d,#56
eor x20,x28,x24,ror #60
eor x24,x30,x15,ror #4
bic v25.16b,v12.16b,v11.16b
eor x15,x29,x4,ror #21
sri v19.2d,v23.2d,#8
eor x4,x29,x25,ror #8
bic v26.16b,v13.16b,v12.16b
eor x25,x26,x22,ror #23
eor x22,x28,x8,ror #36
shl v23.2d,v15.2d,#41
eor x8,x26,x16,ror #47
bic v27.16b,v14.16b,v13.16b
eor x16,x30,x5,ror #5
sri v23.2d,v15.2d,#23
eor x5,x28,x3,ror #60
eor x3,x28,x19,ror #39
bic v28.16b,v10.16b,v14.16b
eor x19,x27,x17,ror #14
shl v15.2d,v4.2d,#27
eor x17,x26,x11,ror #62
eor x11,x27,x7,ror #3
bic v29.16b,v11.16b,v10.16b
eor x7,x30,x10,ror #51
sri v15.2d,v4.2d,#37
ldr x10,[sp,#0]
eor v10.16b,v10.16b,v25.16b
eor x10,x26,x10,ror #47
ldr x29,[sp,#8]
shl v4.2d,v24.2d,#14
bic x26,x2,x1,ror #1
eor v11.16b,v11.16b,v26.16b
bic x27,x3,x2,ror #36
sri v4.2d,v24.2d,#50
bic x28,x4,x3,ror #56
eor x2,x28,x2,ror #28
eor v12.16b,v12.16b,v27.16b
bic x28,x0,x4,ror #63
shl v24.2d,v21.2d,#2
eor x3,x28,x3,ror #55
eor v13.16b,v13.16b,v28.16b
bic x28,x1,x0,ror #36
eor x0,x0,x26,ror #27
sri v24.2d,v21.2d,#62
eor x1,x27,x1,ror #37
eor v14.16b,v14.16b,v29.16b
eor x4,x28,x4,ror #35
shl v21.2d,v31.2d,#55
bic x26,x7,x6,ror #60
bic x27,x8,x7,ror #34
bic v25.16b,v17.16b,v16.16b
bic x28,x9,x8,ror #18
sri v21.2d,v31.2d,#9
eor x7,x28,x7,ror #52
bic v26.16b,v18.16b,v17.16b
bic x28,x5,x9,ror #25
eor x8,x28,x8,ror #43
bic v27.16b,v19.16b,v18.16b
bic x28,x6,x5,ror #55
bic v28.16b,v15.16b,v19.16b
eor x5,x26,x5,ror #51
bic v29.16b,v16.16b,v15.16b
eor x6,x27,x6,ror #30
eor x9,x28,x9,ror #16
eor v15.16b,v15.16b,v25.16b
ldr x30,[x29,#8]
eor v16.16b,v16.16b,v26.16b
bic x26,x12,x11,ror #13
eor v17.16b,v17.16b,v27.16b
bic x27,x13,x12,ror #46
bic x28,x14,x13,ror #23
eor v18.16b,v18.16b,v28.16b
eor x12,x28,x12,ror #5
eor v19.16b,v19.16b,v29.16b
bic x28,x10,x14,ror #39
eor x13,x28,x13,ror #62
bic v25.16b,v2.16b,v1.16b
bic x28,x11,x10,ror #7
bic v26.16b,v3.16b,v2.16b
eor x10,x26,x10,ror #20
bic v27.16b,v4.16b,v3.16b
eor x11,x27,x11,ror #59
eor x14,x28,x14,ror #46
bic v28.16b,v0.16b,v4.16b
eor x0,x0,x30,ror #14
bic v29.16b,v1.16b,v0.16b
bic x26,x17,x16,ror #30
eor v0.16b,v0.16b,v25.16b
bic x27,x19,x17,ror #7
bic x28,x20,x19,ror #35
eor v1.16b,v1.16b,v26.16b
eor x17,x28,x17,ror #42
eor v2.16b,v2.16b,v27.16b
bic x28,x15,x20,ror #34
eor v3.16b,v3.16b,v28.16b
eor x19,x28,x19,ror #5
bic x28,x16,x15,ror #22
eor v4.16b,v4.16b,v29.16b
eor x15,x26,x15,ror #52
bic v25.16b,v22.16b,v21.16b
ldr q30,[x29,#32]
bic v26.16b,v23.16b,v22.16b
eor x16,x27,x16,ror #37
eor x20,x28,x20,ror #56
bic v27.16b,v24.16b,v23.16b
bic x26,x23,x22,ror #47
bic v28.16b,v20.16b,v24.16b
bic x27,x24,x23,ror #15
bic v29.16b,v21.16b,v20.16b
bic x28,x25,x24,ror #17
eor x23,x28,x23,ror #32
eor v20.16b,v20.16b,v25.16b
bic x28,x21,x25,ror #62
eor v21.16b,v21.16b,v26.16b
eor x24,x28,x24,ror #15
eor v22.16b,v22.16b,v27.16b
bic x28,x22,x21,ror #51
eor x21,x26,x21,ror #34
eor v23.16b,v23.16b,v28.16b
eor x22,x27,x22,ror #62
eor v24.16b,v24.16b,v29.16b
eor x25,x28,x25,ror #49
eor v0.16b,v0.16b,v30.16b
str x1,[sp,#0]
eor v25.16b,v0.16b,v5.16b
eor x26,x0,x15,ror #62
eor v26.16b,v1.16b,v6.16b
eor x27,x11,x1,ror #50
eor v27.16b,v2.16b,v7.16b
eor x28,x7,x23,ror #61
eor x29,x24,x13,ror #63
eor v28.16b,v3.16b,v8.16b
eor x30,x14,x9,ror #57
eor v29.16b,v4.16b,v9.16b
eor x26,x26,x5,ror #61
eor x27,x27,x16,ror #50
eor v25.16b,v25.16b,v10.16b
eor x28,x28,x2,ror #54
eor v26.16b,v26.16b,v11.16b
eor x29,x29,x3,ror #56
eor v27.16b,v27.16b,v12.16b
eor x30,x30,x4,ror #28
eor x26,x26,x10,ror #51
eor v28.16b,v28.16b,v13.16b
eor x27,x27,x6,ror #22
eor v29.16b,v29.16b,v14.16b
eor x28,x28,x12,ror #37
eor x29,x29,x19,ror #42
eor v25.16b,v25.16b,v15.16b
eor x30,x30,x20,ror #28
eor v26.16b,v26.16b,v16.16b
eor x26,x26,x21,ror #38
eor v27.16b,v27.16b,v17.16b
eor x27,x27,x22,ror #18
eor x28,x28,x17,ror #11
eor v28.16b,v28.16b,v18.16b
eor x29,x29,x8,ror #40
eor v29.16b,v29.16b,v19.16b
eor x30,x30,x25,ror #21
eor x1,x30,x27,ror #4
eor v25.16b,v25.16b,v20.16b
eor x27,x27,x29,ror #2
eor v26.16b,v26.16b,v21.16b
eor x29,x29,x26,ror #55
eor v27.16b,v27.16b,v22.16b
eor x26,x26,x28,ror #8
eor x28,x28,x30,ror #54
eor v28.16b,v28.16b,v23.16b
eor x0,x1,x0
eor v29.16b,v29.16b,v24.16b
mov x30,x1
eor x1,x26,x6,ror #27
add v30.2d,v26.2d,v26.2d
eor x6,x29,x9,ror #49
sri v30.2d,v26.2d,#63
eor x9,x27,x23,ror #1
eor v30.16b,v29.16b,v30.16b
eor x23,x29,x14,ror #56
eor x14,x30,x21,ror #38
add v31.2d,v28.2d,v28.2d
eor x21,x27,x2,ror #58
sri v31.2d,v28.2d,#63
eor x2,x27,x12,ror #41
eor x12,x28,x13,ror #62
eor v26.16b,v26.16b,v31.16b
eor x13,x29,x20,ror #20
add v31.2d,v25.2d,v25.2d
eor x20,x28,x24,ror #63
sri v31.2d,v25.2d,#63
eor x24,x30,x15,ror #62
eor x15,x29,x4,ror #20
eor v28.16b,v28.16b,v31.16b
eor x4,x29,x25,ror #13
add v31.2d,v27.2d,v27.2d
eor x25,x26,x22,ror #23
eor x22,x28,x8,ror #39
sri v31.2d,v27.2d,#63
eor x8,x26,x16,ror #55
eor v25.16b,v25.16b,v31.16b
eor x16,x30,x5,ror #61
add v31.2d,v29.2d,v29.2d
eor x5,x28,x3,ror #55
eor x3,x28,x19,ror #41
sri v31.2d,v29.2d,#63
eor x19,x27,x17,ror #15
eor v27.16b,v27.16b,v31.16b
eor x17,x26,x11,ror #5
eor x11,x27,x7,ror #4
eor v31.16b,v8.16b,v27.16b
eor x7,x30,x10,ror #51
eor v16.16b,v16.16b,v25.16b
ldr x10,[sp,#0]
eor v5.16b,v5.16b,v30.16b
eor x10,x26,x10,ror #55
ldr x29,[sp,#8]
shl v8.2d,v16.2d,#45
bic x26,x2,x1,ror #58
eor v3.16b,v3.16b,v27.16b
bic x27,x3,x2,ror #38
bic x28,x4,x3,ror #58
sri v8.2d,v16.2d,#19
eor x2,x28,x2,ror #32
eor v18.16b,v18.16b,v27.16b
bic x28,x0,x4,ror #58
eor x3,x28,x3,ror #52
shl v16.2d,v5.2d,#36
bic x28,x1,x0,ror #44
eor v17.16b,v17.16b,v26.16b
eor x0,x0,x26,ror #26
sri v16.2d,v5.2d,#28
eor x1,x27,x1,ror #32
eor x4,x28,x4,ror #38
eor v11.16b,v11.16b,v25.16b
bic x26,x7,x6,ror #55
shl v5.2d,v3.2d,#28
bic x27,x8,x7,ror #42
bic x28,x9,x8,ror #11
eor v7.16b,v7.16b,v26.16b
eor x7,x28,x7,ror #53
sri v5.2d,v3.2d,#36
bic x28,x5,x9,ror #27
eor v10.16b,v10.16b,v30.16b
eor x8,x28,x8,ror #38
bic x28,x6,x5,ror #57
shl v3.2d,v18.2d,#21
eor x5,x26,x5,ror #48
eor v1.16b,v1.16b,v25.16b
eor x6,x27,x6,ror #33
eor x9,x28,x9,ror #20
sri v3.2d,v18.2d,#43
ldr x30,[x29,#16]
eor v6.16b,v6.16b,v25.16b
bic x26,x12,x11,ror #15
shl v18.2d,v17.2d,#15
bic x27,x13,x12,ror #48
bic x28,x14,x13,ror #18
eor v9.16b,v9.16b,v28.16b
eor x12,x28,x12,ror #2
sri v18.2d,v17.2d,#49
bic x28,x10,x14,ror #47
eor x13,x28,x13,ror #1
eor v22.16b,v22.16b,v26.16b
bic x28,x11,x10
shl v17.2d,v11.2d,#10
eor x10,x26,x10,ror #15
eor v14.16b,v14.16b,v28.16b
eor x11,x27,x11,ror #63
eor x14,x28,x14,ror #47
sri v17.2d,v11.2d,#54
eor x0,x0,x30,ror #14
eor v20.16b,v20.16b,v30.16b
bic x26,x17,x16,ror #38
bic x27,x19,x17
shl v11.2d,v7.2d,#6
bic x28,x20,x19,ror #37
eor v2.16b,v2.16b,v26.16b
eor x17,x28,x17,ror #37
sri v11.2d,v7.2d,#58
bic x28,x15,x20,ror #36
eor x19,x28,x19,ror #9
eor v12.16b,v12.16b,v26.16b
bic x28,x16,x15,ror #17
shl v7.2d,v10.2d,#3
eor x15,x26,x15,ror #55
eor x16,x27,x16,ror #38
eor v13.16b,v13.16b,v27.16b
eor x20,x28,x20,ror #53
sri v7.2d,v10.2d,#61
bic x26,x23,x22,ror #49
eor v19.16b,v19.16b,v28.16b
bic x27,x24,x23,ror #10
bic x28,x25,x24,ror #25
shl v10.2d,v1.2d,#1
eor x23,x28,x23,ror #35
eor v23.16b,v23.16b,v27.16b
bic x28,x21,x25,ror #55
eor x24,x28,x24,ror #16
sri v10.2d,v1.2d,#63
bic x28,x22,x21,ror #53
eor v15.16b,v15.16b,v30.16b
eor x21,x26,x21,ror #38
shl v1.2d,v6.2d,#44
eor x22,x27,x22,ror #59
eor x25,x28,x25,ror #44
eor v4.16b,v4.16b,v28.16b
str x1,[sp,#0]
sri v1.2d,v6.2d,#20
eor x26,x0,x5,ror #61
eor x27,x11,x16,ror #54
eor v24.16b,v24.16b,v28.16b
eor x28,x7,x23,ror #54
shl v6.2d,v9.2d,#20
eor x29,x24,x3,ror #57
eor x30,x14,x9,ror #53
eor v21.16b,v21.16b,v25.16b
eor x26,x26,x15,ror #54
sri v6.2d,v9.2d,#44
eor x27,x27,x1,ror #52
eor v0.16b,v0.16b,v30.16b
eor x28,x28,x2,ror #50
eor x29,x29,x13,ror #56
shl v9.2d,v22.2d,#61
eor x30,x30,x20,ror #29
sri v9.2d,v22.2d,#3
eor x26,x26,x10,ror #48
eor x27,x27,x22,ror #23
shl v22.2d,v14.2d,#39
eor x28,x28,x12,ror #38
bic v25.16b,v7.16b,v6.16b
eor x29,x29,x8,ror #38
sri v22.2d,v14.2d,#25
eor x30,x30,x4,ror #21
eor x26,x26,x21,ror #33
bic v26.16b,v8.16b,v7.16b
eor x27,x27,x6,ror #19
shl v14.2d,v20.2d,#18
eor x28,x28,x17,ror #9
eor x29,x29,x19,ror #38
bic v27.16b,v9.16b,v8.16b
eor x30,x30,x25,ror #19
sri v14.2d,v20.2d,#46
ror x26,x26,#50
bic v28.16b,v5.16b,v9.16b
ror x27,x27,#50
ror x28,x28,#58
shl v20.2d,v2.2d,#62
ror x29,x29,#57
bic v29.16b,v6.16b,v5.16b
ror x30,x30,#49
eor x1,x30,x27,ror #63
sri v20.2d,v2.2d,#2
eor x27,x27,x29,ror #63
eor v5.16b,v5.16b,v25.16b
eor x29,x29,x26,ror #63
shl v2.2d,v12.2d,#43
eor x26,x26,x28,ror #63
eor x28,x28,x30,ror #63
eor v6.16b,v6.16b,v26.16b
eor x0,x1,x0,ror #50
sri v2.2d,v12.2d,#21
mov x30,x1
eor x1,x26,x6,ror #5
eor v7.16b,v7.16b,v27.16b
eor x6,x29,x9,ror #38
shl v12.2d,v13.2d,#25
eor x9,x27,x23,ror #48
eor v8.16b,v8.16b,v28.16b
eor x23,x29,x14,ror #49
eor x14,x30,x21,ror #19
sri v12.2d,v13.2d,#39
eor x21,x27,x2,ror #44
eor v9.16b,v9.16b,v29.16b
eor x2,x27,x12,ror #32
eor x12,x28,x13,ror #49
shl v13.2d,v19.2d,#8
eor x13,x29,x20,ror #14
sri v13.2d,v19.2d,#56
eor x20,x28,x24,ror #57
shl v19.2d,v23.2d,#56
eor x24,x30,x15,ror #40
eor x15,x29,x4,ror #6
bic v25.16b,v12.16b,v11.16b
eor x4,x29,x25,ror #4
sri v19.2d,v23.2d,#8
eor x25,x26,x22,ror #9
eor x22,x28,x8,ror #31
bic v26.16b,v13.16b,v12.16b
eor x8,x26,x16,ror #40
shl v23.2d,v15.2d,#41
eor x16,x30,x5,ror #47
bic v27.16b,v14.16b,v13.16b
eor x5,x28,x3,ror #50
eor x3,x28,x19,ror #31
sri v23.2d,v15.2d,#23
eor x19,x27,x17,ror #3
bic v28.16b,v10.16b,v14.16b
eor x17,x26,x11,ror #50
eor x11,x27,x7,ror #58
shl v15.2d,v4.2d,#27
eor x7,x30,x10,ror #34
bic v29.16b,v11.16b,v10.16b
ldr x10,[sp,#0]
sri v15.2d,v4.2d,#37
eor x10,x26,x10,ror #38
ldr x29,[sp,#8]
eor v10.16b,v10.16b,v25.16b
bic x26,x2,x1,ror #63
shl v4.2d,v24.2d,#14
bic x27,x3,x2,ror #42
bic x28,x4,x3,ror #57
eor v11.16b,v11.16b,v26.16b
eor x2,x28,x2,ror #35
sri v4.2d,v24.2d,#50
bic x28,x0,x4,ror #50
eor x3,x28,x3,ror #43
eor v12.16b,v12.16b,v27.16b
bic x28,x1,x0,ror #44
shl v24.2d,v21.2d,#2
eor x0,x0,x26,ror #21
eor v13.16b,v13.16b,v28.16b
eor x1,x27,x1,ror #41
eor x4,x28,x4,ror #30
sri v24.2d,v21.2d,#62
bic x26,x7,x6,ror #47
eor v14.16b,v14.16b,v29.16b
bic x27,x8,x7,ror #42
bic x28,x9,x8,ror #16
shl v21.2d,v31.2d,#55
eor x7,x28,x7,ror #58
bic v25.16b,v17.16b,v16.16b
bic x28,x5,x9,ror #31
sri v21.2d,v31.2d,#9
eor x8,x28,x8,ror #47
bic x28,x6,x5,ror #56
bic v26.16b,v18.16b,v17.16b
eor x5,x26,x5,ror #39
bic v27.16b,v19.16b,v18.16b
eor x6,x27,x6,ror #25
eor x9,x28,x9,ror #23
bic v28.16b,v15.16b,v19.16b
ldr x30,[x29,#24]
bic v29.16b,v16.16b,v15.16b
bic x26,x12,x11,ror #19
eor v15.16b,v15.16b,v25.16b
bic x27,x13,x12,ror #47
bic x28,x14,x13,ror #10
eor v16.16b,v16.16b,v26.16b
eor x12,x28,x12,ror #57
eor v17.16b,v17.16b,v27.16b
bic x28,x10,x14,ror #47
eor x13,x28,x13,ror #57
eor v18.16b,v18.16b,v28.16b
bic x28,x11,x10,ror #5
eor v19.16b,v19.16b,v29.16b
eor x10,x26,x10,ror #24
bic v25.16b,v2.16b,v1.16b
eor x11,x27,x11,ror #2
eor x14,x28,x14,ror #52
bic v26.16b,v3.16b,v2.16b
eor x0,x0,x30
bic v27.16b,v4.16b,v3.16b
bic x26,x17,x16,ror #38
bic x27,x19,x17,ror #5
bic v28.16b,v0.16b,v4.16b
bic x28,x20,x19,ror #41
bic v29.16b,v1.16b,v0.16b
eor x17,x28,x17,ror #46
eor v0.16b,v0.16b,v25.16b
bic x28,x15,x20,ror #35
eor x19,x28,x19,ror #12
eor v1.16b,v1.16b,v26.16b
bic x28,x16,x15,ror #9
eor v2.16b,v2.16b,v27.16b
eor x15,x26,x15,ror #47
ldr q30,[x29,#48]
eor v3.16b,v3.16b,v28.16b
eor x16,x27,x16,ror #43
eor v4.16b,v4.16b,v29.16b
eor x20,x28,x20,ror #44
bic v25.16b,v22.16b,v21.16b
bic x26,x23,x22,ror #48
bic x27,x24,x23,ror #2
bic v26.16b,v23.16b,v22.16b
ldr x30,[x29,#64]
bic v27.16b,v24.16b,v23.16b
add x29,x29,#80
str x29,[sp,#8]
bic v28.16b,v20.16b,v24.16b
bic x28,x25,x24,ror #25
bic v29.16b,v21.16b,v20.16b
eor x23,x28,x23,ror #27
eor v20.16b,v20.16b,v25.16b
bic x28,x21,x25,ror #60
eor x24,x28,x24,ror #21
eor v21.16b,v21.16b,v26.16b
bic x28,x22,x21,ror #57
eor v22.16b,v22.16b,v27.16b
eor x21,x26,x21,ror #41
eor x22,x27,x22,ror #50
eor v23.16b,v23.16b,v28.16b
eor x25,x28,x25,ror #53
eor v24.16b,v24.16b,v29.16b
cmp x30,#1
eor v0.16b,v0.16b,v30.16b
b.lo 2b
ldp x26,x27,[sp,#24]
str x0,[x26,#16]
ror x1,x1,#43
str x1,[x26,#80]
ror x2,x2,#50
str x2,[x26,#144]
str x3,[x26,#208]
tbnz x27,#2,3f
ror x4,x4,#20
str x4,[x26,#272]
ror x5,x5,#61
str x5,[x26,#336]
ror x6,x6,#19
str x6,[x26,#400]
ror x7,x7,#3
str x7,[x26,#464]
ror x8,x8,#36
str x8,[x26,#528]
ror x9,x9,#44
str x9,[x26,#592]
ror x10,x10,#39
str x10,[x26,#656]
ror x11,x11,#56
str x11,[x26,#720]
ror x12,x12,#46
str x12,[x26,#784]
ror x13,x13,#63
str x13,[x26,#848]
ror x14,x14,#58
str x14,[x26,#912]
ror x15,x15,#54
str x15,[x26,#976]
ror x16,x16,#49
str x16,[x26,#1040]
ror x17,x17,#8
str x17,[x26,#1104]
ror x19,x19,#37
str x19,[x26,#1168]
ror x20,x20,#28
str x20,[x26,#1232]
ror x21,x21,#25
str x21,[x26,#1296]
ror x22,x22,#23
str x22,[x26,#1360]
ror x23,x23,#62
str x23,[x26,#1424]
ror x24,x24,#2
str x24,[x26,#1488]
ror x25,x25,#9
str x25,[x26,#1552]
3:
add x26,x26,#8
str x26,[sp,#24]
b.eq 1b
sub x26,x26,#16
str q0,[x26,#0]
str q1,[x26,#64]
str q2,[x26,#128]
str q3,[x26,#192]
tbnz x27,#2,4f
str q4,[x26,#256]
str q5,[x26,#320]
str q6,[x26,#384]
str q7,[x26,#448]
str q8,[x26,#512]
str q9,[x26,#576]
str q10,[x26,#640]
str q11,[x26,#704]
str q12,[x26,#768]
str q13,[x26,#832]
str q14,[x26,#896]
str q15,[x26,#960]
str q16,[x26,#1024]
str q17,[x26,#1088]
str q18,[x26,#1152]
str q19,[x26,#1216]
str q20,[x26,#1280]
str q21,[x26,#1344]
str q22,[x26,#1408]
str q23,[x26,#1472]
str q24,[x26,#1536]
4:
ldp x19,x20,[sp,#48]
ldp x21,x22,[sp,#64]
ldp x23,x24,[sp,#80]
ldp x25,x26,[sp,#96]
ldp x27,x28,[sp,#112]
ldp x29,x30,[sp,#128]
ldp d8,d9,[sp,#144]
ldp d10,d11,[sp,#160]
ldp d12,d13,[sp,#176]
ldp d14,d15,[sp,#192]
add sp,sp,#208
ret
.size keccak4_12,.-keccak4_12
.p2align 4
.Lkeccak4_12:
.quad 0x8000808b
.quad 0x800000000000008b
.quad 0x8000000000008089
.quad 0x8000000000008003
.quad 0x8000808b
.quad 0x8000808b
.quad 0x800000000000008b
.quad 0x800000000000008b
.quad 0x0
.quad 0x0
.quad 0x8000000000008002
.quad 0x8000000000000080
.quad 0x800a
.quad 0x800000008000000a
.quad 0x8000000000008089
.quad 0x8000000000008089
.quad 0x8000000000008003
.quad 0x8000000000008003
.quad 0x0
.quad 0x0
.quad 0x8000000080008081
.quad 0x8000000000008080
.quad 0x80000001
.quad 0x8000000080008008
.quad 0x8000000000008002
.quad 0x8000000000008002
.quad 0x8000000000000080
.quad 0x8000000000000080
.quad 0x1
.quad 0x0
.quad 0x8000808b
.quad 0x800000000000008b
.quad 0x8000000000008089
.quad 0x8000000000008003
.quad 0x800a
.quad 0x800a
.quad 0x800000008000000a
.quad 0x800000008000000a
.quad 0x0
.quad 0x0
.quad 0x8000000000008002
.quad 0x8000000000000080
.quad 0x800a
.quad 0x800000008000000a
.quad 0x8000000080008081
.quad 0x8000000080008081
.quad 0x8000000000008080
.quad 0x8000000000008080
.quad 0x0
.quad 0x0
.quad 0x8000000080008081
.quad 0x8000000000008080
.quad 0x80000001
.quad 0x8000000080008008
.quad 0x80000001
.quad 0x80000001
.quad 0x8000000080008008
.quad 0x8000000080008008
.quad 0x2
.quad 0x0
)");
