@ Written by blake3_fpu.py.
.syntax unified
.thumb
.fpu fpv4-sp-d16
.section .text.b3_compress,"ax"
.global b3_compress
.type b3_compress,%function
.thumb_func
b3_compress:
push {r0,r1,r4-r11,lr}
vldm r2,{s4-s19}
adr r12,3f
vldm r12,{s0-s3}
mov r8,r3
ldr r9,[sp,#44]
ldr r11,[sp,#48]
uxtb r10,r11
ubfx r11,r11,#8,#8
ldm r1,{r0-r7}
vmov r12,s4
vmov lr,s5
add r0,r12
add r0,r0,r4
eor r8,r0,r8
add r0,lr
vmov r12,s6
vmov lr,s7
add r1,r12
add r1,r1,r5
eor r9,r1,r9
add r1,lr
vmov r12,s8
vmov lr,s9
add r2,r12
add r2,r2,r6
eor r10,r2,r10
add r2,lr
vmov r12,s10
vmov lr,s11
add r3,r12
add r3,r3,r7
eor r11,r3,r11
add r3,lr
vmov r12,s0
add r12,r12,r8,ror #16
eor r4,r12,r4
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
vmov lr,s1
add lr,lr,r9,ror #16
eor r5,lr,r5
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
vmov s0,r12
vmov r12,s2
add r12,r12,r10,ror #16
eor r6,r12,r6
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
vmov s2,r12
vmov r12,s14
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
vmov r12,s15
add r1,r12
vmov r12,s3
add r12,r12,r11,ror #16
eor r7,r12,r7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
vmov s3,r12
vmov r12,s12
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
vmov r12,s13
add r0,r12
vmov r12,s16
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
vmov r12,s17
add r2,r12
vmov r12,s18
add r3,r12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
vmov r12,s19
add r3,r12
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
vmov r12,s2
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
vmov s2,r12
vmov r12,s6
add r0,r12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
vmov r12,s10
add r0,r12
vmov r12,s0
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
vmov s0,r12
vmov r12,s7
add r1,r12
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
vmov r12,s14
add r1,r12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
vmov r12,s11
add r2,r12
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
vmov r12,s4
add r2,r12
vmov r12,s8
add r3,r12
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
vmov r12,s17
add r3,r12
vmov r12,s2
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
vmov s2,r12
vmov r12,s16
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
vmov r12,s9
add r1,r12
vmov r12,s3
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
vmov s3,r12
vmov r12,s5
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
vmov r12,s15
add r0,r12
vmov r12,s13
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
vmov r12,s18
add r2,r12
vmov r12,s19
add r3,r12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
vmov r12,s12
add r3,r12
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
vmov r12,s2
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
vmov s2,r12
vmov r12,s7
add r0,r12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
vmov r12,s8
add r0,r12
vmov r12,s0
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
vmov s0,r12
vmov r12,s14
add r1,r12
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
vmov r12,s16
add r1,r12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
vmov r12,s17
add r2,r12
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
vmov r12,s6
add r2,r12
vmov r12,s11
add r3,r12
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
vmov r12,s18
add r3,r12
vmov r12,s2
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
vmov s2,r12
vmov r12,s13
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
vmov r12,s4
add r1,r12
vmov r12,s3
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
vmov s3,r12
vmov r12,s10
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
vmov r12,s9
add r0,r12
vmov r12,s15
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
vmov r12,s19
add r2,r12
vmov r12,s12
add r3,r12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
vmov r12,s5
add r3,r12
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
vmov r12,s2
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
vmov s2,r12
vmov r12,s14
add r0,r12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
vmov r12,s11
add r0,r12
vmov r12,s0
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
vmov s0,r12
vmov r12,s16
add r1,r12
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
vmov r12,s13
add r1,r12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
vmov r12,s18
add r2,r12
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
vmov r12,s7
add r2,r12
vmov r12,s17
add r3,r12
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
vmov r12,s19
add r3,r12
vmov r12,s2
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
vmov s2,r12
vmov r12,s15
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
vmov r12,s6
add r1,r12
vmov r12,s3
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
vmov s3,r12
vmov r12,s8
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
vmov r12,s4
add r0,r12
vmov r12,s9
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
vmov r12,s12
add r2,r12
vmov r12,s5
add r3,r12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
vmov r12,s10
add r3,r12
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
vmov r12,s2
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
vmov s2,r12
vmov r12,s16
add r0,r12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
vmov r12,s17
add r0,r12
vmov r12,s0
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
vmov s0,r12
vmov r12,s13
add r1,r12
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
vmov r12,s15
add r1,r12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
vmov r12,s19
add r2,r12
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
vmov r12,s14
add r2,r12
vmov r12,s18
add r3,r12
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
vmov r12,s12
add r3,r12
vmov r12,s2
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
vmov s2,r12
vmov r12,s9
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
vmov r12,s7
add r1,r12
vmov r12,s3
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
vmov s3,r12
vmov r12,s11
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
vmov r12,s6
add r0,r12
vmov r12,s4
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
vmov r12,s5
add r2,r12
vmov r12,s10
add r3,r12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
vmov r12,s8
add r3,r12
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
vmov r12,s2
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
vmov s2,r12
vmov r12,s13
add r0,r12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
vmov r12,s18
add r0,r12
vmov r12,s0
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
vmov s0,r12
vmov r12,s15
add r1,r12
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
vmov r12,s9
add r1,r12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
vmov r12,s12
add r2,r12
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
vmov r12,s16
add r2,r12
vmov r12,s19
add r3,r12
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
vmov r12,s5
add r3,r12
vmov r12,s2
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
vmov s2,r12
vmov r12,s4
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
vmov r12,s14
add r1,r12
vmov r12,s3
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
vmov s3,r12
vmov r12,s17
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
vmov r12,s7
add r0,r12
vmov r12,s6
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
vmov r12,s10
add r2,r12
vmov r12,s8
add r3,r12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
vmov r12,s11
add r3,r12
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
vmov r12,s2
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
vmov s2,r12
vmov r12,s15
add r0,r12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
vmov r12,s19
add r0,r12
vmov r12,s0
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
vmov s0,r12
vmov r12,s9
add r1,r12
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
vmov r12,s4
add r1,r12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
vmov r12,s5
add r2,r12
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
vmov r12,s13
add r2,r12
vmov r12,s12
add r3,r12
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
vmov r12,s10
add r3,r12
vmov r12,s2
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
vmov s2,r12
vmov r12,s6
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
vmov r12,s16
add r1,r12
vmov r12,s3
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
vmov s3,r12
vmov r12,s18
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
vmov r12,s14
add r0,r12
vmov r12,s7
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
vmov r12,s8
add r2,r12
vmov r12,s11
add r3,r12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
vmov r12,s17
add r3,r12
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
vmov r12,s2
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
vmov s2,r12
vmov r12,s0
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
eor r0,r12
eor r1,lr
vmov s0,r12
vmov s1,lr
vmov r12,s2
eor r2,r12
vmov r12,s3
eor r3,r12
eor r4,r4,r8,ror #1
ror r4,r4,#7
eor r5,r5,r9,ror #1
ror r5,r5,#7
eor r6,r6,r10,ror #1
ror r6,r6,#7
eor r7,r7,r11,ror #1
ror r7,r7,#7
ldr r12,[sp]
ldr lr,[sp,#48]
cmp lr,#0
bmi 1f
stm r12,{r0-r7}
add sp,#8
pop {r4-r11,pc}
1:ldr lr,[sp,#4]
vmov s4,s5,r0,r1
vmov s6,s7,r2,r3
vmov s8,s9,r4,r5
vmov s10,s11,r6,r7
ldm lr,{r0-r7}
eor r4,r4,r8,ror #8
vmov r8,s0
eor r0,r8
eor r5,r5,r9,ror #8
vmov r9,s1
eor r1,r9
eor r6,r6,r10,ror #8
vmov r10,s2
eor r2,r10
eor r7,r7,r11,ror #8
vmov r11,s3
eor r3,r11
vstm r12!,{s4-s11}
stm r12,{r0-r7}
add sp,#8
pop {r4-r11,pc}
.align 2
3:.word 0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a
.size b3_compress,.-b3_compress
.section .text.b3_short,"ax"
.global b3_short
.type b3_short,%function
.thumb_func
b3_short:
push {r0,r1,r4-r11,lr}
vldm r2,{s4-s19}
adr r12,3f
vldm r12,{s0-s3}
mov r8,r3
mov r9,#0
ldr r11,[sp,#44]
uxtb r10,r11
ubfx r11,r11,#8,#8
ldm r1,{r0-r7}
vmov r12,s4
vmov lr,s5
add r0,r12
add r0,r0,r4
eor r8,r0,r8
add r0,lr
vmov r12,s6
vmov lr,s7
add r1,r12
add r1,r1,r5
eor r9,r1,r9
add r1,lr
vmov r12,s8
vmov lr,s9
add r2,r12
add r2,r2,r6
eor r10,r2,r10
add r2,lr
vmov r12,s10
vmov lr,s11
add r3,r12
add r3,r3,r7
eor r11,r3,r11
add r3,lr
vmov r12,s0
add r12,r12,r8,ror #16
eor r4,r12,r4
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
vmov lr,s1
add lr,lr,r9,ror #16
eor r5,lr,r5
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
vmov s0,r12
vmov r12,s2
add r12,r12,r10,ror #16
eor r6,r12,r6
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
vmov s2,r12
vmov r12,s14
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
vmov r12,s15
add r1,r12
vmov r12,s3
add r12,r12,r11,ror #16
eor r7,r12,r7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
vmov s3,r12
vmov r12,s12
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
vmov r12,s13
add r0,r12
vmov r12,s16
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
vmov r12,s17
add r2,r12
vmov r12,s18
add r3,r12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
vmov r12,s19
add r3,r12
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
vmov r12,s2
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
vmov s2,r12
vmov r12,s6
add r0,r12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
vmov r12,s10
add r0,r12
vmov r12,s0
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
vmov s0,r12
vmov r12,s7
add r1,r12
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
vmov r12,s14
add r1,r12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
vmov r12,s11
add r2,r12
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
vmov r12,s4
add r2,r12
vmov r12,s8
add r3,r12
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
vmov r12,s17
add r3,r12
vmov r12,s2
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
vmov s2,r12
vmov r12,s16
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
vmov r12,s9
add r1,r12
vmov r12,s3
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
vmov s3,r12
vmov r12,s5
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
vmov r12,s15
add r0,r12
vmov r12,s13
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
vmov r12,s18
add r2,r12
vmov r12,s19
add r3,r12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
vmov r12,s12
add r3,r12
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
vmov r12,s2
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
vmov s2,r12
vmov r12,s7
add r0,r12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
vmov r12,s8
add r0,r12
vmov r12,s0
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
vmov s0,r12
vmov r12,s14
add r1,r12
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
vmov r12,s16
add r1,r12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
vmov r12,s17
add r2,r12
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
vmov r12,s6
add r2,r12
vmov r12,s11
add r3,r12
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
vmov r12,s18
add r3,r12
vmov r12,s2
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
vmov s2,r12
vmov r12,s13
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
vmov r12,s4
add r1,r12
vmov r12,s3
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
vmov s3,r12
vmov r12,s10
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
vmov r12,s9
add r0,r12
vmov r12,s15
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
vmov r12,s19
add r2,r12
vmov r12,s12
add r3,r12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
vmov r12,s5
add r3,r12
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
vmov r12,s2
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
vmov s2,r12
vmov r12,s14
add r0,r12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
vmov r12,s11
add r0,r12
vmov r12,s0
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
vmov s0,r12
vmov r12,s16
add r1,r12
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
vmov r12,s13
add r1,r12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
vmov r12,s18
add r2,r12
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
vmov r12,s7
add r2,r12
vmov r12,s17
add r3,r12
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
vmov r12,s19
add r3,r12
vmov r12,s2
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
vmov s2,r12
vmov r12,s15
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
vmov r12,s6
add r1,r12
vmov r12,s3
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
vmov s3,r12
vmov r12,s8
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
vmov r12,s4
add r0,r12
vmov r12,s9
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
vmov r12,s12
add r2,r12
vmov r12,s5
add r3,r12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
vmov r12,s10
add r3,r12
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
vmov r12,s2
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
vmov s2,r12
vmov r12,s16
add r0,r12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
vmov r12,s17
add r0,r12
vmov r12,s0
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
vmov s0,r12
vmov r12,s13
add r1,r12
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
vmov r12,s15
add r1,r12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
vmov r12,s19
add r2,r12
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
vmov r12,s14
add r2,r12
vmov r12,s18
add r3,r12
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
vmov r12,s12
add r3,r12
vmov r12,s2
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
vmov s2,r12
vmov r12,s9
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
vmov r12,s7
add r1,r12
vmov r12,s3
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
vmov s3,r12
vmov r12,s11
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
vmov r12,s6
add r0,r12
vmov r12,s4
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
vmov r12,s5
add r2,r12
vmov r12,s10
add r3,r12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
vmov r12,s8
add r3,r12
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
vmov r12,s2
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
vmov s2,r12
vmov r12,s13
add r0,r12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
vmov r12,s18
add r0,r12
vmov r12,s0
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
vmov s0,r12
vmov r12,s15
add r1,r12
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
vmov r12,s9
add r1,r12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
vmov r12,s12
add r2,r12
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
vmov r12,s16
add r2,r12
vmov r12,s19
add r3,r12
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
vmov r12,s5
add r3,r12
vmov r12,s2
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
vmov s2,r12
vmov r12,s4
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
vmov r12,s14
add r1,r12
vmov r12,s3
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
vmov s3,r12
vmov r12,s17
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
vmov r12,s7
add r0,r12
vmov r12,s6
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
vmov r12,s10
add r2,r12
vmov r12,s8
add r3,r12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
vmov r12,s11
add r3,r12
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
vmov r12,s2
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
vmov s2,r12
vmov r12,s15
add r0,r12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
vmov r12,s19
add r0,r12
vmov r12,s0
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
vmov s0,r12
vmov r12,s9
add r1,r12
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
vmov r12,s4
add r1,r12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
vmov r12,s5
add r2,r12
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
vmov r12,s13
add r2,r12
vmov r12,s12
add r3,r12
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
vmov r12,s10
add r3,r12
vmov r12,s2
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
vmov s2,r12
vmov r12,s6
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
vmov r12,s16
add r1,r12
vmov r12,s3
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
vmov s3,r12
vmov r12,s18
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
vmov r12,s14
add r0,r12
vmov r12,s7
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
vmov r12,s8
add r2,r12
vmov r12,s11
add r3,r12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
vmov r12,s17
add r3,r12
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
vmov r12,s2
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
vmov s2,r12
vmov r12,s0
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
eor r0,r12
eor r1,lr
vmov s0,r12
vmov s1,lr
vmov r12,s2
eor r2,r12
vmov r12,s3
eor r3,r12
eor r4,r4,r8,ror #1
ror r4,r4,#7
eor r5,r5,r9,ror #1
ror r5,r5,#7
eor r6,r6,r10,ror #1
ror r6,r6,#7
eor r7,r7,r11,ror #1
ror r7,r7,#7
ldr r12,[sp]
ldr lr,[sp,#44]
cmp lr,#0
bmi 1f
stm r12,{r0-r7}
add sp,#8
pop {r4-r11,pc}
1:ldr lr,[sp,#4]
vmov s4,s5,r0,r1
vmov s6,s7,r2,r3
vmov s8,s9,r4,r5
vmov s10,s11,r6,r7
ldm lr,{r0-r7}
eor r4,r4,r8,ror #8
vmov r8,s0
eor r0,r8
eor r5,r5,r9,ror #8
vmov r9,s1
eor r1,r9
eor r6,r6,r10,ror #8
vmov r10,s2
eor r2,r10
eor r7,r7,r11,ror #8
vmov r11,s3
eor r3,r11
vstm r12!,{s4-s11}
stm r12,{r0-r7}
add sp,#8
pop {r4-r11,pc}
.align 2
3:.word 0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a
.size b3_short,.-b3_short
