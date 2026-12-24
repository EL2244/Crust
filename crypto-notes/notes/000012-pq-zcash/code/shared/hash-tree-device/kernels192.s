@ Written by kernels.py.
.syntax unified
.thumb
.fpu fpv4-sp-d16
.section .text.b3_chain0,"ax"
.global b3_chain0
.type b3_chain0,%function
.thumb_func
b3_chain0:
push {r0,r4-r11,lr}
sub sp,#96
str r3,[sp,#52]
add lr,sp,#28
ldm r0,{r4-r9}
stm lr!,{r4-r9}
movs r4,#76
mla r2,r2,r4,r1
str r2,[sp,#60]
1:add r2,r1,r4
str r2,[sp,#56]
add lr,sp,#4
ldm r1!,{r4-r9}
stm lr!,{r4-r9}
ldm r1,{r0-r11,r12}
ldr lr,[sp,#28]
add r2,lr
eor r10,r2,r10
ldr lr,[sp,#32]
add r2,lr
add r12,r12,r10,ror #16
eor r6,r12,r6
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#0]
ldr r12,[sp,#36]
ldr lr,[sp,#40]
add r3,r12
eor r11,r3,r11
add r3,lr
ldr r12,[sp,#12]
ldr lr,[sp,#52]
add r1,lr
add r1,r1,r6,ror #7
eor r8,r1,r8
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
add r2,r2,r7,ror #7
eor r9,r2,r9
add r3,r3,r4
eor r10,r3,r10,ror #8
str r12,[sp,#12]
ldr r12,[sp,#44]
ldr lr,[sp,#48]
add r0,r12
eor r11,r0,r11,ror #8
add r0,lr
ldr r12,[sp,#0]
ldr lr,[sp,#4]
add r12,r12,r11,ror #16
eor r5,r12,r5
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
add lr,lr,r9,ror #16
eor r7,lr,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add lr,lr,r9,ror #8
eor r7,lr,r7,ror #12
str lr,[sp,#4]
ldr lr,[sp,#52]
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
add r1,lr
ldr lr,[sp,#8]
add lr,lr,r10,ror #16
eor r4,lr,r4
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#8]
ldr lr,[sp,#40]
add r2,lr
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
ldr lr,[sp,#16]
add r2,lr
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#0]
ldr r12,[sp,#24]
ldr lr,[sp,#36]
add r0,r12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add r0,lr
ldr r12,[sp,#4]
ldr lr,[sp,#28]
add r3,lr
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
ldr lr,[sp,#32]
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add r1,lr
ldr lr,[sp,#12]
add lr,lr,r11,ror #16
eor r7,lr,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add lr,lr,r11,ror #8
eor r7,lr,r7,ror #12
add lr,lr,r8,ror #16
eor r6,lr,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add lr,lr,r8,ror #8
eor r6,lr,r6,ror #12
str lr,[sp,#12]
ldr lr,[sp,#48]
add r2,lr
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
ldr lr,[sp,#0]
str r12,[sp,#4]
ldr r12,[sp,#20]
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
add lr,lr,r11,ror #16
eor r5,lr,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add lr,lr,r11,ror #8
eor r5,lr,r5,ror #12
ldr r12,[sp,#44]
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
add r3,r12
ldr r12,[sp,#52]
add r1,r12
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
ldr r12,[sp,#8]
add r12,r12,r10,ror #16
eor r4,r12,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add r12,r12,r10,ror #8
eor r4,r12,r4,ror #12
add r12,r12,r9,ror #16
eor r5,r12,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#8]
ldr r12,[sp,#24]
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
add r2,r12
add lr,lr,r10,ror #16
eor r6,lr,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add lr,lr,r10,ror #8
eor r6,lr,r6,ror #12
ldr r12,[sp,#12]
str lr,[sp,#0]
ldr lr,[sp,#40]
add r3,lr
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
ldr lr,[sp,#28]
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add r0,lr
ldr lr,[sp,#4]
add lr,lr,r8,ror #16
eor r4,lr,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add lr,lr,r8,ror #8
eor r4,lr,r4,ror #12
add lr,lr,r9,ror #16
eor r7,lr,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add lr,lr,r9,ror #8
eor r7,lr,r7,ror #12
str lr,[sp,#4]
ldr lr,[sp,#48]
add r1,lr
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
ldr lr,[sp,#16]
add r1,lr
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#12]
ldr r12,[sp,#36]
ldr lr,[sp,#32]
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
add r0,lr
ldr r12,[sp,#44]
ldr lr,[sp,#20]
add r3,r12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
add r3,lr
ldr r12,[sp,#0]
ldr lr,[sp,#8]
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
str r12,[sp,#0]
ldr r12,[sp,#48]
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
add r1,r12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#8]
ldr r12,[sp,#52]
ldr lr,[sp,#40]
add r0,r12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add r0,lr
ldr r12,[sp,#4]
ldr lr,[sp,#12]
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
add lr,lr,r11,ror #16
eor r7,lr,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add lr,lr,r11,ror #8
eor r7,lr,r7,ror #12
str r12,[sp,#4]
ldr r12,[sp,#24]
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add r1,r12
add lr,lr,r8,ror #16
eor r6,lr,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add lr,lr,r8,ror #8
eor r6,lr,r6,ror #12
str lr,[sp,#12]
ldr r12,[sp,#28]
ldr lr,[sp,#16]
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
add r0,lr
ldr r12,[sp,#32]
ldr lr,[sp,#44]
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r2,lr
ldr r12,[sp,#20]
ldr lr,[sp,#36]
add r3,r12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
add r3,lr
ldr r12,[sp,#0]
ldr lr,[sp,#8]
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
str r12,[sp,#0]
ldr r12,[sp,#4]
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
str r12,[sp,#4]
ldr r12,[sp,#48]
add r1,r12
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
ldr r12,[sp,#12]
str lr,[sp,#8]
ldr lr,[sp,#44]
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
add r3,lr
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#12]
ldr r12,[sp,#40]
ldr lr,[sp,#24]
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
add r0,lr
ldr r12,[sp,#0]
ldr lr,[sp,#52]
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
add r2,lr
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#0]
ldr r12,[sp,#16]
ldr lr,[sp,#20]
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r2,lr
ldr r12,[sp,#36]
ldr lr,[sp,#28]
add r3,r12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
add r3,lr
ldr r12,[sp,#4]
ldr lr,[sp,#8]
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
str lr,[sp,#8]
ldr lr,[sp,#32]
add r1,lr
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
ldr lr,[sp,#20]
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
add r3,lr
ldr lr,[sp,#12]
add lr,lr,r8,ror #16
eor r6,lr,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add lr,lr,r8,ror #8
eor r6,lr,r6,ror #12
add lr,lr,r11,ror #16
eor r7,lr,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add lr,lr,r11,ror #8
eor r7,lr,r7,ror #12
str lr,[sp,#12]
ldr lr,[sp,#48]
add r0,lr
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
ldr lr,[sp,#8]
str r12,[sp,#4]
ldr r12,[sp,#32]
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
add r1,r12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
ldr r12,[sp,#44]
add r2,r12
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
ldr r12,[sp,#0]
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#0]
ldr r12,[sp,#28]
add r3,r12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
ldr r12,[sp,#40]
add r3,r12
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
str lr,[sp,#8]
ldr r12,[sp,#16]
ldr lr,[sp,#52]
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add r1,lr
ldr r12,[sp,#24]
ldr lr,[sp,#36]
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r2,lr
ldr r12,[sp,#12]
ldr lr,[sp,#4]
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
add lr,lr,r9,ror #16
eor r7,lr,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add lr,lr,r9,ror #8
eor r7,lr,r7,ror #12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add lr,lr,r8,ror #16
eor r4,lr,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add lr,lr,r8,ror #8
eor r4,lr,r4,ror #12
str lr,[sp,#4]
ldr lr,[sp,#44]
add r3,lr
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
ldr lr,[sp,#36]
add r3,lr
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#12]
ldr r12,[sp,#32]
ldr lr,[sp,#16]
add r1,r12
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
add r1,lr
ldr r12,[sp,#8]
ldr lr,[sp,#20]
add r2,lr
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
ldr lr,[sp,#48]
add r2,lr
add r12,r12,r9,ror #16
eor r5,r12,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
ldr lr,[sp,#52]
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
add r0,lr
ldr lr,[sp,#0]
add lr,lr,r10,ror #16
eor r6,lr,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add lr,lr,r10,ror #8
eor r6,lr,r6,ror #12
add lr,lr,r11,ror #16
eor r5,lr,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add lr,lr,r11,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#0]
ldr lr,[sp,#40]
add r3,lr
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
add r12,r12,r10,ror #16
eor r4,r12,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add r12,r12,r10,ror #8
eor r4,r12,r4,ror #12
ldr lr,[sp,#12]
str r12,[sp,#8]
ldr r12,[sp,#24]
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add lr,lr,r8,ror #16
eor r6,lr,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add lr,lr,r8,ror #8
ldr r12,[sp,#28]
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r2,r12
ldr r12,[sp,#4]
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r0,r12
eor r3,lr
ldr r12,[sp,#8]
eor r1,r12
ldr r12,[sp,#0]
eor r2,r12
eor r4,r4,r8,ror #1
ror r4,r4,#7
eor r5,r5,r9,ror #1
ror r5,r5,#7
ldrd r12,lr,[sp,#56]
cmp r12,lr
beq 2f
strd r0,r1,[sp,#28]
strd r2,r3,[sp,#36]
strd r4,r5,[sp,#44]
mov r1,r12
movs r4,#76
b 1b
2:ldr r12,[sp,#96]
stm r12,{r0-r5}
add sp,#96
pop {r0,r4-r11,pc}
.size b3_chain0,.-b3_chain0
.section .text.b3_chain1,"ax"
.global b3_chain1
.type b3_chain1,%function
.thumb_func
b3_chain1:
push {r0,r4-r11,lr}
sub sp,#96
str r3,[sp,#52]
add lr,sp,#28
ldm r0,{r4-r9}
stm lr!,{r4-r9}
movs r4,#76
mla r2,r2,r4,r1
str r2,[sp,#60]
1:add r2,r1,r4
str r2,[sp,#56]
add lr,sp,#4
ldm r1!,{r4-r9}
stm lr!,{r4-r9}
ldm r1,{r0-r11,r12}
ldr lr,[sp,#28]
add r2,lr
eor r10,r2,r10
ldr lr,[sp,#32]
add r2,lr
add r12,r12,r10,ror #16
eor r6,r12,r6
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#0]
ldr r12,[sp,#36]
ldr lr,[sp,#40]
add r3,r12
eor r11,r3,r11
add r3,lr
ldr r12,[sp,#12]
ldr lr,[sp,#52]
add r1,r1,r6,ror #7
eor r8,r1,r8
add r1,lr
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
add r2,r2,r7,ror #7
eor r9,r2,r9
add r3,r3,r4
eor r10,r3,r10,ror #8
str r12,[sp,#12]
ldr r12,[sp,#44]
ldr lr,[sp,#48]
add r0,r12
eor r11,r0,r11,ror #8
add r0,lr
ldr r12,[sp,#0]
ldr lr,[sp,#4]
add r12,r12,r11,ror #16
eor r5,r12,r5
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
add lr,lr,r9,ror #16
eor r7,lr,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add lr,lr,r9,ror #8
eor r7,lr,r7,ror #12
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
str lr,[sp,#4]
ldr lr,[sp,#8]
add lr,lr,r10,ror #16
eor r4,lr,r4
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#8]
ldr lr,[sp,#40]
add r2,lr
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
ldr lr,[sp,#16]
add r2,lr
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#0]
ldr r12,[sp,#24]
ldr lr,[sp,#36]
add r0,r12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add r0,lr
ldr r12,[sp,#4]
ldr lr,[sp,#28]
add r3,lr
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
ldr lr,[sp,#32]
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add r1,lr
ldr lr,[sp,#12]
add lr,lr,r11,ror #16
eor r7,lr,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add lr,lr,r11,ror #8
eor r7,lr,r7,ror #12
add lr,lr,r8,ror #16
eor r6,lr,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add lr,lr,r8,ror #8
eor r6,lr,r6,ror #12
str lr,[sp,#12]
ldr lr,[sp,#48]
add r2,lr
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#4]
ldr r12,[sp,#20]
ldr lr,[sp,#52]
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
add r0,lr
ldr r12,[sp,#0]
ldr lr,[sp,#44]
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
add r3,lr
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
ldr lr,[sp,#8]
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#8]
ldr lr,[sp,#24]
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
add r2,lr
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
ldr lr,[sp,#4]
str r12,[sp,#0]
ldr r12,[sp,#28]
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add r0,r12
add lr,lr,r8,ror #16
eor r4,lr,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add lr,lr,r8,ror #8
eor r4,lr,r4,ror #12
str lr,[sp,#4]
ldr r12,[sp,#48]
ldr lr,[sp,#16]
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add r1,lr
ldr r12,[sp,#12]
ldr lr,[sp,#40]
add r3,lr
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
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
str r12,[sp,#12]
ldr r12,[sp,#44]
ldr lr,[sp,#20]
add r3,r12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
add r3,lr
ldr r12,[sp,#8]
ldr lr,[sp,#52]
add r2,lr
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r12,r12,r10,ror #16
eor r4,r12,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add r12,r12,r10,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#8]
ldr r12,[sp,#36]
ldr lr,[sp,#32]
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
add r0,lr
ldr r12,[sp,#0]
ldr lr,[sp,#4]
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
add lr,lr,r9,ror #16
eor r7,lr,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add lr,lr,r9,ror #8
eor r7,lr,r7,ror #12
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
str r12,[sp,#0]
ldr r12,[sp,#40]
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add r0,r12
add lr,lr,r8,ror #16
eor r4,lr,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add lr,lr,r8,ror #8
eor r4,lr,r4,ror #12
ldr r12,[sp,#8]
str lr,[sp,#4]
ldr lr,[sp,#48]
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
add r1,lr
add r12,r12,r9,ror #16
eor r5,r12,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
ldr lr,[sp,#52]
add r1,lr
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
ldr lr,[sp,#24]
add r1,lr
ldr lr,[sp,#12]
add lr,lr,r11,ror #16
eor r7,lr,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add lr,lr,r11,ror #8
eor r7,lr,r7,ror #12
add lr,lr,r8,ror #16
eor r6,lr,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add lr,lr,r8,ror #8
eor r6,lr,r6,ror #12
str lr,[sp,#12]
ldr lr,[sp,#20]
add r3,lr
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
ldr lr,[sp,#36]
add r3,lr
add r12,r12,r10,ror #16
eor r4,r12,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add r12,r12,r10,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#8]
ldr r12,[sp,#28]
ldr lr,[sp,#16]
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
add r0,lr
ldr r12,[sp,#32]
ldr lr,[sp,#44]
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r2,lr
ldr r12,[sp,#0]
ldr lr,[sp,#4]
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
add lr,lr,r9,ror #16
eor r7,lr,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add lr,lr,r9,ror #8
eor r7,lr,r7,ror #12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add lr,lr,r8,ror #16
eor r4,lr,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add lr,lr,r8,ror #8
eor r4,lr,r4,ror #12
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#0]
str lr,[sp,#4]
ldr r12,[sp,#48]
ldr lr,[sp,#52]
add r1,r12
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
add r1,lr
ldr r12,[sp,#8]
ldr lr,[sp,#44]
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
add r3,lr
add r12,r12,r9,ror #16
eor r5,r12,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
ldr lr,[sp,#12]
str r12,[sp,#8]
ldr r12,[sp,#32]
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add lr,lr,r11,ror #16
eor r7,lr,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add lr,lr,r11,ror #8
eor r7,lr,r7,ror #12
add lr,lr,r8,ror #16
eor r6,lr,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add lr,lr,r8,ror #8
eor r6,lr,r6,ror #12
str lr,[sp,#12]
ldr r12,[sp,#40]
ldr lr,[sp,#24]
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
add r0,lr
ldr r12,[sp,#16]
ldr lr,[sp,#20]
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r2,lr
ldr r12,[sp,#36]
ldr lr,[sp,#28]
add r3,r12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
add r3,lr
ldr r12,[sp,#0]
ldr lr,[sp,#8]
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
str r12,[sp,#0]
ldr r12,[sp,#48]
add r0,r12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
ldr r12,[sp,#4]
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
str r12,[sp,#4]
ldr r12,[sp,#52]
add r1,r12
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
ldr r12,[sp,#32]
add r1,r12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
ldr r12,[sp,#12]
str lr,[sp,#8]
ldr lr,[sp,#20]
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
add r3,lr
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
ldr lr,[sp,#44]
add r2,lr
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
ldr lr,[sp,#0]
add lr,lr,r10,ror #16
eor r6,lr,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add lr,lr,r10,ror #8
eor r6,lr,r6,ror #12
add lr,lr,r11,ror #16
eor r5,lr,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add lr,lr,r11,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#0]
ldr lr,[sp,#16]
add r1,lr
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#12]
ldr r12,[sp,#24]
ldr lr,[sp,#36]
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r2,lr
ldr r12,[sp,#8]
ldr lr,[sp,#28]
add r3,lr
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
ldr lr,[sp,#40]
add r3,lr
add r12,r12,r10,ror #16
eor r4,r12,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add r12,r12,r10,ror #8
eor r4,r12,r4,ror #12
ldr lr,[sp,#52]
add r0,lr
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
ldr lr,[sp,#4]
add lr,lr,r9,ror #16
eor r7,lr,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add lr,lr,r9,ror #8
eor r7,lr,r7,ror #12
add lr,lr,r8,ror #16
eor r4,lr,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add lr,lr,r8,ror #8
eor r4,lr,r4,ror #12
str lr,[sp,#4]
ldr lr,[sp,#32]
add r1,lr
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
ldr lr,[sp,#16]
add r1,lr
add r12,r12,r9,ror #16
eor r5,r12,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#8]
ldr r12,[sp,#20]
ldr lr,[sp,#48]
add r2,r12
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
add r2,lr
ldr r12,[sp,#44]
ldr lr,[sp,#36]
add r3,r12
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
add r3,lr
ldr r12,[sp,#0]
ldr lr,[sp,#12]
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
add lr,lr,r11,ror #16
eor r7,lr,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add lr,lr,r11,ror #8
eor r7,lr,r7,ror #12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#0]
ldr r12,[sp,#24]
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add lr,lr,r8,ror #16
eor r6,lr,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add lr,lr,r8,ror #8
ldr r12,[sp,#4]
str lr,[sp,#12]
ldr lr,[sp,#28]
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r2,lr
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
ldr lr,[sp,#40]
add r3,lr
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
ldr lr,[sp,#8]
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
eor r0,r12
eor r1,lr
ldr r12,[sp,#0]
eor r2,r12
ldr r12,[sp,#12]
eor r3,r12
eor r4,r4,r8,ror #1
ror r4,r4,#7
eor r5,r5,r9,ror #1
ror r5,r5,#7
ldrd r12,lr,[sp,#56]
cmp r12,lr
beq 2f
strd r0,r1,[sp,#28]
strd r2,r3,[sp,#36]
strd r4,r5,[sp,#44]
mov r1,r12
movs r4,#76
b 1b
2:ldr r12,[sp,#96]
stm r12,{r0-r5}
add sp,#96
pop {r0,r4-r11,pc}
.size b3_chain1,.-b3_chain1
.section .text.b3_chain2,"ax"
.global b3_chain2
.type b3_chain2,%function
.thumb_func
b3_chain2:
push {r0,r4-r11,lr}
sub sp,#96
str r3,[sp,#52]
add lr,sp,#28
ldm r0,{r4-r9}
stm lr!,{r4-r9}
movs r4,#76
mla r2,r2,r4,r1
str r2,[sp,#60]
1:add r2,r1,r4
str r2,[sp,#56]
add lr,sp,#4
ldm r1!,{r4-r9}
stm lr!,{r4-r9}
ldm r1,{r0-r11,r12}
ldr lr,[sp,#28]
add r2,lr
eor r10,r2,r10
ldr lr,[sp,#32]
add r2,lr
add r12,r12,r10,ror #16
eor r6,r12,r6
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
add r1,r1,r6,ror #7
eor r8,r1,r8
ldr lr,[sp,#12]
str r12,[sp,#0]
ldr r12,[sp,#36]
add r3,r12
eor r11,r3,r11
ldr r12,[sp,#40]
add r3,r12
add lr,lr,r11,ror #16
eor r7,lr,r7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add lr,lr,r11,ror #8
eor r7,lr,r7,ror #12
add lr,lr,r8,ror #16
eor r6,lr,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add lr,lr,r8,ror #8
eor r6,lr,r6,ror #12
add r3,r3,r4
eor r10,r3,r10,ror #8
ldr r12,[sp,#4]
str lr,[sp,#12]
ldr lr,[sp,#52]
add r2,lr
add r2,r2,r7,ror #7
eor r9,r2,r9
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#4]
ldr r12,[sp,#44]
ldr lr,[sp,#48]
add r0,r12
eor r11,r0,r11,ror #8
add r0,lr
ldr r12,[sp,#0]
ldr lr,[sp,#8]
add r12,r12,r11,ror #16
eor r5,r12,r5
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
add lr,lr,r10,ror #16
eor r4,lr,r4
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#8]
ldr lr,[sp,#40]
add r2,lr
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
ldr lr,[sp,#16]
add r2,lr
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#0]
ldr r12,[sp,#24]
ldr lr,[sp,#36]
add r0,r12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add r0,lr
ldr r12,[sp,#12]
ldr lr,[sp,#28]
add r3,lr
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
ldr lr,[sp,#48]
add r2,lr
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
ldr lr,[sp,#4]
add lr,lr,r8,ror #16
eor r4,lr,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add lr,lr,r8,ror #8
eor r4,lr,r4,ror #12
add lr,lr,r9,ror #16
eor r7,lr,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add lr,lr,r9,ror #8
eor r7,lr,r7,ror #12
str lr,[sp,#4]
ldr lr,[sp,#52]
add r1,lr
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
ldr lr,[sp,#32]
add r1,lr
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
ldr lr,[sp,#0]
str r12,[sp,#12]
ldr r12,[sp,#20]
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
add lr,lr,r11,ror #16
eor r5,lr,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add lr,lr,r11,ror #8
eor r5,lr,r5,ror #12
ldr r12,[sp,#44]
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
add r3,r12
ldr r12,[sp,#52]
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
add r1,r12
ldr r12,[sp,#8]
add r12,r12,r10,ror #16
eor r4,r12,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add r12,r12,r10,ror #8
eor r4,r12,r4,ror #12
add r12,r12,r9,ror #16
eor r5,r12,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#8]
ldr r12,[sp,#24]
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
add r2,r12
add lr,lr,r10,ror #16
eor r6,lr,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add lr,lr,r10,ror #8
eor r6,lr,r6,ror #12
ldr r12,[sp,#12]
str lr,[sp,#0]
ldr lr,[sp,#40]
add r3,lr
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
ldr lr,[sp,#28]
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add r0,lr
ldr lr,[sp,#4]
add lr,lr,r8,ror #16
eor r4,lr,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add lr,lr,r8,ror #8
eor r4,lr,r4,ror #12
add lr,lr,r9,ror #16
eor r7,lr,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add lr,lr,r9,ror #8
eor r7,lr,r7,ror #12
str lr,[sp,#4]
ldr lr,[sp,#48]
add r1,lr
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
ldr lr,[sp,#16]
add r1,lr
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#12]
ldr r12,[sp,#36]
ldr lr,[sp,#32]
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
add r0,lr
ldr r12,[sp,#44]
ldr lr,[sp,#20]
add r3,r12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
add r3,lr
ldr r12,[sp,#0]
ldr lr,[sp,#8]
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
str r12,[sp,#0]
ldr r12,[sp,#52]
add r1,r12
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
ldr r12,[sp,#48]
add r1,r12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
ldr r12,[sp,#4]
str lr,[sp,#8]
ldr lr,[sp,#40]
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add r0,lr
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
ldr lr,[sp,#24]
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add r1,lr
ldr lr,[sp,#12]
add lr,lr,r11,ror #16
eor r7,lr,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add lr,lr,r11,ror #8
eor r7,lr,r7,ror #12
add lr,lr,r8,ror #16
eor r6,lr,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add lr,lr,r8,ror #8
eor r6,lr,r6,ror #12
str lr,[sp,#12]
ldr lr,[sp,#32]
add r2,lr
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
ldr lr,[sp,#44]
add r2,lr
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#4]
ldr r12,[sp,#28]
ldr lr,[sp,#16]
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
add r0,lr
ldr r12,[sp,#20]
ldr lr,[sp,#36]
add r3,r12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
add r3,lr
ldr r12,[sp,#0]
ldr lr,[sp,#8]
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#0]
ldr r12,[sp,#48]
add r1,r12
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
ldr r12,[sp,#4]
str lr,[sp,#8]
ldr lr,[sp,#52]
add r0,lr
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
ldr lr,[sp,#12]
str r12,[sp,#4]
ldr r12,[sp,#44]
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
add r3,r12
add lr,lr,r11,ror #16
eor r7,lr,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add lr,lr,r11,ror #8
eor r7,lr,r7,ror #12
ldr r12,[sp,#32]
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add lr,lr,r8,ror #16
eor r6,lr,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add lr,lr,r8,ror #8
eor r6,lr,r6,ror #12
str lr,[sp,#12]
ldr r12,[sp,#40]
ldr lr,[sp,#24]
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
add r0,lr
ldr r12,[sp,#16]
ldr lr,[sp,#20]
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r2,lr
ldr r12,[sp,#36]
ldr lr,[sp,#28]
add r3,r12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
add r3,lr
ldr r12,[sp,#0]
ldr lr,[sp,#4]
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
add lr,lr,r9,ror #16
eor r7,lr,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add lr,lr,r9,ror #8
eor r7,lr,r7,ror #12
str r12,[sp,#0]
ldr r12,[sp,#32]
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
add r1,r12
ldr r12,[sp,#8]
add r12,r12,r10,ror #16
eor r4,r12,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add r12,r12,r10,ror #8
eor r4,r12,r4,ror #12
add r12,r12,r9,ror #16
eor r5,r12,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#8]
ldr r12,[sp,#48]
add r0,r12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add lr,lr,r8,ror #16
eor r4,lr,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add lr,lr,r8,ror #8
eor r4,lr,r4,ror #12
str lr,[sp,#4]
ldr r12,[sp,#44]
ldr lr,[sp,#52]
add r2,r12
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
add r2,lr
ldr r12,[sp,#12]
ldr lr,[sp,#20]
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
add r3,lr
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
ldr lr,[sp,#0]
add lr,lr,r10,ror #16
eor r6,lr,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add lr,lr,r10,ror #8
eor r6,lr,r6,ror #12
add lr,lr,r11,ror #16
eor r5,lr,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add lr,lr,r11,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#0]
ldr lr,[sp,#16]
add r1,lr
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#12]
ldr r12,[sp,#24]
ldr lr,[sp,#36]
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r2,lr
ldr r12,[sp,#28]
ldr lr,[sp,#40]
add r3,r12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
add r3,lr
ldr r12,[sp,#4]
ldr lr,[sp,#8]
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#4]
ldr r12,[sp,#32]
add r1,r12
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
ldr r12,[sp,#16]
add r1,r12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#8]
ldr r12,[sp,#20]
ldr lr,[sp,#48]
add r2,r12
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
add r2,lr
ldr r12,[sp,#44]
ldr lr,[sp,#36]
add r3,r12
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
add r3,lr
ldr r12,[sp,#0]
ldr lr,[sp,#12]
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
add lr,lr,r11,ror #16
eor r7,lr,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add lr,lr,r11,ror #8
eor r7,lr,r7,ror #12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#0]
ldr r12,[sp,#24]
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
ldr r12,[sp,#52]
add r1,r12
add lr,lr,r8,ror #16
eor r6,lr,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add lr,lr,r8,ror #8
ldr r12,[sp,#4]
str lr,[sp,#12]
ldr lr,[sp,#28]
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r2,lr
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
ldr lr,[sp,#40]
add r3,lr
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
ldr lr,[sp,#8]
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
eor r0,r12
eor r1,lr
ldr r12,[sp,#0]
eor r2,r12
ldr r12,[sp,#12]
eor r3,r12
eor r4,r4,r8,ror #1
ror r4,r4,#7
eor r5,r5,r9,ror #1
ror r5,r5,#7
ldrd r12,lr,[sp,#56]
cmp r12,lr
beq 2f
strd r0,r1,[sp,#28]
strd r2,r3,[sp,#36]
strd r4,r5,[sp,#44]
mov r1,r12
movs r4,#76
b 1b
2:ldr r12,[sp,#96]
stm r12,{r0-r5}
add sp,#96
pop {r0,r4-r11,pc}
.size b3_chain2,.-b3_chain2
.section .text.b3_secret,"ax"
.global b3_secret
.type b3_secret,%function
.thumb_func
b3_secret:
push {r0,r4-r11,lr}
sub sp,#96
str r2,[sp,#24]
add lr,sp,#28
ldm r3,{r4-r9}
stm lr!,{r4-r9}
add lr,sp,#4
ldm r1!,{r4-r8}
stm lr!,{r4-r8}
ldm r1,{r0-r11,r12}
ldr lr,[sp,#24]
add r1,lr
eor r9,r1,r9
add r12,r12,r9,ror #16
eor r5,r12,r5
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#0]
ldr r12,[sp,#28]
ldr lr,[sp,#32]
add r2,r12
eor r10,r2,r10
add r2,lr
ldr r12,[sp,#36]
ldr lr,[sp,#40]
add r3,r12
eor r11,r3,r11
add r3,lr
ldr r12,[sp,#8]
ldr lr,[sp,#12]
add r12,r12,r10,ror #16
eor r6,r12,r6
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
add lr,lr,r11,ror #16
eor r7,lr,r7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add lr,lr,r11,ror #8
eor r7,lr,r7,ror #12
add r1,r1,r6,ror #7
eor r8,r1,r8
add lr,lr,r8,ror #16
eor r6,lr,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add lr,lr,r8,ror #8
eor r6,lr,r6,ror #12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r3,r3,r4
eor r10,r3,r10,ror #8
str lr,[sp,#12]
ldr lr,[sp,#44]
add r0,lr
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
ldr lr,[sp,#48]
add r0,lr
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
ldr lr,[sp,#4]
str r12,[sp,#8]
ldr r12,[sp,#0]
add lr,lr,r9,ror #16
eor r7,lr,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add lr,lr,r9,ror #8
eor r7,lr,r7,ror #12
add r12,r12,r10,ror #16
eor r4,r12,r4
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add r12,r12,r10,ror #8
eor r4,r12,r4,ror #12
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
add r12,r12,r9,ror #16
eor r5,r12,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#0]
ldr r12,[sp,#24]
add r0,r12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
ldr r12,[sp,#36]
add r0,r12
add lr,lr,r8,ror #16
eor r4,lr,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add lr,lr,r8,ror #8
eor r4,lr,r4,ror #12
str lr,[sp,#4]
ldr r12,[sp,#40]
ldr lr,[sp,#16]
add r2,r12
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
add r2,lr
ldr r12,[sp,#8]
ldr lr,[sp,#28]
add r3,lr
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
ldr lr,[sp,#32]
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add r1,lr
ldr lr,[sp,#12]
add lr,lr,r11,ror #16
eor r7,lr,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add lr,lr,r11,ror #8
eor r7,lr,r7,ror #12
add lr,lr,r8,ror #16
eor r6,lr,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add lr,lr,r8,ror #8
eor r6,lr,r6,ror #12
str lr,[sp,#12]
ldr lr,[sp,#20]
add r0,lr
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
ldr lr,[sp,#4]
str r12,[sp,#8]
ldr r12,[sp,#48]
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add lr,lr,r9,ror #16
eor r7,lr,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add lr,lr,r9,ror #8
eor r7,lr,r7,ror #12
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
ldr r12,[sp,#44]
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
add r3,r12
ldr r12,[sp,#0]
add r12,r12,r10,ror #16
eor r4,r12,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add r12,r12,r10,ror #8
eor r4,r12,r4,ror #12
add r12,r12,r9,ror #16
eor r5,r12,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#0]
ldr r12,[sp,#28]
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add r0,r12
add lr,lr,r8,ror #16
eor r4,lr,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add lr,lr,r8,ror #8
eor r4,lr,r4,ror #12
ldr r12,[sp,#8]
str lr,[sp,#4]
ldr lr,[sp,#24]
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
add r2,lr
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#8]
ldr r12,[sp,#48]
ldr lr,[sp,#16]
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add r1,lr
ldr r12,[sp,#12]
ldr lr,[sp,#40]
add r3,lr
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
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
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
str r12,[sp,#12]
ldr r12,[sp,#36]
ldr lr,[sp,#32]
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
add r0,lr
ldr r12,[sp,#44]
ldr lr,[sp,#20]
add r3,r12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
add r3,lr
ldr r12,[sp,#4]
ldr lr,[sp,#0]
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
str lr,[sp,#0]
ldr lr,[sp,#8]
add lr,lr,r11,ror #16
eor r5,lr,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add lr,lr,r11,ror #8
eor r5,lr,r5,ror #12
add lr,lr,r10,ror #16
eor r6,lr,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add lr,lr,r10,ror #8
eor r6,lr,r6,ror #12
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
str lr,[sp,#8]
ldr lr,[sp,#40]
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add r0,lr
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
ldr lr,[sp,#0]
str r12,[sp,#4]
ldr r12,[sp,#48]
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
add r1,r12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
ldr r12,[sp,#24]
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add r1,r12
ldr r12,[sp,#12]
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
str r12,[sp,#12]
ldr r12,[sp,#20]
add r3,r12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
ldr r12,[sp,#36]
add r3,r12
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
str lr,[sp,#0]
ldr r12,[sp,#28]
ldr lr,[sp,#16]
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
add r0,lr
ldr r12,[sp,#32]
ldr lr,[sp,#44]
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r2,lr
ldr r12,[sp,#8]
ldr lr,[sp,#4]
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
add lr,lr,r9,ror #16
eor r7,lr,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add lr,lr,r9,ror #8
eor r7,lr,r7,ror #12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add lr,lr,r8,ror #16
eor r4,lr,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add lr,lr,r8,ror #8
eor r4,lr,r4,ror #12
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#8]
ldr r12,[sp,#0]
str lr,[sp,#4]
ldr lr,[sp,#48]
add r1,lr
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
add r12,r12,r9,ror #16
eor r5,r12,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
ldr lr,[sp,#12]
str r12,[sp,#0]
ldr r12,[sp,#44]
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
add r3,r12
add lr,lr,r11,ror #16
eor r7,lr,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add lr,lr,r11,ror #8
eor r7,lr,r7,ror #12
ldr r12,[sp,#32]
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add lr,lr,r8,ror #16
eor r6,lr,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add lr,lr,r8,ror #8
eor r6,lr,r6,ror #12
str lr,[sp,#12]
ldr r12,[sp,#40]
ldr lr,[sp,#24]
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
add r0,lr
ldr r12,[sp,#16]
ldr lr,[sp,#20]
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r2,lr
ldr r12,[sp,#36]
ldr lr,[sp,#28]
add r3,r12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
add r3,lr
ldr r12,[sp,#8]
ldr lr,[sp,#4]
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
add lr,lr,r9,ror #16
eor r7,lr,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add lr,lr,r9,ror #8
eor r7,lr,r7,ror #12
str r12,[sp,#8]
ldr r12,[sp,#32]
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
add r1,r12
ldr r12,[sp,#0]
add r12,r12,r10,ror #16
eor r4,r12,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add r12,r12,r10,ror #8
eor r4,r12,r4,ror #12
add r12,r12,r9,ror #16
eor r5,r12,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#0]
ldr r12,[sp,#48]
add r0,r12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add lr,lr,r8,ror #16
eor r4,lr,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add lr,lr,r8,ror #8
eor r4,lr,r4,ror #12
ldr r12,[sp,#12]
str lr,[sp,#4]
ldr lr,[sp,#20]
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
add r3,lr
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
ldr lr,[sp,#44]
add r2,lr
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
ldr lr,[sp,#8]
add lr,lr,r10,ror #16
eor r6,lr,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add lr,lr,r10,ror #8
eor r6,lr,r6,ror #12
add lr,lr,r11,ror #16
eor r5,lr,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add lr,lr,r11,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#8]
ldr lr,[sp,#16]
add r1,lr
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#12]
ldr r12,[sp,#24]
ldr lr,[sp,#36]
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r2,lr
ldr r12,[sp,#28]
ldr lr,[sp,#40]
add r3,r12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
add r3,lr
ldr r12,[sp,#4]
ldr lr,[sp,#0]
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#4]
ldr r12,[sp,#32]
add r1,r12
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
ldr r12,[sp,#16]
add r1,r12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#0]
ldr r12,[sp,#20]
ldr lr,[sp,#48]
add r2,r12
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
add r2,lr
ldr r12,[sp,#44]
ldr lr,[sp,#36]
add r3,r12
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
add r3,lr
ldr r12,[sp,#8]
ldr lr,[sp,#12]
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
add lr,lr,r11,ror #16
eor r7,lr,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add lr,lr,r11,ror #8
eor r7,lr,r7,ror #12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#8]
ldr r12,[sp,#24]
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add lr,lr,r8,ror #16
eor r6,lr,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add lr,lr,r8,ror #8
ldr r12,[sp,#4]
str lr,[sp,#12]
ldr lr,[sp,#28]
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r2,lr
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
ldr lr,[sp,#40]
add r3,lr
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
ldr lr,[sp,#0]
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
eor r0,r12
eor r1,lr
ldr r12,[sp,#8]
eor r2,r12
ldr r12,[sp,#12]
eor r3,r12
eor r4,r4,r8,ror #1
ror r4,r4,#7
eor r5,r5,r9,ror #1
ror r5,r5,#7
ldr r12,[sp,#96]
stm r12,{r0-r5}
add sp,#96
pop {r0,r4-r11,pc}
.size b3_secret,.-b3_secret
.section .text.b3_node,"ax"
.global b3_node
.type b3_node,%function
.thumb_func
b3_node:
push {r0,r4-r11,lr}
sub sp,#96
str r2,[sp,#24]
add lr,sp,#28
ldm r3!,{r4-r11}
stm lr!,{r4-r11}
ldm r3,{r4-r7}
stm lr!,{r4-r7}
add lr,sp,#4
ldm r1!,{r4-r8}
stm lr!,{r4-r8}
ldm r1,{r0-r11,r12}
ldr lr,[sp,#24]
add r1,lr
eor r9,r1,r9
add r12,r12,r9,ror #16
eor r5,r12,r5
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#0]
ldr r12,[sp,#28]
ldr lr,[sp,#32]
add r2,r12
eor r10,r2,r10
add r2,lr
ldr r12,[sp,#36]
ldr lr,[sp,#40]
add r3,r12
eor r11,r3,r11
add r3,lr
ldr r12,[sp,#8]
ldr lr,[sp,#12]
add r12,r12,r10,ror #16
eor r6,r12,r6
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
add lr,lr,r11,ror #16
eor r7,lr,r7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add lr,lr,r11,ror #8
eor r7,lr,r7,ror #12
str lr,[sp,#12]
ldr lr,[sp,#44]
add r0,lr
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
ldr lr,[sp,#48]
add r0,lr
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#8]
ldr r12,[sp,#52]
ldr lr,[sp,#56]
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8
add r1,lr
ldr r12,[sp,#60]
ldr lr,[sp,#64]
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r2,lr
ldr r12,[sp,#68]
ldr lr,[sp,#72]
add r3,r12
add r3,r3,r4
eor r10,r3,r10,ror #8
add r3,lr
ldr r12,[sp,#12]
ldr lr,[sp,#4]
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
add lr,lr,r9,ror #16
eor r7,lr,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add lr,lr,r9,ror #8
eor r7,lr,r7,ror #12
str lr,[sp,#4]
ldr lr,[sp,#52]
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
add r1,lr
ldr lr,[sp,#0]
add lr,lr,r10,ror #16
eor r4,lr,r4
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#0]
ldr lr,[sp,#28]
add r3,lr
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
ldr lr,[sp,#64]
add r3,lr
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#12]
ldr r12,[sp,#24]
ldr lr,[sp,#36]
add r0,r12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add r0,lr
ldr r12,[sp,#4]
ldr lr,[sp,#40]
add r2,lr
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
ldr lr,[sp,#16]
add r2,lr
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
ldr lr,[sp,#20]
add r0,lr
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
ldr lr,[sp,#56]
add r0,lr
ldr lr,[sp,#8]
add lr,lr,r10,ror #16
eor r6,lr,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add lr,lr,r10,ror #8
eor r6,lr,r6,ror #12
add lr,lr,r11,ror #16
eor r5,lr,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add lr,lr,r11,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#8]
ldr lr,[sp,#48]
add r2,lr
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
ldr lr,[sp,#68]
add r2,lr
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#4]
ldr r12,[sp,#60]
ldr lr,[sp,#32]
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add r1,lr
ldr r12,[sp,#12]
ldr lr,[sp,#72]
add r3,lr
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
ldr lr,[sp,#44]
add r3,lr
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
ldr lr,[sp,#52]
add r1,lr
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
ldr lr,[sp,#60]
add r1,lr
ldr lr,[sp,#0]
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#0]
ldr lr,[sp,#40]
add r3,lr
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
ldr lr,[sp,#68]
add r3,lr
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#12]
ldr r12,[sp,#64]
ldr lr,[sp,#24]
add r2,r12
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
add r2,lr
ldr r12,[sp,#4]
ldr lr,[sp,#28]
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add r0,lr
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
ldr lr,[sp,#36]
add r0,lr
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
ldr lr,[sp,#32]
add r0,lr
ldr lr,[sp,#8]
add lr,lr,r10,ror #16
eor r6,lr,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add lr,lr,r10,ror #8
eor r6,lr,r6,ror #12
add lr,lr,r11,ror #16
eor r5,lr,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add lr,lr,r11,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#8]
ldr lr,[sp,#56]
add r2,lr
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
ldr lr,[sp,#72]
add r2,lr
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#4]
ldr r12,[sp,#48]
ldr lr,[sp,#16]
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add r1,lr
ldr r12,[sp,#12]
ldr lr,[sp,#44]
add r3,lr
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
ldr lr,[sp,#20]
add r3,lr
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
ldr lr,[sp,#60]
add r1,lr
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
ldr lr,[sp,#48]
add r1,lr
ldr lr,[sp,#0]
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#0]
ldr lr,[sp,#64]
add r3,lr
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
ldr lr,[sp,#72]
add r3,lr
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#12]
ldr r12,[sp,#52]
ldr lr,[sp,#40]
add r0,r12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add r0,lr
ldr r12,[sp,#4]
ldr lr,[sp,#68]
add r2,lr
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
ldr lr,[sp,#28]
add r0,lr
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
ldr lr,[sp,#16]
add r0,lr
ldr lr,[sp,#8]
add lr,lr,r10,ror #16
eor r6,lr,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add lr,lr,r10,ror #8
eor r6,lr,r6,ror #12
add lr,lr,r11,ror #16
eor r5,lr,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add lr,lr,r11,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#8]
ldr lr,[sp,#32]
add r2,lr
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
ldr lr,[sp,#44]
add r2,lr
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#4]
ldr r12,[sp,#56]
ldr lr,[sp,#24]
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add r1,lr
ldr r12,[sp,#12]
ldr lr,[sp,#20]
add r3,lr
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
ldr lr,[sp,#36]
add r3,lr
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
ldr lr,[sp,#48]
add r1,lr
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
ldr lr,[sp,#56]
add r1,lr
ldr lr,[sp,#0]
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#0]
ldr lr,[sp,#68]
add r3,lr
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
ldr lr,[sp,#44]
add r3,lr
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#12]
ldr r12,[sp,#60]
ldr lr,[sp,#64]
add r0,r12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add r0,lr
ldr r12,[sp,#4]
ldr lr,[sp,#72]
add r2,lr
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
ldr lr,[sp,#52]
add r2,lr
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
ldr lr,[sp,#40]
add r0,lr
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
ldr lr,[sp,#24]
add r0,lr
ldr lr,[sp,#8]
add lr,lr,r10,ror #16
eor r6,lr,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add lr,lr,r10,ror #8
eor r6,lr,r6,ror #12
add lr,lr,r11,ror #16
eor r5,lr,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add lr,lr,r11,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#8]
ldr lr,[sp,#16]
add r2,lr
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
ldr lr,[sp,#20]
add r2,lr
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#4]
ldr r12,[sp,#36]
ldr lr,[sp,#28]
add r3,r12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
add r3,lr
ldr r12,[sp,#12]
ldr lr,[sp,#32]
add r1,lr
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
ldr lr,[sp,#56]
add r1,lr
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
ldr lr,[sp,#32]
add r1,lr
ldr lr,[sp,#0]
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#0]
ldr lr,[sp,#72]
add r3,lr
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
ldr lr,[sp,#20]
add r3,lr
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#12]
ldr r12,[sp,#48]
ldr lr,[sp,#68]
add r0,r12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add r0,lr
ldr r12,[sp,#4]
ldr lr,[sp,#44]
add r2,lr
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
ldr lr,[sp,#60]
add r2,lr
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
ldr lr,[sp,#64]
add r0,lr
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
ldr lr,[sp,#8]
add lr,lr,r10,ror #16
eor r6,lr,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add lr,lr,r10,ror #8
eor r6,lr,r6,ror #12
add lr,lr,r11,ror #16
eor r5,lr,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add lr,lr,r11,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#8]
ldr lr,[sp,#24]
add r2,lr
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
ldr lr,[sp,#36]
add r2,lr
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#4]
ldr r12,[sp,#16]
ldr lr,[sp,#52]
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add r1,lr
ldr r12,[sp,#12]
ldr lr,[sp,#28]
add r3,lr
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
ldr lr,[sp,#40]
add r3,lr
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
ldr lr,[sp,#32]
add r1,lr
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
ldr lr,[sp,#16]
add r1,lr
ldr lr,[sp,#0]
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#0]
ldr lr,[sp,#44]
add r3,lr
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
ldr lr,[sp,#36]
add r3,lr
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#12]
ldr r12,[sp,#56]
ldr lr,[sp,#72]
add r0,r12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add r0,lr
ldr r12,[sp,#8]
ldr lr,[sp,#20]
add r2,lr
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
ldr lr,[sp,#48]
add r2,lr
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
ldr lr,[sp,#28]
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r2,lr
ldr lr,[sp,#4]
add lr,lr,r8,ror #16
eor r4,lr,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add lr,lr,r8,ror #8
eor r4,lr,r4,ror #12
add lr,lr,r9,ror #16
eor r7,lr,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add lr,lr,r9,ror #8
str lr,[sp,#4]
ldr lr,[sp,#68]
add r0,lr
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
ldr lr,[sp,#52]
add r0,lr
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#8]
ldr r12,[sp,#24]
ldr lr,[sp,#60]
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add r1,lr
ldr r12,[sp,#40]
ldr lr,[sp,#64]
add r3,r12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
add r3,lr
ldr r12,[sp,#12]
ldr lr,[sp,#0]
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
eor r3,r12
eor r1,lr
ldr r12,[sp,#4]
eor r0,r12
ldr r12,[sp,#8]
eor r2,r12
eor r4,r4,r8,ror #1
ror r4,r4,#7
eor r5,r5,r9,ror #1
ror r5,r5,#7
ldr r12,[sp,#96]
stm r12,{r0-r5}
add sp,#96
pop {r0,r4-r11,pc}
.size b3_node,.-b3_node
.section .text.b3_search,"ax"
.global b3_search
.type b3_search,%function
.thumb_func
b3_search:
push {r0,r4-r11,lr}
sub sp,#96
str r2,[sp,#76]
add lr,sp,#4
ldm r1!,{r4-r11}
stm lr!,{r4-r11}
ldm r1!,{r4-r11}
stm lr!,{r4-r11}
ldm r1!,{r4-r5}
stm lr!,{r4-r5}
ldm r1,{r0-r11,r12}
ldr lr,[sp,#76]
add r1,lr
add r1,r1,r5
eor r9,r1,r9
add r12,r12,r9,ror #8
eor r5,r12,r5
add r12,r12,r10
eor r4,r12,r4
add r3,r3,r4,ror #12
eor r10,r3,r10
add r12,r12,r10,ror #8
eor r4,r12,r4,ror #12
ldr lr,[sp,#8]
str r12,[sp,#0]
ldr r12,[sp,#48]
add r0,r0,r5,ror #7
eor r11,r0,r11
add r0,r12
add lr,lr,r11,ror #16
eor r5,lr,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add lr,lr,r11,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#8]
ldr r12,[sp,#52]
ldr lr,[sp,#56]
add r1,r12
add r1,r1,r6
eor r8,r1,r8
add r1,lr
ldr r12,[sp,#12]
ldr lr,[sp,#64]
eor r9,r2,r9,ror #8
add r2,lr
add r12,r12,r8,ror #16
eor r6,r12,r6
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
ldr lr,[sp,#24]
add r0,lr
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
ldr lr,[sp,#36]
add r0,lr
ldr lr,[sp,#4]
add lr,lr,r9,ror #16
eor r7,lr,r7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add lr,lr,r9,ror #8
eor r7,lr,r7,ror #12
add lr,lr,r8,ror #16
eor r4,lr,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add lr,lr,r8,ror #8
eor r4,lr,r4,ror #12
str lr,[sp,#4]
ldr lr,[sp,#28]
add r3,lr
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
ldr lr,[sp,#64]
add r3,lr
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#12]
ldr r12,[sp,#76]
ldr lr,[sp,#52]
add r1,r12
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
add r1,lr
ldr r12,[sp,#0]
ldr lr,[sp,#40]
add r2,lr
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
ldr lr,[sp,#16]
add r2,lr
add r12,r12,r9,ror #16
eor r5,r12,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
ldr lr,[sp,#20]
add r0,lr
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
ldr lr,[sp,#56]
add r0,lr
ldr lr,[sp,#8]
add lr,lr,r10,ror #16
eor r6,lr,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add lr,lr,r10,ror #8
eor r6,lr,r6,ror #12
add lr,lr,r11,ror #16
eor r5,lr,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add lr,lr,r11,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#8]
ldr lr,[sp,#72]
add r3,lr
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
ldr lr,[sp,#44]
add r3,lr
add r12,r12,r10,ror #16
eor r4,r12,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add r12,r12,r10,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#0]
ldr r12,[sp,#60]
ldr lr,[sp,#32]
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add r1,lr
ldr r12,[sp,#12]
ldr lr,[sp,#48]
add r2,lr
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
ldr lr,[sp,#68]
add r2,lr
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
ldr lr,[sp,#76]
add r0,lr
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
ldr lr,[sp,#28]
add r0,lr
ldr lr,[sp,#4]
add lr,lr,r9,ror #16
eor r7,lr,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add lr,lr,r9,ror #8
eor r7,lr,r7,ror #12
add lr,lr,r8,ror #16
eor r4,lr,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add lr,lr,r8,ror #8
eor r4,lr,r4,ror #12
str lr,[sp,#4]
ldr lr,[sp,#40]
add r3,lr
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
ldr lr,[sp,#68]
add r3,lr
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#12]
ldr r12,[sp,#52]
ldr lr,[sp,#60]
add r1,r12
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
add r1,lr
ldr r12,[sp,#0]
ldr lr,[sp,#64]
add r2,lr
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
ldr lr,[sp,#24]
add r2,lr
add r12,r12,r9,ror #16
eor r5,r12,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
ldr lr,[sp,#36]
add r0,lr
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
ldr lr,[sp,#32]
add r0,lr
ldr lr,[sp,#8]
add lr,lr,r10,ror #16
eor r6,lr,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add lr,lr,r10,ror #8
eor r6,lr,r6,ror #12
add lr,lr,r11,ror #16
eor r5,lr,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add lr,lr,r11,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#8]
ldr lr,[sp,#44]
add r3,lr
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
ldr lr,[sp,#20]
add r3,lr
add r12,r12,r10,ror #16
eor r4,r12,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add r12,r12,r10,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#0]
ldr r12,[sp,#48]
ldr lr,[sp,#16]
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add r1,lr
ldr r12,[sp,#12]
ldr lr,[sp,#56]
add r2,lr
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
ldr lr,[sp,#72]
add r2,lr
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
ldr lr,[sp,#52]
add r0,lr
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
ldr lr,[sp,#40]
add r0,lr
ldr lr,[sp,#4]
add lr,lr,r9,ror #16
eor r7,lr,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add lr,lr,r9,ror #8
eor r7,lr,r7,ror #12
add lr,lr,r8,ror #16
eor r4,lr,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add lr,lr,r8,ror #8
eor r4,lr,r4,ror #12
str lr,[sp,#4]
ldr lr,[sp,#64]
add r3,lr
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
ldr lr,[sp,#72]
add r3,lr
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#12]
ldr r12,[sp,#60]
ldr lr,[sp,#48]
add r1,r12
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
add r1,lr
ldr r12,[sp,#0]
ldr lr,[sp,#68]
add r2,lr
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
ldr lr,[sp,#76]
add r2,lr
add r12,r12,r9,ror #16
eor r5,r12,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
ldr lr,[sp,#28]
add r0,lr
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
ldr lr,[sp,#16]
add r0,lr
ldr lr,[sp,#8]
add lr,lr,r10,ror #16
eor r6,lr,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add lr,lr,r10,ror #8
eor r6,lr,r6,ror #12
add lr,lr,r11,ror #16
eor r5,lr,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add lr,lr,r11,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#8]
ldr lr,[sp,#20]
add r3,lr
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
ldr lr,[sp,#36]
add r3,lr
add r12,r12,r10,ror #16
eor r4,r12,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add r12,r12,r10,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#0]
ldr r12,[sp,#56]
ldr lr,[sp,#24]
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add r1,lr
ldr r12,[sp,#12]
ldr lr,[sp,#32]
add r2,lr
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
ldr lr,[sp,#44]
add r2,lr
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
ldr lr,[sp,#60]
add r0,lr
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
ldr lr,[sp,#64]
add r0,lr
ldr lr,[sp,#4]
add lr,lr,r9,ror #16
eor r7,lr,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add lr,lr,r9,ror #8
eor r7,lr,r7,ror #12
add lr,lr,r8,ror #16
eor r4,lr,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add lr,lr,r8,ror #8
eor r4,lr,r4,ror #12
str lr,[sp,#4]
ldr lr,[sp,#68]
add r3,lr
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
ldr lr,[sp,#44]
add r3,lr
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#12]
ldr r12,[sp,#48]
ldr lr,[sp,#56]
add r1,r12
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
add r1,lr
ldr r12,[sp,#0]
ldr lr,[sp,#72]
add r2,lr
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
ldr lr,[sp,#52]
add r2,lr
add r12,r12,r9,ror #16
eor r5,r12,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
ldr lr,[sp,#40]
add r0,lr
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
ldr lr,[sp,#24]
add r0,lr
ldr lr,[sp,#8]
add lr,lr,r10,ror #16
eor r6,lr,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add lr,lr,r10,ror #8
eor r6,lr,r6,ror #12
add lr,lr,r11,ror #16
eor r5,lr,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add lr,lr,r11,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#8]
ldr lr,[sp,#36]
add r3,lr
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
ldr lr,[sp,#28]
add r3,lr
add r12,r12,r10,ror #16
eor r4,r12,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add r12,r12,r10,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#0]
ldr r12,[sp,#32]
ldr lr,[sp,#76]
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add r1,lr
ldr r12,[sp,#12]
ldr lr,[sp,#16]
add r2,lr
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
ldr lr,[sp,#20]
add r2,lr
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
ldr lr,[sp,#48]
add r0,lr
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
ldr lr,[sp,#68]
add r0,lr
ldr lr,[sp,#4]
add lr,lr,r9,ror #16
eor r7,lr,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add lr,lr,r9,ror #8
eor r7,lr,r7,ror #12
add lr,lr,r8,ror #16
eor r4,lr,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add lr,lr,r8,ror #8
eor r4,lr,r4,ror #12
str lr,[sp,#4]
ldr lr,[sp,#72]
add r3,lr
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
ldr lr,[sp,#20]
add r3,lr
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#12]
ldr r12,[sp,#56]
ldr lr,[sp,#32]
add r1,r12
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
add r1,lr
ldr r12,[sp,#0]
ldr lr,[sp,#44]
add r2,lr
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
ldr lr,[sp,#60]
add r2,lr
add r12,r12,r9,ror #16
eor r5,r12,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
ldr lr,[sp,#64]
add r0,lr
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
ldr lr,[sp,#76]
add r0,lr
ldr lr,[sp,#8]
add lr,lr,r10,ror #16
eor r6,lr,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add lr,lr,r10,ror #8
eor r6,lr,r6,ror #12
add lr,lr,r11,ror #16
eor r5,lr,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add lr,lr,r11,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#8]
ldr lr,[sp,#28]
add r3,lr
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
ldr lr,[sp,#40]
add r3,lr
add r12,r12,r10,ror #16
eor r4,r12,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add r12,r12,r10,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#0]
ldr r12,[sp,#16]
ldr lr,[sp,#52]
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add r1,lr
ldr r12,[sp,#12]
ldr lr,[sp,#24]
add r2,lr
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
ldr lr,[sp,#36]
add r2,lr
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
ldr lr,[sp,#56]
add r0,lr
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
ldr lr,[sp,#72]
add r0,lr
ldr lr,[sp,#4]
add lr,lr,r9,ror #16
eor r7,lr,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add lr,lr,r9,ror #8
eor r7,lr,r7,ror #12
add lr,lr,r8,ror #16
eor r4,lr,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add lr,lr,r8,ror #8
eor r4,lr,r4,ror #12
str lr,[sp,#4]
ldr lr,[sp,#44]
add r3,lr
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
ldr lr,[sp,#36]
add r3,lr
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#12]
ldr r12,[sp,#32]
ldr lr,[sp,#16]
add r1,r12
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
add r1,lr
ldr r12,[sp,#0]
ldr lr,[sp,#20]
add r2,lr
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
ldr lr,[sp,#48]
add r2,lr
add r12,r12,r9,ror #16
eor r5,r12,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
ldr lr,[sp,#68]
add r0,lr
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
ldr lr,[sp,#52]
add r0,lr
ldr lr,[sp,#8]
add lr,lr,r10,ror #16
eor r6,lr,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add lr,lr,r10,ror #8
eor r6,lr,r6,ror #12
add lr,lr,r11,ror #16
eor r5,lr,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add lr,lr,r11,ror #8
str lr,[sp,#8]
ldr lr,[sp,#40]
add r3,lr
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
ldr lr,[sp,#64]
add r3,lr
add r12,r12,r10,ror #16
eor r4,r12,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add r12,r12,r10,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#0]
ldr r12,[sp,#24]
ldr lr,[sp,#60]
add r1,r12
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add r1,lr
ldr r12,[sp,#76]
ldr lr,[sp,#28]
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r2,lr
ldr r12,[sp,#12]
ldr lr,[sp,#4]
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
add lr,lr,r9,ror #16
eor r7,lr,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add lr,lr,r9,ror #8
eor r3,r12
eor r0,lr
str r12,[sp,#12]
str lr,[sp,#4]
ldr r12,[sp,#0]
eor r1,r12
ldr r12,[sp,#8]
eor r2,r12
eor r4,r4,r8,ror #1
ror r4,r4,#7
ldr r5,[sp,#4]
ldr r12,[sp,#96]
stm r12,{r0-r5}
add sp,#96
pop {r0,r4-r11,pc}
.size b3_search,.-b3_search
.section .text.b3_stream,"ax"
.global b3_stream
.type b3_stream,%function
.thumb_func
b3_stream:
push {r0,r4-r11,lr}
sub sp,#96
add r3,r2
strd r2,r3,[sp,#16]
strd r0,r1,[sp,#24]
1:
add lr,sp,#8
ldm r1!,{r4-r5}
stm lr!,{r4-r5}
ldm r1,{r0-r11,r12,lr}
ldr r8,[sp,#16]
eor r8,r0,r8
add r12,r12,r8,ror #16
eor r4,r12,r4
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
add r0,r0,r5
eor r11,r0,r11
eor r8,r1,r8,ror #8
add r12,r12,r9
eor r7,r12,r7
add r2,r2,r7,ror #12
eor r9,r2,r9
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
add r3,r3,r4,ror #7
eor r10,r3,r10
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
str r12,[sp,#0]
ldr r12,[sp,#8]
str lr,[sp,#4]
ldr lr,[sp,#12]
add r12,r12,r11,ror #16
eor r5,r12,r5
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
add lr,lr,r8,ror #16
eor r6,lr,r6
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add lr,lr,r8,ror #8
eor r6,lr,r6,ror #12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
add r2,#1
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
add lr,lr,r11,ror #16
eor r7,lr,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add lr,lr,r11,ror #8
eor r7,lr,r7,ror #12
str r12,[sp,#8]
ldr r12,[sp,#0]
str lr,[sp,#12]
ldr lr,[sp,#4]
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
str r12,[sp,#0]
ldr r12,[sp,#8]
str lr,[sp,#4]
ldr lr,[sp,#12]
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
add lr,lr,r8,ror #16
eor r6,lr,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add lr,lr,r8,ror #8
eor r6,lr,r6,ror #12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
add lr,lr,r11,ror #16
eor r7,lr,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add lr,lr,r11,ror #8
eor r7,lr,r7,ror #12
str r12,[sp,#8]
ldr r12,[sp,#0]
str lr,[sp,#12]
ldr lr,[sp,#4]
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add r1,#1
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
str r12,[sp,#0]
ldr r12,[sp,#8]
str lr,[sp,#4]
ldr lr,[sp,#12]
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
add lr,lr,r8,ror #16
eor r6,lr,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add lr,lr,r8,ror #8
eor r6,lr,r6,ror #12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
add lr,lr,r11,ror #16
eor r7,lr,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add lr,lr,r11,ror #8
eor r7,lr,r7,ror #12
str r12,[sp,#8]
ldr r12,[sp,#0]
str lr,[sp,#12]
ldr lr,[sp,#4]
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
add r0,#1
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
str r12,[sp,#0]
ldr r12,[sp,#8]
str lr,[sp,#4]
ldr lr,[sp,#12]
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
add lr,lr,r8,ror #16
eor r6,lr,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add lr,lr,r8,ror #8
eor r6,lr,r6,ror #12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
add lr,lr,r11,ror #16
eor r7,lr,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add lr,lr,r11,ror #8
eor r7,lr,r7,ror #12
str r12,[sp,#8]
ldr r12,[sp,#0]
str lr,[sp,#12]
ldr lr,[sp,#4]
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add r2,#1
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
str r12,[sp,#0]
ldr r12,[sp,#8]
str lr,[sp,#4]
ldr lr,[sp,#12]
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
add lr,lr,r8,ror #16
eor r6,lr,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add lr,lr,r8,ror #8
eor r6,lr,r6,ror #12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
add lr,lr,r11,ror #16
eor r7,lr,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add lr,lr,r11,ror #8
eor r7,lr,r7,ror #12
str r12,[sp,#8]
ldr r12,[sp,#0]
str lr,[sp,#12]
ldr lr,[sp,#4]
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
add r1,#1
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
str r12,[sp,#0]
ldr r12,[sp,#8]
str lr,[sp,#4]
ldr lr,[sp,#12]
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
add lr,lr,r8,ror #16
eor r6,lr,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add lr,lr,r8,ror #8
eor r6,lr,r6,ror #12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
add r1,#1
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
add lr,lr,r11,ror #16
eor r7,lr,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add lr,lr,r11,ror #8
eor r7,lr,r7,ror #12
str r12,[sp,#8]
ldr r12,[sp,#0]
str lr,[sp,#12]
ldr lr,[sp,#4]
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
str r12,[sp,#0]
ldr r12,[sp,#8]
str lr,[sp,#4]
ldr lr,[sp,#12]
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
add lr,lr,r8,ror #16
eor r6,lr,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add lr,lr,r8,ror #8
eor r6,lr,r6,ror #12
eor r2,r12
eor r3,lr
str r12,[sp,#8]
str lr,[sp,#12]
ldr r12,[sp,#0]
eor r0,r12
ldr r12,[sp,#4]
eor r1,r12
eor r4,r4,r8,ror #1
ror r4,r4,#7
eor r5,r5,r9,ror #1
ror r5,r5,#7
eor r6,r6,r10,ror #1
ror r6,r6,#7
eor r7,r7,r11,ror #1
ror r7,r7,#7
ldrd r12,lr,[sp,#24]
stm r12!,{r0-r7}
add lr,#64
ldm lr,{r0-r7}
eor r4,r4,r8,ror #8
ldr r8,[sp,#0]
eor r0,r8
eor r5,r5,r9,ror #8
ldr r9,[sp,#4]
eor r1,r9
eor r6,r6,r10,ror #8
ldr r10,[sp,#8]
eor r2,r10
eor r7,r7,r11,ror #8
ldr r11,[sp,#12]
eor r3,r11
stm r12!,{r0-r7}
ldrd r2,r3,[sp,#16]
adds r2,#1
cmp r2,r3
beq 2f
str r2,[sp,#16]
str r12,[sp,#24]
sub r1,lr,#64
b 1b
2:add sp,#96
pop {r0,r4-r11,pc}
.size b3_stream,.-b3_stream
.section .text.b3_absorb,"ax"
.global b3_absorb
.type b3_absorb,%function
.thumb_func
b3_absorb:
push {r0,r4-r11,lr}
sub sp,#96
ldm r1,{r4-r11}
strd r2,r3,[sp,#80]
mov r0,r4
mov r1,r5
mov r2,r6
mov r3,r7
mov r4,r8
mov r5,r9
mov r6,r10
mov r7,r11
1:ldr r12,[sp,#80]
add lr,sp,#16
ldm r12!,{r8-r11}
stm lr!,{r8-r11}
ldm r12!,{r8-r11}
stm lr!,{r8-r11}
ldm r12!,{r8-r11}
stm lr!,{r8-r11}
ldm r12!,{r8-r11}
stm lr!,{r8-r11}
ldr lr,[sp,#84]
sub lr,#0x10000
strd r12,lr,[sp,#80]
mov r8,#0
mov r9,#0
mov r10,#64
mov r11,#0
cmp lr,#0x10000
bhs 2f
uxtb r10,lr
lsr r11,lr,#8
2:
ldr r12,[sp,#16]
ldr lr,[sp,#20]
add r0,r12
add r0,r0,r4
eor r8,r0,r8
add r0,lr
ldr r12,[sp,#24]
ldr lr,[sp,#28]
add r1,r12
add r1,r1,r5
eor r9,r1,r9
add r1,lr
movw r12,#58983
movt r12,#27145
movw lr,#44677
movt lr,#47975
add r12,r12,r8,ror #16
eor r4,r12,r4
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
add lr,lr,r9,ror #16
eor r5,lr,r5
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
str r12,[sp,#0]
str lr,[sp,#4]
ldr r12,[sp,#32]
ldr lr,[sp,#36]
add r2,r12
add r2,r2,r6
eor r10,r2,r10
add r2,lr
movw r12,#62322
movt r12,#15470
ldr lr,[sp,#40]
add r3,lr
add r3,r3,r7
eor r11,r3,r11
ldr lr,[sp,#44]
add r3,lr
add r12,r12,r10,ror #16
eor r6,r12,r6
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
ldr lr,[sp,#56]
add r1,lr
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
ldr lr,[sp,#60]
add r1,lr
movw lr,#62778
movt lr,#42319
add lr,lr,r11,ror #16
eor r7,lr,r7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add lr,lr,r11,ror #8
eor r7,lr,r7,ror #12
add lr,lr,r8,ror #16
eor r6,lr,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add lr,lr,r8,ror #8
eor r6,lr,r6,ror #12
str lr,[sp,#12]
ldr lr,[sp,#48]
add r0,lr
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
ldr lr,[sp,#52]
add r0,lr
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#8]
ldr r12,[sp,#64]
ldr lr,[sp,#68]
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r2,lr
ldr r12,[sp,#0]
ldr lr,[sp,#72]
add r3,lr
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
ldr lr,[sp,#76]
add r3,lr
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
ldr lr,[sp,#28]
add r1,lr
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
ldr lr,[sp,#56]
add r1,lr
ldr lr,[sp,#4]
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#4]
ldr lr,[sp,#24]
add r0,lr
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
ldr lr,[sp,#40]
add r0,lr
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#0]
ldr r12,[sp,#44]
ldr lr,[sp,#16]
add r2,r12
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
add r2,lr
ldr r12,[sp,#8]
ldr lr,[sp,#32]
add r3,lr
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
ldr lr,[sp,#68]
add r3,lr
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
ldr lr,[sp,#64]
add r1,lr
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
ldr lr,[sp,#36]
add r1,lr
ldr lr,[sp,#12]
add lr,lr,r11,ror #16
eor r7,lr,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add lr,lr,r11,ror #8
eor r7,lr,r7,ror #12
add lr,lr,r8,ror #16
eor r6,lr,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add lr,lr,r8,ror #8
eor r6,lr,r6,ror #12
str lr,[sp,#12]
ldr lr,[sp,#20]
add r0,lr
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
ldr lr,[sp,#60]
add r0,lr
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#8]
ldr r12,[sp,#52]
ldr lr,[sp,#72]
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r2,lr
ldr r12,[sp,#0]
ldr lr,[sp,#76]
add r3,lr
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
ldr lr,[sp,#48]
add r3,lr
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
ldr lr,[sp,#56]
add r1,lr
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
ldr lr,[sp,#64]
add r1,lr
ldr lr,[sp,#4]
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#4]
ldr lr,[sp,#28]
add r0,lr
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
ldr lr,[sp,#32]
add r0,lr
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#0]
ldr r12,[sp,#68]
ldr lr,[sp,#24]
add r2,r12
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
add r2,lr
ldr r12,[sp,#8]
ldr lr,[sp,#44]
add r3,lr
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
ldr lr,[sp,#72]
add r3,lr
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
ldr lr,[sp,#52]
add r1,lr
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
ldr lr,[sp,#16]
add r1,lr
ldr lr,[sp,#12]
add lr,lr,r11,ror #16
eor r7,lr,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add lr,lr,r11,ror #8
eor r7,lr,r7,ror #12
add lr,lr,r8,ror #16
eor r6,lr,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add lr,lr,r8,ror #8
eor r6,lr,r6,ror #12
str lr,[sp,#12]
ldr lr,[sp,#40]
add r0,lr
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
ldr lr,[sp,#36]
add r0,lr
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#8]
ldr r12,[sp,#60]
ldr lr,[sp,#76]
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r2,lr
ldr r12,[sp,#0]
ldr lr,[sp,#48]
add r3,lr
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
ldr lr,[sp,#20]
add r3,lr
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
ldr lr,[sp,#64]
add r1,lr
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
ldr lr,[sp,#52]
add r1,lr
ldr lr,[sp,#4]
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#4]
ldr lr,[sp,#56]
add r0,lr
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
ldr lr,[sp,#44]
add r0,lr
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#0]
ldr r12,[sp,#72]
ldr lr,[sp,#28]
add r2,r12
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
add r2,lr
ldr r12,[sp,#8]
ldr lr,[sp,#68]
add r3,lr
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
ldr lr,[sp,#76]
add r3,lr
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
ldr lr,[sp,#60]
add r1,lr
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
ldr lr,[sp,#24]
add r1,lr
ldr lr,[sp,#12]
add lr,lr,r11,ror #16
eor r7,lr,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add lr,lr,r11,ror #8
eor r7,lr,r7,ror #12
add lr,lr,r8,ror #16
eor r6,lr,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add lr,lr,r8,ror #8
eor r6,lr,r6,ror #12
str lr,[sp,#12]
ldr lr,[sp,#32]
add r0,lr
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
ldr lr,[sp,#16]
add r0,lr
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#8]
ldr r12,[sp,#36]
ldr lr,[sp,#48]
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r2,lr
ldr r12,[sp,#0]
ldr lr,[sp,#20]
add r3,lr
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
ldr lr,[sp,#40]
add r3,lr
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
ldr lr,[sp,#52]
add r1,lr
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
ldr lr,[sp,#60]
add r1,lr
ldr lr,[sp,#4]
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#4]
ldr lr,[sp,#64]
add r0,lr
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
ldr lr,[sp,#68]
add r0,lr
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#0]
ldr r12,[sp,#76]
ldr lr,[sp,#56]
add r2,r12
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
add r2,lr
ldr r12,[sp,#8]
ldr lr,[sp,#72]
add r3,lr
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
ldr lr,[sp,#48]
add r3,lr
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
ldr lr,[sp,#36]
add r1,lr
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
ldr lr,[sp,#28]
add r1,lr
ldr lr,[sp,#12]
add lr,lr,r11,ror #16
eor r7,lr,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add lr,lr,r11,ror #8
eor r7,lr,r7,ror #12
add lr,lr,r8,ror #16
eor r6,lr,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add lr,lr,r8,ror #8
eor r6,lr,r6,ror #12
str lr,[sp,#12]
ldr lr,[sp,#44]
add r0,lr
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
ldr lr,[sp,#24]
add r0,lr
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#8]
ldr r12,[sp,#16]
ldr lr,[sp,#20]
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r2,lr
ldr r12,[sp,#0]
ldr lr,[sp,#40]
add r3,lr
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
ldr lr,[sp,#32]
add r3,lr
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
ldr lr,[sp,#60]
add r1,lr
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
ldr lr,[sp,#36]
add r1,lr
ldr lr,[sp,#4]
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#4]
ldr lr,[sp,#52]
add r0,lr
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
ldr lr,[sp,#72]
add r0,lr
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#0]
ldr r12,[sp,#48]
ldr lr,[sp,#64]
add r2,r12
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
add r2,lr
ldr r12,[sp,#8]
ldr lr,[sp,#76]
add r3,lr
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
ldr lr,[sp,#20]
add r3,lr
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
ldr lr,[sp,#16]
add r1,lr
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
ldr lr,[sp,#56]
add r1,lr
ldr lr,[sp,#12]
add lr,lr,r11,ror #16
eor r7,lr,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add lr,lr,r11,ror #8
eor r7,lr,r7,ror #12
add lr,lr,r8,ror #16
eor r6,lr,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add lr,lr,r8,ror #8
eor r6,lr,r6,ror #12
str lr,[sp,#12]
ldr lr,[sp,#68]
add r0,lr
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
ldr lr,[sp,#28]
add r0,lr
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#8]
ldr r12,[sp,#24]
ldr lr,[sp,#40]
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r2,lr
ldr r12,[sp,#0]
ldr lr,[sp,#32]
add r3,lr
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
ldr lr,[sp,#44]
add r3,lr
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
ldr lr,[sp,#36]
add r1,lr
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
ldr lr,[sp,#16]
add r1,lr
ldr lr,[sp,#4]
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#4]
ldr lr,[sp,#60]
add r0,lr
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
ldr lr,[sp,#76]
add r0,lr
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#0]
ldr r12,[sp,#20]
ldr lr,[sp,#52]
add r2,r12
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
add r2,lr
ldr r12,[sp,#8]
ldr lr,[sp,#48]
add r3,lr
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
ldr lr,[sp,#40]
add r3,lr
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
ldr lr,[sp,#24]
add r1,lr
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
ldr lr,[sp,#64]
add r1,lr
ldr lr,[sp,#12]
add lr,lr,r11,ror #16
eor r7,lr,r7,ror #7
add r3,r3,r7,ror #12
eor r11,r3,r11,ror #16
add lr,lr,r11,ror #8
eor r7,lr,r7,ror #12
add lr,lr,r8,ror #16
eor r6,lr,r6,ror #7
add r1,r1,r6,ror #12
eor r8,r1,r8,ror #16
add lr,lr,r8,ror #8
eor r6,lr,r6,ror #12
str lr,[sp,#12]
ldr lr,[sp,#72]
add r0,lr
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
ldr lr,[sp,#56]
add r0,lr
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#8]
ldr r12,[sp,#28]
ldr lr,[sp,#32]
add r2,r12
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
add r2,lr
ldr r12,[sp,#44]
ldr lr,[sp,#68]
add r3,r12
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
add r3,lr
ldr r12,[sp,#0]
ldr lr,[sp,#4]
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r4,lr,r4,ror #12
eor r0,r12
eor r1,lr
ldr r12,[sp,#8]
eor r2,r12
ldr r12,[sp,#12]
eor r3,r12
eor r4,r4,r8,ror #1
ror r4,r4,#7
eor r5,r5,r9,ror #1
ror r5,r5,#7
eor r6,r6,r10,ror #1
ror r6,r6,#7
eor r7,r7,r11,ror #1
ror r7,r7,#7
ldr lr,[sp,#84]
cmp lr,#0x10000
bhs 1b
ldr r12,[sp,#96]
stm r12,{r0-r7}
add sp,#96
pop {r0,r4-r11,pc}
.size b3_absorb,.-b3_absorb
