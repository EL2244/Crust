@ Written by kernels.py.
.syntax unified
.thumb
.fpu fpv4-sp-d16
.section .text.b3_label,"ax"
.global b3_label
.type b3_label,%function
.thumb_func
b3_label:
push {r0,r4-r11,lr}
sub sp,#96
add lr,sp,#16
ldm r2!,{r4-r11}
stm lr!,{r4-r11}
ldm r2,{r4-r11}
stm lr!,{r4-r11}
ldm r3,{r8,r9}
mov r10,#64
mov r11,#27
ldm r1,{r0-r7}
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
add lr,lr,r10,ror #16
eor r4,lr,r4,ror #7
add r3,r3,r4,ror #12
eor r10,r3,r10,ror #16
add lr,lr,r10,ror #8
eor r0,r12
eor r1,lr
ldr r12,[sp,#8]
eor r2,r12
ldr r12,[sp,#12]
eor r3,r12
ldr r12,[sp,#96]
stm r12,{r0-r3}
add sp,#96
pop {r0,r4-r11,pc}
.size b3_label,.-b3_label
.section .text.b3_digest,"ax"
.global b3_digest
.type b3_digest,%function
.thumb_func
b3_digest:
push {r0,r4-r11,lr}
sub sp,#96
add lr,sp,#16
ldm r2!,{r4-r11}
stm lr!,{r4-r11}
ldm r2,{r4-r11}
stm lr!,{r4-r11}
ldm r3,{r8,r9}
mov r10,#64
mov r11,#27
ldm r1,{r0-r7}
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
ldr r12,[sp,#96]
stm r12,{r0-r7}
add sp,#96
pop {r0,r4-r11,pc}
.size b3_digest,.-b3_digest
.section .text.b3_stream,"ax"
.global b3_stream
.type b3_stream,%function
.thumb_func
b3_stream:
push {r0,r4-r11,lr}
sub sp,#96
str r2,[sp,#76]
str r1,[sp,#80]
add lr,sp,#4
ldm r1!,{r4-r11}
stm lr!,{r4-r11}
ldm r1!,{r4-r11}
stm lr!,{r4-r11}
ldm r1!,{r4-r5}
stm lr!,{r4-r5}
ldm r1,{r0-r11,r12}
ldr lr,[sp,#76]
add r0,lr
eor r11,r0,r11
ldr lr,[sp,#48]
add r0,lr
add r12,r12,r11,ror #16
eor r5,r12,r5
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
add r12,r12,r10
eor r6,r12,r6
add r2,r2,r6,ror #12
eor r10,r2,r10
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
ldr lr,[sp,#8]
str r12,[sp,#0]
ldr r12,[sp,#52]
add r1,r1,r5,ror #7
eor r9,r1,r9
add r1,r12
add lr,lr,r9,ror #16
eor r5,lr,r5,ror #7
add r1,r1,r5,ror #12
eor r9,r1,r9,ror #16
add lr,lr,r9,ror #8
eor r5,lr,r5,ror #12
str lr,[sp,#8]
ldr r12,[sp,#24]
ldr lr,[sp,#40]
add r0,r12
add r0,r0,r4
eor r8,r0,r8
add r0,lr
ldr r12,[sp,#4]
ldr lr,[sp,#64]
eor r11,r3,r11,ror #8
add r3,lr
add r12,r12,r8,ror #16
eor r4,r12,r4
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
ldr lr,[sp,#60]
add r1,lr
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
ldr lr,[sp,#36]
add r1,lr
ldr lr,[sp,#12]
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
ldr r12,[sp,#20]
ldr lr,[sp,#56]
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
add r0,lr
ldr r12,[sp,#0]
ldr lr,[sp,#72]
add r3,lr
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
ldr lr,[sp,#76]
add r3,lr
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
ldr lr,[sp,#52]
add r1,lr
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
ldr lr,[sp,#60]
add r1,lr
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
ldr lr,[sp,#64]
add r2,lr
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
ldr lr,[sp,#24]
add r2,lr
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#0]
ldr r12,[sp,#28]
ldr lr,[sp,#32]
add r0,r12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add r0,lr
ldr r12,[sp,#4]
ldr lr,[sp,#44]
add r3,lr
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
ldr lr,[sp,#68]
add r3,lr
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
ldr lr,[sp,#48]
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
ldr r12,[sp,#40]
ldr lr,[sp,#36]
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
add r0,lr
ldr r12,[sp,#0]
ldr lr,[sp,#76]
add r3,lr
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
ldr lr,[sp,#20]
add r3,lr
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
ldr lr,[sp,#60]
add r1,lr
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
ldr lr,[sp,#48]
add r1,lr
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
ldr lr,[sp,#68]
add r2,lr
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
ldr lr,[sp,#28]
add r2,lr
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#0]
ldr r12,[sp,#52]
ldr lr,[sp,#44]
add r0,r12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add r0,lr
ldr r12,[sp,#4]
ldr lr,[sp,#64]
add r3,lr
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
ldr lr,[sp,#72]
add r3,lr
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
ldr lr,[sp,#56]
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
ldr lr,[sp,#36]
add r2,lr
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
ldr lr,[sp,#76]
add r2,lr
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#4]
ldr r12,[sp,#32]
ldr lr,[sp,#16]
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
add r0,lr
ldr r12,[sp,#0]
ldr lr,[sp,#20]
add r3,lr
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
ldr lr,[sp,#40]
add r3,lr
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
ldr lr,[sp,#48]
add r1,lr
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
ldr lr,[sp,#56]
add r1,lr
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
ldr lr,[sp,#72]
add r2,lr
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
ldr lr,[sp,#52]
add r2,lr
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#0]
ldr r12,[sp,#60]
ldr lr,[sp,#64]
add r0,r12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add r0,lr
ldr r12,[sp,#4]
ldr lr,[sp,#68]
add r3,lr
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
ldr lr,[sp,#76]
add r3,lr
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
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
ldr r12,[sp,#44]
ldr lr,[sp,#24]
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
add r0,lr
ldr r12,[sp,#0]
ldr lr,[sp,#40]
add r3,lr
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
ldr lr,[sp,#32]
add r3,lr
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
ldr lr,[sp,#56]
add r1,lr
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
ldr lr,[sp,#36]
add r1,lr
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
ldr lr,[sp,#76]
add r2,lr
add r2,r2,r6,ror #7
eor r10,r2,r10,ror #8
ldr lr,[sp,#60]
add r2,lr
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#0]
ldr r12,[sp,#48]
ldr lr,[sp,#68]
add r0,r12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add r0,lr
ldr r12,[sp,#4]
ldr lr,[sp,#72]
add r3,lr
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
ldr lr,[sp,#20]
add r3,lr
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
ldr lr,[sp,#16]
add r1,lr
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
ldr lr,[sp,#52]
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
ldr lr,[sp,#24]
add r2,lr
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
ldr lr,[sp,#40]
add r2,lr
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#4]
ldr r12,[sp,#64]
ldr lr,[sp,#28]
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
add r0,lr
ldr r12,[sp,#0]
ldr lr,[sp,#32]
add r3,lr
add r3,r3,r4,ror #7
eor r10,r3,r10,ror #8
ldr lr,[sp,#44]
add r3,lr
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
ldr lr,[sp,#36]
add r1,lr
add r1,r1,r5,ror #7
eor r9,r1,r9,ror #8
ldr lr,[sp,#16]
add r1,lr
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
str r12,[sp,#0]
ldr r12,[sp,#56]
ldr lr,[sp,#72]
add r0,r12
add r0,r0,r4,ror #7
eor r8,r0,r8,ror #8
add r0,lr
ldr r12,[sp,#4]
ldr lr,[sp,#76]
add r3,lr
add r3,r3,r7,ror #7
eor r11,r3,r11,ror #8
ldr lr,[sp,#40]
add r3,lr
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
ldr lr,[sp,#24]
add r1,lr
add r1,r1,r6,ror #7
eor r8,r1,r8,ror #8
ldr lr,[sp,#60]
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
ldr lr,[sp,#28]
add r2,lr
add r2,r2,r7,ror #7
eor r9,r2,r9,ror #8
ldr lr,[sp,#32]
add r2,lr
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#4]
ldr r12,[sp,#68]
ldr lr,[sp,#52]
add r0,r12
add r0,r0,r5,ror #7
eor r11,r0,r11,ror #8
add r0,lr
ldr r12,[sp,#44]
ldr lr,[sp,#64]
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
eor r2,r12
eor r1,lr
str r12,[sp,#0]
str lr,[sp,#8]
ldr r12,[sp,#4]
eor r0,r12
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
ldr r12,[sp,#96]
ldr lr,[sp,#80]
stm r12!,{r0-r7}
add lr,#124
ldm lr,{r0-r7}
eor r4,r4,r8,ror #8
ldr r8,[sp,#4]
eor r0,r8
eor r5,r5,r9,ror #8
ldr r9,[sp,#8]
eor r1,r9
eor r6,r6,r10,ror #8
ldr r10,[sp,#0]
eor r2,r10
eor r7,r7,r11,ror #8
ldr r11,[sp,#12]
eor r3,r11
stm r12,{r0-r7}
add sp,#96
pop {r0,r4-r11,pc}
.size b3_stream,.-b3_stream
