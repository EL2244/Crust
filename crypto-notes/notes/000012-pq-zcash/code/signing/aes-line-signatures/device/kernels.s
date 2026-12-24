.syntax unified
.thumb
.section .text.hc,"ax"
.global hc
.type hc,%function
.thumb_func
hc:
push {r0,r3,r4-r11,lr}
sub sp,#80
add r12,r1,#32
ldm r12!,{r4-r11}
stm sp,{r4-r11}
ldm r12,{r4-r11}
add r12,sp,#32
stm r12,{r4-r11}
mov r8,r2
bic r9,r3,#0x80000000
mov r10,#64
mov r11,#27
ldm r1,{r0-r7}
ldr lr,[sp,#0]
movw r12,#58983
movt r12,#27145
add r0,r0,r4
add r0,r0,lr
ldr lr,[sp,#4]
eor r8,r0,r8
add r12,r12,r8,ror #16
eor r4,r12,r4
add r0,r0,r4,ror #12
add r0,r0,lr
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#64]
ldr lr,[sp,#8]
movw r12,#44677
movt r12,#47975
add r1,r1,r5
add r1,r1,lr
ldr lr,[sp,#12]
eor r9,r1,r9
add r12,r12,r9,ror #16
eor r5,r12,r5
add r1,r1,r5,ror #12
add r1,r1,lr
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#68]
ldr lr,[sp,#16]
movw r12,#62322
movt r12,#15470
add r2,r2,r6
add r2,r2,lr
ldr lr,[sp,#20]
eor r10,r2,r10
add r12,r12,r10,ror #16
eor r6,r12,r6
add r2,r2,r6,ror #12
add r2,r2,lr
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#72]
ldr lr,[sp,#24]
movw r12,#62778
movt r12,#42319
add r3,r3,r7
add r3,r3,lr
ldr lr,[sp,#28]
eor r11,r3,r11
add r12,r12,r11,ror #16
eor r7,r12,r7
add r3,r3,r7,ror #12
add r3,r3,lr
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#76]
ldr lr,[sp,#32]
ldr r12,[sp,#72]
add r0,r0,r5,ror #7
add r0,r0,lr
ldr lr,[sp,#36]
eor r11,r0,r11,ror #8
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
add r0,r0,lr
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#72]
ldr lr,[sp,#40]
ldr r12,[sp,#76]
add r1,r1,r6,ror #7
add r1,r1,lr
ldr lr,[sp,#44]
eor r8,r1,r8,ror #8
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
add r1,r1,lr
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#76]
ldr lr,[sp,#48]
ldr r12,[sp,#64]
add r2,r2,r7,ror #7
add r2,r2,lr
ldr lr,[sp,#52]
eor r9,r2,r9,ror #8
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
add r2,r2,lr
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#64]
ldr lr,[sp,#56]
ldr r12,[sp,#68]
add r3,r3,r4,ror #7
add r3,r3,lr
ldr lr,[sp,#60]
eor r10,r3,r10,ror #8
add r12,r12,r10,ror #16
eor r4,r12,r4,ror #7
add r3,r3,r4,ror #12
add r3,r3,lr
eor r10,r3,r10,ror #16
add r12,r12,r10,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#68]
ldr lr,[sp,#8]
ldr r12,[sp,#64]
add r0,r0,r4,ror #7
add r0,r0,lr
ldr lr,[sp,#24]
eor r8,r0,r8,ror #8
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
add r0,r0,lr
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#64]
ldr lr,[sp,#12]
ldr r12,[sp,#68]
add r1,r1,r5,ror #7
add r1,r1,lr
ldr lr,[sp,#40]
eor r9,r1,r9,ror #8
add r12,r12,r9,ror #16
eor r5,r12,r5,ror #7
add r1,r1,r5,ror #12
add r1,r1,lr
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#68]
ldr lr,[sp,#28]
ldr r12,[sp,#72]
add r2,r2,r6,ror #7
add r2,r2,lr
ldr lr,[sp,#0]
eor r10,r2,r10,ror #8
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
add r2,r2,lr
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#72]
ldr lr,[sp,#16]
ldr r12,[sp,#76]
add r3,r3,r7,ror #7
add r3,r3,lr
ldr lr,[sp,#52]
eor r11,r3,r11,ror #8
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
add r3,r3,lr
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#76]
ldr lr,[sp,#4]
ldr r12,[sp,#72]
add r0,r0,r5,ror #7
add r0,r0,lr
ldr lr,[sp,#44]
eor r11,r0,r11,ror #8
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
add r0,r0,lr
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#72]
ldr lr,[sp,#48]
ldr r12,[sp,#76]
add r1,r1,r6,ror #7
add r1,r1,lr
ldr lr,[sp,#20]
eor r8,r1,r8,ror #8
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
add r1,r1,lr
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#76]
ldr lr,[sp,#36]
ldr r12,[sp,#64]
add r2,r2,r7,ror #7
add r2,r2,lr
ldr lr,[sp,#56]
eor r9,r2,r9,ror #8
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
add r2,r2,lr
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#64]
ldr lr,[sp,#60]
ldr r12,[sp,#68]
add r3,r3,r4,ror #7
add r3,r3,lr
ldr lr,[sp,#32]
eor r10,r3,r10,ror #8
add r12,r12,r10,ror #16
eor r4,r12,r4,ror #7
add r3,r3,r4,ror #12
add r3,r3,lr
eor r10,r3,r10,ror #16
add r12,r12,r10,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#68]
ldr lr,[sp,#12]
ldr r12,[sp,#64]
add r0,r0,r4,ror #7
add r0,r0,lr
ldr lr,[sp,#16]
eor r8,r0,r8,ror #8
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
add r0,r0,lr
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#64]
ldr lr,[sp,#40]
ldr r12,[sp,#68]
add r1,r1,r5,ror #7
add r1,r1,lr
ldr lr,[sp,#48]
eor r9,r1,r9,ror #8
add r12,r12,r9,ror #16
eor r5,r12,r5,ror #7
add r1,r1,r5,ror #12
add r1,r1,lr
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#68]
ldr lr,[sp,#52]
ldr r12,[sp,#72]
add r2,r2,r6,ror #7
add r2,r2,lr
ldr lr,[sp,#8]
eor r10,r2,r10,ror #8
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
add r2,r2,lr
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#72]
ldr lr,[sp,#28]
ldr r12,[sp,#76]
add r3,r3,r7,ror #7
add r3,r3,lr
ldr lr,[sp,#56]
eor r11,r3,r11,ror #8
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
add r3,r3,lr
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#76]
ldr lr,[sp,#24]
ldr r12,[sp,#72]
add r0,r0,r5,ror #7
add r0,r0,lr
ldr lr,[sp,#20]
eor r11,r0,r11,ror #8
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
add r0,r0,lr
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#72]
ldr lr,[sp,#36]
ldr r12,[sp,#76]
add r1,r1,r6,ror #7
add r1,r1,lr
ldr lr,[sp,#0]
eor r8,r1,r8,ror #8
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
add r1,r1,lr
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#76]
ldr lr,[sp,#44]
ldr r12,[sp,#64]
add r2,r2,r7,ror #7
add r2,r2,lr
ldr lr,[sp,#60]
eor r9,r2,r9,ror #8
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
add r2,r2,lr
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#64]
ldr lr,[sp,#32]
ldr r12,[sp,#68]
add r3,r3,r4,ror #7
add r3,r3,lr
ldr lr,[sp,#4]
eor r10,r3,r10,ror #8
add r12,r12,r10,ror #16
eor r4,r12,r4,ror #7
add r3,r3,r4,ror #12
add r3,r3,lr
eor r10,r3,r10,ror #16
add r12,r12,r10,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#68]
ldr lr,[sp,#40]
ldr r12,[sp,#64]
add r0,r0,r4,ror #7
add r0,r0,lr
ldr lr,[sp,#28]
eor r8,r0,r8,ror #8
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
add r0,r0,lr
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#64]
ldr lr,[sp,#48]
ldr r12,[sp,#68]
add r1,r1,r5,ror #7
add r1,r1,lr
ldr lr,[sp,#36]
eor r9,r1,r9,ror #8
add r12,r12,r9,ror #16
eor r5,r12,r5,ror #7
add r1,r1,r5,ror #12
add r1,r1,lr
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#68]
ldr lr,[sp,#56]
ldr r12,[sp,#72]
add r2,r2,r6,ror #7
add r2,r2,lr
ldr lr,[sp,#12]
eor r10,r2,r10,ror #8
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
add r2,r2,lr
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#72]
ldr lr,[sp,#52]
ldr r12,[sp,#76]
add r3,r3,r7,ror #7
add r3,r3,lr
ldr lr,[sp,#60]
eor r11,r3,r11,ror #8
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
add r3,r3,lr
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#76]
ldr lr,[sp,#16]
ldr r12,[sp,#72]
add r0,r0,r5,ror #7
add r0,r0,lr
ldr lr,[sp,#0]
eor r11,r0,r11,ror #8
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
add r0,r0,lr
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#72]
ldr lr,[sp,#44]
ldr r12,[sp,#76]
add r1,r1,r6,ror #7
add r1,r1,lr
ldr lr,[sp,#8]
eor r8,r1,r8,ror #8
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
add r1,r1,lr
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#76]
ldr lr,[sp,#20]
ldr r12,[sp,#64]
add r2,r2,r7,ror #7
add r2,r2,lr
ldr lr,[sp,#32]
eor r9,r2,r9,ror #8
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
add r2,r2,lr
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#64]
ldr lr,[sp,#4]
ldr r12,[sp,#68]
add r3,r3,r4,ror #7
add r3,r3,lr
ldr lr,[sp,#24]
eor r10,r3,r10,ror #8
add r12,r12,r10,ror #16
eor r4,r12,r4,ror #7
add r3,r3,r4,ror #12
add r3,r3,lr
eor r10,r3,r10,ror #16
add r12,r12,r10,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#68]
ldr lr,[sp,#48]
ldr r12,[sp,#64]
add r0,r0,r4,ror #7
add r0,r0,lr
ldr lr,[sp,#52]
eor r8,r0,r8,ror #8
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
add r0,r0,lr
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#64]
ldr lr,[sp,#36]
ldr r12,[sp,#68]
add r1,r1,r5,ror #7
add r1,r1,lr
ldr lr,[sp,#44]
eor r9,r1,r9,ror #8
add r12,r12,r9,ror #16
eor r5,r12,r5,ror #7
add r1,r1,r5,ror #12
add r1,r1,lr
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#68]
ldr lr,[sp,#60]
ldr r12,[sp,#72]
add r2,r2,r6,ror #7
add r2,r2,lr
ldr lr,[sp,#40]
eor r10,r2,r10,ror #8
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
add r2,r2,lr
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#72]
ldr lr,[sp,#56]
ldr r12,[sp,#76]
add r3,r3,r7,ror #7
add r3,r3,lr
ldr lr,[sp,#32]
eor r11,r3,r11,ror #8
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
add r3,r3,lr
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#76]
ldr lr,[sp,#28]
ldr r12,[sp,#72]
add r0,r0,r5,ror #7
add r0,r0,lr
ldr lr,[sp,#8]
eor r11,r0,r11,ror #8
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
add r0,r0,lr
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#72]
ldr lr,[sp,#20]
ldr r12,[sp,#76]
add r1,r1,r6,ror #7
add r1,r1,lr
ldr lr,[sp,#12]
eor r8,r1,r8,ror #8
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
add r1,r1,lr
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#76]
ldr lr,[sp,#0]
ldr r12,[sp,#64]
add r2,r2,r7,ror #7
add r2,r2,lr
ldr lr,[sp,#4]
eor r9,r2,r9,ror #8
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
add r2,r2,lr
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#64]
ldr lr,[sp,#24]
ldr r12,[sp,#68]
add r3,r3,r4,ror #7
add r3,r3,lr
ldr lr,[sp,#16]
eor r10,r3,r10,ror #8
add r12,r12,r10,ror #16
eor r4,r12,r4,ror #7
add r3,r3,r4,ror #12
add r3,r3,lr
eor r10,r3,r10,ror #16
add r12,r12,r10,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#68]
ldr lr,[sp,#36]
ldr r12,[sp,#64]
add r0,r0,r4,ror #7
add r0,r0,lr
ldr lr,[sp,#56]
eor r8,r0,r8,ror #8
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
add r0,r0,lr
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#64]
ldr lr,[sp,#44]
ldr r12,[sp,#68]
add r1,r1,r5,ror #7
add r1,r1,lr
ldr lr,[sp,#20]
eor r9,r1,r9,ror #8
add r12,r12,r9,ror #16
eor r5,r12,r5,ror #7
add r1,r1,r5,ror #12
add r1,r1,lr
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#68]
ldr lr,[sp,#32]
ldr r12,[sp,#72]
add r2,r2,r6,ror #7
add r2,r2,lr
ldr lr,[sp,#48]
eor r10,r2,r10,ror #8
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
add r2,r2,lr
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#72]
ldr lr,[sp,#60]
ldr r12,[sp,#76]
add r3,r3,r7,ror #7
add r3,r3,lr
ldr lr,[sp,#4]
eor r11,r3,r11,ror #8
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
add r3,r3,lr
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#76]
ldr lr,[sp,#52]
ldr r12,[sp,#72]
add r0,r0,r5,ror #7
add r0,r0,lr
ldr lr,[sp,#12]
eor r11,r0,r11,ror #8
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
add r0,r0,lr
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#72]
ldr lr,[sp,#0]
ldr r12,[sp,#76]
add r1,r1,r6,ror #7
add r1,r1,lr
ldr lr,[sp,#40]
eor r8,r1,r8,ror #8
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
add r1,r1,lr
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#76]
ldr lr,[sp,#8]
ldr r12,[sp,#64]
add r2,r2,r7,ror #7
add r2,r2,lr
ldr lr,[sp,#24]
eor r9,r2,r9,ror #8
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
add r2,r2,lr
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#64]
ldr lr,[sp,#16]
ldr r12,[sp,#68]
add r3,r3,r4,ror #7
add r3,r3,lr
ldr lr,[sp,#28]
eor r10,r3,r10,ror #8
add r12,r12,r10,ror #16
eor r4,r12,r4,ror #7
add r3,r3,r4,ror #12
add r3,r3,lr
eor r10,r3,r10,ror #16
add r12,r12,r10,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#68]
ldr lr,[sp,#44]
ldr r12,[sp,#64]
add r0,r0,r4,ror #7
add r0,r0,lr
ldr lr,[sp,#60]
eor r8,r0,r8,ror #8
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
add r0,r0,lr
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#64]
ldr lr,[sp,#20]
ldr r12,[sp,#68]
add r1,r1,r5,ror #7
add r1,r1,lr
ldr lr,[sp,#0]
eor r9,r1,r9,ror #8
add r12,r12,r9,ror #16
eor r5,r12,r5,ror #7
add r1,r1,r5,ror #12
add r1,r1,lr
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#68]
ldr lr,[sp,#4]
ldr r12,[sp,#72]
add r2,r2,r6,ror #7
add r2,r2,lr
ldr lr,[sp,#36]
eor r10,r2,r10,ror #8
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
add r2,r2,lr
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#72]
ldr lr,[sp,#32]
ldr r12,[sp,#76]
add r3,r3,r7,ror #7
add r3,r3,lr
ldr lr,[sp,#24]
eor r11,r3,r11,ror #8
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
add r3,r3,lr
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#76]
ldr lr,[sp,#56]
ldr r12,[sp,#72]
add r0,r0,r5,ror #7
add r0,r0,lr
ldr lr,[sp,#40]
eor r11,r0,r11,ror #8
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
add r0,r0,lr
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#72]
ldr lr,[sp,#8]
ldr r12,[sp,#76]
add r1,r1,r6,ror #7
add r1,r1,lr
ldr lr,[sp,#48]
eor r8,r1,r8,ror #8
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
add r1,r1,lr
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#76]
ldr lr,[sp,#12]
ldr r12,[sp,#64]
add r2,r2,r7,ror #7
add r2,r2,lr
ldr lr,[sp,#16]
eor r9,r2,r9,ror #8
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
add r2,r2,lr
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#64]
ldr lr,[sp,#28]
ldr r12,[sp,#68]
add r3,r3,r4,ror #7
add r3,r3,lr
ldr lr,[sp,#52]
eor r10,r3,r10,ror #8
add r12,r12,r10,ror #16
eor r4,r12,r4,ror #7
add r3,r3,r4,ror #12
add r3,r3,lr
eor r10,r3,r10,ror #16
add r12,r12,r10,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#68]
eor r4,r4,r8,ror #1
ror r4,r4,#7
eor r5,r5,r9,ror #1
ror r5,r5,#7
eor r6,r6,r10,ror #1
ror r6,r6,#7
eor r7,r7,r11,ror #1
ror r7,r7,#7
ldr r12,[sp,#64]
ldr lr,[sp,#68]
eor r0,r12
eor r1,lr
ldr r12,[sp,#72]
ldr lr,[sp,#76]
eor r2,r12
eor r3,lr
add sp,#80
pop {r12,lr}
stm r12!,{r0-r5}
cmp lr,#0
bpl 1f
stm r12,{r6,r7}
1:pop {r4-r11,pc}
.size hc,.-hc
.section .text.search,"ax"
.global search
.type search,%function
.thumb_func
search:
push {r4-r11,lr}
sub sp,#144
add r12,r0,#32
ldm r12!,{r4-r11}
stm sp,{r4-r11}
ldm r12,{r4-r11}
add r12,sp,#32
stm r12,{r4-r11}
mov r8,#0
mov r9,r1
mov r10,#64
mov r11,#27
ldm r0,{r0-r7}
ldr lr,[sp,#0]
movw r12,#58983
movt r12,#27145
add r0,r0,r4
add r0,r0,lr
ldr lr,[sp,#4]
eor r8,r0,r8
add r12,r12,r8,ror #16
eor r4,r12,r4
add r0,r0,r4,ror #12
add r0,r0,lr
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#64]
ldr lr,[sp,#8]
movw r12,#44677
movt r12,#47975
add r1,r1,r5
add r1,r1,lr
ldr lr,[sp,#12]
eor r9,r1,r9
add r12,r12,r9,ror #16
eor r5,r12,r5
add r1,r1,r5,ror #12
add r1,r1,lr
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#68]
ldr lr,[sp,#16]
movw r12,#62322
movt r12,#15470
add r2,r2,r6
add r2,r2,lr
ldr lr,[sp,#20]
eor r10,r2,r10
add r12,r12,r10,ror #16
eor r6,r12,r6
add r2,r2,r6,ror #12
add r2,r2,lr
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#72]
ldr lr,[sp,#24]
movw r12,#62778
movt r12,#42319
add r3,r3,r7
add r3,r3,lr
ldr lr,[sp,#28]
eor r11,r3,r11
add r12,r12,r11,ror #16
eor r7,r12,r7
add r3,r3,r7,ror #12
add r3,r3,lr
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#76]
ldr lr,[sp,#32]
ldr r12,[sp,#72]
add r0,r0,r5,ror #7
add r0,r0,lr
ldr lr,[sp,#36]
eor r11,r0,r11,ror #8
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
add r0,r0,lr
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#72]
ldr lr,[sp,#40]
ldr r12,[sp,#76]
add r1,r1,r6,ror #7
add r1,r1,lr
ldr lr,[sp,#44]
eor r8,r1,r8,ror #8
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
add r1,r1,lr
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#76]
ldr lr,[sp,#48]
ldr r12,[sp,#64]
add r2,r2,r7,ror #7
add r2,r2,lr
ldr lr,[sp,#52]
eor r9,r2,r9,ror #8
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
add r2,r2,lr
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#64]
add r12,sp,#80
stm r12!,{r0-r11}
add lr,sp,#64
ldm lr,{r0-r3}
stm r12,{r0-r3}
1:add r12,sp,#128
ldm r12,{r0-r3}
add r12,sp,#64
stm r12!,{r0-r3}
ldm r12,{r0-r11}
ldr lr,[sp,#56]
ldr r12,[sp,#68]
add r3,r3,r4,ror #7
add r3,r3,lr
ldr lr,[sp,#60]
eor r10,r3,r10,ror #8
add r12,r12,r10,ror #16
eor r4,r12,r4,ror #7
add r3,r3,r4,ror #12
add r3,r3,lr
eor r10,r3,r10,ror #16
add r12,r12,r10,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#68]
ldr lr,[sp,#8]
ldr r12,[sp,#64]
add r0,r0,r4,ror #7
add r0,r0,lr
ldr lr,[sp,#24]
eor r8,r0,r8,ror #8
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
add r0,r0,lr
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#64]
ldr lr,[sp,#12]
ldr r12,[sp,#68]
add r1,r1,r5,ror #7
add r1,r1,lr
ldr lr,[sp,#40]
eor r9,r1,r9,ror #8
add r12,r12,r9,ror #16
eor r5,r12,r5,ror #7
add r1,r1,r5,ror #12
add r1,r1,lr
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#68]
ldr lr,[sp,#28]
ldr r12,[sp,#72]
add r2,r2,r6,ror #7
add r2,r2,lr
ldr lr,[sp,#0]
eor r10,r2,r10,ror #8
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
add r2,r2,lr
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#72]
ldr lr,[sp,#16]
ldr r12,[sp,#76]
add r3,r3,r7,ror #7
add r3,r3,lr
ldr lr,[sp,#52]
eor r11,r3,r11,ror #8
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
add r3,r3,lr
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#76]
ldr lr,[sp,#4]
ldr r12,[sp,#72]
add r0,r0,r5,ror #7
add r0,r0,lr
ldr lr,[sp,#44]
eor r11,r0,r11,ror #8
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
add r0,r0,lr
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#72]
ldr lr,[sp,#48]
ldr r12,[sp,#76]
add r1,r1,r6,ror #7
add r1,r1,lr
ldr lr,[sp,#20]
eor r8,r1,r8,ror #8
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
add r1,r1,lr
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#76]
ldr lr,[sp,#36]
ldr r12,[sp,#64]
add r2,r2,r7,ror #7
add r2,r2,lr
ldr lr,[sp,#56]
eor r9,r2,r9,ror #8
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
add r2,r2,lr
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#64]
ldr lr,[sp,#60]
ldr r12,[sp,#68]
add r3,r3,r4,ror #7
add r3,r3,lr
ldr lr,[sp,#32]
eor r10,r3,r10,ror #8
add r12,r12,r10,ror #16
eor r4,r12,r4,ror #7
add r3,r3,r4,ror #12
add r3,r3,lr
eor r10,r3,r10,ror #16
add r12,r12,r10,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#68]
ldr lr,[sp,#12]
ldr r12,[sp,#64]
add r0,r0,r4,ror #7
add r0,r0,lr
ldr lr,[sp,#16]
eor r8,r0,r8,ror #8
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
add r0,r0,lr
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#64]
ldr lr,[sp,#40]
ldr r12,[sp,#68]
add r1,r1,r5,ror #7
add r1,r1,lr
ldr lr,[sp,#48]
eor r9,r1,r9,ror #8
add r12,r12,r9,ror #16
eor r5,r12,r5,ror #7
add r1,r1,r5,ror #12
add r1,r1,lr
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#68]
ldr lr,[sp,#52]
ldr r12,[sp,#72]
add r2,r2,r6,ror #7
add r2,r2,lr
ldr lr,[sp,#8]
eor r10,r2,r10,ror #8
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
add r2,r2,lr
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#72]
ldr lr,[sp,#28]
ldr r12,[sp,#76]
add r3,r3,r7,ror #7
add r3,r3,lr
ldr lr,[sp,#56]
eor r11,r3,r11,ror #8
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
add r3,r3,lr
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#76]
ldr lr,[sp,#24]
ldr r12,[sp,#72]
add r0,r0,r5,ror #7
add r0,r0,lr
ldr lr,[sp,#20]
eor r11,r0,r11,ror #8
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
add r0,r0,lr
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#72]
ldr lr,[sp,#36]
ldr r12,[sp,#76]
add r1,r1,r6,ror #7
add r1,r1,lr
ldr lr,[sp,#0]
eor r8,r1,r8,ror #8
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
add r1,r1,lr
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#76]
ldr lr,[sp,#44]
ldr r12,[sp,#64]
add r2,r2,r7,ror #7
add r2,r2,lr
ldr lr,[sp,#60]
eor r9,r2,r9,ror #8
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
add r2,r2,lr
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#64]
ldr lr,[sp,#32]
ldr r12,[sp,#68]
add r3,r3,r4,ror #7
add r3,r3,lr
ldr lr,[sp,#4]
eor r10,r3,r10,ror #8
add r12,r12,r10,ror #16
eor r4,r12,r4,ror #7
add r3,r3,r4,ror #12
add r3,r3,lr
eor r10,r3,r10,ror #16
add r12,r12,r10,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#68]
ldr lr,[sp,#40]
ldr r12,[sp,#64]
add r0,r0,r4,ror #7
add r0,r0,lr
ldr lr,[sp,#28]
eor r8,r0,r8,ror #8
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
add r0,r0,lr
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#64]
ldr lr,[sp,#48]
ldr r12,[sp,#68]
add r1,r1,r5,ror #7
add r1,r1,lr
ldr lr,[sp,#36]
eor r9,r1,r9,ror #8
add r12,r12,r9,ror #16
eor r5,r12,r5,ror #7
add r1,r1,r5,ror #12
add r1,r1,lr
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#68]
ldr lr,[sp,#56]
ldr r12,[sp,#72]
add r2,r2,r6,ror #7
add r2,r2,lr
ldr lr,[sp,#12]
eor r10,r2,r10,ror #8
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
add r2,r2,lr
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#72]
ldr lr,[sp,#52]
ldr r12,[sp,#76]
add r3,r3,r7,ror #7
add r3,r3,lr
ldr lr,[sp,#60]
eor r11,r3,r11,ror #8
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
add r3,r3,lr
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#76]
ldr lr,[sp,#16]
ldr r12,[sp,#72]
add r0,r0,r5,ror #7
add r0,r0,lr
ldr lr,[sp,#0]
eor r11,r0,r11,ror #8
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
add r0,r0,lr
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#72]
ldr lr,[sp,#44]
ldr r12,[sp,#76]
add r1,r1,r6,ror #7
add r1,r1,lr
ldr lr,[sp,#8]
eor r8,r1,r8,ror #8
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
add r1,r1,lr
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#76]
ldr lr,[sp,#20]
ldr r12,[sp,#64]
add r2,r2,r7,ror #7
add r2,r2,lr
ldr lr,[sp,#32]
eor r9,r2,r9,ror #8
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
add r2,r2,lr
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#64]
ldr lr,[sp,#4]
ldr r12,[sp,#68]
add r3,r3,r4,ror #7
add r3,r3,lr
ldr lr,[sp,#24]
eor r10,r3,r10,ror #8
add r12,r12,r10,ror #16
eor r4,r12,r4,ror #7
add r3,r3,r4,ror #12
add r3,r3,lr
eor r10,r3,r10,ror #16
add r12,r12,r10,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#68]
ldr lr,[sp,#48]
ldr r12,[sp,#64]
add r0,r0,r4,ror #7
add r0,r0,lr
ldr lr,[sp,#52]
eor r8,r0,r8,ror #8
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
add r0,r0,lr
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#64]
ldr lr,[sp,#36]
ldr r12,[sp,#68]
add r1,r1,r5,ror #7
add r1,r1,lr
ldr lr,[sp,#44]
eor r9,r1,r9,ror #8
add r12,r12,r9,ror #16
eor r5,r12,r5,ror #7
add r1,r1,r5,ror #12
add r1,r1,lr
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#68]
ldr lr,[sp,#60]
ldr r12,[sp,#72]
add r2,r2,r6,ror #7
add r2,r2,lr
ldr lr,[sp,#40]
eor r10,r2,r10,ror #8
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
add r2,r2,lr
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#72]
ldr lr,[sp,#56]
ldr r12,[sp,#76]
add r3,r3,r7,ror #7
add r3,r3,lr
ldr lr,[sp,#32]
eor r11,r3,r11,ror #8
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
add r3,r3,lr
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#76]
ldr lr,[sp,#28]
ldr r12,[sp,#72]
add r0,r0,r5,ror #7
add r0,r0,lr
ldr lr,[sp,#8]
eor r11,r0,r11,ror #8
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
add r0,r0,lr
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#72]
ldr lr,[sp,#20]
ldr r12,[sp,#76]
add r1,r1,r6,ror #7
add r1,r1,lr
ldr lr,[sp,#12]
eor r8,r1,r8,ror #8
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
add r1,r1,lr
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#76]
ldr lr,[sp,#0]
ldr r12,[sp,#64]
add r2,r2,r7,ror #7
add r2,r2,lr
ldr lr,[sp,#4]
eor r9,r2,r9,ror #8
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
add r2,r2,lr
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#64]
ldr lr,[sp,#24]
ldr r12,[sp,#68]
add r3,r3,r4,ror #7
add r3,r3,lr
ldr lr,[sp,#16]
eor r10,r3,r10,ror #8
add r12,r12,r10,ror #16
eor r4,r12,r4,ror #7
add r3,r3,r4,ror #12
add r3,r3,lr
eor r10,r3,r10,ror #16
add r12,r12,r10,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#68]
ldr lr,[sp,#36]
ldr r12,[sp,#64]
add r0,r0,r4,ror #7
add r0,r0,lr
ldr lr,[sp,#56]
eor r8,r0,r8,ror #8
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
add r0,r0,lr
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#64]
ldr lr,[sp,#44]
ldr r12,[sp,#68]
add r1,r1,r5,ror #7
add r1,r1,lr
ldr lr,[sp,#20]
eor r9,r1,r9,ror #8
add r12,r12,r9,ror #16
eor r5,r12,r5,ror #7
add r1,r1,r5,ror #12
add r1,r1,lr
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#68]
ldr lr,[sp,#32]
ldr r12,[sp,#72]
add r2,r2,r6,ror #7
add r2,r2,lr
ldr lr,[sp,#48]
eor r10,r2,r10,ror #8
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
add r2,r2,lr
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#72]
ldr lr,[sp,#60]
ldr r12,[sp,#76]
add r3,r3,r7,ror #7
add r3,r3,lr
ldr lr,[sp,#4]
eor r11,r3,r11,ror #8
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
add r3,r3,lr
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#76]
ldr lr,[sp,#52]
ldr r12,[sp,#72]
add r0,r0,r5,ror #7
add r0,r0,lr
ldr lr,[sp,#12]
eor r11,r0,r11,ror #8
add r12,r12,r11,ror #16
eor r5,r12,r5,ror #7
add r0,r0,r5,ror #12
add r0,r0,lr
eor r11,r0,r11,ror #16
add r12,r12,r11,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#72]
ldr lr,[sp,#0]
ldr r12,[sp,#76]
add r1,r1,r6,ror #7
add r1,r1,lr
ldr lr,[sp,#40]
eor r8,r1,r8,ror #8
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
add r1,r1,lr
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#76]
ldr lr,[sp,#8]
ldr r12,[sp,#64]
add r2,r2,r7,ror #7
add r2,r2,lr
ldr lr,[sp,#24]
eor r9,r2,r9,ror #8
add r12,r12,r9,ror #16
eor r7,r12,r7,ror #7
add r2,r2,r7,ror #12
add r2,r2,lr
eor r9,r2,r9,ror #16
add r12,r12,r9,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#64]
ldr lr,[sp,#16]
ldr r12,[sp,#68]
add r3,r3,r4,ror #7
add r3,r3,lr
ldr lr,[sp,#28]
eor r10,r3,r10,ror #8
add r12,r12,r10,ror #16
eor r4,r12,r4,ror #7
add r3,r3,r4,ror #12
add r3,r3,lr
eor r10,r3,r10,ror #16
add r12,r12,r10,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#68]
ldr lr,[sp,#44]
ldr r12,[sp,#64]
add r0,r0,r4,ror #7
add r0,r0,lr
ldr lr,[sp,#60]
eor r8,r0,r8,ror #8
add r12,r12,r8,ror #16
eor r4,r12,r4,ror #7
add r0,r0,r4,ror #12
add r0,r0,lr
eor r8,r0,r8,ror #16
add r12,r12,r8,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#64]
ldr lr,[sp,#20]
ldr r12,[sp,#68]
add r1,r1,r5,ror #7
add r1,r1,lr
ldr lr,[sp,#0]
eor r9,r1,r9,ror #8
add r12,r12,r9,ror #16
eor r5,r12,r5,ror #7
add r1,r1,r5,ror #12
add r1,r1,lr
eor r9,r1,r9,ror #16
add r12,r12,r9,ror #8
eor r5,r12,r5,ror #12
str r12,[sp,#68]
ldr lr,[sp,#4]
ldr r12,[sp,#72]
add r2,r2,r6,ror #7
add r2,r2,lr
ldr lr,[sp,#36]
eor r10,r2,r10,ror #8
add r12,r12,r10,ror #16
eor r6,r12,r6,ror #7
add r2,r2,r6,ror #12
add r2,r2,lr
eor r10,r2,r10,ror #16
add r12,r12,r10,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#72]
ldr lr,[sp,#32]
ldr r12,[sp,#76]
add r3,r3,r7,ror #7
add r3,r3,lr
ldr lr,[sp,#24]
eor r11,r3,r11,ror #8
add r12,r12,r11,ror #16
eor r7,r12,r7,ror #7
add r3,r3,r7,ror #12
add r3,r3,lr
eor r11,r3,r11,ror #16
add r12,r12,r11,ror #8
eor r7,r12,r7,ror #12
str r12,[sp,#76]
ldr lr,[sp,#8]
ldr r12,[sp,#76]
add r1,r1,r6,ror #7
add r1,r1,lr
ldr lr,[sp,#48]
eor r8,r1,r8,ror #8
add r12,r12,r8,ror #16
eor r6,r12,r6,ror #7
add r1,r1,r6,ror #12
add r1,r1,lr
eor r8,r1,r8,ror #16
add r12,r12,r8,ror #8
eor r6,r12,r6,ror #12
str r12,[sp,#76]
ldr lr,[sp,#28]
ldr r12,[sp,#68]
add r3,r3,r4,ror #7
add r3,r3,lr
ldr lr,[sp,#52]
eor r10,r3,r10,ror #8
add r12,r12,r10,ror #16
eor r4,r12,r4,ror #7
add r3,r3,r4,ror #12
add r3,r3,lr
eor r10,r3,r10,ror #16
add r12,r12,r10,ror #8
eor r4,r12,r4,ror #12
str r12,[sp,#68]
ldr r12,[sp,#76]
eor r3,r12
eor r4,r4,r8,ror #1
ubfx r4,r4,#7,#4
ldr r0,[sp,#56]
orrs r4,r4,r3,lsr #24
beq 2f
add r0,#1
str r0,[sp,#56]
b 1b
2:add sp,#144
pop {r4-r11,pc}
.size search,.-search
.section .text.kma,"ax"
.global kma
.type kma,%function
.thumb_func
kma:
push {r0,r4-r11,lr}
ldm r1,{r3,r4}
eor r5,r3,r4
ldm r2,{r6,r7}
eor r8,r6,r7
push {r3-r8}
ldr r3,[sp,#0]
ldr r7,[sp,#12]
and r0,r3,#286331153
and r4,r7,#286331153
and r1,r3,#572662306
and r5,r7,#572662306
and r2,r3,#1145324612
and r6,r7,#1145324612
and r3,r3,#2290649224
and r7,r7,#2290649224
umull r8,r9,r0,r4
umlal r8,r9,r1,r7
umull r10,r11,r2,r6
eor r8,r10
eor r9,r11
umull r10,r11,r3,r5
eor r8,r10
eor r9,r11
and r12,r8,#286331153
and lr,r9,#286331153
umull r8,r9,r0,r5
umlal r8,r9,r2,r7
umull r10,r11,r1,r4
umlal r10,r11,r3,r6
eor r8,r10
eor r9,r11
and r8,#572662306
and r9,#572662306
orr r12,r8
orr lr,r9
umull r8,r9,r0,r6
umlal r8,r9,r3,r7
umull r10,r11,r1,r5
eor r8,r10
eor r9,r11
umull r10,r11,r2,r4
eor r8,r10
eor r9,r11
and r8,#1145324612
and r9,#1145324612
orr r12,r8
orr lr,r9
umull r8,r9,r0,r7
umull r10,r11,r1,r6
eor r8,r10
eor r9,r11
umull r10,r11,r2,r5
eor r8,r10
eor r9,r11
umull r10,r11,r3,r4
eor r8,r10
eor r9,r11
and r8,#2290649224
and r9,#2290649224
orr r12,r8
orr lr,r9
str r12,[sp,#0]
str lr,[sp,#12]
ldr r3,[sp,#4]
ldr r7,[sp,#16]
and r0,r3,#286331153
and r4,r7,#286331153
and r1,r3,#572662306
and r5,r7,#572662306
and r2,r3,#1145324612
and r6,r7,#1145324612
and r3,r3,#2290649224
and r7,r7,#2290649224
umull r8,r9,r0,r4
umlal r8,r9,r1,r7
umull r10,r11,r2,r6
eor r8,r10
eor r9,r11
umull r10,r11,r3,r5
eor r8,r10
eor r9,r11
and r12,r8,#286331153
and lr,r9,#286331153
umull r8,r9,r0,r5
umlal r8,r9,r2,r7
umull r10,r11,r1,r4
umlal r10,r11,r3,r6
eor r8,r10
eor r9,r11
and r8,#572662306
and r9,#572662306
orr r12,r8
orr lr,r9
umull r8,r9,r0,r6
umlal r8,r9,r3,r7
umull r10,r11,r1,r5
eor r8,r10
eor r9,r11
umull r10,r11,r2,r4
eor r8,r10
eor r9,r11
and r8,#1145324612
and r9,#1145324612
orr r12,r8
orr lr,r9
umull r8,r9,r0,r7
umull r10,r11,r1,r6
eor r8,r10
eor r9,r11
umull r10,r11,r2,r5
eor r8,r10
eor r9,r11
umull r10,r11,r3,r4
eor r8,r10
eor r9,r11
and r8,#2290649224
and r9,#2290649224
orr r12,r8
orr lr,r9
str r12,[sp,#4]
str lr,[sp,#16]
ldr r3,[sp,#8]
ldr r7,[sp,#20]
and r0,r3,#286331153
and r4,r7,#286331153
and r1,r3,#572662306
and r5,r7,#572662306
and r2,r3,#1145324612
and r6,r7,#1145324612
and r3,r3,#2290649224
and r7,r7,#2290649224
umull r8,r9,r0,r4
umlal r8,r9,r1,r7
umull r10,r11,r2,r6
eor r8,r10
eor r9,r11
umull r10,r11,r3,r5
eor r8,r10
eor r9,r11
and r12,r8,#286331153
and lr,r9,#286331153
umull r8,r9,r0,r5
umlal r8,r9,r2,r7
umull r10,r11,r1,r4
umlal r10,r11,r3,r6
eor r8,r10
eor r9,r11
and r8,#572662306
and r9,#572662306
orr r12,r8
orr lr,r9
umull r8,r9,r0,r6
umlal r8,r9,r3,r7
umull r10,r11,r1,r5
eor r8,r10
eor r9,r11
umull r10,r11,r2,r4
eor r8,r10
eor r9,r11
and r8,#1145324612
and r9,#1145324612
orr r12,r8
orr lr,r9
umull r8,r9,r0,r7
umull r10,r11,r1,r6
eor r8,r10
eor r9,r11
umull r10,r11,r2,r5
eor r8,r10
eor r9,r11
umull r10,r11,r3,r4
eor r8,r10
eor r9,r11
and r8,#2290649224
and r9,#2290649224
orr r12,r8
orr lr,r9
str r12,[sp,#8]
str lr,[sp,#20]
ldr r0,[sp,#0]
ldr r1,[sp,#12]
ldr r2,[sp,#4]
ldr r3,[sp,#16]
ldr r12,[sp,#8]
ldr lr,[sp,#20]
eor r1,r2
eor r2,r1,r3
eor r2,lr
eor r1,r0
eor r1,r12
eor r1,r3
eor r1,r1,r3,lsl #1
eor r2,r2,r3,lsr #31
eor r1,r1,r3,lsl #3
eor r2,r2,r3,lsr #29
eor r1,r1,r3,lsl #4
eor r2,r2,r3,lsr #28
eor r0,r2
eor r0,r0,r2,lsl #1
eor r1,r1,r2,lsr #31
eor r0,r0,r2,lsl #3
eor r1,r1,r2,lsr #29
eor r0,r0,r2,lsl #4
eor r1,r1,r2,lsr #28
ldr r12,[sp,#24]
add sp,#28
ldm r12,{r2,r3}
eor r0,r2
eor r1,r3
stm r12,{r0,r1}
pop {r4-r11,pc}
.size kma,.-kma
.section .text.g64,"ax"
.global g64
.type g64,%function
.thumb_func
g64:
push {r4-r11,lr}
mov lr,r2
ldm r0,{r2,r3}
push {r0,r3}
mov r0,#0
mov r3,#0
1:ldm r1!,{r4-r11}
.global g64_mask
g64_mask:sbfx r12,r2,#0,#1
and r4,r12
and r5,r12
eor r0,r4
eor r3,r5
sbfx r12,r2,#1,#1
and r6,r12
and r7,r12
eor r0,r6
eor r3,r7
sbfx r12,r2,#2,#1
and r8,r12
and r9,r12
eor r0,r8
eor r3,r9
sbfx r12,r2,#3,#1
and r10,r12
and r11,r12
eor r0,r10
eor r3,r11
lsr r2,#4
subs lr,#1
tst lr,#7
bne 1b
ldr r2,[sp,#4]
cmp lr,#0
bne 1b
pop {r1,r2}
stm r1,{r0,r3}
pop {r4-r11,pc}
.size g64,.-g64
.section .text.addleaf3,"ax"
.global addleaf3
.type addleaf3,%function
.thumb_func
addleaf3:
push {r4-r11,lr}
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
add r0,#24
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
add r0,#24
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
add r0,#24
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
add r0,#24
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
add r0,#24
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
ldm r0,{r2,r3}
ldm r1!,{r8,r9}
eor r2,r8
eor r3,r9
stm r0!,{r2,r3}
pop {r4-r11,pc}
.size addleaf3,.-addleaf3
.section .text.addleaf4,"ax"
.global addleaf4
.type addleaf4,%function
.thumb_func
addleaf4:
push {r4-r11,lr}
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
add r0,#32
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
ldm r0,{r2,r3,r4,r5}
ldm r1!,{r8,r9,r10,r11}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
stm r0!,{r2,r3,r4,r5}
add r0,#32
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
ldm r0,{r2,r3,r4,r5}
ldm r1!,{r8,r9,r10,r11}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
stm r0!,{r2,r3,r4,r5}
add r0,#32
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
ldm r0,{r2,r3,r4,r5}
ldm r1!,{r8,r9,r10,r11}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
stm r0!,{r2,r3,r4,r5}
add r0,#32
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
ldm r0,{r2,r3,r4,r5}
ldm r1!,{r8,r9,r10,r11}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
stm r0!,{r2,r3,r4,r5}
add r0,#32
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
ldm r0,{r2,r3,r4,r5}
ldm r1!,{r8,r9,r10,r11}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
stm r0!,{r2,r3,r4,r5}
add r0,#32
ldm r0,{r2,r3,r4,r5,r6,r7}
ldm r1!,{r8,r9,r10,r11,r12,lr}
eor r2,r8
eor r3,r9
eor r4,r10
eor r5,r11
eor r6,r12
eor r7,lr
stm r0!,{r2,r3,r4,r5,r6,r7}
pop {r4-r11,pc}
.size addleaf4,.-addleaf4
