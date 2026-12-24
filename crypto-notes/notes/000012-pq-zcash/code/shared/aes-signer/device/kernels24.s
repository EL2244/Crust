.syntax unified
.thumb
.section .text.hc,"ax"
.global hc
.type hc,%function
.thumb_func
hc:
push {r0,r1,r4-r11,lr}
sub sp,#80
ldm r2!,{r4-r11}
mov r12,sp
stm r12!,{r4-r11}
ldm r2,{r4-r11}
stm r12!,{r4-r11}
mov r8,r3
.ifdef WHOLE
ldr r11,[sp,#124]
mov r9,#0
uxtb r10,r11
ubfx r11,r11,#8,#8
.else
ldr r9,[sp,#124]
bic r9,#0x80000000
mov r10,#64
mov r11,#27
.endif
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
ldr r12,[sp,#80]
ldr lr,[sp,#124]
stm r12!,{r0-r7}
cmp lr,#0
bpl 1f
ldr r0,[sp,#84]
ldm r0,{r0-r7}
eor r4,r4,r8,ror #8
eor r5,r5,r9,ror #8
eor r6,r6,r10,ror #8
eor r7,r7,r11,ror #8
add lr,sp,#64
ldm lr,{r8-r11}
eor r0,r8
eor r1,r9
eor r2,r10
eor r3,r11
stm r12,{r0-r7}
1:add sp,#88
pop {r4-r11,pc}
.size hc,.-hc
.section .text.bfm,"ax"
.global bfm
.type bfm,%function
.thumb_func
bfm:
push {r4-r11,lr}
ldr r4,[r1,#0]
ldr r5,[r1,#12]
ldr r6,[r1,#24]
ldr r7,[r1,#36]
eor r8,r4,r5
eor r9,r4,r6
eor r10,r5,r6
eor r11,r8,r6
str r4,[r3,#16]
str r5,[r3,#32]
str r8,[r3,#48]
str r6,[r3,#64]
str r9,[r3,#80]
str r10,[r3,#96]
str r11,[r3,#112]
str r7,[r3,#128]
eor r4,r7
eor r5,r7
eor r8,r7
eor r6,r7
eor r9,r7
eor r10,r7
eor r11,r7
str r4,[r3,#144]
str r5,[r3,#160]
str r8,[r3,#176]
str r6,[r3,#192]
str r9,[r3,#208]
str r10,[r3,#224]
str r11,[r3,#240]
ldr r4,[r1,#4]
ldr r5,[r1,#16]
ldr r6,[r1,#28]
ldr r7,[r1,#40]
eor r8,r4,r5
eor r9,r4,r6
eor r10,r5,r6
eor r11,r8,r6
str r4,[r3,#20]
str r5,[r3,#36]
str r8,[r3,#52]
str r6,[r3,#68]
str r9,[r3,#84]
str r10,[r3,#100]
str r11,[r3,#116]
str r7,[r3,#132]
eor r4,r7
eor r5,r7
eor r8,r7
eor r6,r7
eor r9,r7
eor r10,r7
eor r11,r7
str r4,[r3,#148]
str r5,[r3,#164]
str r8,[r3,#180]
str r6,[r3,#196]
str r9,[r3,#212]
str r10,[r3,#228]
str r11,[r3,#244]
ldr r4,[r1,#8]
ldr r5,[r1,#20]
ldr r6,[r1,#32]
ldr r7,[r1,#44]
eor r8,r4,r5
eor r9,r4,r6
eor r10,r5,r6
eor r11,r8,r6
str r4,[r3,#24]
str r5,[r3,#40]
str r8,[r3,#56]
str r6,[r3,#72]
str r9,[r3,#88]
str r10,[r3,#104]
str r11,[r3,#120]
str r7,[r3,#136]
eor r4,r7
eor r5,r7
eor r8,r7
eor r6,r7
eor r9,r7
eor r10,r7
eor r11,r7
str r4,[r3,#152]
str r5,[r3,#168]
str r8,[r3,#184]
str r6,[r3,#200]
str r9,[r3,#216]
str r10,[r3,#232]
str r11,[r3,#248]
ldr r4,[r1,#48]
ldr r5,[r1,#60]
ldr r6,[r1,#72]
ldr r7,[r1,#84]
eor r8,r4,r5
eor r9,r4,r6
eor r10,r5,r6
eor r11,r8,r6
str r4,[r3,#272]
str r5,[r3,#288]
str r8,[r3,#304]
str r6,[r3,#320]
str r9,[r3,#336]
str r10,[r3,#352]
str r11,[r3,#368]
str r7,[r3,#384]
eor r4,r7
eor r5,r7
eor r8,r7
eor r6,r7
eor r9,r7
eor r10,r7
eor r11,r7
str r4,[r3,#400]
str r5,[r3,#416]
str r8,[r3,#432]
str r6,[r3,#448]
str r9,[r3,#464]
str r10,[r3,#480]
str r11,[r3,#496]
ldr r4,[r1,#52]
ldr r5,[r1,#64]
ldr r6,[r1,#76]
ldr r7,[r1,#88]
eor r8,r4,r5
eor r9,r4,r6
eor r10,r5,r6
eor r11,r8,r6
str r4,[r3,#276]
str r5,[r3,#292]
str r8,[r3,#308]
str r6,[r3,#324]
str r9,[r3,#340]
str r10,[r3,#356]
str r11,[r3,#372]
str r7,[r3,#388]
eor r4,r7
eor r5,r7
eor r8,r7
eor r6,r7
eor r9,r7
eor r10,r7
eor r11,r7
str r4,[r3,#404]
str r5,[r3,#420]
str r8,[r3,#436]
str r6,[r3,#452]
str r9,[r3,#468]
str r10,[r3,#484]
str r11,[r3,#500]
ldr r4,[r1,#56]
ldr r5,[r1,#68]
ldr r6,[r1,#80]
ldr r7,[r1,#92]
eor r8,r4,r5
eor r9,r4,r6
eor r10,r5,r6
eor r11,r8,r6
str r4,[r3,#280]
str r5,[r3,#296]
str r8,[r3,#312]
str r6,[r3,#328]
str r9,[r3,#344]
str r10,[r3,#360]
str r11,[r3,#376]
str r7,[r3,#392]
eor r4,r7
eor r5,r7
eor r8,r7
eor r6,r7
eor r9,r7
eor r10,r7
eor r11,r7
str r4,[r3,#408]
str r5,[r3,#424]
str r8,[r3,#440]
str r6,[r3,#456]
str r9,[r3,#472]
str r10,[r3,#488]
str r11,[r3,#504]
ldr r4,[r1,#96]
ldr r5,[r1,#108]
ldr r6,[r1,#120]
ldr r7,[r1,#132]
eor r8,r4,r5
eor r9,r4,r6
eor r10,r5,r6
eor r11,r8,r6
str r4,[r3,#528]
str r5,[r3,#544]
str r8,[r3,#560]
str r6,[r3,#576]
str r9,[r3,#592]
str r10,[r3,#608]
str r11,[r3,#624]
str r7,[r3,#640]
eor r4,r7
eor r5,r7
eor r8,r7
eor r6,r7
eor r9,r7
eor r10,r7
eor r11,r7
str r4,[r3,#656]
str r5,[r3,#672]
str r8,[r3,#688]
str r6,[r3,#704]
str r9,[r3,#720]
str r10,[r3,#736]
str r11,[r3,#752]
ldr r4,[r1,#100]
ldr r5,[r1,#112]
ldr r6,[r1,#124]
ldr r7,[r1,#136]
eor r8,r4,r5
eor r9,r4,r6
eor r10,r5,r6
eor r11,r8,r6
str r4,[r3,#532]
str r5,[r3,#548]
str r8,[r3,#564]
str r6,[r3,#580]
str r9,[r3,#596]
str r10,[r3,#612]
str r11,[r3,#628]
str r7,[r3,#644]
eor r4,r7
eor r5,r7
eor r8,r7
eor r6,r7
eor r9,r7
eor r10,r7
eor r11,r7
str r4,[r3,#660]
str r5,[r3,#676]
str r8,[r3,#692]
str r6,[r3,#708]
str r9,[r3,#724]
str r10,[r3,#740]
str r11,[r3,#756]
ldr r4,[r1,#104]
ldr r5,[r1,#116]
ldr r6,[r1,#128]
ldr r7,[r1,#140]
eor r8,r4,r5
eor r9,r4,r6
eor r10,r5,r6
eor r11,r8,r6
str r4,[r3,#536]
str r5,[r3,#552]
str r8,[r3,#568]
str r6,[r3,#584]
str r9,[r3,#600]
str r10,[r3,#616]
str r11,[r3,#632]
str r7,[r3,#648]
eor r4,r7
eor r5,r7
eor r8,r7
eor r6,r7
eor r9,r7
eor r10,r7
eor r11,r7
str r4,[r3,#664]
str r5,[r3,#680]
str r8,[r3,#696]
str r6,[r3,#712]
str r9,[r3,#728]
str r10,[r3,#744]
str r11,[r3,#760]
ldr r4,[r1,#144]
ldr r5,[r1,#156]
ldr r6,[r1,#168]
ldr r7,[r1,#180]
eor r8,r4,r5
eor r9,r4,r6
eor r10,r5,r6
eor r11,r8,r6
str r4,[r3,#784]
str r5,[r3,#800]
str r8,[r3,#816]
str r6,[r3,#832]
str r9,[r3,#848]
str r10,[r3,#864]
str r11,[r3,#880]
str r7,[r3,#896]
eor r4,r7
eor r5,r7
eor r8,r7
eor r6,r7
eor r9,r7
eor r10,r7
eor r11,r7
str r4,[r3,#912]
str r5,[r3,#928]
str r8,[r3,#944]
str r6,[r3,#960]
str r9,[r3,#976]
str r10,[r3,#992]
str r11,[r3,#1008]
ldr r4,[r1,#148]
ldr r5,[r1,#160]
ldr r6,[r1,#172]
ldr r7,[r1,#184]
eor r8,r4,r5
eor r9,r4,r6
eor r10,r5,r6
eor r11,r8,r6
str r4,[r3,#788]
str r5,[r3,#804]
str r8,[r3,#820]
str r6,[r3,#836]
str r9,[r3,#852]
str r10,[r3,#868]
str r11,[r3,#884]
str r7,[r3,#900]
eor r4,r7
eor r5,r7
eor r8,r7
eor r6,r7
eor r9,r7
eor r10,r7
eor r11,r7
str r4,[r3,#916]
str r5,[r3,#932]
str r8,[r3,#948]
str r6,[r3,#964]
str r9,[r3,#980]
str r10,[r3,#996]
str r11,[r3,#1012]
ldr r4,[r1,#152]
ldr r5,[r1,#164]
ldr r6,[r1,#176]
ldr r7,[r1,#188]
eor r8,r4,r5
eor r9,r4,r6
eor r10,r5,r6
eor r11,r8,r6
str r4,[r3,#792]
str r5,[r3,#808]
str r8,[r3,#824]
str r6,[r3,#840]
str r9,[r3,#856]
str r10,[r3,#872]
str r11,[r3,#888]
str r7,[r3,#904]
eor r4,r7
eor r5,r7
eor r8,r7
eor r6,r7
eor r9,r7
eor r10,r7
eor r11,r7
str r4,[r3,#920]
str r5,[r3,#936]
str r8,[r3,#952]
str r6,[r3,#968]
str r9,[r3,#984]
str r10,[r3,#1000]
str r11,[r3,#1016]
ldr r10,[r2,#0]
uxtab r11,r3,r10,ror #0
uxtab r12,r3,r10,ror #8
ldr r4,[r0,#0]
ldr r5,[r0,#4]
ldr r6,[r0,#8]
ldr r7,[r11,#0]
ldr r8,[r11,#4]
ldr r11,[r11,#8]
ldr r9,[r12,#256]
ldr lr,[r12,#260]
ldr r12,[r12,#264]
eor r4,r7
eor r5,r8
eor r6,r11
eor r4,r9
eor r5,lr
eor r6,r12
uxtab r11,r3,r10,ror #16
uxtab r12,r3,r10,ror #24
ldr r7,[r11,#512]
ldr r8,[r11,#516]
ldr r11,[r11,#520]
ldr r9,[r12,#768]
ldr lr,[r12,#772]
ldr r12,[r12,#776]
eor r4,r7
eor r5,r8
eor r6,r11
eor r4,r9
eor r5,lr
eor r6,r12
str r4,[r0,#0]
str r5,[r0,#4]
str r6,[r0,#8]
ldr r10,[r2,#4]
uxtab r11,r3,r10,ror #0
uxtab r12,r3,r10,ror #8
ldr r4,[r0,#12]
ldr r5,[r0,#16]
ldr r6,[r0,#20]
ldr r7,[r11,#0]
ldr r8,[r11,#4]
ldr r11,[r11,#8]
ldr r9,[r12,#256]
ldr lr,[r12,#260]
ldr r12,[r12,#264]
eor r4,r7
eor r5,r8
eor r6,r11
eor r4,r9
eor r5,lr
eor r6,r12
uxtab r11,r3,r10,ror #16
uxtab r12,r3,r10,ror #24
ldr r7,[r11,#512]
ldr r8,[r11,#516]
ldr r11,[r11,#520]
ldr r9,[r12,#768]
ldr lr,[r12,#772]
ldr r12,[r12,#776]
eor r4,r7
eor r5,r8
eor r6,r11
eor r4,r9
eor r5,lr
eor r6,r12
str r4,[r0,#12]
str r5,[r0,#16]
str r6,[r0,#20]
ldr r10,[r2,#8]
uxtab r11,r3,r10,ror #0
uxtab r12,r3,r10,ror #8
ldr r4,[r0,#24]
ldr r5,[r0,#28]
ldr r6,[r0,#32]
ldr r7,[r11,#0]
ldr r8,[r11,#4]
ldr r11,[r11,#8]
ldr r9,[r12,#256]
ldr lr,[r12,#260]
ldr r12,[r12,#264]
eor r4,r7
eor r5,r8
eor r6,r11
eor r4,r9
eor r5,lr
eor r6,r12
uxtab r11,r3,r10,ror #16
uxtab r12,r3,r10,ror #24
ldr r7,[r11,#512]
ldr r8,[r11,#516]
ldr r11,[r11,#520]
ldr r9,[r12,#768]
ldr lr,[r12,#772]
ldr r12,[r12,#776]
eor r4,r7
eor r5,r8
eor r6,r11
eor r4,r9
eor r5,lr
eor r6,r12
str r4,[r0,#24]
str r5,[r0,#28]
str r6,[r0,#32]
ldr r10,[r2,#12]
uxtab r11,r3,r10,ror #0
uxtab r12,r3,r10,ror #8
ldr r4,[r0,#36]
ldr r5,[r0,#40]
ldr r6,[r0,#44]
ldr r7,[r11,#0]
ldr r8,[r11,#4]
ldr r11,[r11,#8]
ldr r9,[r12,#256]
ldr lr,[r12,#260]
ldr r12,[r12,#264]
eor r4,r7
eor r5,r8
eor r6,r11
eor r4,r9
eor r5,lr
eor r6,r12
uxtab r11,r3,r10,ror #16
uxtab r12,r3,r10,ror #24
ldr r7,[r11,#512]
ldr r8,[r11,#516]
ldr r11,[r11,#520]
ldr r9,[r12,#768]
ldr lr,[r12,#772]
ldr r12,[r12,#776]
eor r4,r7
eor r5,r8
eor r6,r11
eor r4,r9
eor r5,lr
eor r6,r12
str r4,[r0,#36]
str r5,[r0,#40]
str r6,[r0,#44]
ldr r10,[r2,#16]
uxtab r11,r3,r10,ror #0
uxtab r12,r3,r10,ror #8
ldr r4,[r0,#48]
ldr r5,[r0,#52]
ldr r6,[r0,#56]
ldr r7,[r11,#0]
ldr r8,[r11,#4]
ldr r11,[r11,#8]
ldr r9,[r12,#256]
ldr lr,[r12,#260]
ldr r12,[r12,#264]
eor r4,r7
eor r5,r8
eor r6,r11
eor r4,r9
eor r5,lr
eor r6,r12
uxtab r11,r3,r10,ror #16
uxtab r12,r3,r10,ror #24
ldr r7,[r11,#512]
ldr r8,[r11,#516]
ldr r11,[r11,#520]
ldr r9,[r12,#768]
ldr lr,[r12,#772]
ldr r12,[r12,#776]
eor r4,r7
eor r5,r8
eor r6,r11
eor r4,r9
eor r5,lr
eor r6,r12
str r4,[r0,#48]
str r5,[r0,#52]
str r6,[r0,#56]
ldr r10,[r2,#20]
uxtab r11,r3,r10,ror #0
uxtab r12,r3,r10,ror #8
ldr r4,[r0,#60]
ldr r5,[r0,#64]
ldr r6,[r0,#68]
ldr r7,[r11,#0]
ldr r8,[r11,#4]
ldr r11,[r11,#8]
ldr r9,[r12,#256]
ldr lr,[r12,#260]
ldr r12,[r12,#264]
eor r4,r7
eor r5,r8
eor r6,r11
eor r4,r9
eor r5,lr
eor r6,r12
uxtab r11,r3,r10,ror #16
uxtab r12,r3,r10,ror #24
ldr r7,[r11,#512]
ldr r8,[r11,#516]
ldr r11,[r11,#520]
ldr r9,[r12,#768]
ldr lr,[r12,#772]
ldr r12,[r12,#776]
eor r4,r7
eor r5,r8
eor r6,r11
eor r4,r9
eor r5,lr
eor r6,r12
str r4,[r0,#60]
str r5,[r0,#64]
str r6,[r0,#68]
ldr r10,[r2,#24]
uxtab r11,r3,r10,ror #0
uxtab r12,r3,r10,ror #8
ldr r4,[r0,#72]
ldr r5,[r0,#76]
ldr r6,[r0,#80]
ldr r7,[r11,#0]
ldr r8,[r11,#4]
ldr r11,[r11,#8]
ldr r9,[r12,#256]
ldr lr,[r12,#260]
ldr r12,[r12,#264]
eor r4,r7
eor r5,r8
eor r6,r11
eor r4,r9
eor r5,lr
eor r6,r12
uxtab r11,r3,r10,ror #16
uxtab r12,r3,r10,ror #24
ldr r7,[r11,#512]
ldr r8,[r11,#516]
ldr r11,[r11,#520]
ldr r9,[r12,#768]
ldr lr,[r12,#772]
ldr r12,[r12,#776]
eor r4,r7
eor r5,r8
eor r6,r11
eor r4,r9
eor r5,lr
eor r6,r12
str r4,[r0,#72]
str r5,[r0,#76]
str r6,[r0,#80]
ldr r10,[r2,#28]
uxtab r11,r3,r10,ror #0
uxtab r12,r3,r10,ror #8
ldr r4,[r0,#84]
ldr r5,[r0,#88]
ldr r6,[r0,#92]
ldr r7,[r11,#0]
ldr r8,[r11,#4]
ldr r11,[r11,#8]
ldr r9,[r12,#256]
ldr lr,[r12,#260]
ldr r12,[r12,#264]
eor r4,r7
eor r5,r8
eor r6,r11
eor r4,r9
eor r5,lr
eor r6,r12
uxtab r11,r3,r10,ror #16
uxtab r12,r3,r10,ror #24
ldr r7,[r11,#512]
ldr r8,[r11,#516]
ldr r11,[r11,#520]
ldr r9,[r12,#768]
ldr lr,[r12,#772]
ldr r12,[r12,#776]
eor r4,r7
eor r5,r8
eor r6,r11
eor r4,r9
eor r5,lr
eor r6,r12
str r4,[r0,#84]
str r5,[r0,#88]
str r6,[r0,#92]
ldr r10,[r2,#32]
uxtab r11,r3,r10,ror #0
uxtab r12,r3,r10,ror #8
ldr r4,[r0,#96]
ldr r5,[r0,#100]
ldr r6,[r0,#104]
ldr r7,[r11,#0]
ldr r8,[r11,#4]
ldr r11,[r11,#8]
ldr r9,[r12,#256]
ldr lr,[r12,#260]
ldr r12,[r12,#264]
eor r4,r7
eor r5,r8
eor r6,r11
eor r4,r9
eor r5,lr
eor r6,r12
uxtab r11,r3,r10,ror #16
uxtab r12,r3,r10,ror #24
ldr r7,[r11,#512]
ldr r8,[r11,#516]
ldr r11,[r11,#520]
ldr r9,[r12,#768]
ldr lr,[r12,#772]
ldr r12,[r12,#776]
eor r4,r7
eor r5,r8
eor r6,r11
eor r4,r9
eor r5,lr
eor r6,r12
str r4,[r0,#96]
str r5,[r0,#100]
str r6,[r0,#104]
ldr r10,[r2,#36]
uxtab r11,r3,r10,ror #0
uxtab r12,r3,r10,ror #8
ldr r4,[r0,#108]
ldr r5,[r0,#112]
ldr r6,[r0,#116]
ldr r7,[r11,#0]
ldr r8,[r11,#4]
ldr r11,[r11,#8]
ldr r9,[r12,#256]
ldr lr,[r12,#260]
ldr r12,[r12,#264]
eor r4,r7
eor r5,r8
eor r6,r11
eor r4,r9
eor r5,lr
eor r6,r12
uxtab r11,r3,r10,ror #16
uxtab r12,r3,r10,ror #24
ldr r7,[r11,#512]
ldr r8,[r11,#516]
ldr r11,[r11,#520]
ldr r9,[r12,#768]
ldr lr,[r12,#772]
ldr r12,[r12,#776]
eor r4,r7
eor r5,r8
eor r6,r11
eor r4,r9
eor r5,lr
eor r6,r12
str r4,[r0,#108]
str r5,[r0,#112]
str r6,[r0,#116]
ldr r10,[r2,#40]
uxtab r11,r3,r10,ror #0
uxtab r12,r3,r10,ror #8
ldr r4,[r0,#120]
ldr r5,[r0,#124]
ldr r6,[r0,#128]
ldr r7,[r11,#0]
ldr r8,[r11,#4]
ldr r11,[r11,#8]
ldr r9,[r12,#256]
ldr lr,[r12,#260]
ldr r12,[r12,#264]
eor r4,r7
eor r5,r8
eor r6,r11
eor r4,r9
eor r5,lr
eor r6,r12
uxtab r11,r3,r10,ror #16
uxtab r12,r3,r10,ror #24
ldr r7,[r11,#512]
ldr r8,[r11,#516]
ldr r11,[r11,#520]
ldr r9,[r12,#768]
ldr lr,[r12,#772]
ldr r12,[r12,#776]
eor r4,r7
eor r5,r8
eor r6,r11
eor r4,r9
eor r5,lr
eor r6,r12
str r4,[r0,#120]
str r5,[r0,#124]
str r6,[r0,#128]
ldr r10,[r2,#44]
uxtab r11,r3,r10,ror #0
uxtab r12,r3,r10,ror #8
ldr r4,[r0,#132]
ldr r5,[r0,#136]
ldr r6,[r0,#140]
ldr r7,[r11,#0]
ldr r8,[r11,#4]
ldr r11,[r11,#8]
ldr r9,[r12,#256]
ldr lr,[r12,#260]
ldr r12,[r12,#264]
eor r4,r7
eor r5,r8
eor r6,r11
eor r4,r9
eor r5,lr
eor r6,r12
uxtab r11,r3,r10,ror #16
uxtab r12,r3,r10,ror #24
ldr r7,[r11,#512]
ldr r8,[r11,#516]
ldr r11,[r11,#520]
ldr r9,[r12,#768]
ldr lr,[r12,#772]
ldr r12,[r12,#776]
eor r4,r7
eor r5,r8
eor r6,r11
eor r4,r9
eor r5,lr
eor r6,r12
str r4,[r0,#132]
str r5,[r0,#136]
str r6,[r0,#140]
ldr r10,[r2,#48]
uxtab r11,r3,r10,ror #0
uxtab r12,r3,r10,ror #8
ldr r4,[r0,#144]
ldr r5,[r0,#148]
ldr r6,[r0,#152]
ldr r7,[r11,#0]
ldr r8,[r11,#4]
ldr r11,[r11,#8]
ldr r9,[r12,#256]
ldr lr,[r12,#260]
ldr r12,[r12,#264]
eor r4,r7
eor r5,r8
eor r6,r11
eor r4,r9
eor r5,lr
eor r6,r12
uxtab r11,r3,r10,ror #16
uxtab r12,r3,r10,ror #24
ldr r7,[r11,#512]
ldr r8,[r11,#516]
ldr r11,[r11,#520]
ldr r9,[r12,#768]
ldr lr,[r12,#772]
ldr r12,[r12,#776]
eor r4,r7
eor r5,r8
eor r6,r11
eor r4,r9
eor r5,lr
eor r6,r12
str r4,[r0,#144]
str r5,[r0,#148]
str r6,[r0,#152]
ldr r10,[r2,#52]
uxtab r11,r3,r10,ror #0
uxtab r12,r3,r10,ror #8
ldr r4,[r0,#156]
ldr r5,[r0,#160]
ldr r6,[r0,#164]
ldr r7,[r11,#0]
ldr r8,[r11,#4]
ldr r11,[r11,#8]
ldr r9,[r12,#256]
ldr lr,[r12,#260]
ldr r12,[r12,#264]
eor r4,r7
eor r5,r8
eor r6,r11
eor r4,r9
eor r5,lr
eor r6,r12
uxtab r11,r3,r10,ror #16
uxtab r12,r3,r10,ror #24
ldr r7,[r11,#512]
ldr r8,[r11,#516]
ldr r11,[r11,#520]
ldr r9,[r12,#768]
ldr lr,[r12,#772]
ldr r12,[r12,#776]
eor r4,r7
eor r5,r8
eor r6,r11
eor r4,r9
eor r5,lr
eor r6,r12
str r4,[r0,#156]
str r5,[r0,#160]
str r6,[r0,#164]
ldr r10,[r2,#56]
uxtab r11,r3,r10,ror #0
uxtab r12,r3,r10,ror #8
ldr r4,[r0,#168]
ldr r5,[r0,#172]
ldr r6,[r0,#176]
ldr r7,[r11,#0]
ldr r8,[r11,#4]
ldr r11,[r11,#8]
ldr r9,[r12,#256]
ldr lr,[r12,#260]
ldr r12,[r12,#264]
eor r4,r7
eor r5,r8
eor r6,r11
eor r4,r9
eor r5,lr
eor r6,r12
uxtab r11,r3,r10,ror #16
uxtab r12,r3,r10,ror #24
ldr r7,[r11,#512]
ldr r8,[r11,#516]
ldr r11,[r11,#520]
ldr r9,[r12,#768]
ldr lr,[r12,#772]
ldr r12,[r12,#776]
eor r4,r7
eor r5,r8
eor r6,r11
eor r4,r9
eor r5,lr
eor r6,r12
str r4,[r0,#168]
str r5,[r0,#172]
str r6,[r0,#176]
ldr r10,[r2,#60]
uxtab r11,r3,r10,ror #0
uxtab r12,r3,r10,ror #8
ldr r4,[r0,#180]
ldr r5,[r0,#184]
ldr r6,[r0,#188]
ldr r7,[r11,#0]
ldr r8,[r11,#4]
ldr r11,[r11,#8]
ldr r9,[r12,#256]
ldr lr,[r12,#260]
ldr r12,[r12,#264]
eor r4,r7
eor r5,r8
eor r6,r11
eor r4,r9
eor r5,lr
eor r6,r12
uxtab r11,r3,r10,ror #16
uxtab r12,r3,r10,ror #24
ldr r7,[r11,#512]
ldr r8,[r11,#516]
ldr r11,[r11,#520]
ldr r9,[r12,#768]
ldr lr,[r12,#772]
ldr r12,[r12,#776]
eor r4,r7
eor r5,r8
eor r6,r11
eor r4,r9
eor r5,lr
eor r6,r12
str r4,[r0,#180]
str r5,[r0,#184]
str r6,[r0,#188]
pop {r4-r11,pc}
.size bfm,.-bfm
.section .text.gath,"ax"
.global gath
.type gath,%function
.thumb_func
gath:
push {r4-r11}
ldm r0,{r4-r7}
1:ldm r1!,{r8-r11}
sbfx r12,r2,#0,#1
and r8,r12
eor r4,r8
and r9,r12
eor r5,r9
and r10,r12
eor r6,r10
and r11,r12
eor r7,r11
ldm r1!,{r8-r11}
sbfx r12,r2,#1,#1
and r8,r12
eor r4,r8
and r9,r12
eor r5,r9
and r10,r12
eor r6,r10
and r11,r12
eor r7,r11
lsr r2,#2
subs r3,#2
bne 1b
stm r0,{r4-r7}
pop {r4-r11}
bx lr
.size gath,.-gath
.section .text.macc,"ax"
.global macc
.type macc,%function
.thumb_func
macc:
push {r4-r11}
ldm r1,{r4-r7}
1:ldm r0,{r8-r11}
sbfx r12,r2,#0,#1
and r1,r12,r4
eor r8,r1
and r1,r12,r5
eor r9,r1
and r1,r12,r6
eor r10,r1
and r1,r12,r7
eor r11,r1
stm r0!,{r8-r11}
ldm r0,{r8-r11}
sbfx r12,r2,#1,#1
and r1,r12,r4
eor r8,r1
and r1,r12,r5
eor r9,r1
and r1,r12,r6
eor r10,r1
and r1,r12,r7
eor r11,r1
stm r0!,{r8-r11}
ldm r0,{r8-r11}
sbfx r12,r2,#2,#1
and r1,r12,r4
eor r8,r1
and r1,r12,r5
eor r9,r1
and r1,r12,r6
eor r10,r1
and r1,r12,r7
eor r11,r1
stm r0!,{r8-r11}
ldm r0,{r8-r11}
sbfx r12,r2,#3,#1
and r1,r12,r4
eor r8,r1
and r1,r12,r5
eor r9,r1
and r1,r12,r6
eor r10,r1
and r1,r12,r7
eor r11,r1
stm r0!,{r8-r11}
lsr r2,#4
subs r3,#4
bne 1b
pop {r4-r11}
bx lr
.size macc,.-macc
.section .text.cpy,"ax"
.global cpy
.type cpy,%function
.thumb_func
cpy:
push {r4-r11}
cbz r2,2f
1:ldm r1!,{r4-r11}
stm r0!,{r4-r11}
ldm r1!,{r4-r11}
stm r0!,{r4-r11}
ldm r1!,{r4-r11}
stm r0!,{r4-r11}
ldm r1!,{r4-r11}
stm r0!,{r4-r11}
ldm r1!,{r4-r11}
stm r0!,{r4-r11}
ldm r1!,{r4-r11}
stm r0!,{r4-r11}
subs r2,#1
bne 1b
2:pop {r4-r11}
bx lr
.size cpy,.-cpy
.section .text.mul,"ax"
.global mul
.type mul,%function
.thumb_func
mul:
push {r0,r4-r11,lr}
ldm r1,{r3,r4,r6,r7}
eor r5,r3,r4
eor r8,r6,r7
eor r9,r3,r6
eor r10,r4,r7
eor r11,r9,r10
push {r3-r11}
ldm r2,{r3,r4,r6,r7}
eor r5,r3,r4
eor r8,r6,r7
eor r9,r3,r6
eor r10,r4,r7
eor r11,r9,r10
push {r3-r11}
ldr r3,[sp,#0]
ldr r7,[sp,#36]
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
str lr,[sp,#36]
ldr r3,[sp,#4]
ldr r7,[sp,#40]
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
str lr,[sp,#40]
ldr r3,[sp,#8]
ldr r7,[sp,#44]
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
str lr,[sp,#44]
ldr r3,[sp,#12]
ldr r7,[sp,#48]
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
str r12,[sp,#12]
str lr,[sp,#48]
ldr r3,[sp,#16]
ldr r7,[sp,#52]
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
str r12,[sp,#16]
str lr,[sp,#52]
ldr r3,[sp,#20]
ldr r7,[sp,#56]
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
str r12,[sp,#20]
str lr,[sp,#56]
ldr r3,[sp,#24]
ldr r7,[sp,#60]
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
str r12,[sp,#24]
str lr,[sp,#60]
ldr r3,[sp,#28]
ldr r7,[sp,#64]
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
str r12,[sp,#28]
str lr,[sp,#64]
ldr r3,[sp,#32]
ldr r7,[sp,#68]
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
str r12,[sp,#32]
str lr,[sp,#68]
ldr r0,[sp,#0]
ldr r1,[sp,#36]
ldr r2,[sp,#4]
ldr r3,[sp,#40]
ldr r12,[sp,#8]
ldr lr,[sp,#44]
eor r1,r2
eor r2,r1,r3
eor r2,lr
eor r1,r0
eor r1,r12
ldr r4,[sp,#12]
ldr r5,[sp,#48]
ldr r6,[sp,#16]
ldr r7,[sp,#52]
ldr r12,[sp,#20]
ldr lr,[sp,#56]
eor r5,r6
eor r6,r5,r7
eor r6,lr
eor r5,r4
eor r5,r12
ldr r8,[sp,#24]
ldr r9,[sp,#60]
ldr r10,[sp,#28]
ldr r11,[sp,#64]
ldr r12,[sp,#32]
ldr lr,[sp,#68]
eor r9,r10
eor r10,r9,r11
eor r10,lr
eor r9,r8
eor r9,r12
eor r8,r0
eor r9,r1
eor r10,r2
eor r11,r3
eor r9,r11
eor r9,r9,r11,lsl #1
eor r10,r10,r11,lsr #31
eor r9,r9,r11,lsl #3
eor r10,r10,r11,lsr #29
eor r9,r9,r11,lsl #4
eor r10,r10,r11,lsr #28
eor r8,r10
eor r8,r8,r10,lsl #1
eor r9,r9,r10,lsr #31
eor r8,r8,r10,lsl #3
eor r9,r9,r10,lsr #29
eor r8,r8,r10,lsl #4
eor r9,r9,r10,lsr #28
eor r5,r7
eor r5,r5,r7,lsl #1
eor r6,r6,r7,lsr #31
eor r5,r5,r7,lsl #3
eor r6,r6,r7,lsr #29
eor r5,r5,r7,lsl #4
eor r6,r6,r7,lsr #28
eor r4,r6
eor r4,r4,r6,lsl #1
eor r5,r5,r6,lsr #31
eor r4,r4,r6,lsl #3
eor r5,r5,r6,lsr #29
eor r4,r4,r6,lsl #4
eor r5,r5,r6,lsr #28
eor r1,r1,r4,lsl #29
eor r2,r2,r4,lsr #3
eor r2,r2,r5,lsl #29
eor r3,r3,r5,lsr #3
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
ldr r12,[sp,#72]
add sp,#76
stm r12,{r0,r1,r8,r9}
pop {r4-r11,pc}
.size mul,.-mul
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
.section .text.pm2,"ax"
.global pm2
.type pm2,%function
.thumb_func
pm2:
push {r4-r11,lr}
mov r4,#0
mov r5,#0
mov r6,#0
mov r7,#0
mov lr,#4
1:ldr r3,[r2],#4
ubfx r11,r3,#0,#2
add r11,r1,r11,lsl #4
ldr r8,[r11,#0]
ldr r9,[r11,#4]
ldr r10,[r11,#8]
ldr r11,[r11,#12]
eor r4,r8
eor r5,r9
eor r6,r10
eor r7,r11
ubfx r11,r3,#2,#2
add r11,r1,r11,lsl #4
ldr r8,[r11,#64]
ldr r9,[r11,#68]
ldr r10,[r11,#72]
ldr r11,[r11,#76]
eor r4,r8
eor r5,r9
eor r6,r10
eor r7,r11
ubfx r11,r3,#4,#2
add r11,r1,r11,lsl #4
ldr r8,[r11,#128]
ldr r9,[r11,#132]
ldr r10,[r11,#136]
ldr r11,[r11,#140]
eor r4,r8
eor r5,r9
eor r6,r10
eor r7,r11
ubfx r11,r3,#6,#2
add r11,r1,r11,lsl #4
ldr r8,[r11,#192]
ldr r9,[r11,#196]
ldr r10,[r11,#200]
ldr r11,[r11,#204]
eor r4,r8
eor r5,r9
eor r6,r10
eor r7,r11
ubfx r11,r3,#8,#2
add r11,r1,r11,lsl #4
ldr r8,[r11,#256]
ldr r9,[r11,#260]
ldr r10,[r11,#264]
ldr r11,[r11,#268]
eor r4,r8
eor r5,r9
eor r6,r10
eor r7,r11
ubfx r11,r3,#10,#2
add r11,r1,r11,lsl #4
ldr r8,[r11,#320]
ldr r9,[r11,#324]
ldr r10,[r11,#328]
ldr r11,[r11,#332]
eor r4,r8
eor r5,r9
eor r6,r10
eor r7,r11
ubfx r11,r3,#12,#2
add r11,r1,r11,lsl #4
ldr r8,[r11,#384]
ldr r9,[r11,#388]
ldr r10,[r11,#392]
ldr r11,[r11,#396]
eor r4,r8
eor r5,r9
eor r6,r10
eor r7,r11
ubfx r11,r3,#14,#2
add r11,r1,r11,lsl #4
ldr r8,[r11,#448]
ldr r9,[r11,#452]
ldr r10,[r11,#456]
ldr r11,[r11,#460]
eor r4,r8
eor r5,r9
eor r6,r10
eor r7,r11
ubfx r11,r3,#16,#2
add r11,r1,r11,lsl #4
ldr r8,[r11,#512]
ldr r9,[r11,#516]
ldr r10,[r11,#520]
ldr r11,[r11,#524]
eor r4,r8
eor r5,r9
eor r6,r10
eor r7,r11
ubfx r11,r3,#18,#2
add r11,r1,r11,lsl #4
ldr r8,[r11,#576]
ldr r9,[r11,#580]
ldr r10,[r11,#584]
ldr r11,[r11,#588]
eor r4,r8
eor r5,r9
eor r6,r10
eor r7,r11
ubfx r11,r3,#20,#2
add r11,r1,r11,lsl #4
ldr r8,[r11,#640]
ldr r9,[r11,#644]
ldr r10,[r11,#648]
ldr r11,[r11,#652]
eor r4,r8
eor r5,r9
eor r6,r10
eor r7,r11
ubfx r11,r3,#22,#2
add r11,r1,r11,lsl #4
ldr r8,[r11,#704]
ldr r9,[r11,#708]
ldr r10,[r11,#712]
ldr r11,[r11,#716]
eor r4,r8
eor r5,r9
eor r6,r10
eor r7,r11
ubfx r11,r3,#24,#2
add r11,r1,r11,lsl #4
ldr r8,[r11,#768]
ldr r9,[r11,#772]
ldr r10,[r11,#776]
ldr r11,[r11,#780]
eor r4,r8
eor r5,r9
eor r6,r10
eor r7,r11
ubfx r11,r3,#26,#2
add r11,r1,r11,lsl #4
ldr r8,[r11,#832]
ldr r9,[r11,#836]
ldr r10,[r11,#840]
ldr r11,[r11,#844]
eor r4,r8
eor r5,r9
eor r6,r10
eor r7,r11
ubfx r11,r3,#28,#2
add r11,r1,r11,lsl #4
ldr r8,[r11,#896]
ldr r9,[r11,#900]
ldr r10,[r11,#904]
ldr r11,[r11,#908]
eor r4,r8
eor r5,r9
eor r6,r10
eor r7,r11
ubfx r11,r3,#30,#2
add r11,r1,r11,lsl #4
ldr r8,[r11,#960]
ldr r9,[r11,#964]
ldr r10,[r11,#968]
ldr r11,[r11,#972]
eor r4,r8
eor r5,r9
eor r6,r10
eor r7,r11
add r1,#1024
subs lr,#1
bne 1b
stm r0,{r4-r7}
pop {r4-r11,pc}
.size pm2,.-pm2
.section .text.x16,"ax"
.global x16
.type x16,%function
.thumb_func
x16:
push {r4-r9}
ldm r0,{r2-r5}
ldm r1!,{r6-r9}
eor r2,r6
eor r3,r7
eor r4,r8
eor r5,r9
stm r0!,{r2-r5}
ldm r0,{r2-r5}
ldm r1!,{r6-r9}
eor r2,r6
eor r3,r7
eor r4,r8
eor r5,r9
stm r0!,{r2-r5}
ldm r0,{r2-r5}
ldm r1!,{r6-r9}
eor r2,r6
eor r3,r7
eor r4,r8
eor r5,r9
stm r0!,{r2-r5}
ldm r0,{r2-r5}
ldm r1!,{r6-r9}
eor r2,r6
eor r3,r7
eor r4,r8
eor r5,r9
stm r0!,{r2-r5}
pop {r4-r9}
bx lr
.size x16,.-x16
.section .text.g64,"ax"
.global g64
.type g64,%function
.thumb_func
g64:
push {r4-r11,lr}
ldm r0,{r2,r3}
push {r0,r3}
mov r0,#0
mov r3,#0
mov lr,#16
1:ldm r1!,{r4-r11}
sbfx r12,r2,#0,#1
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
.section .text.zap,"ax"
.global zap
.type zap,%function
.thumb_func
zap:
mov r2,#0
mov r3,#0
1:strd r2,r3,[r0],#8
subs r1,#8
bgt 1b
bx lr
.size zap,.-zap
.section .text.fft0,"ax"
.global fft0
.type fft0,%function
.thumb_func
fft0:
push {r0,r4-r11,lr}
ldr r0,[sp]
add r1,r0,#1536
1:ldm r0!,{r2-r7}
ldm r1,{r8-r12,lr}
eor r8,r2
eor r9,r3
eor r10,r4
eor r11,r5
eor r12,r6
eor lr,r7
stm r1!,{r8-r12,lr}
ldr r2,[sp]
sub r2,r0,r2
cmp r2,#1536
bne 1b
ldr r0,[sp]
add r1,r0,#768
1:ldm r0!,{r2-r7}
ldm r1,{r8-r12,lr}
eor r8,r2
eor r9,r3
eor r10,r4
eor r11,r5
eor r12,r6
eor lr,r7
stm r1!,{r8-r12,lr}
ldr r2,[sp]
sub r2,r0,r2
cmp r2,#768
bne 1b
add r0,#768
mov r1,#31
1:ldr r2,[r0,#768]
ldr r3,[r0,#780]
ldr r4,[r0,#792]
ldr r5,[r0,#804]
ldr r6,[r0,#816]
ldr r7,[r0,#828]
ldr r8,[r0,#840]
ldr r9,[r0,#852]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
eor r10,r3
eor r12,r10,r2
eor r11,r2
eor r11,r3
eor lr,r11,r3
str r10,[r0,#0]
str r12,[r0,#768]
str r11,[r0,#12]
str lr,[r0,#780]
ldr r10,[r0,#24]
ldr r11,[r0,#36]
eor r10,r5
eor r12,r10,r4
eor r11,r4
eor r11,r5
eor lr,r11,r5
str r10,[r0,#24]
str r12,[r0,#792]
str r11,[r0,#36]
str lr,[r0,#804]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
eor r10,r7
eor r12,r10,r6
eor r11,r6
eor r11,r7
eor lr,r11,r7
str r10,[r0,#48]
str r12,[r0,#816]
str r11,[r0,#60]
str lr,[r0,#828]
ldr r10,[r0,#72]
ldr r11,[r0,#84]
eor r10,r9
eor r12,r10,r8
eor r11,r8
eor r11,r9
eor lr,r11,r9
str r10,[r0,#72]
str r12,[r0,#840]
str r11,[r0,#84]
str lr,[r0,#852]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
ldr r0,[sp]
add r1,r0,#384
1:ldm r0!,{r2-r7}
ldm r1,{r8-r12,lr}
eor r8,r2
eor r9,r3
eor r10,r4
eor r11,r5
eor r12,r6
eor lr,r7
stm r1!,{r8-r12,lr}
ldr r2,[sp]
sub r2,r0,r2
cmp r2,#384
bne 1b
add r0,#384
mov r1,#15
1:ldr r2,[r0,#384]
ldr r3,[r0,#396]
ldr r4,[r0,#408]
ldr r5,[r0,#420]
ldr r6,[r0,#432]
ldr r7,[r0,#444]
ldr r8,[r0,#456]
ldr r9,[r0,#468]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
eor r10,r3
eor r12,r10,r2
eor r11,r2
eor r11,r3
eor lr,r11,r3
str r10,[r0,#0]
str r12,[r0,#384]
str r11,[r0,#12]
str lr,[r0,#396]
ldr r10,[r0,#24]
ldr r11,[r0,#36]
eor r10,r5
eor r12,r10,r4
eor r11,r4
eor r11,r5
eor lr,r11,r5
str r10,[r0,#24]
str r12,[r0,#408]
str r11,[r0,#36]
str lr,[r0,#420]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
eor r10,r7
eor r12,r10,r6
eor r11,r6
eor r11,r7
eor lr,r11,r7
str r10,[r0,#48]
str r12,[r0,#432]
str r11,[r0,#60]
str lr,[r0,#444]
ldr r10,[r0,#72]
ldr r11,[r0,#84]
eor r10,r9
eor r12,r10,r8
eor r11,r8
eor r11,r9
eor lr,r11,r9
str r10,[r0,#72]
str r12,[r0,#456]
str r11,[r0,#84]
str lr,[r0,#468]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
add r0,#384
mov r1,#15
1:ldr r2,[r0,#384]
ldr r3,[r0,#396]
ldr r4,[r0,#408]
ldr r5,[r0,#420]
ldr r6,[r0,#432]
ldr r7,[r0,#444]
ldr r8,[r0,#456]
ldr r9,[r0,#468]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
eor r10,r5
eor r12,r10,r2
eor r11,r4
eor r11,r5
eor lr,r11,r3
str r10,[r0,#0]
str r12,[r0,#384]
str r11,[r0,#12]
str lr,[r0,#396]
ldr r10,[r0,#24]
ldr r11,[r0,#36]
eor r10,r2
eor r10,r4
eor r12,r10,r4
eor r11,r3
eor r11,r5
eor lr,r11,r5
str r10,[r0,#24]
str r12,[r0,#408]
str r11,[r0,#36]
str lr,[r0,#420]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
eor r10,r9
eor r12,r10,r6
eor r11,r8
eor r11,r9
eor lr,r11,r7
str r10,[r0,#48]
str r12,[r0,#432]
str r11,[r0,#60]
str lr,[r0,#444]
ldr r10,[r0,#72]
ldr r11,[r0,#84]
eor r10,r6
eor r10,r8
eor r12,r10,r8
eor r11,r7
eor r11,r9
eor lr,r11,r9
str r10,[r0,#72]
str r12,[r0,#456]
str r11,[r0,#84]
str lr,[r0,#468]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
add r0,#384
mov r1,#15
1:ldr r2,[r0,#384]
ldr r3,[r0,#396]
ldr r4,[r0,#408]
ldr r5,[r0,#420]
ldr r6,[r0,#432]
ldr r7,[r0,#444]
ldr r8,[r0,#456]
ldr r9,[r0,#468]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
eor r10,r3
eor r10,r5
eor r12,r10,r2
eor r11,r2
eor r11,r3
eor r11,r4
eor r11,r5
eor lr,r11,r3
str r10,[r0,#0]
str r12,[r0,#384]
str r11,[r0,#12]
str lr,[r0,#396]
ldr r10,[r0,#24]
ldr r11,[r0,#36]
eor r10,r2
eor r10,r4
eor r10,r5
eor r12,r10,r4
eor r11,r3
eor r11,r4
eor lr,r11,r5
str r10,[r0,#24]
str r12,[r0,#408]
str r11,[r0,#36]
str lr,[r0,#420]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
eor r10,r7
eor r10,r9
eor r12,r10,r6
eor r11,r6
eor r11,r7
eor r11,r8
eor r11,r9
eor lr,r11,r7
str r10,[r0,#48]
str r12,[r0,#432]
str r11,[r0,#60]
str lr,[r0,#444]
ldr r10,[r0,#72]
ldr r11,[r0,#84]
eor r10,r6
eor r10,r8
eor r10,r9
eor r12,r10,r8
eor r11,r7
eor r11,r8
eor lr,r11,r9
str r10,[r0,#72]
str r12,[r0,#456]
str r11,[r0,#84]
str lr,[r0,#468]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
ldr r0,[sp]
add r1,r0,#192
1:ldm r0!,{r2-r7}
ldm r1,{r8-r12,lr}
eor r8,r2
eor r9,r3
eor r10,r4
eor r11,r5
eor r12,r6
eor lr,r7
stm r1!,{r8-r12,lr}
ldr r2,[sp]
sub r2,r0,r2
cmp r2,#192
bne 1b
add r0,#192
mov r1,#7
1:ldr r2,[r0,#192]
ldr r3,[r0,#204]
ldr r4,[r0,#216]
ldr r5,[r0,#228]
ldr r6,[r0,#240]
ldr r7,[r0,#252]
ldr r8,[r0,#264]
ldr r9,[r0,#276]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
eor r10,r3
eor r12,r10,r2
eor r11,r2
eor r11,r3
eor lr,r11,r3
str r10,[r0,#0]
str r12,[r0,#192]
str r11,[r0,#12]
str lr,[r0,#204]
ldr r10,[r0,#24]
ldr r11,[r0,#36]
eor r10,r5
eor r12,r10,r4
eor r11,r4
eor r11,r5
eor lr,r11,r5
str r10,[r0,#24]
str r12,[r0,#216]
str r11,[r0,#36]
str lr,[r0,#228]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
eor r10,r7
eor r12,r10,r6
eor r11,r6
eor r11,r7
eor lr,r11,r7
str r10,[r0,#48]
str r12,[r0,#240]
str r11,[r0,#60]
str lr,[r0,#252]
ldr r10,[r0,#72]
ldr r11,[r0,#84]
eor r10,r9
eor r12,r10,r8
eor r11,r8
eor r11,r9
eor lr,r11,r9
str r10,[r0,#72]
str r12,[r0,#264]
str r11,[r0,#84]
str lr,[r0,#276]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
add r0,#192
mov r1,#7
1:ldr r2,[r0,#192]
ldr r3,[r0,#204]
ldr r4,[r0,#216]
ldr r5,[r0,#228]
ldr r6,[r0,#240]
ldr r7,[r0,#252]
ldr r8,[r0,#264]
ldr r9,[r0,#276]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
eor r10,r5
eor r12,r10,r2
eor r11,r4
eor r11,r5
eor lr,r11,r3
str r10,[r0,#0]
str r12,[r0,#192]
str r11,[r0,#12]
str lr,[r0,#204]
ldr r10,[r0,#24]
ldr r11,[r0,#36]
eor r10,r2
eor r10,r4
eor r12,r10,r4
eor r11,r3
eor r11,r5
eor lr,r11,r5
str r10,[r0,#24]
str r12,[r0,#216]
str r11,[r0,#36]
str lr,[r0,#228]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
eor r10,r9
eor r12,r10,r6
eor r11,r8
eor r11,r9
eor lr,r11,r7
str r10,[r0,#48]
str r12,[r0,#240]
str r11,[r0,#60]
str lr,[r0,#252]
ldr r10,[r0,#72]
ldr r11,[r0,#84]
eor r10,r6
eor r10,r8
eor r12,r10,r8
eor r11,r7
eor r11,r9
eor lr,r11,r9
str r10,[r0,#72]
str r12,[r0,#264]
str r11,[r0,#84]
str lr,[r0,#276]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
add r0,#192
mov r1,#7
1:ldr r2,[r0,#192]
ldr r3,[r0,#204]
ldr r4,[r0,#216]
ldr r5,[r0,#228]
ldr r6,[r0,#240]
ldr r7,[r0,#252]
ldr r8,[r0,#264]
ldr r9,[r0,#276]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
eor r10,r3
eor r10,r5
eor r12,r10,r2
eor r11,r2
eor r11,r3
eor r11,r4
eor r11,r5
eor lr,r11,r3
str r10,[r0,#0]
str r12,[r0,#192]
str r11,[r0,#12]
str lr,[r0,#204]
ldr r10,[r0,#24]
ldr r11,[r0,#36]
eor r10,r2
eor r10,r4
eor r10,r5
eor r12,r10,r4
eor r11,r3
eor r11,r4
eor lr,r11,r5
str r10,[r0,#24]
str r12,[r0,#216]
str r11,[r0,#36]
str lr,[r0,#228]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
eor r10,r7
eor r10,r9
eor r12,r10,r6
eor r11,r6
eor r11,r7
eor r11,r8
eor r11,r9
eor lr,r11,r7
str r10,[r0,#48]
str r12,[r0,#240]
str r11,[r0,#60]
str lr,[r0,#252]
ldr r10,[r0,#72]
ldr r11,[r0,#84]
eor r10,r6
eor r10,r8
eor r10,r9
eor r12,r10,r8
eor r11,r7
eor r11,r8
eor lr,r11,r9
str r10,[r0,#72]
str r12,[r0,#264]
str r11,[r0,#84]
str lr,[r0,#276]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
add r0,#192
mov r1,#7
1:ldr r2,[r0,#192]
ldr r3,[r0,#204]
ldr r4,[r0,#216]
ldr r5,[r0,#228]
ldr r6,[r0,#240]
ldr r7,[r0,#252]
ldr r8,[r0,#264]
ldr r9,[r0,#276]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
eor r10,r2
eor r10,r3
eor r10,r4
eor r10,r5
eor r12,r10,r2
eor r11,r2
eor r11,r4
eor lr,r11,r3
str r10,[r0,#0]
str r12,[r0,#192]
str r11,[r0,#12]
str lr,[r0,#204]
ldr r10,[r0,#24]
ldr r11,[r0,#36]
eor r10,r3
eor r10,r4
eor r12,r10,r4
eor r11,r2
eor r11,r3
eor r11,r5
eor lr,r11,r5
str r10,[r0,#24]
str r12,[r0,#216]
str r11,[r0,#36]
str lr,[r0,#228]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
eor r10,r6
eor r10,r7
eor r10,r8
eor r10,r9
eor r12,r10,r6
eor r11,r6
eor r11,r8
eor lr,r11,r7
str r10,[r0,#48]
str r12,[r0,#240]
str r11,[r0,#60]
str lr,[r0,#252]
ldr r10,[r0,#72]
ldr r11,[r0,#84]
eor r10,r7
eor r10,r8
eor r12,r10,r8
eor r11,r6
eor r11,r7
eor r11,r9
eor lr,r11,r9
str r10,[r0,#72]
str r12,[r0,#264]
str r11,[r0,#84]
str lr,[r0,#276]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
add r0,#192
mov r1,#7
1:ldr r2,[r0,#192]
ldr r3,[r0,#204]
ldr r4,[r0,#216]
ldr r5,[r0,#228]
ldr r6,[r0,#240]
ldr r7,[r0,#252]
ldr r8,[r0,#264]
ldr r9,[r0,#276]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
eor r10,r2
eor r10,r4
eor r10,r5
eor r12,r10,r2
eor r11,r3
eor r11,r4
eor lr,r11,r3
str r10,[r0,#0]
str r12,[r0,#192]
str r11,[r0,#12]
str lr,[r0,#204]
ldr r10,[r0,#24]
ldr r11,[r0,#36]
eor r10,r3
eor r10,r4
eor r10,r5
eor r12,r10,r4
eor r11,r2
eor r11,r3
eor r11,r4
eor lr,r11,r5
str r10,[r0,#24]
str r12,[r0,#216]
str r11,[r0,#36]
str lr,[r0,#228]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
eor r10,r6
eor r10,r8
eor r10,r9
eor r12,r10,r6
eor r11,r7
eor r11,r8
eor lr,r11,r7
str r10,[r0,#48]
str r12,[r0,#240]
str r11,[r0,#60]
str lr,[r0,#252]
ldr r10,[r0,#72]
ldr r11,[r0,#84]
eor r10,r7
eor r10,r8
eor r10,r9
eor r12,r10,r8
eor r11,r6
eor r11,r7
eor r11,r8
eor lr,r11,r9
str r10,[r0,#72]
str r12,[r0,#264]
str r11,[r0,#84]
str lr,[r0,#276]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
add r0,#192
mov r1,#7
1:ldr r2,[r0,#192]
ldr r3,[r0,#204]
ldr r4,[r0,#216]
ldr r5,[r0,#228]
ldr r6,[r0,#240]
ldr r7,[r0,#252]
ldr r8,[r0,#264]
ldr r9,[r0,#276]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
eor r10,r2
eor r10,r3
eor r10,r4
eor r12,r10,r2
eor r11,r2
eor r11,r5
eor lr,r11,r3
str r10,[r0,#0]
str r12,[r0,#192]
str r11,[r0,#12]
str lr,[r0,#204]
ldr r10,[r0,#24]
ldr r11,[r0,#36]
eor r10,r2
eor r10,r3
eor r12,r10,r4
eor r11,r2
eor lr,r11,r5
str r10,[r0,#24]
str r12,[r0,#216]
str r11,[r0,#36]
str lr,[r0,#228]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
eor r10,r6
eor r10,r7
eor r10,r8
eor r12,r10,r6
eor r11,r6
eor r11,r9
eor lr,r11,r7
str r10,[r0,#48]
str r12,[r0,#240]
str r11,[r0,#60]
str lr,[r0,#252]
ldr r10,[r0,#72]
ldr r11,[r0,#84]
eor r10,r6
eor r10,r7
eor r12,r10,r8
eor r11,r6
eor lr,r11,r9
str r10,[r0,#72]
str r12,[r0,#264]
str r11,[r0,#84]
str lr,[r0,#276]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
add r0,#192
mov r1,#7
1:ldr r2,[r0,#192]
ldr r3,[r0,#204]
ldr r4,[r0,#216]
ldr r5,[r0,#228]
ldr r6,[r0,#240]
ldr r7,[r0,#252]
ldr r8,[r0,#264]
ldr r9,[r0,#276]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
eor r10,r2
eor r10,r4
eor r12,r10,r2
eor r11,r3
eor r11,r5
eor lr,r11,r3
str r10,[r0,#0]
str r12,[r0,#192]
str r11,[r0,#12]
str lr,[r0,#204]
ldr r10,[r0,#24]
ldr r11,[r0,#36]
eor r10,r2
eor r10,r3
eor r10,r5
eor r12,r10,r4
eor r11,r2
eor r11,r4
eor r11,r5
eor lr,r11,r5
str r10,[r0,#24]
str r12,[r0,#216]
str r11,[r0,#36]
str lr,[r0,#228]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
eor r10,r6
eor r10,r8
eor r12,r10,r6
eor r11,r7
eor r11,r9
eor lr,r11,r7
str r10,[r0,#48]
str r12,[r0,#240]
str r11,[r0,#60]
str lr,[r0,#252]
ldr r10,[r0,#72]
ldr r11,[r0,#84]
eor r10,r6
eor r10,r7
eor r10,r9
eor r12,r10,r8
eor r11,r6
eor r11,r8
eor r11,r9
eor lr,r11,r9
str r10,[r0,#72]
str r12,[r0,#264]
str r11,[r0,#84]
str lr,[r0,#276]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
pop {r0,r4-r11,pc}
.size fft0,.-fft0
.section .text.fft1,"ax"
.global fft1
.type fft1,%function
.thumb_func
fft1:
push {r0,r4-r11,lr}
ldr r0,[sp]
mov r1,#63
1:ldr r2,[r0,#1536]
ldr r3,[r0,#1548]
ldr r4,[r0,#1560]
ldr r5,[r0,#1572]
ldr r6,[r0,#1584]
ldr r7,[r0,#1596]
ldr r8,[r0,#1608]
ldr r9,[r0,#1620]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
eor r10,r3
eor r12,r10,r2
eor r11,r2
eor r11,r3
eor lr,r11,r3
str r10,[r0,#0]
str r12,[r0,#1536]
str r11,[r0,#12]
str lr,[r0,#1548]
ldr r10,[r0,#24]
ldr r11,[r0,#36]
eor r10,r5
eor r12,r10,r4
eor r11,r4
eor r11,r5
eor lr,r11,r5
str r10,[r0,#24]
str r12,[r0,#1560]
str r11,[r0,#36]
str lr,[r0,#1572]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
eor r10,r7
eor r12,r10,r6
eor r11,r6
eor r11,r7
eor lr,r11,r7
str r10,[r0,#48]
str r12,[r0,#1584]
str r11,[r0,#60]
str lr,[r0,#1596]
ldr r10,[r0,#72]
ldr r11,[r0,#84]
eor r10,r9
eor r12,r10,r8
eor r11,r8
eor r11,r9
eor lr,r11,r9
str r10,[r0,#72]
str r12,[r0,#1608]
str r11,[r0,#84]
str lr,[r0,#1620]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
ldr r0,[sp]
mov r1,#31
1:ldr r2,[r0,#768]
ldr r3,[r0,#780]
ldr r4,[r0,#792]
ldr r5,[r0,#804]
ldr r6,[r0,#816]
ldr r7,[r0,#828]
ldr r8,[r0,#840]
ldr r9,[r0,#852]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
eor r10,r5
eor r12,r10,r2
eor r11,r4
eor r11,r5
eor lr,r11,r3
str r10,[r0,#0]
str r12,[r0,#768]
str r11,[r0,#12]
str lr,[r0,#780]
ldr r10,[r0,#24]
ldr r11,[r0,#36]
eor r10,r2
eor r10,r4
eor r12,r10,r4
eor r11,r3
eor r11,r5
eor lr,r11,r5
str r10,[r0,#24]
str r12,[r0,#792]
str r11,[r0,#36]
str lr,[r0,#804]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
eor r10,r9
eor r12,r10,r6
eor r11,r8
eor r11,r9
eor lr,r11,r7
str r10,[r0,#48]
str r12,[r0,#816]
str r11,[r0,#60]
str lr,[r0,#828]
ldr r10,[r0,#72]
ldr r11,[r0,#84]
eor r10,r6
eor r10,r8
eor r12,r10,r8
eor r11,r7
eor r11,r9
eor lr,r11,r9
str r10,[r0,#72]
str r12,[r0,#840]
str r11,[r0,#84]
str lr,[r0,#852]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
add r0,#768
mov r1,#31
1:ldr r2,[r0,#768]
ldr r3,[r0,#780]
ldr r4,[r0,#792]
ldr r5,[r0,#804]
ldr r6,[r0,#816]
ldr r7,[r0,#828]
ldr r8,[r0,#840]
ldr r9,[r0,#852]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
eor r10,r3
eor r10,r5
eor r12,r10,r2
eor r11,r2
eor r11,r3
eor r11,r4
eor r11,r5
eor lr,r11,r3
str r10,[r0,#0]
str r12,[r0,#768]
str r11,[r0,#12]
str lr,[r0,#780]
ldr r10,[r0,#24]
ldr r11,[r0,#36]
eor r10,r2
eor r10,r4
eor r10,r5
eor r12,r10,r4
eor r11,r3
eor r11,r4
eor lr,r11,r5
str r10,[r0,#24]
str r12,[r0,#792]
str r11,[r0,#36]
str lr,[r0,#804]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
eor r10,r7
eor r10,r9
eor r12,r10,r6
eor r11,r6
eor r11,r7
eor r11,r8
eor r11,r9
eor lr,r11,r7
str r10,[r0,#48]
str r12,[r0,#816]
str r11,[r0,#60]
str lr,[r0,#828]
ldr r10,[r0,#72]
ldr r11,[r0,#84]
eor r10,r6
eor r10,r8
eor r10,r9
eor r12,r10,r8
eor r11,r7
eor r11,r8
eor lr,r11,r9
str r10,[r0,#72]
str r12,[r0,#840]
str r11,[r0,#84]
str lr,[r0,#852]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
ldr r0,[sp]
mov r1,#15
1:ldr r2,[r0,#384]
ldr r3,[r0,#396]
ldr r4,[r0,#408]
ldr r5,[r0,#420]
ldr r6,[r0,#432]
ldr r7,[r0,#444]
ldr r8,[r0,#456]
ldr r9,[r0,#468]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
eor r10,r2
eor r10,r3
eor r10,r4
eor r10,r5
eor r12,r10,r2
eor r11,r2
eor r11,r4
eor lr,r11,r3
str r10,[r0,#0]
str r12,[r0,#384]
str r11,[r0,#12]
str lr,[r0,#396]
ldr r10,[r0,#24]
ldr r11,[r0,#36]
eor r10,r3
eor r10,r4
eor r12,r10,r4
eor r11,r2
eor r11,r3
eor r11,r5
eor lr,r11,r5
str r10,[r0,#24]
str r12,[r0,#408]
str r11,[r0,#36]
str lr,[r0,#420]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
eor r10,r6
eor r10,r7
eor r10,r8
eor r10,r9
eor r12,r10,r6
eor r11,r6
eor r11,r8
eor lr,r11,r7
str r10,[r0,#48]
str r12,[r0,#432]
str r11,[r0,#60]
str lr,[r0,#444]
ldr r10,[r0,#72]
ldr r11,[r0,#84]
eor r10,r7
eor r10,r8
eor r12,r10,r8
eor r11,r6
eor r11,r7
eor r11,r9
eor lr,r11,r9
str r10,[r0,#72]
str r12,[r0,#456]
str r11,[r0,#84]
str lr,[r0,#468]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
add r0,#384
mov r1,#15
1:ldr r2,[r0,#384]
ldr r3,[r0,#396]
ldr r4,[r0,#408]
ldr r5,[r0,#420]
ldr r6,[r0,#432]
ldr r7,[r0,#444]
ldr r8,[r0,#456]
ldr r9,[r0,#468]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
eor r10,r2
eor r10,r4
eor r10,r5
eor r12,r10,r2
eor r11,r3
eor r11,r4
eor lr,r11,r3
str r10,[r0,#0]
str r12,[r0,#384]
str r11,[r0,#12]
str lr,[r0,#396]
ldr r10,[r0,#24]
ldr r11,[r0,#36]
eor r10,r3
eor r10,r4
eor r10,r5
eor r12,r10,r4
eor r11,r2
eor r11,r3
eor r11,r4
eor lr,r11,r5
str r10,[r0,#24]
str r12,[r0,#408]
str r11,[r0,#36]
str lr,[r0,#420]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
eor r10,r6
eor r10,r8
eor r10,r9
eor r12,r10,r6
eor r11,r7
eor r11,r8
eor lr,r11,r7
str r10,[r0,#48]
str r12,[r0,#432]
str r11,[r0,#60]
str lr,[r0,#444]
ldr r10,[r0,#72]
ldr r11,[r0,#84]
eor r10,r7
eor r10,r8
eor r10,r9
eor r12,r10,r8
eor r11,r6
eor r11,r7
eor r11,r8
eor lr,r11,r9
str r10,[r0,#72]
str r12,[r0,#456]
str r11,[r0,#84]
str lr,[r0,#468]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
add r0,#384
mov r1,#15
1:ldr r2,[r0,#384]
ldr r3,[r0,#396]
ldr r4,[r0,#408]
ldr r5,[r0,#420]
ldr r6,[r0,#432]
ldr r7,[r0,#444]
ldr r8,[r0,#456]
ldr r9,[r0,#468]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
eor r10,r2
eor r10,r3
eor r10,r4
eor r12,r10,r2
eor r11,r2
eor r11,r5
eor lr,r11,r3
str r10,[r0,#0]
str r12,[r0,#384]
str r11,[r0,#12]
str lr,[r0,#396]
ldr r10,[r0,#24]
ldr r11,[r0,#36]
eor r10,r2
eor r10,r3
eor r12,r10,r4
eor r11,r2
eor lr,r11,r5
str r10,[r0,#24]
str r12,[r0,#408]
str r11,[r0,#36]
str lr,[r0,#420]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
eor r10,r6
eor r10,r7
eor r10,r8
eor r12,r10,r6
eor r11,r6
eor r11,r9
eor lr,r11,r7
str r10,[r0,#48]
str r12,[r0,#432]
str r11,[r0,#60]
str lr,[r0,#444]
ldr r10,[r0,#72]
ldr r11,[r0,#84]
eor r10,r6
eor r10,r7
eor r12,r10,r8
eor r11,r6
eor lr,r11,r9
str r10,[r0,#72]
str r12,[r0,#456]
str r11,[r0,#84]
str lr,[r0,#468]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
add r0,#384
mov r1,#15
1:ldr r2,[r0,#384]
ldr r3,[r0,#396]
ldr r4,[r0,#408]
ldr r5,[r0,#420]
ldr r6,[r0,#432]
ldr r7,[r0,#444]
ldr r8,[r0,#456]
ldr r9,[r0,#468]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
eor r10,r2
eor r10,r4
eor r12,r10,r2
eor r11,r3
eor r11,r5
eor lr,r11,r3
str r10,[r0,#0]
str r12,[r0,#384]
str r11,[r0,#12]
str lr,[r0,#396]
ldr r10,[r0,#24]
ldr r11,[r0,#36]
eor r10,r2
eor r10,r3
eor r10,r5
eor r12,r10,r4
eor r11,r2
eor r11,r4
eor r11,r5
eor lr,r11,r5
str r10,[r0,#24]
str r12,[r0,#408]
str r11,[r0,#36]
str lr,[r0,#420]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
eor r10,r6
eor r10,r8
eor r12,r10,r6
eor r11,r7
eor r11,r9
eor lr,r11,r7
str r10,[r0,#48]
str r12,[r0,#432]
str r11,[r0,#60]
str lr,[r0,#444]
ldr r10,[r0,#72]
ldr r11,[r0,#84]
eor r10,r6
eor r10,r7
eor r10,r9
eor r12,r10,r8
eor r11,r6
eor r11,r8
eor r11,r9
eor lr,r11,r9
str r10,[r0,#72]
str r12,[r0,#456]
str r11,[r0,#84]
str lr,[r0,#468]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
ldr r0,[sp]
mov r1,#7
1:ldr r2,[r0,#192]
ldr r3,[r0,#204]
ldr r4,[r0,#216]
ldr r5,[r0,#228]
ldr r6,[r0,#240]
ldr r7,[r0,#252]
ldr r8,[r0,#264]
ldr r9,[r0,#276]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
eor r10,r6
eor r10,r7
eor r10,r8
eor r10,r9
eor r12,r10,r2
eor r11,r6
eor r11,r8
eor lr,r11,r3
str r10,[r0,#0]
str r12,[r0,#192]
str r11,[r0,#12]
str lr,[r0,#204]
ldr r10,[r0,#24]
ldr r11,[r0,#36]
eor r10,r7
eor r10,r8
eor r12,r10,r4
eor r11,r6
eor r11,r7
eor r11,r9
eor lr,r11,r5
str r10,[r0,#24]
str r12,[r0,#216]
str r11,[r0,#36]
str lr,[r0,#228]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
eor r10,r2
eor r10,r6
eor r12,r10,r6
eor r11,r3
eor r11,r7
eor lr,r11,r7
str r10,[r0,#48]
str r12,[r0,#240]
str r11,[r0,#60]
str lr,[r0,#252]
ldr r10,[r0,#72]
ldr r11,[r0,#84]
eor r10,r4
eor r10,r8
eor r12,r10,r8
eor r11,r5
eor r11,r9
eor lr,r11,r9
str r10,[r0,#72]
str r12,[r0,#264]
str r11,[r0,#84]
str lr,[r0,#276]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
add r0,#192
mov r1,#7
1:ldr r2,[r0,#192]
ldr r3,[r0,#204]
ldr r4,[r0,#216]
ldr r5,[r0,#228]
ldr r6,[r0,#240]
ldr r7,[r0,#252]
ldr r8,[r0,#264]
ldr r9,[r0,#276]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
eor r10,r3
eor r10,r6
eor r10,r7
eor r10,r8
eor r10,r9
eor r12,r10,r2
eor r11,r2
eor r11,r3
eor r11,r6
eor r11,r8
eor lr,r11,r3
str r10,[r0,#0]
str r12,[r0,#192]
str r11,[r0,#12]
str lr,[r0,#204]
ldr r10,[r0,#24]
ldr r11,[r0,#36]
eor r10,r5
eor r10,r7
eor r10,r8
eor r12,r10,r4
eor r11,r4
eor r11,r5
eor r11,r6
eor r11,r7
eor r11,r9
eor lr,r11,r5
str r10,[r0,#24]
str r12,[r0,#216]
str r11,[r0,#36]
str lr,[r0,#228]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
eor r10,r2
eor r10,r6
eor r10,r7
eor r12,r10,r6
eor r11,r3
eor r11,r6
eor lr,r11,r7
str r10,[r0,#48]
str r12,[r0,#240]
str r11,[r0,#60]
str lr,[r0,#252]
ldr r10,[r0,#72]
ldr r11,[r0,#84]
eor r10,r4
eor r10,r8
eor r10,r9
eor r12,r10,r8
eor r11,r5
eor r11,r8
eor lr,r11,r9
str r10,[r0,#72]
str r12,[r0,#264]
str r11,[r0,#84]
str lr,[r0,#276]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
add r0,#192
mov r1,#7
1:ldr r2,[r0,#192]
ldr r3,[r0,#204]
ldr r4,[r0,#216]
ldr r5,[r0,#228]
ldr r6,[r0,#240]
ldr r7,[r0,#252]
ldr r8,[r0,#264]
ldr r9,[r0,#276]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
eor r10,r5
eor r10,r6
eor r10,r7
eor r10,r8
eor r10,r9
eor r12,r10,r2
eor r11,r4
eor r11,r5
eor r11,r6
eor r11,r8
eor lr,r11,r3
str r10,[r0,#0]
str r12,[r0,#192]
str r11,[r0,#12]
str lr,[r0,#204]
ldr r10,[r0,#24]
ldr r11,[r0,#36]
eor r10,r2
eor r10,r4
eor r10,r7
eor r10,r8
eor r12,r10,r4
eor r11,r3
eor r11,r5
eor r11,r6
eor r11,r7
eor r11,r9
eor lr,r11,r5
str r10,[r0,#24]
str r12,[r0,#216]
str r11,[r0,#36]
str lr,[r0,#228]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
eor r10,r2
eor r10,r6
eor r10,r9
eor r12,r10,r6
eor r11,r3
eor r11,r7
eor r11,r8
eor r11,r9
eor lr,r11,r7
str r10,[r0,#48]
str r12,[r0,#240]
str r11,[r0,#60]
str lr,[r0,#252]
ldr r10,[r0,#72]
ldr r11,[r0,#84]
eor r10,r4
eor r10,r6
eor r12,r10,r8
eor r11,r5
eor r11,r7
eor lr,r11,r9
str r10,[r0,#72]
str r12,[r0,#264]
str r11,[r0,#84]
str lr,[r0,#276]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
add r0,#192
mov r1,#7
1:ldr r2,[r0,#192]
ldr r3,[r0,#204]
ldr r4,[r0,#216]
ldr r5,[r0,#228]
ldr r6,[r0,#240]
ldr r7,[r0,#252]
ldr r8,[r0,#264]
ldr r9,[r0,#276]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
eor r10,r3
eor r10,r5
eor r10,r6
eor r10,r7
eor r10,r8
eor r10,r9
eor r12,r10,r2
eor r11,r2
eor r11,r3
eor r11,r4
eor r11,r5
eor r11,r6
eor r11,r8
eor lr,r11,r3
str r10,[r0,#0]
str r12,[r0,#192]
str r11,[r0,#12]
str lr,[r0,#204]
ldr r10,[r0,#24]
ldr r11,[r0,#36]
eor r10,r2
eor r10,r4
eor r10,r5
eor r10,r7
eor r10,r8
eor r12,r10,r4
eor r11,r3
eor r11,r4
eor r11,r6
eor r11,r7
eor r11,r9
eor lr,r11,r5
str r10,[r0,#24]
str r12,[r0,#216]
str r11,[r0,#36]
str lr,[r0,#228]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
eor r10,r2
eor r10,r6
eor r10,r7
eor r10,r9
eor r12,r10,r6
eor r11,r3
eor r11,r6
eor r11,r8
eor r11,r9
eor lr,r11,r7
str r10,[r0,#48]
str r12,[r0,#240]
str r11,[r0,#60]
str lr,[r0,#252]
ldr r10,[r0,#72]
ldr r11,[r0,#84]
eor r10,r4
eor r10,r6
eor r10,r9
eor r12,r10,r8
eor r11,r5
eor r11,r7
eor r11,r8
eor r11,r9
eor lr,r11,r9
str r10,[r0,#72]
str r12,[r0,#264]
str r11,[r0,#84]
str lr,[r0,#276]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
add r0,#192
mov r1,#7
1:ldr r2,[r0,#192]
ldr r3,[r0,#204]
ldr r4,[r0,#216]
ldr r5,[r0,#228]
ldr r6,[r0,#240]
ldr r7,[r0,#252]
ldr r8,[r0,#264]
ldr r9,[r0,#276]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
eor r10,r2
eor r10,r3
eor r10,r4
eor r10,r5
eor r10,r6
eor r10,r7
eor r10,r8
eor r10,r9
eor r12,r10,r2
eor r11,r2
eor r11,r4
eor r11,r6
eor r11,r8
eor lr,r11,r3
str r10,[r0,#0]
str r12,[r0,#192]
str r11,[r0,#12]
str lr,[r0,#204]
ldr r10,[r0,#24]
ldr r11,[r0,#36]
eor r10,r3
eor r10,r4
eor r10,r7
eor r10,r8
eor r12,r10,r4
eor r11,r2
eor r11,r3
eor r11,r5
eor r11,r6
eor r11,r7
eor r11,r9
eor lr,r11,r5
str r10,[r0,#24]
str r12,[r0,#216]
str r11,[r0,#36]
str lr,[r0,#228]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
eor r10,r2
eor r10,r7
eor r10,r8
eor r10,r9
eor r12,r10,r6
eor r11,r3
eor r11,r6
eor r11,r7
eor r11,r8
eor lr,r11,r7
str r10,[r0,#48]
str r12,[r0,#240]
str r11,[r0,#60]
str lr,[r0,#252]
ldr r10,[r0,#72]
ldr r11,[r0,#84]
eor r10,r4
eor r10,r7
eor r12,r10,r8
eor r11,r5
eor r11,r6
eor r11,r7
eor lr,r11,r9
str r10,[r0,#72]
str r12,[r0,#264]
str r11,[r0,#84]
str lr,[r0,#276]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
add r0,#192
mov r1,#7
1:ldr r2,[r0,#192]
ldr r3,[r0,#204]
ldr r4,[r0,#216]
ldr r5,[r0,#228]
ldr r6,[r0,#240]
ldr r7,[r0,#252]
ldr r8,[r0,#264]
ldr r9,[r0,#276]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
eor r10,r2
eor r10,r4
eor r10,r5
eor r10,r6
eor r10,r7
eor r10,r8
eor r10,r9
eor r12,r10,r2
eor r11,r3
eor r11,r4
eor r11,r6
eor r11,r8
eor lr,r11,r3
str r10,[r0,#0]
str r12,[r0,#192]
str r11,[r0,#12]
str lr,[r0,#204]
ldr r10,[r0,#24]
ldr r11,[r0,#36]
eor r10,r3
eor r10,r4
eor r10,r5
eor r10,r7
eor r10,r8
eor r12,r10,r4
eor r11,r2
eor r11,r3
eor r11,r4
eor r11,r6
eor r11,r7
eor r11,r9
eor lr,r11,r5
str r10,[r0,#24]
str r12,[r0,#216]
str r11,[r0,#36]
str lr,[r0,#228]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
eor r10,r2
eor r10,r8
eor r10,r9
eor r12,r10,r6
eor r11,r3
eor r11,r8
eor lr,r11,r7
str r10,[r0,#48]
str r12,[r0,#240]
str r11,[r0,#60]
str lr,[r0,#252]
ldr r10,[r0,#72]
ldr r11,[r0,#84]
eor r10,r4
eor r10,r7
eor r10,r9
eor r12,r10,r8
eor r11,r5
eor r11,r6
eor r11,r7
eor r11,r8
eor r11,r9
eor lr,r11,r9
str r10,[r0,#72]
str r12,[r0,#264]
str r11,[r0,#84]
str lr,[r0,#276]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
add r0,#192
mov r1,#7
1:ldr r2,[r0,#192]
ldr r3,[r0,#204]
ldr r4,[r0,#216]
ldr r5,[r0,#228]
ldr r6,[r0,#240]
ldr r7,[r0,#252]
ldr r8,[r0,#264]
ldr r9,[r0,#276]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
eor r10,r2
eor r10,r3
eor r10,r4
eor r10,r6
eor r10,r7
eor r10,r8
eor r10,r9
eor r12,r10,r2
eor r11,r2
eor r11,r5
eor r11,r6
eor r11,r8
eor lr,r11,r3
str r10,[r0,#0]
str r12,[r0,#192]
str r11,[r0,#12]
str lr,[r0,#204]
ldr r10,[r0,#24]
ldr r11,[r0,#36]
eor r10,r2
eor r10,r3
eor r10,r7
eor r10,r8
eor r12,r10,r4
eor r11,r2
eor r11,r6
eor r11,r7
eor r11,r9
eor lr,r11,r5
str r10,[r0,#24]
str r12,[r0,#216]
str r11,[r0,#36]
str lr,[r0,#228]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
eor r10,r2
eor r10,r7
eor r10,r8
eor r12,r10,r6
eor r11,r3
eor r11,r6
eor r11,r7
eor r11,r9
eor lr,r11,r7
str r10,[r0,#48]
str r12,[r0,#240]
str r11,[r0,#60]
str lr,[r0,#252]
ldr r10,[r0,#72]
ldr r11,[r0,#84]
eor r10,r4
eor r10,r6
eor r10,r7
eor r10,r8
eor r12,r10,r8
eor r11,r5
eor r11,r6
eor r11,r9
eor lr,r11,r9
str r10,[r0,#72]
str r12,[r0,#264]
str r11,[r0,#84]
str lr,[r0,#276]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
add r0,#192
mov r1,#7
1:ldr r2,[r0,#192]
ldr r3,[r0,#204]
ldr r4,[r0,#216]
ldr r5,[r0,#228]
ldr r6,[r0,#240]
ldr r7,[r0,#252]
ldr r8,[r0,#264]
ldr r9,[r0,#276]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
eor r10,r2
eor r10,r4
eor r10,r6
eor r10,r7
eor r10,r8
eor r10,r9
eor r12,r10,r2
eor r11,r3
eor r11,r5
eor r11,r6
eor r11,r8
eor lr,r11,r3
str r10,[r0,#0]
str r12,[r0,#192]
str r11,[r0,#12]
str lr,[r0,#204]
ldr r10,[r0,#24]
ldr r11,[r0,#36]
eor r10,r2
eor r10,r3
eor r10,r5
eor r10,r7
eor r10,r8
eor r12,r10,r4
eor r11,r2
eor r11,r4
eor r11,r5
eor r11,r6
eor r11,r7
eor r11,r9
eor lr,r11,r5
str r10,[r0,#24]
str r12,[r0,#216]
str r11,[r0,#36]
str lr,[r0,#228]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
eor r10,r2
eor r10,r8
eor r12,r10,r6
eor r11,r3
eor r11,r9
eor lr,r11,r7
str r10,[r0,#48]
str r12,[r0,#240]
str r11,[r0,#60]
str lr,[r0,#252]
ldr r10,[r0,#72]
ldr r11,[r0,#84]
eor r10,r4
eor r10,r6
eor r10,r7
eor r10,r8
eor r10,r9
eor r12,r10,r8
eor r11,r5
eor r11,r6
eor r11,r8
eor lr,r11,r9
str r10,[r0,#72]
str r12,[r0,#264]
str r11,[r0,#84]
str lr,[r0,#276]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
pop {r0,r4-r11,pc}
.size fft1,.-fft1
.section .text.sh00,"ax"
.global sh00
.type sh00,%function
.thumb_func
sh00:
push {r4-r11,lr}
1:ldr r2,[r0,#192]
ldr r3,[r0,#204]
ldr r4,[r0,#216]
ldr r5,[r0,#228]
ldr r6,[r0,#240]
ldr r7,[r0,#252]
ldr r8,[r0,#264]
ldr r9,[r0,#276]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
ldr r12,[r0,#24]
ldr lr,[r0,#36]
eor r10,r3
eor r10,r4
eor r10,r6
eor r10,r8
eor r11,r2
eor r11,r3
eor r11,r5
eor r11,r7
eor r11,r9
eor r12,r2
eor r12,r3
eor r12,r4
eor r12,r6
eor r12,r7
eor r12,r9
eor lr,r2
eor lr,r5
eor lr,r6
eor lr,r8
eor lr,r9
str r10,[r0,#0]
str r11,[r0,#12]
str r12,[r0,#24]
str lr,[r0,#36]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
ldr r12,[r0,#72]
ldr lr,[r0,#84]
eor r10,r3
eor r10,r8
eor r11,r2
eor r11,r3
eor r11,r9
eor r12,r5
eor r12,r6
eor r12,r7
eor r12,r8
eor r12,r9
eor lr,r4
eor lr,r5
eor lr,r6
eor lr,r8
str r10,[r0,#48]
str r11,[r0,#60]
str r12,[r0,#72]
str lr,[r0,#84]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
pop {r4-r11,pc}
.size sh00,.-sh00
.section .text.sh01,"ax"
.global sh01
.type sh01,%function
.thumb_func
sh01:
push {r4-r11,lr}
1:ldr r2,[r0,#384]
ldr r3,[r0,#396]
ldr r4,[r0,#408]
ldr r5,[r0,#420]
ldr r6,[r0,#432]
ldr r7,[r0,#444]
ldr r8,[r0,#456]
ldr r9,[r0,#468]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
ldr r12,[r0,#24]
ldr lr,[r0,#36]
eor r10,r6
eor r10,r7
eor r10,r8
eor r10,r9
eor r11,r6
eor r11,r8
eor r12,r7
eor r12,r8
eor lr,r6
eor lr,r7
eor lr,r9
str r10,[r0,#0]
str r11,[r0,#12]
str r12,[r0,#24]
str lr,[r0,#36]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
ldr r12,[r0,#72]
ldr lr,[r0,#84]
eor r10,r2
eor r10,r6
eor r11,r3
eor r11,r7
eor r12,r4
eor r12,r8
eor lr,r5
eor lr,r9
str r10,[r0,#48]
str r11,[r0,#60]
str r12,[r0,#72]
str lr,[r0,#84]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
pop {r4-r11,pc}
.size sh01,.-sh01
.section .text.sh02,"ax"
.global sh02
.type sh02,%function
.thumb_func
sh02:
push {r4-r11,lr}
1:ldr r2,[r0,#768]
ldr r3,[r0,#780]
ldr r4,[r0,#792]
ldr r5,[r0,#804]
ldr r6,[r0,#816]
ldr r7,[r0,#828]
ldr r8,[r0,#840]
ldr r9,[r0,#852]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
ldr r12,[r0,#24]
ldr lr,[r0,#36]
eor r10,r2
eor r10,r3
eor r10,r4
eor r10,r5
eor r11,r2
eor r11,r4
eor r12,r3
eor r12,r4
eor lr,r2
eor lr,r3
eor lr,r5
str r10,[r0,#0]
str r11,[r0,#12]
str r12,[r0,#24]
str lr,[r0,#36]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
ldr r12,[r0,#72]
ldr lr,[r0,#84]
eor r10,r6
eor r10,r7
eor r10,r8
eor r10,r9
eor r11,r6
eor r11,r8
eor r12,r7
eor r12,r8
eor lr,r6
eor lr,r7
eor lr,r9
str r10,[r0,#48]
str r11,[r0,#60]
str r12,[r0,#72]
str lr,[r0,#84]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
pop {r4-r11,pc}
.size sh02,.-sh02
.section .text.sh03,"ax"
.global sh03
.type sh03,%function
.thumb_func
sh03:
push {r4-r11,lr}
1:ldr r2,[r0,#1536]
ldr r3,[r0,#1548]
ldr r4,[r0,#1560]
ldr r5,[r0,#1572]
ldr r6,[r0,#1584]
ldr r7,[r0,#1596]
ldr r8,[r0,#1608]
ldr r9,[r0,#1620]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
ldr r12,[r0,#24]
ldr lr,[r0,#36]
eor r10,r5
eor r11,r4
eor r11,r5
eor r12,r2
eor r12,r4
eor lr,r3
eor lr,r5
str r10,[r0,#0]
str r11,[r0,#12]
str r12,[r0,#24]
str lr,[r0,#36]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
ldr r12,[r0,#72]
ldr lr,[r0,#84]
eor r10,r9
eor r11,r8
eor r11,r9
eor r12,r6
eor r12,r8
eor lr,r7
eor lr,r9
str r10,[r0,#48]
str r11,[r0,#60]
str r12,[r0,#72]
str lr,[r0,#84]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
pop {r4-r11,pc}
.size sh03,.-sh03
.section .text.sh04,"ax"
.global sh04
.type sh04,%function
.thumb_func
sh04:
push {r4-r11,lr}
1:ldr r2,[r0,#3072]
ldr r3,[r0,#3084]
ldr r4,[r0,#3096]
ldr r5,[r0,#3108]
ldr r6,[r0,#3120]
ldr r7,[r0,#3132]
ldr r8,[r0,#3144]
ldr r9,[r0,#3156]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
ldr r12,[r0,#24]
ldr lr,[r0,#36]
eor r10,r3
eor r11,r2
eor r11,r3
eor r12,r5
eor lr,r4
eor lr,r5
str r10,[r0,#0]
str r11,[r0,#12]
str r12,[r0,#24]
str lr,[r0,#36]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
ldr r12,[r0,#72]
ldr lr,[r0,#84]
eor r10,r7
eor r11,r6
eor r11,r7
eor r12,r9
eor lr,r8
eor lr,r9
str r10,[r0,#48]
str r11,[r0,#60]
str r12,[r0,#72]
str lr,[r0,#84]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
pop {r4-r11,pc}
.size sh04,.-sh04
.section .text.sh10,"ax"
.global sh10
.type sh10,%function
.thumb_func
sh10:
push {r4-r11,lr}
1:ldr r2,[r0,#192]
ldr r3,[r0,#204]
ldr r4,[r0,#216]
ldr r5,[r0,#228]
ldr r6,[r0,#240]
ldr r7,[r0,#252]
ldr r8,[r0,#264]
ldr r9,[r0,#276]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
ldr r12,[r0,#24]
ldr lr,[r0,#36]
eor r10,r2
eor r10,r5
eor r10,r7
eor r10,r8
eor r10,r9
eor r11,r3
eor r11,r4
eor r11,r5
eor r11,r6
eor r11,r7
eor r11,r8
eor r12,r2
eor r12,r7
eor lr,r3
eor lr,r6
eor lr,r7
str r10,[r0,#0]
str r11,[r0,#12]
str r12,[r0,#24]
str lr,[r0,#36]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
ldr r12,[r0,#72]
ldr lr,[r0,#84]
eor r10,r3
eor r10,r5
eor r10,r6
eor r10,r7
eor r11,r2
eor r11,r3
eor r11,r4
eor r11,r5
eor r11,r6
eor r12,r2
eor r12,r4
eor r12,r5
eor r12,r8
eor r12,r9
eor lr,r3
eor lr,r4
eor lr,r8
str r10,[r0,#48]
str r11,[r0,#60]
str r12,[r0,#72]
str lr,[r0,#84]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
pop {r4-r11,pc}
.size sh10,.-sh10
.section .text.sh11,"ax"
.global sh11
.type sh11,%function
.thumb_func
sh11:
push {r4-r11,lr}
1:ldr r2,[r0,#384]
ldr r3,[r0,#396]
ldr r4,[r0,#408]
ldr r5,[r0,#420]
ldr r6,[r0,#432]
ldr r7,[r0,#444]
ldr r8,[r0,#456]
ldr r9,[r0,#468]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
ldr r12,[r0,#24]
ldr lr,[r0,#36]
eor r10,r3
eor r10,r4
eor r10,r7
eor r10,r9
eor r11,r2
eor r11,r3
eor r11,r5
eor r11,r6
eor r11,r7
eor r11,r8
eor r11,r9
eor r12,r2
eor r12,r3
eor r12,r4
eor r12,r6
eor r12,r8
eor r12,r9
eor lr,r2
eor lr,r5
eor lr,r7
eor lr,r8
str r10,[r0,#0]
str r11,[r0,#12]
str r12,[r0,#24]
str lr,[r0,#36]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
ldr r12,[r0,#72]
ldr lr,[r0,#84]
eor r10,r2
eor r10,r3
eor r10,r6
eor r10,r8
eor r11,r2
eor r11,r7
eor r11,r9
eor r12,r4
eor r12,r5
eor r12,r6
eor r12,r7
eor r12,r9
eor lr,r4
eor lr,r6
eor lr,r8
eor lr,r9
str r10,[r0,#48]
str r11,[r0,#60]
str r12,[r0,#72]
str lr,[r0,#84]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
pop {r4-r11,pc}
.size sh11,.-sh11
.section .text.sh12,"ax"
.global sh12
.type sh12,%function
.thumb_func
sh12:
push {r4-r11,lr}
1:ldr r2,[r0,#768]
ldr r3,[r0,#780]
ldr r4,[r0,#792]
ldr r5,[r0,#804]
ldr r6,[r0,#816]
ldr r7,[r0,#828]
ldr r8,[r0,#840]
ldr r9,[r0,#852]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
ldr r12,[r0,#24]
ldr lr,[r0,#36]
eor r10,r2
eor r10,r3
eor r10,r4
eor r10,r5
eor r10,r6
eor r10,r7
eor r10,r8
eor r10,r9
eor r11,r2
eor r11,r4
eor r11,r6
eor r11,r8
eor r12,r3
eor r12,r4
eor r12,r7
eor r12,r8
eor lr,r2
eor lr,r3
eor lr,r5
eor lr,r6
eor lr,r7
eor lr,r9
str r10,[r0,#0]
str r11,[r0,#12]
str r12,[r0,#24]
str lr,[r0,#36]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
ldr r12,[r0,#72]
ldr lr,[r0,#84]
eor r10,r2
eor r10,r7
eor r10,r8
eor r10,r9
eor r11,r3
eor r11,r6
eor r11,r7
eor r11,r8
eor r12,r4
eor r12,r7
eor lr,r5
eor lr,r6
eor lr,r7
str r10,[r0,#48]
str r11,[r0,#60]
str r12,[r0,#72]
str lr,[r0,#84]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
pop {r4-r11,pc}
.size sh12,.-sh12
.section .text.sh13,"ax"
.global sh13
.type sh13,%function
.thumb_func
sh13:
push {r4-r11,lr}
1:ldr r2,[r0,#1536]
ldr r3,[r0,#1548]
ldr r4,[r0,#1560]
ldr r5,[r0,#1572]
ldr r6,[r0,#1584]
ldr r7,[r0,#1596]
ldr r8,[r0,#1608]
ldr r9,[r0,#1620]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
ldr r12,[r0,#24]
ldr lr,[r0,#36]
eor r10,r2
eor r10,r3
eor r10,r4
eor r11,r2
eor r11,r5
eor r12,r2
eor r12,r3
eor lr,r2
str r10,[r0,#0]
str r11,[r0,#12]
str r12,[r0,#24]
str lr,[r0,#36]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
ldr r12,[r0,#72]
ldr lr,[r0,#84]
eor r10,r6
eor r10,r7
eor r10,r8
eor r11,r6
eor r11,r9
eor r12,r6
eor r12,r7
eor lr,r6
str r10,[r0,#48]
str r11,[r0,#60]
str r12,[r0,#72]
str lr,[r0,#84]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
pop {r4-r11,pc}
.size sh13,.-sh13
.section .text.sh14,"ax"
.global sh14
.type sh14,%function
.thumb_func
sh14:
push {r4-r11,lr}
1:ldr r2,[r0,#3072]
ldr r3,[r0,#3084]
ldr r4,[r0,#3096]
ldr r5,[r0,#3108]
ldr r6,[r0,#3120]
ldr r7,[r0,#3132]
ldr r8,[r0,#3144]
ldr r9,[r0,#3156]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
ldr r12,[r0,#24]
ldr lr,[r0,#36]
eor r10,r3
eor r10,r5
eor r11,r2
eor r11,r3
eor r11,r4
eor r11,r5
eor r12,r2
eor r12,r4
eor r12,r5
eor lr,r3
eor lr,r4
str r10,[r0,#0]
str r11,[r0,#12]
str r12,[r0,#24]
str lr,[r0,#36]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
ldr r12,[r0,#72]
ldr lr,[r0,#84]
eor r10,r7
eor r10,r9
eor r11,r6
eor r11,r7
eor r11,r8
eor r11,r9
eor r12,r6
eor r12,r8
eor r12,r9
eor lr,r7
eor lr,r8
str r10,[r0,#48]
str r11,[r0,#60]
str r12,[r0,#72]
str lr,[r0,#84]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
pop {r4-r11,pc}
.size sh14,.-sh14
.section .text.sh20,"ax"
.global sh20
.type sh20,%function
.thumb_func
sh20:
push {r4-r11,lr}
1:ldr r2,[r0,#192]
ldr r3,[r0,#204]
ldr r4,[r0,#216]
ldr r5,[r0,#228]
ldr r6,[r0,#240]
ldr r7,[r0,#252]
ldr r8,[r0,#264]
ldr r9,[r0,#276]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
ldr r12,[r0,#24]
ldr lr,[r0,#36]
eor r10,r2
eor r10,r3
eor r10,r6
eor r10,r9
eor r11,r2
eor r11,r7
eor r11,r8
eor r11,r9
eor r12,r4
eor r12,r5
eor r12,r6
eor lr,r4
eor lr,r7
str r10,[r0,#0]
str r11,[r0,#12]
str r12,[r0,#24]
str lr,[r0,#36]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
ldr r12,[r0,#72]
ldr lr,[r0,#84]
eor r10,r2
eor r10,r4
eor r10,r7
eor r10,r8
eor r11,r3
eor r11,r5
eor r11,r6
eor r11,r7
eor r11,r9
eor r12,r2
eor r12,r3
eor r12,r5
eor r12,r6
eor r12,r7
eor r12,r8
eor lr,r2
eor lr,r4
eor lr,r5
eor lr,r6
eor lr,r9
str r10,[r0,#48]
str r11,[r0,#60]
str r12,[r0,#72]
str lr,[r0,#84]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
pop {r4-r11,pc}
.size sh20,.-sh20
.section .text.sh21,"ax"
.global sh21
.type sh21,%function
.thumb_func
sh21:
push {r4-r11,lr}
1:ldr r2,[r0,#384]
ldr r3,[r0,#396]
ldr r4,[r0,#408]
ldr r5,[r0,#420]
ldr r6,[r0,#432]
ldr r7,[r0,#444]
ldr r8,[r0,#456]
ldr r9,[r0,#468]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
ldr r12,[r0,#24]
ldr lr,[r0,#36]
eor r10,r2
eor r10,r5
eor r10,r6
eor r11,r3
eor r11,r4
eor r11,r5
eor r11,r7
eor r12,r2
eor r12,r8
eor lr,r3
eor lr,r9
str r10,[r0,#0]
str r11,[r0,#12]
str r12,[r0,#24]
str lr,[r0,#36]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
ldr r12,[r0,#72]
ldr lr,[r0,#84]
eor r10,r2
eor r10,r3
eor r10,r5
eor r10,r7
eor r11,r2
eor r11,r4
eor r11,r5
eor r11,r6
eor r11,r7
eor r12,r2
eor r12,r5
eor r12,r9
eor lr,r3
eor lr,r4
eor lr,r5
eor lr,r8
eor lr,r9
str r10,[r0,#48]
str r11,[r0,#60]
str r12,[r0,#72]
str lr,[r0,#84]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
pop {r4-r11,pc}
.size sh21,.-sh21
.section .text.sh22,"ax"
.global sh22
.type sh22,%function
.thumb_func
sh22:
push {r4-r11,lr}
1:ldr r2,[r0,#768]
ldr r3,[r0,#780]
ldr r4,[r0,#792]
ldr r5,[r0,#804]
ldr r6,[r0,#816]
ldr r7,[r0,#828]
ldr r8,[r0,#840]
ldr r9,[r0,#852]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
ldr r12,[r0,#24]
ldr lr,[r0,#36]
eor r10,r2
eor r10,r5
eor r10,r7
eor r10,r9
eor r11,r3
eor r11,r4
eor r11,r5
eor r11,r6
eor r11,r7
eor r11,r8
eor r11,r9
eor r12,r2
eor r12,r6
eor r12,r8
eor r12,r9
eor lr,r3
eor lr,r7
eor lr,r8
str r10,[r0,#0]
str r11,[r0,#12]
str r12,[r0,#24]
str lr,[r0,#36]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
ldr r12,[r0,#72]
ldr lr,[r0,#84]
eor r10,r2
eor r10,r3
eor r10,r7
eor r10,r9
eor r11,r2
eor r11,r6
eor r11,r7
eor r11,r8
eor r11,r9
eor r12,r4
eor r12,r5
eor r12,r6
eor r12,r8
eor r12,r9
eor lr,r4
eor lr,r7
eor lr,r8
str r10,[r0,#48]
str r11,[r0,#60]
str r12,[r0,#72]
str lr,[r0,#84]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
pop {r4-r11,pc}
.size sh22,.-sh22
.section .text.sh23,"ax"
.global sh23
.type sh23,%function
.thumb_func
sh23:
push {r4-r11,lr}
1:ldr r2,[r0,#1536]
ldr r3,[r0,#1548]
ldr r4,[r0,#1560]
ldr r5,[r0,#1572]
ldr r6,[r0,#1584]
ldr r7,[r0,#1596]
ldr r8,[r0,#1608]
ldr r9,[r0,#1620]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
ldr r12,[r0,#24]
ldr lr,[r0,#36]
eor r10,r2
eor r10,r3
eor r10,r4
eor r10,r6
eor r10,r7
eor r10,r8
eor r10,r9
eor r11,r2
eor r11,r5
eor r11,r6
eor r11,r8
eor r12,r2
eor r12,r3
eor r12,r7
eor r12,r8
eor lr,r2
eor lr,r6
eor lr,r7
eor lr,r9
str r10,[r0,#0]
str r11,[r0,#12]
str r12,[r0,#24]
str lr,[r0,#36]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
ldr r12,[r0,#72]
ldr lr,[r0,#84]
eor r10,r2
eor r10,r7
eor r10,r8
eor r11,r3
eor r11,r6
eor r11,r7
eor r11,r9
eor r12,r4
eor r12,r6
eor r12,r7
eor r12,r8
eor lr,r5
eor lr,r6
eor lr,r9
str r10,[r0,#48]
str r11,[r0,#60]
str r12,[r0,#72]
str lr,[r0,#84]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
pop {r4-r11,pc}
.size sh23,.-sh23
.section .text.sh24,"ax"
.global sh24
.type sh24,%function
.thumb_func
sh24:
push {r4-r11,lr}
1:ldr r2,[r0,#3072]
ldr r3,[r0,#3084]
ldr r4,[r0,#3096]
ldr r5,[r0,#3108]
ldr r6,[r0,#3120]
ldr r7,[r0,#3132]
ldr r8,[r0,#3144]
ldr r9,[r0,#3156]
ldr r10,[r0,#0]
ldr r11,[r0,#12]
ldr r12,[r0,#24]
ldr lr,[r0,#36]
eor r10,r2
eor r10,r4
eor r11,r3
eor r11,r5
eor r12,r2
eor r12,r3
eor r12,r5
eor lr,r2
eor lr,r4
eor lr,r5
str r10,[r0,#0]
str r11,[r0,#12]
str r12,[r0,#24]
str lr,[r0,#36]
ldr r10,[r0,#48]
ldr r11,[r0,#60]
ldr r12,[r0,#72]
ldr lr,[r0,#84]
eor r10,r6
eor r10,r8
eor r11,r7
eor r11,r9
eor r12,r6
eor r12,r7
eor r12,r9
eor lr,r6
eor lr,r8
eor lr,r9
str r10,[r0,#48]
str r11,[r0,#60]
str r12,[r0,#72]
str lr,[r0,#84]
add r0,#4
subs r1,#1
tst r1,#3
bne 1b
add r0,#84
subs r1,#1
bpl 1b
pop {r4-r11,pc}
.size sh24,.-sh24
.section .text.cvt,"ax"
.global cvt
.type cvt,%function
.thumb_func
cvt:
push {r0,r1,r4-r11,lr}
mov r2,#3
push {r2}
1:ldr r2,[r0,#0]
ldr r3,[r0,#12]
ldr r4,[r0,#24]
ldr r5,[r0,#36]
ldr r6,[r0,#48]
ldr r7,[r0,#60]
ldr r8,[r0,#72]
ldr r9,[r0,#84]
eor lr,r6,r8
eor r11,r2,lr
eor r12,r2,r5
eor r10,r2,r9
eor r1,r11,r12
push {r1,r10,r11,r12,lr}
eor r12,r4,lr
eor lr,r9,r12
eor r10,r7,r8
eor r1,r1,r10
eor r11,r11,r10
push {r1,r10,r11,r12,lr}
eor r10,r9,r1
eor r12,r4,r1
eor lr,lr,r10
eor r1,r5,r10
eor r11,r11,r3
eor r11,r4
push {r1,r10,r11,r12,lr}
eor r12,r12,r11
eor r1,r5,r11
eor r10,r7,r11
eor r11,r5,r10
eor lr,r8,r12
push {r1,r10,r11,r12,lr}
eor r1,r8,r11
eor lr,r5,r1
eor r12,r3,r11
eor r10,r10,r3
eor r11,r9,r1
push {r1,r10,r11,r12,lr}
eor r10,r7,r1
eor r11,r6,lr
eor lr,r7,r11
eor r12,r9,r11
eor r1,r6,r7
eor r1,r8
push {r1,r10,r11,r12,lr}
eor r10,r3,r1
eor r10,r12
eor r1,r10,lr
eor r11,r2,r1
eor r12,r7,r11
eor lr,r4,r12
push {r1,r10,r11,r12,lr}
eor r11,r9,r12
eor lr,r2,r6
eor lr,r10
eor r1,r1,lr
eor r10,r2,r5
eor r10,r7
eor r12,r4,r10
push {r1,r10,r11,r12,lr}
eor r12,r7,r8
eor r12,r9
eor r11,r3,r4
eor r11,r12
eor lr,r1,r10
eor lr,r12
eor r10,r5,r1
eor r10,r12
eor r1,r4,r10
push {r1,r10,r11,r12,lr}
eor lr,r5,r8
eor lr,r9
push {lr}
ldr r2,[r0,#96]
ldr r3,[r0,#108]
ldr r4,[r0,#120]
ldr r5,[r0,#132]
ldr r6,[r0,#144]
ldr r7,[r0,#156]
ldr r8,[r0,#168]
ldr r9,[r0,#180]
eor r12,r4,r7
eor r1,r2,r12
eor lr,r3,r12
eor r11,r3,r9
eor r10,r4,r6
push {r1,r10,r11,r12,lr}
eor r12,r3,r8
eor lr,r8,r10
eor r1,r8,r9
eor r11,r5,r12
eor r10,r9,lr
push {r1,r10,r11,r12,lr}
eor lr,r7,r9
eor r12,r11,lr
eor r1,r6,r8
eor r10,r3,r12
eor r11,r1,r10
push {r1,r10,r11,r12,lr}
eor r12,r9,r11
eor r11,r2,r12
eor r10,r3,r12
eor lr,r6,r11
eor r1,r1,r11
push {r1,r10,r11,r12,lr}
eor r11,r11,r3
eor r11,r4
eor r12,r5,r11
eor r1,r4,r12
eor r10,r7,r12
eor lr,lr,r12
push {r1,r10,r11,r12,lr}
eor r10,r10,r6
eor r11,r2,r12
eor r12,r1,r10
eor r1,r9,r10
eor lr,r2,r1
push {r1,r10,r11,r12,lr}
eor r12,r12,lr
eor lr,r5,r6
eor lr,r11
eor r10,r9,lr
eor r1,r2,r8
eor r1,r10
eor r11,r5,r1
push {r1,r10,r11,r12,lr}
eor r12,r12,r11
eor lr,r6,r1
eor r11,r3,lr
eor r10,r2,lr
eor r1,r10,r12
push {r1,r10,r11,r12,lr}
eor lr,r4,r5
eor lr,r11
eor r1,r3,r6
eor r1,lr
eor r12,r9,r1
eor r10,r2,r12
eor r10,lr
eor r11,r11,r2
eor r11,r6
eor r11,r7
push {r1,r10,r11,r12,lr}
sub sp,#64
mov r10,#0x11111111
mov r11,#0x33333333
mov r12,#0x77777777
ldr r1,[sp,#308]
ldr r6,[r0,#132]
ldr r3,[sp,#312]
ldr r7,[sp,#152]
ldr r4,[sp,#248]
ldr r8,[r0,#156]
ldr r5,[sp,#332]
ldr lr,[sp,#64]
eor r1,r6
eor r3,r7
eor r4,r8
eor r5,lr
and lr,r10,r3,lsr #3
and r6,r11,r4,lsr #2
eor lr,r6
and r6,r12,r5,lsr #1
eor lr,r6
eor r1,r1,r3,lsl #1
eor r1,r1,r4,lsl #2
eor r1,r1,r5,lsl #3
eor r1,r1,lr,lsl #4
ldr r2,[sp,#408]
ldr r6,[sp,#184]
ldr r3,[sp,#296]
ldr r7,[sp,#192]
ldr r4,[sp,#400]
ldr r8,[sp,#172]
ldr r5,[sp,#304]
ldr r9,[sp,#84]
eor r2,r6
eor r3,r7
eor r4,r8
eor r5,r9
and r9,r10,r3,lsr #3
and r6,r11,r4,lsr #2
eor r9,r6
and r6,r12,r5,lsr #1
eor r9,r6
eor r2,r2,r3,lsl #1
eor r2,r2,r4,lsl #2
eor r2,r2,r5,lsl #3
eor r2,r2,r9,lsl #4
eor r2,lr
eor r6,r2,r1,lsr #4
and r6,#0x0f0f0f0f
eor r2,r6
eor r1,r1,r6,lsl #4
str r1,[sp,#0]
str r2,[sp,#32]
ldr r1,[sp,#344]
ldr r6,[sp,#72]
ldr r3,[sp,#256]
ldr r7,[sp,#240]
ldr r4,[sp,#260]
ldr r8,[sp,#108]
ldr r5,[sp,#336]
ldr lr,[sp,#120]
eor r1,r6
eor r3,r7
eor r4,r8
eor r5,lr
and lr,r10,r3,lsr #3
and r6,r11,r4,lsr #2
eor lr,r6
and r6,r12,r5,lsr #1
eor lr,r6
eor r1,r1,r3,lsl #1
eor r1,r1,r4,lsl #2
eor r1,r1,r5,lsl #3
eor r1,r1,lr,lsl #4
eor r1,r9
ldr r2,[r0,#0]
ldr r6,[sp,#148]
ldr r3,[sp,#328]
ldr r7,[sp,#184]
ldr r4,[sp,#404]
ldr r8,[r0,#180]
ldr r5,[sp,#388]
ldr r9,[sp,#160]
eor r2,r6
eor r3,r7
eor r4,r8
eor r5,r9
and r9,r10,r3,lsr #3
and r6,r11,r4,lsr #2
eor r9,r6
and r6,r12,r5,lsr #1
eor r9,r6
eor r2,r2,r3,lsl #1
eor r2,r2,r4,lsl #2
eor r2,r2,r5,lsl #3
eor r2,r2,r9,lsl #4
eor r2,lr
eor r6,r2,r1,lsr #4
and r6,#0x0f0f0f0f
eor r2,r6
eor r1,r1,r6,lsl #4
str r1,[sp,#4]
str r2,[sp,#36]
ldr r1,[sp,#264]
ldr r6,[sp,#136]
ldr r3,[sp,#280]
ldr r7,[sp,#112]
ldr r4,[r0,#36]
ldr r8,[sp,#116]
ldr r5,[sp,#416]
ldr lr,[sp,#132]
eor r1,r6
eor r3,r7
eor r4,r8
eor r5,lr
and lr,r10,r3,lsr #3
and r6,r11,r4,lsr #2
eor lr,r6
and r6,r12,r5,lsr #1
eor lr,r6
eor r1,r1,r3,lsl #1
eor r1,r1,r4,lsl #2
eor r1,r1,r5,lsl #3
eor r1,r1,lr,lsl #4
eor r1,r9
ldr r2,[r0,#0]
ldr r6,[sp,#116]
ldr r3,[sp,#316]
ldr r7,[sp,#240]
ldr r4,[sp,#356]
ldr r8,[sp,#164]
ldr r5,[sp,#376]
ldr r9,[sp,#80]
eor r2,r6
eor r3,r7
eor r4,r8
eor r5,r9
and r9,r10,r3,lsr #3
and r6,r11,r4,lsr #2
eor r9,r6
and r6,r12,r5,lsr #1
eor r9,r6
eor r2,r2,r3,lsl #1
eor r2,r2,r4,lsl #2
eor r2,r2,r5,lsl #3
eor r2,r2,r9,lsl #4
eor r2,lr
eor r6,r2,r1,lsr #4
and r6,#0x0f0f0f0f
eor r2,r6
eor r1,r1,r6,lsl #4
str r1,[sp,#8]
str r2,[sp,#40]
ldr r1,[sp,#368]
ldr r6,[sp,#156]
ldr r3,[sp,#364]
ldr r7,[sp,#104]
ldr r4,[sp,#324]
ldr r8,[sp,#124]
ldr r5,[sp,#248]
ldr lr,[sp,#132]
eor r1,r6
eor r3,r7
eor r4,r8
eor r5,lr
and lr,r10,r3,lsr #3
and r6,r11,r4,lsr #2
eor lr,r6
and r6,r12,r5,lsr #1
eor lr,r6
eor r1,r1,r3,lsl #1
eor r1,r1,r4,lsl #2
eor r1,r1,r5,lsl #3
eor r1,r1,lr,lsl #4
eor r1,r9
ldr r2,[sp,#348]
ldr r6,[sp,#220]
ldr r3,[sp,#360]
ldr r7,[sp,#168]
ldr r4,[sp,#372]
ldr r8,[sp,#92]
ldr r5,[sp,#372]
ldr r9,[sp,#196]
eor r2,r6
eor r3,r7
eor r4,r8
eor r5,r9
and r9,r10,r3,lsr #3
and r6,r11,r4,lsr #2
eor r9,r6
and r6,r12,r5,lsr #1
eor r9,r6
eor r2,r2,r3,lsl #1
eor r2,r2,r4,lsl #2
eor r2,r2,r5,lsl #3
eor r2,r2,r9,lsl #4
eor r2,lr
eor r6,r2,r1,lsr #4
and r6,#0x0f0f0f0f
eor r2,r6
eor r1,r1,r6,lsl #4
str r1,[sp,#12]
str r2,[sp,#44]
ldr r1,[sp,#300]
ldr r6,[sp,#124]
ldr r3,[sp,#392]
ldr r7,[sp,#192]
ldr r4,[sp,#268]
ldr r8,[sp,#200]
ldr r5,[sp,#252]
ldr lr,[sp,#208]
eor r1,r6
eor r3,r7
eor r4,r8
eor r5,lr
and lr,r10,r3,lsr #3
and r6,r11,r4,lsr #2
eor lr,r6
and r6,r12,r5,lsr #1
eor lr,r6
eor r1,r1,r3,lsl #1
eor r1,r1,r4,lsl #2
eor r1,r1,r5,lsl #3
eor r1,r1,lr,lsl #4
eor r1,r9
ldr r2,[sp,#272]
ldr r6,[r0,#180]
ldr r3,[sp,#244]
ldr r7,[sp,#224]
ldr r4,[sp,#388]
ldr r8,[sp,#228]
ldr r5,[sp,#296]
ldr r9,[sp,#96]
eor r2,r6
eor r3,r7
eor r4,r8
eor r5,r9
and r9,r10,r3,lsr #3
and r6,r11,r4,lsr #2
eor r9,r6
and r6,r12,r5,lsr #1
eor r9,r6
eor r2,r2,r3,lsl #1
eor r2,r2,r4,lsl #2
eor r2,r2,r5,lsl #3
eor r2,r2,r9,lsl #4
eor r2,lr
eor r6,r2,r1,lsr #4
and r6,#0x0f0f0f0f
eor r2,r6
eor r1,r1,r6,lsl #4
str r1,[sp,#16]
str r2,[sp,#48]
ldr r1,[r0,#0]
ldr r6,[sp,#140]
ldr r3,[sp,#384]
ldr r7,[sp,#88]
ldr r4,[sp,#412]
ldr r8,[sp,#236]
ldr r5,[sp,#276]
ldr lr,[r0,#108]
eor r1,r6
eor r3,r7
eor r4,r8
eor r5,lr
and lr,r10,r3,lsr #3
and r6,r11,r4,lsr #2
eor lr,r6
and r6,r12,r5,lsr #1
eor lr,r6
eor r1,r1,r3,lsl #1
eor r1,r1,r4,lsl #2
eor r1,r1,r5,lsl #3
eor r1,r1,lr,lsl #4
eor r1,r9
ldr r2,[sp,#344]
ldr r6,[sp,#212]
ldr r3,[sp,#292]
ldr r7,[sp,#180]
ldr r4,[sp,#312]
ldr r8,[sp,#188]
ldr r5,[sp,#396]
ldr r9,[sp,#232]
eor r2,r6
eor r3,r7
eor r4,r8
eor r5,r9
and r9,r10,r3,lsr #3
and r6,r11,r4,lsr #2
eor r9,r6
and r6,r12,r5,lsr #1
eor r9,r6
eor r2,r2,r3,lsl #1
eor r2,r2,r4,lsl #2
eor r2,r2,r5,lsl #3
eor r2,r2,r9,lsl #4
eor r2,lr
eor r6,r2,r1,lsr #4
and r6,#0x0f0f0f0f
eor r2,r6
eor r1,r1,r6,lsl #4
str r1,[sp,#20]
str r2,[sp,#52]
ldr r1,[sp,#384]
ldr r6,[r0,#156]
ldr r3,[sp,#284]
ldr r7,[sp,#128]
ldr r4,[sp,#380]
ldr r8,[sp,#68]
ldr r5,[sp,#244]
ldr lr,[sp,#220]
eor r1,r6
eor r3,r7
eor r4,r8
eor r5,lr
and lr,r10,r3,lsr #3
and r6,r11,r4,lsr #2
eor lr,r6
and r6,r12,r5,lsr #1
eor lr,r6
eor r1,r1,r3,lsl #1
eor r1,r1,r4,lsl #2
eor r1,r1,r5,lsl #3
eor r1,r1,lr,lsl #4
eor r1,r9
ldr r2,[sp,#424]
ldr r6,[sp,#144]
ldr r3,[r0,#0]
ldr r7,[sp,#188]
ldr r4,[sp,#360]
ldr r8,[sp,#204]
ldr r5,[sp,#352]
ldr r9,[sp,#176]
eor r2,r6
eor r3,r7
eor r4,r8
eor r5,r9
and r9,r10,r3,lsr #3
and r6,r11,r4,lsr #2
eor r9,r6
and r6,r12,r5,lsr #1
eor r9,r6
eor r2,r2,r3,lsl #1
eor r2,r2,r4,lsl #2
eor r2,r2,r5,lsl #3
eor r2,r2,r9,lsl #4
eor r2,lr
eor r6,r2,r1,lsr #4
and r6,#0x0f0f0f0f
eor r2,r6
eor r1,r1,r6,lsl #4
str r1,[sp,#24]
str r2,[sp,#56]
ldr r1,[sp,#288]
ldr r6,[sp,#100]
ldr r3,[sp,#320]
ldr r7,[sp,#76]
ldr r4,[sp,#340]
ldr r8,[sp,#228]
ldr r5,[sp,#216]
eor r1,r6
eor r3,r7
eor r4,r8
and lr,r10,r3,lsr #3
and r6,r11,r4,lsr #2
eor lr,r6
and r6,r12,r5,lsr #1
eor lr,r6
eor r1,r1,r3,lsl #1
eor r1,r1,r4,lsl #2
eor r1,r1,r5,lsl #3
eor r1,r1,lr,lsl #4
eor r1,r9
ldr r2,[sp,#420]
ldr r6,[sp,#64]
eor r2,r6
eor r2,lr
eor r6,r2,r1,lsr #4
and r6,#0x0f0f0f0f
eor r2,r6
eor r1,r1,r6,lsl #4
str r1,[sp,#28]
str r2,[sp,#60]
ldr r1,[sp,#436]
pop {r2-r9}
eor r10,r3,r2,lsr #8
and r10,#0x00ff00ff
eor r3,r10
eor r2,r2,r10,lsl #8
eor r10,r5,r4,lsr #8
and r10,#0x00ff00ff
eor r5,r10
eor r4,r4,r10,lsl #8
eor r10,r7,r6,lsr #8
and r10,#0x00ff00ff
eor r7,r10
eor r6,r6,r10,lsl #8
eor r10,r9,r8,lsr #8
and r10,#0x00ff00ff
eor r9,r10
eor r8,r8,r10,lsl #8
pkhbt r10,r2,r4,lsl #16
pkhtb r4,r4,r2,asr #16
pkhbt r11,r3,r5,lsl #16
pkhtb r5,r5,r3,asr #16
pkhbt r2,r6,r8,lsl #16
pkhtb r8,r8,r6,asr #16
pkhbt r3,r7,r9,lsl #16
pkhtb r9,r9,r7,asr #16
str r10,[r1,#0]
str r2,[r1,#4]
str r11,[r1,#16]
str r3,[r1,#20]
str r4,[r1,#32]
str r8,[r1,#36]
str r5,[r1,#48]
str r9,[r1,#52]
pop {r2-r9}
eor r10,r3,r2,lsr #8
and r10,#0x00ff00ff
eor r3,r10
eor r2,r2,r10,lsl #8
eor r10,r5,r4,lsr #8
and r10,#0x00ff00ff
eor r5,r10
eor r4,r4,r10,lsl #8
eor r10,r7,r6,lsr #8
and r10,#0x00ff00ff
eor r7,r10
eor r6,r6,r10,lsl #8
eor r10,r9,r8,lsr #8
and r10,#0x00ff00ff
eor r9,r10
eor r8,r8,r10,lsl #8
pkhbt r10,r2,r4,lsl #16
pkhtb r4,r4,r2,asr #16
pkhbt r11,r3,r5,lsl #16
pkhtb r5,r5,r3,asr #16
pkhbt r2,r6,r8,lsl #16
pkhtb r8,r8,r6,asr #16
pkhbt r3,r7,r9,lsl #16
pkhtb r9,r9,r7,asr #16
str r10,[r1,#8]
str r2,[r1,#12]
str r11,[r1,#24]
str r3,[r1,#28]
str r4,[r1,#40]
str r8,[r1,#44]
str r5,[r1,#56]
str r9,[r1,#60]
ldr r2,[sp,#364]
add r1,#64
add r0,#4
add sp,#364
subs r2,#1
str r2,[sp]
str r1,[sp,#8]
bne 1b
add sp,#12
pop {r4-r11,pc}
.size cvt,.-cvt
.section .rodata.SH,"a"
.align 2
.global SH
SH:
.word sh00
.word sh01
.word sh02
.word sh03
.word sh04
.word sh10
.word sh11
.word sh12
.word sh13
.word sh14
.word sh20
.word sh21
.word sh22
.word sh23
.word sh24
