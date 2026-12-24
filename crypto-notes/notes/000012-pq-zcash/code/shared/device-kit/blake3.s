.syntax unified
.thumb
.section .text.b3_compress,"ax"
.global b3_compress
.type b3_compress,%function
.thumb_func
b3_compress:
push {r0,r1,r4-r11,lr}
sub sp,#80
ldm r2!,{r4-r11}
mov r12,sp
stm r12!,{r4-r11}
ldm r2,{r4-r11}
stm r12!,{r4-r11}
mov r8,r3
ldr r9,[sp,#124]
ldr r11,[sp,#128]
uxtb r10,r11
ubfx r11,r11,#8,#8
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
ldr lr,[sp,#128]
cmp lr,#0
bmi 1f
ldr r12,[sp,#80]
stm r12,{r0-r7}
add sp,#88
pop {r4-r11,pc}
1:stm sp,{r0-r7}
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
ldr r12,[sp,#80]
add r12,#32
stm r12,{r0-r7}
ldm sp,{r0-r7}
stmdb r12,{r0-r7}
add sp,#88
pop {r4-r11,pc}
.size b3_compress,.-b3_compress
.section .text.b3_short,"ax"
.global b3_short
.type b3_short,%function
.thumb_func
b3_short:
push {r0,r1,r4-r11,lr}
sub sp,#80
ldm r2!,{r4-r11}
mov r12,sp
stm r12!,{r4-r11}
ldm r2,{r4-r11}
stm r12!,{r4-r11}
mov r8,r3
mov r9,#0
ldr r11,[sp,#124]
uxtb r10,r11
ubfx r11,r11,#8,#8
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
ldr lr,[sp,#124]
cmp lr,#0
bmi 1f
ldr r12,[sp,#80]
stm r12,{r0-r7}
add sp,#88
pop {r4-r11,pc}
1:stm sp,{r0-r7}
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
ldr r12,[sp,#80]
add r12,#32
stm r12,{r0-r7}
ldm sp,{r0-r7}
stmdb r12,{r0-r7}
add sp,#88
pop {r4-r11,pc}
.size b3_short,.-b3_short
