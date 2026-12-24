.syntax unified
.thumb
.section .text.sha256_block,"ax"
.align 2
.Lsha256_blocka0: .word 0x428a2f98
.Lsha256_blocka1: .word 0x71374491
.Lsha256_blocka2: .word 0xb5c0fbcf
.Lsha256_blocka3: .word 0xe9b5dba5
.Lsha256_blocka4: .word 0x3956c25b
.Lsha256_blocka5: .word 0x59f111f1
.Lsha256_blocka6: .word 0x923f82a4
.Lsha256_blocka7: .word 0xab1c5ed5
.Lsha256_blocka8: .word 0xd807aa98
.Lsha256_blocka9: .word 0x12835b01
.Lsha256_blocka10: .word 0x243185be
.Lsha256_blocka11: .word 0x550c7dc3
.Lsha256_blocka12: .word 0x72be5d74
.Lsha256_blocka13: .word 0x80deb1fe
.Lsha256_blocka14: .word 0x9bdc06a7
.Lsha256_blocka15: .word 0xc19bf174
.Lsha256_blocka16: .word 0xe49b69c1
.Lsha256_blocka17: .word 0xefbe4786
.Lsha256_blocka18: .word 0xfc19dc6
.Lsha256_blocka19: .word 0x240ca1cc
.Lsha256_blocka20: .word 0x2de92c6f
.Lsha256_blocka21: .word 0x4a7484aa
.Lsha256_blocka22: .word 0x5cb0a9dc
.Lsha256_blocka23: .word 0x76f988da
.global sha256_block
.type sha256_block,%function
.thumb_func
sha256_block:
push {r0,r1,r4-r11,lr}
sub sp,#256
mov lr,#1
ldr r11,[r2,#0]
ldr r10,[r2,#4]
ldr r9,[r2,#36]
ldr r8,[r2,#56]
ldr r7,[r2,#8]
ldr r6,[r2,#40]
ldr r5,[r2,#60]
ldr r4,[r2,#12]
ldr r3,[r2,#44]
ldr r1,[r2,#16]
ldr r0,[r2,#48]
str r11,[sp,#0]
str r10,[sp,#4]
str r7,[sp,#8]
str r4,[sp,#12]
str r1,[sp,#16]
str r9,[sp,#36]
str r6,[sp,#40]
str r3,[sp,#44]
str r0,[sp,#48]
str r8,[sp,#56]
str r5,[sp,#60]
ror r12,r10,#7
eor r12,r12,r10,ror #18
eor r12,r12,r10,lsr #3
umaal r11,r12,r9,lr
ror r12,r8,#17
eor r12,r12,r8,ror #19
eor r12,r12,r8,lsr #10
add r11,r11,r12
ror r12,r7,#7
eor r12,r12,r7,ror #18
eor r12,r12,r7,lsr #3
umaal r10,r12,r6,lr
ror r12,r5,#17
eor r12,r12,r5,ror #19
eor r12,r12,r5,lsr #10
add r10,r10,r12
ror r12,r4,#7
eor r12,r12,r4,ror #18
eor r12,r12,r4,lsr #3
umaal r7,r12,r3,lr
ror r12,r11,#17
eor r12,r12,r11,ror #19
eor r12,r12,r11,lsr #10
add r7,r7,r12
ror r12,r1,#7
eor r12,r12,r1,ror #18
eor r12,r12,r1,lsr #3
umaal r4,r12,r0,lr
ror r12,r10,#17
eor r12,r12,r10,ror #19
eor r12,r12,r10,lsr #10
add r4,r4,r12
str r11,[sp,#64]
str r10,[sp,#68]
str r7,[sp,#72]
str r4,[sp,#76]
ldr r0,[r2,#20]
ldr r3,[r2,#52]
ldr r6,[r2,#24]
ldr r9,[r2,#28]
ror r12,r0,#7
eor r12,r12,r0,ror #18
eor r12,r12,r0,lsr #3
umaal r1,r12,r3,lr
ror r12,r7,#17
eor r12,r12,r7,ror #19
eor r12,r12,r7,lsr #10
add r1,r1,r12
str r0,[sp,#20]
str r6,[sp,#24]
str r9,[sp,#28]
str r3,[sp,#52]
str r1,[sp,#80]
ldr r3,[r2,#32]
ror r12,r6,#7
eor r12,r12,r6,ror #18
eor r12,r12,r6,lsr #3
umaal r0,r12,r8,lr
ror r12,r4,#17
eor r12,r12,r4,ror #19
eor r12,r12,r4,lsr #10
add r0,r0,r12
ror r12,r9,#7
eor r12,r12,r9,ror #18
eor r12,r12,r9,lsr #3
umaal r6,r12,r5,lr
ror r12,r1,#17
eor r12,r12,r1,ror #19
eor r12,r12,r1,lsr #10
add r6,r6,r12
ror r12,r3,#7
eor r12,r12,r3,ror #18
eor r12,r12,r3,lsr #3
umaal r9,r12,r11,lr
ror r12,r0,#17
eor r12,r12,r0,ror #19
eor r12,r12,r0,lsr #10
add r9,r9,r12
str r3,[sp,#32]
str r0,[sp,#84]
str r6,[sp,#88]
str r9,[sp,#92]
ldr r11,[sp,#36]
ldr r5,[sp,#40]
ldr r8,[sp,#44]
ldr r2,[sp,#48]
ror r12,r11,#7
eor r12,r12,r11,ror #18
eor r12,r12,r11,lsr #3
umaal r3,r12,r10,lr
ror r12,r6,#17
eor r12,r12,r6,ror #19
eor r12,r12,r6,lsr #10
add r3,r3,r12
ror r12,r5,#7
eor r12,r12,r5,ror #18
eor r12,r12,r5,lsr #3
umaal r11,r12,r7,lr
ror r12,r9,#17
eor r12,r12,r9,ror #19
eor r12,r12,r9,lsr #10
add r11,r11,r12
ror r12,r8,#7
eor r12,r12,r8,ror #18
eor r12,r12,r8,lsr #3
umaal r5,r12,r4,lr
ror r12,r3,#17
eor r12,r12,r3,ror #19
eor r12,r12,r3,lsr #10
add r5,r5,r12
ror r12,r2,#7
eor r12,r12,r2,ror #18
eor r12,r12,r2,lsr #3
umaal r8,r12,r1,lr
ror r12,r11,#17
eor r12,r12,r11,ror #19
eor r12,r12,r11,lsr #10
add r8,r8,r12
str r3,[sp,#96]
str r11,[sp,#100]
str r5,[sp,#104]
str r8,[sp,#108]
ldr r1,[sp,#52]
ldr r4,[sp,#56]
ror r12,r1,#7
eor r12,r12,r1,ror #18
eor r12,r12,r1,lsr #3
umaal r2,r12,r0,lr
ror r12,r5,#17
eor r12,r12,r5,ror #19
eor r12,r12,r5,lsr #10
add r2,r2,r12
ror r12,r4,#7
eor r12,r12,r4,ror #18
eor r12,r12,r4,lsr #3
umaal r1,r12,r6,lr
ror r12,r8,#17
eor r12,r12,r8,ror #19
eor r12,r12,r8,lsr #10
add r1,r1,r12
str r2,[sp,#112]
str r1,[sp,#116]
ldr r6,[sp,#60]
ldr r0,[sp,#64]
ror r12,r6,#7
eor r12,r12,r6,ror #18
eor r12,r12,r6,lsr #3
umaal r4,r12,r9,lr
ror r12,r2,#17
eor r12,r12,r2,ror #19
eor r12,r12,r2,lsr #10
add r4,r4,r12
ror r12,r0,#7
eor r12,r12,r0,ror #18
eor r12,r12,r0,lsr #3
umaal r6,r12,r3,lr
ror r12,r1,#17
eor r12,r12,r1,ror #19
eor r12,r12,r1,lsr #10
add r6,r6,r12
ror r12,r10,#7
eor r12,r12,r10,ror #18
eor r12,r12,r10,lsr #3
umaal r0,r12,r11,lr
ror r12,r4,#17
eor r12,r12,r4,ror #19
eor r12,r12,r4,lsr #10
add r0,r0,r12
ror r12,r7,#7
eor r12,r12,r7,ror #18
eor r12,r12,r7,lsr #3
umaal r10,r12,r5,lr
ror r12,r6,#17
eor r12,r12,r6,ror #19
eor r12,r12,r6,lsr #10
add r10,r10,r12
str r4,[sp,#120]
str r6,[sp,#124]
str r0,[sp,#128]
str r10,[sp,#132]
ldr r5,[sp,#76]
ldr r11,[sp,#80]
ldr r3,[sp,#84]
ror r12,r5,#7
eor r12,r12,r5,ror #18
eor r12,r12,r5,lsr #3
umaal r7,r12,r8,lr
ror r12,r0,#17
eor r12,r12,r0,ror #19
eor r12,r12,r0,lsr #10
add r7,r7,r12
ror r12,r11,#7
eor r12,r12,r11,ror #18
eor r12,r12,r11,lsr #3
umaal r5,r12,r2,lr
ror r12,r10,#17
eor r12,r12,r10,ror #19
eor r12,r12,r10,lsr #10
add r5,r5,r12
ror r12,r3,#7
eor r12,r12,r3,ror #18
eor r12,r12,r3,lsr #3
umaal r11,r12,r1,lr
ror r12,r7,#17
eor r12,r12,r7,ror #19
eor r12,r12,r7,lsr #10
add r11,r11,r12
str r7,[sp,#136]
str r5,[sp,#140]
str r11,[sp,#144]
ldr r1,[sp,#88]
ldr r2,[sp,#96]
ldr r8,[sp,#100]
ror r12,r1,#7
eor r12,r12,r1,ror #18
eor r12,r12,r1,lsr #3
umaal r3,r12,r4,lr
ror r12,r5,#17
eor r12,r12,r5,ror #19
eor r12,r12,r5,lsr #10
add r3,r3,r12
ror r12,r9,#7
eor r12,r12,r9,ror #18
eor r12,r12,r9,lsr #3
umaal r1,r12,r6,lr
ror r12,r11,#17
eor r12,r12,r11,ror #19
eor r12,r12,r11,lsr #10
add r1,r1,r12
ror r12,r2,#7
eor r12,r12,r2,ror #18
eor r12,r12,r2,lsr #3
umaal r9,r12,r0,lr
ror r12,r3,#17
eor r12,r12,r3,ror #19
eor r12,r12,r3,lsr #10
add r9,r9,r12
ror r12,r8,#7
eor r12,r12,r8,ror #18
eor r12,r12,r8,lsr #3
umaal r2,r12,r10,lr
ror r12,r1,#17
eor r12,r12,r1,ror #19
eor r12,r12,r1,lsr #10
add r2,r2,r12
str r3,[sp,#148]
str r1,[sp,#152]
str r9,[sp,#156]
str r2,[sp,#160]
ldr r10,[sp,#104]
ldr r0,[sp,#108]
ror r12,r10,#7
eor r12,r12,r10,ror #18
eor r12,r12,r10,lsr #3
umaal r8,r12,r7,lr
ror r12,r9,#17
eor r12,r12,r9,ror #19
eor r12,r12,r9,lsr #10
add r8,r8,r12
ror r12,r0,#7
eor r12,r12,r0,ror #18
eor r12,r12,r0,lsr #3
umaal r10,r12,r5,lr
ror r12,r2,#17
eor r12,r12,r2,ror #19
eor r12,r12,r2,lsr #10
add r10,r10,r12
str r8,[sp,#164]
str r10,[sp,#168]
ldr r5,[sp,#112]
ldr r7,[sp,#116]
ror r12,r5,#7
eor r12,r12,r5,ror #18
eor r12,r12,r5,lsr #3
umaal r0,r12,r11,lr
ror r12,r8,#17
eor r12,r12,r8,ror #19
eor r12,r12,r8,lsr #10
add r0,r0,r12
ror r12,r7,#7
eor r12,r12,r7,ror #18
eor r12,r12,r7,lsr #3
umaal r5,r12,r3,lr
ror r12,r10,#17
eor r12,r12,r10,ror #19
eor r12,r12,r10,lsr #10
add r5,r5,r12
ror r12,r4,#7
eor r12,r12,r4,ror #18
eor r12,r12,r4,lsr #3
umaal r7,r12,r1,lr
ror r12,r0,#17
eor r12,r12,r0,ror #19
eor r12,r12,r0,lsr #10
add r7,r7,r12
ror r12,r6,#7
eor r12,r12,r6,ror #18
eor r12,r12,r6,lsr #3
umaal r4,r12,r9,lr
ror r12,r5,#17
eor r12,r12,r5,ror #19
eor r12,r12,r5,lsr #10
add r4,r4,r12
str r0,[sp,#172]
str r5,[sp,#176]
str r7,[sp,#180]
str r4,[sp,#184]
ldr r9,[sp,#128]
ldr r1,[sp,#132]
ror r12,r9,#7
eor r12,r12,r9,ror #18
eor r12,r12,r9,lsr #3
umaal r6,r12,r2,lr
ror r12,r7,#17
eor r12,r12,r7,ror #19
eor r12,r12,r7,lsr #10
add r6,r6,r12
ror r12,r1,#7
eor r12,r12,r1,ror #18
eor r12,r12,r1,lsr #3
umaal r9,r12,r8,lr
ror r12,r4,#17
eor r12,r12,r4,ror #19
eor r12,r12,r4,lsr #10
add r9,r9,r12
str r6,[sp,#188]
str r9,[sp,#192]
ldr r8,[sp,#136]
ldr r2,[sp,#140]
ror r12,r8,#7
eor r12,r12,r8,ror #18
eor r12,r12,r8,lsr #3
umaal r1,r12,r10,lr
ror r12,r6,#17
eor r12,r12,r6,ror #19
eor r12,r12,r6,lsr #10
add r1,r1,r12
ror r12,r2,#7
eor r12,r12,r2,ror #18
eor r12,r12,r2,lsr #3
umaal r8,r12,r0,lr
ror r12,r9,#17
eor r12,r12,r9,ror #19
eor r12,r12,r9,lsr #10
add r8,r8,r12
ror r12,r11,#7
eor r12,r12,r11,ror #18
eor r12,r12,r11,lsr #3
umaal r2,r12,r5,lr
ror r12,r1,#17
eor r12,r12,r1,ror #19
eor r12,r12,r1,lsr #10
add r2,r2,r12
ror r12,r3,#7
eor r12,r12,r3,ror #18
eor r12,r12,r3,lsr #3
umaal r11,r12,r7,lr
ror r12,r8,#17
eor r12,r12,r8,ror #19
eor r12,r12,r8,lsr #10
add r11,r11,r12
str r1,[sp,#196]
str r8,[sp,#200]
str r2,[sp,#204]
str r11,[sp,#208]
ldr r7,[sp,#152]
ldr r5,[sp,#156]
ror r12,r7,#7
eor r12,r12,r7,ror #18
eor r12,r12,r7,lsr #3
umaal r3,r12,r4,lr
ror r12,r2,#17
eor r12,r12,r2,ror #19
eor r12,r12,r2,lsr #10
add r3,r3,r12
ror r12,r5,#7
eor r12,r12,r5,ror #18
eor r12,r12,r5,lsr #3
umaal r7,r12,r6,lr
ror r12,r11,#17
eor r12,r12,r11,ror #19
eor r12,r12,r11,lsr #10
add r7,r7,r12
str r3,[sp,#212]
str r7,[sp,#216]
ldr r6,[sp,#160]
ldr r4,[sp,#164]
ror r12,r6,#7
eor r12,r12,r6,ror #18
eor r12,r12,r6,lsr #3
umaal r5,r12,r9,lr
ror r12,r3,#17
eor r12,r12,r3,ror #19
eor r12,r12,r3,lsr #10
add r5,r5,r12
ror r12,r4,#7
eor r12,r12,r4,ror #18
eor r12,r12,r4,lsr #3
umaal r6,r12,r1,lr
ror r12,r7,#17
eor r12,r12,r7,ror #19
eor r12,r12,r7,lsr #10
add r6,r6,r12
ror r12,r10,#7
eor r12,r12,r10,ror #18
eor r12,r12,r10,lsr #3
umaal r4,r12,r8,lr
ror r12,r5,#17
eor r12,r12,r5,ror #19
eor r12,r12,r5,lsr #10
add r4,r4,r12
ror r12,r0,#7
eor r12,r12,r0,ror #18
eor r12,r12,r0,lsr #3
umaal r10,r12,r2,lr
ror r12,r6,#17
eor r12,r12,r6,ror #19
eor r12,r12,r6,lsr #10
add r10,r10,r12
str r5,[sp,#220]
str r6,[sp,#224]
str r4,[sp,#228]
str r10,[sp,#232]
ldr r9,[sp,#176]
ldr r2,[sp,#180]
ldr r8,[sp,#184]
ldr r1,[sp,#188]
ror r12,r9,#7
eor r12,r12,r9,ror #18
eor r12,r12,r9,lsr #3
umaal r0,r12,r11,lr
ror r12,r4,#17
eor r12,r12,r4,ror #19
eor r12,r12,r4,lsr #10
add r0,r0,r12
ror r12,r2,#7
eor r12,r12,r2,ror #18
eor r12,r12,r2,lsr #3
umaal r9,r12,r3,lr
ror r12,r10,#17
eor r12,r12,r10,ror #19
eor r12,r12,r10,lsr #10
add r9,r9,r12
ror r12,r8,#7
eor r12,r12,r8,ror #18
eor r12,r12,r8,lsr #3
umaal r2,r12,r7,lr
ror r12,r0,#17
eor r12,r12,r0,ror #19
eor r12,r12,r0,lsr #10
add r2,r2,r12
ror r12,r1,#7
eor r12,r12,r1,ror #18
eor r12,r12,r1,lsr #3
umaal r8,r12,r5,lr
ror r12,r9,#17
eor r12,r12,r9,ror #19
eor r12,r12,r9,lsr #10
add r8,r8,r12
str r0,[sp,#236]
str r9,[sp,#240]
str r2,[sp,#244]
str r8,[sp,#248]
ldr r8,[sp,#192]
ror r12,r8,#7
eor r12,r12,r8,ror #18
eor r12,r12,r8,lsr #3
umaal r1,r12,r6,lr
ror r12,r2,#17
eor r12,r12,r2,ror #19
eor r12,r12,r2,lsr #10
add r1,r1,r12
ldr r12,[sp,#260]
str r1,[sp,#252]
ldm r12,{r0-r7}
eor r8,r1,r2
ldr.w r9,.Lsha256_blocka0
ldr r10,[sp,#0]
ldr.w r11,.Lsha256_blocka1
ldr r12,[sp,#4]
umaal r7,r9,r10,lr
and r9,r4,r5
bic r10,r6,r4
umaal r7,r9,r10,lr
eor r9,r4,r4,ror #5
eor r9,r9,r4,ror #19
add r7,r7,r9,ror #6
add r3,r3,r7
eor r9,r0,r0,ror #11
eor r9,r9,r0,ror #20
add r7,r7,r9,ror #2
eor r10,r0,r1
and r8,r8,r10
eor r8,r8,r1
add r7,r7,r8
umaal r6,r11,r12,lr
and r11,r3,r4
bic r12,r5,r3
umaal r6,r11,r12,lr
eor r11,r3,r3,ror #5
eor r11,r11,r3,ror #19
add r6,r6,r11,ror #6
add r2,r2,r6
eor r11,r7,r7,ror #11
eor r11,r11,r7,ror #20
add r6,r6,r11,ror #2
eor r12,r7,r0
and r10,r10,r12
eor r10,r10,r0
add r6,r6,r10
ldr.w r11,.Lsha256_blocka2
ldr r10,[sp,#8]
ldr.w r9,.Lsha256_blocka3
ldr r8,[sp,#12]
umaal r5,r11,r10,lr
and r11,r2,r3
bic r10,r4,r2
umaal r5,r11,r10,lr
eor r11,r2,r2,ror #5
eor r11,r11,r2,ror #19
add r5,r5,r11,ror #6
add r1,r1,r5
eor r11,r6,r6,ror #11
eor r11,r11,r6,ror #20
add r5,r5,r11,ror #2
eor r10,r6,r7
and r12,r12,r10
eor r12,r12,r7
add r5,r5,r12
umaal r4,r9,r8,lr
and r9,r1,r2
bic r8,r3,r1
umaal r4,r9,r8,lr
eor r9,r1,r1,ror #5
eor r9,r9,r1,ror #19
add r4,r4,r9,ror #6
add r0,r0,r4
eor r9,r5,r5,ror #11
eor r9,r9,r5,ror #20
add r4,r4,r9,ror #2
eor r8,r5,r6
and r10,r10,r8
eor r10,r10,r6
add r4,r4,r10
ldr.w r9,.Lsha256_blocka4
ldr r10,[sp,#16]
ldr.w r11,.Lsha256_blocka5
ldr r12,[sp,#20]
umaal r3,r9,r10,lr
and r9,r0,r1
bic r10,r2,r0
umaal r3,r9,r10,lr
eor r9,r0,r0,ror #5
eor r9,r9,r0,ror #19
add r3,r3,r9,ror #6
add r7,r7,r3
eor r9,r4,r4,ror #11
eor r9,r9,r4,ror #20
add r3,r3,r9,ror #2
eor r10,r4,r5
and r8,r8,r10
eor r8,r8,r5
add r3,r3,r8
umaal r2,r11,r12,lr
and r11,r7,r0
bic r12,r1,r7
umaal r2,r11,r12,lr
eor r11,r7,r7,ror #5
eor r11,r11,r7,ror #19
add r2,r2,r11,ror #6
add r6,r6,r2
eor r11,r3,r3,ror #11
eor r11,r11,r3,ror #20
add r2,r2,r11,ror #2
eor r12,r3,r4
and r10,r10,r12
eor r10,r10,r4
add r2,r2,r10
ldr.w r11,.Lsha256_blocka6
ldr r10,[sp,#24]
ldr.w r9,.Lsha256_blocka7
ldr r8,[sp,#28]
umaal r1,r11,r10,lr
and r11,r6,r7
bic r10,r0,r6
umaal r1,r11,r10,lr
eor r11,r6,r6,ror #5
eor r11,r11,r6,ror #19
add r1,r1,r11,ror #6
add r5,r5,r1
eor r11,r2,r2,ror #11
eor r11,r11,r2,ror #20
add r1,r1,r11,ror #2
eor r10,r2,r3
and r12,r12,r10
eor r12,r12,r3
add r1,r1,r12
umaal r0,r9,r8,lr
and r9,r5,r6
bic r8,r7,r5
umaal r0,r9,r8,lr
eor r9,r5,r5,ror #5
eor r9,r9,r5,ror #19
add r0,r0,r9,ror #6
add r4,r4,r0
eor r9,r1,r1,ror #11
eor r9,r9,r1,ror #20
add r0,r0,r9,ror #2
eor r8,r1,r2
and r10,r10,r8
eor r10,r10,r2
add r0,r0,r10
ldr.w r9,.Lsha256_blocka8
ldr r10,[sp,#32]
ldr.w r11,.Lsha256_blocka9
ldr r12,[sp,#36]
umaal r7,r9,r10,lr
and r9,r4,r5
bic r10,r6,r4
umaal r7,r9,r10,lr
eor r9,r4,r4,ror #5
eor r9,r9,r4,ror #19
add r7,r7,r9,ror #6
add r3,r3,r7
eor r9,r0,r0,ror #11
eor r9,r9,r0,ror #20
add r7,r7,r9,ror #2
eor r10,r0,r1
and r8,r8,r10
eor r8,r8,r1
add r7,r7,r8
umaal r6,r11,r12,lr
and r11,r3,r4
bic r12,r5,r3
umaal r6,r11,r12,lr
eor r11,r3,r3,ror #5
eor r11,r11,r3,ror #19
add r6,r6,r11,ror #6
add r2,r2,r6
eor r11,r7,r7,ror #11
eor r11,r11,r7,ror #20
add r6,r6,r11,ror #2
eor r12,r7,r0
and r10,r10,r12
eor r10,r10,r0
add r6,r6,r10
ldr.w r11,.Lsha256_blocka10
ldr r10,[sp,#40]
ldr.w r9,.Lsha256_blocka11
ldr r8,[sp,#44]
umaal r5,r11,r10,lr
and r11,r2,r3
bic r10,r4,r2
umaal r5,r11,r10,lr
eor r11,r2,r2,ror #5
eor r11,r11,r2,ror #19
add r5,r5,r11,ror #6
add r1,r1,r5
eor r11,r6,r6,ror #11
eor r11,r11,r6,ror #20
add r5,r5,r11,ror #2
eor r10,r6,r7
and r12,r12,r10
eor r12,r12,r7
add r5,r5,r12
umaal r4,r9,r8,lr
and r9,r1,r2
bic r8,r3,r1
umaal r4,r9,r8,lr
eor r9,r1,r1,ror #5
eor r9,r9,r1,ror #19
add r4,r4,r9,ror #6
add r0,r0,r4
eor r9,r5,r5,ror #11
eor r9,r9,r5,ror #20
add r4,r4,r9,ror #2
eor r8,r5,r6
and r10,r10,r8
eor r10,r10,r6
add r4,r4,r10
ldr.w r9,.Lsha256_blocka12
ldr r10,[sp,#48]
ldr.w r11,.Lsha256_blocka13
ldr r12,[sp,#52]
umaal r3,r9,r10,lr
and r9,r0,r1
bic r10,r2,r0
umaal r3,r9,r10,lr
eor r9,r0,r0,ror #5
eor r9,r9,r0,ror #19
add r3,r3,r9,ror #6
add r7,r7,r3
eor r9,r4,r4,ror #11
eor r9,r9,r4,ror #20
add r3,r3,r9,ror #2
eor r10,r4,r5
and r8,r8,r10
eor r8,r8,r5
add r3,r3,r8
umaal r2,r11,r12,lr
and r11,r7,r0
bic r12,r1,r7
umaal r2,r11,r12,lr
eor r11,r7,r7,ror #5
eor r11,r11,r7,ror #19
add r2,r2,r11,ror #6
add r6,r6,r2
eor r11,r3,r3,ror #11
eor r11,r11,r3,ror #20
add r2,r2,r11,ror #2
eor r12,r3,r4
and r10,r10,r12
eor r10,r10,r4
add r2,r2,r10
ldr.w r11,.Lsha256_blocka14
ldr r10,[sp,#56]
ldr.w r9,.Lsha256_blocka15
ldr r8,[sp,#60]
umaal r1,r11,r10,lr
and r11,r6,r7
bic r10,r0,r6
umaal r1,r11,r10,lr
eor r11,r6,r6,ror #5
eor r11,r11,r6,ror #19
add r1,r1,r11,ror #6
add r5,r5,r1
eor r11,r2,r2,ror #11
eor r11,r11,r2,ror #20
add r1,r1,r11,ror #2
eor r10,r2,r3
and r12,r12,r10
eor r12,r12,r3
add r1,r1,r12
umaal r0,r9,r8,lr
and r9,r5,r6
bic r8,r7,r5
umaal r0,r9,r8,lr
eor r9,r5,r5,ror #5
eor r9,r9,r5,ror #19
add r0,r0,r9,ror #6
add r4,r4,r0
eor r9,r1,r1,ror #11
eor r9,r9,r1,ror #20
add r0,r0,r9,ror #2
eor r8,r1,r2
and r10,r10,r8
eor r10,r10,r2
add r0,r0,r10
ldr.w r9,.Lsha256_blocka16
ldr r10,[sp,#64]
ldr.w r11,.Lsha256_blocka17
ldr r12,[sp,#68]
umaal r7,r9,r10,lr
and r9,r4,r5
bic r10,r6,r4
umaal r7,r9,r10,lr
eor r9,r4,r4,ror #5
eor r9,r9,r4,ror #19
add r7,r7,r9,ror #6
add r3,r3,r7
eor r9,r0,r0,ror #11
eor r9,r9,r0,ror #20
add r7,r7,r9,ror #2
eor r10,r0,r1
and r8,r8,r10
eor r8,r8,r1
add r7,r7,r8
umaal r6,r11,r12,lr
and r11,r3,r4
bic r12,r5,r3
umaal r6,r11,r12,lr
eor r11,r3,r3,ror #5
eor r11,r11,r3,ror #19
add r6,r6,r11,ror #6
add r2,r2,r6
eor r11,r7,r7,ror #11
eor r11,r11,r7,ror #20
add r6,r6,r11,ror #2
eor r12,r7,r0
and r10,r10,r12
eor r10,r10,r0
add r6,r6,r10
ldr.w r11,.Lsha256_blocka18
ldr r10,[sp,#72]
ldr.w r9,.Lsha256_blocka19
ldr r8,[sp,#76]
umaal r5,r11,r10,lr
and r11,r2,r3
bic r10,r4,r2
umaal r5,r11,r10,lr
eor r11,r2,r2,ror #5
eor r11,r11,r2,ror #19
add r5,r5,r11,ror #6
add r1,r1,r5
eor r11,r6,r6,ror #11
eor r11,r11,r6,ror #20
add r5,r5,r11,ror #2
eor r10,r6,r7
and r12,r12,r10
eor r12,r12,r7
add r5,r5,r12
umaal r4,r9,r8,lr
and r9,r1,r2
bic r8,r3,r1
umaal r4,r9,r8,lr
eor r9,r1,r1,ror #5
eor r9,r9,r1,ror #19
add r4,r4,r9,ror #6
add r0,r0,r4
eor r9,r5,r5,ror #11
eor r9,r9,r5,ror #20
add r4,r4,r9,ror #2
eor r8,r5,r6
and r10,r10,r8
eor r10,r10,r6
add r4,r4,r10
ldr.w r9,.Lsha256_blocka20
ldr r10,[sp,#80]
ldr.w r11,.Lsha256_blocka21
ldr r12,[sp,#84]
umaal r3,r9,r10,lr
and r9,r0,r1
bic r10,r2,r0
umaal r3,r9,r10,lr
eor r9,r0,r0,ror #5
eor r9,r9,r0,ror #19
add r3,r3,r9,ror #6
add r7,r7,r3
eor r9,r4,r4,ror #11
eor r9,r9,r4,ror #20
add r3,r3,r9,ror #2
eor r10,r4,r5
and r8,r8,r10
eor r8,r8,r5
add r3,r3,r8
umaal r2,r11,r12,lr
and r11,r7,r0
bic r12,r1,r7
umaal r2,r11,r12,lr
eor r11,r7,r7,ror #5
eor r11,r11,r7,ror #19
add r2,r2,r11,ror #6
add r6,r6,r2
eor r11,r3,r3,ror #11
eor r11,r11,r3,ror #20
add r2,r2,r11,ror #2
eor r12,r3,r4
and r10,r10,r12
eor r10,r10,r4
add r2,r2,r10
ldr.w r11,.Lsha256_blocka22
ldr r10,[sp,#88]
ldr.w r9,.Lsha256_blocka23
ldr r8,[sp,#92]
umaal r1,r11,r10,lr
and r11,r6,r7
bic r10,r0,r6
umaal r1,r11,r10,lr
eor r11,r6,r6,ror #5
eor r11,r11,r6,ror #19
add r1,r1,r11,ror #6
add r5,r5,r1
eor r11,r2,r2,ror #11
eor r11,r11,r2,ror #20
add r1,r1,r11,ror #2
eor r10,r2,r3
and r12,r12,r10
eor r12,r12,r3
add r1,r1,r12
umaal r0,r9,r8,lr
and r9,r5,r6
bic r8,r7,r5
umaal r0,r9,r8,lr
eor r9,r5,r5,ror #5
eor r9,r9,r5,ror #19
add r0,r0,r9,ror #6
add r4,r4,r0
eor r9,r1,r1,ror #11
eor r9,r9,r1,ror #20
add r0,r0,r9,ror #2
eor r8,r1,r2
and r10,r10,r8
eor r10,r10,r2
add r0,r0,r10
ldr.w r9,.Lsha256_blockb24
ldr r10,[sp,#96]
ldr.w r11,.Lsha256_blockb25
ldr r12,[sp,#100]
umaal r7,r9,r10,lr
and r9,r4,r5
bic r10,r6,r4
umaal r7,r9,r10,lr
eor r9,r4,r4,ror #5
eor r9,r9,r4,ror #19
add r7,r7,r9,ror #6
add r3,r3,r7
eor r9,r0,r0,ror #11
eor r9,r9,r0,ror #20
add r7,r7,r9,ror #2
eor r10,r0,r1
and r8,r8,r10
eor r8,r8,r1
add r7,r7,r8
umaal r6,r11,r12,lr
and r11,r3,r4
bic r12,r5,r3
umaal r6,r11,r12,lr
eor r11,r3,r3,ror #5
eor r11,r11,r3,ror #19
add r6,r6,r11,ror #6
add r2,r2,r6
eor r11,r7,r7,ror #11
eor r11,r11,r7,ror #20
add r6,r6,r11,ror #2
eor r12,r7,r0
and r10,r10,r12
eor r10,r10,r0
add r6,r6,r10
ldr.w r11,.Lsha256_blockb26
ldr r10,[sp,#104]
ldr.w r9,.Lsha256_blockb27
ldr r8,[sp,#108]
umaal r5,r11,r10,lr
and r11,r2,r3
bic r10,r4,r2
umaal r5,r11,r10,lr
eor r11,r2,r2,ror #5
eor r11,r11,r2,ror #19
add r5,r5,r11,ror #6
add r1,r1,r5
eor r11,r6,r6,ror #11
eor r11,r11,r6,ror #20
add r5,r5,r11,ror #2
eor r10,r6,r7
and r12,r12,r10
eor r12,r12,r7
add r5,r5,r12
umaal r4,r9,r8,lr
and r9,r1,r2
bic r8,r3,r1
umaal r4,r9,r8,lr
eor r9,r1,r1,ror #5
eor r9,r9,r1,ror #19
add r4,r4,r9,ror #6
add r0,r0,r4
eor r9,r5,r5,ror #11
eor r9,r9,r5,ror #20
add r4,r4,r9,ror #2
eor r8,r5,r6
and r10,r10,r8
eor r10,r10,r6
add r4,r4,r10
ldr.w r9,.Lsha256_blockb28
ldr r10,[sp,#112]
ldr.w r11,.Lsha256_blockb29
ldr r12,[sp,#116]
umaal r3,r9,r10,lr
and r9,r0,r1
bic r10,r2,r0
umaal r3,r9,r10,lr
eor r9,r0,r0,ror #5
eor r9,r9,r0,ror #19
add r3,r3,r9,ror #6
add r7,r7,r3
eor r9,r4,r4,ror #11
eor r9,r9,r4,ror #20
add r3,r3,r9,ror #2
eor r10,r4,r5
and r8,r8,r10
eor r8,r8,r5
add r3,r3,r8
umaal r2,r11,r12,lr
and r11,r7,r0
bic r12,r1,r7
umaal r2,r11,r12,lr
eor r11,r7,r7,ror #5
eor r11,r11,r7,ror #19
add r2,r2,r11,ror #6
add r6,r6,r2
eor r11,r3,r3,ror #11
eor r11,r11,r3,ror #20
add r2,r2,r11,ror #2
eor r12,r3,r4
and r10,r10,r12
eor r10,r10,r4
add r2,r2,r10
ldr.w r11,.Lsha256_blockb30
ldr r10,[sp,#120]
ldr.w r9,.Lsha256_blockb31
ldr r8,[sp,#124]
umaal r1,r11,r10,lr
and r11,r6,r7
bic r10,r0,r6
umaal r1,r11,r10,lr
eor r11,r6,r6,ror #5
eor r11,r11,r6,ror #19
add r1,r1,r11,ror #6
add r5,r5,r1
eor r11,r2,r2,ror #11
eor r11,r11,r2,ror #20
add r1,r1,r11,ror #2
eor r10,r2,r3
and r12,r12,r10
eor r12,r12,r3
add r1,r1,r12
umaal r0,r9,r8,lr
and r9,r5,r6
bic r8,r7,r5
umaal r0,r9,r8,lr
eor r9,r5,r5,ror #5
eor r9,r9,r5,ror #19
add r0,r0,r9,ror #6
add r4,r4,r0
eor r9,r1,r1,ror #11
eor r9,r9,r1,ror #20
add r0,r0,r9,ror #2
eor r8,r1,r2
and r10,r10,r8
eor r10,r10,r2
add r0,r0,r10
ldr.w r9,.Lsha256_blockb32
ldr r10,[sp,#128]
ldr.w r11,.Lsha256_blockb33
ldr r12,[sp,#132]
umaal r7,r9,r10,lr
and r9,r4,r5
bic r10,r6,r4
umaal r7,r9,r10,lr
eor r9,r4,r4,ror #5
eor r9,r9,r4,ror #19
add r7,r7,r9,ror #6
add r3,r3,r7
eor r9,r0,r0,ror #11
eor r9,r9,r0,ror #20
add r7,r7,r9,ror #2
eor r10,r0,r1
and r8,r8,r10
eor r8,r8,r1
add r7,r7,r8
umaal r6,r11,r12,lr
and r11,r3,r4
bic r12,r5,r3
umaal r6,r11,r12,lr
eor r11,r3,r3,ror #5
eor r11,r11,r3,ror #19
add r6,r6,r11,ror #6
add r2,r2,r6
eor r11,r7,r7,ror #11
eor r11,r11,r7,ror #20
add r6,r6,r11,ror #2
eor r12,r7,r0
and r10,r10,r12
eor r10,r10,r0
add r6,r6,r10
ldr.w r11,.Lsha256_blockb34
ldr r10,[sp,#136]
ldr.w r9,.Lsha256_blockb35
ldr r8,[sp,#140]
umaal r5,r11,r10,lr
and r11,r2,r3
bic r10,r4,r2
umaal r5,r11,r10,lr
eor r11,r2,r2,ror #5
eor r11,r11,r2,ror #19
add r5,r5,r11,ror #6
add r1,r1,r5
eor r11,r6,r6,ror #11
eor r11,r11,r6,ror #20
add r5,r5,r11,ror #2
eor r10,r6,r7
and r12,r12,r10
eor r12,r12,r7
add r5,r5,r12
umaal r4,r9,r8,lr
and r9,r1,r2
bic r8,r3,r1
umaal r4,r9,r8,lr
eor r9,r1,r1,ror #5
eor r9,r9,r1,ror #19
add r4,r4,r9,ror #6
add r0,r0,r4
eor r9,r5,r5,ror #11
eor r9,r9,r5,ror #20
add r4,r4,r9,ror #2
eor r8,r5,r6
and r10,r10,r8
eor r10,r10,r6
add r4,r4,r10
ldr.w r9,.Lsha256_blockb36
ldr r10,[sp,#144]
ldr.w r11,.Lsha256_blockb37
ldr r12,[sp,#148]
umaal r3,r9,r10,lr
and r9,r0,r1
bic r10,r2,r0
umaal r3,r9,r10,lr
eor r9,r0,r0,ror #5
eor r9,r9,r0,ror #19
add r3,r3,r9,ror #6
add r7,r7,r3
eor r9,r4,r4,ror #11
eor r9,r9,r4,ror #20
add r3,r3,r9,ror #2
eor r10,r4,r5
and r8,r8,r10
eor r8,r8,r5
add r3,r3,r8
umaal r2,r11,r12,lr
and r11,r7,r0
bic r12,r1,r7
umaal r2,r11,r12,lr
eor r11,r7,r7,ror #5
eor r11,r11,r7,ror #19
add r2,r2,r11,ror #6
add r6,r6,r2
eor r11,r3,r3,ror #11
eor r11,r11,r3,ror #20
add r2,r2,r11,ror #2
eor r12,r3,r4
and r10,r10,r12
eor r10,r10,r4
add r2,r2,r10
ldr.w r11,.Lsha256_blockb38
ldr r10,[sp,#152]
ldr.w r9,.Lsha256_blockb39
ldr r8,[sp,#156]
umaal r1,r11,r10,lr
and r11,r6,r7
bic r10,r0,r6
umaal r1,r11,r10,lr
eor r11,r6,r6,ror #5
eor r11,r11,r6,ror #19
add r1,r1,r11,ror #6
add r5,r5,r1
eor r11,r2,r2,ror #11
eor r11,r11,r2,ror #20
add r1,r1,r11,ror #2
eor r10,r2,r3
and r12,r12,r10
eor r12,r12,r3
add r1,r1,r12
umaal r0,r9,r8,lr
and r9,r5,r6
bic r8,r7,r5
umaal r0,r9,r8,lr
eor r9,r5,r5,ror #5
eor r9,r9,r5,ror #19
add r0,r0,r9,ror #6
add r4,r4,r0
eor r9,r1,r1,ror #11
eor r9,r9,r1,ror #20
add r0,r0,r9,ror #2
eor r8,r1,r2
and r10,r10,r8
eor r10,r10,r2
add r0,r0,r10
ldr.w r9,.Lsha256_blockb40
ldr r10,[sp,#160]
ldr.w r11,.Lsha256_blockb41
ldr r12,[sp,#164]
umaal r7,r9,r10,lr
and r9,r4,r5
bic r10,r6,r4
umaal r7,r9,r10,lr
eor r9,r4,r4,ror #5
eor r9,r9,r4,ror #19
add r7,r7,r9,ror #6
add r3,r3,r7
eor r9,r0,r0,ror #11
eor r9,r9,r0,ror #20
add r7,r7,r9,ror #2
eor r10,r0,r1
and r8,r8,r10
eor r8,r8,r1
add r7,r7,r8
umaal r6,r11,r12,lr
and r11,r3,r4
bic r12,r5,r3
umaal r6,r11,r12,lr
eor r11,r3,r3,ror #5
eor r11,r11,r3,ror #19
add r6,r6,r11,ror #6
add r2,r2,r6
eor r11,r7,r7,ror #11
eor r11,r11,r7,ror #20
add r6,r6,r11,ror #2
eor r12,r7,r0
and r10,r10,r12
eor r10,r10,r0
add r6,r6,r10
ldr.w r11,.Lsha256_blockb42
ldr r10,[sp,#168]
ldr.w r9,.Lsha256_blockb43
ldr r8,[sp,#172]
umaal r5,r11,r10,lr
and r11,r2,r3
bic r10,r4,r2
umaal r5,r11,r10,lr
eor r11,r2,r2,ror #5
eor r11,r11,r2,ror #19
add r5,r5,r11,ror #6
add r1,r1,r5
eor r11,r6,r6,ror #11
eor r11,r11,r6,ror #20
add r5,r5,r11,ror #2
eor r10,r6,r7
and r12,r12,r10
eor r12,r12,r7
add r5,r5,r12
umaal r4,r9,r8,lr
and r9,r1,r2
bic r8,r3,r1
umaal r4,r9,r8,lr
eor r9,r1,r1,ror #5
eor r9,r9,r1,ror #19
add r4,r4,r9,ror #6
add r0,r0,r4
eor r9,r5,r5,ror #11
eor r9,r9,r5,ror #20
add r4,r4,r9,ror #2
eor r8,r5,r6
and r10,r10,r8
eor r10,r10,r6
add r4,r4,r10
ldr.w r9,.Lsha256_blockb44
ldr r10,[sp,#176]
ldr.w r11,.Lsha256_blockb45
ldr r12,[sp,#180]
umaal r3,r9,r10,lr
and r9,r0,r1
bic r10,r2,r0
umaal r3,r9,r10,lr
eor r9,r0,r0,ror #5
eor r9,r9,r0,ror #19
add r3,r3,r9,ror #6
add r7,r7,r3
eor r9,r4,r4,ror #11
eor r9,r9,r4,ror #20
add r3,r3,r9,ror #2
eor r10,r4,r5
and r8,r8,r10
eor r8,r8,r5
add r3,r3,r8
umaal r2,r11,r12,lr
and r11,r7,r0
bic r12,r1,r7
umaal r2,r11,r12,lr
eor r11,r7,r7,ror #5
eor r11,r11,r7,ror #19
add r2,r2,r11,ror #6
add r6,r6,r2
eor r11,r3,r3,ror #11
eor r11,r11,r3,ror #20
add r2,r2,r11,ror #2
eor r12,r3,r4
and r10,r10,r12
eor r10,r10,r4
add r2,r2,r10
ldr.w r11,.Lsha256_blockb46
ldr r10,[sp,#184]
ldr.w r9,.Lsha256_blockb47
ldr r8,[sp,#188]
umaal r1,r11,r10,lr
and r11,r6,r7
bic r10,r0,r6
umaal r1,r11,r10,lr
eor r11,r6,r6,ror #5
eor r11,r11,r6,ror #19
add r1,r1,r11,ror #6
add r5,r5,r1
eor r11,r2,r2,ror #11
eor r11,r11,r2,ror #20
add r1,r1,r11,ror #2
eor r10,r2,r3
and r12,r12,r10
eor r12,r12,r3
add r1,r1,r12
umaal r0,r9,r8,lr
and r9,r5,r6
bic r8,r7,r5
umaal r0,r9,r8,lr
eor r9,r5,r5,ror #5
eor r9,r9,r5,ror #19
add r0,r0,r9,ror #6
add r4,r4,r0
eor r9,r1,r1,ror #11
eor r9,r9,r1,ror #20
add r0,r0,r9,ror #2
eor r8,r1,r2
and r10,r10,r8
eor r10,r10,r2
add r0,r0,r10
ldr.w r9,.Lsha256_blockb48
ldr r10,[sp,#192]
ldr.w r11,.Lsha256_blockb49
ldr r12,[sp,#196]
umaal r7,r9,r10,lr
and r9,r4,r5
bic r10,r6,r4
umaal r7,r9,r10,lr
eor r9,r4,r4,ror #5
eor r9,r9,r4,ror #19
add r7,r7,r9,ror #6
add r3,r3,r7
eor r9,r0,r0,ror #11
eor r9,r9,r0,ror #20
add r7,r7,r9,ror #2
eor r10,r0,r1
and r8,r8,r10
eor r8,r8,r1
add r7,r7,r8
umaal r6,r11,r12,lr
and r11,r3,r4
bic r12,r5,r3
umaal r6,r11,r12,lr
eor r11,r3,r3,ror #5
eor r11,r11,r3,ror #19
add r6,r6,r11,ror #6
add r2,r2,r6
eor r11,r7,r7,ror #11
eor r11,r11,r7,ror #20
add r6,r6,r11,ror #2
eor r12,r7,r0
and r10,r10,r12
eor r10,r10,r0
add r6,r6,r10
ldr.w r11,.Lsha256_blockb50
ldr r10,[sp,#200]
ldr.w r9,.Lsha256_blockb51
ldr r8,[sp,#204]
umaal r5,r11,r10,lr
and r11,r2,r3
bic r10,r4,r2
umaal r5,r11,r10,lr
eor r11,r2,r2,ror #5
eor r11,r11,r2,ror #19
add r5,r5,r11,ror #6
add r1,r1,r5
eor r11,r6,r6,ror #11
eor r11,r11,r6,ror #20
add r5,r5,r11,ror #2
eor r10,r6,r7
and r12,r12,r10
eor r12,r12,r7
add r5,r5,r12
umaal r4,r9,r8,lr
and r9,r1,r2
bic r8,r3,r1
umaal r4,r9,r8,lr
eor r9,r1,r1,ror #5
eor r9,r9,r1,ror #19
add r4,r4,r9,ror #6
add r0,r0,r4
eor r9,r5,r5,ror #11
eor r9,r9,r5,ror #20
add r4,r4,r9,ror #2
eor r8,r5,r6
and r10,r10,r8
eor r10,r10,r6
add r4,r4,r10
ldr.w r9,.Lsha256_blockb52
ldr r10,[sp,#208]
ldr.w r11,.Lsha256_blockb53
ldr r12,[sp,#212]
umaal r3,r9,r10,lr
and r9,r0,r1
bic r10,r2,r0
umaal r3,r9,r10,lr
eor r9,r0,r0,ror #5
eor r9,r9,r0,ror #19
add r3,r3,r9,ror #6
add r7,r7,r3
eor r9,r4,r4,ror #11
eor r9,r9,r4,ror #20
add r3,r3,r9,ror #2
eor r10,r4,r5
and r8,r8,r10
eor r8,r8,r5
add r3,r3,r8
umaal r2,r11,r12,lr
and r11,r7,r0
bic r12,r1,r7
umaal r2,r11,r12,lr
eor r11,r7,r7,ror #5
eor r11,r11,r7,ror #19
add r2,r2,r11,ror #6
add r6,r6,r2
eor r11,r3,r3,ror #11
eor r11,r11,r3,ror #20
add r2,r2,r11,ror #2
eor r12,r3,r4
and r10,r10,r12
eor r10,r10,r4
add r2,r2,r10
ldr.w r11,.Lsha256_blockb54
ldr r10,[sp,#216]
ldr.w r9,.Lsha256_blockb55
ldr r8,[sp,#220]
umaal r1,r11,r10,lr
and r11,r6,r7
bic r10,r0,r6
umaal r1,r11,r10,lr
eor r11,r6,r6,ror #5
eor r11,r11,r6,ror #19
add r1,r1,r11,ror #6
add r5,r5,r1
eor r11,r2,r2,ror #11
eor r11,r11,r2,ror #20
add r1,r1,r11,ror #2
eor r10,r2,r3
and r12,r12,r10
eor r12,r12,r3
add r1,r1,r12
umaal r0,r9,r8,lr
and r9,r5,r6
bic r8,r7,r5
umaal r0,r9,r8,lr
eor r9,r5,r5,ror #5
eor r9,r9,r5,ror #19
add r0,r0,r9,ror #6
add r4,r4,r0
eor r9,r1,r1,ror #11
eor r9,r9,r1,ror #20
add r0,r0,r9,ror #2
eor r8,r1,r2
and r10,r10,r8
eor r10,r10,r2
add r0,r0,r10
ldr.w r9,.Lsha256_blockb56
ldr r10,[sp,#224]
ldr.w r11,.Lsha256_blockb57
ldr r12,[sp,#228]
umaal r7,r9,r10,lr
and r9,r4,r5
bic r10,r6,r4
umaal r7,r9,r10,lr
eor r9,r4,r4,ror #5
eor r9,r9,r4,ror #19
add r7,r7,r9,ror #6
add r3,r3,r7
eor r9,r0,r0,ror #11
eor r9,r9,r0,ror #20
add r7,r7,r9,ror #2
eor r10,r0,r1
and r8,r8,r10
eor r8,r8,r1
add r7,r7,r8
umaal r6,r11,r12,lr
and r11,r3,r4
bic r12,r5,r3
umaal r6,r11,r12,lr
eor r11,r3,r3,ror #5
eor r11,r11,r3,ror #19
add r6,r6,r11,ror #6
add r2,r2,r6
eor r11,r7,r7,ror #11
eor r11,r11,r7,ror #20
add r6,r6,r11,ror #2
eor r12,r7,r0
and r10,r10,r12
eor r10,r10,r0
add r6,r6,r10
ldr.w r11,.Lsha256_blockb58
ldr r10,[sp,#232]
ldr.w r9,.Lsha256_blockb59
ldr r8,[sp,#236]
umaal r5,r11,r10,lr
and r11,r2,r3
bic r10,r4,r2
umaal r5,r11,r10,lr
eor r11,r2,r2,ror #5
eor r11,r11,r2,ror #19
add r5,r5,r11,ror #6
add r1,r1,r5
eor r11,r6,r6,ror #11
eor r11,r11,r6,ror #20
add r5,r5,r11,ror #2
eor r10,r6,r7
and r12,r12,r10
eor r12,r12,r7
add r5,r5,r12
umaal r4,r9,r8,lr
and r9,r1,r2
bic r8,r3,r1
umaal r4,r9,r8,lr
eor r9,r1,r1,ror #5
eor r9,r9,r1,ror #19
add r4,r4,r9,ror #6
add r0,r0,r4
eor r9,r5,r5,ror #11
eor r9,r9,r5,ror #20
add r4,r4,r9,ror #2
eor r8,r5,r6
and r10,r10,r8
eor r10,r10,r6
add r4,r4,r10
ldr.w r9,.Lsha256_blockb60
ldr r10,[sp,#240]
ldr.w r11,.Lsha256_blockb61
ldr r12,[sp,#244]
umaal r3,r9,r10,lr
and r9,r0,r1
bic r10,r2,r0
umaal r3,r9,r10,lr
eor r9,r0,r0,ror #5
eor r9,r9,r0,ror #19
add r3,r3,r9,ror #6
add r7,r7,r3
eor r9,r4,r4,ror #11
eor r9,r9,r4,ror #20
add r3,r3,r9,ror #2
eor r10,r4,r5
and r8,r8,r10
eor r8,r8,r5
add r3,r3,r8
umaal r2,r11,r12,lr
and r11,r7,r0
bic r12,r1,r7
umaal r2,r11,r12,lr
eor r11,r7,r7,ror #5
eor r11,r11,r7,ror #19
add r2,r2,r11,ror #6
add r6,r6,r2
eor r11,r3,r3,ror #11
eor r11,r11,r3,ror #20
add r2,r2,r11,ror #2
eor r12,r3,r4
and r10,r10,r12
eor r10,r10,r4
add r2,r2,r10
ldr.w r11,.Lsha256_blockb62
ldr r10,[sp,#248]
ldr.w r9,.Lsha256_blockb63
ldr r8,[sp,#252]
umaal r1,r11,r10,lr
and r11,r6,r7
bic r10,r0,r6
umaal r1,r11,r10,lr
eor r11,r6,r6,ror #5
eor r11,r11,r6,ror #19
add r1,r1,r11,ror #6
add r5,r5,r1
eor r11,r2,r2,ror #11
eor r11,r11,r2,ror #20
add r1,r1,r11,ror #2
eor r10,r2,r3
and r12,r12,r10
eor r12,r12,r3
add r1,r1,r12
umaal r0,r9,r8,lr
and r9,r5,r6
bic r8,r7,r5
umaal r0,r9,r8,lr
eor r9,r5,r5,ror #5
eor r9,r9,r5,ror #19
add r0,r0,r9,ror #6
add r4,r4,r0
eor r9,r1,r1,ror #11
eor r9,r9,r1,ror #20
add r0,r0,r9,ror #2
eor r8,r1,r2
and r10,r10,r8
eor r10,r10,r2
add r0,r0,r10
ldr r8,[sp,#260]
ldr lr,[sp,#256]
add sp,#264
ldr r9,[r8,#0]
ldr r10,[r8,#4]
ldr r11,[r8,#8]
ldr r12,[r8,#12]
add r0,r0,r9
add r1,r1,r10
add r2,r2,r11
add r3,r3,r12
ldr r9,[r8,#16]
ldr r10,[r8,#20]
ldr r11,[r8,#24]
ldr r12,[r8,#28]
add r4,r4,r9
add r5,r5,r10
add r6,r6,r11
add r7,r7,r12
stm lr,{r0-r7}
pop {r4-r11,pc}
.align 2
.Lsha256_blockb24: .word 0x983e5152
.Lsha256_blockb25: .word 0xa831c66d
.Lsha256_blockb26: .word 0xb00327c8
.Lsha256_blockb27: .word 0xbf597fc7
.Lsha256_blockb28: .word 0xc6e00bf3
.Lsha256_blockb29: .word 0xd5a79147
.Lsha256_blockb30: .word 0x6ca6351
.Lsha256_blockb31: .word 0x14292967
.Lsha256_blockb32: .word 0x27b70a85
.Lsha256_blockb33: .word 0x2e1b2138
.Lsha256_blockb34: .word 0x4d2c6dfc
.Lsha256_blockb35: .word 0x53380d13
.Lsha256_blockb36: .word 0x650a7354
.Lsha256_blockb37: .word 0x766a0abb
.Lsha256_blockb38: .word 0x81c2c92e
.Lsha256_blockb39: .word 0x92722c85
.Lsha256_blockb40: .word 0xa2bfe8a1
.Lsha256_blockb41: .word 0xa81a664b
.Lsha256_blockb42: .word 0xc24b8b70
.Lsha256_blockb43: .word 0xc76c51a3
.Lsha256_blockb44: .word 0xd192e819
.Lsha256_blockb45: .word 0xd6990624
.Lsha256_blockb46: .word 0xf40e3585
.Lsha256_blockb47: .word 0x106aa070
.Lsha256_blockb48: .word 0x19a4c116
.Lsha256_blockb49: .word 0x1e376c08
.Lsha256_blockb50: .word 0x2748774c
.Lsha256_blockb51: .word 0x34b0bcb5
.Lsha256_blockb52: .word 0x391c0cb3
.Lsha256_blockb53: .word 0x4ed8aa4a
.Lsha256_blockb54: .word 0x5b9cca4f
.Lsha256_blockb55: .word 0x682e6ff3
.Lsha256_blockb56: .word 0x748f82ee
.Lsha256_blockb57: .word 0x78a5636f
.Lsha256_blockb58: .word 0x84c87814
.Lsha256_blockb59: .word 0x8cc70208
.Lsha256_blockb60: .word 0x90befffa
.Lsha256_blockb61: .word 0xa4506ceb
.Lsha256_blockb62: .word 0xbef9a3f7
.Lsha256_blockb63: .word 0xc67178f2
.size sha256_block,.-sha256_block
.section .text.sha256_chain16,"ax"
.align 2
.Lsha256_chain16a0: .word 0x330
.Lsha256_chain16a1: .word 0x60cc0060
.Lsha256_chain16a2: .word 0x923f82a4
.Lsha256_chain16a3: .word 0xab1c5ed5
.Lsha256_chain16a4: .word 0xd807aa98
.Lsha256_chain16a5: .word 0x12835b01
.Lsha256_chain16a6: .word 0x243185be
.Lsha256_chain16a7: .word 0x550c7dc3
.Lsha256_chain16a8: .word 0x72be5d74
.Lsha256_chain16a9: .word 0x80deb1fe
.Lsha256_chain16a10: .word 0x9bdc06a7
.Lsha256_chain16a11: .word 0xc19bf4a4
.Lsha256_chain16a12: .word 0xe49b69c1
.Lsha256_chain16a13: .word 0xefbe4786
.Lsha256_chain16a14: .word 0xfc19dc6
.Lsha256_chain16a15: .word 0x240ca1cc
.Lsha256_chain16a16: .word 0x2de92c6f
.Lsha256_chain16a17: .word 0x4a7484aa
.Lsha256_chain16a18: .word 0x5cb0a9dc
.Lsha256_chain16a19: .word 0x76f988da
.Lsha256_chain16a20: .word 0x983e5152
.Lsha256_chain16a21: .word 0xa831c66d
.Lsha256_chain16a22: .word 0xb00327c8
.Lsha256_chain16a23: .word 0xbf597fc7
.Lsha256_chain16a24: .word 0xc6e00bf3
.Lsha256_chain16a25: .word 0xd5a79147
.Lsha256_chain16a26: .word 0x6ca6351
.Lsha256_chain16a27: .word 0x14292967
.Lsha256_chain16a28: .word 0x27b70a85
.Lsha256_chain16a29: .word 0x2e1b2138
.global sha256_chain16
.type sha256_chain16,%function
.thumb_func
sha256_chain16:
push {r0-r11,lr}
sub sp,#256
mov lr,#1
mov r11,r1
mov r10,r2
mov r12,r0
ldr r0,[r11,#64]
ldr r1,[r11,#68]
ldr r2,[r11,#88]
ldr r3,[r11,#92]
str r0,[sp,#68]
str r1,[sp,#76]
str r2,[sp,#0]
str r3,[sp,#4]
ldm r12,{r0-r3}
1:
pkhtb r10,r10,r0,asr #16
lsl r0,r0,#16
orr r0,r0,r1,lsr #16
lsl r1,r1,#16
orr r1,r1,r2,lsr #16
lsl r2,r2,#16
orr r2,r2,r3,lsr #16
lsl r3,r3,#16
orr r3,r3,#0x8000
str r10,[sp,#20]
str r0,[sp,#24]
str r1,[sp,#28]
str r2,[sp,#32]
str r3,[sp,#36]
ldr r2,[r11,#72]
ldr r9,[r11,#76]
ldr r8,[r11,#80]
ldr r7,[r11,#84]
ldr.w r6,.Lsha256_chain16a0
add r2,r2,r3
ror r12,r2,#17
eor r12,r12,r2,ror #19
eor r12,r12,r2,lsr #10
add r9,r9,r12
ror r12,r10,#7
eor r12,r12,r10,ror #18
eor r12,r12,r10,lsr #3
add r8,r8,r12
ror r12,r9,#17
eor r12,r12,r9,ror #19
eor r12,r12,r9,lsr #10
add r8,r8,r12
ror r12,r0,#7
eor r12,r12,r0,ror #18
eor r12,r12,r0,lsr #3
umaal r10,r12,r7,lr
ror r12,r1,#7
eor r12,r12,r1,ror #18
eor r12,r12,r1,lsr #3
umaal r0,r12,r6,lr
ror r12,r8,#17
eor r12,r12,r8,ror #19
eor r12,r12,r8,lsr #10
add r0,r0,r12
str r2,[sp,#64]
str r9,[sp,#72]
str r8,[sp,#80]
str r10,[sp,#84]
str r0,[sp,#88]
ldr r6,[sp,#32]
ldr r7,[sp,#68]
ldr r11,[sp,#76]
ror r12,r6,#7
eor r12,r12,r6,ror #18
eor r12,r12,r6,lsr #3
umaal r1,r12,r2,lr
ror r12,r10,#17
eor r12,r12,r10,ror #19
eor r12,r12,r10,lsr #10
add r1,r1,r12
ror r12,r3,#7
eor r12,r12,r3,ror #18
eor r12,r12,r3,lsr #3
umaal r6,r12,r7,lr
ror r12,r0,#17
eor r12,r12,r0,ror #19
eor r12,r12,r0,lsr #10
add r6,r6,r12
ror r12,r1,#17
eor r12,r12,r1,ror #19
eor r12,r12,r1,lsr #10
umaal r3,r12,r9,lr
ror r12,r6,#17
eor r12,r12,r6,ror #19
eor r12,r12,r6,lsr #10
add r11,r11,r12
ror r7,r3,#17
eor r7,r7,r3,ror #19
eor r7,r7,r3,lsr #10
add r7,r7,r8
ror r5,r11,#17
eor r5,r5,r11,ror #19
eor r5,r5,r11,lsr #10
add r5,r5,r10
ror r4,r7,#17
eor r4,r4,r7,ror #19
eor r4,r4,r7,lsr #10
add r4,r4,r0
str r1,[sp,#92]
str r6,[sp,#96]
str r3,[sp,#100]
str r11,[sp,#104]
str r7,[sp,#108]
str r5,[sp,#112]
str r4,[sp,#116]
ldr.w r0,.Lsha256_chain16a1
ldr.w r10,.Lsha256_chain16a0
ldr r8,[sp,#0]
ror r12,r5,#17
eor r12,r12,r5,ror #19
eor r12,r12,r5,lsr #10
umaal r0,r12,r1,lr
ror r12,r2,#7
eor r12,r12,r2,ror #18
eor r12,r12,r2,lsr #3
umaal r10,r12,r6,lr
ror r12,r4,#17
eor r12,r12,r4,ror #19
eor r12,r12,r4,lsr #10
add r10,r10,r12
ror r12,r0,#17
eor r12,r12,r0,ror #19
eor r12,r12,r0,lsr #10
umaal r2,r12,r8,lr
add r2,r2,r3
str r0,[sp,#120]
str r10,[sp,#124]
str r2,[sp,#128]
ldr r3,[sp,#68]
ldr r8,[sp,#4]
ror r12,r9,#7
eor r12,r12,r9,ror #18
eor r12,r12,r9,lsr #3
umaal r3,r12,r11,lr
ror r12,r10,#17
eor r12,r12,r10,ror #19
eor r12,r12,r10,lsr #10
add r3,r3,r12
ror r12,r2,#17
eor r12,r12,r2,ror #19
eor r12,r12,r2,lsr #10
umaal r9,r12,r8,lr
add r9,r9,r7
str r3,[sp,#132]
str r9,[sp,#136]
ldr r7,[sp,#80]
ldr r11,[sp,#76]
ldr r6,[sp,#84]
ldr r8,[sp,#88]
ror r12,r7,#7
eor r12,r12,r7,ror #18
eor r12,r12,r7,lsr #3
umaal r11,r12,r5,lr
ror r12,r3,#17
eor r12,r12,r3,ror #19
eor r12,r12,r3,lsr #10
add r11,r11,r12
ror r12,r6,#7
eor r12,r12,r6,ror #18
eor r12,r12,r6,lsr #3
umaal r7,r12,r4,lr
ror r12,r9,#17
eor r12,r12,r9,ror #19
eor r12,r12,r9,lsr #10
add r7,r7,r12
ror r12,r8,#7
eor r12,r12,r8,ror #18
eor r12,r12,r8,lsr #3
umaal r6,r12,r0,lr
ror r12,r11,#17
eor r12,r12,r11,ror #19
eor r12,r12,r11,lsr #10
add r6,r6,r12
ror r12,r1,#7
eor r12,r12,r1,ror #18
eor r12,r12,r1,lsr #3
umaal r8,r12,r10,lr
ror r12,r7,#17
eor r12,r12,r7,ror #19
eor r12,r12,r7,lsr #10
add r8,r8,r12
str r11,[sp,#140]
str r7,[sp,#144]
str r6,[sp,#148]
str r8,[sp,#152]
ldr r10,[sp,#96]
ldr r0,[sp,#100]
ldr r4,[sp,#104]
ldr r5,[sp,#108]
ror r12,r10,#7
eor r12,r12,r10,ror #18
eor r12,r12,r10,lsr #3
umaal r1,r12,r2,lr
ror r12,r6,#17
eor r12,r12,r6,ror #19
eor r12,r12,r6,lsr #10
add r1,r1,r12
ror r12,r0,#7
eor r12,r12,r0,ror #18
eor r12,r12,r0,lsr #3
umaal r10,r12,r3,lr
ror r12,r8,#17
eor r12,r12,r8,ror #19
eor r12,r12,r8,lsr #10
add r10,r10,r12
ror r12,r4,#7
eor r12,r12,r4,ror #18
eor r12,r12,r4,lsr #3
umaal r0,r12,r9,lr
ror r12,r1,#17
eor r12,r12,r1,ror #19
eor r12,r12,r1,lsr #10
add r0,r0,r12
ror r12,r5,#7
eor r12,r12,r5,ror #18
eor r12,r12,r5,lsr #3
umaal r4,r12,r11,lr
ror r12,r10,#17
eor r12,r12,r10,ror #19
eor r12,r12,r10,lsr #10
add r4,r4,r12
str r1,[sp,#156]
str r10,[sp,#160]
str r0,[sp,#164]
str r4,[sp,#168]
ldr r11,[sp,#112]
ldr r9,[sp,#116]
ldr r3,[sp,#120]
ror r12,r11,#7
eor r12,r12,r11,ror #18
eor r12,r12,r11,lsr #3
umaal r5,r12,r7,lr
ror r12,r0,#17
eor r12,r12,r0,ror #19
eor r12,r12,r0,lsr #10
add r5,r5,r12
ror r12,r9,#7
eor r12,r12,r9,ror #18
eor r12,r12,r9,lsr #3
umaal r11,r12,r6,lr
ror r12,r4,#17
eor r12,r12,r4,ror #19
eor r12,r12,r4,lsr #10
add r11,r11,r12
ror r12,r3,#7
eor r12,r12,r3,ror #18
eor r12,r12,r3,lsr #3
umaal r9,r12,r8,lr
ror r12,r5,#17
eor r12,r12,r5,ror #19
eor r12,r12,r5,lsr #10
add r9,r9,r12
str r5,[sp,#172]
str r11,[sp,#176]
str r9,[sp,#180]
ldr r8,[sp,#124]
ror r12,r8,#7
eor r12,r12,r8,ror #18
eor r12,r12,r8,lsr #3
umaal r3,r12,r1,lr
ror r12,r11,#17
eor r12,r12,r11,ror #19
eor r12,r12,r11,lsr #10
add r3,r3,r12
ror r12,r2,#7
eor r12,r12,r2,ror #18
eor r12,r12,r2,lsr #3
umaal r8,r12,r10,lr
ror r12,r9,#17
eor r12,r12,r9,ror #19
eor r12,r12,r9,lsr #10
add r8,r8,r12
str r3,[sp,#184]
str r8,[sp,#188]
ldr r10,[sp,#132]
ldr r1,[sp,#136]
ldr r6,[sp,#140]
ror r12,r10,#7
eor r12,r12,r10,ror #18
eor r12,r12,r10,lsr #3
umaal r2,r12,r0,lr
ror r12,r3,#17
eor r12,r12,r3,ror #19
eor r12,r12,r3,lsr #10
add r2,r2,r12
ror r12,r1,#7
eor r12,r12,r1,ror #18
eor r12,r12,r1,lsr #3
umaal r10,r12,r4,lr
ror r12,r8,#17
eor r12,r12,r8,ror #19
eor r12,r12,r8,lsr #10
add r10,r10,r12
ror r12,r6,#7
eor r12,r12,r6,ror #18
eor r12,r12,r6,lsr #3
umaal r1,r12,r5,lr
ror r12,r2,#17
eor r12,r12,r2,ror #19
eor r12,r12,r2,lsr #10
add r1,r1,r12
ror r12,r7,#7
eor r12,r12,r7,ror #18
eor r12,r12,r7,lsr #3
umaal r6,r12,r11,lr
ror r12,r10,#17
eor r12,r12,r10,ror #19
eor r12,r12,r10,lsr #10
add r6,r6,r12
str r2,[sp,#192]
str r10,[sp,#196]
str r1,[sp,#200]
str r6,[sp,#204]
ldr r11,[sp,#148]
ldr r5,[sp,#152]
ror r12,r11,#7
eor r12,r12,r11,ror #18
eor r12,r12,r11,lsr #3
umaal r7,r12,r9,lr
ror r12,r1,#17
eor r12,r12,r1,ror #19
eor r12,r12,r1,lsr #10
add r7,r7,r12
ror r12,r5,#7
eor r12,r12,r5,ror #18
eor r12,r12,r5,lsr #3
umaal r11,r12,r3,lr
ror r12,r6,#17
eor r12,r12,r6,ror #19
eor r12,r12,r6,lsr #10
add r11,r11,r12
str r7,[sp,#208]
str r11,[sp,#212]
ldr r3,[sp,#156]
ldr r9,[sp,#160]
ror r12,r3,#7
eor r12,r12,r3,ror #18
eor r12,r12,r3,lsr #3
umaal r5,r12,r8,lr
ror r12,r7,#17
eor r12,r12,r7,ror #19
eor r12,r12,r7,lsr #10
add r5,r5,r12
ror r12,r9,#7
eor r12,r12,r9,ror #18
eor r12,r12,r9,lsr #3
umaal r3,r12,r2,lr
ror r12,r11,#17
eor r12,r12,r11,ror #19
eor r12,r12,r11,lsr #10
add r3,r3,r12
ror r12,r0,#7
eor r12,r12,r0,ror #18
eor r12,r12,r0,lsr #3
umaal r9,r12,r10,lr
ror r12,r5,#17
eor r12,r12,r5,ror #19
eor r12,r12,r5,lsr #10
add r9,r9,r12
ror r12,r4,#7
eor r12,r12,r4,ror #18
eor r12,r12,r4,lsr #3
umaal r0,r12,r1,lr
ror r12,r3,#17
eor r12,r12,r3,ror #19
eor r12,r12,r3,lsr #10
add r0,r0,r12
str r5,[sp,#216]
str r3,[sp,#220]
str r9,[sp,#224]
str r0,[sp,#228]
ldr r1,[sp,#172]
ldr r10,[sp,#176]
ror r12,r1,#7
eor r12,r12,r1,ror #18
eor r12,r12,r1,lsr #3
umaal r4,r12,r6,lr
ror r12,r9,#17
eor r12,r12,r9,ror #19
eor r12,r12,r9,lsr #10
add r4,r4,r12
ror r12,r10,#7
eor r12,r12,r10,ror #18
eor r12,r12,r10,lsr #3
umaal r1,r12,r7,lr
ror r12,r0,#17
eor r12,r12,r0,ror #19
eor r12,r12,r0,lsr #10
add r1,r1,r12
str r4,[sp,#232]
str r1,[sp,#236]
ldr r0,[sp,#180]
ldr r7,[sp,#184]
ror r12,r0,#7
eor r12,r12,r0,ror #18
eor r12,r12,r0,lsr #3
umaal r10,r12,r11,lr
ror r12,r4,#17
eor r12,r12,r4,ror #19
eor r12,r12,r4,lsr #10
add r10,r10,r12
ror r12,r7,#7
eor r12,r12,r7,ror #18
eor r12,r12,r7,lsr #3
umaal r0,r12,r5,lr
ror r12,r1,#17
eor r12,r12,r1,ror #19
eor r12,r12,r1,lsr #10
add r0,r0,r12
ror r12,r8,#7
eor r12,r12,r8,ror #18
eor r12,r12,r8,lsr #3
umaal r7,r12,r3,lr
ror r12,r10,#17
eor r12,r12,r10,ror #19
eor r12,r12,r10,lsr #10
add r7,r7,r12
ror r12,r2,#7
eor r12,r12,r2,ror #18
eor r12,r12,r2,lsr #3
umaal r8,r12,r9,lr
ror r12,r0,#17
eor r12,r12,r0,ror #19
eor r12,r12,r0,lsr #10
add r8,r8,r12
ldr r12,[sp,#260]
str r10,[sp,#240]
str r0,[sp,#244]
str r7,[sp,#248]
str r8,[sp,#252]
ldr r9,[sp,#20]
ldm r12,{r0-r7}
add r0,r0,r9
add r4,r4,r9
eor r8,r1,r2
ldr.w r9,.Lsha256_chain16a2
ldr r10,[sp,#24]
ldr.w r11,.Lsha256_chain16a3
ldr r12,[sp,#28]
umaal r7,r9,r10,lr
and r9,r4,r5
bic r10,r6,r4
umaal r7,r9,r10,lr
eor r9,r4,r4,ror #5
eor r9,r9,r4,ror #19
add r7,r7,r9,ror #6
add r3,r3,r7
eor r9,r0,r0,ror #11
eor r9,r9,r0,ror #20
add r7,r7,r9,ror #2
eor r10,r0,r1
and r8,r8,r10
eor r8,r8,r1
add r7,r7,r8
umaal r6,r11,r12,lr
and r11,r3,r4
bic r12,r5,r3
umaal r6,r11,r12,lr
eor r11,r3,r3,ror #5
eor r11,r11,r3,ror #19
add r6,r6,r11,ror #6
add r2,r2,r6
eor r11,r7,r7,ror #11
eor r11,r11,r7,ror #20
add r6,r6,r11,ror #2
eor r12,r7,r0
and r10,r10,r12
eor r10,r10,r0
add r6,r6,r10
ldr.w r11,.Lsha256_chain16a4
ldr r10,[sp,#32]
ldr.w r9,.Lsha256_chain16a5
ldr r8,[sp,#36]
umaal r5,r11,r10,lr
and r11,r2,r3
bic r10,r4,r2
umaal r5,r11,r10,lr
eor r11,r2,r2,ror #5
eor r11,r11,r2,ror #19
add r5,r5,r11,ror #6
add r1,r1,r5
eor r11,r6,r6,ror #11
eor r11,r11,r6,ror #20
add r5,r5,r11,ror #2
eor r10,r6,r7
and r12,r12,r10
eor r12,r12,r7
add r5,r5,r12
umaal r4,r9,r8,lr
and r9,r1,r2
bic r8,r3,r1
umaal r4,r9,r8,lr
eor r9,r1,r1,ror #5
eor r9,r9,r1,ror #19
add r4,r4,r9,ror #6
add r0,r0,r4
eor r9,r5,r5,ror #11
eor r9,r9,r5,ror #20
add r4,r4,r9,ror #2
eor r8,r5,r6
and r10,r10,r8
eor r10,r10,r6
add r4,r4,r10
ldr.w r9,.Lsha256_chain16a6
ldr.w r11,.Lsha256_chain16a7
add r3,r3,r9
and r9,r0,r1
bic r10,r2,r0
umaal r3,r9,r10,lr
eor r9,r0,r0,ror #5
eor r9,r9,r0,ror #19
add r3,r3,r9,ror #6
add r7,r7,r3
eor r9,r4,r4,ror #11
eor r9,r9,r4,ror #20
add r3,r3,r9,ror #2
eor r10,r4,r5
and r8,r8,r10
eor r8,r8,r5
add r3,r3,r8
add r2,r2,r11
and r11,r7,r0
bic r12,r1,r7
umaal r2,r11,r12,lr
eor r11,r7,r7,ror #5
eor r11,r11,r7,ror #19
add r2,r2,r11,ror #6
add r6,r6,r2
eor r11,r3,r3,ror #11
eor r11,r11,r3,ror #20
add r2,r2,r11,ror #2
eor r12,r3,r4
and r10,r10,r12
eor r10,r10,r4
add r2,r2,r10
ldr.w r11,.Lsha256_chain16a8
ldr.w r9,.Lsha256_chain16a9
add r1,r1,r11
and r11,r6,r7
bic r10,r0,r6
umaal r1,r11,r10,lr
eor r11,r6,r6,ror #5
eor r11,r11,r6,ror #19
add r1,r1,r11,ror #6
add r5,r5,r1
eor r11,r2,r2,ror #11
eor r11,r11,r2,ror #20
add r1,r1,r11,ror #2
eor r10,r2,r3
and r12,r12,r10
eor r12,r12,r3
add r1,r1,r12
add r0,r0,r9
and r9,r5,r6
bic r8,r7,r5
umaal r0,r9,r8,lr
eor r9,r5,r5,ror #5
eor r9,r9,r5,ror #19
add r0,r0,r9,ror #6
add r4,r4,r0
eor r9,r1,r1,ror #11
eor r9,r9,r1,ror #20
add r0,r0,r9,ror #2
eor r8,r1,r2
and r10,r10,r8
eor r10,r10,r2
add r0,r0,r10
ldr.w r9,.Lsha256_chain16a10
ldr.w r11,.Lsha256_chain16a11
add r7,r7,r9
and r9,r4,r5
bic r10,r6,r4
umaal r7,r9,r10,lr
eor r9,r4,r4,ror #5
eor r9,r9,r4,ror #19
add r7,r7,r9,ror #6
add r3,r3,r7
eor r9,r0,r0,ror #11
eor r9,r9,r0,ror #20
add r7,r7,r9,ror #2
eor r10,r0,r1
and r8,r8,r10
eor r8,r8,r1
add r7,r7,r8
add r6,r6,r11
and r11,r3,r4
bic r12,r5,r3
umaal r6,r11,r12,lr
eor r11,r3,r3,ror #5
eor r11,r11,r3,ror #19
add r6,r6,r11,ror #6
add r2,r2,r6
eor r11,r7,r7,ror #11
eor r11,r11,r7,ror #20
add r6,r6,r11,ror #2
eor r12,r7,r0
and r10,r10,r12
eor r10,r10,r0
add r6,r6,r10
ldr.w r11,.Lsha256_chain16a12
ldr r10,[sp,#64]
ldr.w r9,.Lsha256_chain16a13
ldr r8,[sp,#68]
umaal r5,r11,r10,lr
and r11,r2,r3
bic r10,r4,r2
umaal r5,r11,r10,lr
eor r11,r2,r2,ror #5
eor r11,r11,r2,ror #19
add r5,r5,r11,ror #6
add r1,r1,r5
eor r11,r6,r6,ror #11
eor r11,r11,r6,ror #20
add r5,r5,r11,ror #2
eor r10,r6,r7
and r12,r12,r10
eor r12,r12,r7
add r5,r5,r12
umaal r4,r9,r8,lr
and r9,r1,r2
bic r8,r3,r1
umaal r4,r9,r8,lr
eor r9,r1,r1,ror #5
eor r9,r9,r1,ror #19
add r4,r4,r9,ror #6
add r0,r0,r4
eor r9,r5,r5,ror #11
eor r9,r9,r5,ror #20
add r4,r4,r9,ror #2
eor r8,r5,r6
and r10,r10,r8
eor r10,r10,r6
add r4,r4,r10
ldr.w r9,.Lsha256_chain16a14
ldr r10,[sp,#72]
ldr.w r11,.Lsha256_chain16a15
ldr r12,[sp,#76]
umaal r3,r9,r10,lr
and r9,r0,r1
bic r10,r2,r0
umaal r3,r9,r10,lr
eor r9,r0,r0,ror #5
eor r9,r9,r0,ror #19
add r3,r3,r9,ror #6
add r7,r7,r3
eor r9,r4,r4,ror #11
eor r9,r9,r4,ror #20
add r3,r3,r9,ror #2
eor r10,r4,r5
and r8,r8,r10
eor r8,r8,r5
add r3,r3,r8
umaal r2,r11,r12,lr
and r11,r7,r0
bic r12,r1,r7
umaal r2,r11,r12,lr
eor r11,r7,r7,ror #5
eor r11,r11,r7,ror #19
add r2,r2,r11,ror #6
add r6,r6,r2
eor r11,r3,r3,ror #11
eor r11,r11,r3,ror #20
add r2,r2,r11,ror #2
eor r12,r3,r4
and r10,r10,r12
eor r10,r10,r4
add r2,r2,r10
ldr.w r11,.Lsha256_chain16a16
ldr r10,[sp,#80]
ldr.w r9,.Lsha256_chain16a17
ldr r8,[sp,#84]
umaal r1,r11,r10,lr
and r11,r6,r7
bic r10,r0,r6
umaal r1,r11,r10,lr
eor r11,r6,r6,ror #5
eor r11,r11,r6,ror #19
add r1,r1,r11,ror #6
add r5,r5,r1
eor r11,r2,r2,ror #11
eor r11,r11,r2,ror #20
add r1,r1,r11,ror #2
eor r10,r2,r3
and r12,r12,r10
eor r12,r12,r3
add r1,r1,r12
umaal r0,r9,r8,lr
and r9,r5,r6
bic r8,r7,r5
umaal r0,r9,r8,lr
eor r9,r5,r5,ror #5
eor r9,r9,r5,ror #19
add r0,r0,r9,ror #6
add r4,r4,r0
eor r9,r1,r1,ror #11
eor r9,r9,r1,ror #20
add r0,r0,r9,ror #2
eor r8,r1,r2
and r10,r10,r8
eor r10,r10,r2
add r0,r0,r10
ldr.w r9,.Lsha256_chain16a18
ldr r10,[sp,#88]
ldr.w r11,.Lsha256_chain16a19
ldr r12,[sp,#92]
umaal r7,r9,r10,lr
and r9,r4,r5
bic r10,r6,r4
umaal r7,r9,r10,lr
eor r9,r4,r4,ror #5
eor r9,r9,r4,ror #19
add r7,r7,r9,ror #6
add r3,r3,r7
eor r9,r0,r0,ror #11
eor r9,r9,r0,ror #20
add r7,r7,r9,ror #2
eor r10,r0,r1
and r8,r8,r10
eor r8,r8,r1
add r7,r7,r8
umaal r6,r11,r12,lr
and r11,r3,r4
bic r12,r5,r3
umaal r6,r11,r12,lr
eor r11,r3,r3,ror #5
eor r11,r11,r3,ror #19
add r6,r6,r11,ror #6
add r2,r2,r6
eor r11,r7,r7,ror #11
eor r11,r11,r7,ror #20
add r6,r6,r11,ror #2
eor r12,r7,r0
and r10,r10,r12
eor r10,r10,r0
add r6,r6,r10
ldr.w r11,.Lsha256_chain16a20
ldr r10,[sp,#96]
ldr.w r9,.Lsha256_chain16a21
ldr r8,[sp,#100]
umaal r5,r11,r10,lr
and r11,r2,r3
bic r10,r4,r2
umaal r5,r11,r10,lr
eor r11,r2,r2,ror #5
eor r11,r11,r2,ror #19
add r5,r5,r11,ror #6
add r1,r1,r5
eor r11,r6,r6,ror #11
eor r11,r11,r6,ror #20
add r5,r5,r11,ror #2
eor r10,r6,r7
and r12,r12,r10
eor r12,r12,r7
add r5,r5,r12
umaal r4,r9,r8,lr
and r9,r1,r2
bic r8,r3,r1
umaal r4,r9,r8,lr
eor r9,r1,r1,ror #5
eor r9,r9,r1,ror #19
add r4,r4,r9,ror #6
add r0,r0,r4
eor r9,r5,r5,ror #11
eor r9,r9,r5,ror #20
add r4,r4,r9,ror #2
eor r8,r5,r6
and r10,r10,r8
eor r10,r10,r6
add r4,r4,r10
ldr.w r9,.Lsha256_chain16a22
ldr r10,[sp,#104]
ldr.w r11,.Lsha256_chain16a23
ldr r12,[sp,#108]
umaal r3,r9,r10,lr
and r9,r0,r1
bic r10,r2,r0
umaal r3,r9,r10,lr
eor r9,r0,r0,ror #5
eor r9,r9,r0,ror #19
add r3,r3,r9,ror #6
add r7,r7,r3
eor r9,r4,r4,ror #11
eor r9,r9,r4,ror #20
add r3,r3,r9,ror #2
eor r10,r4,r5
and r8,r8,r10
eor r8,r8,r5
add r3,r3,r8
umaal r2,r11,r12,lr
and r11,r7,r0
bic r12,r1,r7
umaal r2,r11,r12,lr
eor r11,r7,r7,ror #5
eor r11,r11,r7,ror #19
add r2,r2,r11,ror #6
add r6,r6,r2
eor r11,r3,r3,ror #11
eor r11,r11,r3,ror #20
add r2,r2,r11,ror #2
eor r12,r3,r4
and r10,r10,r12
eor r10,r10,r4
add r2,r2,r10
ldr.w r11,.Lsha256_chain16a24
ldr r10,[sp,#112]
ldr.w r9,.Lsha256_chain16a25
ldr r8,[sp,#116]
umaal r1,r11,r10,lr
and r11,r6,r7
bic r10,r0,r6
umaal r1,r11,r10,lr
eor r11,r6,r6,ror #5
eor r11,r11,r6,ror #19
add r1,r1,r11,ror #6
add r5,r5,r1
eor r11,r2,r2,ror #11
eor r11,r11,r2,ror #20
add r1,r1,r11,ror #2
eor r10,r2,r3
and r12,r12,r10
eor r12,r12,r3
add r1,r1,r12
umaal r0,r9,r8,lr
and r9,r5,r6
bic r8,r7,r5
umaal r0,r9,r8,lr
eor r9,r5,r5,ror #5
eor r9,r9,r5,ror #19
add r0,r0,r9,ror #6
add r4,r4,r0
eor r9,r1,r1,ror #11
eor r9,r9,r1,ror #20
add r0,r0,r9,ror #2
eor r8,r1,r2
and r10,r10,r8
eor r10,r10,r2
add r0,r0,r10
ldr.w r9,.Lsha256_chain16a26
ldr r10,[sp,#120]
ldr.w r11,.Lsha256_chain16a27
ldr r12,[sp,#124]
umaal r7,r9,r10,lr
and r9,r4,r5
bic r10,r6,r4
umaal r7,r9,r10,lr
eor r9,r4,r4,ror #5
eor r9,r9,r4,ror #19
add r7,r7,r9,ror #6
add r3,r3,r7
eor r9,r0,r0,ror #11
eor r9,r9,r0,ror #20
add r7,r7,r9,ror #2
eor r10,r0,r1
and r8,r8,r10
eor r8,r8,r1
add r7,r7,r8
umaal r6,r11,r12,lr
and r11,r3,r4
bic r12,r5,r3
umaal r6,r11,r12,lr
eor r11,r3,r3,ror #5
eor r11,r11,r3,ror #19
add r6,r6,r11,ror #6
add r2,r2,r6
eor r11,r7,r7,ror #11
eor r11,r11,r7,ror #20
add r6,r6,r11,ror #2
eor r12,r7,r0
and r10,r10,r12
eor r10,r10,r0
add r6,r6,r10
ldr.w r11,.Lsha256_chain16a28
ldr r10,[sp,#128]
ldr.w r9,.Lsha256_chain16a29
ldr r8,[sp,#132]
umaal r5,r11,r10,lr
and r11,r2,r3
bic r10,r4,r2
umaal r5,r11,r10,lr
eor r11,r2,r2,ror #5
eor r11,r11,r2,ror #19
add r5,r5,r11,ror #6
add r1,r1,r5
eor r11,r6,r6,ror #11
eor r11,r11,r6,ror #20
add r5,r5,r11,ror #2
eor r10,r6,r7
and r12,r12,r10
eor r12,r12,r7
add r5,r5,r12
umaal r4,r9,r8,lr
and r9,r1,r2
bic r8,r3,r1
umaal r4,r9,r8,lr
eor r9,r1,r1,ror #5
eor r9,r9,r1,ror #19
add r4,r4,r9,ror #6
add r0,r0,r4
eor r9,r5,r5,ror #11
eor r9,r9,r5,ror #20
add r4,r4,r9,ror #2
eor r8,r5,r6
and r10,r10,r8
eor r10,r10,r6
add r4,r4,r10
ldr.w r9,.Lsha256_chain16b30
ldr r10,[sp,#136]
ldr.w r11,.Lsha256_chain16b31
ldr r12,[sp,#140]
umaal r3,r9,r10,lr
and r9,r0,r1
bic r10,r2,r0
umaal r3,r9,r10,lr
eor r9,r0,r0,ror #5
eor r9,r9,r0,ror #19
add r3,r3,r9,ror #6
add r7,r7,r3
eor r9,r4,r4,ror #11
eor r9,r9,r4,ror #20
add r3,r3,r9,ror #2
eor r10,r4,r5
and r8,r8,r10
eor r8,r8,r5
add r3,r3,r8
umaal r2,r11,r12,lr
and r11,r7,r0
bic r12,r1,r7
umaal r2,r11,r12,lr
eor r11,r7,r7,ror #5
eor r11,r11,r7,ror #19
add r2,r2,r11,ror #6
add r6,r6,r2
eor r11,r3,r3,ror #11
eor r11,r11,r3,ror #20
add r2,r2,r11,ror #2
eor r12,r3,r4
and r10,r10,r12
eor r10,r10,r4
add r2,r2,r10
ldr.w r11,.Lsha256_chain16b32
ldr r10,[sp,#144]
ldr.w r9,.Lsha256_chain16b33
ldr r8,[sp,#148]
umaal r1,r11,r10,lr
and r11,r6,r7
bic r10,r0,r6
umaal r1,r11,r10,lr
eor r11,r6,r6,ror #5
eor r11,r11,r6,ror #19
add r1,r1,r11,ror #6
add r5,r5,r1
eor r11,r2,r2,ror #11
eor r11,r11,r2,ror #20
add r1,r1,r11,ror #2
eor r10,r2,r3
and r12,r12,r10
eor r12,r12,r3
add r1,r1,r12
umaal r0,r9,r8,lr
and r9,r5,r6
bic r8,r7,r5
umaal r0,r9,r8,lr
eor r9,r5,r5,ror #5
eor r9,r9,r5,ror #19
add r0,r0,r9,ror #6
add r4,r4,r0
eor r9,r1,r1,ror #11
eor r9,r9,r1,ror #20
add r0,r0,r9,ror #2
eor r8,r1,r2
and r10,r10,r8
eor r10,r10,r2
add r0,r0,r10
ldr.w r9,.Lsha256_chain16b34
ldr r10,[sp,#152]
ldr.w r11,.Lsha256_chain16b35
ldr r12,[sp,#156]
umaal r7,r9,r10,lr
and r9,r4,r5
bic r10,r6,r4
umaal r7,r9,r10,lr
eor r9,r4,r4,ror #5
eor r9,r9,r4,ror #19
add r7,r7,r9,ror #6
add r3,r3,r7
eor r9,r0,r0,ror #11
eor r9,r9,r0,ror #20
add r7,r7,r9,ror #2
eor r10,r0,r1
and r8,r8,r10
eor r8,r8,r1
add r7,r7,r8
umaal r6,r11,r12,lr
and r11,r3,r4
bic r12,r5,r3
umaal r6,r11,r12,lr
eor r11,r3,r3,ror #5
eor r11,r11,r3,ror #19
add r6,r6,r11,ror #6
add r2,r2,r6
eor r11,r7,r7,ror #11
eor r11,r11,r7,ror #20
add r6,r6,r11,ror #2
eor r12,r7,r0
and r10,r10,r12
eor r10,r10,r0
add r6,r6,r10
ldr.w r11,.Lsha256_chain16b36
ldr r10,[sp,#160]
ldr.w r9,.Lsha256_chain16b37
ldr r8,[sp,#164]
umaal r5,r11,r10,lr
and r11,r2,r3
bic r10,r4,r2
umaal r5,r11,r10,lr
eor r11,r2,r2,ror #5
eor r11,r11,r2,ror #19
add r5,r5,r11,ror #6
add r1,r1,r5
eor r11,r6,r6,ror #11
eor r11,r11,r6,ror #20
add r5,r5,r11,ror #2
eor r10,r6,r7
and r12,r12,r10
eor r12,r12,r7
add r5,r5,r12
umaal r4,r9,r8,lr
and r9,r1,r2
bic r8,r3,r1
umaal r4,r9,r8,lr
eor r9,r1,r1,ror #5
eor r9,r9,r1,ror #19
add r4,r4,r9,ror #6
add r0,r0,r4
eor r9,r5,r5,ror #11
eor r9,r9,r5,ror #20
add r4,r4,r9,ror #2
eor r8,r5,r6
and r10,r10,r8
eor r10,r10,r6
add r4,r4,r10
ldr.w r9,.Lsha256_chain16b38
ldr r10,[sp,#168]
ldr.w r11,.Lsha256_chain16b39
ldr r12,[sp,#172]
umaal r3,r9,r10,lr
and r9,r0,r1
bic r10,r2,r0
umaal r3,r9,r10,lr
eor r9,r0,r0,ror #5
eor r9,r9,r0,ror #19
add r3,r3,r9,ror #6
add r7,r7,r3
eor r9,r4,r4,ror #11
eor r9,r9,r4,ror #20
add r3,r3,r9,ror #2
eor r10,r4,r5
and r8,r8,r10
eor r8,r8,r5
add r3,r3,r8
umaal r2,r11,r12,lr
and r11,r7,r0
bic r12,r1,r7
umaal r2,r11,r12,lr
eor r11,r7,r7,ror #5
eor r11,r11,r7,ror #19
add r2,r2,r11,ror #6
add r6,r6,r2
eor r11,r3,r3,ror #11
eor r11,r11,r3,ror #20
add r2,r2,r11,ror #2
eor r12,r3,r4
and r10,r10,r12
eor r10,r10,r4
add r2,r2,r10
ldr.w r11,.Lsha256_chain16b40
ldr r10,[sp,#176]
ldr.w r9,.Lsha256_chain16b41
ldr r8,[sp,#180]
umaal r1,r11,r10,lr
and r11,r6,r7
bic r10,r0,r6
umaal r1,r11,r10,lr
eor r11,r6,r6,ror #5
eor r11,r11,r6,ror #19
add r1,r1,r11,ror #6
add r5,r5,r1
eor r11,r2,r2,ror #11
eor r11,r11,r2,ror #20
add r1,r1,r11,ror #2
eor r10,r2,r3
and r12,r12,r10
eor r12,r12,r3
add r1,r1,r12
umaal r0,r9,r8,lr
and r9,r5,r6
bic r8,r7,r5
umaal r0,r9,r8,lr
eor r9,r5,r5,ror #5
eor r9,r9,r5,ror #19
add r0,r0,r9,ror #6
add r4,r4,r0
eor r9,r1,r1,ror #11
eor r9,r9,r1,ror #20
add r0,r0,r9,ror #2
eor r8,r1,r2
and r10,r10,r8
eor r10,r10,r2
add r0,r0,r10
ldr.w r9,.Lsha256_chain16b42
ldr r10,[sp,#184]
ldr.w r11,.Lsha256_chain16b43
ldr r12,[sp,#188]
umaal r7,r9,r10,lr
and r9,r4,r5
bic r10,r6,r4
umaal r7,r9,r10,lr
eor r9,r4,r4,ror #5
eor r9,r9,r4,ror #19
add r7,r7,r9,ror #6
add r3,r3,r7
eor r9,r0,r0,ror #11
eor r9,r9,r0,ror #20
add r7,r7,r9,ror #2
eor r10,r0,r1
and r8,r8,r10
eor r8,r8,r1
add r7,r7,r8
umaal r6,r11,r12,lr
and r11,r3,r4
bic r12,r5,r3
umaal r6,r11,r12,lr
eor r11,r3,r3,ror #5
eor r11,r11,r3,ror #19
add r6,r6,r11,ror #6
add r2,r2,r6
eor r11,r7,r7,ror #11
eor r11,r11,r7,ror #20
add r6,r6,r11,ror #2
eor r12,r7,r0
and r10,r10,r12
eor r10,r10,r0
add r6,r6,r10
ldr.w r11,.Lsha256_chain16b44
ldr r10,[sp,#192]
ldr.w r9,.Lsha256_chain16b45
ldr r8,[sp,#196]
umaal r5,r11,r10,lr
and r11,r2,r3
bic r10,r4,r2
umaal r5,r11,r10,lr
eor r11,r2,r2,ror #5
eor r11,r11,r2,ror #19
add r5,r5,r11,ror #6
add r1,r1,r5
eor r11,r6,r6,ror #11
eor r11,r11,r6,ror #20
add r5,r5,r11,ror #2
eor r10,r6,r7
and r12,r12,r10
eor r12,r12,r7
add r5,r5,r12
umaal r4,r9,r8,lr
and r9,r1,r2
bic r8,r3,r1
umaal r4,r9,r8,lr
eor r9,r1,r1,ror #5
eor r9,r9,r1,ror #19
add r4,r4,r9,ror #6
add r0,r0,r4
eor r9,r5,r5,ror #11
eor r9,r9,r5,ror #20
add r4,r4,r9,ror #2
eor r8,r5,r6
and r10,r10,r8
eor r10,r10,r6
add r4,r4,r10
ldr.w r9,.Lsha256_chain16b46
ldr r10,[sp,#200]
ldr.w r11,.Lsha256_chain16b47
ldr r12,[sp,#204]
umaal r3,r9,r10,lr
and r9,r0,r1
bic r10,r2,r0
umaal r3,r9,r10,lr
eor r9,r0,r0,ror #5
eor r9,r9,r0,ror #19
add r3,r3,r9,ror #6
add r7,r7,r3
eor r9,r4,r4,ror #11
eor r9,r9,r4,ror #20
add r3,r3,r9,ror #2
eor r10,r4,r5
and r8,r8,r10
eor r8,r8,r5
add r3,r3,r8
umaal r2,r11,r12,lr
and r11,r7,r0
bic r12,r1,r7
umaal r2,r11,r12,lr
eor r11,r7,r7,ror #5
eor r11,r11,r7,ror #19
add r2,r2,r11,ror #6
add r6,r6,r2
eor r11,r3,r3,ror #11
eor r11,r11,r3,ror #20
add r2,r2,r11,ror #2
eor r12,r3,r4
and r10,r10,r12
eor r10,r10,r4
add r2,r2,r10
ldr.w r11,.Lsha256_chain16b48
ldr r10,[sp,#208]
ldr.w r9,.Lsha256_chain16b49
ldr r8,[sp,#212]
umaal r1,r11,r10,lr
and r11,r6,r7
bic r10,r0,r6
umaal r1,r11,r10,lr
eor r11,r6,r6,ror #5
eor r11,r11,r6,ror #19
add r1,r1,r11,ror #6
add r5,r5,r1
eor r11,r2,r2,ror #11
eor r11,r11,r2,ror #20
add r1,r1,r11,ror #2
eor r10,r2,r3
and r12,r12,r10
eor r12,r12,r3
add r1,r1,r12
umaal r0,r9,r8,lr
and r9,r5,r6
bic r8,r7,r5
umaal r0,r9,r8,lr
eor r9,r5,r5,ror #5
eor r9,r9,r5,ror #19
add r0,r0,r9,ror #6
add r4,r4,r0
eor r9,r1,r1,ror #11
eor r9,r9,r1,ror #20
add r0,r0,r9,ror #2
eor r8,r1,r2
and r10,r10,r8
eor r10,r10,r2
add r0,r0,r10
ldr.w r9,.Lsha256_chain16b50
ldr r10,[sp,#216]
ldr.w r11,.Lsha256_chain16b51
ldr r12,[sp,#220]
umaal r7,r9,r10,lr
and r9,r4,r5
bic r10,r6,r4
umaal r7,r9,r10,lr
eor r9,r4,r4,ror #5
eor r9,r9,r4,ror #19
add r7,r7,r9,ror #6
add r3,r3,r7
eor r9,r0,r0,ror #11
eor r9,r9,r0,ror #20
add r7,r7,r9,ror #2
eor r10,r0,r1
and r8,r8,r10
eor r8,r8,r1
add r7,r7,r8
umaal r6,r11,r12,lr
and r11,r3,r4
bic r12,r5,r3
umaal r6,r11,r12,lr
eor r11,r3,r3,ror #5
eor r11,r11,r3,ror #19
add r6,r6,r11,ror #6
add r2,r2,r6
eor r11,r7,r7,ror #11
eor r11,r11,r7,ror #20
add r6,r6,r11,ror #2
eor r12,r7,r0
and r10,r10,r12
eor r10,r10,r0
add r6,r6,r10
ldr.w r11,.Lsha256_chain16b52
ldr r10,[sp,#224]
ldr.w r9,.Lsha256_chain16b53
ldr r8,[sp,#228]
umaal r5,r11,r10,lr
and r11,r2,r3
bic r10,r4,r2
umaal r5,r11,r10,lr
eor r11,r2,r2,ror #5
eor r11,r11,r2,ror #19
add r5,r5,r11,ror #6
add r1,r1,r5
eor r11,r6,r6,ror #11
eor r11,r11,r6,ror #20
add r5,r5,r11,ror #2
eor r10,r6,r7
and r12,r12,r10
eor r12,r12,r7
add r5,r5,r12
umaal r4,r9,r8,lr
and r9,r1,r2
bic r8,r3,r1
umaal r4,r9,r8,lr
eor r9,r1,r1,ror #5
eor r9,r9,r1,ror #19
add r4,r4,r9,ror #6
add r0,r0,r4
eor r9,r5,r5,ror #11
eor r9,r9,r5,ror #20
add r4,r4,r9,ror #2
eor r8,r5,r6
and r10,r10,r8
eor r10,r10,r6
add r4,r4,r10
ldr.w r9,.Lsha256_chain16b54
ldr r10,[sp,#232]
ldr.w r11,.Lsha256_chain16b55
ldr r12,[sp,#236]
umaal r3,r9,r10,lr
and r9,r0,r1
bic r10,r2,r0
umaal r3,r9,r10,lr
eor r9,r0,r0,ror #5
eor r9,r9,r0,ror #19
add r3,r3,r9,ror #6
add r7,r7,r3
eor r9,r4,r4,ror #11
eor r9,r9,r4,ror #20
add r3,r3,r9,ror #2
eor r10,r4,r5
and r8,r8,r10
eor r8,r8,r5
add r3,r3,r8
umaal r2,r11,r12,lr
and r11,r7,r0
bic r12,r1,r7
umaal r2,r11,r12,lr
eor r11,r7,r7,ror #5
eor r11,r11,r7,ror #19
add r2,r2,r11,ror #6
add r6,r6,r2
eor r11,r3,r3,ror #11
eor r11,r11,r3,ror #20
add r2,r2,r11,ror #2
eor r12,r3,r4
and r10,r10,r12
eor r10,r10,r4
add r2,r2,r10
ldr.w r11,.Lsha256_chain16b56
ldr r10,[sp,#240]
ldr.w r9,.Lsha256_chain16b57
ldr r8,[sp,#244]
umaal r1,r11,r10,lr
and r11,r6,r7
bic r10,r0,r6
umaal r1,r11,r10,lr
eor r11,r6,r6,ror #5
eor r11,r11,r6,ror #19
add r1,r1,r11,ror #6
add r5,r5,r1
eor r11,r2,r2,ror #11
eor r11,r11,r2,ror #20
add r1,r1,r11,ror #2
eor r10,r2,r3
and r12,r12,r10
eor r12,r12,r3
add r1,r1,r12
umaal r0,r9,r8,lr
and r9,r5,r6
bic r8,r7,r5
umaal r0,r9,r8,lr
eor r9,r5,r5,ror #5
eor r9,r9,r5,ror #19
add r0,r0,r9,ror #6
add r4,r4,r0
eor r9,r1,r1,ror #11
eor r9,r9,r1,ror #20
add r0,r0,r9,ror #2
eor r8,r1,r2
and r10,r10,r8
eor r10,r10,r2
add r0,r0,r10
ldr.w r9,.Lsha256_chain16b58
ldr r10,[sp,#248]
ldr.w r11,.Lsha256_chain16b59
ldr r12,[sp,#252]
ldr r2,[sp,#260]
umaal r7,r9,r10,lr
and r9,r4,r5
bic r10,r6,r4
umaal r7,r9,r10,lr
eor r9,r4,r4,ror #5
eor r9,r9,r4,ror #19
add r7,r7,r9,ror #6
add r3,r3,r7
eor r9,r0,r0,ror #11
eor r9,r9,r0,ror #20
add r7,r7,r9,ror #2
eor r10,r0,r1
and r8,r8,r10
eor r8,r8,r1
add r7,r7,r8
umaal r6,r11,r12,lr
and r11,r3,r4
bic r12,r5,r3
umaal r6,r11,r12,lr
eor r11,r3,r3,ror #5
eor r11,r11,r3,ror #19
add r6,r6,r11,ror #6
eor r11,r7,r7,ror #11
eor r11,r11,r7,ror #20
add r6,r6,r11,ror #2
eor r12,r7,r0
and r10,r10,r12
eor r10,r10,r0
add r6,r6,r10
ldr r12,[sp,#268]
ldr r3,[r2,#32]
ldr r4,[r2,#36]
ldr r5,[r2,#40]
ldr r2,[r2,#44]
subs r12,r12,#1
str r12,[sp,#268]
add r12,r6,r3
add r3,r1,r2
add r1,r7,r4
add r2,r0,r5
mov r0,r12
ldr r10,[sp,#264]
ldr r11,[sp,#260]
beq 2f
add r10,r10,#0x10000
str r10,[sp,#264]
b 1b
2:
ldr r12,[sp,#256]
add sp,#272
stm r12,{r0-r3}
pop {r4-r11,pc}
.align 2
.Lsha256_chain16b30: .word 0x4d2c6dfc
.Lsha256_chain16b31: .word 0x53380d13
.Lsha256_chain16b32: .word 0x650a7354
.Lsha256_chain16b33: .word 0x766a0abb
.Lsha256_chain16b34: .word 0x81c2c92e
.Lsha256_chain16b35: .word 0x92722c85
.Lsha256_chain16b36: .word 0xa2bfe8a1
.Lsha256_chain16b37: .word 0xa81a664b
.Lsha256_chain16b38: .word 0xc24b8b70
.Lsha256_chain16b39: .word 0xc76c51a3
.Lsha256_chain16b40: .word 0xd192e819
.Lsha256_chain16b41: .word 0xd6990624
.Lsha256_chain16b42: .word 0xf40e3585
.Lsha256_chain16b43: .word 0x106aa070
.Lsha256_chain16b44: .word 0x19a4c116
.Lsha256_chain16b45: .word 0x1e376c08
.Lsha256_chain16b46: .word 0x2748774c
.Lsha256_chain16b47: .word 0x34b0bcb5
.Lsha256_chain16b48: .word 0x391c0cb3
.Lsha256_chain16b49: .word 0x4ed8aa4a
.Lsha256_chain16b50: .word 0x5b9cca4f
.Lsha256_chain16b51: .word 0x682e6ff3
.Lsha256_chain16b52: .word 0x748f82ee
.Lsha256_chain16b53: .word 0x78a5636f
.Lsha256_chain16b54: .word 0x84c87814
.Lsha256_chain16b55: .word 0x8cc70208
.Lsha256_chain16b56: .word 0x90befffa
.Lsha256_chain16b57: .word 0xa4506ceb
.Lsha256_chain16b58: .word 0xbef9a3f7
.Lsha256_chain16b59: .word 0xc67178f2
.size sha256_chain16,.-sha256_chain16
.section .text.sha256_chain24,"ax"
.align 2
.Lsha256_chain24a0: .word 0x370
.Lsha256_chain24a1: .word 0xe0dc0068
.Lsha256_chain24a2: .word 0x923f82a4
.Lsha256_chain24a3: .word 0xab1c5ed5
.Lsha256_chain24a4: .word 0xd807aa98
.Lsha256_chain24a5: .word 0x12835b01
.Lsha256_chain24a6: .word 0x243185be
.Lsha256_chain24a7: .word 0x550c7dc3
.Lsha256_chain24a8: .word 0x72be5d74
.Lsha256_chain24a9: .word 0x80deb1fe
.Lsha256_chain24a10: .word 0x9bdc06a7
.Lsha256_chain24a11: .word 0xc19bf4e4
.Lsha256_chain24a12: .word 0xe49b69c1
.Lsha256_chain24a13: .word 0xefbe4786
.Lsha256_chain24a14: .word 0xfc19dc6
.Lsha256_chain24a15: .word 0x240ca1cc
.Lsha256_chain24a16: .word 0x2de92c6f
.Lsha256_chain24a17: .word 0x4a7484aa
.Lsha256_chain24a18: .word 0x5cb0a9dc
.Lsha256_chain24a19: .word 0x76f988da
.Lsha256_chain24a20: .word 0x983e5152
.Lsha256_chain24a21: .word 0xa831c66d
.Lsha256_chain24a22: .word 0xb00327c8
.Lsha256_chain24a23: .word 0xbf597fc7
.Lsha256_chain24a24: .word 0xc6e00bf3
.Lsha256_chain24a25: .word 0xd5a79147
.Lsha256_chain24a26: .word 0x6ca6351
.Lsha256_chain24a27: .word 0x14292967
.global sha256_chain24
.type sha256_chain24,%function
.thumb_func
sha256_chain24:
push {r0-r11,lr}
sub sp,#256
mov lr,#1
mov r11,r1
mov r10,r2
mov r12,r0
ldm r12,{r0-r5}
1:
pkhtb r10,r10,r0,asr #16
lsl r0,r0,#16
orr r0,r0,r1,lsr #16
lsl r1,r1,#16
orr r1,r1,r2,lsr #16
lsl r2,r2,#16
orr r2,r2,r3,lsr #16
lsl r3,r3,#16
orr r3,r3,r4,lsr #16
lsl r4,r4,#16
orr r4,r4,r5,lsr #16
lsl r5,r5,#16
orr r5,r5,#0x8000
str r10,[sp,#20]
str r0,[sp,#24]
str r1,[sp,#28]
str r2,[sp,#32]
str r3,[sp,#36]
str r4,[sp,#40]
str r5,[sp,#44]
ldr r2,[r11,#64]
ldr r9,[r11,#68]
ldr r8,[r11,#72]
ldr r7,[r11,#76]
ldr r6,[r11,#80]
add r2,r2,r3
add r9,r9,r4
ror r12,r2,#17
eor r12,r12,r2,ror #19
eor r12,r12,r2,lsr #10
umaal r8,r12,r5,lr
ror r12,r9,#17
eor r12,r12,r9,ror #19
eor r12,r12,r9,lsr #10
add r7,r7,r12
ror r12,r10,#7
eor r12,r12,r10,ror #18
eor r12,r12,r10,lsr #3
add r6,r6,r12
ror r12,r8,#17
eor r12,r12,r8,ror #19
eor r12,r12,r8,lsr #10
add r6,r6,r12
ror r12,r0,#7
eor r12,r12,r0,ror #18
eor r12,r12,r0,lsr #3
add r10,r10,r12
ror r12,r7,#17
eor r12,r12,r7,ror #19
eor r12,r12,r7,lsr #10
add r10,r10,r12
str r2,[sp,#64]
str r9,[sp,#68]
str r8,[sp,#72]
str r7,[sp,#76]
str r6,[sp,#80]
str r10,[sp,#84]
ldr.w r11,.Lsha256_chain24a0
ror r12,r1,#7
eor r12,r12,r1,ror #18
eor r12,r12,r1,lsr #3
umaal r0,r12,r11,lr
ror r12,r6,#17
eor r12,r12,r6,ror #19
eor r12,r12,r6,lsr #10
add r0,r0,r12
str r0,[sp,#88]
ldr r11,[sp,#32]
ror r12,r11,#7
eor r12,r12,r11,ror #18
eor r12,r12,r11,lsr #3
umaal r1,r12,r2,lr
ror r12,r10,#17
eor r12,r12,r10,ror #19
eor r12,r12,r10,lsr #10
add r1,r1,r12
ror r12,r3,#7
eor r12,r12,r3,ror #18
eor r12,r12,r3,lsr #3
umaal r11,r12,r9,lr
ror r12,r0,#17
eor r12,r12,r0,ror #19
eor r12,r12,r0,lsr #10
add r11,r11,r12
ror r12,r4,#7
eor r12,r12,r4,ror #18
eor r12,r12,r4,lsr #3
umaal r3,r12,r8,lr
ror r12,r1,#17
eor r12,r12,r1,ror #19
eor r12,r12,r1,lsr #10
add r3,r3,r12
ror r12,r5,#7
eor r12,r12,r5,ror #18
eor r12,r12,r5,lsr #3
umaal r4,r12,r7,lr
ror r12,r11,#17
eor r12,r12,r11,ror #19
eor r12,r12,r11,lsr #10
add r4,r4,r12
ror r12,r3,#17
eor r12,r12,r3,ror #19
eor r12,r12,r3,lsr #10
umaal r5,r12,r6,lr
str r1,[sp,#92]
str r11,[sp,#96]
str r3,[sp,#100]
str r4,[sp,#104]
str r5,[sp,#108]
ldr.w r6,.Lsha256_chain24a1
ror r7,r4,#17
eor r7,r7,r4,ror #19
eor r7,r7,r4,lsr #10
add r7,r7,r10
str r7,[sp,#112]
ldr.w r10,.Lsha256_chain24a0
ror r8,r5,#17
eor r8,r8,r5,ror #19
eor r8,r8,r5,lsr #10
add r8,r8,r0
ror r12,r7,#17
eor r12,r12,r7,ror #19
eor r12,r12,r7,lsr #10
umaal r6,r12,r1,lr
ror r12,r2,#7
eor r12,r12,r2,ror #18
eor r12,r12,r2,lsr #3
umaal r10,r12,r11,lr
ror r12,r8,#17
eor r12,r12,r8,ror #19
eor r12,r12,r8,lsr #10
add r10,r10,r12
ror r12,r9,#7
eor r12,r12,r9,ror #18
eor r12,r12,r9,lsr #3
umaal r2,r12,r3,lr
ror r12,r6,#17
eor r12,r12,r6,ror #19
eor r12,r12,r6,lsr #10
add r2,r2,r12
str r8,[sp,#116]
str r6,[sp,#120]
str r10,[sp,#124]
str r2,[sp,#128]
ldr r3,[sp,#72]
ldr r11,[sp,#76]
ldr r1,[sp,#80]
ldr r0,[sp,#84]
ror r12,r3,#7
eor r12,r12,r3,ror #18
eor r12,r12,r3,lsr #3
umaal r9,r12,r4,lr
ror r12,r10,#17
eor r12,r12,r10,ror #19
eor r12,r12,r10,lsr #10
add r9,r9,r12
ror r12,r11,#7
eor r12,r12,r11,ror #18
eor r12,r12,r11,lsr #3
umaal r3,r12,r5,lr
ror r12,r2,#17
eor r12,r12,r2,ror #19
eor r12,r12,r2,lsr #10
add r3,r3,r12
ror r12,r1,#7
eor r12,r12,r1,ror #18
eor r12,r12,r1,lsr #3
umaal r11,r12,r7,lr
ror r12,r9,#17
eor r12,r12,r9,ror #19
eor r12,r12,r9,lsr #10
add r11,r11,r12
ror r12,r0,#7
eor r12,r12,r0,ror #18
eor r12,r12,r0,lsr #3
umaal r1,r12,r8,lr
ror r12,r3,#17
eor r12,r12,r3,ror #19
eor r12,r12,r3,lsr #10
add r1,r1,r12
str r9,[sp,#132]
str r3,[sp,#136]
str r11,[sp,#140]
str r1,[sp,#144]
ldr r8,[sp,#88]
ldr r7,[sp,#92]
ldr r5,[sp,#96]
ror r12,r8,#7
eor r12,r12,r8,ror #18
eor r12,r12,r8,lsr #3
umaal r0,r12,r6,lr
ror r12,r11,#17
eor r12,r12,r11,ror #19
eor r12,r12,r11,lsr #10
add r0,r0,r12
ror r12,r7,#7
eor r12,r12,r7,ror #18
eor r12,r12,r7,lsr #3
umaal r8,r12,r10,lr
ror r12,r1,#17
eor r12,r12,r1,ror #19
eor r12,r12,r1,lsr #10
add r8,r8,r12
ror r12,r5,#7
eor r12,r12,r5,ror #18
eor r12,r12,r5,lsr #3
umaal r7,r12,r2,lr
ror r12,r0,#17
eor r12,r12,r0,ror #19
eor r12,r12,r0,lsr #10
add r7,r7,r12
str r0,[sp,#148]
str r8,[sp,#152]
str r7,[sp,#156]
ldr r2,[sp,#100]
ldr r10,[sp,#108]
ror r12,r2,#7
eor r12,r12,r2,ror #18
eor r12,r12,r2,lsr #3
umaal r5,r12,r9,lr
ror r12,r8,#17
eor r12,r12,r8,ror #19
eor r12,r12,r8,lsr #10
add r5,r5,r12
ror r12,r4,#7
eor r12,r12,r4,ror #18
eor r12,r12,r4,lsr #3
umaal r2,r12,r3,lr
ror r12,r7,#17
eor r12,r12,r7,ror #19
eor r12,r12,r7,lsr #10
add r2,r2,r12
ror r12,r10,#7
eor r12,r12,r10,ror #18
eor r12,r12,r10,lsr #3
umaal r4,r12,r11,lr
ror r12,r5,#17
eor r12,r12,r5,ror #19
eor r12,r12,r5,lsr #10
add r4,r4,r12
str r5,[sp,#160]
str r2,[sp,#164]
str r4,[sp,#168]
ldr r11,[sp,#112]
ldr r3,[sp,#116]
ror r12,r11,#7
eor r12,r12,r11,ror #18
eor r12,r12,r11,lsr #3
umaal r10,r12,r1,lr
ror r12,r2,#17
eor r12,r12,r2,ror #19
eor r12,r12,r2,lsr #10
add r10,r10,r12
ror r12,r3,#7
eor r12,r12,r3,ror #18
eor r12,r12,r3,lsr #3
umaal r11,r12,r0,lr
ror r12,r4,#17
eor r12,r12,r4,ror #19
eor r12,r12,r4,lsr #10
add r11,r11,r12
ror r12,r6,#7
eor r12,r12,r6,ror #18
eor r12,r12,r6,lsr #3
umaal r3,r12,r8,lr
ror r12,r10,#17
eor r12,r12,r10,ror #19
eor r12,r12,r10,lsr #10
add r3,r3,r12
str r10,[sp,#172]
str r11,[sp,#176]
str r3,[sp,#180]
ldr r8,[sp,#124]
ror r12,r8,#7
eor r12,r12,r8,ror #18
eor r12,r12,r8,lsr #3
umaal r6,r12,r7,lr
ror r12,r11,#17
eor r12,r12,r11,ror #19
eor r12,r12,r11,lsr #10
add r6,r6,r12
str r6,[sp,#184]
ldr r7,[sp,#128]
ldr r0,[sp,#136]
ror r12,r7,#7
eor r12,r12,r7,ror #18
eor r12,r12,r7,lsr #3
umaal r8,r12,r5,lr
ror r12,r3,#17
eor r12,r12,r3,ror #19
eor r12,r12,r3,lsr #10
add r8,r8,r12
ror r12,r9,#7
eor r12,r12,r9,ror #18
eor r12,r12,r9,lsr #3
umaal r7,r12,r2,lr
ror r12,r6,#17
eor r12,r12,r6,ror #19
eor r12,r12,r6,lsr #10
add r7,r7,r12
ror r12,r0,#7
eor r12,r12,r0,ror #18
eor r12,r12,r0,lsr #3
umaal r9,r12,r4,lr
ror r12,r8,#17
eor r12,r12,r8,ror #19
eor r12,r12,r8,lsr #10
add r9,r9,r12
str r8,[sp,#188]
str r7,[sp,#192]
str r9,[sp,#196]
ldr r4,[sp,#140]
ldr r2,[sp,#148]
ldr r5,[sp,#152]
ror r12,r4,#7
eor r12,r12,r4,ror #18
eor r12,r12,r4,lsr #3
umaal r0,r12,r10,lr
ror r12,r7,#17
eor r12,r12,r7,ror #19
eor r12,r12,r7,lsr #10
add r0,r0,r12
ror r12,r1,#7
eor r12,r12,r1,ror #18
eor r12,r12,r1,lsr #3
umaal r4,r12,r11,lr
ror r12,r9,#17
eor r12,r12,r9,ror #19
eor r12,r12,r9,lsr #10
add r4,r4,r12
ror r12,r2,#7
eor r12,r12,r2,ror #18
eor r12,r12,r2,lsr #3
umaal r1,r12,r3,lr
ror r12,r0,#17
eor r12,r12,r0,ror #19
eor r12,r12,r0,lsr #10
add r1,r1,r12
ror r12,r5,#7
eor r12,r12,r5,ror #18
eor r12,r12,r5,lsr #3
umaal r2,r12,r6,lr
ror r12,r4,#17
eor r12,r12,r4,ror #19
eor r12,r12,r4,lsr #10
add r2,r2,r12
str r0,[sp,#200]
str r4,[sp,#204]
str r1,[sp,#208]
str r2,[sp,#212]
ldr r6,[sp,#156]
ldr r3,[sp,#160]
ldr r11,[sp,#164]
ldr r10,[sp,#168]
ror r12,r6,#7
eor r12,r12,r6,ror #18
eor r12,r12,r6,lsr #3
umaal r5,r12,r8,lr
ror r12,r1,#17
eor r12,r12,r1,ror #19
eor r12,r12,r1,lsr #10
add r5,r5,r12
ror r12,r3,#7
eor r12,r12,r3,ror #18
eor r12,r12,r3,lsr #3
umaal r6,r12,r7,lr
ror r12,r2,#17
eor r12,r12,r2,ror #19
eor r12,r12,r2,lsr #10
add r6,r6,r12
ror r12,r11,#7
eor r12,r12,r11,ror #18
eor r12,r12,r11,lsr #3
umaal r3,r12,r9,lr
ror r12,r5,#17
eor r12,r12,r5,ror #19
eor r12,r12,r5,lsr #10
add r3,r3,r12
ror r12,r10,#7
eor r12,r12,r10,ror #18
eor r12,r12,r10,lsr #3
umaal r11,r12,r0,lr
ror r12,r6,#17
eor r12,r12,r6,ror #19
eor r12,r12,r6,lsr #10
add r11,r11,r12
str r5,[sp,#216]
str r6,[sp,#220]
str r3,[sp,#224]
str r11,[sp,#228]
ldr r0,[sp,#172]
ldr r9,[sp,#176]
ror r12,r0,#7
eor r12,r12,r0,ror #18
eor r12,r12,r0,lsr #3
umaal r10,r12,r4,lr
ror r12,r3,#17
eor r12,r12,r3,ror #19
eor r12,r12,r3,lsr #10
add r10,r10,r12
ror r12,r9,#7
eor r12,r12,r9,ror #18
eor r12,r12,r9,lsr #3
umaal r0,r12,r1,lr
ror r12,r11,#17
eor r12,r12,r11,ror #19
eor r12,r12,r11,lsr #10
add r0,r0,r12
str r10,[sp,#232]
str r0,[sp,#236]
ldr r11,[sp,#180]
ldr r1,[sp,#184]
ror r12,r11,#7
eor r12,r12,r11,ror #18
eor r12,r12,r11,lsr #3
umaal r9,r12,r2,lr
ror r12,r10,#17
eor r12,r12,r10,ror #19
eor r12,r12,r10,lsr #10
add r9,r9,r12
ror r12,r1,#7
eor r12,r12,r1,ror #18
eor r12,r12,r1,lsr #3
umaal r11,r12,r5,lr
ror r12,r0,#17
eor r12,r12,r0,ror #19
eor r12,r12,r0,lsr #10
add r11,r11,r12
ror r12,r8,#7
eor r12,r12,r8,ror #18
eor r12,r12,r8,lsr #3
umaal r1,r12,r6,lr
ror r12,r9,#17
eor r12,r12,r9,ror #19
eor r12,r12,r9,lsr #10
add r1,r1,r12
ror r12,r7,#7
eor r12,r12,r7,ror #18
eor r12,r12,r7,lsr #3
umaal r8,r12,r3,lr
ror r12,r11,#17
eor r12,r12,r11,ror #19
eor r12,r12,r11,lsr #10
add r8,r8,r12
ldr r12,[sp,#260]
str r9,[sp,#240]
str r11,[sp,#244]
str r1,[sp,#248]
str r8,[sp,#252]
ldr r9,[sp,#20]
ldm r12,{r0-r7}
add r0,r0,r9
add r4,r4,r9
eor r8,r1,r2
ldr.w r9,.Lsha256_chain24a2
ldr r10,[sp,#24]
ldr.w r11,.Lsha256_chain24a3
ldr r12,[sp,#28]
umaal r7,r9,r10,lr
and r9,r4,r5
bic r10,r6,r4
umaal r7,r9,r10,lr
eor r9,r4,r4,ror #5
eor r9,r9,r4,ror #19
add r7,r7,r9,ror #6
add r3,r3,r7
eor r9,r0,r0,ror #11
eor r9,r9,r0,ror #20
add r7,r7,r9,ror #2
eor r10,r0,r1
and r8,r8,r10
eor r8,r8,r1
add r7,r7,r8
umaal r6,r11,r12,lr
and r11,r3,r4
bic r12,r5,r3
umaal r6,r11,r12,lr
eor r11,r3,r3,ror #5
eor r11,r11,r3,ror #19
add r6,r6,r11,ror #6
add r2,r2,r6
eor r11,r7,r7,ror #11
eor r11,r11,r7,ror #20
add r6,r6,r11,ror #2
eor r12,r7,r0
and r10,r10,r12
eor r10,r10,r0
add r6,r6,r10
ldr.w r11,.Lsha256_chain24a4
ldr r10,[sp,#32]
ldr.w r9,.Lsha256_chain24a5
ldr r8,[sp,#36]
umaal r5,r11,r10,lr
and r11,r2,r3
bic r10,r4,r2
umaal r5,r11,r10,lr
eor r11,r2,r2,ror #5
eor r11,r11,r2,ror #19
add r5,r5,r11,ror #6
add r1,r1,r5
eor r11,r6,r6,ror #11
eor r11,r11,r6,ror #20
add r5,r5,r11,ror #2
eor r10,r6,r7
and r12,r12,r10
eor r12,r12,r7
add r5,r5,r12
umaal r4,r9,r8,lr
and r9,r1,r2
bic r8,r3,r1
umaal r4,r9,r8,lr
eor r9,r1,r1,ror #5
eor r9,r9,r1,ror #19
add r4,r4,r9,ror #6
add r0,r0,r4
eor r9,r5,r5,ror #11
eor r9,r9,r5,ror #20
add r4,r4,r9,ror #2
eor r8,r5,r6
and r10,r10,r8
eor r10,r10,r6
add r4,r4,r10
ldr.w r9,.Lsha256_chain24a6
ldr r10,[sp,#40]
ldr.w r11,.Lsha256_chain24a7
ldr r12,[sp,#44]
umaal r3,r9,r10,lr
and r9,r0,r1
bic r10,r2,r0
umaal r3,r9,r10,lr
eor r9,r0,r0,ror #5
eor r9,r9,r0,ror #19
add r3,r3,r9,ror #6
add r7,r7,r3
eor r9,r4,r4,ror #11
eor r9,r9,r4,ror #20
add r3,r3,r9,ror #2
eor r10,r4,r5
and r8,r8,r10
eor r8,r8,r5
add r3,r3,r8
umaal r2,r11,r12,lr
and r11,r7,r0
bic r12,r1,r7
umaal r2,r11,r12,lr
eor r11,r7,r7,ror #5
eor r11,r11,r7,ror #19
add r2,r2,r11,ror #6
add r6,r6,r2
eor r11,r3,r3,ror #11
eor r11,r11,r3,ror #20
add r2,r2,r11,ror #2
eor r12,r3,r4
and r10,r10,r12
eor r10,r10,r4
add r2,r2,r10
ldr.w r11,.Lsha256_chain24a8
ldr.w r9,.Lsha256_chain24a9
add r1,r1,r11
and r11,r6,r7
bic r10,r0,r6
umaal r1,r11,r10,lr
eor r11,r6,r6,ror #5
eor r11,r11,r6,ror #19
add r1,r1,r11,ror #6
add r5,r5,r1
eor r11,r2,r2,ror #11
eor r11,r11,r2,ror #20
add r1,r1,r11,ror #2
eor r10,r2,r3
and r12,r12,r10
eor r12,r12,r3
add r1,r1,r12
add r0,r0,r9
and r9,r5,r6
bic r8,r7,r5
umaal r0,r9,r8,lr
eor r9,r5,r5,ror #5
eor r9,r9,r5,ror #19
add r0,r0,r9,ror #6
add r4,r4,r0
eor r9,r1,r1,ror #11
eor r9,r9,r1,ror #20
add r0,r0,r9,ror #2
eor r8,r1,r2
and r10,r10,r8
eor r10,r10,r2
add r0,r0,r10
ldr.w r9,.Lsha256_chain24a10
ldr.w r11,.Lsha256_chain24a11
add r7,r7,r9
and r9,r4,r5
bic r10,r6,r4
umaal r7,r9,r10,lr
eor r9,r4,r4,ror #5
eor r9,r9,r4,ror #19
add r7,r7,r9,ror #6
add r3,r3,r7
eor r9,r0,r0,ror #11
eor r9,r9,r0,ror #20
add r7,r7,r9,ror #2
eor r10,r0,r1
and r8,r8,r10
eor r8,r8,r1
add r7,r7,r8
add r6,r6,r11
and r11,r3,r4
bic r12,r5,r3
umaal r6,r11,r12,lr
eor r11,r3,r3,ror #5
eor r11,r11,r3,ror #19
add r6,r6,r11,ror #6
add r2,r2,r6
eor r11,r7,r7,ror #11
eor r11,r11,r7,ror #20
add r6,r6,r11,ror #2
eor r12,r7,r0
and r10,r10,r12
eor r10,r10,r0
add r6,r6,r10
ldr.w r11,.Lsha256_chain24a12
ldr r10,[sp,#64]
ldr.w r9,.Lsha256_chain24a13
ldr r8,[sp,#68]
umaal r5,r11,r10,lr
and r11,r2,r3
bic r10,r4,r2
umaal r5,r11,r10,lr
eor r11,r2,r2,ror #5
eor r11,r11,r2,ror #19
add r5,r5,r11,ror #6
add r1,r1,r5
eor r11,r6,r6,ror #11
eor r11,r11,r6,ror #20
add r5,r5,r11,ror #2
eor r10,r6,r7
and r12,r12,r10
eor r12,r12,r7
add r5,r5,r12
umaal r4,r9,r8,lr
and r9,r1,r2
bic r8,r3,r1
umaal r4,r9,r8,lr
eor r9,r1,r1,ror #5
eor r9,r9,r1,ror #19
add r4,r4,r9,ror #6
add r0,r0,r4
eor r9,r5,r5,ror #11
eor r9,r9,r5,ror #20
add r4,r4,r9,ror #2
eor r8,r5,r6
and r10,r10,r8
eor r10,r10,r6
add r4,r4,r10
ldr.w r9,.Lsha256_chain24a14
ldr r10,[sp,#72]
ldr.w r11,.Lsha256_chain24a15
ldr r12,[sp,#76]
umaal r3,r9,r10,lr
and r9,r0,r1
bic r10,r2,r0
umaal r3,r9,r10,lr
eor r9,r0,r0,ror #5
eor r9,r9,r0,ror #19
add r3,r3,r9,ror #6
add r7,r7,r3
eor r9,r4,r4,ror #11
eor r9,r9,r4,ror #20
add r3,r3,r9,ror #2
eor r10,r4,r5
and r8,r8,r10
eor r8,r8,r5
add r3,r3,r8
umaal r2,r11,r12,lr
and r11,r7,r0
bic r12,r1,r7
umaal r2,r11,r12,lr
eor r11,r7,r7,ror #5
eor r11,r11,r7,ror #19
add r2,r2,r11,ror #6
add r6,r6,r2
eor r11,r3,r3,ror #11
eor r11,r11,r3,ror #20
add r2,r2,r11,ror #2
eor r12,r3,r4
and r10,r10,r12
eor r10,r10,r4
add r2,r2,r10
ldr.w r11,.Lsha256_chain24a16
ldr r10,[sp,#80]
ldr.w r9,.Lsha256_chain24a17
ldr r8,[sp,#84]
umaal r1,r11,r10,lr
and r11,r6,r7
bic r10,r0,r6
umaal r1,r11,r10,lr
eor r11,r6,r6,ror #5
eor r11,r11,r6,ror #19
add r1,r1,r11,ror #6
add r5,r5,r1
eor r11,r2,r2,ror #11
eor r11,r11,r2,ror #20
add r1,r1,r11,ror #2
eor r10,r2,r3
and r12,r12,r10
eor r12,r12,r3
add r1,r1,r12
umaal r0,r9,r8,lr
and r9,r5,r6
bic r8,r7,r5
umaal r0,r9,r8,lr
eor r9,r5,r5,ror #5
eor r9,r9,r5,ror #19
add r0,r0,r9,ror #6
add r4,r4,r0
eor r9,r1,r1,ror #11
eor r9,r9,r1,ror #20
add r0,r0,r9,ror #2
eor r8,r1,r2
and r10,r10,r8
eor r10,r10,r2
add r0,r0,r10
ldr.w r9,.Lsha256_chain24a18
ldr r10,[sp,#88]
ldr.w r11,.Lsha256_chain24a19
ldr r12,[sp,#92]
umaal r7,r9,r10,lr
and r9,r4,r5
bic r10,r6,r4
umaal r7,r9,r10,lr
eor r9,r4,r4,ror #5
eor r9,r9,r4,ror #19
add r7,r7,r9,ror #6
add r3,r3,r7
eor r9,r0,r0,ror #11
eor r9,r9,r0,ror #20
add r7,r7,r9,ror #2
eor r10,r0,r1
and r8,r8,r10
eor r8,r8,r1
add r7,r7,r8
umaal r6,r11,r12,lr
and r11,r3,r4
bic r12,r5,r3
umaal r6,r11,r12,lr
eor r11,r3,r3,ror #5
eor r11,r11,r3,ror #19
add r6,r6,r11,ror #6
add r2,r2,r6
eor r11,r7,r7,ror #11
eor r11,r11,r7,ror #20
add r6,r6,r11,ror #2
eor r12,r7,r0
and r10,r10,r12
eor r10,r10,r0
add r6,r6,r10
ldr.w r11,.Lsha256_chain24a20
ldr r10,[sp,#96]
ldr.w r9,.Lsha256_chain24a21
ldr r8,[sp,#100]
umaal r5,r11,r10,lr
and r11,r2,r3
bic r10,r4,r2
umaal r5,r11,r10,lr
eor r11,r2,r2,ror #5
eor r11,r11,r2,ror #19
add r5,r5,r11,ror #6
add r1,r1,r5
eor r11,r6,r6,ror #11
eor r11,r11,r6,ror #20
add r5,r5,r11,ror #2
eor r10,r6,r7
and r12,r12,r10
eor r12,r12,r7
add r5,r5,r12
umaal r4,r9,r8,lr
and r9,r1,r2
bic r8,r3,r1
umaal r4,r9,r8,lr
eor r9,r1,r1,ror #5
eor r9,r9,r1,ror #19
add r4,r4,r9,ror #6
add r0,r0,r4
eor r9,r5,r5,ror #11
eor r9,r9,r5,ror #20
add r4,r4,r9,ror #2
eor r8,r5,r6
and r10,r10,r8
eor r10,r10,r6
add r4,r4,r10
ldr.w r9,.Lsha256_chain24a22
ldr r10,[sp,#104]
ldr.w r11,.Lsha256_chain24a23
ldr r12,[sp,#108]
umaal r3,r9,r10,lr
and r9,r0,r1
bic r10,r2,r0
umaal r3,r9,r10,lr
eor r9,r0,r0,ror #5
eor r9,r9,r0,ror #19
add r3,r3,r9,ror #6
add r7,r7,r3
eor r9,r4,r4,ror #11
eor r9,r9,r4,ror #20
add r3,r3,r9,ror #2
eor r10,r4,r5
and r8,r8,r10
eor r8,r8,r5
add r3,r3,r8
umaal r2,r11,r12,lr
and r11,r7,r0
bic r12,r1,r7
umaal r2,r11,r12,lr
eor r11,r7,r7,ror #5
eor r11,r11,r7,ror #19
add r2,r2,r11,ror #6
add r6,r6,r2
eor r11,r3,r3,ror #11
eor r11,r11,r3,ror #20
add r2,r2,r11,ror #2
eor r12,r3,r4
and r10,r10,r12
eor r10,r10,r4
add r2,r2,r10
ldr.w r11,.Lsha256_chain24a24
ldr r10,[sp,#112]
ldr.w r9,.Lsha256_chain24a25
ldr r8,[sp,#116]
umaal r1,r11,r10,lr
and r11,r6,r7
bic r10,r0,r6
umaal r1,r11,r10,lr
eor r11,r6,r6,ror #5
eor r11,r11,r6,ror #19
add r1,r1,r11,ror #6
add r5,r5,r1
eor r11,r2,r2,ror #11
eor r11,r11,r2,ror #20
add r1,r1,r11,ror #2
eor r10,r2,r3
and r12,r12,r10
eor r12,r12,r3
add r1,r1,r12
umaal r0,r9,r8,lr
and r9,r5,r6
bic r8,r7,r5
umaal r0,r9,r8,lr
eor r9,r5,r5,ror #5
eor r9,r9,r5,ror #19
add r0,r0,r9,ror #6
add r4,r4,r0
eor r9,r1,r1,ror #11
eor r9,r9,r1,ror #20
add r0,r0,r9,ror #2
eor r8,r1,r2
and r10,r10,r8
eor r10,r10,r2
add r0,r0,r10
ldr.w r9,.Lsha256_chain24a26
ldr r10,[sp,#120]
ldr.w r11,.Lsha256_chain24a27
ldr r12,[sp,#124]
umaal r7,r9,r10,lr
and r9,r4,r5
bic r10,r6,r4
umaal r7,r9,r10,lr
eor r9,r4,r4,ror #5
eor r9,r9,r4,ror #19
add r7,r7,r9,ror #6
add r3,r3,r7
eor r9,r0,r0,ror #11
eor r9,r9,r0,ror #20
add r7,r7,r9,ror #2
eor r10,r0,r1
and r8,r8,r10
eor r8,r8,r1
add r7,r7,r8
umaal r6,r11,r12,lr
and r11,r3,r4
bic r12,r5,r3
umaal r6,r11,r12,lr
eor r11,r3,r3,ror #5
eor r11,r11,r3,ror #19
add r6,r6,r11,ror #6
add r2,r2,r6
eor r11,r7,r7,ror #11
eor r11,r11,r7,ror #20
add r6,r6,r11,ror #2
eor r12,r7,r0
and r10,r10,r12
eor r10,r10,r0
add r6,r6,r10
ldr.w r11,.Lsha256_chain24b28
ldr r10,[sp,#128]
ldr.w r9,.Lsha256_chain24b29
ldr r8,[sp,#132]
umaal r5,r11,r10,lr
and r11,r2,r3
bic r10,r4,r2
umaal r5,r11,r10,lr
eor r11,r2,r2,ror #5
eor r11,r11,r2,ror #19
add r5,r5,r11,ror #6
add r1,r1,r5
eor r11,r6,r6,ror #11
eor r11,r11,r6,ror #20
add r5,r5,r11,ror #2
eor r10,r6,r7
and r12,r12,r10
eor r12,r12,r7
add r5,r5,r12
umaal r4,r9,r8,lr
and r9,r1,r2
bic r8,r3,r1
umaal r4,r9,r8,lr
eor r9,r1,r1,ror #5
eor r9,r9,r1,ror #19
add r4,r4,r9,ror #6
add r0,r0,r4
eor r9,r5,r5,ror #11
eor r9,r9,r5,ror #20
add r4,r4,r9,ror #2
eor r8,r5,r6
and r10,r10,r8
eor r10,r10,r6
add r4,r4,r10
ldr.w r9,.Lsha256_chain24b30
ldr r10,[sp,#136]
ldr.w r11,.Lsha256_chain24b31
ldr r12,[sp,#140]
umaal r3,r9,r10,lr
and r9,r0,r1
bic r10,r2,r0
umaal r3,r9,r10,lr
eor r9,r0,r0,ror #5
eor r9,r9,r0,ror #19
add r3,r3,r9,ror #6
add r7,r7,r3
eor r9,r4,r4,ror #11
eor r9,r9,r4,ror #20
add r3,r3,r9,ror #2
eor r10,r4,r5
and r8,r8,r10
eor r8,r8,r5
add r3,r3,r8
umaal r2,r11,r12,lr
and r11,r7,r0
bic r12,r1,r7
umaal r2,r11,r12,lr
eor r11,r7,r7,ror #5
eor r11,r11,r7,ror #19
add r2,r2,r11,ror #6
add r6,r6,r2
eor r11,r3,r3,ror #11
eor r11,r11,r3,ror #20
add r2,r2,r11,ror #2
eor r12,r3,r4
and r10,r10,r12
eor r10,r10,r4
add r2,r2,r10
ldr.w r11,.Lsha256_chain24b32
ldr r10,[sp,#144]
ldr.w r9,.Lsha256_chain24b33
ldr r8,[sp,#148]
umaal r1,r11,r10,lr
and r11,r6,r7
bic r10,r0,r6
umaal r1,r11,r10,lr
eor r11,r6,r6,ror #5
eor r11,r11,r6,ror #19
add r1,r1,r11,ror #6
add r5,r5,r1
eor r11,r2,r2,ror #11
eor r11,r11,r2,ror #20
add r1,r1,r11,ror #2
eor r10,r2,r3
and r12,r12,r10
eor r12,r12,r3
add r1,r1,r12
umaal r0,r9,r8,lr
and r9,r5,r6
bic r8,r7,r5
umaal r0,r9,r8,lr
eor r9,r5,r5,ror #5
eor r9,r9,r5,ror #19
add r0,r0,r9,ror #6
add r4,r4,r0
eor r9,r1,r1,ror #11
eor r9,r9,r1,ror #20
add r0,r0,r9,ror #2
eor r8,r1,r2
and r10,r10,r8
eor r10,r10,r2
add r0,r0,r10
ldr.w r9,.Lsha256_chain24b34
ldr r10,[sp,#152]
ldr.w r11,.Lsha256_chain24b35
ldr r12,[sp,#156]
umaal r7,r9,r10,lr
and r9,r4,r5
bic r10,r6,r4
umaal r7,r9,r10,lr
eor r9,r4,r4,ror #5
eor r9,r9,r4,ror #19
add r7,r7,r9,ror #6
add r3,r3,r7
eor r9,r0,r0,ror #11
eor r9,r9,r0,ror #20
add r7,r7,r9,ror #2
eor r10,r0,r1
and r8,r8,r10
eor r8,r8,r1
add r7,r7,r8
umaal r6,r11,r12,lr
and r11,r3,r4
bic r12,r5,r3
umaal r6,r11,r12,lr
eor r11,r3,r3,ror #5
eor r11,r11,r3,ror #19
add r6,r6,r11,ror #6
add r2,r2,r6
eor r11,r7,r7,ror #11
eor r11,r11,r7,ror #20
add r6,r6,r11,ror #2
eor r12,r7,r0
and r10,r10,r12
eor r10,r10,r0
add r6,r6,r10
ldr.w r11,.Lsha256_chain24b36
ldr r10,[sp,#160]
ldr.w r9,.Lsha256_chain24b37
ldr r8,[sp,#164]
umaal r5,r11,r10,lr
and r11,r2,r3
bic r10,r4,r2
umaal r5,r11,r10,lr
eor r11,r2,r2,ror #5
eor r11,r11,r2,ror #19
add r5,r5,r11,ror #6
add r1,r1,r5
eor r11,r6,r6,ror #11
eor r11,r11,r6,ror #20
add r5,r5,r11,ror #2
eor r10,r6,r7
and r12,r12,r10
eor r12,r12,r7
add r5,r5,r12
umaal r4,r9,r8,lr
and r9,r1,r2
bic r8,r3,r1
umaal r4,r9,r8,lr
eor r9,r1,r1,ror #5
eor r9,r9,r1,ror #19
add r4,r4,r9,ror #6
add r0,r0,r4
eor r9,r5,r5,ror #11
eor r9,r9,r5,ror #20
add r4,r4,r9,ror #2
eor r8,r5,r6
and r10,r10,r8
eor r10,r10,r6
add r4,r4,r10
ldr.w r9,.Lsha256_chain24b38
ldr r10,[sp,#168]
ldr.w r11,.Lsha256_chain24b39
ldr r12,[sp,#172]
umaal r3,r9,r10,lr
and r9,r0,r1
bic r10,r2,r0
umaal r3,r9,r10,lr
eor r9,r0,r0,ror #5
eor r9,r9,r0,ror #19
add r3,r3,r9,ror #6
add r7,r7,r3
eor r9,r4,r4,ror #11
eor r9,r9,r4,ror #20
add r3,r3,r9,ror #2
eor r10,r4,r5
and r8,r8,r10
eor r8,r8,r5
add r3,r3,r8
umaal r2,r11,r12,lr
and r11,r7,r0
bic r12,r1,r7
umaal r2,r11,r12,lr
eor r11,r7,r7,ror #5
eor r11,r11,r7,ror #19
add r2,r2,r11,ror #6
add r6,r6,r2
eor r11,r3,r3,ror #11
eor r11,r11,r3,ror #20
add r2,r2,r11,ror #2
eor r12,r3,r4
and r10,r10,r12
eor r10,r10,r4
add r2,r2,r10
ldr.w r11,.Lsha256_chain24b40
ldr r10,[sp,#176]
ldr.w r9,.Lsha256_chain24b41
ldr r8,[sp,#180]
umaal r1,r11,r10,lr
and r11,r6,r7
bic r10,r0,r6
umaal r1,r11,r10,lr
eor r11,r6,r6,ror #5
eor r11,r11,r6,ror #19
add r1,r1,r11,ror #6
add r5,r5,r1
eor r11,r2,r2,ror #11
eor r11,r11,r2,ror #20
add r1,r1,r11,ror #2
eor r10,r2,r3
and r12,r12,r10
eor r12,r12,r3
add r1,r1,r12
umaal r0,r9,r8,lr
and r9,r5,r6
bic r8,r7,r5
umaal r0,r9,r8,lr
eor r9,r5,r5,ror #5
eor r9,r9,r5,ror #19
add r0,r0,r9,ror #6
add r4,r4,r0
eor r9,r1,r1,ror #11
eor r9,r9,r1,ror #20
add r0,r0,r9,ror #2
eor r8,r1,r2
and r10,r10,r8
eor r10,r10,r2
add r0,r0,r10
ldr.w r9,.Lsha256_chain24b42
ldr r10,[sp,#184]
ldr.w r11,.Lsha256_chain24b43
ldr r12,[sp,#188]
umaal r7,r9,r10,lr
and r9,r4,r5
bic r10,r6,r4
umaal r7,r9,r10,lr
eor r9,r4,r4,ror #5
eor r9,r9,r4,ror #19
add r7,r7,r9,ror #6
add r3,r3,r7
eor r9,r0,r0,ror #11
eor r9,r9,r0,ror #20
add r7,r7,r9,ror #2
eor r10,r0,r1
and r8,r8,r10
eor r8,r8,r1
add r7,r7,r8
umaal r6,r11,r12,lr
and r11,r3,r4
bic r12,r5,r3
umaal r6,r11,r12,lr
eor r11,r3,r3,ror #5
eor r11,r11,r3,ror #19
add r6,r6,r11,ror #6
add r2,r2,r6
eor r11,r7,r7,ror #11
eor r11,r11,r7,ror #20
add r6,r6,r11,ror #2
eor r12,r7,r0
and r10,r10,r12
eor r10,r10,r0
add r6,r6,r10
ldr.w r11,.Lsha256_chain24b44
ldr r10,[sp,#192]
ldr.w r9,.Lsha256_chain24b45
ldr r8,[sp,#196]
umaal r5,r11,r10,lr
and r11,r2,r3
bic r10,r4,r2
umaal r5,r11,r10,lr
eor r11,r2,r2,ror #5
eor r11,r11,r2,ror #19
add r5,r5,r11,ror #6
add r1,r1,r5
eor r11,r6,r6,ror #11
eor r11,r11,r6,ror #20
add r5,r5,r11,ror #2
eor r10,r6,r7
and r12,r12,r10
eor r12,r12,r7
add r5,r5,r12
umaal r4,r9,r8,lr
and r9,r1,r2
bic r8,r3,r1
umaal r4,r9,r8,lr
eor r9,r1,r1,ror #5
eor r9,r9,r1,ror #19
add r4,r4,r9,ror #6
add r0,r0,r4
eor r9,r5,r5,ror #11
eor r9,r9,r5,ror #20
add r4,r4,r9,ror #2
eor r8,r5,r6
and r10,r10,r8
eor r10,r10,r6
add r4,r4,r10
ldr.w r9,.Lsha256_chain24b46
ldr r10,[sp,#200]
ldr.w r11,.Lsha256_chain24b47
ldr r12,[sp,#204]
umaal r3,r9,r10,lr
and r9,r0,r1
bic r10,r2,r0
umaal r3,r9,r10,lr
eor r9,r0,r0,ror #5
eor r9,r9,r0,ror #19
add r3,r3,r9,ror #6
add r7,r7,r3
eor r9,r4,r4,ror #11
eor r9,r9,r4,ror #20
add r3,r3,r9,ror #2
eor r10,r4,r5
and r8,r8,r10
eor r8,r8,r5
add r3,r3,r8
umaal r2,r11,r12,lr
and r11,r7,r0
bic r12,r1,r7
umaal r2,r11,r12,lr
eor r11,r7,r7,ror #5
eor r11,r11,r7,ror #19
add r2,r2,r11,ror #6
add r6,r6,r2
eor r11,r3,r3,ror #11
eor r11,r11,r3,ror #20
add r2,r2,r11,ror #2
eor r12,r3,r4
and r10,r10,r12
eor r10,r10,r4
add r2,r2,r10
ldr.w r11,.Lsha256_chain24b48
ldr r10,[sp,#208]
ldr.w r9,.Lsha256_chain24b49
ldr r8,[sp,#212]
umaal r1,r11,r10,lr
and r11,r6,r7
bic r10,r0,r6
umaal r1,r11,r10,lr
eor r11,r6,r6,ror #5
eor r11,r11,r6,ror #19
add r1,r1,r11,ror #6
add r5,r5,r1
eor r11,r2,r2,ror #11
eor r11,r11,r2,ror #20
add r1,r1,r11,ror #2
eor r10,r2,r3
and r12,r12,r10
eor r12,r12,r3
add r1,r1,r12
umaal r0,r9,r8,lr
and r9,r5,r6
bic r8,r7,r5
umaal r0,r9,r8,lr
eor r9,r5,r5,ror #5
eor r9,r9,r5,ror #19
add r0,r0,r9,ror #6
add r4,r4,r0
eor r9,r1,r1,ror #11
eor r9,r9,r1,ror #20
add r0,r0,r9,ror #2
eor r8,r1,r2
and r10,r10,r8
eor r10,r10,r2
add r0,r0,r10
ldr.w r9,.Lsha256_chain24b50
ldr r10,[sp,#216]
ldr.w r11,.Lsha256_chain24b51
ldr r12,[sp,#220]
umaal r7,r9,r10,lr
and r9,r4,r5
bic r10,r6,r4
umaal r7,r9,r10,lr
eor r9,r4,r4,ror #5
eor r9,r9,r4,ror #19
add r7,r7,r9,ror #6
add r3,r3,r7
eor r9,r0,r0,ror #11
eor r9,r9,r0,ror #20
add r7,r7,r9,ror #2
eor r10,r0,r1
and r8,r8,r10
eor r8,r8,r1
add r7,r7,r8
umaal r6,r11,r12,lr
and r11,r3,r4
bic r12,r5,r3
umaal r6,r11,r12,lr
eor r11,r3,r3,ror #5
eor r11,r11,r3,ror #19
add r6,r6,r11,ror #6
add r2,r2,r6
eor r11,r7,r7,ror #11
eor r11,r11,r7,ror #20
add r6,r6,r11,ror #2
eor r12,r7,r0
and r10,r10,r12
eor r10,r10,r0
add r6,r6,r10
ldr.w r11,.Lsha256_chain24b52
ldr r10,[sp,#224]
ldr.w r9,.Lsha256_chain24b53
ldr r8,[sp,#228]
umaal r5,r11,r10,lr
and r11,r2,r3
bic r10,r4,r2
umaal r5,r11,r10,lr
eor r11,r2,r2,ror #5
eor r11,r11,r2,ror #19
add r5,r5,r11,ror #6
add r1,r1,r5
eor r11,r6,r6,ror #11
eor r11,r11,r6,ror #20
add r5,r5,r11,ror #2
eor r10,r6,r7
and r12,r12,r10
eor r12,r12,r7
add r5,r5,r12
umaal r4,r9,r8,lr
and r9,r1,r2
bic r8,r3,r1
umaal r4,r9,r8,lr
eor r9,r1,r1,ror #5
eor r9,r9,r1,ror #19
add r4,r4,r9,ror #6
add r0,r0,r4
eor r9,r5,r5,ror #11
eor r9,r9,r5,ror #20
add r4,r4,r9,ror #2
eor r8,r5,r6
and r10,r10,r8
eor r10,r10,r6
add r4,r4,r10
ldr.w r9,.Lsha256_chain24b54
ldr r10,[sp,#232]
ldr.w r11,.Lsha256_chain24b55
ldr r12,[sp,#236]
umaal r3,r9,r10,lr
and r9,r0,r1
bic r10,r2,r0
umaal r3,r9,r10,lr
eor r9,r0,r0,ror #5
eor r9,r9,r0,ror #19
add r3,r3,r9,ror #6
add r7,r7,r3
eor r9,r4,r4,ror #11
eor r9,r9,r4,ror #20
add r3,r3,r9,ror #2
eor r10,r4,r5
and r8,r8,r10
eor r8,r8,r5
add r3,r3,r8
umaal r2,r11,r12,lr
and r11,r7,r0
bic r12,r1,r7
umaal r2,r11,r12,lr
eor r11,r7,r7,ror #5
eor r11,r11,r7,ror #19
add r2,r2,r11,ror #6
add r6,r6,r2
eor r11,r3,r3,ror #11
eor r11,r11,r3,ror #20
add r2,r2,r11,ror #2
eor r12,r3,r4
and r10,r10,r12
eor r10,r10,r4
add r2,r2,r10
ldr.w r11,.Lsha256_chain24b56
ldr r10,[sp,#240]
ldr.w r9,.Lsha256_chain24b57
ldr r8,[sp,#244]
umaal r1,r11,r10,lr
and r11,r6,r7
bic r10,r0,r6
umaal r1,r11,r10,lr
eor r11,r6,r6,ror #5
eor r11,r11,r6,ror #19
add r1,r1,r11,ror #6
add r5,r5,r1
eor r11,r2,r2,ror #11
eor r11,r11,r2,ror #20
add r1,r1,r11,ror #2
eor r10,r2,r3
and r12,r12,r10
eor r12,r12,r3
add r1,r1,r12
umaal r0,r9,r8,lr
and r9,r5,r6
bic r8,r7,r5
umaal r0,r9,r8,lr
eor r9,r5,r5,ror #5
eor r9,r9,r5,ror #19
add r0,r0,r9,ror #6
add r4,r4,r0
eor r9,r1,r1,ror #11
eor r9,r9,r1,ror #20
add r0,r0,r9,ror #2
eor r8,r1,r2
and r10,r10,r8
eor r10,r10,r2
add r0,r0,r10
ldr.w r9,.Lsha256_chain24b58
ldr r10,[sp,#248]
ldr.w r11,.Lsha256_chain24b59
ldr r12,[sp,#252]
umaal r7,r9,r10,lr
and r9,r4,r5
bic r10,r6,r4
umaal r7,r9,r10,lr
eor r9,r4,r4,ror #5
eor r9,r9,r4,ror #19
add r7,r7,r9,ror #6
add r3,r3,r7
eor r9,r0,r0,ror #11
eor r9,r9,r0,ror #20
add r7,r7,r9,ror #2
eor r10,r0,r1
and r8,r8,r10
eor r8,r8,r1
add r7,r7,r8
umaal r6,r11,r12,lr
and r11,r3,r4
bic r12,r5,r3
umaal r6,r11,r12,lr
eor r11,r3,r3,ror #5
eor r11,r11,r3,ror #19
add r6,r6,r11,ror #6
add r2,r2,r6
eor r11,r7,r7,ror #11
eor r11,r11,r7,ror #20
add r6,r6,r11,ror #2
eor r12,r7,r0
and r10,r10,r12
eor r10,r10,r0
add r6,r6,r10
ldr r12,[sp,#260]
ldr r8,[sp,#268]
ldr r4,[r12,#32]
ldr r5,[r12,#36]
ldr r11,[r12,#40]
ldr r10,[r12,#44]
ldr r9,[r12,#48]
ldr r12,[r12,#52]
subs r8,r8,#1
str r8,[sp,#268]
add r8,r6,r4
add r4,r2,r9
add r2,r0,r11
mov r0,r8
add r8,r7,r5
add r5,r3,r12
add r3,r1,r10
mov r1,r8
ldr r10,[sp,#264]
ldr r11,[sp,#260]
beq 2f
add r10,r10,#0x10000
str r10,[sp,#264]
b 1b
2:
ldr r12,[sp,#256]
add sp,#272
stm r12,{r0-r5}
pop {r4-r11,pc}
.align 2
.Lsha256_chain24b28: .word 0x27b70a85
.Lsha256_chain24b29: .word 0x2e1b2138
.Lsha256_chain24b30: .word 0x4d2c6dfc
.Lsha256_chain24b31: .word 0x53380d13
.Lsha256_chain24b32: .word 0x650a7354
.Lsha256_chain24b33: .word 0x766a0abb
.Lsha256_chain24b34: .word 0x81c2c92e
.Lsha256_chain24b35: .word 0x92722c85
.Lsha256_chain24b36: .word 0xa2bfe8a1
.Lsha256_chain24b37: .word 0xa81a664b
.Lsha256_chain24b38: .word 0xc24b8b70
.Lsha256_chain24b39: .word 0xc76c51a3
.Lsha256_chain24b40: .word 0xd192e819
.Lsha256_chain24b41: .word 0xd6990624
.Lsha256_chain24b42: .word 0xf40e3585
.Lsha256_chain24b43: .word 0x106aa070
.Lsha256_chain24b44: .word 0x19a4c116
.Lsha256_chain24b45: .word 0x1e376c08
.Lsha256_chain24b46: .word 0x2748774c
.Lsha256_chain24b47: .word 0x34b0bcb5
.Lsha256_chain24b48: .word 0x391c0cb3
.Lsha256_chain24b49: .word 0x4ed8aa4a
.Lsha256_chain24b50: .word 0x5b9cca4f
.Lsha256_chain24b51: .word 0x682e6ff3
.Lsha256_chain24b52: .word 0x748f82ee
.Lsha256_chain24b53: .word 0x78a5636f
.Lsha256_chain24b54: .word 0x84c87814
.Lsha256_chain24b55: .word 0x8cc70208
.Lsha256_chain24b56: .word 0x90befffa
.Lsha256_chain24b57: .word 0xa4506ceb
.Lsha256_chain24b58: .word 0xbef9a3f7
.Lsha256_chain24b59: .word 0xc67178f2
.size sha256_chain24,.-sha256_chain24
