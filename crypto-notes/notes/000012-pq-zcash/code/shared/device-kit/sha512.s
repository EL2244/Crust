// written by sha512_asm.py
.syntax unified
.thumb
.fpu fpv4-sp-d16
.section .text.sha512_block,"ax"
.global sha512_block
.type sha512_block,%function
.thumb_func
.align 2
sha512_block:
push {r0,r1,r4-r11,lr}
sub sp,#640
mov r12,sp
ldm r2!,{r3-r10}
stm r12!,{r3-r10}
ldm r2!,{r3-r10}
stm r12!,{r3-r10}
ldm r2!,{r3-r10}
stm r12!,{r3-r10}
ldm r2!,{r3-r10}
stm r12!,{r3-r10}
mov r12,sp
ldr lr,=sha512_k
ldr r0,[sp,#0]
ldr r1,[sp,#4]
ldr r4,[sp,#112]
ldr r5,[sp,#116]
ldr r6,[sp,#120]
ldr r7,[sp,#124]
1:
ldr r10,[lr,#0]
ldr r11,[lr,#4]
ldr r8,[r12,#72]
ldr r9,[r12,#76]
ldr r2,[r12,#8]
ldr r3,[r12,#12]
adds r11,r1
adc r10,r0
adds r1,r9
adc r0,r8
lsr r8,r2,#1
eor r8,r8,r3,lsl #31
eor r8,r8,r2,lsr #8
eor r8,r8,r3,lsl #24
eor r8,r8,r2,lsr #7
lsr r9,r3,#1
eor r9,r9,r2,lsl #31
eor r9,r9,r3,lsr #8
eor r9,r9,r2,lsl #24
eor r9,r9,r3,lsr #7
eor r9,r9,r2,lsl #25
adds r1,r9
adc r0,r8
lsr r8,r4,#19
eor r8,r8,r5,lsl #13
eor r8,r8,r5,lsr #29
eor r8,r8,r4,lsl #3
eor r8,r8,r4,lsr #6
lsr r9,r5,#19
eor r9,r9,r4,lsl #13
eor r9,r9,r4,lsr #29
eor r9,r9,r5,lsl #3
eor r9,r9,r5,lsr #6
eor r9,r9,r4,lsl #26
adds r1,r9
adc r0,r8
str r10,[r12,#0]
str r11,[r12,#4]
str r0,[r12,#128]
str r1,[r12,#132]
ldr r10,[lr,#8]
ldr r11,[lr,#12]
ldr r8,[r12,#80]
ldr r9,[r12,#84]
ldr r4,[r12,#16]
ldr r5,[r12,#20]
adds r11,r3
adc r10,r2
adds r3,r9
adc r2,r8
lsr r8,r4,#1
eor r8,r8,r5,lsl #31
eor r8,r8,r4,lsr #8
eor r8,r8,r5,lsl #24
eor r8,r8,r4,lsr #7
lsr r9,r5,#1
eor r9,r9,r4,lsl #31
eor r9,r9,r5,lsr #8
eor r9,r9,r4,lsl #24
eor r9,r9,r5,lsr #7
eor r9,r9,r4,lsl #25
adds r3,r9
adc r2,r8
lsr r8,r6,#19
eor r8,r8,r7,lsl #13
eor r8,r8,r7,lsr #29
eor r8,r8,r6,lsl #3
eor r8,r8,r6,lsr #6
lsr r9,r7,#19
eor r9,r9,r6,lsl #13
eor r9,r9,r6,lsr #29
eor r9,r9,r7,lsl #3
eor r9,r9,r7,lsr #6
eor r9,r9,r6,lsl #26
adds r3,r9
adc r2,r8
str r10,[r12,#8]
str r11,[r12,#12]
str r2,[r12,#136]
str r3,[r12,#140]
ldr r10,[lr,#16]
ldr r11,[lr,#20]
ldr r8,[r12,#88]
ldr r9,[r12,#92]
ldr r6,[r12,#24]
ldr r7,[r12,#28]
adds r11,r5
adc r10,r4
adds r5,r9
adc r4,r8
lsr r8,r6,#1
eor r8,r8,r7,lsl #31
eor r8,r8,r6,lsr #8
eor r8,r8,r7,lsl #24
eor r8,r8,r6,lsr #7
lsr r9,r7,#1
eor r9,r9,r6,lsl #31
eor r9,r9,r7,lsr #8
eor r9,r9,r6,lsl #24
eor r9,r9,r7,lsr #7
eor r9,r9,r6,lsl #25
adds r5,r9
adc r4,r8
lsr r8,r0,#19
eor r8,r8,r1,lsl #13
eor r8,r8,r1,lsr #29
eor r8,r8,r0,lsl #3
eor r8,r8,r0,lsr #6
lsr r9,r1,#19
eor r9,r9,r0,lsl #13
eor r9,r9,r0,lsr #29
eor r9,r9,r1,lsl #3
eor r9,r9,r1,lsr #6
eor r9,r9,r0,lsl #26
adds r5,r9
adc r4,r8
str r10,[r12,#16]
str r11,[r12,#20]
str r4,[r12,#144]
str r5,[r12,#148]
ldr r10,[lr,#24]
ldr r11,[lr,#28]
ldr r8,[r12,#96]
ldr r9,[r12,#100]
ldr r0,[r12,#32]
ldr r1,[r12,#36]
adds r11,r7
adc r10,r6
adds r7,r9
adc r6,r8
lsr r8,r0,#1
eor r8,r8,r1,lsl #31
eor r8,r8,r0,lsr #8
eor r8,r8,r1,lsl #24
eor r8,r8,r0,lsr #7
lsr r9,r1,#1
eor r9,r9,r0,lsl #31
eor r9,r9,r1,lsr #8
eor r9,r9,r0,lsl #24
eor r9,r9,r1,lsr #7
eor r9,r9,r0,lsl #25
adds r7,r9
adc r6,r8
lsr r8,r2,#19
eor r8,r8,r3,lsl #13
eor r8,r8,r3,lsr #29
eor r8,r8,r2,lsl #3
eor r8,r8,r2,lsr #6
lsr r9,r3,#19
eor r9,r9,r2,lsl #13
eor r9,r9,r2,lsr #29
eor r9,r9,r3,lsl #3
eor r9,r9,r3,lsr #6
eor r9,r9,r2,lsl #26
adds r7,r9
adc r6,r8
str r10,[r12,#24]
str r11,[r12,#28]
str r6,[r12,#152]
str r7,[r12,#156]
add lr,#32
add r12,#32
sub r8,r12,#512
cmp sp,r8
bne 1b
ldm r12,{r0-r3}
ldm lr!,{r4-r7}
adds r1,r5
adc r0,r4
adds r3,r7
adc r2,r6
stm r12!,{r0-r3}
ldm r12,{r0-r3}
ldm lr!,{r4-r7}
adds r1,r5
adc r0,r4
adds r3,r7
adc r2,r6
stm r12!,{r0-r3}
ldm r12,{r0-r3}
ldm lr!,{r4-r7}
adds r1,r5
adc r0,r4
adds r3,r7
adc r2,r6
stm r12!,{r0-r3}
ldm r12,{r0-r3}
ldm lr!,{r4-r7}
adds r1,r5
adc r0,r4
adds r3,r7
adc r2,r6
stm r12!,{r0-r3}
ldm r12,{r0-r3}
ldm lr!,{r4-r7}
adds r1,r5
adc r0,r4
adds r3,r7
adc r2,r6
stm r12!,{r0-r3}
ldm r12,{r0-r3}
ldm lr!,{r4-r7}
adds r1,r5
adc r0,r4
adds r3,r7
adc r2,r6
stm r12!,{r0-r3}
ldm r12,{r0-r3}
ldm lr!,{r4-r7}
adds r1,r5
adc r0,r4
adds r3,r7
adc r2,r6
stm r12!,{r0-r3}
ldm r12,{r0-r3}
ldm lr!,{r4-r7}
adds r1,r5
adc r0,r4
adds r3,r7
adc r2,r6
stm r12!,{r0-r3}
vmov s8,r12
ldr r12,[sp,#644]
add lr,r12,#16
vldm lr,{d0,d1}
add lr,#32
vldm lr,{d2,d3}
ldm r12,{r0-r5}
eor r4,r4,r2
eor r5,r5,r3
add r12,#32
ldm r12,{r6-r9}
2:
vmov r12,lr,d2
vmov r10,r11,d3
vmov d3,r8,r9
and r8,r8,r6
and r9,r9,r7
bic r12,r12,r6
bic lr,lr,r7
eor r8,r8,r12
eor r9,r9,lr
adds r11,r9
adc r10,r8
ldrd r12,lr,[sp],#8
adds r11,lr
adc r10,r12
lsr r12,r6,#14
eor r12,r12,r7,lsl #18
eor r12,r12,r6,lsr #18
eor r12,r12,r7,lsl #14
eor r12,r12,r7,lsr #9
eor r12,r12,r6,lsl #23
lsr lr,r7,#14
eor lr,lr,r6,lsl #18
eor lr,lr,r7,lsr #18
eor lr,lr,r6,lsl #14
eor lr,lr,r6,lsr #9
eor lr,lr,r7,lsl #23
adds r11,lr
adc r10,r12
vmov r8,r9,d1
vmov d1,r2,r3
adds r9,r11
adc r8,r10
lsr r12,r0,#28
eor r12,r12,r1,lsl #4
eor r12,r12,r1,lsr #2
eor r12,r12,r0,lsl #30
eor r12,r12,r1,lsr #7
eor r12,r12,r0,lsl #25
lsr lr,r1,#28
eor lr,lr,r0,lsl #4
eor lr,lr,r0,lsr #2
eor lr,lr,r1,lsl #30
eor lr,lr,r0,lsr #7
eor lr,lr,r1,lsl #25
adds r11,lr
adc r10,r12
eor r12,r0,r2
eor lr,r1,r3
and r4,r4,r12
and r5,r5,lr
eor r4,r4,r2
eor r5,r5,r3
adds r11,r5
adc r10,r4
vmov r2,r3,d3
vmov r4,r5,d2
vmov d2,r6,r7
and r6,r6,r8
and r7,r7,r9
bic r2,r2,r8
bic r3,r3,r9
eor r6,r6,r2
eor r7,r7,r3
adds r5,r7
adc r4,r6
ldrd r2,r3,[sp],#8
adds r5,r3
adc r4,r2
lsr r2,r8,#14
eor r2,r2,r9,lsl #18
eor r2,r2,r8,lsr #18
eor r2,r2,r9,lsl #14
eor r2,r2,r9,lsr #9
eor r2,r2,r8,lsl #23
lsr r3,r9,#14
eor r3,r3,r8,lsl #18
eor r3,r3,r9,lsr #18
eor r3,r3,r8,lsl #14
eor r3,r3,r8,lsr #9
eor r3,r3,r9,lsl #23
adds r5,r3
adc r4,r2
vmov r6,r7,d0
vmov d0,r0,r1
adds r7,r5
adc r6,r4
lsr r2,r10,#28
eor r2,r2,r11,lsl #4
eor r2,r2,r11,lsr #2
eor r2,r2,r10,lsl #30
eor r2,r2,r11,lsr #7
eor r2,r2,r10,lsl #25
lsr r3,r11,#28
eor r3,r3,r10,lsl #4
eor r3,r3,r10,lsr #2
eor r3,r3,r11,lsl #30
eor r3,r3,r10,lsr #7
eor r3,r3,r11,lsl #25
adds r5,r3
adc r4,r2
eor r2,r10,r0
eor r3,r11,r1
and r12,r12,r2
and lr,lr,r3
eor r12,r12,r0
eor lr,lr,r1
adds r5,lr
adc r4,r12
vmov r0,r1,d2
vmov r12,lr,d3
vmov d3,r8,r9
and r8,r8,r6
and r9,r9,r7
bic r0,r0,r6
bic r1,r1,r7
eor r8,r8,r0
eor r9,r9,r1
adds lr,r9
adc r12,r8
ldrd r0,r1,[sp],#8
adds lr,r1
adc r12,r0
lsr r0,r6,#14
eor r0,r0,r7,lsl #18
eor r0,r0,r6,lsr #18
eor r0,r0,r7,lsl #14
eor r0,r0,r7,lsr #9
eor r0,r0,r6,lsl #23
lsr r1,r7,#14
eor r1,r1,r6,lsl #18
eor r1,r1,r7,lsr #18
eor r1,r1,r6,lsl #14
eor r1,r1,r6,lsr #9
eor r1,r1,r7,lsl #23
adds lr,r1
adc r12,r0
vmov r8,r9,d1
vmov d1,r10,r11
adds r9,lr
adc r8,r12
lsr r0,r4,#28
eor r0,r0,r5,lsl #4
eor r0,r0,r5,lsr #2
eor r0,r0,r4,lsl #30
eor r0,r0,r5,lsr #7
eor r0,r0,r4,lsl #25
lsr r1,r5,#28
eor r1,r1,r4,lsl #4
eor r1,r1,r4,lsr #2
eor r1,r1,r5,lsl #30
eor r1,r1,r4,lsr #7
eor r1,r1,r5,lsl #25
adds lr,r1
adc r12,r0
eor r0,r4,r10
eor r1,r5,r11
and r2,r2,r0
and r3,r3,r1
eor r2,r2,r10
eor r3,r3,r11
adds lr,r3
adc r12,r2
vmov r10,r11,d3
vmov r2,r3,d2
vmov d2,r6,r7
and r6,r6,r8
and r7,r7,r9
bic r10,r10,r8
bic r11,r11,r9
eor r6,r6,r10
eor r7,r7,r11
adds r3,r7
adc r2,r6
ldrd r10,r11,[sp],#8
adds r3,r11
adc r2,r10
lsr r10,r8,#14
eor r10,r10,r9,lsl #18
eor r10,r10,r8,lsr #18
eor r10,r10,r9,lsl #14
eor r10,r10,r9,lsr #9
eor r10,r10,r8,lsl #23
lsr r11,r9,#14
eor r11,r11,r8,lsl #18
eor r11,r11,r9,lsr #18
eor r11,r11,r8,lsl #14
eor r11,r11,r8,lsr #9
eor r11,r11,r9,lsl #23
adds r3,r11
adc r2,r10
vmov r6,r7,d0
vmov d0,r4,r5
adds r7,r3
adc r6,r2
lsr r10,r12,#28
eor r10,r10,lr,lsl #4
eor r10,r10,lr,lsr #2
eor r10,r10,r12,lsl #30
eor r10,r10,lr,lsr #7
eor r10,r10,r12,lsl #25
lsr r11,lr,#28
eor r11,r11,r12,lsl #4
eor r11,r11,r12,lsr #2
eor r11,r11,lr,lsl #30
eor r11,r11,r12,lsr #7
eor r11,r11,lr,lsl #25
adds r3,r11
adc r2,r10
eor r10,r12,r4
eor r11,lr,r5
and r0,r0,r10
and r1,r1,r11
eor r0,r0,r4
eor r1,r1,r5
adds r3,r1
adc r2,r0
vmov r4,r5,d2
vmov r0,r1,d3
vmov d3,r8,r9
and r8,r8,r6
and r9,r9,r7
bic r4,r4,r6
bic r5,r5,r7
eor r8,r8,r4
eor r9,r9,r5
adds r1,r9
adc r0,r8
ldrd r4,r5,[sp],#8
adds r1,r5
adc r0,r4
lsr r4,r6,#14
eor r4,r4,r7,lsl #18
eor r4,r4,r6,lsr #18
eor r4,r4,r7,lsl #14
eor r4,r4,r7,lsr #9
eor r4,r4,r6,lsl #23
lsr r5,r7,#14
eor r5,r5,r6,lsl #18
eor r5,r5,r7,lsr #18
eor r5,r5,r6,lsl #14
eor r5,r5,r6,lsr #9
eor r5,r5,r7,lsl #23
adds r1,r5
adc r0,r4
vmov r8,r9,d1
vmov d1,r12,lr
adds r9,r1
adc r8,r0
lsr r4,r2,#28
eor r4,r4,r3,lsl #4
eor r4,r4,r3,lsr #2
eor r4,r4,r2,lsl #30
eor r4,r4,r3,lsr #7
eor r4,r4,r2,lsl #25
lsr r5,r3,#28
eor r5,r5,r2,lsl #4
eor r5,r5,r2,lsr #2
eor r5,r5,r3,lsl #30
eor r5,r5,r2,lsr #7
eor r5,r5,r3,lsl #25
adds r1,r5
adc r0,r4
eor r4,r2,r12
eor r5,r3,lr
and r10,r10,r4
and r11,r11,r5
eor r10,r10,r12
eor r11,r11,lr
adds r1,r11
adc r0,r10
vmov r12,lr,d3
vmov r10,r11,d2
vmov d2,r6,r7
and r6,r6,r8
and r7,r7,r9
bic r12,r12,r8
bic lr,lr,r9
eor r6,r6,r12
eor r7,r7,lr
adds r11,r7
adc r10,r6
ldrd r12,lr,[sp],#8
adds r11,lr
adc r10,r12
lsr r12,r8,#14
eor r12,r12,r9,lsl #18
eor r12,r12,r8,lsr #18
eor r12,r12,r9,lsl #14
eor r12,r12,r9,lsr #9
eor r12,r12,r8,lsl #23
lsr lr,r9,#14
eor lr,lr,r8,lsl #18
eor lr,lr,r9,lsr #18
eor lr,lr,r8,lsl #14
eor lr,lr,r8,lsr #9
eor lr,lr,r9,lsl #23
adds r11,lr
adc r10,r12
vmov r6,r7,d0
vmov d0,r2,r3
adds r7,r11
adc r6,r10
lsr r12,r0,#28
eor r12,r12,r1,lsl #4
eor r12,r12,r1,lsr #2
eor r12,r12,r0,lsl #30
eor r12,r12,r1,lsr #7
eor r12,r12,r0,lsl #25
lsr lr,r1,#28
eor lr,lr,r0,lsl #4
eor lr,lr,r0,lsr #2
eor lr,lr,r1,lsl #30
eor lr,lr,r0,lsr #7
eor lr,lr,r1,lsl #25
adds r11,lr
adc r10,r12
eor r12,r0,r2
eor lr,r1,r3
and r4,r4,r12
and r5,r5,lr
eor r4,r4,r2
eor r5,r5,r3
adds r11,r5
adc r10,r4
vmov r2,r3,d2
vmov r4,r5,d3
vmov d3,r8,r9
and r8,r8,r6
and r9,r9,r7
bic r2,r2,r6
bic r3,r3,r7
eor r8,r8,r2
eor r9,r9,r3
adds r5,r9
adc r4,r8
ldrd r2,r3,[sp],#8
adds r5,r3
adc r4,r2
lsr r2,r6,#14
eor r2,r2,r7,lsl #18
eor r2,r2,r6,lsr #18
eor r2,r2,r7,lsl #14
eor r2,r2,r7,lsr #9
eor r2,r2,r6,lsl #23
lsr r3,r7,#14
eor r3,r3,r6,lsl #18
eor r3,r3,r7,lsr #18
eor r3,r3,r6,lsl #14
eor r3,r3,r6,lsr #9
eor r3,r3,r7,lsl #23
adds r5,r3
adc r4,r2
vmov r8,r9,d1
vmov d1,r0,r1
adds r9,r5
adc r8,r4
lsr r2,r10,#28
eor r2,r2,r11,lsl #4
eor r2,r2,r11,lsr #2
eor r2,r2,r10,lsl #30
eor r2,r2,r11,lsr #7
eor r2,r2,r10,lsl #25
lsr r3,r11,#28
eor r3,r3,r10,lsl #4
eor r3,r3,r10,lsr #2
eor r3,r3,r11,lsl #30
eor r3,r3,r10,lsr #7
eor r3,r3,r11,lsl #25
adds r5,r3
adc r4,r2
eor r2,r10,r0
eor r3,r11,r1
and r12,r12,r2
and lr,lr,r3
eor r12,r12,r0
eor lr,lr,r1
adds r5,lr
adc r4,r12
vmov r0,r1,d3
vmov r12,lr,d2
vmov d2,r6,r7
and r6,r6,r8
and r7,r7,r9
bic r0,r0,r8
bic r1,r1,r9
eor r6,r6,r0
eor r7,r7,r1
adds lr,r7
adc r12,r6
ldrd r0,r1,[sp],#8
adds lr,r1
adc r12,r0
lsr r0,r8,#14
eor r0,r0,r9,lsl #18
eor r0,r0,r8,lsr #18
eor r0,r0,r9,lsl #14
eor r0,r0,r9,lsr #9
eor r0,r0,r8,lsl #23
lsr r1,r9,#14
eor r1,r1,r8,lsl #18
eor r1,r1,r9,lsr #18
eor r1,r1,r8,lsl #14
eor r1,r1,r8,lsr #9
eor r1,r1,r9,lsl #23
adds lr,r1
adc r12,r0
vmov r6,r7,d0
vmov d0,r10,r11
adds r7,lr
adc r6,r12
lsr r0,r4,#28
eor r0,r0,r5,lsl #4
eor r0,r0,r5,lsr #2
eor r0,r0,r4,lsl #30
eor r0,r0,r5,lsr #7
eor r0,r0,r4,lsl #25
lsr r1,r5,#28
eor r1,r1,r4,lsl #4
eor r1,r1,r4,lsr #2
eor r1,r1,r5,lsl #30
eor r1,r1,r4,lsr #7
eor r1,r1,r5,lsl #25
adds lr,r1
adc r12,r0
eor r0,r4,r10
eor r1,r5,r11
and r2,r2,r0
and r3,r3,r1
eor r2,r2,r10
eor r3,r3,r11
adds lr,r3
adc r12,r2
vmov r10,r11,d2
vmov r2,r3,d3
vmov d3,r8,r9
and r8,r8,r6
and r9,r9,r7
bic r10,r10,r6
bic r11,r11,r7
eor r8,r8,r10
eor r9,r9,r11
adds r3,r9
adc r2,r8
ldrd r10,r11,[sp],#8
adds r3,r11
adc r2,r10
lsr r10,r6,#14
eor r10,r10,r7,lsl #18
eor r10,r10,r6,lsr #18
eor r10,r10,r7,lsl #14
eor r10,r10,r7,lsr #9
eor r10,r10,r6,lsl #23
lsr r11,r7,#14
eor r11,r11,r6,lsl #18
eor r11,r11,r7,lsr #18
eor r11,r11,r6,lsl #14
eor r11,r11,r6,lsr #9
eor r11,r11,r7,lsl #23
adds r3,r11
adc r2,r10
vmov r8,r9,d1
vmov d1,r4,r5
adds r9,r3
adc r8,r2
lsr r10,r12,#28
eor r10,r10,lr,lsl #4
eor r10,r10,lr,lsr #2
eor r10,r10,r12,lsl #30
eor r10,r10,lr,lsr #7
eor r10,r10,r12,lsl #25
lsr r11,lr,#28
eor r11,r11,r12,lsl #4
eor r11,r11,r12,lsr #2
eor r11,r11,lr,lsl #30
eor r11,r11,r12,lsr #7
eor r11,r11,lr,lsl #25
adds r3,r11
adc r2,r10
eor r10,r12,r4
eor r11,lr,r5
and r0,r0,r10
and r1,r1,r11
eor r0,r0,r4
eor r1,r1,r5
adds r3,r1
adc r2,r0
vmov r4,r5,d3
vmov r0,r1,d2
vmov d2,r6,r7
and r6,r6,r8
and r7,r7,r9
bic r4,r4,r8
bic r5,r5,r9
eor r6,r6,r4
eor r7,r7,r5
adds r1,r7
adc r0,r6
ldrd r4,r5,[sp],#8
adds r1,r5
adc r0,r4
lsr r4,r8,#14
eor r4,r4,r9,lsl #18
eor r4,r4,r8,lsr #18
eor r4,r4,r9,lsl #14
eor r4,r4,r9,lsr #9
eor r4,r4,r8,lsl #23
lsr r5,r9,#14
eor r5,r5,r8,lsl #18
eor r5,r5,r9,lsr #18
eor r5,r5,r8,lsl #14
eor r5,r5,r8,lsr #9
eor r5,r5,r9,lsl #23
adds r1,r5
adc r0,r4
vmov r6,r7,d0
vmov d0,r12,lr
adds r7,r1
adc r6,r0
lsr r4,r2,#28
eor r4,r4,r3,lsl #4
eor r4,r4,r3,lsr #2
eor r4,r4,r2,lsl #30
eor r4,r4,r3,lsr #7
eor r4,r4,r2,lsl #25
lsr r5,r3,#28
eor r5,r5,r2,lsl #4
eor r5,r5,r2,lsr #2
eor r5,r5,r3,lsl #30
eor r5,r5,r2,lsr #7
eor r5,r5,r3,lsl #25
adds r1,r5
adc r0,r4
eor r4,r2,r12
eor r5,r3,lr
and r10,r10,r4
and r11,r11,r5
eor r10,r10,r12
eor r11,r11,lr
adds r1,r11
adc r0,r10
vmov r12,s8
cmp sp,r12
bne 2b
pop {r12,lr}
vmov r4,r5,d0
vmov r10,r11,d1
vmov d0,r6,r7
vmov d1,r8,r9
ldrd r6,r7,[lr],#8
adds r1,r7
adc r0,r6
ldrd r6,r7,[lr],#8
adds r3,r7
adc r2,r6
ldrd r6,r7,[lr],#8
adds r5,r7
adc r4,r6
ldrd r6,r7,[lr],#8
adds r11,r7
adc r10,r6
stm r12!,{r0-r5,r10,r11}
vmov r0,r1,d0
vmov r2,r3,d1
vmov r4,r5,d2
vmov r6,r7,d3
ldrd r8,r9,[lr],#8
adds r1,r9
adc r0,r8
ldrd r8,r9,[lr],#8
adds r3,r9
adc r2,r8
ldrd r8,r9,[lr],#8
adds r5,r9
adc r4,r8
ldrd r8,r9,[lr],#8
adds r7,r9
adc r6,r8
stm r12,{r0-r7}
pop {r4-r11,pc}
.ltorg
.section .rodata.sha512_k,"a"
.align 2
sha512_k:
.word 0x428a2f98,0xd728ae22
.word 0x71374491,0x23ef65cd
.word 0xb5c0fbcf,0xec4d3b2f
.word 0xe9b5dba5,0x8189dbbc
.word 0x3956c25b,0xf348b538
.word 0x59f111f1,0xb605d019
.word 0x923f82a4,0xaf194f9b
.word 0xab1c5ed5,0xda6d8118
.word 0xd807aa98,0xa3030242
.word 0x12835b01,0x45706fbe
.word 0x243185be,0x4ee4b28c
.word 0x550c7dc3,0xd5ffb4e2
.word 0x72be5d74,0xf27b896f
.word 0x80deb1fe,0x3b1696b1
.word 0x9bdc06a7,0x25c71235
.word 0xc19bf174,0xcf692694
.word 0xe49b69c1,0x9ef14ad2
.word 0xefbe4786,0x384f25e3
.word 0x0fc19dc6,0x8b8cd5b5
.word 0x240ca1cc,0x77ac9c65
.word 0x2de92c6f,0x592b0275
.word 0x4a7484aa,0x6ea6e483
.word 0x5cb0a9dc,0xbd41fbd4
.word 0x76f988da,0x831153b5
.word 0x983e5152,0xee66dfab
.word 0xa831c66d,0x2db43210
.word 0xb00327c8,0x98fb213f
.word 0xbf597fc7,0xbeef0ee4
.word 0xc6e00bf3,0x3da88fc2
.word 0xd5a79147,0x930aa725
.word 0x06ca6351,0xe003826f
.word 0x14292967,0x0a0e6e70
.word 0x27b70a85,0x46d22ffc
.word 0x2e1b2138,0x5c26c926
.word 0x4d2c6dfc,0x5ac42aed
.word 0x53380d13,0x9d95b3df
.word 0x650a7354,0x8baf63de
.word 0x766a0abb,0x3c77b2a8
.word 0x81c2c92e,0x47edaee6
.word 0x92722c85,0x1482353b
.word 0xa2bfe8a1,0x4cf10364
.word 0xa81a664b,0xbc423001
.word 0xc24b8b70,0xd0f89791
.word 0xc76c51a3,0x0654be30
.word 0xd192e819,0xd6ef5218
.word 0xd6990624,0x5565a910
.word 0xf40e3585,0x5771202a
.word 0x106aa070,0x32bbd1b8
.word 0x19a4c116,0xb8d2d0c8
.word 0x1e376c08,0x5141ab53
.word 0x2748774c,0xdf8eeb99
.word 0x34b0bcb5,0xe19b48a8
.word 0x391c0cb3,0xc5c95a63
.word 0x4ed8aa4a,0xe3418acb
.word 0x5b9cca4f,0x7763e373
.word 0x682e6ff3,0xd6b2b8a3
.word 0x748f82ee,0x5defb2fc
.word 0x78a5636f,0x43172f60
.word 0x84c87814,0xa1f0ab72
.word 0x8cc70208,0x1a6439ec
.word 0x90befffa,0x23631e28
.word 0xa4506ceb,0xde82bde9
.word 0xbef9a3f7,0xb2c67915
.word 0xc67178f2,0xe372532b
.word 0xca273ece,0xea26619c
.word 0xd186b8c7,0x21c0c207
.word 0xeada7dd6,0xcde0eb1e
.word 0xf57d4f7f,0xee6ed178
.word 0x06f067aa,0x72176fba
.word 0x0a637dc5,0xa2c898a6
.word 0x113f9804,0xbef90dae
.word 0x1b710b35,0x131c471b
.word 0x28db77f5,0x23047d84
.word 0x32caab7b,0x40c72493
.word 0x3c9ebe0a,0x15c9bebc
.word 0x431d67c4,0x9c100d4c
.word 0x4cc5d4be,0xcb3e42b6
.word 0x597f299c,0xfc657e2a
.word 0x5fcb6fab,0x3ad6faec
.word 0x6c44198c,0x4a475817
