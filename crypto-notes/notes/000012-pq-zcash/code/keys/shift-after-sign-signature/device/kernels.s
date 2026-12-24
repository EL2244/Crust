// written by kernels.py
.syntax unified
.thumb
.fpu fpv4-sp-d16
.section .text.row128,"ax"
.global row128
.type row128,%function
.thumb_func
.align 2
row128:
push {r4-r11,lr}
ldr r12,=8380417
ldr lr,=4236238847
add r2,r1,#4096
add r3,r1,#1024
1:
ldr r6,[r0,#0]
ldr r7,[r1,#0]
ldr r8,[r0,#4]
ldr r9,[r1,#4]
ldr r10,[r0,#8]
ldr r11,[r1,#1024]
smull r4,r5,r6,r7
smlal r4,r5,r8,r9
smlal r4,r5,r10,r11
ldr r6,[r0,#12]
ldr r7,[r1,#1028]
ldr r8,[r0,#16]
ldr r9,[r1,#2048]
ldr r10,[r0,#20]
ldr r11,[r1,#2052]
smlal r4,r5,r6,r7
smlal r4,r5,r8,r9
smlal r4,r5,r10,r11
ldr r6,[r0,#24]
ldr r7,[r1,#3072]
ldr r8,[r0,#28]
ldr r9,[r1,#3076]
ldr r10,[r0,#32]
ldr r11,[r2,#0]
smlal r4,r5,r6,r7
smlal r4,r5,r8,r9
smlal r4,r5,r10,r11
ldr r6,[r0,#36]
ldr r7,[r2,#4]
smlal r4,r5,r6,r7
mul r6,r4,lr
smlal r4,r5,r6,r12
str r5,[r2,#1024]
ldr r6,[r0,#40]
ldr r7,[r1,#0]
ldr r8,[r0,#44]
ldr r9,[r1,#4]
ldr r10,[r0,#48]
ldr r11,[r1,#1024]
smull r4,r5,r6,r7
smlal r4,r5,r8,r9
smlal r4,r5,r10,r11
ldr r6,[r0,#52]
ldr r7,[r1,#1028]
ldr r8,[r0,#56]
ldr r9,[r1,#2048]
ldr r10,[r0,#60]
ldr r11,[r1,#2052]
smlal r4,r5,r6,r7
smlal r4,r5,r8,r9
smlal r4,r5,r10,r11
ldr r6,[r0,#64]
ldr r7,[r1,#3072]
ldr r8,[r0,#68]
ldr r9,[r1,#3076]
ldr r10,[r0,#72]
ldr r11,[r2,#0]
smlal r4,r5,r6,r7
smlal r4,r5,r8,r9
smlal r4,r5,r10,r11
ldr r6,[r0,#76]
ldr r7,[r2,#4]
smlal r4,r5,r6,r7
mul r6,r4,lr
smlal r4,r5,r6,r12
str r5,[r2,#1028]
add r0,#80
add r2,#8
add r1,#8
cmp r1,r3
bne 1b
pop {r4-r11,pc}
.ltorg
.section .text.row128_2,"ax"
.global row128_2
.type row128_2,%function
.thumb_func
.align 2
row128_2:
push {r4-r11,lr}
ldr r12,=8383489
ldr lr,=3203394559
add r2,r1,#4096
add r3,r1,#1024
1:
ldr r6,[r0,#0]
ldr r7,[r1,#0]
ldr r8,[r0,#4]
ldr r9,[r1,#4]
ldr r10,[r0,#8]
ldr r11,[r1,#1024]
smull r4,r5,r6,r7
smlal r4,r5,r8,r9
smlal r4,r5,r10,r11
ldr r6,[r0,#12]
ldr r7,[r1,#1028]
ldr r8,[r0,#16]
ldr r9,[r1,#2048]
ldr r10,[r0,#20]
ldr r11,[r1,#2052]
smlal r4,r5,r6,r7
smlal r4,r5,r8,r9
smlal r4,r5,r10,r11
ldr r6,[r0,#24]
ldr r7,[r1,#3072]
ldr r8,[r0,#28]
ldr r9,[r1,#3076]
ldr r10,[r0,#32]
ldr r11,[r2,#0]
smlal r4,r5,r6,r7
smlal r4,r5,r8,r9
smlal r4,r5,r10,r11
ldr r6,[r0,#36]
ldr r7,[r2,#4]
smlal r4,r5,r6,r7
mul r6,r4,lr
smlal r4,r5,r6,r12
str r5,[r2,#1024]
ldr r6,[r0,#40]
ldr r7,[r1,#0]
ldr r8,[r0,#44]
ldr r9,[r1,#4]
ldr r10,[r0,#48]
ldr r11,[r1,#1024]
smull r4,r5,r6,r7
smlal r4,r5,r8,r9
smlal r4,r5,r10,r11
ldr r6,[r0,#52]
ldr r7,[r1,#1028]
ldr r8,[r0,#56]
ldr r9,[r1,#2048]
ldr r10,[r0,#60]
ldr r11,[r1,#2052]
smlal r4,r5,r6,r7
smlal r4,r5,r8,r9
smlal r4,r5,r10,r11
ldr r6,[r0,#64]
ldr r7,[r1,#3072]
ldr r8,[r0,#68]
ldr r9,[r1,#3076]
ldr r10,[r0,#72]
ldr r11,[r2,#0]
smlal r4,r5,r6,r7
smlal r4,r5,r8,r9
smlal r4,r5,r10,r11
ldr r6,[r0,#76]
ldr r7,[r2,#4]
smlal r4,r5,r6,r7
mul r6,r4,lr
smlal r4,r5,r6,r12
str r5,[r2,#1028]
add r0,#80
add r2,#8
add r1,#8
cmp r1,r3
bne 1b
pop {r4-r11,pc}
.ltorg
.section .text.row256,"ax"
.global row256
.type row256,%function
.thumb_func
.align 2
row256:
push {r4-r11,lr}
ldr r12,=8380417
ldr lr,=4236238847
add r2,r1,#4096
add r3,r1,#1024
1:
ldr r6,[r0,#0]
ldr r7,[r1,#0]
ldr r8,[r0,#4]
ldr r9,[r1,#1024]
ldr r10,[r0,#8]
ldr r11,[r1,#2048]
smull r4,r5,r6,r7
smlal r4,r5,r8,r9
smlal r4,r5,r10,r11
ldr r6,[r0,#12]
ldr r7,[r1,#3072]
ldr r8,[r0,#16]
ldr r9,[r2,#0]
smlal r4,r5,r6,r7
smlal r4,r5,r8,r9
mul r6,r4,lr
smlal r4,r5,r6,r12
str r5,[r2,#1024]
ldr r6,[r0,#20]
ldr r7,[r1,#4]
ldr r8,[r0,#24]
ldr r9,[r1,#1028]
ldr r10,[r0,#28]
ldr r11,[r1,#2052]
smull r4,r5,r6,r7
smlal r4,r5,r8,r9
smlal r4,r5,r10,r11
ldr r6,[r0,#32]
ldr r7,[r1,#3076]
ldr r8,[r0,#36]
ldr r9,[r2,#4]
smlal r4,r5,r6,r7
smlal r4,r5,r8,r9
mul r6,r4,lr
smlal r4,r5,r6,r12
str r5,[r2,#1028]
add r0,#40
add r2,#8
add r1,#8
cmp r1,r3
bne 1b
pop {r4-r11,pc}
.ltorg
.section .text.row256_2,"ax"
.global row256_2
.type row256_2,%function
.thumb_func
.align 2
row256_2:
push {r4-r11,lr}
ldr r12,=8383489
ldr lr,=3203394559
add r2,r1,#4096
add r3,r1,#1024
1:
ldr r6,[r0,#0]
ldr r7,[r1,#0]
ldr r8,[r0,#4]
ldr r9,[r1,#1024]
ldr r10,[r0,#8]
ldr r11,[r1,#2048]
smull r4,r5,r6,r7
smlal r4,r5,r8,r9
smlal r4,r5,r10,r11
ldr r6,[r0,#12]
ldr r7,[r1,#3072]
ldr r8,[r0,#16]
ldr r9,[r2,#0]
smlal r4,r5,r6,r7
smlal r4,r5,r8,r9
mul r6,r4,lr
smlal r4,r5,r6,r12
str r5,[r2,#1024]
ldr r6,[r0,#20]
ldr r7,[r1,#4]
ldr r8,[r0,#24]
ldr r9,[r1,#1028]
ldr r10,[r0,#28]
ldr r11,[r1,#2052]
smull r4,r5,r6,r7
smlal r4,r5,r8,r9
smlal r4,r5,r10,r11
ldr r6,[r0,#32]
ldr r7,[r1,#3076]
ldr r8,[r0,#36]
ldr r9,[r2,#4]
smlal r4,r5,r6,r7
smlal r4,r5,r8,r9
mul r6,r4,lr
smlal r4,r5,r6,r12
str r5,[r2,#1028]
add r0,#40
add r2,#8
add r1,#8
cmp r1,r3
bne 1b
pop {r4-r11,pc}
.ltorg
.section .text.conj_mul,"ax"
.global conj_mul
.type conj_mul,%function
.thumb_func
.align 2
conj_mul:
push {r4-r11,lr}
ldr r12,=8380417
ldr lr,=4236238847
add r1,#1024
add r3,r0,#1024
1:
ldr r4,[r1,#-4]
ldr r5,[r1,#-8]!
ldr r6,[r2,#4]
ldr r7,[r2],#8
ldr r8,[r0]
ldr r9,[r0,#4]
smull r10,r4,r4,r7
mul r11,r10,lr
smlal r10,r4,r11,r12
add r8,r4
smull r10,r5,r5,r6
mul r11,r10,lr
smlal r10,r5,r11,r12
add r9,r5
str r9,[r0,#4]
str r8,[r0],#8
cmp r0,r3
bne 1b
pop {r4-r11,pc}
.ltorg
.section .text.product16,"ax"
.global product16
.type product16,%function
.thumb_func
.align 2
product16:
push {r4-r11,lr}
ldm r0,{r3-r10}
add r2,r1,#64
1:
ldr r11,[r1],#4
clz lr,r11
lsl r11,lr
sub r10,lr
umull lr,r12,r3,r11
mov r3,#0
umaal r3,r12,r4,r11
mov r4,#0
umaal r4,r12,r5,r11
mov r5,#0
umaal r5,r12,r6,r11
mov r6,#0
umaal r6,r12,r7,r11
mov r7,#0
umaal r7,r12,r8,r11
mov r8,#0
umaal r8,r12,r9,r11
mov r9,r12
cmp r1,r2
bne 1b
add r10,#512
stm r0,{r3-r10}
pop {r4-r11,pc}
.ltorg
.section .text.mantissas,"ax"
.global mantissas
.type mantissas,%function
.thumb_func
.align 2
mantissas:
push {r4-r11,lr}
sub sp,#56
ldm r0,{r2-r8}
ldr r9,[r1,#0]
mov r10,#0
mov r11,#0
mov r12,#0
mov lr,#0
umaal r11,r10,r2,r9
umaal r12,r10,r3,r9
umaal lr,r10,r4,r9
str r12,[sp,#4]
str lr,[sp,#8]
mov r11,#0
mov r12,#0
umaal r11,r10,r5,r9
umaal r12,r10,r6,r9
str r11,[sp,#12]
str r12,[sp,#16]
mov r11,#0
mov r12,#0
umaal r11,r10,r7,r9
umaal r12,r10,r8,r9
str r11,[sp,#20]
str r12,[sp,#24]
str r10,[sp,#28]
ldr r9,[r1,#4]
mov r10,#0
ldr r11,[sp,#4]
ldr r12,[sp,#8]
ldr lr,[sp,#12]
umaal r11,r10,r2,r9
umaal r12,r10,r3,r9
umaal lr,r10,r4,r9
str r12,[sp,#8]
str lr,[sp,#12]
ldr r11,[sp,#16]
ldr r12,[sp,#20]
umaal r11,r10,r5,r9
umaal r12,r10,r6,r9
str r11,[sp,#16]
str r12,[sp,#20]
ldr r11,[sp,#24]
ldr r12,[sp,#28]
umaal r11,r10,r7,r9
umaal r12,r10,r8,r9
str r11,[sp,#24]
str r12,[sp,#28]
str r10,[sp,#32]
ldr r9,[r1,#8]
mov r10,#0
ldr r11,[sp,#8]
ldr r12,[sp,#12]
ldr lr,[sp,#16]
umaal r11,r10,r2,r9
umaal r12,r10,r3,r9
umaal lr,r10,r4,r9
str r12,[sp,#12]
str lr,[sp,#16]
ldr r11,[sp,#20]
ldr r12,[sp,#24]
umaal r11,r10,r5,r9
umaal r12,r10,r6,r9
str r11,[sp,#20]
str r12,[sp,#24]
ldr r11,[sp,#28]
ldr r12,[sp,#32]
umaal r11,r10,r7,r9
umaal r12,r10,r8,r9
str r11,[sp,#28]
str r12,[sp,#32]
str r10,[sp,#36]
ldr r9,[r1,#12]
mov r10,#0
ldr r11,[sp,#12]
ldr r12,[sp,#16]
ldr lr,[sp,#20]
umaal r11,r10,r2,r9
umaal r12,r10,r3,r9
umaal lr,r10,r4,r9
str r12,[sp,#16]
str lr,[sp,#20]
ldr r11,[sp,#24]
ldr r12,[sp,#28]
umaal r11,r10,r5,r9
umaal r12,r10,r6,r9
str r11,[sp,#24]
str r12,[sp,#28]
ldr r11,[sp,#32]
ldr r12,[sp,#36]
umaal r11,r10,r7,r9
umaal r12,r10,r8,r9
str r11,[sp,#32]
str r12,[sp,#36]
str r10,[sp,#40]
ldr r9,[r1,#16]
mov r10,#0
ldr r11,[sp,#16]
ldr r12,[sp,#20]
ldr lr,[sp,#24]
umaal r11,r10,r2,r9
umaal r12,r10,r3,r9
umaal lr,r10,r4,r9
str r12,[sp,#20]
str lr,[sp,#24]
ldr r11,[sp,#28]
ldr r12,[sp,#32]
umaal r11,r10,r5,r9
umaal r12,r10,r6,r9
str r11,[sp,#28]
str r12,[sp,#32]
ldr r11,[sp,#36]
ldr r12,[sp,#40]
umaal r11,r10,r7,r9
umaal r12,r10,r8,r9
str r11,[sp,#36]
str r12,[sp,#40]
str r10,[sp,#44]
ldr r9,[r1,#20]
mov r10,#0
ldr r11,[sp,#20]
ldr r12,[sp,#24]
ldr lr,[sp,#28]
umaal r11,r10,r2,r9
umaal r12,r10,r3,r9
umaal lr,r10,r4,r9
str r12,[sp,#24]
str lr,[sp,#28]
ldr r11,[sp,#32]
ldr r12,[sp,#36]
umaal r11,r10,r5,r9
umaal r12,r10,r6,r9
str r11,[sp,#32]
str r12,[sp,#36]
ldr r11,[sp,#40]
ldr r12,[sp,#44]
umaal r11,r10,r7,r9
umaal r12,r10,r8,r9
str r11,[sp,#40]
str r12,[sp,#44]
str r10,[sp,#48]
ldr r9,[r1,#24]
mov r10,#0
ldr r11,[sp,#24]
ldr r12,[sp,#28]
ldr lr,[sp,#32]
umaal r11,r10,r2,r9
umaal r12,r10,r3,r9
umaal lr,r10,r4,r9
str r12,[sp,#28]
str lr,[sp,#32]
ldr r11,[sp,#36]
ldr r12,[sp,#40]
umaal r11,r10,r5,r9
umaal r12,r10,r6,r9
str r11,[sp,#36]
str r12,[sp,#40]
ldr r11,[sp,#44]
ldr r12,[sp,#48]
umaal r11,r10,r7,r9
umaal r12,r10,r8,r9
str r11,[sp,#44]
str r12,[sp,#48]
str r10,[sp,#52]
add sp,#28
pop {r2-r8}
stm r0,{r2-r8}
pop {r4-r11,pc}
.ltorg
.section .text.small_mul,"ax"
.global small_mul
.type small_mul,%function
.thumb_func
.align 2
small_mul:
push {r4-r11,lr}
vmov s0,r0
vmov s1,r1
movs r2,#4
1:
vmov s3,r2
vmov r0,s0
ldrb r2,[r0,#255]
rsb r2,r2,#0
lsl r2,#24
vmov s2,r2
vmov r0,s0
ldr r3,[r0,#224]
ldr r4,[r0,#228]
ldr r5,[r0,#232]
ldr r6,[r0,#236]
ldr r7,[r0,#240]
ldr r8,[r0,#244]
ldr r9,[r0,#248]
ldr r10,[r0,#252]
ldr r2,[r0,#220]
lsl r10,#8
orr r10,r10,r9,lsr #24
lsl r9,#8
orr r9,r9,r8,lsr #24
lsl r8,#8
orr r8,r8,r7,lsr #24
lsl r7,#8
orr r7,r7,r6,lsr #24
lsl r6,#8
orr r6,r6,r5,lsr #24
lsl r5,#8
orr r5,r5,r4,lsr #24
lsl r4,#8
orr r4,r4,r3,lsr #24
lsl r3,#8
orr r3,r3,r2,lsr #24
vmov r1,s1
ldr r0,[r1],#4
cbz r0,3f
2:
ldr r2,[r0,#224]
ldr r11,[r0,#228]
ldr r12,[r0,#232]
ldr lr,[r0,#236]
uadd8 r3,r3,r2
uadd8 r4,r4,r11
uadd8 r5,r5,r12
uadd8 r6,r6,lr
ldr r2,[r0,#240]
ldr r11,[r0,#244]
ldr r12,[r0,#248]
ldr lr,[r0,#252]
ldr r0,[r1],#4
uadd8 r7,r7,r2
uadd8 r8,r8,r11
uadd8 r9,r9,r12
uadd8 r10,r10,lr
cmp r0,#0
bne 2b
3:
vmov r0,s0
str r3,[r0,#224]
str r4,[r0,#228]
str r5,[r0,#232]
str r6,[r0,#236]
str r7,[r0,#240]
str r8,[r0,#244]
str r9,[r0,#248]
str r10,[r0,#252]
vmov r0,s0
ldr r3,[r0,#192]
ldr r4,[r0,#196]
ldr r5,[r0,#200]
ldr r6,[r0,#204]
ldr r7,[r0,#208]
ldr r8,[r0,#212]
ldr r9,[r0,#216]
ldr r10,[r0,#220]
ldr r2,[r0,#188]
lsl r10,#8
orr r10,r10,r9,lsr #24
lsl r9,#8
orr r9,r9,r8,lsr #24
lsl r8,#8
orr r8,r8,r7,lsr #24
lsl r7,#8
orr r7,r7,r6,lsr #24
lsl r6,#8
orr r6,r6,r5,lsr #24
lsl r5,#8
orr r5,r5,r4,lsr #24
lsl r4,#8
orr r4,r4,r3,lsr #24
lsl r3,#8
orr r3,r3,r2,lsr #24
vmov r1,s1
ldr r0,[r1],#4
cbz r0,3f
2:
ldr r2,[r0,#192]
ldr r11,[r0,#196]
ldr r12,[r0,#200]
ldr lr,[r0,#204]
uadd8 r3,r3,r2
uadd8 r4,r4,r11
uadd8 r5,r5,r12
uadd8 r6,r6,lr
ldr r2,[r0,#208]
ldr r11,[r0,#212]
ldr r12,[r0,#216]
ldr lr,[r0,#220]
ldr r0,[r1],#4
uadd8 r7,r7,r2
uadd8 r8,r8,r11
uadd8 r9,r9,r12
uadd8 r10,r10,lr
cmp r0,#0
bne 2b
3:
vmov r0,s0
str r3,[r0,#192]
str r4,[r0,#196]
str r5,[r0,#200]
str r6,[r0,#204]
str r7,[r0,#208]
str r8,[r0,#212]
str r9,[r0,#216]
str r10,[r0,#220]
vmov r0,s0
ldr r3,[r0,#160]
ldr r4,[r0,#164]
ldr r5,[r0,#168]
ldr r6,[r0,#172]
ldr r7,[r0,#176]
ldr r8,[r0,#180]
ldr r9,[r0,#184]
ldr r10,[r0,#188]
ldr r2,[r0,#156]
lsl r10,#8
orr r10,r10,r9,lsr #24
lsl r9,#8
orr r9,r9,r8,lsr #24
lsl r8,#8
orr r8,r8,r7,lsr #24
lsl r7,#8
orr r7,r7,r6,lsr #24
lsl r6,#8
orr r6,r6,r5,lsr #24
lsl r5,#8
orr r5,r5,r4,lsr #24
lsl r4,#8
orr r4,r4,r3,lsr #24
lsl r3,#8
orr r3,r3,r2,lsr #24
vmov r1,s1
ldr r0,[r1],#4
cbz r0,3f
2:
ldr r2,[r0,#160]
ldr r11,[r0,#164]
ldr r12,[r0,#168]
ldr lr,[r0,#172]
uadd8 r3,r3,r2
uadd8 r4,r4,r11
uadd8 r5,r5,r12
uadd8 r6,r6,lr
ldr r2,[r0,#176]
ldr r11,[r0,#180]
ldr r12,[r0,#184]
ldr lr,[r0,#188]
ldr r0,[r1],#4
uadd8 r7,r7,r2
uadd8 r8,r8,r11
uadd8 r9,r9,r12
uadd8 r10,r10,lr
cmp r0,#0
bne 2b
3:
vmov r0,s0
str r3,[r0,#160]
str r4,[r0,#164]
str r5,[r0,#168]
str r6,[r0,#172]
str r7,[r0,#176]
str r8,[r0,#180]
str r9,[r0,#184]
str r10,[r0,#188]
vmov r0,s0
ldr r3,[r0,#128]
ldr r4,[r0,#132]
ldr r5,[r0,#136]
ldr r6,[r0,#140]
ldr r7,[r0,#144]
ldr r8,[r0,#148]
ldr r9,[r0,#152]
ldr r10,[r0,#156]
ldr r2,[r0,#124]
lsl r10,#8
orr r10,r10,r9,lsr #24
lsl r9,#8
orr r9,r9,r8,lsr #24
lsl r8,#8
orr r8,r8,r7,lsr #24
lsl r7,#8
orr r7,r7,r6,lsr #24
lsl r6,#8
orr r6,r6,r5,lsr #24
lsl r5,#8
orr r5,r5,r4,lsr #24
lsl r4,#8
orr r4,r4,r3,lsr #24
lsl r3,#8
orr r3,r3,r2,lsr #24
vmov r1,s1
ldr r0,[r1],#4
cbz r0,3f
2:
ldr r2,[r0,#128]
ldr r11,[r0,#132]
ldr r12,[r0,#136]
ldr lr,[r0,#140]
uadd8 r3,r3,r2
uadd8 r4,r4,r11
uadd8 r5,r5,r12
uadd8 r6,r6,lr
ldr r2,[r0,#144]
ldr r11,[r0,#148]
ldr r12,[r0,#152]
ldr lr,[r0,#156]
ldr r0,[r1],#4
uadd8 r7,r7,r2
uadd8 r8,r8,r11
uadd8 r9,r9,r12
uadd8 r10,r10,lr
cmp r0,#0
bne 2b
3:
vmov r0,s0
str r3,[r0,#128]
str r4,[r0,#132]
str r5,[r0,#136]
str r6,[r0,#140]
str r7,[r0,#144]
str r8,[r0,#148]
str r9,[r0,#152]
str r10,[r0,#156]
vmov r0,s0
ldr r3,[r0,#96]
ldr r4,[r0,#100]
ldr r5,[r0,#104]
ldr r6,[r0,#108]
ldr r7,[r0,#112]
ldr r8,[r0,#116]
ldr r9,[r0,#120]
ldr r10,[r0,#124]
ldr r2,[r0,#92]
lsl r10,#8
orr r10,r10,r9,lsr #24
lsl r9,#8
orr r9,r9,r8,lsr #24
lsl r8,#8
orr r8,r8,r7,lsr #24
lsl r7,#8
orr r7,r7,r6,lsr #24
lsl r6,#8
orr r6,r6,r5,lsr #24
lsl r5,#8
orr r5,r5,r4,lsr #24
lsl r4,#8
orr r4,r4,r3,lsr #24
lsl r3,#8
orr r3,r3,r2,lsr #24
vmov r1,s1
ldr r0,[r1],#4
cbz r0,3f
2:
ldr r2,[r0,#96]
ldr r11,[r0,#100]
ldr r12,[r0,#104]
ldr lr,[r0,#108]
uadd8 r3,r3,r2
uadd8 r4,r4,r11
uadd8 r5,r5,r12
uadd8 r6,r6,lr
ldr r2,[r0,#112]
ldr r11,[r0,#116]
ldr r12,[r0,#120]
ldr lr,[r0,#124]
ldr r0,[r1],#4
uadd8 r7,r7,r2
uadd8 r8,r8,r11
uadd8 r9,r9,r12
uadd8 r10,r10,lr
cmp r0,#0
bne 2b
3:
vmov r0,s0
str r3,[r0,#96]
str r4,[r0,#100]
str r5,[r0,#104]
str r6,[r0,#108]
str r7,[r0,#112]
str r8,[r0,#116]
str r9,[r0,#120]
str r10,[r0,#124]
vmov r0,s0
ldr r3,[r0,#64]
ldr r4,[r0,#68]
ldr r5,[r0,#72]
ldr r6,[r0,#76]
ldr r7,[r0,#80]
ldr r8,[r0,#84]
ldr r9,[r0,#88]
ldr r10,[r0,#92]
ldr r2,[r0,#60]
lsl r10,#8
orr r10,r10,r9,lsr #24
lsl r9,#8
orr r9,r9,r8,lsr #24
lsl r8,#8
orr r8,r8,r7,lsr #24
lsl r7,#8
orr r7,r7,r6,lsr #24
lsl r6,#8
orr r6,r6,r5,lsr #24
lsl r5,#8
orr r5,r5,r4,lsr #24
lsl r4,#8
orr r4,r4,r3,lsr #24
lsl r3,#8
orr r3,r3,r2,lsr #24
vmov r1,s1
ldr r0,[r1],#4
cbz r0,3f
2:
ldr r2,[r0,#64]
ldr r11,[r0,#68]
ldr r12,[r0,#72]
ldr lr,[r0,#76]
uadd8 r3,r3,r2
uadd8 r4,r4,r11
uadd8 r5,r5,r12
uadd8 r6,r6,lr
ldr r2,[r0,#80]
ldr r11,[r0,#84]
ldr r12,[r0,#88]
ldr lr,[r0,#92]
ldr r0,[r1],#4
uadd8 r7,r7,r2
uadd8 r8,r8,r11
uadd8 r9,r9,r12
uadd8 r10,r10,lr
cmp r0,#0
bne 2b
3:
vmov r0,s0
str r3,[r0,#64]
str r4,[r0,#68]
str r5,[r0,#72]
str r6,[r0,#76]
str r7,[r0,#80]
str r8,[r0,#84]
str r9,[r0,#88]
str r10,[r0,#92]
vmov r0,s0
ldr r3,[r0,#32]
ldr r4,[r0,#36]
ldr r5,[r0,#40]
ldr r6,[r0,#44]
ldr r7,[r0,#48]
ldr r8,[r0,#52]
ldr r9,[r0,#56]
ldr r10,[r0,#60]
ldr r2,[r0,#28]
lsl r10,#8
orr r10,r10,r9,lsr #24
lsl r9,#8
orr r9,r9,r8,lsr #24
lsl r8,#8
orr r8,r8,r7,lsr #24
lsl r7,#8
orr r7,r7,r6,lsr #24
lsl r6,#8
orr r6,r6,r5,lsr #24
lsl r5,#8
orr r5,r5,r4,lsr #24
lsl r4,#8
orr r4,r4,r3,lsr #24
lsl r3,#8
orr r3,r3,r2,lsr #24
vmov r1,s1
ldr r0,[r1],#4
cbz r0,3f
2:
ldr r2,[r0,#32]
ldr r11,[r0,#36]
ldr r12,[r0,#40]
ldr lr,[r0,#44]
uadd8 r3,r3,r2
uadd8 r4,r4,r11
uadd8 r5,r5,r12
uadd8 r6,r6,lr
ldr r2,[r0,#48]
ldr r11,[r0,#52]
ldr r12,[r0,#56]
ldr lr,[r0,#60]
ldr r0,[r1],#4
uadd8 r7,r7,r2
uadd8 r8,r8,r11
uadd8 r9,r9,r12
uadd8 r10,r10,lr
cmp r0,#0
bne 2b
3:
vmov r0,s0
str r3,[r0,#32]
str r4,[r0,#36]
str r5,[r0,#40]
str r6,[r0,#44]
str r7,[r0,#48]
str r8,[r0,#52]
str r9,[r0,#56]
str r10,[r0,#60]
vmov r0,s0
ldr r3,[r0,#0]
ldr r4,[r0,#4]
ldr r5,[r0,#8]
ldr r6,[r0,#12]
ldr r7,[r0,#16]
ldr r8,[r0,#20]
ldr r9,[r0,#24]
ldr r10,[r0,#28]
vmov r2,s2
lsl r10,#8
orr r10,r10,r9,lsr #24
lsl r9,#8
orr r9,r9,r8,lsr #24
lsl r8,#8
orr r8,r8,r7,lsr #24
lsl r7,#8
orr r7,r7,r6,lsr #24
lsl r6,#8
orr r6,r6,r5,lsr #24
lsl r5,#8
orr r5,r5,r4,lsr #24
lsl r4,#8
orr r4,r4,r3,lsr #24
lsl r3,#8
orr r3,r3,r2,lsr #24
vmov r1,s1
ldr r0,[r1],#4
cbz r0,3f
2:
ldr r2,[r0,#0]
ldr r11,[r0,#4]
ldr r12,[r0,#8]
ldr lr,[r0,#12]
uadd8 r3,r3,r2
uadd8 r4,r4,r11
uadd8 r5,r5,r12
uadd8 r6,r6,lr
ldr r2,[r0,#16]
ldr r11,[r0,#20]
ldr r12,[r0,#24]
ldr lr,[r0,#28]
ldr r0,[r1],#4
uadd8 r7,r7,r2
uadd8 r8,r8,r11
uadd8 r9,r9,r12
uadd8 r10,r10,lr
cmp r0,#0
bne 2b
3:
vmov r0,s0
str r3,[r0,#0]
str r4,[r0,#4]
str r5,[r0,#8]
str r6,[r0,#12]
str r7,[r0,#16]
str r8,[r0,#20]
str r9,[r0,#24]
str r10,[r0,#28]
vmov s1,r1
vmov r2,s3
subs r2,#1
bne 1b
mov r0,r1
pop {r4-r11,pc}
.ltorg
