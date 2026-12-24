// written by sparse_asm.py
.syntax unified
.thumb
.fpu fpv4-sp-d16
.section .text.sparse_bytes,"ax"
.global sparse_bytes
.type sparse_bytes,%function
.thumb_func
.align 2
sparse_bytes:
push {r0,r4-r11,lr}
mov r4,#0
mov r5,#0
mov r6,#0
mov r7,#0
mov r8,#0
mov r9,#0
mov r10,#0
mov r11,#0
add r3,r2,r3,lsl #1
1:
ldrh r0,[r2],#2
add r0,r1
ldr r12,[r0,#0]
ldr lr,[r0,#4]
add r4,r12
add r5,lr
ldr r12,[r0,#8]
ldr lr,[r0,#12]
add r6,r12
add r7,lr
ldr r12,[r0,#16]
ldr lr,[r0,#20]
add r8,r12
add r9,lr
ldr r12,[r0,#24]
ldr lr,[r0,#28]
add r10,r12
add r11,lr
cmp r2,r3
bne 1b
pop {r0}
stm r0,{r4-r11}
pop {r4-r11,pc}
.section .text.sparse_shorts,"ax"
.global sparse_shorts
.type sparse_shorts,%function
.thumb_func
.align 2
sparse_shorts:
push {r0,r4-r11,lr}
mov r4,#0
mov r5,#0
mov r6,#0
mov r7,#0
mov r8,#0
mov r9,#0
mov r10,#0
mov r11,#0
ldr r12,[sp,#40]
add r3,r2,r3,lsl #1
vmov s0,r3
add r1,r1,r12,lsl #1
add r1,#16
add r12,#7
vmov s1,r12
1:ldrh r0,[r2],#2
vmov r12,s1
sub r0,#1
sbfx r3,r0,#8,#1
orr r3,#1
mvn r0,r0
uxtb r0,r0
cmp r0,r12
itt hi
subhi r0,#256
neghi r3,r3
sub r0,r1,r0,lsl #1
ldr r12,[r0,#0]
ldr lr,[r0,#4]
smlabb r4,r12,r3,r4
smlatb r5,r12,r3,r5
smlabb r6,lr,r3,r6
smlatb r7,lr,r3,r7
ldr r12,[r0,#8]
ldr lr,[r0,#12]
smlabb r8,r12,r3,r8
smlatb r9,r12,r3,r9
smlabb r10,lr,r3,r10
smlatb r11,lr,r3,r11
vmov r0,s0
cmp r2,r0
bne 1b
neg r4,r4
neg r5,r5
neg r6,r6
neg r7,r7
neg r8,r8
neg r9,r9
neg r10,r10
neg r11,r11
pop {r0}
stm r0,{r4-r11}
pop {r4-r11,pc}
