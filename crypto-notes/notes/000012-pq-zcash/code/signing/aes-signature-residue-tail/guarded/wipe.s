.syntax unified
.thumb
.macro fn n
.section .text.\n,"ax"
.global \n
.type \n,%function
.thumb_func
\n:
.endm
.macro fill v
mov r2,\v
mov r3,r2
mov r4,r2
mov r5,r2
1:stm r6!,{r2-r5}
cmp r6,r1
blo 1b
.endm
fn wipe
mov r6,r0
fill #0
bx lr
fn wipe2
.rept 320
nop.w
.endr
mov r7,#0x40000000
str r1,[r7,#0x24]
2:wfe
ldr r2,[r7,#0x20]
cmp r2,r1
blo 2b
mov r1,r0
mov r6,#0x20000000
fill #0
mov r2,#0x5a5a5a5a
str r2,[r7]
bx lr
fn march
mov r8,#0
mvn r9,#0
3:mov r6,r0
fill r9
mov r6,r0
1:ldm r6!,{r2-r5}
eor r2,r9
eor r3,r9
eor r4,r9
eor r5,r9
orr r2,r3
orr r4,r5
orr r8,r2
orr r8,r4
cmp r6,r1
blo 1b
adds r9,#1
beq 3b
eor r0,r8,#0x5a5a5a5a
add lr,#2
bx lr
