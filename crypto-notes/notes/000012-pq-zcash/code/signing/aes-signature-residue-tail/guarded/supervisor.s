.syntax unified
.thumb
.text
.word 0x0803ffc0,boot+1,halt+1,next+1,next+1,next+1,next+1,0,0,0,0,next+1,next+1,0,next+1,next+1
.global boot,RG
.macro trap a @ one-bit neighbours of the first instruction
b 9f
.org \a,255
.word -1
9:
.endm
boot:ldm sp,{r0-r12} @ the stack word names constants at the end of flash
ldm sp,{r0-r12}
ldm sp,{r0-r12}
stm r0,{r1-r4} @ protection on: only this page is readable
adds r5,r5,r5 @ the flags outlive a reset too
adds r5,r5,r5
msr psp,r5 @ and so does this stack word
dsb
udf 0 @ boot always ends in a trap, faulted or not
udf 0
.org 0x64,255
init:
.rept 2
adr r0,B2
ldm r0,{r0-r5}
stm r0,{r1-r4}
str r3,[r0,#-0x8c]
mov sp,r5
.endr
b 2f
done:movs r0,#0
movs r1,#0
adds r2,r1,r1
movs r3,#0
mov r12,r1
svc 0
b done
next:ldr r11,=0xE000ED9C
ldrd r0,r1,B3
stm r11,{r0,r1} @ the text region now shows the table, never executable
tst lr,#8
beq halt
tst lr,#4
beq init
2:movs r1,#0
subw r12,r11,#0xd8c
str r1,[r12]
dsb
mov r1,#0x0A000000
trap 0xc0
str r1,[r12,#0xcf4]
ldr r1,[r12,#0xd14]
bic r1,#0xF000
orr r1,#0x70000
str r1,[r12,#0xd14]
pop {r1,r2}
ldr r1,[r1]
cmp r1,#0x5a5a5a5a
it eq
addeq sp,r2
pop {r1-r8}
stm r11,{r1-r8}
pop {r1-r6}
stm r11,{r1-r6}
movs r10,#3
str r10,[r11,#-8]
dsb
isb
pop {r0,r1,r6,r8,r9}
mov r2,#0x40000000
ldr r2,[r2]
eor r2,#0x5a5a5a5a
bics r2,r2,r9,asr #31 @ no row but the wipes starts without the flag
bne halt
movs r3,#0
movs r4,#0
ldr r5,=done+1
mov r7,#0x01000000
stm r8,{r0-r7}
msr psp,r8
msr control,r10
str r9,[r12,#4]
str r2,[r12,#8]
str r10,[r12]
mvn lr,#2
pop {r1,r2}
trap 0x140
stm r11,{r1,r2}
dsb
bx lr
.ltorg
.align 2
B2:.word 0xE000ED94,3,7,0x08000000,0x06020011,TAB
halt:wfi @ silent until the host resets
b halt
b halt
.org 0x184,255
B3:.word 0x08000016,0x15028019
