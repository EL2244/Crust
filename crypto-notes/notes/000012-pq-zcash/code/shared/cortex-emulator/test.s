@ Pieces for test.py. The comments give the cycles.
.syntax unified
.thumb
.fpu fpv4-sp-d16
.global _start
_start:
  ldr r7, =0x40000000
  ldr r6, =0x20000000
  movs r0, #1
  str r0, [r7]            @ mark 1
  b timed                 @ 1
  nop
timed:                    @ 2 for the branch
  ldr r1, [r6]            @ 2
  ldr r2, [r6, #4]        @ 1
  str r1, [r6, #8]        @ 1
  adds r1, #1             @ 1
  ldrd r2, r3, [r6]       @ 3
  push {r1, r2, r3}       @ 4
  pop {r1, r2, r3}        @ 4
  udiv r2, r2, r1         @ 8
  vmov d0, r2, r3         @ 2
  vstr s0, [r6]           @ 2
  vldr d1, [r6]           @ 3
  vpush {d0, d1}          @ 5
  add sp, #16             @ 1
  cmp r1, #0              @ 1
  beq timed               @ 1, not taken
  it eq                   @ 1
  ldreq r1, [r6]          @ 2, though its condition fails
  movs r0, #2             @ 1
  str r0, [r7]            @ 2, mark 2
  b faulted
faulted:
  movs r1, #5
  str r1, [r6]
  cmp r1, #5
  ite eq
chosen:
  addeq r1, #16
  addne r1, #32
reread:
  ldr r2, [r6]
  adds r1, r2
sum:
  str r1, [r7, #4]        @ count 26
  movs r0, #99
  str r0, [r7]
  b .
