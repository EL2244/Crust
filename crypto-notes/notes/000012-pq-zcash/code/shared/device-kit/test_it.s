// A loop of three passes over an IT block, for test.py. It reports how often each addition ran.
.syntax unified
.thumb
.global _start
.thumb_func
_start:
  ldr r0,=0x40000000
  movs r1,#0
  str r1,[r0]
  b 1f
1:movs r2,#0
  movs r3,#0
  movs r4,#0
  movs r5,#0
  movs r6,#3
2:cmp r0,r0
  itte eq
first: addeq r2,r2,#1
wide: addeq.w r3,r3,#1
untaken: addne r4,r4,#1
after: adds r5,r5,#1
  subs r6,#1
  bne 2b
  str r2,[r0,#4]
  str r3,[r0,#4]
  str r4,[r0,#4]
  str r5,[r0,#4]
  movs r1,#99
  str r1,[r0]
  b .
