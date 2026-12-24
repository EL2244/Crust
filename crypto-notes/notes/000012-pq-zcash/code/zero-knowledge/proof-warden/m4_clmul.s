@ clmul(p, n): for i < n, the words p[2i] and p[2i+1] are replaced by their carry-less product. Integer products of words with holes,
@ as in Pornin's constant-time GHASH in BearSSL. Two partial products share an accumulator where their sum stays below 16 in every 4-bit lane.
.syntax unified
.thumb
.global clmul
.thumb_func
clmul:
  push {r4-r11, lr}
  add r1, r0, r1, lsl #3
  push {r0, r1}
1:ldrd r3, r7, [r0]
  and r0, r3, #0x11111111
  and r4, r7, #0x11111111
  and r1, r3, #0x22222222
  and r5, r7, #0x22222222
  and r2, r3, #0x44444444
  and r6, r7, #0x44444444
  and r3, r3, #0x88888888
  and r7, r7, #0x88888888
  umull r8, r9, r0, r4
  umlal r8, r9, r1, r7
  umull r10, r11, r2, r6
  eor r8, r10
  eor r9, r11
  umull r10, r11, r3, r5
  eor r8, r10
  eor r9, r11
  and r12, r8, #0x11111111
  and lr, r9, #0x11111111
  umull r8, r9, r0, r5
  umlal r8, r9, r2, r7
  umull r10, r11, r1, r4
  umlal r10, r11, r3, r6
  eor r8, r10
  eor r9, r11
  and r8, #0x22222222
  and r9, #0x22222222
  orr r12, r8
  orr lr, r9
  umull r8, r9, r0, r6
  umlal r8, r9, r3, r7
  umull r10, r11, r1, r5
  eor r8, r10
  eor r9, r11
  umull r10, r11, r2, r4
  eor r8, r10
  eor r9, r11
  and r8, #0x44444444
  and r9, #0x44444444
  orr r12, r8
  orr lr, r9
  umull r8, r9, r0, r7
  umull r10, r11, r1, r6
  eor r8, r10
  eor r9, r11
  umull r10, r11, r2, r5
  eor r8, r10
  eor r9, r11
  umull r10, r11, r3, r4
  eor r8, r10
  eor r9, r11
  and r8, #0x88888888
  and r9, #0x88888888
  orr r12, r8
  orr lr, r9
  ldrd r0, r1, [sp]
  strd r12, lr, [r0], #8
  str r0, [sp]
  cmp r0, r1
  bne 1b
  add sp, #8
  pop {r4-r11, pc}
