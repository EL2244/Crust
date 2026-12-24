/* Entries from C to the field multiplications of the shared assembly: on P-384 those that the routines call (gen/words384x.go),
 * on P-521 the handlers of MUL and SQR (gen/mulx521.go). */
.macro entry name
	.globl \name
	.p2align 4
\name:	push %rbx; push %rbp; push %r12; push %r13; push %r14; push %r15
.endm
.macro leave_
	pop %r15; pop %r14; pop %r13; pop %r12; pop %rbp; pop %rbx
	ret
.endm
.macro words name, leaf                  /* factors at SI and CX, result in R8 to R13, three words of room */
	entry \name
	push %rdi; sub $32, %rsp
	mov %rdx, %rcx
	call \leaf
	add $32, %rsp; pop %rdi
	mov %r8, 0(%rdi); mov %r9, 8(%rdi); mov %r10, 16(%rdi); mov %r11, 24(%rdi); mov %r12, 32(%rdi); mov %r13, 40(%rdi)
	leave_
.endm
.macro limbs name, unit, count           /* DI, SI, DX; CX elements; the interpreter's memory at R14, here on the stack */
	entry \name
	mov \count, %rcx
	mov $1, %ebx
	sub $3584, %rsp
	mov %rsp, %r14; and $-64, %r14       /* used from byte 2432 to byte 3496 */
	call \unit
	add $3584, %rsp
	vzeroupper
	leave_
.endm
	.text
	words mul384, Lfull384mul
	words sqr384, Lfull384sqr
	limbs mul521, Lmul521x, %rcx
	limbs sqr521, LSQR521x, %rdx
	.section .note.GNU-stack, "", @progbits
