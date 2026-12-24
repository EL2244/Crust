/* For test.py: a loop with spare registers, values that come round, a pointer that moves and masked operations; then a masked store, which has to stay. */
#@ state 1024 000fffffffffffff
#@ code
  .p2align 6
#@ func k_test
  movl $5, %eax
  kmovw %eax, %k1
  leaq 128(%rdi), %rdx
  vmovdqu64 (%rdi), %ymm16
  vmovdqu64 32(%rdi), %ymm17
  vmovdqu64 64(%rdi), %ymm18
  vpxorq %ymm30, %ymm30, %ymm30
  vpxorq %ymm31, %ymm31, %ymm31
  .p2align 6
Lk_test_loop:
  vpsllq $1, %ymm16, %ymm19
  vmovdqu64 (%rdx), %ymm20
  vpermq $0x39, %ymm17, %ymm21
  vpmadd52luq %ymm19, %ymm20, %ymm18
  vpmadd52huq %ymm21, %ymm20, %ymm18
  vpmadd52luq %ymm19, %ymm21, %ymm17{%k1}
  vpternlogq $0x96, %ymm19, %ymm20, %ymm16{%k1}
  vpsrlq $12, %ymm18, %ymm19
  vpaddq %ymm19, %ymm16, %ymm16
  vpsrlq $3, %ymm16, %ymm21
  vpxorq %ymm21, %ymm17, %ymm17
  vmovdqu64 %ymm17, 96(%rdi)
  vpaddq 96(%rdi), %ymm16, %ymm20
  vpxorq %ymm20, %ymm18, %ymm18
  leaq 32(%rdx), %rdx
  decq %rsi
  jne Lk_test_loop
  vpaddq %ymm16, %ymm17, %ymm19
  vpsrlq $5, %ymm18, %ymm20
  vpaddq %ymm20, %ymm19, %ymm19
  vpmadd52luq %ymm16, %ymm20, %ymm17
  vpxorq %ymm19, %ymm18, %ymm18
  vpsllq $2, %ymm17, %ymm21
  vpaddq %ymm21, %ymm16, %ymm16
  vpmadd52huq %ymm21, %ymm20, %ymm18
  vmovdqu64 %ymm19, 96(%rdi){%k1}
  vpaddq 96(%rdi), %ymm16, %ymm16
  vmovdqu64 %ymm16, (%rdi)
  vmovdqu64 %ymm17, 32(%rdi)
  vmovdqu64 %ymm18, 64(%rdi)
  ret
