# The binary image.bin as assembly, written by listing.py. Comments give the lines of the printed C where their code starts, and in
# brackets the registers or values that variables have there. "f:" marks a line of the inlined procedure f, and f.x a variable of its
# caller f. After each instruction stand its offset and what it addresses: x+n is byte n of x, &x the address of x, =n a constant,
# "scratch" 16 bytes without a name in the C, "zeros" the clearing of local arrays.
# r15 points to the frame of the procedure in the workspace. Its first word is io, the table of callbacks, and the parameters follow
# (work is the workspace itself and has no word). A call puts its arguments at the start of the next frame, and the result comes back
# in rax. The callback reveal takes an address p, a length len and the size word of an element; the others take two addresses and lengths.
# The entries come last: they save registers, call the body, and clear workspace, registers and stack.
# {load} and "offset one" select one of two encodings of the same instruction.
	.intel_syntax noprefix
	.text

m_twiddles:
	.4byte 4193792, 25847, 5771523, 7861508, 237124, 7602457, 7504169, 466468
	.4byte 1826347, 2353451, 8021166, 6288512, 3119733, 5495562, 3111497, 2680103
	.4byte 2725464, 1024112, 7300517, 3585928, 7830929, 7260833, 2619752, 6271868
	.4byte 6262231, 4520680, 6980856, 5102745, 1757237, 8360995, 4010497, 280005
	.4byte 2706023, 95776, 3077325, 3530437, 6718724, 4788269, 5842901, 3915439
	.4byte 4519302, 5336701, 3574422, 5512770, 3539968, 8079950, 2348700, 7841118
	.4byte 6681150, 6736599, 3505694, 4558682, 3507263, 6239768, 6779997, 3699596
	.4byte 811944, 531354, 954230, 3881043, 3900724, 5823537, 2071892, 5582638
	.4byte 4450022, 6851714, 4702672, 5339162, 6927966, 3475950, 2176455, 6795196
	.4byte 7122806, 1939314, 4296819, 7380215, 5190273, 5223087, 4747489, 126922
	.4byte 3412210, 7396998, 2147896, 2715295, 5412772, 4686924, 7969390, 5903370
	.4byte 7709315, 7151892, 8357436, 7072248, 7998430, 1349076, 1852771, 6949987
	.4byte 5037034, 264944, 508951, 3097992, 44288, 7280319, 904516, 3958618
	.4byte 4656075, 8371839, 1653064, 5130689, 2389356, 8169440, 759969, 7063561
	.4byte 189548, 4827145, 3159746, 6529015, 5971092, 8202977, 1315589, 1341330
	.4byte 1285669, 6795489, 7567685, 6940675, 5361315, 4499357, 4751448, 3839961
	.4byte 2091667, 3407706, 2316500, 3817976, 5037939, 2244091, 5933984, 4817955
	.4byte 266997, 2434439, 7144689, 3513181, 4860065, 4621053, 7183191, 5187039
	.4byte 900702, 1859098, 909542, 819034, 495491, 6767243, 8337157, 7857917
	.4byte 7725090, 5257975, 2031748, 3207046, 4823422, 7855319, 7611795, 4784579
	.4byte 342297, 286988, 5942594, 4108315, 3437287, 5038140, 1735879, 203044
	.4byte 2842341, 2691481, 5790267, 1265009, 4055324, 1247620, 2486353, 1595974
	.4byte 4613401, 1250494, 2635921, 4832145, 5386378, 1869119, 1903435, 7329447
	.4byte 7047359, 1237275, 5062207, 6950192, 7929317, 1312455, 3306115, 6417775
	.4byte 7100756, 1917081, 5834105, 7005614, 1500165, 777191, 2235880, 3406031
	.4byte 7838005, 5548557, 6709241, 6533464, 5796124, 4656147, 594136, 4603424
	.4byte 6366809, 2432395, 2454455, 8215696, 1957272, 3369112, 185531, 7173032
	.4byte 5196991, 162844, 1616392, 3014001, 810149, 1652634, 4686184, 6581310
	.4byte 5341501, 3523897, 3866901, 269760, 2213111, 7404533, 1717735, 472078
	.4byte 7953734, 1723600, 6577327, 1910376, 6712985, 7276084, 8119771, 4546524
	.4byte 5441381, 6144432, 7959518, 6094090, 183443, 7403526, 1612842, 4834730
	.4byte 7826001, 3919660, 8332111, 7018208, 3937738, 1400424, 7534263, 1976782

m_keccak_rc:
	.8byte 0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000
	.8byte 0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009
	.8byte 0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a
	.8byte 0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003
	.8byte 0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a
	.8byte 0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008

# calls the callback reveal
# clears the other registers first
m_out1:
	mov rax, qword ptr [r15]                     # 1216
	mov rdi, qword ptr [rax]                     # 1219
	mov rax, qword ptr [rax + 8]                 # 1222
	mov rsi, qword ptr [r15 + 8]                 # 1226
	mov rdx, qword ptr [r15 + 16]                # 1230
	mov rcx, qword ptr [r15 + 24]                # 1234
	{load} xor r8d, r8d                          # 1238
	{load} xor r9d, r9d                          # 1241
	{load} xor r11d, r11d                        # 1244
	pxor xmm0, xmm0                              # 1247
	pxor xmm1, xmm1                              # 1251
	pxor xmm2, xmm2                              # 1255
	pxor xmm3, xmm3                              # 1259
	pxor xmm4, xmm4                              # 1263
	pxor xmm5, xmm5                              # 1267
	pxor xmm6, xmm6                              # 1271
	pxor xmm7, xmm7                              # 1275
	pxor xmm8, xmm8                              # 1279
	pxor xmm9, xmm9                              # 1284
	pxor xmm10, xmm10                            # 1289
	pxor xmm11, xmm11                            # 1294
	pxor xmm12, xmm12                            # 1299
	pxor xmm13, xmm13                            # 1304
	pxor xmm14, xmm14                            # 1309
	pxor xmm15, xmm15                            # 1314
	{load} xor r12d, r12d                        # 1319
	{load} xor r13d, r13d                        # 1322
	{load} xor r14d, r14d                        # 1325
	{load} mov rbx, rsp                          # 1328
	{load} mov r10, rsp                          # 1331
	and r10d, 8                                  # 1334
	cmp r10, 0                                   # 1338
	je .L1346                                    # 1342
	push r10                                     # 1344
.L1346:
	call rax                                     # 1346
	{load} mov rsp, rbx                          # 1348
	ret                                          # 1351
	.fill 24, 1, 204

# calls the callback reply
# clears the other registers first
m_out2:
	mov rax, qword ptr [r15]                     # 1376
	mov rdi, qword ptr [rax]                     # 1379
	mov rax, qword ptr [rax + 16]                # 1382
	mov rsi, qword ptr [r15 + 8]                 # 1386
	mov rdx, qword ptr [r15 + 16]                # 1390
	mov rcx, qword ptr [r15 + 24]                # 1394
	mov r8, qword ptr [r15 + 32]                 # 1398
	{load} xor r9d, r9d                          # 1402
	{load} xor r11d, r11d                        # 1405
	pxor xmm0, xmm0                              # 1408
	pxor xmm1, xmm1                              # 1412
	pxor xmm2, xmm2                              # 1416
	pxor xmm3, xmm3                              # 1420
	pxor xmm4, xmm4                              # 1424
	pxor xmm5, xmm5                              # 1428
	pxor xmm6, xmm6                              # 1432
	pxor xmm7, xmm7                              # 1436
	pxor xmm8, xmm8                              # 1440
	pxor xmm9, xmm9                              # 1445
	pxor xmm10, xmm10                            # 1450
	pxor xmm11, xmm11                            # 1455
	pxor xmm12, xmm12                            # 1460
	pxor xmm13, xmm13                            # 1465
	pxor xmm14, xmm14                            # 1470
	pxor xmm15, xmm15                            # 1475
	{load} xor r12d, r12d                        # 1480
	{load} xor r13d, r13d                        # 1483
	{load} xor r14d, r14d                        # 1486
	{load} mov rbx, rsp                          # 1489
	{load} mov r10, rsp                          # 1492
	and r10d, 8                                  # 1495
	cmp r10, 0                                   # 1499
	je .L1507                                    # 1503
	push r10                                     # 1505
.L1507:
	call rax                                     # 1507
	{load} mov rsp, rbx                          # 1509
	ret                                          # 1512
	.fill 23, 1, 204

# keygen(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32])
# frame of 38128 bytes at r15: arguments and saved values from 0, ix from 64, x from 80, b from 208, pk from 1488, sk from 2800, A from 5360, s from 21744, t from 29936, u from 34032
m_keygen:
	pxor xmm0, xmm0                              # 1536
	lea rax, [r15 + 64]                          # 1540 &ix
	lea rdx, [r15 + 38128]                       # 1544 &next frame
.L1551:
	movdqu xmmword ptr [rax], xmm0               # 1551 zeros
	lea rax, [rax + 16]                          # 1555
	{load} cmp rax, rdx                          # 1559
	jb .L1551                                    # 1562
	# ix[0] = 4;
	mov eax, 4                                   # 1564
	mov byte ptr [r15 + 64], al                  # 1569 ix
	# ix[1] = 4;
	mov byte ptr [r15 + 65], al                  # 1573 ix+1
	# p_shake256_2(coins, 32, ix, 2, x, 128);
	movq xmm15, qword ptr [r15]                  # 1577 io
	movq rcx, xmm15                              # 1582
	mov qword ptr [r15 + 38128], rcx             # 1587 argument io
	movq xmm15, qword ptr [r15 + 56]             # 1594 coins
	movq rsi, xmm15                              # 1600
	mov qword ptr [r15 + 38136], rsi             # 1605 argument m0
	mov esi, 32                                  # 1612
	mov qword ptr [r15 + 38144], rsi             # 1617 argument m0_len
	lea rdi, [r15 + 64]                          # 1624 &ix
	mov qword ptr [r15 + 38152], rdi             # 1628 argument m1
	mov r8d, 2                                   # 1635
	mov qword ptr [r15 + 38160], r8              # 1641 argument m1_len
	lea r9, [r15 + 80]                           # 1648 &x
	mov qword ptr [r15 + 38168], r9              # 1652 argument out
	mov r10d, 128                                # 1659
	mov qword ptr [r15 + 38176], r10             # 1665 argument out_len
	lea r15, [r15 + 38128]                       # 1672
	call m_shake256_2                            # 1679
	lea r15, [r15 - 38128]                       # 1684
	# reveal(io, pk, x, 32);
	{load} xor r14d, r14d                        # 1691
.L1694:
	movzx eax, byte ptr [r15 + r14 + 80]         # 1694 x
	mov byte ptr [r15 + r14 + 1488], al          # 1700 pk
	add r14, 1                                   # 1708
	cmp r14, 32                                  # 1712
	jb .L1694                                    # 1716
	movq xmm15, qword ptr [r15]                  # 1718 io
	movq rax, xmm15                              # 1723
	mov qword ptr [r15 + 38128], rax             # 1728 argument io
	lea rdx, [r15 + 1488]                        # 1735 &pk
	mov qword ptr [r15 + 38136], rdx             # 1742 argument p
	mov ecx, 32                                  # 1749
	mov qword ptr [r15 + 38144], rcx             # 1754 argument len
	mov esi, 1                                   # 1761
	mov qword ptr [r15 + 38152], rsi             # 1766 argument word
	lea r15, [r15 + 38128]                       # 1773
	call m_out1                                  # 1780
	lea r15, [r15 - 38128]                       # 1785
	# uint64_t ok = p_expand(A, pk);
	movq xmm15, qword ptr [r15]                  # 1792 io
	movq rax, xmm15                              # 1797
	mov qword ptr [r15 + 38128], rax             # 1802 argument io
	lea rdx, [r15 + 5360]                        # 1809 &A
	mov qword ptr [r15 + 38136], rdx             # 1816 argument A
	lea rcx, [r15 + 1488]                        # 1823 &pk
	mov qword ptr [r15 + 38144], rcx             # 1830 argument rho
	lea r15, [r15 + 38128]                       # 1837
	call m_expand                                # 1844
	lea r15, [r15 - 38128]                       # 1849
	# ix[1] = 0;
	{load} xor edx, edx                          # 1856
	mov byte ptr [r15 + 65], dl                  # 1858 ix+1
	# for (uint64_t r = 0; r < 8; r++) {
	mov qword ptr [r15 + 8], rax                 # 1862 ok
	movq xmm15, qword ptr [r15]                  # 1866 io
	movq r14, xmm15                              # 1871
.L1876:
	#   ix[0] = (uint8_t)r;   [r=rdx]
	mov byte ptr [r15 + 64], dl                  # 1876 ix
	#   p_shake256_2(x + 32, 64, ix, 2, b, 512);   [io=r14]
	mov qword ptr [r15 + 16], rdx                # 1880 r
	mov qword ptr [r15 + 38128], r14             # 1884 argument io
	lea rax, [r15 + 112]                         # 1891 &x+32
	mov qword ptr [r15 + 38136], rax             # 1895 argument m0
	mov ecx, 64                                  # 1902
	mov qword ptr [r15 + 38144], rcx             # 1907 argument m0_len
	lea rsi, [r15 + 64]                          # 1914 &ix
	mov qword ptr [r15 + 38152], rsi             # 1918 argument m1
	mov edi, 2                                   # 1925
	mov qword ptr [r15 + 38160], rdi             # 1930 argument m1_len
	lea r8, [r15 + 208]                          # 1937 &b
	mov qword ptr [r15 + 38168], r8              # 1944 argument out
	mov r9d, 512                                 # 1951
	mov qword ptr [r15 + 38176], r9              # 1957 argument out_len
	lea r15, [r15 + 38128]                       # 1964
	call m_shake256_2                            # 1971
	lea r15, [r15 - 38128]                       # 1976
	#   uint64_t a = p_bounded(io, s + 256 * r, b);
	mov eax, 256                                 # 1983
	movq xmm15, qword ptr [r15 + 16]             # 1988 r
	movq rcx, xmm15                              # 1994
	imul rax, rcx                                # 1999
	lea rax, [r15 + 4*rax + 21744]               # 2003 &s
	mov qword ptr [r15 + 38136], rax             # 2011 argument a
	movq xmm15, qword ptr [r15]                  # 2018 io
	movq rax, xmm15                              # 2023
	mov qword ptr [r15 + 38128], rax             # 2028 argument io
	lea rsi, [r15 + 208]                         # 2035 &b
	mov qword ptr [r15 + 38144], rsi             # 2042 argument s
	lea r15, [r15 + 38128]                       # 2049
	call m_bounded                               # 2056
	lea r15, [r15 - 38128]                       # 2061
	#   ok &= a;   [a=rax]
	movq xmm15, qword ptr [r15 + 8]              # 2068 ok
	movq rcx, xmm15                              # 2074
	{load} and rax, rcx                          # 2079
	# }
	movq xmm15, qword ptr [r15 + 16]             # 2082 r
	movq rdx, xmm15                              # 2088
	add rdx, 1                                   # 2093
	mov qword ptr [r15 + 8], rax                 # 2097 ok
	movq xmm15, qword ptr [r15]                  # 2101 io
	movq r14, xmm15                              # 2106
	cmp rdx, 8                                   # 2111
	jb .L1876                                    # 2115
	# if (ok == 0) {   [ok=rax]
	cmp rax, 0                                   # 2121
	jne .L2191                                   # 2125
	#   io->reply(io->ctx, pk, 0, pk, 0);   [io=r14]
	mov qword ptr [r15 + 38128], r14             # 2127 argument io
	lea rax, [r15 + 1488]                        # 2134 &pk
	mov qword ptr [r15 + 38136], rax             # 2141 argument p
	{load} xor edx, edx                          # 2148
	mov qword ptr [r15 + 38144], rdx             # 2150 argument len
	mov qword ptr [r15 + 38152], rax             # 2157 argument q
	mov qword ptr [r15 + 38160], rdx             # 2164 argument q_len
	lea r15, [r15 + 38128]                       # 2171
	call m_out2                                  # 2178
	lea r15, [r15 - 38128]                       # 2183
	#   return;
	ret                                          # 2190
.L2191:
	# p_pack(3, sk + 128, 768, s, 2048);   [io=r14]
	mov qword ptr [r15 + 38128], r14             # 2191 argument io
	mov eax, 3                                   # 2198
	mov qword ptr [r15 + 38136], rax             # 2203 argument c
	lea rdx, [r15 + 2928]                        # 2210 &sk+128
	mov qword ptr [r15 + 38144], rdx             # 2217 argument o
	mov ecx, 768                                 # 2224
	mov qword ptr [r15 + 38152], rcx             # 2229 argument o_len
	lea rsi, [r15 + 21744]                       # 2236 &s
	mov qword ptr [r15 + 38160], rsi             # 2243 argument a
	mov edi, 2048                                # 2250
	mov qword ptr [r15 + 38168], rdi             # 2255 argument a_len
	lea r15, [r15 + 38128]                       # 2262
	call m_pack                                  # 2269
	lea r15, [r15 - 38128]                       # 2274
	# p_ffrom(2, s, 2048);
	movq xmm15, qword ptr [r15]                  # 2281 io
	movq rax, xmm15                              # 2286
	mov qword ptr [r15 + 38128], rax             # 2291 argument io
	mov edx, 2                                   # 2298
	mov qword ptr [r15 + 38136], rdx             # 2303 argument x
	lea rcx, [r15 + 21744]                       # 2310 &s
	mov qword ptr [r15 + 38144], rcx             # 2317 argument a
	mov esi, 2048                                # 2324
	mov qword ptr [r15 + 38152], rsi             # 2329 argument a_len
	lea r15, [r15 + 38128]                       # 2336
	call m_ffrom                                 # 2343
	lea r15, [r15 - 38128]                       # 2348
	# p_fabar(t, A, s);
	movq xmm15, qword ptr [r15]                  # 2355 io
	movq rax, xmm15                              # 2360
	mov qword ptr [r15 + 38128], rax             # 2365 argument io
	lea rdx, [r15 + 29936]                       # 2372 &t
	mov qword ptr [r15 + 38136], rdx             # 2379 argument w
	lea rcx, [r15 + 5360]                        # 2386 &A
	mov qword ptr [r15 + 38144], rcx             # 2393 argument A
	lea rsi, [r15 + 21744]                       # 2400 &s
	mov qword ptr [r15 + 38152], rsi             # 2407 argument y
	lea r15, [r15 + 38128]                       # 2414
	call m_fabar                                 # 2421
	lea r15, [r15 - 38128]                       # 2426
	# p_split(u, t);
	movq xmm15, qword ptr [r15]                  # 2433 io
	movq rax, xmm15                              # 2438
	mov qword ptr [r15 + 38128], rax             # 2443 argument io
	lea rdx, [r15 + 34032]                       # 2450 &u
	mov qword ptr [r15 + 38136], rdx             # 2457 argument u
	lea rcx, [r15 + 29936]                       # 2464 &t
	mov qword ptr [r15 + 38144], rcx             # 2471 argument t
	lea r15, [r15 + 38128]                       # 2478
	call m_split                                 # 2485
	lea r15, [r15 - 38128]                       # 2490
	# p_pack(10, b, 1280, u, 1024);
	movq xmm15, qword ptr [r15]                  # 2497 io
	movq rax, xmm15                              # 2502
	mov qword ptr [r15 + 38128], rax             # 2507 argument io
	mov edx, 10                                  # 2514
	mov qword ptr [r15 + 38136], rdx             # 2519 argument c
	lea rcx, [r15 + 208]                         # 2526 &b
	mov qword ptr [r15 + 38144], rcx             # 2533 argument o
	mov esi, 1280                                # 2540
	mov qword ptr [r15 + 38152], rsi             # 2545 argument o_len
	lea rdi, [r15 + 34032]                       # 2552 &u
	mov qword ptr [r15 + 38160], rdi             # 2559 argument a
	mov r8d, 1024                                # 2566
	mov qword ptr [r15 + 38168], r8              # 2572 argument a_len
	lea r15, [r15 + 38128]                       # 2579
	call m_pack                                  # 2586
	lea r15, [r15 - 38128]                       # 2591
	# reveal(io, pk + 32, b, 1280);
	{load} xor r14d, r14d                        # 2598
.L2601:
	movzx eax, byte ptr [r15 + r14 + 208]        # 2601 b
	mov byte ptr [r15 + r14 + 1520], al          # 2610 pk+32
	add r14, 1                                   # 2618
	cmp r14, 1280                                # 2622
	jb .L2601                                    # 2629
	movq xmm15, qword ptr [r15]                  # 2631 io
	movq rax, xmm15                              # 2636
	mov qword ptr [r15 + 38128], rax             # 2641 argument io
	lea rdx, [r15 + 1520]                        # 2648 &pk+32
	mov qword ptr [r15 + 38136], rdx             # 2655 argument p
	mov ecx, 1280                                # 2662
	mov qword ptr [r15 + 38144], rcx             # 2667 argument len
	mov esi, 1                                   # 2674
	mov qword ptr [r15 + 38152], rsi             # 2679 argument word
	lea r15, [r15 + 38128]                       # 2686
	call m_out1                                  # 2693
	lea r15, [r15 - 38128]                       # 2698
	# p_pack(13, sk + 896, 1664, t, 1024);
	movq xmm15, qword ptr [r15]                  # 2705 io
	movq rax, xmm15                              # 2710
	mov qword ptr [r15 + 38128], rax             # 2715 argument io
	mov edx, 13                                  # 2722
	mov qword ptr [r15 + 38136], rdx             # 2727 argument c
	lea rcx, [r15 + 3696]                        # 2734 &sk+896
	mov qword ptr [r15 + 38144], rcx             # 2741 argument o
	mov esi, 1664                                # 2748
	mov qword ptr [r15 + 38152], rsi             # 2753 argument o_len
	lea rdi, [r15 + 29936]                       # 2760 &t
	mov qword ptr [r15 + 38160], rdi             # 2767 argument a
	mov r8d, 1024                                # 2774
	mov qword ptr [r15 + 38168], r8              # 2780 argument a_len
	lea r15, [r15 + 38128]                       # 2787
	call m_pack                                  # 2794
	lea r15, [r15 - 38128]                       # 2799
	# p_bcopy(sk, 32, x, 32);
	movq xmm15, qword ptr [r15]                  # 2806 io
	movq rax, xmm15                              # 2811
	mov qword ptr [r15 + 38128], rax             # 2816 argument io
	lea rdx, [r15 + 2800]                        # 2823 &sk
	mov qword ptr [r15 + 38136], rdx             # 2830 argument a
	mov ecx, 32                                  # 2837
	mov qword ptr [r15 + 38144], rcx             # 2842 argument a_len
	lea rsi, [r15 + 80]                          # 2849 &x
	mov qword ptr [r15 + 38152], rsi             # 2853 argument b
	mov qword ptr [r15 + 38160], rcx             # 2860 argument b_len
	lea r15, [r15 + 38128]                       # 2867
	call m_bcopy                                 # 2874
	lea r15, [r15 - 38128]                       # 2879
	# p_bcopy(sk + 32, 32, x + 96, 32);
	movq xmm15, qword ptr [r15]                  # 2886 io
	movq rax, xmm15                              # 2891
	mov qword ptr [r15 + 38128], rax             # 2896 argument io
	lea rdx, [r15 + 2832]                        # 2903 &sk+32
	mov qword ptr [r15 + 38136], rdx             # 2910 argument a
	mov ecx, 32                                  # 2917
	mov qword ptr [r15 + 38144], rcx             # 2922 argument a_len
	lea rsi, [r15 + 176]                         # 2929 &x+96
	mov qword ptr [r15 + 38152], rsi             # 2936 argument b
	mov qword ptr [r15 + 38160], rcx             # 2943 argument b_len
	lea r15, [r15 + 38128]                       # 2950
	call m_bcopy                                 # 2957
	lea r15, [r15 - 38128]                       # 2962
	# p_shake256_1(pk, 1312, sk + 64, 64);
	movq xmm15, qword ptr [r15]                  # 2969 io
	movq rax, xmm15                              # 2974
	mov qword ptr [r15 + 38128], rax             # 2979 argument io
	lea rdx, [r15 + 1488]                        # 2986 &pk
	mov qword ptr [r15 + 38136], rdx             # 2993 argument m0
	mov ecx, 1312                                # 3000
	mov qword ptr [r15 + 38144], rcx             # 3005 argument m0_len
	lea rsi, [r15 + 2864]                        # 3012 &sk+64
	mov qword ptr [r15 + 38152], rsi             # 3019 argument out
	mov edi, 64                                  # 3026
	mov qword ptr [r15 + 38160], rdi             # 3031 argument out_len
	lea r15, [r15 + 38128]                       # 3038
	call m_shake256_1                            # 3045
	lea r15, [r15 - 38128]                       # 3050
	# io->reply(io->ctx, pk, 1312, sk, 2560);
	movq xmm15, qword ptr [r15]                  # 3057 io
	movq rax, xmm15                              # 3062
	mov qword ptr [r15 + 38128], rax             # 3067 argument io
	lea rax, [r15 + 1488]                        # 3074 &pk
	mov qword ptr [r15 + 38136], rax             # 3081 argument p
	mov edx, 1312                                # 3088
	mov qword ptr [r15 + 38144], rdx             # 3093 argument len
	lea rcx, [r15 + 2800]                        # 3100 &sk
	mov qword ptr [r15 + 38152], rcx             # 3107 argument q
	mov esi, 2560                                # 3114
	mov qword ptr [r15 + 38160], rsi             # 3119 argument q_len
	lea r15, [r15 + 38128]                       # 3126
	call m_out2                                  # 3133
	lea r15, [r15 - 38128]                       # 3138
	{load} xor eax, eax                          # 3145
	ret                                          # 3147
	.fill 20, 1, 204

# sign(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32])
# frame of 2560 bytes at r15: arguments and saved values from 0, mu from 64, sig from 128
m_sign:
	pxor xmm0, xmm0                              # 3168
	lea rax, [r15 + 64]                          # 3172 &mu
	lea rdx, [r15 + 2560]                        # 3176 &next frame
.L3183:
	movdqu xmmword ptr [rax], xmm0               # 3183 zeros
	lea rax, [rax + 16]                          # 3187
	{load} cmp rax, rdx                          # 3191
	jb .L3183                                    # 3194
	# if (priv_len != 2560) {
	movq xmm15, qword ptr [r15 + 48]             # 3196 priv_len
	movq rax, xmm15                              # 3202
	{load} cmp rax, 2560                         # 3207
	je .L3290                                    # 3214
	#   io->reply(io->ctx, sig, 0, sig, 0);
	movq xmm15, qword ptr [r15]                  # 3216 io
	movq rax, xmm15                              # 3221
	mov qword ptr [r15 + 2560], rax              # 3226 argument io
	lea rax, [r15 + 128]                         # 3233 &sig
	mov qword ptr [r15 + 2568], rax              # 3240 argument p
	{load} xor ecx, ecx                          # 3247
	mov qword ptr [r15 + 2576], rcx              # 3249 argument len
	mov qword ptr [r15 + 2584], rax              # 3256 argument q
	mov qword ptr [r15 + 2592], rcx              # 3263 argument q_len
	lea r15, [r15 + 2560]                        # 3270
	call m_out2                                  # 3277
	lea r15, [r15 - 2560]                        # 3282
	#   return;
	ret                                          # 3289
.L3290:
	# p_shake256_2(priv + 64, 64, msg, msg_len, mu, 64);
	movq xmm15, qword ptr [r15 + 40]             # 3290 priv
	movq rax, xmm15                              # 3296
	lea rcx, [rax + 64]                          # 3301
	mov qword ptr [r15 + 2568], rcx              # 3305 argument m0
	movq xmm15, qword ptr [r15]                  # 3312 io
	movq rcx, xmm15                              # 3317
	mov qword ptr [r15 + 2560], rcx              # 3322 argument io
	mov esi, 64                                  # 3329
	mov qword ptr [r15 + 2576], rsi              # 3334 argument m0_len
	movq xmm15, qword ptr [r15 + 24]             # 3341 msg
	movq rdi, xmm15                              # 3347
	mov qword ptr [r15 + 2584], rdi              # 3352 argument m1
	movq xmm15, qword ptr [r15 + 32]             # 3359 msg_len
	movq rdi, xmm15                              # 3365
	mov qword ptr [r15 + 2592], rdi              # 3370 argument m1_len
	lea rdi, [r15 + 64]                          # 3377 &mu
	mov qword ptr [r15 + 2600], rdi              # 3381 argument out
	mov qword ptr [r15 + 2608], rsi              # 3388 argument out_len
	lea r15, [r15 + 2560]                        # 3395
	call m_shake256_2                            # 3402
	lea r15, [r15 - 2560]                        # 3407
	# uint64_t ok = p_signing(io, 0, sig, priv, mu, coins);
	movq xmm15, qword ptr [r15]                  # 3414 io
	movq rax, xmm15                              # 3419
	mov qword ptr [r15 + 2560], rax              # 3424 argument io
	{load} xor edx, edx                          # 3431
	mov qword ptr [r15 + 2568], rdx              # 3433 argument quick
	lea rcx, [r15 + 128]                         # 3440 &sig
	mov qword ptr [r15 + 2576], rcx              # 3447 argument sig
	movq xmm15, qword ptr [r15 + 40]             # 3454 priv
	movq rsi, xmm15                              # 3460
	mov qword ptr [r15 + 2584], rsi              # 3465 argument sk
	lea rsi, [r15 + 64]                          # 3472 &mu
	mov qword ptr [r15 + 2592], rsi              # 3476 argument mu
	movq xmm15, qword ptr [r15 + 56]             # 3483 coins
	movq rdi, xmm15                              # 3489
	mov qword ptr [r15 + 2600], rdi              # 3494 argument rnd
	lea r15, [r15 + 2560]                        # 3501
	call m_signing                               # 3508
	lea r15, [r15 - 2560]                        # 3513
	# io->reply(io->ctx, sig, 2420 * ok, sig, 0);   [ok=rax]
	mov edx, 2420                                # 3520
	imul rdx, rax                                # 3525
	mov qword ptr [r15 + 2576], rdx              # 3529 argument len
	movq xmm15, qword ptr [r15]                  # 3536 io
	movq rax, xmm15                              # 3541
	mov qword ptr [r15 + 2560], rax              # 3546 argument io
	lea rax, [r15 + 128]                         # 3553 &sig
	mov qword ptr [r15 + 2568], rax              # 3560 argument p
	mov qword ptr [r15 + 2584], rax              # 3567 argument q
	{load} xor edx, edx                          # 3574
	mov qword ptr [r15 + 2592], rdx              # 3576 argument q_len
	lea r15, [r15 + 2560]                        # 3583
	call m_out2                                  # 3590
	lea r15, [r15 - 2560]                        # 3595
	{load} xor eax, eax                          # 3602
	ret                                          # 3604
	.fill 27, 1, 204

# sign_mu(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32])
# frame of 2560 bytes at r15: arguments and saved values from 0, mu from 64, sig from 128
m_sign_mu:
	pxor xmm0, xmm0                              # 3632
	lea rax, [r15 + 64]                          # 3636 &mu
	lea rdx, [r15 + 2560]                        # 3640 &next frame
.L3647:
	movdqu xmmword ptr [rax], xmm0               # 3647 zeros
	lea rax, [rax + 16]                          # 3651
	{load} cmp rax, rdx                          # 3655
	jb .L3647                                    # 3658
	# if (priv_len != 2560 || msg_len != 64) {
	movq xmm15, qword ptr [r15 + 48]             # 3660 priv_len
	movq rax, xmm15                              # 3666
	{load} cmp rax, 2560                         # 3671
	setne al                                     # 3678
	movzx eax, al                                # 3681
	movq xmm15, qword ptr [r15 + 32]             # 3684 msg_len
	movq rcx, xmm15                              # 3690
	cmp rcx, 64                                  # 3695
	setne sil                                    # 3699
	movzx esi, sil                               # 3703
	{load} or eax, esi                           # 3707
	cmp rax, 0                                   # 3709
	je .L3789                                    # 3713
	#   io->reply(io->ctx, sig, 0, sig, 0);
	movq xmm15, qword ptr [r15]                  # 3715 io
	movq rax, xmm15                              # 3720
	mov qword ptr [r15 + 2560], rax              # 3725 argument io
	lea rax, [r15 + 128]                         # 3732 &sig
	mov qword ptr [r15 + 2568], rax              # 3739 argument p
	{load} xor ecx, ecx                          # 3746
	mov qword ptr [r15 + 2576], rcx              # 3748 argument len
	mov qword ptr [r15 + 2584], rax              # 3755 argument q
	mov qword ptr [r15 + 2592], rcx              # 3762 argument q_len
	lea r15, [r15 + 2560]                        # 3769
	call m_out2                                  # 3776
	lea r15, [r15 - 2560]                        # 3781
	#   return;
	ret                                          # 3788
.L3789:
	# p_bcopy(mu, 64, msg, msg_len);   [msg_len=rcx]
	mov qword ptr [r15 + 2592], rcx              # 3789 argument b_len
	movq xmm15, qword ptr [r15]                  # 3796 io
	movq rax, xmm15                              # 3801
	mov qword ptr [r15 + 2560], rax              # 3806 argument io
	lea rcx, [r15 + 64]                          # 3813 &mu
	mov qword ptr [r15 + 2568], rcx              # 3817 argument a
	mov esi, 64                                  # 3824
	mov qword ptr [r15 + 2576], rsi              # 3829 argument a_len
	movq xmm15, qword ptr [r15 + 24]             # 3836 msg
	movq rdi, xmm15                              # 3842
	mov qword ptr [r15 + 2584], rdi              # 3847 argument b
	lea r15, [r15 + 2560]                        # 3854
	call m_bcopy                                 # 3861
	lea r15, [r15 - 2560]                        # 3866
	# uint64_t ok = p_signing(io, 0, sig, priv, mu, coins);
	movq xmm15, qword ptr [r15]                  # 3873 io
	movq rax, xmm15                              # 3878
	mov qword ptr [r15 + 2560], rax              # 3883 argument io
	{load} xor edx, edx                          # 3890
	mov qword ptr [r15 + 2568], rdx              # 3892 argument quick
	lea rcx, [r15 + 128]                         # 3899 &sig
	mov qword ptr [r15 + 2576], rcx              # 3906 argument sig
	movq xmm15, qword ptr [r15 + 40]             # 3913 priv
	movq rsi, xmm15                              # 3919
	mov qword ptr [r15 + 2584], rsi              # 3924 argument sk
	lea rsi, [r15 + 64]                          # 3931 &mu
	mov qword ptr [r15 + 2592], rsi              # 3935 argument mu
	movq xmm15, qword ptr [r15 + 56]             # 3942 coins
	movq rdi, xmm15                              # 3948
	mov qword ptr [r15 + 2600], rdi              # 3953 argument rnd
	lea r15, [r15 + 2560]                        # 3960
	call m_signing                               # 3967
	lea r15, [r15 - 2560]                        # 3972
	# io->reply(io->ctx, sig, 2420 * ok, sig, 0);   [ok=rax]
	mov edx, 2420                                # 3979
	imul rdx, rax                                # 3984
	mov qword ptr [r15 + 2576], rdx              # 3988 argument len
	movq xmm15, qword ptr [r15]                  # 3995 io
	movq rax, xmm15                              # 4000
	mov qword ptr [r15 + 2560], rax              # 4005 argument io
	lea rax, [r15 + 128]                         # 4012 &sig
	mov qword ptr [r15 + 2568], rax              # 4019 argument p
	mov qword ptr [r15 + 2584], rax              # 4026 argument q
	{load} xor edx, edx                          # 4033
	mov qword ptr [r15 + 2592], rdx              # 4035 argument q_len
	lea r15, [r15 + 2560]                        # 4042
	call m_out2                                  # 4049
	lea r15, [r15 - 2560]                        # 4054
	{load} xor eax, eax                          # 4061
	ret                                          # 4063
	.fill 16, 1, 204

# quick(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32])
# frame of 2560 bytes at r15: arguments and saved values from 0, mu from 64, sig from 128
m_quick:
	pxor xmm0, xmm0                              # 4080
	lea rax, [r15 + 64]                          # 4084 &mu
	lea rdx, [r15 + 2560]                        # 4088 &next frame
.L4095:
	movdqu xmmword ptr [rax], xmm0               # 4095 zeros
	lea rax, [rax + 16]                          # 4099
	{load} cmp rax, rdx                          # 4103
	jb .L4095                                    # 4106
	# if (priv_len != 2560) {
	movq xmm15, qword ptr [r15 + 48]             # 4108 priv_len
	movq rax, xmm15                              # 4114
	{load} cmp rax, 2560                         # 4119
	je .L4202                                    # 4126
	#   io->reply(io->ctx, sig, 0, sig, 0);
	movq xmm15, qword ptr [r15]                  # 4128 io
	movq rax, xmm15                              # 4133
	mov qword ptr [r15 + 2560], rax              # 4138 argument io
	lea rax, [r15 + 128]                         # 4145 &sig
	mov qword ptr [r15 + 2568], rax              # 4152 argument p
	{load} xor ecx, ecx                          # 4159
	mov qword ptr [r15 + 2576], rcx              # 4161 argument len
	mov qword ptr [r15 + 2584], rax              # 4168 argument q
	mov qword ptr [r15 + 2592], rcx              # 4175 argument q_len
	lea r15, [r15 + 2560]                        # 4182
	call m_out2                                  # 4189
	lea r15, [r15 - 2560]                        # 4194
	#   return;
	ret                                          # 4201
.L4202:
	# p_shake256_2(priv + 64, 64, msg, msg_len, mu, 64);
	movq xmm15, qword ptr [r15 + 40]             # 4202 priv
	movq rax, xmm15                              # 4208
	lea rcx, [rax + 64]                          # 4213
	mov qword ptr [r15 + 2568], rcx              # 4217 argument m0
	movq xmm15, qword ptr [r15]                  # 4224 io
	movq rcx, xmm15                              # 4229
	mov qword ptr [r15 + 2560], rcx              # 4234 argument io
	mov esi, 64                                  # 4241
	mov qword ptr [r15 + 2576], rsi              # 4246 argument m0_len
	movq xmm15, qword ptr [r15 + 24]             # 4253 msg
	movq rdi, xmm15                              # 4259
	mov qword ptr [r15 + 2584], rdi              # 4264 argument m1
	movq xmm15, qword ptr [r15 + 32]             # 4271 msg_len
	movq rdi, xmm15                              # 4277
	mov qword ptr [r15 + 2592], rdi              # 4282 argument m1_len
	lea rdi, [r15 + 64]                          # 4289 &mu
	mov qword ptr [r15 + 2600], rdi              # 4293 argument out
	mov qword ptr [r15 + 2608], rsi              # 4300 argument out_len
	lea r15, [r15 + 2560]                        # 4307
	call m_shake256_2                            # 4314
	lea r15, [r15 - 2560]                        # 4319
	# uint64_t ok = p_signing(io, 1, sig, priv, mu, coins);
	movq xmm15, qword ptr [r15]                  # 4326 io
	movq rax, xmm15                              # 4331
	mov qword ptr [r15 + 2560], rax              # 4336 argument io
	mov edx, 1                                   # 4343
	mov qword ptr [r15 + 2568], rdx              # 4348 argument quick
	lea rcx, [r15 + 128]                         # 4355 &sig
	mov qword ptr [r15 + 2576], rcx              # 4362 argument sig
	movq xmm15, qword ptr [r15 + 40]             # 4369 priv
	movq rsi, xmm15                              # 4375
	mov qword ptr [r15 + 2584], rsi              # 4380 argument sk
	lea rsi, [r15 + 64]                          # 4387 &mu
	mov qword ptr [r15 + 2592], rsi              # 4391 argument mu
	movq xmm15, qword ptr [r15 + 56]             # 4398 coins
	movq rdi, xmm15                              # 4404
	mov qword ptr [r15 + 2600], rdi              # 4409 argument rnd
	lea r15, [r15 + 2560]                        # 4416
	call m_signing                               # 4423
	lea r15, [r15 - 2560]                        # 4428
	# io->reply(io->ctx, sig, 2420 * ok, sig, 0);   [ok=rax]
	mov edx, 2420                                # 4435
	imul rdx, rax                                # 4440
	mov qword ptr [r15 + 2576], rdx              # 4444 argument len
	movq xmm15, qword ptr [r15]                  # 4451 io
	movq rax, xmm15                              # 4456
	mov qword ptr [r15 + 2560], rax              # 4461 argument io
	lea rax, [r15 + 128]                         # 4468 &sig
	mov qword ptr [r15 + 2568], rax              # 4475 argument p
	mov qword ptr [r15 + 2584], rax              # 4482 argument q
	{load} xor edx, edx                          # 4489
	mov qword ptr [r15 + 2592], rdx              # 4491 argument q_len
	lea r15, [r15 + 2560]                        # 4498
	call m_out2                                  # 4505
	lea r15, [r15 - 2560]                        # 4510
	{load} xor eax, eax                          # 4517
	ret                                          # 4519
	.fill 24, 1, 204

# quick_mu(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32])
# frame of 2560 bytes at r15: arguments and saved values from 0, mu from 64, sig from 128
m_quick_mu:
	pxor xmm0, xmm0                              # 4544
	lea rax, [r15 + 64]                          # 4548 &mu
	lea rdx, [r15 + 2560]                        # 4552 &next frame
.L4559:
	movdqu xmmword ptr [rax], xmm0               # 4559 zeros
	lea rax, [rax + 16]                          # 4563
	{load} cmp rax, rdx                          # 4567
	jb .L4559                                    # 4570
	# if (priv_len != 2560 || msg_len != 64) {
	movq xmm15, qword ptr [r15 + 48]             # 4572 priv_len
	movq rax, xmm15                              # 4578
	{load} cmp rax, 2560                         # 4583
	setne al                                     # 4590
	movzx eax, al                                # 4593
	movq xmm15, qword ptr [r15 + 32]             # 4596 msg_len
	movq rcx, xmm15                              # 4602
	cmp rcx, 64                                  # 4607
	setne sil                                    # 4611
	movzx esi, sil                               # 4615
	{load} or eax, esi                           # 4619
	cmp rax, 0                                   # 4621
	je .L4701                                    # 4625
	#   io->reply(io->ctx, sig, 0, sig, 0);
	movq xmm15, qword ptr [r15]                  # 4627 io
	movq rax, xmm15                              # 4632
	mov qword ptr [r15 + 2560], rax              # 4637 argument io
	lea rax, [r15 + 128]                         # 4644 &sig
	mov qword ptr [r15 + 2568], rax              # 4651 argument p
	{load} xor ecx, ecx                          # 4658
	mov qword ptr [r15 + 2576], rcx              # 4660 argument len
	mov qword ptr [r15 + 2584], rax              # 4667 argument q
	mov qword ptr [r15 + 2592], rcx              # 4674 argument q_len
	lea r15, [r15 + 2560]                        # 4681
	call m_out2                                  # 4688
	lea r15, [r15 - 2560]                        # 4693
	#   return;
	ret                                          # 4700
.L4701:
	# p_bcopy(mu, 64, msg, msg_len);   [msg_len=rcx]
	mov qword ptr [r15 + 2592], rcx              # 4701 argument b_len
	movq xmm15, qword ptr [r15]                  # 4708 io
	movq rax, xmm15                              # 4713
	mov qword ptr [r15 + 2560], rax              # 4718 argument io
	lea rcx, [r15 + 64]                          # 4725 &mu
	mov qword ptr [r15 + 2568], rcx              # 4729 argument a
	mov esi, 64                                  # 4736
	mov qword ptr [r15 + 2576], rsi              # 4741 argument a_len
	movq xmm15, qword ptr [r15 + 24]             # 4748 msg
	movq rdi, xmm15                              # 4754
	mov qword ptr [r15 + 2584], rdi              # 4759 argument b
	lea r15, [r15 + 2560]                        # 4766
	call m_bcopy                                 # 4773
	lea r15, [r15 - 2560]                        # 4778
	# uint64_t ok = p_signing(io, 1, sig, priv, mu, coins);
	movq xmm15, qword ptr [r15]                  # 4785 io
	movq rax, xmm15                              # 4790
	mov qword ptr [r15 + 2560], rax              # 4795 argument io
	mov edx, 1                                   # 4802
	mov qword ptr [r15 + 2568], rdx              # 4807 argument quick
	lea rcx, [r15 + 128]                         # 4814 &sig
	mov qword ptr [r15 + 2576], rcx              # 4821 argument sig
	movq xmm15, qword ptr [r15 + 40]             # 4828 priv
	movq rsi, xmm15                              # 4834
	mov qword ptr [r15 + 2584], rsi              # 4839 argument sk
	lea rsi, [r15 + 64]                          # 4846 &mu
	mov qword ptr [r15 + 2592], rsi              # 4850 argument mu
	movq xmm15, qword ptr [r15 + 56]             # 4857 coins
	movq rdi, xmm15                              # 4863
	mov qword ptr [r15 + 2600], rdi              # 4868 argument rnd
	lea r15, [r15 + 2560]                        # 4875
	call m_signing                               # 4882
	lea r15, [r15 - 2560]                        # 4887
	# io->reply(io->ctx, sig, 2420 * ok, sig, 0);   [ok=rax]
	mov edx, 2420                                # 4894
	imul rdx, rax                                # 4899
	mov qword ptr [r15 + 2576], rdx              # 4903 argument len
	movq xmm15, qword ptr [r15]                  # 4910 io
	movq rax, xmm15                              # 4915
	mov qword ptr [r15 + 2560], rax              # 4920 argument io
	lea rax, [r15 + 128]                         # 4927 &sig
	mov qword ptr [r15 + 2568], rax              # 4934 argument p
	mov qword ptr [r15 + 2584], rax              # 4941 argument q
	{load} xor edx, edx                          # 4948
	mov qword ptr [r15 + 2592], rdx              # 4950 argument q_len
	lea r15, [r15 + 2560]                        # 4957
	call m_out2                                  # 4964
	lea r15, [r15 - 2560]                        # 4969
	{load} xor eax, eax                          # 4976
	ret                                          # 4978
	.fill 29, 1, 204

# verify(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len)
# frame of 35456 bytes at r15: arguments and saved values from 0, out from 80, pk from 96, sig from 1408, h from 3840, A from 4864, tr from 21248, mu from 21312, c from 21376, z from 22400, t from 26496, w from 30592, b from 34688
m_verify:
	pxor xmm0, xmm0                              # 5008
	lea rax, [r15 + 80]                          # 5012 &out
	lea rdx, [r15 + 35456]                       # 5016 &next frame
.L5023:
	movdqu xmmword ptr [rax], xmm0               # 5023 zeros
	lea rax, [rax + 16]                          # 5027
	{load} cmp rax, rdx                          # 5031
	jb .L5023                                    # 5034
	# if (inp_len != 1312 || priv_len != 2420) {
	movq xmm15, qword ptr [r15 + 16]             # 5036 inp_len
	movq rax, xmm15                              # 5042
	{load} cmp rax, 1312                         # 5047
	setne cl                                     # 5054
	movzx ecx, cl                                # 5057
	movq xmm15, qword ptr [r15 + 48]             # 5060 priv_len
	movq rsi, xmm15                              # 5066
	cmp rsi, 2420                                # 5071
	setne sil                                    # 5078
	movzx esi, sil                               # 5082
	{load} or ecx, esi                           # 5086
	cmp rcx, 0                                   # 5088
	je .L5170                                    # 5092
	#   io->reply(io->ctx, out, 1, out, 0);
	movq xmm15, qword ptr [r15]                  # 5094 io
	movq rax, xmm15                              # 5099
	mov qword ptr [r15 + 35456], rax             # 5104 argument io
	lea rax, [r15 + 80]                          # 5111 &out
	mov qword ptr [r15 + 35464], rax             # 5115 argument p
	mov ecx, 1                                   # 5122
	mov qword ptr [r15 + 35472], rcx             # 5127 argument len
	mov qword ptr [r15 + 35480], rax             # 5134 argument q
	{load} xor esi, esi                          # 5141
	mov qword ptr [r15 + 35488], rsi             # 5143 argument q_len
	lea r15, [r15 + 35456]                       # 5150
	call m_out2                                  # 5157
	lea r15, [r15 - 35456]                       # 5162
	#   return;
	ret                                          # 5169
.L5170:
	# p_bcopy(pk, 1312, inp, inp_len);   [inp_len=rax]
	mov qword ptr [r15 + 35488], rax             # 5170 argument b_len
	movq xmm15, qword ptr [r15]                  # 5177 io
	movq rax, xmm15                              # 5182
	mov qword ptr [r15 + 35456], rax             # 5187 argument io
	lea rcx, [r15 + 96]                          # 5194 &pk
	mov qword ptr [r15 + 35464], rcx             # 5198 argument a
	mov esi, 1312                                # 5205
	mov qword ptr [r15 + 35472], rsi             # 5210 argument a_len
	movq xmm15, qword ptr [r15 + 8]              # 5217 inp
	movq rdi, xmm15                              # 5223
	mov qword ptr [r15 + 35480], rdi             # 5228 argument b
	lea r15, [r15 + 35456]                       # 5235
	call m_bcopy                                 # 5242
	lea r15, [r15 - 35456]                       # 5247
	# reveal(io, sig, priv, priv_len);
	{load} xor r14d, r14d                        # 5254
	movq xmm15, qword ptr [r15 + 40]             # 5257 priv
	movq r13, xmm15                              # 5263
.L5268:
	movzx eax, byte ptr [r13 + r14]              # 5268
	mov byte ptr [r15 + r14 + 1408], al          # 5274 sig
	add r14, 1                                   # 5282
	cmp r14, 2420                                # 5286
	jb .L5268                                    # 5293
	movq xmm15, qword ptr [r15]                  # 5295 io
	movq rax, xmm15                              # 5300
	mov qword ptr [r15 + 35456], rax             # 5305 argument io
	lea rdx, [r15 + 1408]                        # 5312 &sig
	mov qword ptr [r15 + 35464], rdx             # 5319 argument p
	mov ecx, 2420                                # 5326
	mov qword ptr [r15 + 35472], rcx             # 5331 argument len
	mov esi, 1                                   # 5338
	mov qword ptr [r15 + 35480], rsi             # 5343 argument word
	lea r15, [r15 + 35456]                       # 5350
	call m_out1                                  # 5357
	lea r15, [r15 - 35456]                       # 5362
	# p_unpack18(z, 1024, sig + 32, 2304);
	movq xmm15, qword ptr [r15]                  # 5369 io
	movq rax, xmm15                              # 5374
	mov qword ptr [r15 + 35456], rax             # 5379 argument io
	lea rdx, [r15 + 22400]                       # 5386 &z
	mov qword ptr [r15 + 35464], rdx             # 5393 argument a
	mov ecx, 1024                                # 5400
	mov qword ptr [r15 + 35472], rcx             # 5405 argument a_len
	lea rsi, [r15 + 1440]                        # 5412 &sig+32
	mov qword ptr [r15 + 35480], rsi             # 5419 argument o
	mov edi, 2304                                # 5426
	mov qword ptr [r15 + 35488], rdi             # 5431 argument o_len
	lea r15, [r15 + 35456]                       # 5438
	call m_unpack18                              # 5445
	lea r15, [r15 - 35456]                       # 5450
	# uint64_t ok = p_unhint(h, sig + 2336);
	movq xmm15, qword ptr [r15]                  # 5457 io
	movq rax, xmm15                              # 5462
	mov qword ptr [r15 + 35456], rax             # 5467 argument io
	lea rdx, [r15 + 3840]                        # 5474 &h
	mov qword ptr [r15 + 35464], rdx             # 5481 argument h
	lea rcx, [r15 + 3744]                        # 5488 &sig+2336
	mov qword ptr [r15 + 35472], rcx             # 5495 argument y
	lea r15, [r15 + 35456]                       # 5502
	call m_unhint                                # 5509
	lea r15, [r15 - 35456]                       # 5514
	# uint64_t vin_r = p_vin(79, 262066, z, 1024);
	mov qword ptr [r15 + 8], rax                 # 5521 ok
	movq xmm15, qword ptr [r15]                  # 5525 io
	movq rdx, xmm15                              # 5530
	mov qword ptr [r15 + 35456], rdx             # 5535 argument io
	mov ecx, 79                                  # 5542
	mov qword ptr [r15 + 35464], rcx             # 5547 argument lo
	mov esi, 262066                              # 5554
	mov qword ptr [r15 + 35472], rsi             # 5559 argument hi
	lea rdi, [r15 + 22400]                       # 5566 &z
	mov qword ptr [r15 + 35480], rdi             # 5573 argument a
	mov r8d, 1024                                # 5580
	mov qword ptr [r15 + 35488], r8              # 5586 argument a_len
	lea r15, [r15 + 35456]                       # 5593
	call m_vin                                   # 5600
	lea r15, [r15 - 35456]                       # 5605
	# if (ok == 0 || vin_r == 0) {   [vin_r=rax]
	movq xmm15, qword ptr [r15 + 8]              # 5612 ok
	movq rdx, xmm15                              # 5618
	cmp rdx, 0                                   # 5623
	sete dl                                      # 5627
	movzx edx, dl                                # 5630
	cmp rax, 0                                   # 5633
	sete al                                      # 5637
	movzx eax, al                                # 5640
	{load} or edx, eax                           # 5643
	cmp rdx, 0                                   # 5645
	je .L5727                                    # 5649
	#   io->reply(io->ctx, out, 1, out, 0);
	movq xmm15, qword ptr [r15]                  # 5651 io
	movq rax, xmm15                              # 5656
	mov qword ptr [r15 + 35456], rax             # 5661 argument io
	lea rax, [r15 + 80]                          # 5668 &out
	mov qword ptr [r15 + 35464], rax             # 5672 argument p
	mov edx, 1                                   # 5679
	mov qword ptr [r15 + 35472], rdx             # 5684 argument len
	mov qword ptr [r15 + 35480], rax             # 5691 argument q
	{load} xor ecx, ecx                          # 5698
	mov qword ptr [r15 + 35488], rcx             # 5700 argument q_len
	lea r15, [r15 + 35456]                       # 5707
	call m_out2                                  # 5714
	lea r15, [r15 - 35456]                       # 5719
	#   return;
	ret                                          # 5726
.L5727:
	# ok = p_expand(A, pk);
	movq xmm15, qword ptr [r15]                  # 5727 io
	movq rax, xmm15                              # 5732
	mov qword ptr [r15 + 35456], rax             # 5737 argument io
	lea rdx, [r15 + 4864]                        # 5744 &A
	mov qword ptr [r15 + 35464], rdx             # 5751 argument A
	lea rcx, [r15 + 96]                          # 5758 &pk
	mov qword ptr [r15 + 35472], rcx             # 5762 argument rho
	lea r15, [r15 + 35456]                       # 5769
	call m_expand                                # 5776
	lea r15, [r15 - 35456]                       # 5781
	# uint64_t full = p_open_ball(c, sig);
	mov qword ptr [r15 + 8], rax                 # 5788 ok
	movq xmm15, qword ptr [r15]                  # 5792 io
	movq rdx, xmm15                              # 5797
	mov qword ptr [r15 + 35456], rdx             # 5802 argument io
	lea rcx, [r15 + 21376]                       # 5809 &c
	mov qword ptr [r15 + 35464], rcx             # 5816 argument c
	lea rsi, [r15 + 1408]                        # 5823 &sig
	mov qword ptr [r15 + 35472], rsi             # 5830 argument ct
	lea r15, [r15 + 35456]                       # 5837
	call m_open_ball                             # 5844
	lea r15, [r15 - 35456]                       # 5849
	# if (ok == 0 || full == 0) {   [full=rax]
	movq xmm15, qword ptr [r15 + 8]              # 5856 ok
	movq rdx, xmm15                              # 5862
	cmp rdx, 0                                   # 5867
	sete dl                                      # 5871
	movzx edx, dl                                # 5874
	cmp rax, 0                                   # 5877
	sete al                                      # 5881
	movzx eax, al                                # 5884
	{load} or edx, eax                           # 5887
	cmp rdx, 0                                   # 5889
	je .L5971                                    # 5893
	#   io->reply(io->ctx, out, 1, out, 0);
	movq xmm15, qword ptr [r15]                  # 5895 io
	movq rax, xmm15                              # 5900
	mov qword ptr [r15 + 35456], rax             # 5905 argument io
	lea rax, [r15 + 80]                          # 5912 &out
	mov qword ptr [r15 + 35464], rax             # 5916 argument p
	mov edx, 1                                   # 5923
	mov qword ptr [r15 + 35472], rdx             # 5928 argument len
	mov qword ptr [r15 + 35480], rax             # 5935 argument q
	{load} xor ecx, ecx                          # 5942
	mov qword ptr [r15 + 35488], rcx             # 5944 argument q_len
	lea r15, [r15 + 35456]                       # 5951
	call m_out2                                  # 5958
	lea r15, [r15 - 35456]                       # 5963
	#   return;
	ret                                          # 5970
.L5971:
	# p_shake256_1(pk, 1312, tr, 64);
	movq xmm15, qword ptr [r15]                  # 5971 io
	movq rax, xmm15                              # 5976
	mov qword ptr [r15 + 35456], rax             # 5981 argument io
	lea rdx, [r15 + 96]                          # 5988 &pk
	mov qword ptr [r15 + 35464], rdx             # 5992 argument m0
	mov ecx, 1312                                # 5999
	mov qword ptr [r15 + 35472], rcx             # 6004 argument m0_len
	lea rsi, [r15 + 21248]                       # 6011 &tr
	mov qword ptr [r15 + 35480], rsi             # 6018 argument out
	mov edi, 64                                  # 6025
	mov qword ptr [r15 + 35488], rdi             # 6030 argument out_len
	lea r15, [r15 + 35456]                       # 6037
	call m_shake256_1                            # 6044
	lea r15, [r15 - 35456]                       # 6049
	# p_shake256_2(tr, 64, msg, msg_len, mu, 64);
	movq xmm15, qword ptr [r15]                  # 6056 io
	movq rax, xmm15                              # 6061
	mov qword ptr [r15 + 35456], rax             # 6066 argument io
	lea rdx, [r15 + 21248]                       # 6073 &tr
	mov qword ptr [r15 + 35464], rdx             # 6080 argument m0
	mov ecx, 64                                  # 6087
	mov qword ptr [r15 + 35472], rcx             # 6092 argument m0_len
	movq xmm15, qword ptr [r15 + 24]             # 6099 msg
	movq rsi, xmm15                              # 6105
	mov qword ptr [r15 + 35480], rsi             # 6110 argument m1
	movq xmm15, qword ptr [r15 + 32]             # 6117 msg_len
	movq rsi, xmm15                              # 6123
	mov qword ptr [r15 + 35488], rsi             # 6128 argument m1_len
	lea rsi, [r15 + 21312]                       # 6135 &mu
	mov qword ptr [r15 + 35496], rsi             # 6142 argument out
	mov qword ptr [r15 + 35504], rcx             # 6149 argument out_len
	lea r15, [r15 + 35456]                       # 6156
	call m_shake256_2                            # 6163
	lea r15, [r15 - 35456]                       # 6168
	# p_ffrom(131072, z, 1024);
	movq xmm15, qword ptr [r15]                  # 6175 io
	movq rax, xmm15                              # 6180
	mov qword ptr [r15 + 35456], rax             # 6185 argument io
	mov edx, 131072                              # 6192
	mov qword ptr [r15 + 35464], rdx             # 6197 argument x
	lea rcx, [r15 + 22400]                       # 6204 &z
	mov qword ptr [r15 + 35472], rcx             # 6211 argument a
	mov esi, 1024                                # 6218
	mov qword ptr [r15 + 35480], rsi             # 6223 argument a_len
	lea r15, [r15 + 35456]                       # 6230
	call m_ffrom                                 # 6237
	lea r15, [r15 - 35456]                       # 6242
	# p_unpack10(t, 1024, pk + 32, 1280);
	movq xmm15, qword ptr [r15]                  # 6249 io
	movq rax, xmm15                              # 6254
	mov qword ptr [r15 + 35456], rax             # 6259 argument io
	lea rdx, [r15 + 26496]                       # 6266 &t
	mov qword ptr [r15 + 35464], rdx             # 6273 argument a
	mov ecx, 1024                                # 6280
	mov qword ptr [r15 + 35472], rcx             # 6285 argument a_len
	lea rsi, [r15 + 128]                         # 6292 &pk+32
	mov qword ptr [r15 + 35480], rsi             # 6299 argument o
	mov edi, 1280                                # 6306
	mov qword ptr [r15 + 35488], rdi             # 6311 argument o_len
	lea r15, [r15 + 35456]                       # 6318
	call m_unpack10                              # 6325
	lea r15, [r15 - 35456]                       # 6330
	# for (uint64_t n = 0; n < 1024; n++) {
	{load} xor r14d, r14d                        # 6337
.L6340:
	#   t[n] = 8192 * t[n];   [n=r14]
	mov eax, dword ptr [r15 + 4*r14 + 26496]     # 6340 t
	imul eax, eax, 8192                          # 6348
	mov dword ptr [r15 + 4*r14 + 26496], eax     # 6354 t
	# }   [n=r14]
	add r14, 1                                   # 6362
	cmp r14, 1024                                # 6366
	jb .L6340                                    # 6373
	# p_fback(w, A, z, c, t);
	movq xmm15, qword ptr [r15]                  # 6375 io
	movq rax, xmm15                              # 6380
	mov qword ptr [r15 + 35456], rax             # 6385 argument io
	lea rdx, [r15 + 30592]                       # 6392 &w
	mov qword ptr [r15 + 35464], rdx             # 6399 argument w
	lea rcx, [r15 + 4864]                        # 6406 &A
	mov qword ptr [r15 + 35472], rcx             # 6413 argument A
	lea rsi, [r15 + 22400]                       # 6420 &z
	mov qword ptr [r15 + 35480], rsi             # 6427 argument z
	lea rdi, [r15 + 21376]                       # 6434 &c
	mov qword ptr [r15 + 35488], rdi             # 6441 argument c
	lea r8, [r15 + 26496]                        # 6448 &t
	mov qword ptr [r15 + 35496], r8              # 6455 argument t
	lea r15, [r15 + 35456]                       # 6462
	call m_fback                                 # 6469
	lea r15, [r15 - 35456]                       # 6474
	# for (uint64_t n = 0; n < 1024; n++) {
	{load} xor r14d, r14d                        # 6481
	mov r13d, 44                                 # 6484
.L6490:
	#   uint32_t use_hint_r = p_use_hint(h[n], w[n]);   [n=r14]
	movzx eax, byte ptr [r15 + r14 + 3840]       # 6490 h
	mov edx, dword ptr [r15 + 4*r14 + 30592]     # 6499 w
	#     use_hint: uint32_t u = p_top(r);   [r=rdx]
	#       top: return (((a + 127) >> 7) * 11275 + 8388608) >> 24;   [a=rdx]
	{load} mov rcx, rdx                          # 6507
	add ecx, 127                                 # 6510
	shr ecx, 7                                   # 6513
	imul ecx, ecx, 11275                         # 6516
	add ecx, 8388608                             # 6522
	shr ecx, 24                                  # 6528
	#     use_hint: if (h == 1) {   [h=rax]
	cmp rax, 1                                   # 6531
	jne .L6556                                   # 6535
	#       use_hint: if (u * 190464 < r) {   [u=rcx r=rdx]
	imul eax, ecx, 190464                        # 6537
	{load} cmp rax, rdx                          # 6543
	jae .L6553                                   # 6546
	#         use_hint: u += 1;   [u=rcx]
	add ecx, 1                                   # 6548
	jmp .L6556                                   # 6551
.L6553:
	#       use_hint: } else {
	#         use_hint: u += 43;   [u=rcx]
	add ecx, 43                                  # 6553
.L6556:
	#     use_hint: return u % 44;   [u=rcx]
	{load} mov rax, rcx                          # 6556
	{load} xor edx, edx                          # 6559
	div r13                                      # 6561
	imul rax, rax, 44                            # 6564
	{load} sub rcx, rax                          # 6568
	#   t[n] = use_hint_r;   [n=r14 use_hint_r=rcx]
	mov dword ptr [r15 + 4*r14 + 26496], ecx     # 6571 t
	# }   [n=r14]
	add r14, 1                                   # 6579
	cmp r14, 1024                                # 6583
	jb .L6490                                    # 6590
	# p_pack(6, b, 768, t, 1024);
	movq xmm15, qword ptr [r15]                  # 6592 io
	movq rax, xmm15                              # 6597
	mov qword ptr [r15 + 35456], rax             # 6602 argument io
	mov edx, 6                                   # 6609
	mov qword ptr [r15 + 35464], rdx             # 6614 argument c
	lea rcx, [r15 + 34688]                       # 6621 &b
	mov qword ptr [r15 + 35472], rcx             # 6628 argument o
	mov esi, 768                                 # 6635
	mov qword ptr [r15 + 35480], rsi             # 6640 argument o_len
	lea rdi, [r15 + 26496]                       # 6647 &t
	mov qword ptr [r15 + 35488], rdi             # 6654 argument a
	mov r8d, 1024                                # 6661
	mov qword ptr [r15 + 35496], r8              # 6667 argument a_len
	lea r15, [r15 + 35456]                       # 6674
	call m_pack                                  # 6681
	lea r15, [r15 - 35456]                       # 6686
	# p_shake256_2(mu, 64, b, 768, tr, 32);
	movq xmm15, qword ptr [r15]                  # 6693 io
	movq rax, xmm15                              # 6698
	mov qword ptr [r15 + 35456], rax             # 6703 argument io
	lea rdx, [r15 + 21312]                       # 6710 &mu
	mov qword ptr [r15 + 35464], rdx             # 6717 argument m0
	mov ecx, 64                                  # 6724
	mov qword ptr [r15 + 35472], rcx             # 6729 argument m0_len
	lea rsi, [r15 + 34688]                       # 6736 &b
	mov qword ptr [r15 + 35480], rsi             # 6743 argument m1
	mov edi, 768                                 # 6750
	mov qword ptr [r15 + 35488], rdi             # 6755 argument m1_len
	lea r8, [r15 + 21248]                        # 6762 &tr
	mov qword ptr [r15 + 35496], r8              # 6769 argument out
	mov r9d, 32                                  # 6776
	mov qword ptr [r15 + 35504], r9              # 6782 argument out_len
	lea r15, [r15 + 35456]                       # 6789
	call m_shake256_2                            # 6796
	lea r15, [r15 - 35456]                       # 6801
	# uint64_t same_r = p_same(tr, 32, sig, 32);
	movq xmm15, qword ptr [r15]                  # 6808 io
	movq rax, xmm15                              # 6813
	mov qword ptr [r15 + 35456], rax             # 6818 argument io
	lea rdx, [r15 + 21248]                       # 6825 &tr
	mov qword ptr [r15 + 35464], rdx             # 6832 argument a
	mov ecx, 32                                  # 6839
	mov qword ptr [r15 + 35472], rcx             # 6844 argument a_len
	lea rsi, [r15 + 1408]                        # 6851 &sig
	mov qword ptr [r15 + 35480], rsi             # 6858 argument b
	mov qword ptr [r15 + 35488], rcx             # 6865 argument b_len
	lea r15, [r15 + 35456]                       # 6872
	call m_same                                  # 6879
	lea r15, [r15 - 35456]                       # 6884
	# uint8_t same_r_2 = (uint8_t)same_r;   [same_r=rax]
	# out[0] = same_r_2;   [same_r_2=rax]
	mov byte ptr [r15 + 80], al                  # 6891 out
	# io->reply(io->ctx, out, 1, out, 0);
	movq xmm15, qword ptr [r15]                  # 6895 io
	movq rax, xmm15                              # 6900
	mov qword ptr [r15 + 35456], rax             # 6905 argument io
	lea rax, [r15 + 80]                          # 6912 &out
	mov qword ptr [r15 + 35464], rax             # 6916 argument p
	mov edx, 1                                   # 6923
	mov qword ptr [r15 + 35472], rdx             # 6928 argument len
	mov qword ptr [r15 + 35480], rax             # 6935 argument q
	{load} xor ecx, ecx                          # 6942
	mov qword ptr [r15 + 35488], rcx             # 6944 argument q_len
	lea r15, [r15 + 35456]                       # 6951
	call m_out2                                  # 6958
	lea r15, [r15 - 35456]                       # 6963
	{load} xor eax, eax                          # 6970
	ret                                          # 6972
	.fill 19, 1, 204

# same(const uint8_t *a, uint64_t a_len, const uint8_t *b, uint64_t b_len)
# frame of 48 bytes at r15: arguments and saved values from 0
m_same:
	# uint8_t d = 0;
	# for (uint64_t i = 0; i < a_len; i++) {
	{load} xor eax, eax                          # 6992
	movq xmm15, qword ptr [r15 + 16]             # 6994 a_len
	movq rdx, xmm15                              # 7000
	cmp rdx, 0                                   # 7005
	jbe .L7060                                   # 7009
	{load} xor r14d, r14d                        # 7011
	movq xmm15, qword ptr [r15 + 8]              # 7014 a
	movq r13, xmm15                              # 7020
	movq xmm15, qword ptr [r15 + 24]             # 7025 b
	movq r12, xmm15                              # 7031
.L7036:
	#   d |= (uint8_t)(a[i] ^ b[i]);   [a=r13 i=r14 b=r12 d=rax]
	movzx ecx, byte ptr [r13 + r14]              # 7036 a
	movzx esi, byte ptr [r12 + r14]              # 7042 b
	{load} xor ecx, esi                          # 7047
	{load} or eax, ecx                           # 7049
	# }   [i=r14]
	add r14, 1                                   # 7051
	{load} cmp r14, rdx                          # 7055
	jb .L7036                                    # 7058
.L7060:
	# return (uint8_t)ct_eq32(d, 0);   [d=rax]
	cmp rax, 0                                   # 7060
	sete al                                      # 7064
	movzx eax, al                                # 7067
	ret                                          # 7070
	.fill 17, 1, 204

# fback(uint32_t w[restrict 1024], const uint32_t A[4096], const uint32_t z[1024], const uint32_t c[256], const uint32_t t[1024])
# frame of 5168 bytes at r15: arguments and saved values from 0, y from 48, u from 4144
m_fback:
	pxor xmm0, xmm0                              # 7088
	lea rax, [r15 + 48]                          # 7092 &y
	lea rdx, [r15 + 5168]                        # 7096 &next frame
.L7103:
	movdqu xmmword ptr [rax], xmm0               # 7103 zeros
	lea rax, [rax + 16]                          # 7107
	{load} cmp rax, rdx                          # 7111
	jb .L7103                                    # 7114
	# p_vcopy(y, 1024, z, 1024);
	movq xmm15, qword ptr [r15]                  # 7116 io
	movq rax, xmm15                              # 7121
	mov qword ptr [r15 + 5168], rax              # 7126 argument io
	lea rcx, [r15 + 48]                          # 7133 &y
	mov qword ptr [r15 + 5176], rcx              # 7137 argument a
	mov esi, 1024                                # 7144
	mov qword ptr [r15 + 5184], rsi              # 7149 argument a_len
	movq xmm15, qword ptr [r15 + 24]             # 7156 z
	movq rdi, xmm15                              # 7162
	mov qword ptr [r15 + 5192], rdi              # 7167 argument b
	mov qword ptr [r15 + 5200], rsi              # 7174 argument b_len
	lea r15, [r15 + 5168]                        # 7181
	call m_vcopy                                 # 7188
	lea r15, [r15 - 5168]                        # 7193
	# for (uint64_t i = 0; i < 4; i++) {
	{load} xor r14d, r14d                        # 7200
	movq xmm15, qword ptr [r15]                  # 7203 io
	movq r13, xmm15                              # 7208
.L7213:
	#   p_forth(y + 256 * i);   [i=r14 io=r13]
	mov eax, 256                                 # 7213
	imul rax, r14                                # 7218
	lea rax, [r15 + 4*rax + 48]                  # 7222 &y
	mov qword ptr [r15 + 24], r14                # 7227 i
	mov qword ptr [r15 + 5168], r13              # 7231 argument io
	mov qword ptr [r15 + 5176], rax              # 7238 argument a
	lea r15, [r15 + 5168]                        # 7245
	call m_forth                                 # 7252
	lea r15, [r15 - 5168]                        # 7257
	# }
	movq xmm15, qword ptr [r15 + 24]             # 7264 i
	movq r14, xmm15                              # 7270
	add r14, 1                                   # 7275
	movq xmm15, qword ptr [r15]                  # 7279 io
	movq r13, xmm15                              # 7284
	cmp r14, 4                                   # 7289
	jb .L7213                                    # 7293
	# for (uint64_t r = 0; r < 4; r++) {
	{load} xor r14d, r14d                        # 7295
	movq xmm15, qword ptr [r15 + 40]             # 7298 t
	movq r12, xmm15                              # 7304
.L7309:
	#   p_vcopy(u, 256, t + 256 * r, 256);   [r=r14 t=r12 io=r13]
	mov eax, 256                                 # 7309
	imul rax, r14                                # 7314
	lea rax, [r12 + 4*rax]                       # 7318
	mov qword ptr [r15 + 24], r14                # 7322 r
	mov qword ptr [r15 + 5168], r13              # 7326 argument io
	mov qword ptr [r15 + 5192], rax              # 7333 argument b
	lea rax, [r15 + 4144]                        # 7340 &u
	mov qword ptr [r15 + 5176], rax              # 7347 argument a
	mov edx, 256                                 # 7354
	mov qword ptr [r15 + 5184], rdx              # 7359 argument a_len
	mov qword ptr [r15 + 5200], rdx              # 7366 argument b_len
	lea r15, [r15 + 5168]                        # 7373
	call m_vcopy                                 # 7380
	lea r15, [r15 - 5168]                        # 7385
	#   p_forth(u);
	movq xmm15, qword ptr [r15]                  # 7392 io
	movq rax, xmm15                              # 7397
	mov qword ptr [r15 + 5168], rax              # 7402 argument io
	lea rdx, [r15 + 4144]                        # 7409 &u
	mov qword ptr [r15 + 5176], rdx              # 7416 argument a
	lea r15, [r15 + 5168]                        # 7423
	call m_forth                                 # 7430
	lea r15, [r15 - 5168]                        # 7435
	#   p_frow(w + 256 * r, A + 1024 * r, y);
	mov eax, 256                                 # 7442
	movq xmm15, qword ptr [r15 + 24]             # 7447 r
	movq rdx, xmm15                              # 7453
	imul rax, rdx                                # 7458
	movq xmm15, qword ptr [r15 + 8]              # 7462 w
	movq rcx, xmm15                              # 7468
	lea rax, [rcx + 4*rax]                       # 7473
	mov esi, 1024                                # 7477
	imul rsi, rdx                                # 7482
	movq xmm15, qword ptr [r15 + 16]             # 7486 A
	movq rdi, xmm15                              # 7492
	lea rsi, [rdi + 4*rsi]                       # 7497
	mov qword ptr [r15 + 5176], rax              # 7501 argument w
	mov qword ptr [r15 + 5184], rsi              # 7508 argument A
	movq xmm15, qword ptr [r15]                  # 7515 io
	movq rax, xmm15                              # 7520
	mov qword ptr [r15 + 5168], rax              # 7525 argument io
	lea rsi, [r15 + 48]                          # 7532 &y
	mov qword ptr [r15 + 5192], rsi              # 7536 argument y
	lea r15, [r15 + 5168]                        # 7543
	call m_frow                                  # 7550
	lea r15, [r15 - 5168]                        # 7555
	#   for (uint64_t j = 0; j < 256; j++) {
	{load} xor r13d, r13d                        # 7562
	movq xmm15, qword ptr [r15 + 24]             # 7565 r
	movq r14, xmm15                              # 7571
	movq xmm15, qword ptr [r15 + 8]              # 7576 w
	movq r12, xmm15                              # 7582
	movq xmm15, qword ptr [r15 + 32]             # 7587 c
	movq rbx, xmm15                              # 7593
.L7598:
	#     uint32_t mont_r = p_mont((uint64_t)c[j] * u[j]);   [c=rbx j=r13]
	mov eax, dword ptr [rbx + 4*r13]             # 7598 c
	mov edx, dword ptr [r15 + 4*r13 + 4144]      # 7602 u
	imul rax, rdx                                # 7610
	#       mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rax]
	{load} mov edx, eax                          # 7614
	imul edx, edx, 4236238847                    # 7616
	#       mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rdx p=rax]
	imul rdx, rdx, 8380417                       # 7622
	{load} add rax, rdx                          # 7629
	shr rax, 32                                  # 7632
	#     uint32_t x = w[256 * r + j] + 16760834 - mont_r;   [r=r14 j=r13 w=r12 mont_r=rax]
	mov edx, 256                                 # 7636
	imul rdx, r14                                # 7641
	{load} add rdx, r13                          # 7645
	mov edx, dword ptr [r12 + 4*rdx]             # 7648 w
	add edx, 16760834                            # 7652
	{load} sub edx, eax                          # 7658
	#     uint32_t mont_r_2 = p_mont((uint64_t)4193792 * x);   [x=rdx]
	mov eax, 4193792                             # 7660
	imul rax, rdx                                # 7665
	#       mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rax]
	{load} mov edx, eax                          # 7669
	imul edx, edx, 4236238847                    # 7671
	#       mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rdx p=rax]
	imul rdx, rdx, 8380417                       # 7677
	{load} add rax, rdx                          # 7684
	shr rax, 32                                  # 7687
	#     w[256 * r + j] = mont_r_2;   [r=r14 j=r13 w=r12 mont_r_2=rax]
	mov edx, 256                                 # 7691
	imul rdx, r14                                # 7696
	{load} add rdx, r13                          # 7700
	mov dword ptr [r12 + 4*rdx], eax             # 7703 w
	#   }   [j=r13]
	add r13, 1                                   # 7707
	cmp r13, 256                                 # 7711
	jb .L7598                                    # 7718
	#   p_backward(w + 256 * r);   [r=r14 w=r12]
	mov eax, 256                                 # 7720
	imul rax, r14                                # 7725
	lea rax, [r12 + 4*rax]                       # 7729
	mov qword ptr [r15 + 5176], rax              # 7733 argument a
	movq xmm15, qword ptr [r15]                  # 7740 io
	movq rax, xmm15                              # 7745
	mov qword ptr [r15 + 5168], rax              # 7750 argument io
	lea r15, [r15 + 5168]                        # 7757
	call m_backward                              # 7764
	lea r15, [r15 - 5168]                        # 7769
	# }
	movq xmm15, qword ptr [r15 + 24]             # 7776 r
	movq r14, xmm15                              # 7782
	add r14, 1                                   # 7787
	movq xmm15, qword ptr [r15]                  # 7791 io
	movq r13, xmm15                              # 7796
	movq xmm15, qword ptr [r15 + 40]             # 7801 t
	movq r12, xmm15                              # 7807
	cmp r14, 4                                   # 7812
	jb .L7309                                    # 7816
	{load} xor eax, eax                          # 7822
	ret                                          # 7824
	.fill 15, 1, 204

# unpack10(uint32_t *restrict a, uint64_t a_len, const uint8_t *o, uint64_t o_len)
# frame of 48 bytes at r15: arguments and saved values from 0
m_unpack10:
	# for (uint64_t i = 0, i_end = a_len >> 2; i < i_end; i++) {
	movq xmm15, qword ptr [r15 + 16]             # 7840 a_len
	movq rax, xmm15                              # 7846
	shr rax, 2                                   # 7851
	cmp rax, 0                                   # 7855
	jbe .L8023                                   # 7859
	{load} xor r14d, r14d                        # 7865
	movq xmm15, qword ptr [r15 + 8]              # 7868 a
	movq r13, xmm15                              # 7874
	movq xmm15, qword ptr [r15 + 24]             # 7879 o
	movq r12, xmm15                              # 7885
.L7890:
	#   uint32_t x = p_load32(o + 5 * i);   [i=r14 o=r12]
	mov edx, 5                                   # 7890
	imul rdx, r14                                # 7895
	lea rdx, [r12 + rdx]                         # 7899
	#     load32: return s[0] + ((uint32_t)s[1] << 8) + ((uint32_t)s[2] << 16) + ((uint32_t)s[3] << 24);
	mov edx, dword ptr [rdx]                     # 7903
	#   a[4 * i] = x & 0x3ff;   [i=r14 x=rdx a=r13]
	mov ecx, 4                                   # 7905
	imul rcx, r14                                # 7910
	{load} mov rsi, rdx                          # 7914
	and esi, 1023                                # 7917
	mov dword ptr [r13 + 4*rcx], esi             # 7923 a
	#   a[4 * i + 1] = (x >> 10) & 0x3ff;   [i=r14 x=rdx a=r13]
	mov ecx, 4                                   # 7928
	imul rcx, r14                                # 7933
	{load} mov rsi, rdx                          # 7937
	shr esi, 10                                  # 7940
	and esi, 1023                                # 7943
	mov dword ptr [r13 + 4*rcx + 4], esi         # 7949 a+4
	#   a[4 * i + 2] = (x >> 20) & 0x3ff;   [i=r14 x=rdx a=r13]
	mov ecx, 4                                   # 7954
	imul rcx, r14                                # 7959
	shr edx, 20                                  # 7963
	and edx, 1023                                # 7966
	mov dword ptr [r13 + 4*rcx + 8], edx         # 7972 a+8
	#   uint32_t load32_r = p_load32(o + (5 * i + 1));   [i=r14 o=r12]
	mov edx, 5                                   # 7977
	imul rdx, r14                                # 7982
	lea rdx, [r12 + rdx + 1]                     # 7986
	#     load32: return s[0] + ((uint32_t)s[1] << 8) + ((uint32_t)s[2] << 16) + ((uint32_t)s[3] << 24);
	mov edx, dword ptr [rdx]                     # 7991
	#   a[4 * i + 3] = load32_r >> 22;   [i=r14 load32_r=rdx a=r13]
	mov ecx, 4                                   # 7993
	imul rcx, r14                                # 7998
	shr edx, 22                                  # 8002
	mov dword ptr [r13 + 4*rcx + 12], edx        # 8005 a+12
	# }   [i=r14 i_end=rax]
	add r14, 1                                   # 8010
	{load} cmp r14, rax                          # 8014
	jb .L7890                                    # 8017
.L8023:
	{load} xor eax, eax                          # 8023
	ret                                          # 8025
	.fill 22, 1, 204

# vin(uint32_t lo, uint32_t hi, const uint32_t *a, uint64_t a_len)
# frame of 48 bytes at r15: arguments and saved values from 0
m_vin:
	# uint64_t ok = 1;
	# for (uint64_t i = 0; i < a_len; i++) {
	mov eax, 1                                   # 8048
	movq xmm15, qword ptr [r15 + 32]             # 8053 a_len
	movq rdx, xmm15                              # 8059
	cmp rdx, 0                                   # 8064
	jbe .L8167                                   # 8068
	mov qword ptr [r15], rax                     # 8070 =1
	{load} xor r14d, r14d                        # 8073
	movq xmm15, qword ptr [r15 + 8]              # 8076 lo
	movq r13, xmm15                              # 8082
	movq xmm15, qword ptr [r15 + 16]             # 8087 hi
	movq r12, xmm15                              # 8093
	movq xmm15, qword ptr [r15 + 24]             # 8098 a
	movq rbx, xmm15                              # 8104
.L8109:
	#   if (a[i] < lo || hi <= a[i]) {   [a=rbx i=r14 lo=r13 hi=r12]
	mov eax, dword ptr [rbx + 4*r14]             # 8109 a
	{load} cmp rax, r13                          # 8113
	setb al                                      # 8116
	movzx eax, al                                # 8119
	mov ecx, dword ptr [rbx + 4*r14]             # 8122 a
	{load} cmp r12, rcx                          # 8126
	setbe cl                                     # 8129
	movzx ecx, cl                                # 8132
	{load} or eax, ecx                           # 8135
	cmp rax, 0                                   # 8137
	je .L8148                                    # 8141
	#     ok = 0;
	{load} xor eax, eax                          # 8143
	mov qword ptr [r15], rax                     # 8145 =0
.L8148:
	# }   [i=r14]
	add r14, 1                                   # 8148
	{load} cmp r14, rdx                          # 8152
	jb .L8109                                    # 8155
	movq xmm15, qword ptr [r15]                  # 8157 ok
	movq rax, xmm15                              # 8162
.L8167:
	# return ok;
	ret                                          # 8167
	.fill 24, 1, 204

# unhint(uint8_t h[restrict 1024], const uint8_t y[84])
# frame of 32 bytes at r15: arguments and saved values from 0
m_unhint:
	# p_bzero(h, 1024);
	movq xmm15, qword ptr [r15]                  # 8192 io
	movq rax, xmm15                              # 8197
	mov qword ptr [r15 + 32], rax                # 8202 argument io
	movq xmm15, qword ptr [r15 + 8]              # 8206 h
	movq rax, xmm15                              # 8212
	mov qword ptr [r15 + 40], rax                # 8217 argument a
	mov edx, 1024                                # 8221
	mov qword ptr [r15 + 48], rdx                # 8226 argument a_len
	lea r15, [r15 + 32]                          # 8230
	call m_bzero                                 # 8234
	lea r15, [r15 - 32]                          # 8239
	# uint64_t ok = 1;
	# uint64_t a = 0;
	# for (uint64_t i = 0; i < 4; i++) {
	mov r14d, 1                                  # 8243
	{load} xor r13d, r13d                        # 8249
	{load} xor r12d, r12d                        # 8252
	movq xmm15, qword ptr [r15 + 16]             # 8255 y
	movq rbx, xmm15                              # 8261
	{load} mov r11, r14                          # 8266
.L8269:
	#   uint64_t e = y[80 + i];   [y=rbx i=r12]
	movzx eax, byte ptr [rbx + r12 + 80]         # 8269 y+80
	#   if (e < a || 80 < e) {   [e=rax a=r13]
	{load} cmp rax, r13                          # 8275
	setb dl                                      # 8278
	movzx edx, dl                                # 8281
	cmp rax, 80                                  # 8284
	seta cl                                      # 8288
	movzx ecx, cl                                # 8291
	{load} or edx, ecx                           # 8294
	cmp rdx, 0                                   # 8296
	je .L8305                                    # 8300
	#     ok = 0;
	{load} xor r14d, r14d                        # 8302
.L8305:
	#   if (ok == 1) {   [ok=r14]
	cmp r14, 1                                   # 8305
	jne .L8392                                   # 8309
	#     for (uint64_t j = a, j_end = e; j < j_end; j++) {   [e=rax a=r13]
	{load} cmp r13, rax                          # 8311
	jae .L8389                                   # 8314
	{load} mov r10, r13                          # 8316
	movq xmm15, qword ptr [r15 + 8]              # 8319 h
	movq r9, xmm15                               # 8325
.L8330:
	#       if (a < j) {   [a=r10 j=r13]
	{load} cmp r10, r13                          # 8330
	jae .L8359                                   # 8333
	#         if (y[j] <= y[j - 1]) {   [y=rbx j=r13]
	movzx edx, byte ptr [rbx + r13]              # 8335 y
	{load} mov rcx, r13                          # 8340
	sub rcx, 1                                   # 8343
	movzx ecx, byte ptr [rbx + rcx]              # 8347 y
	{load} cmp rdx, rcx                          # 8351
	ja .L8359                                    # 8354
	#           ok = 0;
	{load} xor r14d, r14d                        # 8356
.L8359:
	#       h[256 * i + y[j]] = 1;   [i=r12 y=rbx j=r13 h=r9]
	mov edx, 256                                 # 8359
	imul rdx, r12                                # 8364
	movzx ecx, byte ptr [rbx + r13]              # 8368 y
	{load} add rdx, rcx                          # 8373
	mov byte ptr [r9 + rdx], r11b                # 8376 h
	#     }   [j=r13 j_end=rax]
	add r13, 1                                   # 8380
	{load} cmp r13, rax                          # 8384
	jb .L8330                                    # 8387
.L8389:
	#     a = e;   [e=rax]
	{load} mov r13, rax                          # 8389
.L8392:
	# }   [i=r12]
	add r12, 1                                   # 8392
	cmp r12, 4                                   # 8396
	jb .L8269                                    # 8400
	# for (uint64_t j = a; j < 80; j++) {   [a=r13]
	cmp r13, 80                                  # 8406
	jae .L8436                                   # 8410
.L8412:
	#   if (y[j] != 0) {   [y=rbx j=r13]
	movzx eax, byte ptr [rbx + r13]              # 8412 y
	cmp rax, 0                                   # 8417
	je .L8426                                    # 8421
	#     ok = 0;
	{load} xor r14d, r14d                        # 8423
.L8426:
	# }   [j=r13]
	add r13, 1                                   # 8426
	cmp r13, 80                                  # 8430
	jb .L8412                                    # 8434
.L8436:
	# return ok;
	{load} mov rax, r14                          # 8436
	ret                                          # 8439
	.fill 24, 1, 204

# signing(const mldsa_io *io, uint64_t quick, uint8_t sig[2420], const uint8_t sk[2560], const uint8_t mu[64], const uint8_t rnd[32])
# frame of 24720 bytes at r15: arguments and saved values from 0, rho from 48, seed from 80, A from 144, s from 16528, t from 20624
m_signing:
	pxor xmm0, xmm0                              # 8464
	lea rax, [r15 + 48]                          # 8468 &rho
	lea rdx, [r15 + 24720]                       # 8472 &next frame
.L8479:
	movdqu xmmword ptr [rax], xmm0               # 8479 zeros
	lea rax, [rax + 16]                          # 8483
	{load} cmp rax, rdx                          # 8487
	jb .L8479                                    # 8490
	# reveal(io, rho, sk, 32);
	{load} xor r14d, r14d                        # 8492
	movq xmm15, qword ptr [r15 + 24]             # 8495 sk
	movq r13, xmm15                              # 8501
.L8506:
	movzx eax, byte ptr [r13 + r14]              # 8506 sk
	mov byte ptr [r15 + r14 + 48], al            # 8512 rho
	add r14, 1                                   # 8517
	cmp r14, 32                                  # 8521
	jb .L8506                                    # 8525
	movq xmm15, qword ptr [r15]                  # 8527 io
	movq rax, xmm15                              # 8532
	mov qword ptr [r15 + 24720], rax             # 8537 argument io
	lea rdx, [r15 + 48]                          # 8544 &rho
	mov qword ptr [r15 + 24728], rdx             # 8548 argument p
	mov ecx, 32                                  # 8555
	mov qword ptr [r15 + 24736], rcx             # 8560 argument len
	mov esi, 1                                   # 8567
	mov qword ptr [r15 + 24744], rsi             # 8572 argument word
	lea r15, [r15 + 24720]                       # 8579
	call m_out1                                  # 8586
	lea r15, [r15 - 24720]                       # 8591
	# uint64_t v = 2;
	# uint64_t ok = p_expand(A, rho);
	movq xmm15, qword ptr [r15]                  # 8598 io
	movq rax, xmm15                              # 8603
	mov qword ptr [r15 + 24720], rax             # 8608 argument io
	lea rdx, [r15 + 144]                         # 8615 &A
	mov qword ptr [r15 + 24728], rdx             # 8622 argument A
	lea rcx, [r15 + 48]                          # 8629 &rho
	mov qword ptr [r15 + 24736], rcx             # 8633 argument rho
	lea r15, [r15 + 24720]                       # 8640
	call m_expand                                # 8647
	lea r15, [r15 - 24720]                       # 8652
	# if (ok == 1) {   [ok=rax]
	mov edx, 2                                   # 8659
	cmp rax, 1                                   # 8664
	jne .L9487                                   # 8668
	#   p_shake256_3(sk + 32, 32, rnd, 32, mu, 64, seed, 64);
	movq xmm15, qword ptr [r15 + 24]             # 8674 sk
	movq rax, xmm15                              # 8680
	lea rcx, [rax + 32]                          # 8685
	mov qword ptr [r15 + 24728], rcx             # 8689 argument m0
	movq xmm15, qword ptr [r15]                  # 8696 io
	movq rcx, xmm15                              # 8701
	mov qword ptr [r15 + 24720], rcx             # 8706 argument io
	mov esi, 32                                  # 8713
	mov qword ptr [r15 + 24736], rsi             # 8718 argument m0_len
	movq xmm15, qword ptr [r15 + 40]             # 8725 rnd
	movq rdi, xmm15                              # 8731
	mov qword ptr [r15 + 24744], rdi             # 8736 argument m1
	mov qword ptr [r15 + 24752], rsi             # 8743 argument m1_len
	movq xmm15, qword ptr [r15 + 32]             # 8750 mu
	movq rdi, xmm15                              # 8756
	mov qword ptr [r15 + 24760], rdi             # 8761 argument m2
	mov r8d, 64                                  # 8768
	mov qword ptr [r15 + 24768], r8              # 8774 argument m2_len
	lea r9, [r15 + 80]                           # 8781 &seed
	mov qword ptr [r15 + 24776], r9              # 8785 argument out
	mov qword ptr [r15 + 24784], r8              # 8792 argument out_len
	lea r15, [r15 + 24720]                       # 8799
	call m_shake256_3                            # 8806
	lea r15, [r15 - 24720]                       # 8811
	#   p_secrets(s, sk + 128);
	movq xmm15, qword ptr [r15 + 24]             # 8818 sk
	movq rax, xmm15                              # 8824
	lea rdx, [rax + 128]                         # 8829
	mov qword ptr [r15 + 24736], rdx             # 8836 argument x
	movq xmm15, qword ptr [r15]                  # 8843 io
	movq rdx, xmm15                              # 8848
	mov qword ptr [r15 + 24720], rdx             # 8853 argument io
	lea rcx, [r15 + 16528]                       # 8860 &s
	mov qword ptr [r15 + 24728], rcx             # 8867 argument s
	lea r15, [r15 + 24720]                       # 8874
	call m_secrets                               # 8881
	lea r15, [r15 - 24720]                       # 8886
	#   p_unpack13(t, 1024, sk + 896, 1664);
	movq xmm15, qword ptr [r15 + 24]             # 8893 sk
	movq rax, xmm15                              # 8899
	lea rax, [rax + 896]                         # 8904
	mov qword ptr [r15 + 24744], rax             # 8911 argument o
	movq xmm15, qword ptr [r15]                  # 8918 io
	movq rax, xmm15                              # 8923
	mov qword ptr [r15 + 24720], rax             # 8928 argument io
	lea rdx, [r15 + 20624]                       # 8935 &t
	mov qword ptr [r15 + 24728], rdx             # 8942 argument a
	mov ecx, 1024                                # 8949
	mov qword ptr [r15 + 24736], rcx             # 8954 argument a_len
	mov esi, 1664                                # 8961
	mov qword ptr [r15 + 24752], rsi             # 8966 argument o_len
	lea r15, [r15 + 24720]                       # 8973
	call m_unpack13                              # 8980
	lea r15, [r15 - 24720]                       # 8985
	#   p_ffrom(4096, t, 1024);
	movq xmm15, qword ptr [r15]                  # 8992 io
	movq rax, xmm15                              # 8997
	mov qword ptr [r15 + 24720], rax             # 9002 argument io
	mov edx, 4096                                # 9009
	mov qword ptr [r15 + 24728], rdx             # 9014 argument x
	lea rcx, [r15 + 20624]                       # 9021 &t
	mov qword ptr [r15 + 24736], rcx             # 9028 argument a
	mov esi, 1024                                # 9035
	mov qword ptr [r15 + 24744], rsi             # 9040 argument a_len
	lea r15, [r15 + 24720]                       # 9047
	call m_ffrom                                 # 9054
	lea r15, [r15 - 24720]                       # 9059
	#   p_fntts(t, 1024);
	movq xmm15, qword ptr [r15]                  # 9066 io
	movq rax, xmm15                              # 9071
	mov qword ptr [r15 + 24720], rax             # 9076 argument io
	lea rdx, [r15 + 20624]                       # 9083 &t
	mov qword ptr [r15 + 24728], rdx             # 9090 argument a
	mov ecx, 1024                                # 9097
	mov qword ptr [r15 + 24736], rcx             # 9102 argument a_len
	lea r15, [r15 + 24720]                       # 9109
	call m_fntts                                 # 9116
	lea r15, [r15 - 24720]                       # 9121
	#   v = 0;
	#   for (uint64_t i = 0; i < 1024; i++) {
	{load} xor r14d, r14d                        # 9128
	{load} xor r13d, r13d                        # 9131
	movq xmm15, qword ptr [r15]                  # 9134 io
	movq r12, xmm15                              # 9139
	movq xmm15, qword ptr [r15 + 16]             # 9144 sig
	movq rbx, xmm15                              # 9150
	movq xmm15, qword ptr [r15 + 32]             # 9155 mu
	movq r11, xmm15                              # 9161
.L9166:
	#     if (v == 0) {   [v=r14]
	cmp r14, 0                                   # 9166
	jne .L9467                                   # 9170
	#       if (quick == 1) {
	movq xmm15, qword ptr [r15 + 8]              # 9176 quick
	movq rax, xmm15                              # 9182
	cmp rax, 1                                   # 9187
	jne .L9308                                   # 9191
	#         v = p_quick_pass(io, 4 * i, sig, A, s, t, mu, seed);   [i=r13 sig=rbx mu=r11 io=r12]
	mov edx, 4                                   # 9193
	imul rdx, r13                                # 9198
	mov qword ptr [r15 + 24], r13                # 9202 i
	mov qword ptr [r15 + 24720], r12             # 9206 argument io
	mov qword ptr [r15 + 24728], rdx             # 9213 argument k
	mov qword ptr [r15 + 24736], rbx             # 9220 argument sig
	mov qword ptr [r15 + 24768], r11             # 9227 argument mu
	lea rdx, [r15 + 144]                         # 9234 &A
	mov qword ptr [r15 + 24744], rdx             # 9241 argument A
	lea rcx, [r15 + 16528]                       # 9248 &s
	mov qword ptr [r15 + 24752], rcx             # 9255 argument s
	lea rsi, [r15 + 20624]                       # 9262 &t
	mov qword ptr [r15 + 24760], rsi             # 9269 argument t
	lea rdi, [r15 + 80]                          # 9276 &seed
	mov qword ptr [r15 + 24776], rdi             # 9280 argument rho
	lea r15, [r15 + 24720]                       # 9287
	call m_quick_pass                            # 9294
	lea r15, [r15 - 24720]                       # 9299
	jmp .L9421                                   # 9306
.L9308:
	#       } else {
	#         v = p_quiet_pass(io, 4 * i, sig, A, s, t, mu, seed);   [i=r13 sig=rbx mu=r11 io=r12]
	mov edx, 4                                   # 9308
	imul rdx, r13                                # 9313
	mov qword ptr [r15 + 24], r13                # 9317 i
	mov qword ptr [r15 + 24720], r12             # 9321 argument io
	mov qword ptr [r15 + 24728], rdx             # 9328 argument k
	mov qword ptr [r15 + 24736], rbx             # 9335 argument sig
	mov qword ptr [r15 + 24768], r11             # 9342 argument mu
	lea rdx, [r15 + 144]                         # 9349 &A
	mov qword ptr [r15 + 24744], rdx             # 9356 argument A
	lea rcx, [r15 + 16528]                       # 9363 &s
	mov qword ptr [r15 + 24752], rcx             # 9370 argument s
	lea rsi, [r15 + 20624]                       # 9377 &t
	mov qword ptr [r15 + 24760], rsi             # 9384 argument t
	lea rdi, [r15 + 80]                          # 9391 &seed
	mov qword ptr [r15 + 24776], rdi             # 9395 argument rho
	lea r15, [r15 + 24720]                       # 9402
	call m_quiet_pass                            # 9409
	lea r15, [r15 - 24720]                       # 9414
.L9421:
	movq xmm15, qword ptr [r15]                  # 9421 io
	movq r12, xmm15                              # 9426
	{load} mov r14, rax                          # 9431
	movq xmm15, qword ptr [r15 + 16]             # 9434 sig
	movq rbx, xmm15                              # 9440
	movq xmm15, qword ptr [r15 + 32]             # 9445 mu
	movq r11, xmm15                              # 9451
	movq xmm15, qword ptr [r15 + 24]             # 9456 i
	movq r13, xmm15                              # 9462
.L9467:
	#   }   [i=r13]
	add r13, 1                                   # 9467
	cmp r13, 1024                                # 9471
	jb .L9166                                    # 9478
	{load} mov rdx, r14                          # 9484
.L9487:
	# return v & 1;   [v=rdx]
	and rdx, 1                                   # 9487
	{load} mov rax, rdx                          # 9491
	ret                                          # 9494
	.fill 25, 1, 204

# quiet_pass(const mldsa_io *io, uint64_t k, uint8_t sig[2420], const uint32_t A[4096], const uint32_t s[1024], const uint32_t t[1024], const uint8_t mu[64], const uint8_t rho[64])
# frame of 14448 bytes at r15: arguments and saved values from 0, scratch from 64, ct from 80, c from 112, z from 1136, w from 5232, h from 9328, p from 10352
m_quiet_pass:
	pxor xmm0, xmm0                              # 9520
	lea rax, [r15 + 64]                          # 9524 &scratch
	lea rdx, [r15 + 14448]                       # 9528 &next frame
.L9535:
	movdqu xmmword ptr [rax], xmm0               # 9535 zeros
	lea rax, [rax + 16]                          # 9539
	{load} cmp rax, rdx                          # 9543
	jb .L9535                                    # 9546
	# p_commit_to(k, ct, z, w, A, mu, rho);
	movq xmm15, qword ptr [r15]                  # 9548 io
	movq rax, xmm15                              # 9553
	mov qword ptr [r15 + 14448], rax             # 9558 argument io
	movq xmm15, qword ptr [r15 + 8]              # 9565 k
	movq rcx, xmm15                              # 9571
	mov qword ptr [r15 + 14456], rcx             # 9576 argument k
	lea rcx, [r15 + 80]                          # 9583 &ct
	mov qword ptr [r15 + 14464], rcx             # 9587 argument ct
	lea rsi, [r15 + 1136]                        # 9594 &z
	mov qword ptr [r15 + 14472], rsi             # 9601 argument y
	lea rdi, [r15 + 5232]                        # 9608 &w
	mov qword ptr [r15 + 14480], rdi             # 9615 argument w
	movq xmm15, qword ptr [r15 + 24]             # 9622 A
	movq r8, xmm15                               # 9628
	mov qword ptr [r15 + 14488], r8              # 9633 argument A
	movq xmm15, qword ptr [r15 + 48]             # 9640 mu
	movq r8, xmm15                               # 9646
	mov qword ptr [r15 + 14496], r8              # 9651 argument mu
	movq xmm15, qword ptr [r15 + 56]             # 9658 rho
	movq r8, xmm15                               # 9664
	mov qword ptr [r15 + 14504], r8              # 9669 argument rho
	lea r15, [r15 + 14448]                       # 9676
	call m_commit_to                             # 9683
	lea r15, [r15 - 14448]                       # 9688
	# uint32_t full = p_hidden_ball(c, ct);
	movq xmm15, qword ptr [r15]                  # 9695 io
	movq rax, xmm15                              # 9700
	mov qword ptr [r15 + 14448], rax             # 9705 argument io
	lea rdx, [r15 + 112]                         # 9712 &c
	mov qword ptr [r15 + 14456], rdx             # 9716 argument c
	lea rcx, [r15 + 80]                          # 9723 &ct
	mov qword ptr [r15 + 14464], rcx             # 9727 argument ct
	lea r15, [r15 + 14448]                       # 9734
	call m_hidden_ball                           # 9741
	lea r15, [r15 - 14448]                       # 9746
	# uint32_t f = p_lows_joint(w, p, s, c);
	mov qword ptr [r15 + 8], rax                 # 9753 full
	movq xmm15, qword ptr [r15]                  # 9757 io
	movq rdx, xmm15                              # 9762
	mov qword ptr [r15 + 14448], rdx             # 9767 argument io
	lea rcx, [r15 + 5232]                        # 9774 &w
	mov qword ptr [r15 + 14456], rcx             # 9781 argument w
	lea rsi, [r15 + 10352]                       # 9788 &p
	mov qword ptr [r15 + 14464], rsi             # 9795 argument v
	movq xmm15, qword ptr [r15 + 32]             # 9802 s
	movq rdi, xmm15                              # 9808
	mov qword ptr [r15 + 14472], rdi             # 9813 argument s
	lea rdi, [r15 + 112]                         # 9820 &c
	mov qword ptr [r15 + 14480], rdi             # 9824 argument c
	lea r15, [r15 + 14448]                       # 9831
	call m_lows_joint                            # 9838
	lea r15, [r15 - 14448]                       # 9843
	# uint32_t g = p_answer_joint(z, p);
	mov qword ptr [r15 + 24], rax                # 9850 f
	movq xmm15, qword ptr [r15]                  # 9854 io
	movq rdx, xmm15                              # 9859
	mov qword ptr [r15 + 14448], rdx             # 9864 argument io
	lea rcx, [r15 + 1136]                        # 9871 &z
	mov qword ptr [r15 + 14456], rcx             # 9878 argument z
	lea rsi, [r15 + 10352]                       # 9885 &p
	mov qword ptr [r15 + 14464], rsi             # 9892 argument v
	lea r15, [r15 + 14448]                       # 9899
	call m_answer_joint                          # 9906
	lea r15, [r15 - 14448]                       # 9911
	# uint32_t e = p_hinted(h, w, t, c);
	mov qword ptr [r15 + 32], rax                # 9918 g
	movq xmm15, qword ptr [r15]                  # 9922 io
	movq rdx, xmm15                              # 9927
	mov qword ptr [r15 + 14448], rdx             # 9932 argument io
	lea rcx, [r15 + 9328]                        # 9939 &h
	mov qword ptr [r15 + 14456], rcx             # 9946 argument h
	lea rsi, [r15 + 5232]                        # 9953 &w
	mov qword ptr [r15 + 14464], rsi             # 9960 argument r
	movq xmm15, qword ptr [r15 + 40]             # 9967 t
	movq rdi, xmm15                              # 9973
	mov qword ptr [r15 + 14472], rdi             # 9978 argument t
	lea rdi, [r15 + 112]                         # 9985 &c
	mov qword ptr [r15 + 14480], rdi             # 9989 argument c
	lea r15, [r15 + 14448]                       # 9996
	call m_hinted                                # 10003
	lea r15, [r15 - 14448]                       # 10008
	# uint32_t u = (full & (1 - (f | g | e))) + 2 * (1 - full);   [e=rax]
	movq xmm15, qword ptr [r15 + 24]             # 10015 f
	movq rdx, xmm15                              # 10021
	movq xmm15, qword ptr [r15 + 32]             # 10026 g
	movq rcx, xmm15                              # 10032
	{load} or edx, ecx                           # 10037
	{load} or edx, eax                           # 10039
	mov eax, 1                                   # 10041
	{load} sub eax, edx                          # 10046
	movq xmm15, qword ptr [r15 + 8]              # 10048 full
	movq rdx, xmm15                              # 10054
	{load} and eax, edx                          # 10059
	mov ecx, 1                                   # 10061
	{load} sub ecx, edx                          # 10066
	imul ecx, ecx, 2                             # 10068
	{load} add eax, ecx                          # 10071
	# uint64_t v = (uint64_t)reveal64(io, u);   [u=rax]
	mov qword ptr [r15 + 64], rax                # 10073 scratch
	movq xmm15, qword ptr [r15]                  # 10077 io
	movq rax, xmm15                              # 10082
	mov qword ptr [r15 + 14448], rax             # 10087 argument io
	lea rdx, [r15 + 64]                          # 10094 &scratch
	mov qword ptr [r15 + 14456], rdx             # 10098 argument p
	mov ecx, 8                                   # 10105
	mov qword ptr [r15 + 14464], rcx             # 10110 argument len
	mov qword ptr [r15 + 14472], rcx             # 10117 argument word
	lea r15, [r15 + 14448]                       # 10124
	call m_out1                                  # 10131
	lea r15, [r15 - 14448]                       # 10136
	mov rax, qword ptr [r15 + 64]                # 10143 scratch
	# if (v == 1) {   [v=rax]
	cmp rax, 1                                   # 10147
	jne .L10356                                  # 10151
	#   reveal(io, sig, ct, 32);
	{load} xor r14d, r14d                        # 10157
	movq xmm15, qword ptr [r15 + 16]             # 10160 sig
	movq r13, xmm15                              # 10166
.L10171:
	movzx edx, byte ptr [r15 + r14 + 80]         # 10171 ct
	mov byte ptr [r13 + r14], dl                 # 10177 sig
	add r14, 1                                   # 10182
	cmp r14, 32                                  # 10186
	jb .L10171                                   # 10190
	mov qword ptr [r15 + 8], rax                 # 10192 v
	mov qword ptr [r15 + 14456], r13             # 10196 argument p
	movq xmm15, qword ptr [r15]                  # 10203 io
	movq rdx, xmm15                              # 10208
	mov qword ptr [r15 + 14448], rdx             # 10213 argument io
	mov ecx, 32                                  # 10220
	mov qword ptr [r15 + 14464], rcx             # 10225 argument len
	mov esi, 1                                   # 10232
	mov qword ptr [r15 + 14472], rsi             # 10237 argument word
	lea r15, [r15 + 14448]                       # 10244
	call m_out1                                  # 10251
	lea r15, [r15 - 14448]                       # 10256
	#   p_finish(io, sig, z, h);
	movq xmm15, qword ptr [r15]                  # 10263 io
	movq rax, xmm15                              # 10268
	mov qword ptr [r15 + 14448], rax             # 10273 argument io
	movq xmm15, qword ptr [r15 + 16]             # 10280 sig
	movq rax, xmm15                              # 10286
	mov qword ptr [r15 + 14456], rax             # 10291 argument sig
	lea rax, [r15 + 1136]                        # 10298 &z
	mov qword ptr [r15 + 14464], rax             # 10305 argument z
	lea rdx, [r15 + 9328]                        # 10312 &h
	mov qword ptr [r15 + 14472], rdx             # 10319 argument h
	lea r15, [r15 + 14448]                       # 10326
	call m_finish                                # 10333
	lea r15, [r15 - 14448]                       # 10338
	movq xmm15, qword ptr [r15 + 8]              # 10345 v
	movq rax, xmm15                              # 10351
.L10356:
	# return v;
	ret                                          # 10356
	.fill 27, 1, 204

# hidden_ball(uint32_t c[restrict 256], const uint8_t ct[32])
# frame of 1456 bytes at r15: arguments and saved values from 0, s from 48, pos from 304, d from 432, r from 944
m_hidden_ball:
	pxor xmm0, xmm0                              # 10384
	lea rax, [r15 + 48]                          # 10388 &s
	lea rdx, [r15 + 1456]                        # 10392 &next frame
.L10399:
	movdqu xmmword ptr [rax], xmm0               # 10399 zeros
	lea rax, [rax + 16]                          # 10403
	{load} cmp rax, rdx                          # 10407
	jb .L10399                                   # 10410
	# p_shake256_1(ct, 32, s, 256);
	movq xmm15, qword ptr [r15]                  # 10412 io
	movq rax, xmm15                              # 10417
	mov qword ptr [r15 + 1456], rax              # 10422 argument io
	movq xmm15, qword ptr [r15 + 16]             # 10429 ct
	movq rcx, xmm15                              # 10435
	mov qword ptr [r15 + 1464], rcx              # 10440 argument m0
	mov ecx, 32                                  # 10447
	mov qword ptr [r15 + 1472], rcx              # 10452 argument m0_len
	lea rsi, [r15 + 48]                          # 10459 &s
	mov qword ptr [r15 + 1480], rsi              # 10463 argument out
	mov edi, 256                                 # 10470
	mov qword ptr [r15 + 1488], rdi              # 10475 argument out_len
	lea r15, [r15 + 1456]                        # 10482
	call m_shake256_1                            # 10489
	lea r15, [r15 - 1456]                        # 10494
	# for (uint64_t k = 0; k < 256; k++) {
	{load} xor r14d, r14d                        # 10501
.L10504:
	#   r[k] = (uint16_t)k;   [k=r14]
	mov word ptr [r15 + 2*r14 + 944], r14w       # 10504 r
	# }   [k=r14]
	add r14, 1                                   # 10513
	cmp r14, 256                                 # 10517
	jb .L10504                                   # 10524
	# p_fplaces(pos, s, r);
	movq xmm15, qword ptr [r15]                  # 10526 io
	movq rax, xmm15                              # 10531
	mov qword ptr [r15 + 1456], rax              # 10536 argument io
	lea rdx, [r15 + 304]                         # 10543 &pos
	mov qword ptr [r15 + 1464], rdx              # 10550 argument pos
	lea rcx, [r15 + 48]                          # 10557 &s
	mov qword ptr [r15 + 1472], rcx              # 10561 argument s
	lea rsi, [r15 + 944]                         # 10568 &r
	mov qword ptr [r15 + 1480], rsi              # 10575 argument r
	lea r15, [r15 + 1456]                        # 10582
	call m_fplaces                               # 10589
	lea r15, [r15 - 1456]                        # 10594
	# uint64_t signs = p_load64(s);
	#   load64: uint32_t load32_r = p_load32(s);
	#   load64: uint32_t load32_r_2 = p_load32(s + 4);
	#   load64: return load32_r + ((uint64_t)load32_r_2 << 32);
	mov rax, qword ptr [r15 + 48]                # 10601 s
	# for (uint64_t i = 0; i < 39; i++) {
	mov qword ptr [r15 + 16], rax                # 10605 signs
	{load} xor r14d, r14d                        # 10609
	movq xmm15, qword ptr [r15]                  # 10612 io
	movq r13, xmm15                              # 10617
.L10622:
	#   uint16_t j = pos[i];   [i=r14]
	movzx eax, word ptr [r15 + 2*r14 + 304]      # 10622 pos
	#   uint16_t pick16_r = p_pick16(j, d, r);   [io=r13 j=rax]
	mov qword ptr [r15 + 24], rax                # 10631 j
	mov qword ptr [r15 + 32], r14                # 10635 i
	mov qword ptr [r15 + 1456], r13              # 10639 argument io
	mov qword ptr [r15 + 1464], rax              # 10646 argument j
	lea rdx, [r15 + 432]                         # 10653 &d
	mov qword ptr [r15 + 1472], rdx              # 10660 argument d
	lea rcx, [r15 + 944]                         # 10667 &r
	mov qword ptr [r15 + 1480], rcx              # 10674 argument r
	lea r15, [r15 + 1456]                        # 10681
	call m_pick16                                # 10688
	lea r15, [r15 - 1456]                        # 10693
	#   d[217 + i] = pick16_r;   [pick16_r=rax]
	movq xmm15, qword ptr [r15 + 32]             # 10700 i
	movq rdx, xmm15                              # 10706
	mov word ptr [r15 + 2*rdx + 866], ax         # 10711 d+434
	#   p_put16(j, (uint16_t)(1 + ((signs >> i) & 1)), d, r);   [i=rdx]
	{load} mov rcx, rdx                          # 10720
	movq xmm15, qword ptr [r15 + 16]             # 10723 signs
	movq rax, xmm15                              # 10729
	shr rax, cl                                  # 10734
	and rax, 1                                   # 10737
	add rax, 1                                   # 10741
	mov qword ptr [r15 + 1472], rax              # 10745 argument v
	movq xmm15, qword ptr [r15]                  # 10752 io
	movq rax, xmm15                              # 10757
	mov qword ptr [r15 + 1456], rax              # 10762 argument io
	movq xmm15, qword ptr [r15 + 24]             # 10769 j
	movq rdx, xmm15                              # 10775
	mov qword ptr [r15 + 1464], rdx              # 10780 argument j
	lea rdx, [r15 + 432]                         # 10787 &d
	mov qword ptr [r15 + 1480], rdx              # 10794 argument d
	lea rsi, [r15 + 944]                         # 10801 &r
	mov qword ptr [r15 + 1488], rsi              # 10808 argument r
	lea r15, [r15 + 1456]                        # 10815
	call m_put16                                 # 10822
	lea r15, [r15 - 1456]                        # 10827
	# }
	movq xmm15, qword ptr [r15 + 32]             # 10834 i
	movq r14, xmm15                              # 10840
	add r14, 1                                   # 10845
	movq xmm15, qword ptr [r15]                  # 10849 io
	movq r13, xmm15                              # 10854
	cmp r14, 39                                  # 10859
	jb .L10622                                   # 10863
	# for (uint64_t k = 0; k < 256; k++) {
	{load} xor r14d, r14d                        # 10869
	movq xmm15, qword ptr [r15 + 8]              # 10872 c
	movq r12, xmm15                              # 10878
.L10883:
	#   c[k] = (d[k] & 1) + (uint32_t)8380416 * (d[k] >> 1);   [k=r14 c=r12]
	movzx eax, word ptr [r15 + 2*r14 + 432]      # 10883 d
	and eax, 1                                   # 10892
	movzx edx, word ptr [r15 + 2*r14 + 432]      # 10895 d
	shr edx, offset one                          # 10904
	imul edx, edx, 8380416                       # 10907
	{load} add eax, edx                          # 10913
	mov dword ptr [r12 + 4*r14], eax             # 10915 c
	# }   [k=r14]
	add r14, 1                                   # 10919
	cmp r14, 256                                 # 10923
	jb .L10883                                   # 10930
	# p_fntt(c);   [c=r12 io=r13]
	mov qword ptr [r15 + 1456], r13              # 10932 argument io
	mov qword ptr [r15 + 1464], r12              # 10939 argument a
	lea r15, [r15 + 1456]                        # 10946
	call m_fntt                                  # 10953
	lea r15, [r15 - 1456]                        # 10958
	# return (uint32_t)1 - (pos[38] >> 8);
	movzx eax, word ptr [r15 + 380]              # 10965 pos+76
	shr eax, 8                                   # 10973
	mov edx, 1                                   # 10976
	{load} sub edx, eax                          # 10981
	{load} mov rax, rdx                          # 10983
	ret                                          # 10986
	.fill 21, 1, 204

# put16(uint16_t j, uint16_t v, uint16_t d[restrict 256], const uint16_t r[256])
# frame of 48 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_put16:
	# for (uint64_t k = 0; k < 256; k++) {
	#   d[k] ^= (uint16_t)((d[k] ^ v) & ((uint16_t)((r[k] ^ j) - 1) >> 9));
	# }
	movq xmm15, qword ptr [r15 + 16]             # 11008 v
	movq rax, xmm15                              # 11014
	imul eax, eax, 65537                         # 11019
	movq xmm0, rax                               # 11025
	pshufd xmm0, xmm0, 0                         # 11030
	movq xmm15, qword ptr [r15 + 8]              # 11035 j
	movq rax, xmm15                              # 11041
	imul eax, eax, 65537                         # 11046
	movq xmm1, rax                               # 11052
	pshufd xmm1, xmm1, 0                         # 11057
	mov eax, 65537                               # 11062
	movq xmm2, rax                               # 11067
	pshufd xmm2, xmm2, 0                         # 11072
	{load} xor r14d, r14d                        # 11077
	movq xmm15, qword ptr [r15 + 24]             # 11080 d
	movq r13, xmm15                              # 11086
	movq xmm15, qword ptr [r15 + 32]             # 11091 r
	movq r12, xmm15                              # 11097
.L11102:
	movdqu xmm3, xmmword ptr [r13 + 2*r14]       # 11102 d
	movdqu xmm4, xmmword ptr [r13 + 2*r14]       # 11109 d
	pxor xmm4, xmm0                              # 11116
	movdqu xmm5, xmmword ptr [r12 + 2*r14]       # 11120 r
	pxor xmm5, xmm1                              # 11126
	psubw xmm5, xmm2                             # 11130
	psrlw xmm5, 9                                # 11134
	pand xmm4, xmm5                              # 11139
	pxor xmm3, xmm4                              # 11143
	movdqu xmmword ptr [r13 + 2*r14], xmm3       # 11147 d
	add r14, 8                                   # 11154
	cmp r14, 256                                 # 11158
	jb .L11102                                   # 11165
	{load} xor eax, eax                          # 11167
	ret                                          # 11169
	.fill 30, 1, 204

# pick16(uint16_t j, const uint16_t d[256], const uint16_t r[256])
# frame of 48 bytes at r15: arguments and saved values from 0, scratch from 32; loops work on 128 bits at a time
m_pick16:
	# uint16_t old = 0;
	# for (uint64_t k = 0; k < 256; k++) {
	#   old += (uint16_t)(d[k] & ((uint16_t)((r[k] ^ j) - 1) >> 9));
	# }
	# return old;
	pxor xmm0, xmm0                              # 11200
	lea rax, [r15 + 32]                          # 11204 &scratch
	lea rdx, [r15 + 48]                          # 11208 &next frame
.L11212:
	movdqu xmmword ptr [rax], xmm0               # 11212 zeros
	lea rax, [rax + 16]                          # 11216
	{load} cmp rax, rdx                          # 11220
	jb .L11212                                   # 11223
	movq xmm15, qword ptr [r15 + 8]              # 11225 j
	movq rax, xmm15                              # 11231
	imul eax, eax, 65537                         # 11236
	movq xmm1, rax                               # 11242
	pshufd xmm1, xmm1, 0                         # 11247
	mov eax, 65537                               # 11252
	movq xmm2, rax                               # 11257
	pshufd xmm2, xmm2, 0                         # 11262
	{load} xor r14d, r14d                        # 11267
	movq xmm15, qword ptr [r15 + 16]             # 11270 d
	movq r13, xmm15                              # 11276
	movq xmm15, qword ptr [r15 + 24]             # 11281 r
	movq r12, xmm15                              # 11287
.L11292:
	movdqu xmm3, xmmword ptr [r13 + 2*r14]       # 11292 d
	movdqu xmm4, xmmword ptr [r12 + 2*r14]       # 11299 r
	pxor xmm4, xmm1                              # 11305
	psubw xmm4, xmm2                             # 11309
	psrlw xmm4, 9                                # 11313
	pand xmm3, xmm4                              # 11318
	paddw xmm0, xmm3                             # 11322
	add r14, 8                                   # 11326
	cmp r14, 256                                 # 11330
	jb .L11292                                   # 11337
	movdqu xmmword ptr [r15 + 32], xmm0          # 11339 scratch
	movzx eax, word ptr [r15 + 32]               # 11345 scratch
	add rax, 0                                   # 11350
	movzx edx, word ptr [r15 + 34]               # 11354 scratch+2
	{load} add rax, rdx                          # 11359
	movzx edx, word ptr [r15 + 36]               # 11362 scratch+4
	{load} add rax, rdx                          # 11367
	movzx edx, word ptr [r15 + 38]               # 11370 scratch+6
	{load} add rax, rdx                          # 11375
	movzx edx, word ptr [r15 + 40]               # 11378 scratch+8
	{load} add rax, rdx                          # 11383
	movzx edx, word ptr [r15 + 42]               # 11386 scratch+10
	{load} add rax, rdx                          # 11391
	movzx edx, word ptr [r15 + 44]               # 11394 scratch+12
	{load} add rax, rdx                          # 11399
	movzx edx, word ptr [r15 + 46]               # 11402 scratch+14
	{load} add rax, rdx                          # 11407
	movzx eax, ax                                # 11410
	ret                                          # 11413
	.fill 26, 1, 204

# fplaces(uint16_t pos[restrict 64], const uint8_t s[256], const uint16_t r[256])
# frame of 64 bytes at r15: arguments and saved values from 0
m_fplaces:
	# for (uint64_t k = 0; k < 64; k++) {
	{load} xor r14d, r14d                        # 11440
	movq xmm15, qword ptr [r15 + 8]              # 11443 pos
	movq r13, xmm15                              # 11449
	mov r12d, 256                                # 11454
.L11460:
	#   pos[k] = 256;   [pos=r13 k=r14]
	mov word ptr [r13 + 2*r14], r12w             # 11460 pos
	# }   [k=r14]
	add r14, 1                                   # 11466
	cmp r14, 64                                  # 11470
	jb .L11460                                   # 11474
	# uint16_t n = 0;
	# for (uint64_t t = 8; t < 256; t++) {
	{load} xor r14d, r14d                        # 11476
	mov r12d, 8                                  # 11479
	movq xmm15, qword ptr [r15]                  # 11485 io
	movq rbx, xmm15                              # 11490
	movq xmm15, qword ptr [r15 + 16]             # 11495 s
	movq r11, xmm15                              # 11501
	movq xmm15, qword ptr [r15 + 24]             # 11506 r
	movq r10, xmm15                              # 11512
.L11517:
	#   uint16_t j = s[t];   [s=r11 t=r12]
	movzx eax, byte ptr [r11 + r12]              # 11517 s
	#   uint16_t take = (uint16_t)(ct_lt32(n, 39) & ct_le32(j, (uint16_t)(n + 217)));   [n=r14 j=rax]
	cmp r14, 39                                  # 11522
	setb dl                                      # 11526
	movzx edx, dl                                # 11529
	{load} mov rcx, r14                          # 11532
	add ecx, 217                                 # 11535
	{load} cmp rax, rcx                          # 11541
	setbe cl                                     # 11544
	movzx ecx, cl                                # 11547
	{load} and edx, ecx                          # 11550
	#   p_take16((uint16_t)(n + (uint16_t)((uint32_t)64 * (uint16_t)(1 - take))), (uint16_t)(256 - j), pos, r);   [take=rdx n=r14 j=rax pos=r13 r=r10 io=rbx]
	mov ecx, 1                                   # 11552
	{load} sub ecx, edx                          # 11557
	imul ecx, ecx, 64                            # 11559
	{load} add ecx, r14d                         # 11562
	mov esi, 256                                 # 11565
	{load} sub esi, eax                          # 11570
	mov qword ptr [r15 + 32], rdx                # 11572 take
	mov qword ptr [r15 + 40], r12                # 11576 t
	mov qword ptr [r15 + 48], r14                # 11580 n
	mov qword ptr [r15 + 64], rbx                # 11584 argument io
	mov qword ptr [r15 + 72], rcx                # 11588 argument j
	mov qword ptr [r15 + 80], rsi                # 11592 argument d
	mov qword ptr [r15 + 88], r13                # 11596 argument p
	mov qword ptr [r15 + 96], r10                # 11600 argument r
	lea r15, [r15 + 64]                          # 11604
	call m_take16                                # 11608
	lea r15, [r15 - 64]                          # 11613
	#   n += take;
	movq xmm15, qword ptr [r15 + 48]             # 11617 n
	movq r14, xmm15                              # 11623
	movq xmm15, qword ptr [r15 + 32]             # 11628 take
	movq rax, xmm15                              # 11634
	{load} add r14d, eax                         # 11639
	# }
	movq xmm15, qword ptr [r15 + 40]             # 11642 t
	movq r12, xmm15                              # 11648
	add r12, 1                                   # 11653
	movq xmm15, qword ptr [r15]                  # 11657 io
	movq rbx, xmm15                              # 11662
	movq xmm15, qword ptr [r15 + 8]              # 11667 pos
	movq r13, xmm15                              # 11673
	movq xmm15, qword ptr [r15 + 16]             # 11678 s
	movq r11, xmm15                              # 11684
	movq xmm15, qword ptr [r15 + 24]             # 11689 r
	movq r10, xmm15                              # 11695
	cmp r12, 256                                 # 11700
	jb .L11517                                   # 11707
	{load} xor eax, eax                          # 11713
	ret                                          # 11715
	.fill 28, 1, 204

# take16(uint16_t j, uint16_t d, uint16_t p[restrict 64], const uint16_t r[64])
# frame of 48 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_take16:
	# for (uint64_t k = 0; k < 64; k++) {
	#   p[k] -= (uint16_t)(d & ((uint16_t)((r[k] ^ j) - 1) >> 7));
	# }
	movq xmm15, qword ptr [r15 + 16]             # 11744 d
	movq rax, xmm15                              # 11750
	imul eax, eax, 65537                         # 11755
	movq xmm0, rax                               # 11761
	pshufd xmm0, xmm0, 0                         # 11766
	movq xmm15, qword ptr [r15 + 8]              # 11771 j
	movq rax, xmm15                              # 11777
	imul eax, eax, 65537                         # 11782
	movq xmm1, rax                               # 11788
	pshufd xmm1, xmm1, 0                         # 11793
	mov eax, 65537                               # 11798
	movq xmm2, rax                               # 11803
	pshufd xmm2, xmm2, 0                         # 11808
	{load} xor r14d, r14d                        # 11813
	movq xmm15, qword ptr [r15 + 24]             # 11816 p
	movq r13, xmm15                              # 11822
	movq xmm15, qword ptr [r15 + 32]             # 11827 r
	movq r12, xmm15                              # 11833
.L11838:
	movdqu xmm3, xmmword ptr [r13 + 2*r14]       # 11838 p
	movdqu xmm4, xmmword ptr [r12 + 2*r14]       # 11845 r
	pxor xmm4, xmm1                              # 11851
	psubw xmm4, xmm2                             # 11855
	psrlw xmm4, 7                                # 11859
	pand xmm4, xmm0                              # 11864
	psubw xmm3, xmm4                             # 11868
	movdqu xmmword ptr [r13 + 2*r14], xmm3       # 11872 p
	add r14, 8                                   # 11879
	cmp r14, 64                                  # 11883
	jb .L11838                                   # 11887
	{load} xor eax, eax                          # 11889
	ret                                          # 11891
	.fill 28, 1, 204

# quick_pass(const mldsa_io *io, uint64_t k, uint8_t sig[2420], const uint32_t A[4096], const uint32_t s[1024], const uint32_t t[1024], const uint8_t mu[64], const uint8_t rho[64])
# frame of 14448 bytes at r15: arguments and saved values from 0, scratch from 64, ct from 80, c from 112, z from 1136, w from 5232, h from 9328, p from 10352
m_quick_pass:
	pxor xmm0, xmm0                              # 11920
	lea rax, [r15 + 64]                          # 11924 &scratch
	lea rdx, [r15 + 14448]                       # 11928 &next frame
.L11935:
	movdqu xmmword ptr [rax], xmm0               # 11935 zeros
	lea rax, [rax + 16]                          # 11939
	{load} cmp rax, rdx                          # 11943
	jb .L11935                                   # 11946
	# p_commit_to(k, ct, z, w, A, mu, rho);
	movq xmm15, qword ptr [r15]                  # 11948 io
	movq rax, xmm15                              # 11953
	mov qword ptr [r15 + 14448], rax             # 11958 argument io
	movq xmm15, qword ptr [r15 + 8]              # 11965 k
	movq rcx, xmm15                              # 11971
	mov qword ptr [r15 + 14456], rcx             # 11976 argument k
	lea rcx, [r15 + 80]                          # 11983 &ct
	mov qword ptr [r15 + 14464], rcx             # 11987 argument ct
	lea rsi, [r15 + 1136]                        # 11994 &z
	mov qword ptr [r15 + 14472], rsi             # 12001 argument y
	lea rdi, [r15 + 5232]                        # 12008 &w
	mov qword ptr [r15 + 14480], rdi             # 12015 argument w
	movq xmm15, qword ptr [r15 + 24]             # 12022 A
	movq r8, xmm15                               # 12028
	mov qword ptr [r15 + 14488], r8              # 12033 argument A
	movq xmm15, qword ptr [r15 + 48]             # 12040 mu
	movq r8, xmm15                               # 12046
	mov qword ptr [r15 + 14496], r8              # 12051 argument mu
	movq xmm15, qword ptr [r15 + 56]             # 12058 rho
	movq r8, xmm15                               # 12064
	mov qword ptr [r15 + 14504], r8              # 12069 argument rho
	lea r15, [r15 + 14448]                       # 12076
	call m_commit_to                             # 12083
	lea r15, [r15 - 14448]                       # 12088
	# reveal(io, sig, ct, 32);
	{load} xor r14d, r14d                        # 12095
	movq xmm15, qword ptr [r15 + 16]             # 12098 sig
	movq r13, xmm15                              # 12104
.L12109:
	movzx eax, byte ptr [r15 + r14 + 80]         # 12109 ct
	mov byte ptr [r13 + r14], al                 # 12115 sig
	add r14, 1                                   # 12120
	cmp r14, 32                                  # 12124
	jb .L12109                                   # 12128
	mov qword ptr [r15 + 14456], r13             # 12130 argument p
	movq xmm15, qword ptr [r15]                  # 12137 io
	movq rax, xmm15                              # 12142
	mov qword ptr [r15 + 14448], rax             # 12147 argument io
	mov edx, 32                                  # 12154
	mov qword ptr [r15 + 14464], rdx             # 12159 argument len
	mov ecx, 1                                   # 12166
	mov qword ptr [r15 + 14472], rcx             # 12171 argument word
	lea r15, [r15 + 14448]                       # 12178
	call m_out1                                  # 12185
	lea r15, [r15 - 14448]                       # 12190
	# uint64_t v = 2;
	# uint64_t full = p_open_ball(c, sig);
	movq xmm15, qword ptr [r15]                  # 12197 io
	movq rax, xmm15                              # 12202
	mov qword ptr [r15 + 14448], rax             # 12207 argument io
	lea rdx, [r15 + 112]                         # 12214 &c
	mov qword ptr [r15 + 14456], rdx             # 12218 argument c
	movq xmm15, qword ptr [r15 + 16]             # 12225 sig
	movq rcx, xmm15                              # 12231
	mov qword ptr [r15 + 14464], rcx             # 12236 argument ct
	lea r15, [r15 + 14448]                       # 12243
	call m_open_ball                             # 12250
	lea r15, [r15 - 14448]                       # 12255
	# if (full == 1) {   [full=rax]
	mov edx, 2                                   # 12262
	cmp rax, 1                                   # 12267
	jne .L12899                                  # 12271
	#   uint32_t f = p_lows_joint(w, p, s, c);
	movq xmm15, qword ptr [r15]                  # 12277 io
	movq rax, xmm15                              # 12282
	mov qword ptr [r15 + 14448], rax             # 12287 argument io
	lea rcx, [r15 + 5232]                        # 12294 &w
	mov qword ptr [r15 + 14456], rcx             # 12301 argument w
	lea rsi, [r15 + 10352]                       # 12308 &p
	mov qword ptr [r15 + 14464], rsi             # 12315 argument v
	movq xmm15, qword ptr [r15 + 32]             # 12322 s
	movq rdi, xmm15                              # 12328
	mov qword ptr [r15 + 14472], rdi             # 12333 argument s
	lea rdi, [r15 + 112]                         # 12340 &c
	mov qword ptr [r15 + 14480], rdi             # 12344 argument c
	lea r15, [r15 + 14448]                       # 12351
	call m_lows_joint                            # 12358
	lea r15, [r15 - 14448]                       # 12363
	#   v = (uint64_t)reveal64(io, (uint64_t)1 - f);   [f=rax]
	mov edx, 1                                   # 12370
	{load} sub rdx, rax                          # 12375
	mov qword ptr [r15 + 64], rdx                # 12378 scratch
	movq xmm15, qword ptr [r15]                  # 12382 io
	movq rax, xmm15                              # 12387
	mov qword ptr [r15 + 14448], rax             # 12392 argument io
	lea rdx, [r15 + 64]                          # 12399 &scratch
	mov qword ptr [r15 + 14456], rdx             # 12403 argument p
	mov ecx, 8                                   # 12410
	mov qword ptr [r15 + 14464], rcx             # 12415 argument len
	mov qword ptr [r15 + 14472], rcx             # 12422 argument word
	lea r15, [r15 + 14448]                       # 12429
	call m_out1                                  # 12436
	lea r15, [r15 - 14448]                       # 12441
	mov rax, qword ptr [r15 + 64]                # 12448 scratch
	#   if (v == 1) {   [v=rax]
	cmp rax, 1                                   # 12452
	jne .L12896                                  # 12456
	#     f = p_answer_joint(z, p);
	movq xmm15, qword ptr [r15]                  # 12462 io
	movq rax, xmm15                              # 12467
	mov qword ptr [r15 + 14448], rax             # 12472 argument io
	lea rdx, [r15 + 1136]                        # 12479 &z
	mov qword ptr [r15 + 14456], rdx             # 12486 argument z
	lea rcx, [r15 + 10352]                       # 12493 &p
	mov qword ptr [r15 + 14464], rcx             # 12500 argument v
	lea r15, [r15 + 14448]                       # 12507
	call m_answer_joint                          # 12514
	lea r15, [r15 - 14448]                       # 12519
	#     v = (uint64_t)reveal64(io, (uint64_t)1 - f);   [f=rax]
	mov edx, 1                                   # 12526
	{load} sub rdx, rax                          # 12531
	mov qword ptr [r15 + 64], rdx                # 12534 scratch
	movq xmm15, qword ptr [r15]                  # 12538 io
	movq rax, xmm15                              # 12543
	mov qword ptr [r15 + 14448], rax             # 12548 argument io
	lea rdx, [r15 + 64]                          # 12555 &scratch
	mov qword ptr [r15 + 14456], rdx             # 12559 argument p
	mov ecx, 8                                   # 12566
	mov qword ptr [r15 + 14464], rcx             # 12571 argument len
	mov qword ptr [r15 + 14472], rcx             # 12578 argument word
	lea r15, [r15 + 14448]                       # 12585
	call m_out1                                  # 12592
	lea r15, [r15 - 14448]                       # 12597
	mov rax, qword ptr [r15 + 64]                # 12604 scratch
	#     if (v == 1) {   [v=rax]
	cmp rax, 1                                   # 12608
	jne .L12896                                  # 12612
	#       f = p_hinted(h, w, t, c);
	movq xmm15, qword ptr [r15]                  # 12618 io
	movq rax, xmm15                              # 12623
	mov qword ptr [r15 + 14448], rax             # 12628 argument io
	lea rdx, [r15 + 9328]                        # 12635 &h
	mov qword ptr [r15 + 14456], rdx             # 12642 argument h
	lea rcx, [r15 + 5232]                        # 12649 &w
	mov qword ptr [r15 + 14464], rcx             # 12656 argument r
	movq xmm15, qword ptr [r15 + 40]             # 12663 t
	movq rsi, xmm15                              # 12669
	mov qword ptr [r15 + 14472], rsi             # 12674 argument t
	lea rsi, [r15 + 112]                         # 12681 &c
	mov qword ptr [r15 + 14480], rsi             # 12685 argument c
	lea r15, [r15 + 14448]                       # 12692
	call m_hinted                                # 12699
	lea r15, [r15 - 14448]                       # 12704
	#       v = (uint64_t)reveal64(io, (uint64_t)1 - f);   [f=rax]
	mov edx, 1                                   # 12711
	{load} sub rdx, rax                          # 12716
	mov qword ptr [r15 + 64], rdx                # 12719 scratch
	movq xmm15, qword ptr [r15]                  # 12723 io
	movq rax, xmm15                              # 12728
	mov qword ptr [r15 + 14448], rax             # 12733 argument io
	lea rdx, [r15 + 64]                          # 12740 &scratch
	mov qword ptr [r15 + 14456], rdx             # 12744 argument p
	mov ecx, 8                                   # 12751
	mov qword ptr [r15 + 14464], rcx             # 12756 argument len
	mov qword ptr [r15 + 14472], rcx             # 12763 argument word
	lea r15, [r15 + 14448]                       # 12770
	call m_out1                                  # 12777
	lea r15, [r15 - 14448]                       # 12782
	mov rax, qword ptr [r15 + 64]                # 12789 scratch
	#       if (v == 1) {   [v=rax]
	cmp rax, 1                                   # 12793
	jne .L12896                                  # 12797
	#         p_finish(io, sig, z, h);
	mov qword ptr [r15 + 8], rax                 # 12799 v
	movq xmm15, qword ptr [r15]                  # 12803 io
	movq rdx, xmm15                              # 12808
	mov qword ptr [r15 + 14448], rdx             # 12813 argument io
	movq xmm15, qword ptr [r15 + 16]             # 12820 sig
	movq rdx, xmm15                              # 12826
	mov qword ptr [r15 + 14456], rdx             # 12831 argument sig
	lea rdx, [r15 + 1136]                        # 12838 &z
	mov qword ptr [r15 + 14464], rdx             # 12845 argument z
	lea rcx, [r15 + 9328]                        # 12852 &h
	mov qword ptr [r15 + 14472], rcx             # 12859 argument h
	lea r15, [r15 + 14448]                       # 12866
	call m_finish                                # 12873
	lea r15, [r15 - 14448]                       # 12878
	movq xmm15, qword ptr [r15 + 8]              # 12885 v
	movq rax, xmm15                              # 12891
.L12896:
	{load} mov rdx, rax                          # 12896
.L12899:
	# return v;
	{load} mov rax, rdx                          # 12899
	ret                                          # 12902
	.fill 25, 1, 204

# finish(const mldsa_io *io, uint8_t sig[2420], const uint32_t z[1024], const uint8_t h[1024])
# frame of 3360 bytes at r15: arguments and saved values from 0, b from 32, g from 2336
m_finish:
	pxor xmm0, xmm0                              # 12928
	lea rax, [r15 + 32]                          # 12932 &b
	lea rdx, [r15 + 3360]                        # 12936 &next frame
.L12943:
	movdqu xmmword ptr [rax], xmm0               # 12943 zeros
	lea rax, [rax + 16]                          # 12947
	{load} cmp rax, rdx                          # 12951
	jb .L12943                                   # 12954
	# p_pack(18, b, 2304, z, 1024);
	movq xmm15, qword ptr [r15]                  # 12956 io
	movq rax, xmm15                              # 12961
	mov qword ptr [r15 + 3360], rax              # 12966 argument io
	mov ecx, 18                                  # 12973
	mov qword ptr [r15 + 3368], rcx              # 12978 argument c
	lea rsi, [r15 + 32]                          # 12985 &b
	mov qword ptr [r15 + 3376], rsi              # 12989 argument o
	mov edi, 2304                                # 12996
	mov qword ptr [r15 + 3384], rdi              # 13001 argument o_len
	movq xmm15, qword ptr [r15 + 16]             # 13008 z
	movq r8, xmm15                               # 13014
	mov qword ptr [r15 + 3392], r8               # 13019 argument a
	mov r8d, 1024                                # 13026
	mov qword ptr [r15 + 3400], r8               # 13032 argument a_len
	lea r15, [r15 + 3360]                        # 13039
	call m_pack                                  # 13046
	lea r15, [r15 - 3360]                        # 13051
	# reveal(io, sig + 32, b, 2304);
	movq xmm15, qword ptr [r15 + 8]              # 13058 sig
	movq rax, xmm15                              # 13064
	lea rdx, [rax + 32]                          # 13069
	{load} xor r14d, r14d                        # 13073
.L13076:
	movzx ecx, byte ptr [r15 + r14 + 32]         # 13076 b
	mov byte ptr [rdx + r14], cl                 # 13082
	add r14, 1                                   # 13086
	cmp r14, 2304                                # 13090
	jb .L13076                                   # 13097
	mov qword ptr [r15 + 3368], rdx              # 13099 argument p
	movq xmm15, qword ptr [r15]                  # 13106 io
	movq rdx, xmm15                              # 13111
	mov qword ptr [r15 + 3360], rdx              # 13116 argument io
	mov ecx, 2304                                # 13123
	mov qword ptr [r15 + 3376], rcx              # 13128 argument len
	mov esi, 1                                   # 13135
	mov qword ptr [r15 + 3384], rsi              # 13140 argument word
	lea r15, [r15 + 3360]                        # 13147
	call m_out1                                  # 13154
	lea r15, [r15 - 3360]                        # 13159
	# reveal(io, g, h, 1024);
	{load} xor r14d, r14d                        # 13166
	movq xmm15, qword ptr [r15 + 24]             # 13169 h
	movq r13, xmm15                              # 13175
.L13180:
	movzx eax, byte ptr [r13 + r14]              # 13180
	mov byte ptr [r15 + r14 + 2336], al          # 13186 g
	add r14, 1                                   # 13194
	cmp r14, 1024                                # 13198
	jb .L13180                                   # 13205
	movq xmm15, qword ptr [r15]                  # 13207 io
	movq rax, xmm15                              # 13212
	mov qword ptr [r15 + 3360], rax              # 13217 argument io
	lea rdx, [r15 + 2336]                        # 13224 &g
	mov qword ptr [r15 + 3368], rdx              # 13231 argument p
	mov ecx, 1024                                # 13238
	mov qword ptr [r15 + 3376], rcx              # 13243 argument len
	mov esi, 1                                   # 13250
	mov qword ptr [r15 + 3384], rsi              # 13255 argument word
	lea r15, [r15 + 3360]                        # 13262
	call m_out1                                  # 13269
	lea r15, [r15 - 3360]                        # 13274
	# p_bzero(sig + 2336, 84);
	movq xmm15, qword ptr [r15 + 8]              # 13281 sig
	movq rax, xmm15                              # 13287
	lea rdx, [rax + 2336]                        # 13292
	mov qword ptr [r15 + 3368], rdx              # 13299 argument a
	movq xmm15, qword ptr [r15]                  # 13306 io
	movq rdx, xmm15                              # 13311
	mov qword ptr [r15 + 3360], rdx              # 13316 argument io
	mov edx, 84                                  # 13323
	mov qword ptr [r15 + 3376], rdx              # 13328 argument a_len
	lea r15, [r15 + 3360]                        # 13335
	call m_bzero                                 # 13342
	lea r15, [r15 - 3360]                        # 13347
	# uint64_t n = 0;
	# for (uint64_t i = 0; i < 4; i++) {
	{load} xor r14d, r14d                        # 13354
	{load} xor r13d, r13d                        # 13357
	movq xmm15, qword ptr [r15 + 8]              # 13360 sig
	movq r12, xmm15                              # 13366
	{load} xor ebx, ebx                          # 13371
.L13373:
	#   for (uint64_t j = 0; j < 256; j++) {
	#     if (g[256 * i + j] == 1) {   [i=r13 j=rbx]
	mov eax, 256                                 # 13373
	imul rax, r13                                # 13378
	{load} add rax, rbx                          # 13382
	movzx eax, byte ptr [r15 + rax + 2336]       # 13385 g
	cmp rax, 1                                   # 13394
	jne .L13412                                  # 13398
	#       sig[2336 + n] = (uint8_t)j;   [sig=r12 n=r14 j=rbx]
	mov byte ptr [r12 + r14 + 2336], bl          # 13400 sig+2336
	#       n += 1;   [n=r14]
	add r14, 1                                   # 13408
.L13412:
	#   }   [j=rbx]
	add rbx, 1                                   # 13412
	cmp rbx, 256                                 # 13416
	jb .L13373                                   # 13423
	#   sig[2416 + i] = (uint8_t)n;   [sig=r12 i=r13 n=r14]
	mov byte ptr [r12 + r13 + 2416], r14b        # 13425 sig+2416
	# }   [i=r13]
	add r13, 1                                   # 13433
	{load} xor ebx, ebx                          # 13437
	cmp r13, 4                                   # 13439
	jb .L13373                                   # 13443
	{load} xor eax, eax                          # 13445
	ret                                          # 13447
	.fill 24, 1, 204

# bzero(uint8_t *restrict a, uint64_t a_len)
# frame of 32 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_bzero:
	# for (uint64_t i = 0; i < a_len; i++) {
	#   a[i] = 0;
	# }
	movq xmm15, qword ptr [r15 + 16]             # 13472 a_len
	movq rax, xmm15                              # 13478
	and rax, 15                                  # 13483
	movq xmm15, qword ptr [r15 + 16]             # 13487 a_len
	movq rdx, xmm15                              # 13493
	{load} sub rdx, rax                          # 13498
	cmp rdx, 0                                   # 13501
	jbe .L13541                                  # 13505
	{load} xor r14d, r14d                        # 13507
	movq xmm15, qword ptr [r15 + 8]              # 13510 a
	movq r13, xmm15                              # 13516
.L13521:
	pxor xmm0, xmm0                              # 13521
	movdqu xmmword ptr [r13 + r14], xmm0         # 13525 a
	add r14, 16                                  # 13532
	{load} cmp r14, rdx                          # 13536
	jb .L13521                                   # 13539
.L13541:
	movq xmm15, qword ptr [r15 + 16]             # 13541 a_len
	movq rax, xmm15                              # 13547
	{load} cmp rdx, rax                          # 13552
	jae .L13584                                  # 13555
	movq xmm15, qword ptr [r15 + 8]              # 13557 a
	movq r14, xmm15                              # 13563
	{load} xor r13d, r13d                        # 13568
.L13571:
	mov byte ptr [r14 + rdx], r13b               # 13571 a
	add rdx, 1                                   # 13575
	{load} cmp rdx, rax                          # 13579
	jb .L13571                                   # 13582
.L13584:
	{load} xor eax, eax                          # 13584
	ret                                          # 13586
	.fill 29, 1, 204

# hinted(uint8_t h[restrict 1024], const uint32_t r[1024], const uint32_t t[1024], const uint32_t c[256])
# frame of 8240 bytes at r15: arguments and saved values from 0, v from 48, u from 4144
m_hinted:
	pxor xmm0, xmm0                              # 13616
	lea rax, [r15 + 48]                          # 13620 &v
	lea rdx, [r15 + 8240]                        # 13624 &next frame
.L13631:
	movdqu xmmword ptr [rax], xmm0               # 13631 zeros
	lea rax, [rax + 16]                          # 13635
	{load} cmp rax, rdx                          # 13639
	jb .L13631                                   # 13642
	# p_fcmul(v, 1024, t, 1024, c);
	movq xmm15, qword ptr [r15]                  # 13644 io
	movq rax, xmm15                              # 13649
	mov qword ptr [r15 + 8240], rax              # 13654 argument io
	lea rcx, [r15 + 48]                          # 13661 &v
	mov qword ptr [r15 + 8248], rcx              # 13665 argument v
	mov esi, 1024                                # 13672
	mov qword ptr [r15 + 8256], rsi              # 13677 argument v_len
	movq xmm15, qword ptr [r15 + 24]             # 13684 t
	movq rdi, xmm15                              # 13690
	mov qword ptr [r15 + 8264], rdi              # 13695 argument s
	mov qword ptr [r15 + 8272], rsi              # 13702 argument s_len
	movq xmm15, qword ptr [r15 + 32]             # 13709 c
	movq rdi, xmm15                              # 13715
	mov qword ptr [r15 + 8280], rdi              # 13720 argument c
	lea r15, [r15 + 8240]                        # 13727
	call m_fcmul                                 # 13734
	lea r15, [r15 - 8240]                        # 13739
	# uint32_t f = p_far(v);
	movq xmm15, qword ptr [r15]                  # 13746 io
	movq rax, xmm15                              # 13751
	mov qword ptr [r15 + 8240], rax              # 13756 argument io
	lea rdx, [r15 + 48]                          # 13763 &v
	mov qword ptr [r15 + 8248], rdx              # 13767 argument v
	lea r15, [r15 + 8240]                        # 13774
	call m_far                                   # 13781
	lea r15, [r15 - 8240]                        # 13786
	# p_fadd(v, 1024, r, 1024);
	mov qword ptr [r15 + 24], rax                # 13793 f
	movq xmm15, qword ptr [r15]                  # 13797 io
	movq rdx, xmm15                              # 13802
	mov qword ptr [r15 + 8240], rdx              # 13807 argument io
	lea rcx, [r15 + 48]                          # 13814 &v
	mov qword ptr [r15 + 8248], rcx              # 13818 argument a
	mov esi, 1024                                # 13825
	mov qword ptr [r15 + 8256], rsi              # 13830 argument a_len
	movq xmm15, qword ptr [r15 + 16]             # 13837 r
	movq rdi, xmm15                              # 13843
	mov qword ptr [r15 + 8264], rdi              # 13848 argument b
	mov qword ptr [r15 + 8272], rsi              # 13855 argument b_len
	lea r15, [r15 + 8240]                        # 13862
	call m_fadd                                  # 13869
	lea r15, [r15 - 8240]                        # 13874
	# p_tops(u, v);
	movq xmm15, qword ptr [r15]                  # 13881 io
	movq rax, xmm15                              # 13886
	mov qword ptr [r15 + 8240], rax              # 13891 argument io
	lea rdx, [r15 + 4144]                        # 13898 &u
	mov qword ptr [r15 + 8248], rdx              # 13905 argument a
	lea rcx, [r15 + 48]                          # 13912 &v
	mov qword ptr [r15 + 8256], rcx              # 13916 argument b
	lea r15, [r15 + 8240]                        # 13923
	call m_tops                                  # 13930
	lea r15, [r15 - 8240]                        # 13935
	# p_tops(v, r);
	movq xmm15, qword ptr [r15]                  # 13942 io
	movq rax, xmm15                              # 13947
	mov qword ptr [r15 + 8240], rax              # 13952 argument io
	lea rdx, [r15 + 48]                          # 13959 &v
	mov qword ptr [r15 + 8248], rdx              # 13963 argument a
	movq xmm15, qword ptr [r15 + 16]             # 13970 r
	movq rcx, xmm15                              # 13976
	mov qword ptr [r15 + 8256], rcx              # 13981 argument b
	lea r15, [r15 + 8240]                        # 13988
	call m_tops                                  # 13995
	lea r15, [r15 - 8240]                        # 14000
	# p_wrap44(u);
	movq xmm15, qword ptr [r15]                  # 14007 io
	movq rax, xmm15                              # 14012
	mov qword ptr [r15 + 8240], rax              # 14017 argument io
	lea rdx, [r15 + 4144]                        # 14024 &u
	mov qword ptr [r15 + 8248], rdx              # 14031 argument a
	lea r15, [r15 + 8240]                        # 14038
	call m_wrap44                                # 14045
	lea r15, [r15 - 8240]                        # 14050
	# p_wrap44(v);
	movq xmm15, qword ptr [r15]                  # 14057 io
	movq rax, xmm15                              # 14062
	mov qword ptr [r15 + 8240], rax              # 14067 argument io
	lea rdx, [r15 + 48]                          # 14074 &v
	mov qword ptr [r15 + 8248], rdx              # 14078 argument a
	lea r15, [r15 + 8240]                        # 14085
	call m_wrap44                                # 14092
	lea r15, [r15 - 8240]                        # 14097
	# p_differ(u, v);
	movq xmm15, qword ptr [r15]                  # 14104 io
	movq rax, xmm15                              # 14109
	mov qword ptr [r15 + 8240], rax              # 14114 argument io
	lea rdx, [r15 + 4144]                        # 14121 &u
	mov qword ptr [r15 + 8248], rdx              # 14128 argument a
	lea rcx, [r15 + 48]                          # 14135 &v
	mov qword ptr [r15 + 8256], rcx              # 14139 argument b
	lea r15, [r15 + 8240]                        # 14146
	call m_differ                                # 14153
	lea r15, [r15 - 8240]                        # 14158
	# for (uint64_t n = 0; n < 1024; n++) {
	{load} xor r14d, r14d                        # 14165
	movq xmm15, qword ptr [r15 + 8]              # 14168 h
	movq r13, xmm15                              # 14174
.L14179:
	#   h[n] = (uint8_t)u[n];   [n=r14 h=r13]
	mov eax, dword ptr [r15 + 4*r14 + 4144]      # 14179 u
	mov byte ptr [r13 + r14], al                 # 14187 h
	# }   [n=r14]
	add r14, 1                                   # 14192
	cmp r14, 1024                                # 14196
	jb .L14179                                   # 14203
	# uint32_t total_r = p_total(u);
	movq xmm15, qword ptr [r15]                  # 14205 io
	movq rax, xmm15                              # 14210
	mov qword ptr [r15 + 8240], rax              # 14215 argument io
	lea rax, [r15 + 4144]                        # 14222 &u
	mov qword ptr [r15 + 8248], rax              # 14229 argument a
	lea r15, [r15 + 8240]                        # 14236
	call m_total                                 # 14243
	lea r15, [r15 - 8240]                        # 14248
	# return ((0 - f) | (80 - total_r)) >> 31;   [total_r=rax]
	{load} xor edx, edx                          # 14255
	movq xmm15, qword ptr [r15 + 24]             # 14257 f
	movq rcx, xmm15                              # 14263
	{load} sub edx, ecx                          # 14268
	mov ecx, 80                                  # 14270
	{load} sub ecx, eax                          # 14275
	{load} or edx, ecx                           # 14277
	shr edx, 31                                  # 14279
	{load} mov rax, rdx                          # 14282
	ret                                          # 14285
	.fill 18, 1, 204

# total(const uint32_t a[1024])
# frame of 32 bytes at r15: arguments and saved values from 0, scratch from 16; loops work on 128 bits at a time
m_total:
	# uint32_t f = 0;
	# for (uint64_t n = 0; n < 1024; n++) {
	#   f += a[n];
	# }
	# return f;
	pxor xmm0, xmm0                              # 14304
	lea rax, [r15 + 16]                          # 14308 &scratch
	lea rdx, [r15 + 32]                          # 14312 &next frame
.L14316:
	movdqu xmmword ptr [rax], xmm0               # 14316 zeros
	lea rax, [rax + 16]                          # 14320
	{load} cmp rax, rdx                          # 14324
	jb .L14316                                   # 14327
	{load} xor r14d, r14d                        # 14329
	movq xmm15, qword ptr [r15 + 8]              # 14332 a
	movq r13, xmm15                              # 14338
.L14343:
	movdqu xmm1, xmmword ptr [r13 + 4*r14]       # 14343 a
	paddd xmm0, xmm1                             # 14350
	add r14, 4                                   # 14354
	cmp r14, 1024                                # 14358
	jb .L14343                                   # 14365
	movdqu xmmword ptr [r15 + 16], xmm0          # 14367 scratch
	mov eax, dword ptr [r15 + 16]                # 14373 scratch
	add rax, 0                                   # 14377
	mov edx, dword ptr [r15 + 20]                # 14381 scratch+4
	{load} add rax, rdx                          # 14385
	mov edx, dword ptr [r15 + 24]                # 14388 scratch+8
	{load} add rax, rdx                          # 14392
	mov edx, dword ptr [r15 + 28]                # 14395 scratch+12
	{load} add rax, rdx                          # 14399
	{load} mov eax, eax                          # 14402
	ret                                          # 14404
	.fill 27, 1, 204

# differ(uint32_t a[restrict 1024], const uint32_t b[1024])
# frame of 32 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_differ:
	# for (uint64_t n = 0; n < 1024; n++) {
	#   a[n] = (((a[n] ^ b[n]) & 63) + 63) >> 6;
	# }
	mov eax, 63                                  # 14432
	movq xmm0, rax                               # 14437
	pshufd xmm0, xmm0, 0                         # 14442
	{load} xor r14d, r14d                        # 14447
	movq xmm15, qword ptr [r15 + 8]              # 14450 a
	movq r13, xmm15                              # 14456
	movq xmm15, qword ptr [r15 + 16]             # 14461 b
	movq r12, xmm15                              # 14467
.L14472:
	movdqu xmm1, xmmword ptr [r13 + 4*r14]       # 14472 a
	movdqu xmm2, xmmword ptr [r12 + 4*r14]       # 14479 b
	pxor xmm1, xmm2                              # 14485
	pand xmm1, xmm0                              # 14489
	paddd xmm1, xmm0                             # 14493
	psrld xmm1, 6                                # 14497
	movdqu xmmword ptr [r13 + 4*r14], xmm1       # 14502 a
	add r14, 4                                   # 14509
	cmp r14, 1024                                # 14513
	jb .L14472                                   # 14520
	{load} xor eax, eax                          # 14522
	ret                                          # 14524
	.fill 19, 1, 204

# far(const uint32_t v[1024])
# frame of 32 bytes at r15: arguments and saved values from 0, scratch from 16; loops work on 128 bits at a time
m_far:
	# uint32_t f = 0;
	# for (uint64_t n = 0; n < 1024; n++) {
	#   f += ((95231 - v[n]) & (v[n] - 8285186)) >> 30;
	# }
	# return f;
	pxor xmm0, xmm0                              # 14544
	lea rax, [r15 + 16]                          # 14548 &scratch
	lea rdx, [r15 + 32]                          # 14552 &next frame
.L14556:
	movdqu xmmword ptr [rax], xmm0               # 14556 zeros
	lea rax, [rax + 16]                          # 14560
	{load} cmp rax, rdx                          # 14564
	jb .L14556                                   # 14567
	mov eax, 95231                               # 14569
	movq xmm1, rax                               # 14574
	pshufd xmm1, xmm1, 0                         # 14579
	mov ecx, 8285186                             # 14584
	movq xmm2, rcx                               # 14589
	pshufd xmm2, xmm2, 0                         # 14594
	{load} xor r14d, r14d                        # 14599
	movq xmm15, qword ptr [r15 + 8]              # 14602 v
	movq r13, xmm15                              # 14608
.L14613:
	movdqu xmm3, xmmword ptr [r13 + 4*r14]       # 14613 v
	movdqa xmm4, xmm1                            # 14620
	psubd xmm4, xmm3                             # 14624
	movdqu xmm3, xmmword ptr [r13 + 4*r14]       # 14628 v
	psubd xmm3, xmm2                             # 14635
	pand xmm4, xmm3                              # 14639
	psrld xmm4, 30                               # 14643
	paddd xmm0, xmm4                             # 14648
	add r14, 4                                   # 14652
	cmp r14, 1024                                # 14656
	jb .L14613                                   # 14663
	movdqu xmmword ptr [r15 + 16], xmm0          # 14665 scratch
	mov eax, dword ptr [r15 + 16]                # 14671 scratch
	add rax, 0                                   # 14675
	mov edx, dword ptr [r15 + 20]                # 14679 scratch+4
	{load} add rax, rdx                          # 14683
	mov edx, dword ptr [r15 + 24]                # 14686 scratch+8
	{load} add rax, rdx                          # 14690
	mov edx, dword ptr [r15 + 28]                # 14693 scratch+12
	{load} add rax, rdx                          # 14697
	{load} mov eax, eax                          # 14700
	ret                                          # 14702
	.fill 17, 1, 204

# answer_joint(uint32_t z[restrict 1024], const uint32_t v[1024])
# frame of 32 bytes at r15: arguments and saved values from 0
m_answer_joint:
	# p_low11(z, v);
	movq xmm15, qword ptr [r15]                  # 14720 io
	movq rax, xmm15                              # 14725
	mov qword ptr [r15 + 32], rax                # 14730 argument io
	movq xmm15, qword ptr [r15 + 8]              # 14734 z
	movq rdx, xmm15                              # 14740
	mov qword ptr [r15 + 40], rdx                # 14745 argument z
	movq xmm15, qword ptr [r15 + 16]             # 14749 v
	movq rcx, xmm15                              # 14755
	mov qword ptr [r15 + 48], rcx                # 14760 argument v
	lea r15, [r15 + 32]                          # 14764
	call m_low11                                 # 14768
	lea r15, [r15 - 32]                          # 14773
	# p_lower(z, 1024);
	movq xmm15, qword ptr [r15]                  # 14777 io
	movq rax, xmm15                              # 14782
	mov qword ptr [r15 + 32], rax                # 14787 argument io
	movq xmm15, qword ptr [r15 + 8]              # 14791 z
	movq rdx, xmm15                              # 14797
	mov qword ptr [r15 + 40], rdx                # 14802 argument a
	mov ecx, 1024                                # 14806
	mov qword ptr [r15 + 48], rcx                # 14811 argument a_len
	lea r15, [r15 + 32]                          # 14815
	call m_lower                                 # 14819
	lea r15, [r15 - 32]                          # 14824
	# uint32_t out5_r = p_out5(79, 262065, z);
	movq xmm15, qword ptr [r15]                  # 14828 io
	movq rax, xmm15                              # 14833
	mov qword ptr [r15 + 32], rax                # 14838 argument io
	mov eax, 79                                  # 14842
	mov qword ptr [r15 + 40], rax                # 14847 argument lo
	mov edx, 262065                              # 14851
	mov qword ptr [r15 + 48], rdx                # 14856 argument hi
	movq xmm15, qword ptr [r15 + 8]              # 14860 z
	movq rcx, xmm15                              # 14866
	mov qword ptr [r15 + 56], rcx                # 14871 argument z
	lea r15, [r15 + 32]                          # 14875
	call m_out5                                  # 14879
	lea r15, [r15 - 32]                          # 14884
	# return (0 - out5_r) >> 31;   [out5_r=rax]
	{load} xor edx, edx                          # 14888
	{load} sub edx, eax                          # 14890
	shr edx, 31                                  # 14892
	{load} mov rax, rdx                          # 14895
	ret                                          # 14898
	.fill 29, 1, 204

# out5(uint32_t lo, uint32_t hi, const uint32_t z[1024])
# frame of 48 bytes at r15: arguments and saved values from 0, scratch from 32; loops work on 128 bits at a time
m_out5:
	# uint32_t f = 0;
	# for (uint64_t n = 0; n < 1024; n++) {
	#   f += ((z[n] - lo) | (hi - z[n])) >> 30;
	# }
	# return f;
	pxor xmm0, xmm0                              # 14928
	lea rax, [r15 + 32]                          # 14932 &scratch
	lea rdx, [r15 + 48]                          # 14936 &next frame
.L14940:
	movdqu xmmword ptr [rax], xmm0               # 14940 zeros
	lea rax, [rax + 16]                          # 14944
	{load} cmp rax, rdx                          # 14948
	jb .L14940                                   # 14951
	movq xmm1, qword ptr [r15 + 8]               # 14953 lo
	pshufd xmm1, xmm1, 0                         # 14959
	movq xmm2, qword ptr [r15 + 16]              # 14964 hi
	pshufd xmm2, xmm2, 0                         # 14970
	{load} xor r14d, r14d                        # 14975
	movq xmm15, qword ptr [r15 + 24]             # 14978 z
	movq r13, xmm15                              # 14984
.L14989:
	movdqu xmm3, xmmword ptr [r13 + 4*r14]       # 14989 z
	psubd xmm3, xmm1                             # 14996
	movdqu xmm4, xmmword ptr [r13 + 4*r14]       # 15000 z
	movdqa xmm5, xmm2                            # 15007
	psubd xmm5, xmm4                             # 15011
	por xmm3, xmm5                               # 15015
	psrld xmm3, 30                               # 15019
	paddd xmm0, xmm3                             # 15024
	add r14, 4                                   # 15028
	cmp r14, 1024                                # 15032
	jb .L14989                                   # 15039
	movdqu xmmword ptr [r15 + 32], xmm0          # 15041 scratch
	mov eax, dword ptr [r15 + 32]                # 15047 scratch
	add rax, 0                                   # 15051
	mov edx, dword ptr [r15 + 36]                # 15055 scratch+4
	{load} add rax, rdx                          # 15059
	mov edx, dword ptr [r15 + 40]                # 15062 scratch+8
	{load} add rax, rdx                          # 15066
	mov edx, dword ptr [r15 + 44]                # 15069 scratch+12
	{load} add rax, rdx                          # 15073
	{load} mov eax, eax                          # 15076
	ret                                          # 15078
	.fill 25, 1, 204

# low11(uint32_t z[restrict 1024], const uint32_t v[1024])
# frame of 32 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_low11:
	# for (uint64_t i = 0; i < 1024; i++) {
	#   z[i] = 8512513 - z[i] - (v[i] & 0x7ff);
	# }
	mov eax, 8512513                             # 15104
	movq xmm0, rax                               # 15109
	pshufd xmm0, xmm0, 0                         # 15114
	mov edx, 2047                                # 15119
	movq xmm1, rdx                               # 15124
	pshufd xmm1, xmm1, 0                         # 15129
	{load} xor r14d, r14d                        # 15134
	movq xmm15, qword ptr [r15 + 8]              # 15137 z
	movq r13, xmm15                              # 15143
	movq xmm15, qword ptr [r15 + 16]             # 15148 v
	movq r12, xmm15                              # 15154
.L15159:
	movdqu xmm2, xmmword ptr [r13 + 4*r14]       # 15159 z
	movdqa xmm3, xmm0                            # 15166
	psubd xmm3, xmm2                             # 15170
	movdqu xmm2, xmmword ptr [r12 + 4*r14]       # 15174 v
	pand xmm2, xmm1                              # 15180
	psubd xmm3, xmm2                             # 15184
	movdqu xmmword ptr [r13 + 4*r14], xmm3       # 15188 z
	add r14, 4                                   # 15195
	cmp r14, 1024                                # 15199
	jb .L15159                                   # 15206
	{load} xor eax, eax                          # 15208
	ret                                          # 15210
	.fill 21, 1, 204

# lows_joint(uint32_t w[restrict 1024], uint32_t v[restrict 1024], const uint32_t s[1024], const uint32_t c[256])
# frame of 48 bytes at r15: arguments and saved values from 0
m_lows_joint:
	# p_fcmul(v, 1024, s, 1024, c);
	movq xmm15, qword ptr [r15]                  # 15232 io
	movq rax, xmm15                              # 15237
	mov qword ptr [r15 + 48], rax                # 15242 argument io
	movq xmm15, qword ptr [r15 + 16]             # 15246 v
	movq rdx, xmm15                              # 15252
	mov qword ptr [r15 + 56], rdx                # 15257 argument v
	mov ecx, 1024                                # 15261
	mov qword ptr [r15 + 64], rcx                # 15266 argument v_len
	movq xmm15, qword ptr [r15 + 24]             # 15270 s
	movq rsi, xmm15                              # 15276
	mov qword ptr [r15 + 72], rsi                # 15281 argument s
	mov qword ptr [r15 + 80], rcx                # 15285 argument s_len
	movq xmm15, qword ptr [r15 + 32]             # 15289 c
	movq rsi, xmm15                              # 15295
	mov qword ptr [r15 + 88], rsi                # 15300 argument c
	lea r15, [r15 + 48]                          # 15304
	call m_fcmul                                 # 15308
	lea r15, [r15 - 48]                          # 15313
	# p_lift11(v);
	movq xmm15, qword ptr [r15]                  # 15317 io
	movq rax, xmm15                              # 15322
	mov qword ptr [r15 + 48], rax                # 15327 argument io
	movq xmm15, qword ptr [r15 + 16]             # 15331 v
	movq rdx, xmm15                              # 15337
	mov qword ptr [r15 + 56], rdx                # 15342 argument a
	lea r15, [r15 + 48]                          # 15346
	call m_lift11                                # 15350
	lea r15, [r15 - 48]                          # 15355
	# p_lower(v, 1024);
	movq xmm15, qword ptr [r15]                  # 15359 io
	movq rax, xmm15                              # 15364
	mov qword ptr [r15 + 48], rax                # 15369 argument io
	movq xmm15, qword ptr [r15 + 16]             # 15373 v
	movq rdx, xmm15                              # 15379
	mov qword ptr [r15 + 56], rdx                # 15384 argument a
	mov ecx, 1024                                # 15388
	mov qword ptr [r15 + 64], rcx                # 15393 argument a_len
	lea r15, [r15 + 48]                          # 15397
	call m_lower                                 # 15401
	lea r15, [r15 - 48]                          # 15406
	# p_high11(w, v);
	movq xmm15, qword ptr [r15]                  # 15410 io
	movq rax, xmm15                              # 15415
	mov qword ptr [r15 + 48], rax                # 15420 argument io
	movq xmm15, qword ptr [r15 + 8]              # 15424 w
	movq rdx, xmm15                              # 15430
	mov qword ptr [r15 + 56], rdx                # 15435 argument w
	movq xmm15, qword ptr [r15 + 16]             # 15439 v
	movq rcx, xmm15                              # 15445
	mov qword ptr [r15 + 64], rcx                # 15450 argument v
	lea r15, [r15 + 48]                          # 15454
	call m_high11                                # 15458
	lea r15, [r15 - 48]                          # 15463
	# p_fold(w, 1024);
	movq xmm15, qword ptr [r15]                  # 15467 io
	movq rax, xmm15                              # 15472
	mov qword ptr [r15 + 48], rax                # 15477 argument io
	movq xmm15, qword ptr [r15 + 8]              # 15481 w
	movq rdx, xmm15                              # 15487
	mov qword ptr [r15 + 56], rdx                # 15492 argument a
	mov ecx, 1024                                # 15496
	mov qword ptr [r15 + 64], rcx                # 15501 argument a_len
	lea r15, [r15 + 48]                          # 15505
	call m_fold                                  # 15509
	lea r15, [r15 - 48]                          # 15514
	# p_lower(w, 1024);
	movq xmm15, qword ptr [r15]                  # 15518 io
	movq rax, xmm15                              # 15523
	mov qword ptr [r15 + 48], rax                # 15528 argument io
	movq xmm15, qword ptr [r15 + 8]              # 15532 w
	movq rdx, xmm15                              # 15538
	mov qword ptr [r15 + 56], rdx                # 15543 argument a
	mov ecx, 1024                                # 15547
	mov qword ptr [r15 + 64], rcx                # 15552 argument a_len
	lea r15, [r15 + 48]                          # 15556
	call m_lower                                 # 15560
	lea r15, [r15 - 48]                          # 15565
	# uint32_t lowfails_r = p_lowfails(w);
	movq xmm15, qword ptr [r15]                  # 15569 io
	movq rax, xmm15                              # 15574
	mov qword ptr [r15 + 48], rax                # 15579 argument io
	movq xmm15, qword ptr [r15 + 8]              # 15583 w
	movq rax, xmm15                              # 15589
	mov qword ptr [r15 + 56], rax                # 15594 argument w
	lea r15, [r15 + 48]                          # 15598
	call m_lowfails                              # 15602
	lea r15, [r15 - 48]                          # 15607
	# return (0 - lowfails_r) >> 31;   [lowfails_r=rax]
	{load} xor edx, edx                          # 15611
	{load} sub edx, eax                          # 15613
	shr edx, 31                                  # 15615
	{load} mov rax, rdx                          # 15618
	ret                                          # 15621
	.fill 26, 1, 204

# lowfails(const uint32_t w[1024])
# frame of 32 bytes at r15: arguments and saved values from 0, scratch from 16; loops work on 128 bits at a time
m_lowfails:
	# uint32_t f = 0;
	# for (uint64_t n = 0; n < 1024; n++) {
	#   uint32_t u = p_ftop(w[n]);
	#   uint32_t x = w[n] + 95153 + (u << 12) + (u << 11) - ((u << 17) + (u << 16) + ((u + 20) >> 6));
	#   f += (x | (190306 - x)) >> 30;
	# }
	# return f;
	pxor xmm0, xmm0                              # 15648
	lea rax, [r15 + 16]                          # 15652 &scratch
	lea rdx, [r15 + 32]                          # 15656 &next frame
.L15660:
	movdqu xmmword ptr [rax], xmm0               # 15660 zeros
	lea rax, [rax + 16]                          # 15664
	{load} cmp rax, rdx                          # 15668
	jb .L15660                                   # 15671
	mov eax, 127                                 # 15673
	movq xmm1, rax                               # 15678
	pshufd xmm1, xmm1, 0                         # 15683
	mov ecx, 8388608                             # 15688
	movq xmm2, rcx                               # 15693
	pshufd xmm2, xmm2, 0                         # 15698
	mov esi, 95153                               # 15703
	movq xmm3, rsi                               # 15708
	pshufd xmm3, xmm3, 0                         # 15713
	mov edi, 20                                  # 15718
	movq xmm4, rdi                               # 15723
	pshufd xmm4, xmm4, 0                         # 15728
	mov r8d, 190306                              # 15733
	movq xmm5, r8                                # 15739
	pshufd xmm5, xmm5, 0                         # 15744
	{load} xor r14d, r14d                        # 15749
	movq xmm15, qword ptr [r15 + 8]              # 15752 w
	movq r13, xmm15                              # 15758
.L15763:
	movdqu xmm6, xmmword ptr [r13 + 4*r14]       # 15763 w
	paddd xmm6, xmm1                             # 15770
	psrld xmm6, 7                                # 15774
	movdqa xmm7, xmm6                            # 15779
	pslld xmm7, 13                               # 15783
	movdqa xmm8, xmm6                            # 15788
	pslld xmm8, 11                               # 15793
	paddd xmm7, xmm8                             # 15799
	movdqa xmm8, xmm6                            # 15804
	pslld xmm8, 10                               # 15809
	paddd xmm7, xmm8                             # 15815
	movdqa xmm8, xmm6                            # 15820
	pslld xmm8, 3                                # 15825
	paddd xmm7, xmm8                             # 15831
	movdqa xmm8, xmm6                            # 15836
	pslld xmm8, 1                                # 15841
	paddd xmm7, xmm8                             # 15847
	paddd xmm7, xmm6                             # 15852
	paddd xmm7, xmm2                             # 15856
	psrld xmm7, 24                               # 15860
	movdqu xmm6, xmmword ptr [r13 + 4*r14]       # 15865 w
	paddd xmm6, xmm3                             # 15872
	movdqa xmm8, xmm7                            # 15876
	pslld xmm8, 12                               # 15881
	paddd xmm6, xmm8                             # 15887
	movdqa xmm8, xmm7                            # 15892
	pslld xmm8, 11                               # 15897
	paddd xmm6, xmm8                             # 15903
	movdqa xmm8, xmm7                            # 15908
	pslld xmm8, 17                               # 15913
	movdqa xmm9, xmm7                            # 15919
	pslld xmm9, 16                               # 15924
	paddd xmm8, xmm9                             # 15930
	paddd xmm7, xmm4                             # 15935
	psrld xmm7, 6                                # 15939
	paddd xmm8, xmm7                             # 15944
	psubd xmm6, xmm8                             # 15949
	movdqa xmm7, xmm5                            # 15954
	psubd xmm7, xmm6                             # 15958
	por xmm6, xmm7                               # 15962
	psrld xmm6, 30                               # 15966
	paddd xmm0, xmm6                             # 15971
	add r14, 4                                   # 15975
	cmp r14, 1024                                # 15979
	jb .L15763                                   # 15986
	movdqu xmmword ptr [r15 + 16], xmm0          # 15992 scratch
	mov eax, dword ptr [r15 + 16]                # 15998 scratch
	add rax, 0                                   # 16002
	mov edx, dword ptr [r15 + 20]                # 16006 scratch+4
	{load} add rax, rdx                          # 16010
	mov edx, dword ptr [r15 + 24]                # 16013 scratch+8
	{load} add rax, rdx                          # 16017
	mov edx, dword ptr [r15 + 28]                # 16020 scratch+12
	{load} add rax, rdx                          # 16024
	{load} mov eax, eax                          # 16027
	ret                                          # 16029
	.fill 18, 1, 204

# high11(uint32_t w[restrict 1024], const uint32_t v[1024])
# frame of 32 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_high11:
	# for (uint64_t i = 0; i < 1024; i++) {
	#   w[i] = w[i] + 8381441 - (v[i] >> 11);
	# }
	mov eax, 8381441                             # 16048
	movq xmm0, rax                               # 16053
	pshufd xmm0, xmm0, 0                         # 16058
	{load} xor r14d, r14d                        # 16063
	movq xmm15, qword ptr [r15 + 8]              # 16066 w
	movq r13, xmm15                              # 16072
	movq xmm15, qword ptr [r15 + 16]             # 16077 v
	movq r12, xmm15                              # 16083
.L16088:
	movdqu xmm1, xmmword ptr [r13 + 4*r14]       # 16088 w
	paddd xmm1, xmm0                             # 16095
	movdqu xmm2, xmmword ptr [r12 + 4*r14]       # 16099 v
	psrld xmm2, 11                               # 16105
	psubd xmm1, xmm2                             # 16110
	movdqu xmmword ptr [r13 + 4*r14], xmm1       # 16114 w
	add r14, 4                                   # 16121
	cmp r14, 1024                                # 16125
	jb .L16088                                   # 16132
	{load} xor eax, eax                          # 16134
	ret                                          # 16136
	.fill 23, 1, 204

# lift11(uint32_t a[restrict 1024])
# frame of 16 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_lift11:
	# for (uint64_t i = 0; i < 1024; i++) {
	#   a[i] += 2098176;
	# }
	mov eax, 2098176                             # 16160
	movq xmm0, rax                               # 16165
	pshufd xmm0, xmm0, 0                         # 16170
	{load} xor r14d, r14d                        # 16175
	movq xmm15, qword ptr [r15 + 8]              # 16178 a
	movq r13, xmm15                              # 16184
.L16189:
	movdqu xmm1, xmmword ptr [r13 + 4*r14]       # 16189 a
	paddd xmm1, xmm0                             # 16196
	movdqu xmmword ptr [r13 + 4*r14], xmm1       # 16200 a
	add r14, 4                                   # 16207
	cmp r14, 1024                                # 16211
	jb .L16189                                   # 16218
	{load} xor eax, eax                          # 16220
	ret                                          # 16222
	.fill 17, 1, 204

# fcmul(uint32_t *restrict v, uint64_t v_len, const uint32_t *s, uint64_t s_len, const uint32_t c[256])
# frame of 48 bytes at r15: arguments and saved values from 0
m_fcmul:
	# for (uint64_t i = 0, i_end = v_len >> 8; i < i_end; i++) {
	movq xmm15, qword ptr [r15 + 16]             # 16240 v_len
	movq rax, xmm15                              # 16246
	shr rax, 8                                   # 16251
	cmp rax, 0                                   # 16255
	jbe .L16501                                  # 16259
	mov qword ptr [r15 + 16], rax                # 16265 i_end
	{load} xor r14d, r14d                        # 16269
	movq xmm15, qword ptr [r15 + 8]              # 16272 v
	movq r13, xmm15                              # 16278
	movq xmm15, qword ptr [r15 + 24]             # 16283 s
	movq r12, xmm15                              # 16289
	movq xmm15, qword ptr [r15 + 40]             # 16294 c
	movq rbx, xmm15                              # 16300
.L16305:
	#   for (uint64_t j = 0; j < 256; j++) {
	{load} xor r11d, r11d                        # 16305
.L16308:
	#     uint32_t mont_r = p_mont((uint64_t)c[j] * s[256 * i + j]);   [c=rbx j=r11 i=r14 s=r12]
	mov eax, dword ptr [rbx + 4*r11]             # 16308 c
	mov edx, 256                                 # 16312
	imul rdx, r14                                # 16317
	{load} add rdx, r11                          # 16321
	mov edx, dword ptr [r12 + 4*rdx]             # 16324 s
	imul rax, rdx                                # 16328
	#       mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rax]
	{load} mov edx, eax                          # 16332
	imul edx, edx, 4236238847                    # 16334
	#       mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rdx p=rax]
	imul rdx, rdx, 8380417                       # 16340
	{load} add rax, rdx                          # 16347
	shr rax, 32                                  # 16350
	#     v[256 * i + j] = mont_r;   [i=r14 j=r11 v=r13 mont_r=rax]
	mov edx, 256                                 # 16354
	imul rdx, r14                                # 16359
	{load} add rdx, r11                          # 16363
	mov dword ptr [r13 + 4*rdx], eax             # 16366 v
	#   }   [j=r11]
	add r11, 1                                   # 16371
	cmp r11, 256                                 # 16375
	jb .L16308                                   # 16382
	#   p_backward(v + 256 * i);   [i=r14 v=r13]
	mov eax, 256                                 # 16384
	imul rax, r14                                # 16389
	lea rax, [r13 + 4*rax]                       # 16393
	mov qword ptr [r15 + 32], r14                # 16398 i
	mov qword ptr [r15 + 56], rax                # 16402 argument a
	movq xmm15, qword ptr [r15]                  # 16406 io
	movq rax, xmm15                              # 16411
	mov qword ptr [r15 + 48], rax                # 16416 argument io
	lea r15, [r15 + 48]                          # 16420
	call m_backward                              # 16424
	lea r15, [r15 - 48]                          # 16429
	# }
	movq xmm15, qword ptr [r15 + 32]             # 16433 i
	movq r14, xmm15                              # 16439
	add r14, 1                                   # 16444
	movq xmm15, qword ptr [r15 + 8]              # 16448 v
	movq r13, xmm15                              # 16454
	movq xmm15, qword ptr [r15 + 24]             # 16459 s
	movq r12, xmm15                              # 16465
	movq xmm15, qword ptr [r15 + 40]             # 16470 c
	movq rbx, xmm15                              # 16476
	movq xmm15, qword ptr [r15 + 16]             # 16481 i_end
	movq rax, xmm15                              # 16487
	{load} cmp r14, rax                          # 16492
	jb .L16305                                   # 16495
.L16501:
	{load} xor eax, eax                          # 16501
	ret                                          # 16503
	.fill 24, 1, 204

# open_ball(uint32_t c[restrict 256], const uint8_t ct[32])
# frame of 288 bytes at r15: arguments and saved values from 0, s from 32
m_open_ball:
	pxor xmm0, xmm0                              # 16528
	lea rax, [r15 + 32]                          # 16532 &s
	lea rdx, [r15 + 288]                         # 16536 &next frame
.L16543:
	movdqu xmmword ptr [rax], xmm0               # 16543 zeros
	lea rax, [rax + 16]                          # 16547
	{load} cmp rax, rdx                          # 16551
	jb .L16543                                   # 16554
	# p_shake256_1(ct, 32, s, 256);
	movq xmm15, qword ptr [r15]                  # 16556 io
	movq rax, xmm15                              # 16561
	mov qword ptr [r15 + 288], rax               # 16566 argument io
	movq xmm15, qword ptr [r15 + 16]             # 16573 ct
	movq rcx, xmm15                              # 16579
	mov qword ptr [r15 + 296], rcx               # 16584 argument m0
	mov ecx, 32                                  # 16591
	mov qword ptr [r15 + 304], rcx               # 16596 argument m0_len
	lea rsi, [r15 + 32]                          # 16603 &s
	mov qword ptr [r15 + 312], rsi               # 16607 argument out
	mov edi, 256                                 # 16614
	mov qword ptr [r15 + 320], rdi               # 16619 argument out_len
	lea r15, [r15 + 288]                         # 16626
	call m_shake256_1                            # 16633
	lea r15, [r15 - 288]                         # 16638
	# p_vzero(c, 256);
	movq xmm15, qword ptr [r15]                  # 16645 io
	movq rax, xmm15                              # 16650
	mov qword ptr [r15 + 288], rax               # 16655 argument io
	movq xmm15, qword ptr [r15 + 8]              # 16662 c
	movq rdx, xmm15                              # 16668
	mov qword ptr [r15 + 296], rdx               # 16673 argument a
	mov ecx, 256                                 # 16680
	mov qword ptr [r15 + 304], rcx               # 16685 argument a_len
	lea r15, [r15 + 288]                         # 16692
	call m_vzero                                 # 16699
	lea r15, [r15 - 288]                         # 16704
	# uint64_t signs = p_load64(s);
	#   load64: uint32_t load32_r = p_load32(s);
	#   load64: uint32_t load32_r_2 = p_load32(s + 4);
	#   load64: return load32_r + ((uint64_t)load32_r_2 << 32);
	mov rax, qword ptr [r15 + 32]                # 16711 s
	# uint64_t i = 217;
	# for (uint64_t t = 8; t < 256; t++) {
	mov r14d, 217                                # 16715
	mov r13d, 8                                  # 16721
	movq xmm15, qword ptr [r15 + 8]              # 16727 c
	movq r12, xmm15                              # 16733
.L16738:
	#   uint64_t j = s[t];   [t=r13]
	movzx edx, byte ptr [r15 + r13 + 32]         # 16738 s
	#   if (i < 256 && j <= i) {   [i=r14 j=rdx]
	cmp r14, 256                                 # 16744
	setb cl                                      # 16751
	movzx ecx, cl                                # 16754
	{load} cmp rdx, r14                          # 16757
	setbe sil                                    # 16760
	movzx esi, sil                               # 16764
	{load} and ecx, esi                          # 16768
	cmp rcx, 0                                   # 16770
	je .L16825                                   # 16774
	#     c[i] = c[j];   [c=r12 j=rdx i=r14]
	mov ecx, dword ptr [r12 + 4*rdx]             # 16776 c
	mov dword ptr [r12 + 4*r14], ecx             # 16780 c
	#     c[j] = (uint32_t)(1 + 8380415 * ((signs >> (i - 217)) & 1));   [i=r14 signs=rax c=r12 j=rdx]
	{load} mov rcx, r14                          # 16784
	sub rcx, 217                                 # 16787
	{load} mov rsi, rax                          # 16794
	shr rsi, cl                                  # 16797
	and rsi, 1                                   # 16800
	mov ecx, 8380415                             # 16804
	imul rcx, rsi                                # 16809
	add rcx, 1                                   # 16813
	mov dword ptr [r12 + 4*rdx], ecx             # 16817 c
	#     i += 1;   [i=r14]
	add r14, 1                                   # 16821
.L16825:
	# }   [t=r13]
	add r13, 1                                   # 16825
	cmp r13, 256                                 # 16829
	jb .L16738                                   # 16836
	# p_fntt(c);   [c=r12]
	mov qword ptr [r15 + 16], r14                # 16838 i
	mov qword ptr [r15 + 296], r12               # 16842 argument a
	movq xmm15, qword ptr [r15]                  # 16849 io
	movq rax, xmm15                              # 16854
	mov qword ptr [r15 + 288], rax               # 16859 argument io
	lea r15, [r15 + 288]                         # 16866
	call m_fntt                                  # 16873
	lea r15, [r15 - 288]                         # 16878
	# return i >> 8;
	movq xmm15, qword ptr [r15 + 16]             # 16885 i
	movq rax, xmm15                              # 16891
	shr rax, 8                                   # 16896
	ret                                          # 16900
	.fill 27, 1, 204

# vzero(uint32_t *restrict a, uint64_t a_len)
# frame of 32 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_vzero:
	# for (uint64_t i = 0; i < a_len; i++) {
	#   a[i] = 0;
	# }
	movq xmm15, qword ptr [r15 + 16]             # 16928 a_len
	movq rax, xmm15                              # 16934
	and rax, 3                                   # 16939
	movq xmm15, qword ptr [r15 + 16]             # 16943 a_len
	movq rdx, xmm15                              # 16949
	{load} sub rdx, rax                          # 16954
	cmp rdx, 0                                   # 16957
	jbe .L16997                                  # 16961
	{load} xor r14d, r14d                        # 16963
	movq xmm15, qword ptr [r15 + 8]              # 16966 a
	movq r13, xmm15                              # 16972
.L16977:
	pxor xmm0, xmm0                              # 16977
	movdqu xmmword ptr [r13 + 4*r14], xmm0       # 16981 a
	add r14, 4                                   # 16988
	{load} cmp r14, rdx                          # 16992
	jb .L16977                                   # 16995
.L16997:
	movq xmm15, qword ptr [r15 + 16]             # 16997 a_len
	movq rax, xmm15                              # 17003
	{load} cmp rdx, rax                          # 17008
	jae .L17040                                  # 17011
	movq xmm15, qword ptr [r15 + 8]              # 17013 a
	movq r14, xmm15                              # 17019
	{load} xor r13d, r13d                        # 17024
.L17027:
	mov dword ptr [r14 + 4*rdx], r13d            # 17027 a
	add rdx, 1                                   # 17031
	{load} cmp rdx, rax                          # 17035
	jb .L17027                                   # 17038
.L17040:
	{load} xor eax, eax                          # 17040
	ret                                          # 17042
	.fill 29, 1, 204

# commit_to(uint64_t k, uint8_t ct[restrict 32], uint32_t y[restrict 1024], uint32_t w[restrict 1024], const uint32_t A[4096], const uint8_t mu[64], const uint8_t rho[64])
# frame of 4928 bytes at r15: arguments and saved values from 0, b from 64, v from 832
m_commit_to:
	pxor xmm0, xmm0                              # 17072
	lea rax, [r15 + 64]                          # 17076 &b
	lea rdx, [r15 + 4928]                        # 17080 &next frame
.L17087:
	movdqu xmmword ptr [rax], xmm0               # 17087 zeros
	lea rax, [rax + 16]                          # 17091
	{load} cmp rax, rdx                          # 17095
	jb .L17087                                   # 17098
	# p_mask(k, y, rho);
	movq xmm15, qword ptr [r15]                  # 17100 io
	movq rax, xmm15                              # 17105
	mov qword ptr [r15 + 4928], rax              # 17110 argument io
	movq xmm15, qword ptr [r15 + 8]              # 17117 k
	movq rcx, xmm15                              # 17123
	mov qword ptr [r15 + 4936], rcx              # 17128 argument k
	movq xmm15, qword ptr [r15 + 24]             # 17135 y
	movq rcx, xmm15                              # 17141
	mov qword ptr [r15 + 4944], rcx              # 17146 argument y
	movq xmm15, qword ptr [r15 + 56]             # 17153 rho
	movq rsi, xmm15                              # 17159
	mov qword ptr [r15 + 4952], rsi              # 17164 argument rho
	lea r15, [r15 + 4928]                        # 17171
	call m_mask                                  # 17178
	lea r15, [r15 - 4928]                        # 17183
	# p_famul(w, A, y);
	movq xmm15, qword ptr [r15]                  # 17190 io
	movq rax, xmm15                              # 17195
	mov qword ptr [r15 + 4928], rax              # 17200 argument io
	movq xmm15, qword ptr [r15 + 32]             # 17207 w
	movq rdx, xmm15                              # 17213
	mov qword ptr [r15 + 4936], rdx              # 17218 argument w
	movq xmm15, qword ptr [r15 + 40]             # 17225 A
	movq rcx, xmm15                              # 17231
	mov qword ptr [r15 + 4944], rcx              # 17236 argument A
	movq xmm15, qword ptr [r15 + 24]             # 17243 y
	movq rcx, xmm15                              # 17249
	mov qword ptr [r15 + 4952], rcx              # 17254 argument y
	lea r15, [r15 + 4928]                        # 17261
	call m_famul                                 # 17268
	lea r15, [r15 - 4928]                        # 17273
	# p_tops(v, w);
	movq xmm15, qword ptr [r15]                  # 17280 io
	movq rax, xmm15                              # 17285
	mov qword ptr [r15 + 4928], rax              # 17290 argument io
	lea rdx, [r15 + 832]                         # 17297 &v
	mov qword ptr [r15 + 4936], rdx              # 17304 argument a
	movq xmm15, qword ptr [r15 + 32]             # 17311 w
	movq rcx, xmm15                              # 17317
	mov qword ptr [r15 + 4944], rcx              # 17322 argument b
	lea r15, [r15 + 4928]                        # 17329
	call m_tops                                  # 17336
	lea r15, [r15 - 4928]                        # 17341
	# p_wrap44(v);
	movq xmm15, qword ptr [r15]                  # 17348 io
	movq rax, xmm15                              # 17353
	mov qword ptr [r15 + 4928], rax              # 17358 argument io
	lea rdx, [r15 + 832]                         # 17365 &v
	mov qword ptr [r15 + 4936], rdx              # 17372 argument a
	lea r15, [r15 + 4928]                        # 17379
	call m_wrap44                                # 17386
	lea r15, [r15 - 4928]                        # 17391
	# p_pack(6, b, 768, v, 1024);
	movq xmm15, qword ptr [r15]                  # 17398 io
	movq rax, xmm15                              # 17403
	mov qword ptr [r15 + 4928], rax              # 17408 argument io
	mov edx, 6                                   # 17415
	mov qword ptr [r15 + 4936], rdx              # 17420 argument c
	lea rcx, [r15 + 64]                          # 17427 &b
	mov qword ptr [r15 + 4944], rcx              # 17431 argument o
	mov esi, 768                                 # 17438
	mov qword ptr [r15 + 4952], rsi              # 17443 argument o_len
	lea rdi, [r15 + 832]                         # 17450 &v
	mov qword ptr [r15 + 4960], rdi              # 17457 argument a
	mov r8d, 1024                                # 17464
	mov qword ptr [r15 + 4968], r8               # 17470 argument a_len
	lea r15, [r15 + 4928]                        # 17477
	call m_pack                                  # 17484
	lea r15, [r15 - 4928]                        # 17489
	# p_shake256_2(mu, 64, b, 768, ct, 32);
	movq xmm15, qword ptr [r15]                  # 17496 io
	movq rax, xmm15                              # 17501
	mov qword ptr [r15 + 4928], rax              # 17506 argument io
	movq xmm15, qword ptr [r15 + 48]             # 17513 mu
	movq rax, xmm15                              # 17519
	mov qword ptr [r15 + 4936], rax              # 17524 argument m0
	mov eax, 64                                  # 17531
	mov qword ptr [r15 + 4944], rax              # 17536 argument m0_len
	lea rdx, [r15 + 64]                          # 17543 &b
	mov qword ptr [r15 + 4952], rdx              # 17547 argument m1
	mov ecx, 768                                 # 17554
	mov qword ptr [r15 + 4960], rcx              # 17559 argument m1_len
	movq xmm15, qword ptr [r15 + 16]             # 17566 ct
	movq rsi, xmm15                              # 17572
	mov qword ptr [r15 + 4968], rsi              # 17577 argument out
	mov esi, 32                                  # 17584
	mov qword ptr [r15 + 4976], rsi              # 17589 argument out_len
	lea r15, [r15 + 4928]                        # 17596
	call m_shake256_2                            # 17603
	lea r15, [r15 - 4928]                        # 17608
	{load} xor eax, eax                          # 17615
	ret                                          # 17617
	.fill 30, 1, 204

# wrap44(uint32_t a[restrict 1024])
# frame of 16 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_wrap44:
	# for (uint64_t n = 0; n < 1024; n++) {
	#   a[n] &= (a[n] - 44) >> 26;
	# }
	mov eax, 44                                  # 17648
	movq xmm0, rax                               # 17653
	pshufd xmm0, xmm0, 0                         # 17658
	{load} xor r14d, r14d                        # 17663
	movq xmm15, qword ptr [r15 + 8]              # 17666 a
	movq r13, xmm15                              # 17672
.L17677:
	movdqu xmm1, xmmword ptr [r13 + 4*r14]       # 17677 a
	movdqu xmm2, xmmword ptr [r13 + 4*r14]       # 17684 a
	psubd xmm2, xmm0                             # 17691
	psrld xmm2, 26                               # 17695
	pand xmm1, xmm2                              # 17700
	movdqu xmmword ptr [r13 + 4*r14], xmm1       # 17704 a
	add r14, 4                                   # 17711
	cmp r14, 1024                                # 17715
	jb .L17677                                   # 17722
	{load} xor eax, eax                          # 17724
	ret                                          # 17726
	.fill 17, 1, 204

# tops(uint32_t a[restrict 1024], const uint32_t b[1024])
# frame of 32 bytes at r15: arguments and saved values from 0
m_tops:
	# for (uint64_t n = 0; n < 1024; n++) {
	{load} xor r14d, r14d                        # 17744
	movq xmm15, qword ptr [r15 + 8]              # 17747 a
	movq r13, xmm15                              # 17753
	movq xmm15, qword ptr [r15 + 16]             # 17758 b
	movq r12, xmm15                              # 17764
.L17769:
	#   uint32_t ftop_r = p_ftop(b[n]);   [b=r12 n=r14]
	mov eax, dword ptr [r12 + 4*r14]             # 17769 b
	#     ftop: uint32_t x = (a + 127) >> 7;   [a=rax]
	add eax, 127                                 # 17773
	shr eax, 7                                   # 17776
	#     ftop: return ((x << 13) + (x << 11) + (x << 10) + (x << 3) + (x << 1) + x + 8388608) >> 24;   [x=rax]
	{load} mov rdx, rax                          # 17779
	shl edx, 13                                  # 17782
	{load} mov rcx, rax                          # 17785
	shl ecx, 11                                  # 17788
	{load} add edx, ecx                          # 17791
	{load} mov rcx, rax                          # 17793
	shl ecx, 10                                  # 17796
	{load} add edx, ecx                          # 17799
	{load} mov rcx, rax                          # 17801
	shl ecx, 3                                   # 17804
	{load} add edx, ecx                          # 17807
	{load} mov rcx, rax                          # 17809
	shl ecx, offset one                          # 17812
	{load} add edx, ecx                          # 17815
	{load} add edx, eax                          # 17817
	add edx, 8388608                             # 17819
	shr edx, 24                                  # 17825
	#   a[n] = ftop_r;   [a=r13 n=r14 ftop_r=rdx]
	mov dword ptr [r13 + 4*r14], edx             # 17828 a
	# }   [n=r14]
	add r14, 1                                   # 17833
	cmp r14, 1024                                # 17837
	jb .L17769                                   # 17844
	{load} xor eax, eax                          # 17846
	ret                                          # 17848
	.fill 23, 1, 204

# mask(uint64_t k, uint32_t y[restrict 1024], const uint8_t rho[64])
# frame of 640 bytes at r15: arguments and saved values from 0, b from 48, ix from 624
m_mask:
	pxor xmm0, xmm0                              # 17872
	lea rax, [r15 + 48]                          # 17876 &b
	lea rdx, [r15 + 640]                         # 17880 &next frame
.L17887:
	movdqu xmmword ptr [rax], xmm0               # 17887 zeros
	lea rax, [rax + 16]                          # 17891
	{load} cmp rax, rdx                          # 17895
	jb .L17887                                   # 17898
	# for (uint64_t r = 0; r < 4; r++) {
	{load} xor r14d, r14d                        # 17900
	movq xmm15, qword ptr [r15]                  # 17903 io
	movq r13, xmm15                              # 17908
	movq xmm15, qword ptr [r15 + 8]              # 17913 k
	movq r12, xmm15                              # 17919
	movq xmm15, qword ptr [r15 + 24]             # 17924 rho
	movq rbx, xmm15                              # 17930
.L17935:
	#   ix[0] = (uint8_t)(k + r);   [k=r12 r=r14]
	lea rax, [r12 + r14]                         # 17935
	movzx eax, al                                # 17939
	mov byte ptr [r15 + 624], al                 # 17942 ix
	#   ix[1] = (uint8_t)((k + r) >> 8);   [k=r12 r=r14]
	lea rax, [r12 + r14]                         # 17949
	shr rax, 8                                   # 17953
	movzx eax, al                                # 17957
	mov byte ptr [r15 + 625], al                 # 17960 ix+1
	#   p_shake256_2(rho, 64, ix, 2, b, 576);   [rho=rbx io=r13]
	mov qword ptr [r15 + 32], r14                # 17967 r
	mov qword ptr [r15 + 640], r13               # 17971 argument io
	mov qword ptr [r15 + 648], rbx               # 17978 argument m0
	mov eax, 64                                  # 17985
	mov qword ptr [r15 + 656], rax               # 17990 argument m0_len
	lea rdx, [r15 + 624]                         # 17997 &ix
	mov qword ptr [r15 + 664], rdx               # 18004 argument m1
	mov ecx, 2                                   # 18011
	mov qword ptr [r15 + 672], rcx               # 18016 argument m1_len
	lea rsi, [r15 + 48]                          # 18023 &b
	mov qword ptr [r15 + 680], rsi               # 18027 argument out
	mov edi, 576                                 # 18034
	mov qword ptr [r15 + 688], rdi               # 18039 argument out_len
	lea r15, [r15 + 640]                         # 18046
	call m_shake256_2                            # 18053
	lea r15, [r15 - 640]                         # 18058
	#   p_unpack18(y + 256 * r, 256, b, 576);
	mov eax, 256                                 # 18065
	movq xmm15, qword ptr [r15 + 32]             # 18070 r
	movq rdx, xmm15                              # 18076
	imul rax, rdx                                # 18081
	movq xmm15, qword ptr [r15 + 16]             # 18085 y
	movq rcx, xmm15                              # 18091
	lea rax, [rcx + 4*rax]                       # 18096
	mov qword ptr [r15 + 648], rax               # 18100 argument a
	movq xmm15, qword ptr [r15]                  # 18107 io
	movq rax, xmm15                              # 18112
	mov qword ptr [r15 + 640], rax               # 18117 argument io
	mov esi, 256                                 # 18124
	mov qword ptr [r15 + 656], rsi               # 18129 argument a_len
	lea rdi, [r15 + 48]                          # 18136 &b
	mov qword ptr [r15 + 664], rdi               # 18140 argument o
	mov r8d, 576                                 # 18147
	mov qword ptr [r15 + 672], r8                # 18153 argument o_len
	lea r15, [r15 + 640]                         # 18160
	call m_unpack18                              # 18167
	lea r15, [r15 - 640]                         # 18172
	# }
	movq xmm15, qword ptr [r15 + 32]             # 18179 r
	movq r14, xmm15                              # 18185
	add r14, 1                                   # 18190
	movq xmm15, qword ptr [r15]                  # 18194 io
	movq r13, xmm15                              # 18199
	movq xmm15, qword ptr [r15 + 8]              # 18204 k
	movq r12, xmm15                              # 18210
	movq xmm15, qword ptr [r15 + 24]             # 18215 rho
	movq rbx, xmm15                              # 18221
	cmp r14, 4                                   # 18226
	jb .L17935                                   # 18230
	# p_ffrom(131072, y, 1024);   [io=r13]
	mov qword ptr [r15 + 640], r13               # 18236 argument io
	mov eax, 131072                              # 18243
	mov qword ptr [r15 + 648], rax               # 18248 argument x
	movq xmm15, qword ptr [r15 + 16]             # 18255 y
	movq rdx, xmm15                              # 18261
	mov qword ptr [r15 + 656], rdx               # 18266 argument a
	mov edx, 1024                                # 18273
	mov qword ptr [r15 + 664], rdx               # 18278 argument a_len
	lea r15, [r15 + 640]                         # 18285
	call m_ffrom                                 # 18292
	lea r15, [r15 - 640]                         # 18297
	{load} xor eax, eax                          # 18304
	ret                                          # 18306
	.fill 29, 1, 204

# unpack18(uint32_t *restrict a, uint64_t a_len, const uint8_t *o, uint64_t o_len)
# frame of 48 bytes at r15: arguments and saved values from 0
m_unpack18:
	# for (uint64_t i = 0, i_end = a_len >> 2; i < i_end; i++) {
	movq xmm15, qword ptr [r15 + 16]             # 18336 a_len
	movq rax, xmm15                              # 18342
	shr rax, 2                                   # 18347
	cmp rax, 0                                   # 18351
	jbe .L18525                                  # 18355
	{load} xor r14d, r14d                        # 18361
	movq xmm15, qword ptr [r15 + 8]              # 18364 a
	movq r13, xmm15                              # 18370
	movq xmm15, qword ptr [r15 + 24]             # 18375 o
	movq r12, xmm15                              # 18381
.L18386:
	#   uint64_t x = p_load64(o + 9 * i);   [i=r14 o=r12]
	mov edx, 9                                   # 18386
	imul rdx, r14                                # 18391
	lea rdx, [r12 + rdx]                         # 18395
	#     load64: uint32_t load32_r = p_load32(s);
	#     load64: uint32_t load32_r_2 = p_load32(s + 4);
	#     load64: return load32_r + ((uint64_t)load32_r_2 << 32);
	mov rdx, qword ptr [rdx]                     # 18399
	#   a[4 * i] = (uint32_t)(x & 0x3ffff);   [i=r14 x=rdx a=r13]
	mov ecx, 4                                   # 18402
	imul rcx, r14                                # 18407
	{load} mov rsi, rdx                          # 18411
	and rsi, 262143                              # 18414
	mov dword ptr [r13 + 4*rcx], esi             # 18421 a
	#   a[4 * i + 1] = (uint32_t)((x >> 18) & 0x3ffff);   [i=r14 x=rdx a=r13]
	mov ecx, 4                                   # 18426
	imul rcx, r14                                # 18431
	{load} mov rsi, rdx                          # 18435
	shr rsi, 18                                  # 18438
	and rsi, 262143                              # 18442
	mov dword ptr [r13 + 4*rcx + 4], esi         # 18449 a+4
	#   a[4 * i + 2] = (uint32_t)((x >> 36) & 0x3ffff);   [i=r14 x=rdx a=r13]
	mov ecx, 4                                   # 18454
	imul rcx, r14                                # 18459
	shr rdx, 36                                  # 18463
	and rdx, 262143                              # 18467
	mov dword ptr [r13 + 4*rcx + 8], edx         # 18474 a+8
	#   uint32_t load32_r = p_load32(o + (9 * i + 5));   [i=r14 o=r12]
	mov edx, 9                                   # 18479
	imul rdx, r14                                # 18484
	lea rdx, [r12 + rdx + 5]                     # 18488
	#     load32: return s[0] + ((uint32_t)s[1] << 8) + ((uint32_t)s[2] << 16) + ((uint32_t)s[3] << 24);
	mov edx, dword ptr [rdx]                     # 18493
	#   a[4 * i + 3] = load32_r >> 14;   [i=r14 load32_r=rdx a=r13]
	mov ecx, 4                                   # 18495
	imul rcx, r14                                # 18500
	shr edx, 14                                  # 18504
	mov dword ptr [r13 + 4*rcx + 12], edx        # 18507 a+12
	# }   [i=r14 i_end=rax]
	add r14, 1                                   # 18512
	{load} cmp r14, rax                          # 18516
	jb .L18386                                   # 18519
.L18525:
	{load} xor eax, eax                          # 18525
	ret                                          # 18527
	.fill 16, 1, 204

# unpack13(uint32_t *restrict a, uint64_t a_len, const uint8_t *o, uint64_t o_len)
# frame of 48 bytes at r15: arguments and saved values from 0
m_unpack13:
	# for (uint64_t i = 0, i_end = a_len >> 3; i < i_end; i++) {
	movq xmm15, qword ptr [r15 + 16]             # 18544 a_len
	movq rax, xmm15                              # 18550
	shr rax, 3                                   # 18555
	cmp rax, 0                                   # 18559
	jbe .L18847                                  # 18563
	{load} xor r14d, r14d                        # 18569
	movq xmm15, qword ptr [r15 + 8]              # 18572 a
	movq r13, xmm15                              # 18578
	movq xmm15, qword ptr [r15 + 24]             # 18583 o
	movq r12, xmm15                              # 18589
.L18594:
	#   uint64_t x = p_load64(o + 13 * i);   [i=r14 o=r12]
	mov edx, 13                                  # 18594
	imul rdx, r14                                # 18599
	lea rdx, [r12 + rdx]                         # 18603
	#     load64: uint32_t load32_r = p_load32(s);
	#     load64: uint32_t load32_r_2 = p_load32(s + 4);
	#     load64: return load32_r + ((uint64_t)load32_r_2 << 32);
	mov rdx, qword ptr [rdx]                     # 18607
	#   uint64_t y = p_load64(o + (13 * i + 5));   [i=r14 o=r12]
	mov ecx, 13                                  # 18610
	imul rcx, r14                                # 18615
	lea rcx, [r12 + rcx + 5]                     # 18619
	#     load64: uint32_t load32_r = p_load32(s);
	#     load64: uint32_t load32_r_2 = p_load32(s + 4);
	#     load64: return load32_r + ((uint64_t)load32_r_2 << 32);
	mov rcx, qword ptr [rcx]                     # 18624
	#   a[8 * i] = (uint32_t)(x & 0x1fff);   [i=r14 x=rdx a=r13]
	mov esi, 8                                   # 18627
	imul rsi, r14                                # 18632
	{load} mov rdi, rdx                          # 18636
	and rdi, 8191                                # 18639
	mov dword ptr [r13 + 4*rsi], edi             # 18646 a
	#   a[8 * i + 1] = (uint32_t)((x >> 13) & 0x1fff);   [i=r14 x=rdx a=r13]
	mov esi, 8                                   # 18651
	imul rsi, r14                                # 18656
	{load} mov rdi, rdx                          # 18660
	shr rdi, 13                                  # 18663
	and rdi, 8191                                # 18667
	mov dword ptr [r13 + 4*rsi + 4], edi         # 18674 a+4
	#   a[8 * i + 2] = (uint32_t)((x >> 26) & 0x1fff);   [i=r14 x=rdx a=r13]
	mov esi, 8                                   # 18679
	imul rsi, r14                                # 18684
	{load} mov rdi, rdx                          # 18688
	shr rdi, 26                                  # 18691
	and rdi, 8191                                # 18695
	mov dword ptr [r13 + 4*rsi + 8], edi         # 18702 a+8
	#   a[8 * i + 3] = (uint32_t)((x >> 39) & 0x1fff);   [i=r14 x=rdx a=r13]
	mov esi, 8                                   # 18707
	imul rsi, r14                                # 18712
	shr rdx, 39                                  # 18716
	and rdx, 8191                                # 18720
	mov dword ptr [r13 + 4*rsi + 12], edx        # 18727 a+12
	#   a[8 * i + 4] = (uint32_t)((y >> 12) & 0x1fff);   [i=r14 y=rcx a=r13]
	mov edx, 8                                   # 18732
	imul rdx, r14                                # 18737
	{load} mov rsi, rcx                          # 18741
	shr rsi, 12                                  # 18744
	and rsi, 8191                                # 18748
	mov dword ptr [r13 + 4*rdx + 16], esi        # 18755 a+16
	#   a[8 * i + 5] = (uint32_t)((y >> 25) & 0x1fff);   [i=r14 y=rcx a=r13]
	mov edx, 8                                   # 18760
	imul rdx, r14                                # 18765
	{load} mov rsi, rcx                          # 18769
	shr rsi, 25                                  # 18772
	and rsi, 8191                                # 18776
	mov dword ptr [r13 + 4*rdx + 20], esi        # 18783 a+20
	#   a[8 * i + 6] = (uint32_t)((y >> 38) & 0x1fff);   [i=r14 y=rcx a=r13]
	mov edx, 8                                   # 18788
	imul rdx, r14                                # 18793
	{load} mov rsi, rcx                          # 18797
	shr rsi, 38                                  # 18800
	and rsi, 8191                                # 18804
	mov dword ptr [r13 + 4*rdx + 24], esi        # 18811 a+24
	#   a[8 * i + 7] = (uint32_t)(y >> 51);   [i=r14 y=rcx a=r13]
	mov edx, 8                                   # 18816
	imul rdx, r14                                # 18821
	shr rcx, 51                                  # 18825
	mov dword ptr [r13 + 4*rdx + 28], ecx        # 18829 a+28
	# }   [i=r14 i_end=rax]
	add r14, 1                                   # 18834
	{load} cmp r14, rax                          # 18838
	jb .L18594                                   # 18841
.L18847:
	{load} xor eax, eax                          # 18847
	ret                                          # 18849
	.fill 30, 1, 204

# secrets(uint32_t s[restrict 1024], const uint8_t x[768])
# frame of 4128 bytes at r15: arguments and saved values from 0, t from 32
m_secrets:
	pxor xmm0, xmm0                              # 18880
	lea rax, [r15 + 32]                          # 18884 &t
	lea rdx, [r15 + 4128]                        # 18888 &next frame
.L18895:
	movdqu xmmword ptr [rax], xmm0               # 18895 zeros
	lea rax, [rax + 16]                          # 18899
	{load} cmp rax, rdx                          # 18903
	jb .L18895                                   # 18906
	# p_unpack3(t, 1024, x, 384);
	movq xmm15, qword ptr [r15]                  # 18908 io
	movq rax, xmm15                              # 18913
	mov qword ptr [r15 + 4128], rax              # 18918 argument io
	lea rcx, [r15 + 32]                          # 18925 &t
	mov qword ptr [r15 + 4136], rcx              # 18929 argument a
	mov esi, 1024                                # 18936
	mov qword ptr [r15 + 4144], rsi              # 18941 argument a_len
	movq xmm15, qword ptr [r15 + 16]             # 18948 x
	movq rdi, xmm15                              # 18954
	mov qword ptr [r15 + 4152], rdi              # 18959 argument o
	mov r8d, 384                                 # 18966
	mov qword ptr [r15 + 4160], r8               # 18972 argument o_len
	lea r15, [r15 + 4128]                        # 18979
	call m_unpack3                               # 18986
	lea r15, [r15 - 4128]                        # 18991
	# p_unpack3(s, 1024, x + 384, 384);
	movq xmm15, qword ptr [r15 + 16]             # 18998 x
	movq rax, xmm15                              # 19004
	lea rax, [rax + 384]                         # 19009
	mov qword ptr [r15 + 4152], rax              # 19016 argument o
	movq xmm15, qword ptr [r15]                  # 19023 io
	movq rax, xmm15                              # 19028
	mov qword ptr [r15 + 4128], rax              # 19033 argument io
	movq xmm15, qword ptr [r15 + 8]              # 19040 s
	movq rdx, xmm15                              # 19046
	mov qword ptr [r15 + 4136], rdx              # 19051 argument a
	mov ecx, 1024                                # 19058
	mov qword ptr [r15 + 4144], rcx              # 19063 argument a_len
	mov esi, 384                                 # 19070
	mov qword ptr [r15 + 4160], rsi              # 19075 argument o_len
	lea r15, [r15 + 4128]                        # 19082
	call m_unpack3                               # 19089
	lea r15, [r15 - 4128]                        # 19094
	# p_joint(s, t);
	movq xmm15, qword ptr [r15]                  # 19101 io
	movq rax, xmm15                              # 19106
	mov qword ptr [r15 + 4128], rax              # 19111 argument io
	movq xmm15, qword ptr [r15 + 8]              # 19118 s
	movq rdx, xmm15                              # 19124
	mov qword ptr [r15 + 4136], rdx              # 19129 argument a
	lea rcx, [r15 + 32]                          # 19136 &t
	mov qword ptr [r15 + 4144], rcx              # 19140 argument b
	lea r15, [r15 + 4128]                        # 19147
	call m_joint                                 # 19154
	lea r15, [r15 - 4128]                        # 19159
	# p_lower(s, 1024);
	movq xmm15, qword ptr [r15]                  # 19166 io
	movq rax, xmm15                              # 19171
	mov qword ptr [r15 + 4128], rax              # 19176 argument io
	movq xmm15, qword ptr [r15 + 8]              # 19183 s
	movq rdx, xmm15                              # 19189
	mov qword ptr [r15 + 4136], rdx              # 19194 argument a
	mov ecx, 1024                                # 19201
	mov qword ptr [r15 + 4144], rcx              # 19206 argument a_len
	lea r15, [r15 + 4128]                        # 19213
	call m_lower                                 # 19220
	lea r15, [r15 - 4128]                        # 19225
	# p_fntts(s, 1024);
	movq xmm15, qword ptr [r15]                  # 19232 io
	movq rax, xmm15                              # 19237
	mov qword ptr [r15 + 4128], rax              # 19242 argument io
	movq xmm15, qword ptr [r15 + 8]              # 19249 s
	movq rax, xmm15                              # 19255
	mov qword ptr [r15 + 4136], rax              # 19260 argument a
	mov eax, 1024                                # 19267
	mov qword ptr [r15 + 4144], rax              # 19272 argument a_len
	lea r15, [r15 + 4128]                        # 19279
	call m_fntts                                 # 19286
	lea r15, [r15 - 4128]                        # 19291
	{load} xor eax, eax                          # 19298
	ret                                          # 19300
	.fill 27, 1, 204

# fntts(uint32_t *restrict a, uint64_t a_len)
# frame of 32 bytes at r15: arguments and saved values from 0
m_fntts:
	# for (uint64_t i = 0, i_end = a_len >> 8; i < i_end; i++) {
	movq xmm15, qword ptr [r15 + 16]             # 19328 a_len
	movq rax, xmm15                              # 19334
	shr rax, 8                                   # 19339
	cmp rax, 0                                   # 19343
	jbe .L19467                                  # 19347
	mov qword ptr [r15 + 16], rax                # 19349 i_end
	{load} xor r14d, r14d                        # 19353
	movq xmm15, qword ptr [r15]                  # 19356 io
	movq r13, xmm15                              # 19361
	movq xmm15, qword ptr [r15 + 8]              # 19366 a
	movq r12, xmm15                              # 19372
.L19377:
	#   p_fntt(a + 256 * i);   [i=r14 a=r12 io=r13]
	mov eax, 256                                 # 19377
	imul rax, r14                                # 19382
	lea rax, [r12 + 4*rax]                       # 19386
	mov qword ptr [r15 + 24], r14                # 19390 i
	mov qword ptr [r15 + 32], r13                # 19394 argument io
	mov qword ptr [r15 + 40], rax                # 19398 argument a
	lea r15, [r15 + 32]                          # 19402
	call m_fntt                                  # 19406
	lea r15, [r15 - 32]                          # 19411
	# }
	movq xmm15, qword ptr [r15 + 24]             # 19415 i
	movq r14, xmm15                              # 19421
	add r14, 1                                   # 19426
	movq xmm15, qword ptr [r15]                  # 19430 io
	movq r13, xmm15                              # 19435
	movq xmm15, qword ptr [r15 + 8]              # 19440 a
	movq r12, xmm15                              # 19446
	movq xmm15, qword ptr [r15 + 16]             # 19451 i_end
	movq rax, xmm15                              # 19457
	{load} cmp r14, rax                          # 19462
	jb .L19377                                   # 19465
.L19467:
	{load} xor eax, eax                          # 19467
	ret                                          # 19469
	.fill 18, 1, 204

# fntt(uint32_t a[restrict 256])
# frame of 16 bytes at r15: arguments and saved values from 0
m_fntt:
	# p_forth(a);
	movq xmm15, qword ptr [r15]                  # 19488 io
	movq rax, xmm15                              # 19493
	mov qword ptr [r15 + 16], rax                # 19498 argument io
	movq xmm15, qword ptr [r15 + 8]              # 19502 a
	movq rdx, xmm15                              # 19508
	mov qword ptr [r15 + 24], rdx                # 19513 argument a
	lea r15, [r15 + 16]                          # 19517
	call m_forth                                 # 19521
	lea r15, [r15 - 16]                          # 19526
	# p_fold(a, 256);
	movq xmm15, qword ptr [r15]                  # 19530 io
	movq rax, xmm15                              # 19535
	mov qword ptr [r15 + 16], rax                # 19540 argument io
	movq xmm15, qword ptr [r15 + 8]              # 19544 a
	movq rdx, xmm15                              # 19550
	mov qword ptr [r15 + 24], rdx                # 19555 argument a
	mov ecx, 256                                 # 19559
	mov qword ptr [r15 + 32], rcx                # 19564 argument a_len
	lea r15, [r15 + 16]                          # 19568
	call m_fold                                  # 19572
	lea r15, [r15 - 16]                          # 19577
	# p_lower(a, 256);
	movq xmm15, qword ptr [r15]                  # 19581 io
	movq rax, xmm15                              # 19586
	mov qword ptr [r15 + 16], rax                # 19591 argument io
	movq xmm15, qword ptr [r15 + 8]              # 19595 a
	movq rax, xmm15                              # 19601
	mov qword ptr [r15 + 24], rax                # 19606 argument a
	mov eax, 256                                 # 19610
	mov qword ptr [r15 + 32], rax                # 19615 argument a_len
	lea r15, [r15 + 16]                          # 19619
	call m_lower                                 # 19623
	lea r15, [r15 - 16]                          # 19628
	{load} xor eax, eax                          # 19632
	ret                                          # 19634
	.fill 29, 1, 204

# joint(uint32_t a[restrict 1024], const uint32_t b[1024])
# frame of 32 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_joint:
	# for (uint64_t i = 0; i < 1024; i++) {
	#   a[i] = 8384515 - b[i] - (a[i] << 11);
	# }
	mov eax, 8384515                             # 19664
	movq xmm0, rax                               # 19669
	pshufd xmm0, xmm0, 0                         # 19674
	{load} xor r14d, r14d                        # 19679
	movq xmm15, qword ptr [r15 + 8]              # 19682 a
	movq r13, xmm15                              # 19688
	movq xmm15, qword ptr [r15 + 16]             # 19693 b
	movq r12, xmm15                              # 19699
.L19704:
	movdqu xmm1, xmmword ptr [r12 + 4*r14]       # 19704 b
	movdqa xmm2, xmm0                            # 19710
	psubd xmm2, xmm1                             # 19714
	movdqu xmm1, xmmword ptr [r13 + 4*r14]       # 19718 a
	pslld xmm1, 11                               # 19725
	psubd xmm2, xmm1                             # 19730
	movdqu xmmword ptr [r13 + 4*r14], xmm2       # 19734 a
	add r14, 4                                   # 19741
	cmp r14, 1024                                # 19745
	jb .L19704                                   # 19752
	{load} xor eax, eax                          # 19754
	ret                                          # 19756
	.fill 19, 1, 204

# unpack3(uint32_t *restrict a, uint64_t a_len, const uint8_t *o, uint64_t o_len)
# frame of 48 bytes at r15: arguments and saved values from 0
m_unpack3:
	# p_unpack(3, a, a_len, o, o_len);
	movq xmm15, qword ptr [r15]                  # 19776 io
	movq rax, xmm15                              # 19781
	mov qword ptr [r15 + 48], rax                # 19786 argument io
	mov eax, 3                                   # 19790
	mov qword ptr [r15 + 56], rax                # 19795 argument c
	movq xmm15, qword ptr [r15 + 8]              # 19799 a
	movq rdx, xmm15                              # 19805
	mov qword ptr [r15 + 64], rdx                # 19810 argument a
	movq xmm15, qword ptr [r15 + 16]             # 19814 a_len
	movq rdx, xmm15                              # 19820
	mov qword ptr [r15 + 72], rdx                # 19825 argument a_len
	movq xmm15, qword ptr [r15 + 24]             # 19829 o
	movq rdx, xmm15                              # 19835
	mov qword ptr [r15 + 80], rdx                # 19840 argument o
	movq xmm15, qword ptr [r15 + 32]             # 19844 o_len
	movq rdx, xmm15                              # 19850
	mov qword ptr [r15 + 88], rdx                # 19855 argument o_len
	lea r15, [r15 + 48]                          # 19859
	call m_unpack                                # 19863
	lea r15, [r15 - 48]                          # 19868
	{load} xor eax, eax                          # 19872
	ret                                          # 19874
	.fill 29, 1, 204

# unpack(uint64_t c, uint32_t *restrict a, uint64_t a_len, const uint8_t *o, uint64_t o_len)
# frame of 48 bytes at r15: arguments and saved values from 0
m_unpack:
	# uint64_t acc = 0;
	# for (uint64_t i = 0; i < a_len; i++) {
	movq xmm15, qword ptr [r15 + 24]             # 19904 a_len
	movq rax, xmm15                              # 19910
	cmp rax, 0                                   # 19915
	jbe .L20082                                  # 19919
	{load} xor r14d, r14d                        # 19925
	{load} xor r13d, r13d                        # 19928
	movq xmm15, qword ptr [r15 + 8]              # 19931 c
	movq r12, xmm15                              # 19937
	movq xmm15, qword ptr [r15 + 16]             # 19942 a
	movq rbx, xmm15                              # 19948
	movq xmm15, qword ptr [r15 + 32]             # 19953 o
	movq r11, xmm15                              # 19959
.L19964:
	#   for (uint64_t p = (i * c + 7) >> 3, p_end = ((i + 1) * c + 7) >> 3; p < p_end; p++) {   [i=r13 c=r12]
	{load} mov rdx, r13                          # 19964
	imul rdx, r12                                # 19967
	add rdx, 7                                   # 19971
	shr rdx, 3                                   # 19975
	lea rcx, [r13 + 1]                           # 19979
	imul rcx, r12                                # 19983
	add rcx, 7                                   # 19987
	shr rcx, 3                                   # 19991
	{load} cmp rdx, rcx                          # 19995
	jae .L20048                                  # 19998
.L20000:
	#     acc += (uint64_t)o[p] << (8 * p - i * c);   [o=r11 p=rdx i=r13 c=r12 acc=r14]
	movzx esi, byte ptr [r11 + rdx]              # 20000 o
	mov edi, 8                                   # 20005
	imul rdi, rdx                                # 20010
	{load} mov r8, r13                           # 20014
	imul r8, r12                                 # 20017
	{load} sub rdi, r8                           # 20021
	{load} mov r8, rcx                           # 20024
	{load} mov rcx, rdi                          # 20027
	shl rsi, cl                                  # 20030
	{load} add r14, rsi                          # 20033
	#   }   [p=rdx p_end=r8]
	add rdx, 1                                   # 20036
	{load} mov rcx, r8                           # 20040
	{load} cmp rdx, rcx                          # 20043
	jb .L20000                                   # 20046
.L20048:
	#   a[i] = (uint32_t)(acc & (((uint64_t)1 << c) - 1));   [c=r12 acc=r14 a=rbx i=r13]
	{load} mov rcx, r12                          # 20048
	mov edx, 1                                   # 20051
	shl rdx, cl                                  # 20056
	sub rdx, 1                                   # 20059
	{load} and rdx, r14                          # 20063
	mov dword ptr [rbx + 4*r13], edx             # 20066 a
	#   acc = acc >> c;   [acc=r14 c=rcx]
	shr r14, cl                                  # 20070
	# }   [i=r13]
	add r13, 1                                   # 20073
	{load} cmp r13, rax                          # 20077
	jb .L19964                                   # 20080
.L20082:
	{load} xor eax, eax                          # 20082
	ret                                          # 20084
	.fill 27, 1, 204

# bcopy(uint8_t *restrict a, uint64_t a_len, const uint8_t *b, uint64_t b_len)
# frame of 48 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_bcopy:
	# for (uint64_t i = 0; i < a_len; i++) {
	#   a[i] = b[i];
	# }
	movq xmm15, qword ptr [r15 + 16]             # 20112 a_len
	movq rax, xmm15                              # 20118
	and rax, 15                                  # 20123
	movq xmm15, qword ptr [r15 + 16]             # 20127 a_len
	movq rdx, xmm15                              # 20133
	{load} sub rdx, rax                          # 20138
	cmp rdx, 0                                   # 20141
	jbe .L20194                                  # 20145
	{load} xor r14d, r14d                        # 20147
	movq xmm15, qword ptr [r15 + 8]              # 20150 a
	movq r13, xmm15                              # 20156
	movq xmm15, qword ptr [r15 + 24]             # 20161 b
	movq r12, xmm15                              # 20167
.L20172:
	movdqu xmm0, xmmword ptr [r12 + r14]         # 20172 b
	movdqu xmmword ptr [r13 + r14], xmm0         # 20178 a
	add r14, 16                                  # 20185
	{load} cmp r14, rdx                          # 20189
	jb .L20172                                   # 20192
.L20194:
	movq xmm15, qword ptr [r15 + 16]             # 20194 a_len
	movq rax, xmm15                              # 20200
	{load} cmp rdx, rax                          # 20205
	jae .L20251                                  # 20208
	movq xmm15, qword ptr [r15 + 8]              # 20210 a
	movq r14, xmm15                              # 20216
	movq xmm15, qword ptr [r15 + 24]             # 20221 b
	movq r13, xmm15                              # 20227
.L20232:
	movzx ecx, byte ptr [r13 + rdx]              # 20232 b
	mov byte ptr [r14 + rdx], cl                 # 20238 a
	add rdx, 1                                   # 20242
	{load} cmp rdx, rax                          # 20246
	jb .L20232                                   # 20249
.L20251:
	{load} xor eax, eax                          # 20251
	ret                                          # 20253
	.fill 18, 1, 204

# split(uint32_t u[restrict 1024], uint32_t t[restrict 1024])
# frame of 32 bytes at r15: arguments and saved values from 0
m_split:
	# for (uint64_t n = 0; n < 1024; n++) {
	{load} xor r14d, r14d                        # 20272
	movq xmm15, qword ptr [r15 + 8]              # 20275 u
	movq r13, xmm15                              # 20281
	movq xmm15, qword ptr [r15 + 16]             # 20286 t
	movq r12, xmm15                              # 20292
.L20297:
	#   uint32_t a = (t[n] + 0xfff) >> 13;   [t=r12 n=r14]
	mov eax, dword ptr [r12 + 4*r14]             # 20297 t
	{load} add eax, 4095                         # 20301
	shr eax, 13                                  # 20307
	#   u[n] = a;   [u=r13 n=r14 a=rax]
	mov dword ptr [r13 + 4*r14], eax             # 20310 u
	#   t[n] = 4096 + (a << 13) - t[n];   [a=rax t=r12 n=r14]
	shl eax, 13                                  # 20315
	{load} add eax, 4096                         # 20318
	mov edx, dword ptr [r12 + 4*r14]             # 20324 t
	{load} sub eax, edx                          # 20328
	mov dword ptr [r12 + 4*r14], eax             # 20330 t
	# }   [n=r14]
	add r14, 1                                   # 20334
	cmp r14, 1024                                # 20338
	jb .L20297                                   # 20345
	{load} xor eax, eax                          # 20347
	ret                                          # 20349
	.fill 18, 1, 204

# fabar(uint32_t w[restrict 1024], const uint32_t A[4096], const uint32_t y[2048])
# frame of 32 bytes at r15: arguments and saved values from 0
m_fabar:
	# p_famul(w, A, y);
	movq xmm15, qword ptr [r15]                  # 20368 io
	movq rax, xmm15                              # 20373
	mov qword ptr [r15 + 32], rax                # 20378 argument io
	movq xmm15, qword ptr [r15 + 8]              # 20382 w
	movq rdx, xmm15                              # 20388
	mov qword ptr [r15 + 40], rdx                # 20393 argument w
	movq xmm15, qword ptr [r15 + 16]             # 20397 A
	movq rcx, xmm15                              # 20403
	mov qword ptr [r15 + 48], rcx                # 20408 argument A
	movq xmm15, qword ptr [r15 + 24]             # 20412 y
	movq rcx, xmm15                              # 20418
	mov qword ptr [r15 + 56], rcx                # 20423 argument y
	lea r15, [r15 + 32]                          # 20427
	call m_famul                                 # 20431
	lea r15, [r15 - 32]                          # 20436
	# p_fadd(w, 1024, y + 1024, 1024);
	movq xmm15, qword ptr [r15 + 24]             # 20440 y
	movq rax, xmm15                              # 20446
	lea rax, [rax + 4096]                        # 20451
	mov qword ptr [r15 + 56], rax                # 20458 argument b
	movq xmm15, qword ptr [r15]                  # 20462 io
	movq rax, xmm15                              # 20467
	mov qword ptr [r15 + 32], rax                # 20472 argument io
	movq xmm15, qword ptr [r15 + 8]              # 20476 w
	movq rax, xmm15                              # 20482
	mov qword ptr [r15 + 40], rax                # 20487 argument a
	mov eax, 1024                                # 20491
	mov qword ptr [r15 + 48], rax                # 20496 argument a_len
	mov qword ptr [r15 + 64], rax                # 20500 argument b_len
	lea r15, [r15 + 32]                          # 20504
	call m_fadd                                  # 20508
	lea r15, [r15 - 32]                          # 20513
	{load} xor eax, eax                          # 20517
	ret                                          # 20519
	.fill 24, 1, 204

# fadd(uint32_t *restrict a, uint64_t a_len, const uint32_t *b, uint64_t b_len)
# frame of 48 bytes at r15: arguments and saved values from 0
m_fadd:
	# p_plus(a, a_len, b, b_len);
	movq xmm15, qword ptr [r15]                  # 20544 io
	movq rax, xmm15                              # 20549
	mov qword ptr [r15 + 48], rax                # 20554 argument io
	movq xmm15, qword ptr [r15 + 8]              # 20558 a
	movq rdx, xmm15                              # 20564
	mov qword ptr [r15 + 56], rdx                # 20569 argument a
	movq xmm15, qword ptr [r15 + 16]             # 20573 a_len
	movq rcx, xmm15                              # 20579
	mov qword ptr [r15 + 64], rcx                # 20584 argument a_len
	movq xmm15, qword ptr [r15 + 24]             # 20588 b
	movq rsi, xmm15                              # 20594
	mov qword ptr [r15 + 72], rsi                # 20599 argument b
	movq xmm15, qword ptr [r15 + 32]             # 20603 b_len
	movq rsi, xmm15                              # 20609
	mov qword ptr [r15 + 80], rsi                # 20614 argument b_len
	lea r15, [r15 + 48]                          # 20618
	call m_plus                                  # 20622
	lea r15, [r15 - 48]                          # 20627
	# p_lower(a, a_len);
	movq xmm15, qword ptr [r15]                  # 20631 io
	movq rax, xmm15                              # 20636
	mov qword ptr [r15 + 48], rax                # 20641 argument io
	movq xmm15, qword ptr [r15 + 8]              # 20645 a
	movq rax, xmm15                              # 20651
	mov qword ptr [r15 + 56], rax                # 20656 argument a
	movq xmm15, qword ptr [r15 + 16]             # 20660 a_len
	movq rax, xmm15                              # 20666
	mov qword ptr [r15 + 64], rax                # 20671 argument a_len
	lea r15, [r15 + 48]                          # 20675
	call m_lower                                 # 20679
	lea r15, [r15 - 48]                          # 20684
	{load} xor eax, eax                          # 20688
	ret                                          # 20690
	.fill 29, 1, 204

# plus(uint32_t *restrict a, uint64_t a_len, const uint32_t *b, uint64_t b_len)
# frame of 48 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_plus:
	# for (uint64_t i = 0; i < a_len; i++) {
	#   a[i] += b[i];
	# }
	movq xmm15, qword ptr [r15 + 16]             # 20720 a_len
	movq rax, xmm15                              # 20726
	and rax, 3                                   # 20731
	movq xmm15, qword ptr [r15 + 16]             # 20735 a_len
	movq rdx, xmm15                              # 20741
	{load} sub rdx, rax                          # 20746
	cmp rdx, 0                                   # 20749
	jbe .L20813                                  # 20753
	{load} xor r14d, r14d                        # 20755
	movq xmm15, qword ptr [r15 + 8]              # 20758 a
	movq r13, xmm15                              # 20764
	movq xmm15, qword ptr [r15 + 24]             # 20769 b
	movq r12, xmm15                              # 20775
.L20780:
	movdqu xmm0, xmmword ptr [r13 + 4*r14]       # 20780 a
	movdqu xmm1, xmmword ptr [r12 + 4*r14]       # 20787 b
	paddd xmm0, xmm1                             # 20793
	movdqu xmmword ptr [r13 + 4*r14], xmm0       # 20797 a
	add r14, 4                                   # 20804
	{load} cmp r14, rdx                          # 20808
	jb .L20780                                   # 20811
.L20813:
	movq xmm15, qword ptr [r15 + 16]             # 20813 a_len
	movq rax, xmm15                              # 20819
	{load} cmp rdx, rax                          # 20824
	jae .L20875                                  # 20827
	movq xmm15, qword ptr [r15 + 8]              # 20829 a
	movq r14, xmm15                              # 20835
	movq xmm15, qword ptr [r15 + 24]             # 20840 b
	movq r13, xmm15                              # 20846
.L20851:
	mov ecx, dword ptr [r14 + 4*rdx]             # 20851 a
	mov esi, dword ptr [r13 + 4*rdx]             # 20855 b
	{load} add ecx, esi                          # 20860
	mov dword ptr [r14 + 4*rdx], ecx             # 20862 a
	add rdx, 1                                   # 20866
	{load} cmp rdx, rax                          # 20870
	jb .L20851                                   # 20873
.L20875:
	{load} xor eax, eax                          # 20875
	ret                                          # 20877
	.fill 18, 1, 204

# famul(uint32_t w[restrict 1024], const uint32_t A[4096], const uint32_t y[1024])
# frame of 4128 bytes at r15: arguments and saved values from 0, t from 32
m_famul:
	pxor xmm0, xmm0                              # 20896
	lea rax, [r15 + 32]                          # 20900 &t
	lea rdx, [r15 + 4128]                        # 20904 &next frame
.L20911:
	movdqu xmmword ptr [rax], xmm0               # 20911 zeros
	lea rax, [rax + 16]                          # 20915
	{load} cmp rax, rdx                          # 20919
	jb .L20911                                   # 20922
	# p_vcopy(t, 1024, y, 1024);
	movq xmm15, qword ptr [r15]                  # 20924 io
	movq rax, xmm15                              # 20929
	mov qword ptr [r15 + 4128], rax              # 20934 argument io
	lea rcx, [r15 + 32]                          # 20941 &t
	mov qword ptr [r15 + 4136], rcx              # 20945 argument a
	mov esi, 1024                                # 20952
	mov qword ptr [r15 + 4144], rsi              # 20957 argument a_len
	movq xmm15, qword ptr [r15 + 24]             # 20964 y
	movq rdi, xmm15                              # 20970
	mov qword ptr [r15 + 4152], rdi              # 20975 argument b
	mov qword ptr [r15 + 4160], rsi              # 20982 argument b_len
	lea r15, [r15 + 4128]                        # 20989
	call m_vcopy                                 # 20996
	lea r15, [r15 - 4128]                        # 21001
	# for (uint64_t i = 0; i < 4; i++) {
	{load} xor r14d, r14d                        # 21008
	movq xmm15, qword ptr [r15]                  # 21011 io
	movq r13, xmm15                              # 21016
.L21021:
	#   p_forth(t + 256 * i);   [i=r14 io=r13]
	mov eax, 256                                 # 21021
	imul rax, r14                                # 21026
	lea rax, [r15 + 4*rax + 32]                  # 21030 &t
	mov qword ptr [r15 + 24], r14                # 21035 i
	mov qword ptr [r15 + 4128], r13              # 21039 argument io
	mov qword ptr [r15 + 4136], rax              # 21046 argument a
	lea r15, [r15 + 4128]                        # 21053
	call m_forth                                 # 21060
	lea r15, [r15 - 4128]                        # 21065
	# }
	movq xmm15, qword ptr [r15 + 24]             # 21072 i
	movq r14, xmm15                              # 21078
	add r14, 1                                   # 21083
	movq xmm15, qword ptr [r15]                  # 21087 io
	movq r13, xmm15                              # 21092
	cmp r14, 4                                   # 21097
	jb .L21021                                   # 21101
	# for (uint64_t r = 0; r < 4; r++) {
	{load} xor r14d, r14d                        # 21103
	movq xmm15, qword ptr [r15 + 8]              # 21106 w
	movq r12, xmm15                              # 21112
	movq xmm15, qword ptr [r15 + 16]             # 21117 A
	movq rbx, xmm15                              # 21123
.L21128:
	#   p_frow(w + 256 * r, A + 1024 * r, t);   [r=r14 w=r12 A=rbx io=r13]
	mov eax, 256                                 # 21128
	imul rax, r14                                # 21133
	lea rax, [r12 + 4*rax]                       # 21137
	mov edx, 1024                                # 21141
	imul rdx, r14                                # 21146
	lea rdx, [rbx + 4*rdx]                       # 21150
	mov qword ptr [r15 + 24], r14                # 21154 r
	mov qword ptr [r15 + 4128], r13              # 21158 argument io
	mov qword ptr [r15 + 4136], rax              # 21165 argument w
	mov qword ptr [r15 + 4144], rdx              # 21172 argument A
	lea rax, [r15 + 32]                          # 21179 &t
	mov qword ptr [r15 + 4152], rax              # 21183 argument y
	lea r15, [r15 + 4128]                        # 21190
	call m_frow                                  # 21197
	lea r15, [r15 - 4128]                        # 21202
	#   p_backward(w + 256 * r);
	mov eax, 256                                 # 21209
	movq xmm15, qword ptr [r15 + 24]             # 21214 r
	movq rdx, xmm15                              # 21220
	imul rax, rdx                                # 21225
	movq xmm15, qword ptr [r15 + 8]              # 21229 w
	movq rcx, xmm15                              # 21235
	lea rax, [rcx + 4*rax]                       # 21240
	mov qword ptr [r15 + 4136], rax              # 21244 argument a
	movq xmm15, qword ptr [r15]                  # 21251 io
	movq rax, xmm15                              # 21256
	mov qword ptr [r15 + 4128], rax              # 21261 argument io
	lea r15, [r15 + 4128]                        # 21268
	call m_backward                              # 21275
	lea r15, [r15 - 4128]                        # 21280
	# }
	movq xmm15, qword ptr [r15 + 24]             # 21287 r
	movq r14, xmm15                              # 21293
	add r14, 1                                   # 21298
	movq xmm15, qword ptr [r15]                  # 21302 io
	movq r13, xmm15                              # 21307
	movq xmm15, qword ptr [r15 + 8]              # 21312 w
	movq r12, xmm15                              # 21318
	movq xmm15, qword ptr [r15 + 16]             # 21323 A
	movq rbx, xmm15                              # 21329
	cmp r14, 4                                   # 21334
	jb .L21128                                   # 21338
	{load} xor eax, eax                          # 21344
	ret                                          # 21346
	.fill 29, 1, 204

# backward(uint32_t a[restrict 256])
# frame of 96 bytes at r15: arguments and saved values from 0
m_backward:
	# for (uint64_t l = 0; l < 3; l++) {
	{load} xor r14d, r14d                        # 21376
	movq xmm15, qword ptr [r15 + 8]              # 21379 a
	movq r13, xmm15                              # 21385
	lea r12, [rip + m_twiddles]                  # 21390
.L21397:
	#   uint64_t h = (uint64_t)1 << (2 * l);   [l=r14]
	mov eax, 2                                   # 21397
	imul rax, r14                                # 21402
	{load} mov rcx, rax                          # 21406
	mov qword ptr [r15 + 16], rax                # 21409
	mov eax, 1                                   # 21413
	shl rax, cl                                  # 21418
	#   uint64_t top = ((uint64_t)128 >> (2 * l)) - 1;   [l=r14]
	mov edx, 2                                   # 21421
	imul rdx, r14                                # 21426
	{load} mov rcx, rdx                          # 21430
	mov qword ptr [r15 + 16], rdx                # 21433
	mov edx, 128                                 # 21437
	shr rdx, cl                                  # 21442
	sub rdx, 1                                   # 21445
	#   for (uint64_t b = 0, b_end = (uint64_t)64 >> (2 * l); b < b_end; b++) {   [l=r14]
	mov ecx, 2                                   # 21449
	imul rcx, r14                                # 21454
	mov esi, 64                                  # 21458
	shr rsi, cl                                  # 21463
	cmp rsi, 0                                   # 21466
	jbe .L22005                                  # 21470
	mov qword ptr [r15 + 16], rdx                # 21476 top
	mov qword ptr [r15 + 24], r14                # 21480 l
	mov qword ptr [r15 + 32], rsi                # 21484 b_end
	mov qword ptr [r15 + 40], rax                # 21488 h
	{load} xor r12d, r12d                        # 21492
.L21495:
	#     uint32_t z = p_twiddles[top - b];   [b=r12]
	movq xmm15, qword ptr [r15 + 16]             # 21495 top
	movq rdx, xmm15                              # 21501
	{load} sub rdx, r12                          # 21506
	lea rcx, [rip + m_twiddles]                  # 21509
	mov edx, dword ptr [rcx + 4*rdx]             # 21516 twiddles
	#     uint32_t y = p_twiddles[2 * (top - b) + 1];   [top=xmm15 b=r12]
	movq xmm15, qword ptr [r15 + 16]             # 21519 top
	movq rsi, xmm15                              # 21525
	{load} sub rsi, r12                          # 21530
	mov edi, 2                                   # 21533
	imul rdi, rsi                                # 21538
	mov esi, dword ptr [rcx + 4*rdi + 4]         # 21542 twiddles+4
	#     uint32_t x = p_twiddles[2 * (top - b)];   [top=xmm15 b=r12]
	movq xmm15, qword ptr [r15 + 16]             # 21546 top
	movq rdi, xmm15                              # 21552
	{load} sub rdi, r12                          # 21557
	mov r8d, 2                                   # 21560
	imul r8, rdi                                 # 21566
	mov edi, dword ptr [rcx + 4*r8]              # 21570 twiddles
	#     uint64_t s = 4 * h * b;   [h=rax b=r12]
	mov r8d, 4                                   # 21574
	imul r8, rax                                 # 21580
	imul r8, r12                                 # 21584
	#     for (uint64_t j = s, j_end = s + h; j < j_end; j++) {   [s=r8 h=rax]
	lea r9, [r8 + rax]                           # 21588
	{load} cmp r8, r9                            # 21592
	jae .L21970                                  # 21595
	mov qword ptr [r15 + 48], rdx                # 21601 z
	mov qword ptr [r15 + 56], rsi                # 21605 y
	mov qword ptr [r15 + 64], rdi                # 21609 x
	mov qword ptr [r15 + 72], r12                # 21613 b
	mov qword ptr [r15 + 80], r9                 # 21617 j_end
.L21621:
	#       uint32_t r = a[j];   [a=r13 j=r8]
	mov edx, dword ptr [r13 + 4*r8]              # 21621 a
	#       uint32_t t = a[j + h];   [j=r8 h=rax a=r13]
	lea rcx, [r8 + rax]                          # 21626
	mov ecx, dword ptr [r13 + 4*rcx]             # 21630 a
	#       uint32_t u = a[j + 2 * h];   [h=rax j=r8 a=r13]
	mov esi, 2                                   # 21635
	imul rsi, rax                                # 21640
	{load} add rsi, r8                           # 21644
	mov esi, dword ptr [r13 + 4*rsi]             # 21647 a
	#       uint32_t v = a[j + 3 * h];   [h=rax j=r8 a=r13]
	mov edi, 3                                   # 21652
	imul rdi, rax                                # 21657
	{load} add rdi, r8                           # 21661
	mov edi, dword ptr [r13 + 4*rdi]             # 21664 a
	#       uint32_t e = t + 0x3ff00080 - r;   [t=rcx r=rdx]
	{load} mov r9, rcx                           # 21669
	add r9d, 1072693376                          # 21672
	{load} sub r9d, edx                          # 21679
	#       e = p_mont((uint64_t)y * e);   [e=r9]
	movq xmm15, qword ptr [r15 + 56]             # 21682 y
	movq r10, xmm15                              # 21688
	imul r10, r9                                 # 21693
	#         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=r10]
	{load} mov r9d, r10d                         # 21697
	imul r9d, r9d, 4236238847                    # 21700
	#         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=r9 p=r10]
	imul r9, r9, 8380417                         # 21707
	{load} add r10, r9                           # 21714
	shr r10, 32                                  # 21717
	#       uint32_t f = v + 0x3ff00080 - u;   [v=rdi u=rsi]
	{load} mov r9, rdi                           # 21721
	add r9d, 1072693376                          # 21724
	{load} sub r9d, esi                          # 21731
	#       f = p_mont((uint64_t)x * f);   [f=r9]
	movq xmm15, qword ptr [r15 + 64]             # 21734 x
	movq r11, xmm15                              # 21740
	imul r11, r9                                 # 21745
	#         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=r11]
	{load} mov r9d, r11d                         # 21749
	imul r9d, r9d, 4236238847                    # 21752
	#         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=r9 p=r11]
	imul r9, r9, 8380417                         # 21759
	{load} add r11, r9                           # 21766
	shr r11, 32                                  # 21769
	#       a[j] = r + t + u + v;   [r=rdx t=rcx u=rsi v=rdi a=r13 j=r8]
	{load} mov r9, rdx                           # 21773
	{load} add r9d, ecx                          # 21776
	{load} add r9d, esi                          # 21779
	{load} add r9d, edi                          # 21782
	mov dword ptr [r13 + 4*r8], r9d              # 21785 a
	#       a[j + h] = e + f;   [j=r8 h=rax e=r10 f=r11 a=r13]
	lea r9, [r8 + rax]                           # 21790
	{load} mov rbx, r10                          # 21794
	{load} add ebx, r11d                         # 21797
	mov dword ptr [r13 + 4*r9], ebx              # 21800 a
	#       u = u + v + 0x7fe00100 - r - t;   [u=rsi v=rdi r=rdx t=rcx]
	{load} add esi, edi                          # 21805
	add esi, 2145386752                          # 21807
	{load} sub esi, edx                          # 21813
	{load} sub esi, ecx                          # 21815
	#       uint32_t mont_r = p_mont((uint64_t)z * u);   [u=rsi]
	movq xmm15, qword ptr [r15 + 48]             # 21817 z
	movq rdx, xmm15                              # 21823
	imul rdx, rsi                                # 21828
	#         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rdx]
	{load} mov ecx, edx                          # 21832
	imul ecx, ecx, 4236238847                    # 21834
	#         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rcx p=rdx]
	imul rcx, rcx, 8380417                       # 21840
	{load} add rdx, rcx                          # 21847
	shr rdx, 32                                  # 21850
	#       a[j + 2 * h] = mont_r;   [h=rax j=r8 a=r13 mont_r=rdx]
	mov ecx, 2                                   # 21854
	imul rcx, rax                                # 21859
	{load} add rcx, r8                           # 21863
	mov dword ptr [r13 + 4*rcx], edx             # 21866 a
	#       f = f + 16760834 - e;   [f=r11 e=r10]
	add r11d, 16760834                           # 21871
	{load} sub r11d, r10d                        # 21878
	#       uint32_t mont_r_2 = p_mont((uint64_t)z * f);   [z=xmm15 f=r11]
	movq xmm15, qword ptr [r15 + 48]             # 21881 z
	movq rdx, xmm15                              # 21887
	imul rdx, r11                                # 21892
	#         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rdx]
	{load} mov ecx, edx                          # 21896
	imul ecx, ecx, 4236238847                    # 21898
	#         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rcx p=rdx]
	imul rcx, rcx, 8380417                       # 21904
	{load} add rdx, rcx                          # 21911
	shr rdx, 32                                  # 21914
	#       a[j + 3 * h] = mont_r_2;   [h=rax j=r8 a=r13 mont_r_2=rdx]
	mov ecx, 3                                   # 21918
	imul rcx, rax                                # 21923
	{load} add rcx, r8                           # 21927
	mov dword ptr [r13 + 4*rcx], edx             # 21930 a
	#     }   [j=r8]
	add r8, 1                                    # 21935
	movq xmm15, qword ptr [r15 + 80]             # 21939 j_end
	movq rdx, xmm15                              # 21945
	{load} cmp r8, rdx                           # 21950
	jb .L21621                                   # 21953
	movq xmm15, qword ptr [r15 + 72]             # 21959 b
	movq r12, xmm15                              # 21965
.L21970:
	#   }   [b=r12]
	add r12, 1                                   # 21970
	movq xmm15, qword ptr [r15 + 32]             # 21974 b_end
	movq rdx, xmm15                              # 21980
	{load} cmp r12, rdx                          # 21985
	jb .L21495                                   # 21988
	movq xmm15, qword ptr [r15 + 24]             # 21994 l
	movq r14, xmm15                              # 22000
.L22005:
	# }   [l=r14]
	add r14, 1                                   # 22005
	lea r12, [rip + m_twiddles]                  # 22009
	cmp r14, 3                                   # 22016
	jb .L21397                                   # 22020
	# for (uint64_t j = 0; j < 64; j++) {
	{load} xor r14d, r14d                        # 22026
.L22029:
	#   uint32_t r_2 = a[j];   [a=r13 j=r14]
	mov eax, dword ptr [r13 + 4*r14]             # 22029 a
	#   uint32_t t_2 = a[j + 64];   [a=r13 j=r14]
	mov edx, dword ptr [r13 + 4*r14 + 256]       # 22034 a+256
	#   uint32_t u_2 = a[j + 128];   [a=r13 j=r14]
	mov ecx, dword ptr [r13 + 4*r14 + 512]       # 22042 a+512
	#   uint32_t v_2 = a[j + 192];   [a=r13 j=r14]
	mov esi, dword ptr [r13 + 4*r14 + 768]       # 22050 a+768
	#   uint32_t e_2 = t_2 + 0x3ff00080 - r_2;   [t_2=rdx r_2=rax]
	{load} mov rdi, rdx                          # 22058
	add edi, 1072693376                          # 22061
	{load} sub edi, eax                          # 22067
	#   e_2 = p_mont((uint64_t)5356017 * e_2);   [e_2=rdi]
	mov r8d, 5356017                             # 22069
	imul r8, rdi                                 # 22075
	#     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=r8]
	{load} mov edi, r8d                          # 22079
	imul edi, edi, 4236238847                    # 22082
	#     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rdi p=r8]
	imul rdi, rdi, 8380417                       # 22088
	{load} add r8, rdi                           # 22095
	shr r8, 32                                   # 22098
	#   uint32_t f_2 = v_2 + 0x3ff00080 - u_2;   [v_2=rsi u_2=rcx]
	{load} mov rdi, rsi                          # 22102
	add edi, 1072693376                          # 22105
	{load} sub edi, ecx                          # 22111
	#   f_2 = p_mont((uint64_t)1225192 * f_2);   [f_2=rdi]
	mov r9d, 1225192                             # 22113
	imul r9, rdi                                 # 22119
	#     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=r9]
	{load} mov edi, r9d                          # 22123
	imul edi, edi, 4236238847                    # 22126
	#     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rdi p=r9]
	imul rdi, rdi, 8380417                       # 22132
	{load} add r9, rdi                           # 22139
	shr r9, 32                                   # 22142
	#   uint32_t g = r_2 + t_2 + u_2 + v_2;   [r_2=rax t_2=rdx u_2=rcx v_2=rsi]
	{load} mov rdi, rax                          # 22146
	{load} add edi, edx                          # 22149
	{load} add edi, ecx                          # 22151
	{load} add edi, esi                          # 22153
	#   uint32_t mont_r_3 = p_mont((uint64_t)41978 * g);   [g=rdi]
	mov r10d, 41978                              # 22155
	imul r10, rdi                                # 22161
	#     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=r10]
	{load} mov edi, r10d                         # 22165
	imul edi, edi, 4236238847                    # 22168
	#     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rdi p=r10]
	imul rdi, rdi, 8380417                       # 22174
	{load} add r10, rdi                          # 22181
	shr r10, 32                                  # 22184
	#   a[j] = mont_r_3;   [a=r13 j=r14 mont_r_3=r10]
	mov dword ptr [r13 + 4*r14], r10d            # 22188 a
	#   a[j + 64] = e_2 + f_2;   [e_2=r8 f_2=r9 a=r13 j=r14]
	{load} mov rdi, r8                           # 22193
	{load} add edi, r9d                          # 22196
	mov dword ptr [r13 + 4*r14 + 256], edi       # 22199 a+256
	#   u_2 = u_2 + v_2 + 0x7fe00100 - r_2 - t_2;   [u_2=rcx v_2=rsi r_2=rax t_2=rdx]
	{load} add ecx, esi                          # 22207
	add ecx, 2145386752                          # 22209
	{load} sub ecx, eax                          # 22215
	{load} sub ecx, edx                          # 22217
	#   uint32_t mont_r_4 = p_mont((uint64_t)4404704 * u_2);   [u_2=rcx]
	mov eax, 4404704                             # 22219
	imul rax, rcx                                # 22224
	#     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rax]
	{load} mov edx, eax                          # 22228
	imul edx, edx, 4236238847                    # 22230
	#     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rdx p=rax]
	imul rdx, rdx, 8380417                       # 22236
	{load} add rax, rdx                          # 22243
	shr rax, 32                                  # 22246
	#   a[j + 128] = mont_r_4;   [a=r13 j=r14 mont_r_4=rax]
	mov dword ptr [r13 + 4*r14 + 512], eax       # 22250 a+512
	#   f_2 = f_2 + 16760834 - e_2;   [f_2=r9 e_2=r8]
	add r9d, 16760834                            # 22258
	{load} sub r9d, r8d                          # 22265
	#   uint32_t mont_r_5 = p_mont((uint64_t)25847 * f_2);   [f_2=r9]
	mov eax, 25847                               # 22268
	imul rax, r9                                 # 22273
	#     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rax]
	{load} mov edx, eax                          # 22277
	imul edx, edx, 4236238847                    # 22279
	#     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rdx p=rax]
	imul rdx, rdx, 8380417                       # 22285
	{load} add rax, rdx                          # 22292
	shr rax, 32                                  # 22295
	#   a[j + 192] = mont_r_5;   [a=r13 j=r14 mont_r_5=rax]
	mov dword ptr [r13 + 4*r14 + 768], eax       # 22299 a+768
	# }   [j=r14]
	add r14, 1                                   # 22307
	cmp r14, 64                                  # 22311
	jb .L22029                                   # 22315
	# p_fold(a, 256);   [a=r13]
	mov qword ptr [r15 + 104], r13               # 22321 argument a
	movq xmm15, qword ptr [r15]                  # 22325 io
	movq rax, xmm15                              # 22330
	mov qword ptr [r15 + 96], rax                # 22335 argument io
	mov edx, 256                                 # 22339
	mov qword ptr [r15 + 112], rdx               # 22344 argument a_len
	lea r15, [r15 + 96]                          # 22348
	call m_fold                                  # 22352
	lea r15, [r15 - 96]                          # 22357
	# p_lower(a, 256);
	movq xmm15, qword ptr [r15]                  # 22361 io
	movq rax, xmm15                              # 22366
	mov qword ptr [r15 + 96], rax                # 22371 argument io
	movq xmm15, qword ptr [r15 + 8]              # 22375 a
	movq rax, xmm15                              # 22381
	mov qword ptr [r15 + 104], rax               # 22386 argument a
	mov eax, 256                                 # 22390
	mov qword ptr [r15 + 112], rax               # 22395 argument a_len
	lea r15, [r15 + 96]                          # 22399
	call m_lower                                 # 22403
	lea r15, [r15 - 96]                          # 22408
	{load} xor eax, eax                          # 22412
	ret                                          # 22414
	.fill 17, 1, 204

# fold(uint32_t *restrict a, uint64_t a_len)
# frame of 32 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_fold:
	# for (uint64_t i = 0; i < a_len; i++) {
	#   a[i] = (a[i] & 0x7fffff) + ((a[i] >> 23) << 13) - (a[i] >> 23);
	# }
	mov eax, 8388607                             # 22432
	movq xmm0, rax                               # 22437
	pshufd xmm0, xmm0, 0                         # 22442
	movq xmm15, qword ptr [r15 + 16]             # 22447 a_len
	movq rdx, xmm15                              # 22453
	and rdx, 3                                   # 22458
	movq xmm15, qword ptr [r15 + 16]             # 22462 a_len
	movq rcx, xmm15                              # 22468
	{load} sub rcx, rdx                          # 22473
	cmp rcx, 0                                   # 22476
	jbe .L22560                                  # 22480
	{load} xor r14d, r14d                        # 22482
	movq xmm15, qword ptr [r15 + 8]              # 22485 a
	movq r13, xmm15                              # 22491
.L22496:
	movdqu xmm1, xmmword ptr [r13 + 4*r14]       # 22496 a
	pand xmm1, xmm0                              # 22503
	movdqu xmm2, xmmword ptr [r13 + 4*r14]       # 22507 a
	psrld xmm2, 23                               # 22514
	pslld xmm2, 13                               # 22519
	paddd xmm1, xmm2                             # 22524
	movdqu xmm2, xmmword ptr [r13 + 4*r14]       # 22528 a
	psrld xmm2, 23                               # 22535
	psubd xmm1, xmm2                             # 22540
	movdqu xmmword ptr [r13 + 4*r14], xmm1       # 22544 a
	add r14, 4                                   # 22551
	{load} cmp r14, rcx                          # 22555
	jb .L22496                                   # 22558
.L22560:
	movq xmm15, qword ptr [r15 + 16]             # 22560 a_len
	movq rax, xmm15                              # 22566
	{load} cmp rcx, rax                          # 22571
	jae .L22631                                  # 22574
	movq xmm15, qword ptr [r15 + 8]              # 22576 a
	movq r14, xmm15                              # 22582
.L22587:
	mov edx, dword ptr [r14 + 4*rcx]             # 22587 a
	and edx, 8388607                             # 22591
	mov esi, dword ptr [r14 + 4*rcx]             # 22597 a
	shr esi, 23                                  # 22601
	shl esi, 13                                  # 22604
	{load} add edx, esi                          # 22607
	mov esi, dword ptr [r14 + 4*rcx]             # 22609 a
	shr esi, 23                                  # 22613
	{load} sub edx, esi                          # 22616
	mov dword ptr [r14 + 4*rcx], edx             # 22618 a
	add rcx, 1                                   # 22622
	{load} cmp rcx, rax                          # 22626
	jb .L22587                                   # 22629
.L22631:
	{load} xor eax, eax                          # 22631
	ret                                          # 22633
	.fill 22, 1, 204

# frow(uint32_t w[restrict 256], const uint32_t A[1024], const uint32_t y[1024])
# frame of 32 bytes at r15: arguments and saved values from 0
m_frow:
	# for (uint64_t j = 0; j < 256; j++) {
	{load} xor r14d, r14d                        # 22656
	movq xmm15, qword ptr [r15 + 8]              # 22659 w
	movq r13, xmm15                              # 22665
	movq xmm15, qword ptr [r15 + 16]             # 22670 A
	movq r12, xmm15                              # 22676
	movq xmm15, qword ptr [r15 + 24]             # 22681 y
	movq rbx, xmm15                              # 22687
.L22692:
	#   uint32_t mont_r = p_mont((uint64_t)A[j] * y[j] + (uint64_t)A[256 + j] * y[256 + j] + (uint64_t)A[512 + j] * y[512 + j] + (uint64_t)A[768 + j] * y[768 + j]);   [A=r12 j=r14 y=rbx]
	mov eax, dword ptr [r12 + 4*r14]             # 22692 A
	mov edx, dword ptr [rbx + 4*r14]             # 22696 y
	imul rax, rdx                                # 22700
	mov edx, dword ptr [r12 + 4*r14 + 1024]      # 22704 A+1024
	mov ecx, dword ptr [rbx + 4*r14 + 1024]      # 22712 y+1024
	imul rdx, rcx                                # 22720
	{load} add rax, rdx                          # 22724
	mov edx, dword ptr [r12 + 4*r14 + 2048]      # 22727 A+2048
	mov ecx, dword ptr [rbx + 4*r14 + 2048]      # 22735 y+2048
	imul rdx, rcx                                # 22743
	{load} add rax, rdx                          # 22747
	mov edx, dword ptr [r12 + 4*r14 + 3072]      # 22750 A+3072
	mov ecx, dword ptr [rbx + 4*r14 + 3072]      # 22758 y+3072
	imul rdx, rcx                                # 22766
	{load} add rax, rdx                          # 22770
	#     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rax]
	{load} mov edx, eax                          # 22773
	imul edx, edx, 4236238847                    # 22775
	#     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rdx p=rax]
	imul rdx, rdx, 8380417                       # 22781
	{load} add rax, rdx                          # 22788
	shr rax, 32                                  # 22791
	#   w[j] = mont_r;   [w=r13 j=r14 mont_r=rax]
	mov dword ptr [r13 + 4*r14], eax             # 22795 w
	# }   [j=r14]
	add r14, 1                                   # 22800
	cmp r14, 256                                 # 22804
	jb .L22692                                   # 22811
	{load} xor eax, eax                          # 22813
	ret                                          # 22815
	.fill 16, 1, 204

# forth(uint32_t a[restrict 256])
# frame of 80 bytes at r15: arguments and saved values from 0
m_forth:
	# for (uint64_t l = 0; l < 4; l++) {
	{load} xor r14d, r14d                        # 22832
	movq xmm15, qword ptr [r15 + 8]              # 22835 a
	movq r13, xmm15                              # 22841
	lea r12, [rip + m_twiddles]                  # 22846
.L22853:
	#   uint64_t h = (uint64_t)64 >> (2 * l);   [l=r14]
	mov eax, 2                                   # 22853
	imul rax, r14                                # 22858
	{load} mov rcx, rax                          # 22862
	mov qword ptr [r15], rax                     # 22865
	mov eax, 64                                  # 22868
	shr rax, cl                                  # 22873
	#   uint64_t nb = (uint64_t)1 << (2 * l);   [l=r14]
	mov edx, 2                                   # 22876
	imul rdx, r14                                # 22881
	{load} mov rcx, rdx                          # 22885
	mov qword ptr [r15], rdx                     # 22888
	mov edx, 1                                   # 22891
	shl rdx, cl                                  # 22896
	#   for (uint64_t b = 0, b_end = nb; b < b_end; b++) {   [nb=rdx]
	cmp rdx, 0                                   # 22899
	jbe .L23391                                  # 22903
	mov qword ptr [r15], rdx                     # 22909 nb
	mov qword ptr [r15 + 16], r14                # 22912 l
	mov qword ptr [r15 + 24], rax                # 22916 h
	{load} xor r12d, r12d                        # 22920
.L22923:
	#     uint32_t z = p_twiddles[nb + b];   [b=r12]
	movq xmm15, qword ptr [r15]                  # 22923 nb
	movq rdx, xmm15                              # 22928
	{load} add rdx, r12                          # 22933
	lea rcx, [rip + m_twiddles]                  # 22936
	mov edx, dword ptr [rcx + 4*rdx]             # 22943 twiddles
	#     uint32_t y = p_twiddles[2 * (nb + b)];   [nb=xmm15 b=r12]
	movq xmm15, qword ptr [r15]                  # 22946 nb
	movq rsi, xmm15                              # 22951
	{load} add rsi, r12                          # 22956
	mov edi, 2                                   # 22959
	imul rdi, rsi                                # 22964
	mov esi, dword ptr [rcx + 4*rdi]             # 22968 twiddles
	#     uint32_t x = p_twiddles[2 * (nb + b) + 1];   [nb=xmm15 b=r12]
	movq xmm15, qword ptr [r15]                  # 22971 nb
	movq rdi, xmm15                              # 22976
	{load} add rdi, r12                          # 22981
	mov r8d, 2                                   # 22984
	imul r8, rdi                                 # 22990
	mov edi, dword ptr [rcx + 4*r8 + 4]          # 22994 twiddles+4
	#     uint64_t s = 4 * h * b;   [h=rax b=r12]
	mov r8d, 4                                   # 22999
	imul r8, rax                                 # 23005
	imul r8, r12                                 # 23009
	#     for (uint64_t j = s, j_end = s + h; j < j_end; j++) {   [s=r8 h=rax]
	lea r9, [r8 + rax]                           # 23013
	{load} cmp r8, r9                            # 23017
	jae .L23357                                  # 23020
	mov qword ptr [r15 + 32], rsi                # 23026 y
	mov qword ptr [r15 + 40], rdi                # 23030 x
	mov qword ptr [r15 + 48], r12                # 23034 b
	mov qword ptr [r15 + 56], rdx                # 23038 z
	mov qword ptr [r15 + 64], r9                 # 23042 j_end
.L23046:
	#       uint32_t r = p_mont((uint64_t)z * a[j + 2 * h]);   [h=rax j=r8 a=r13 z=rdx]
	mov ecx, 2                                   # 23046
	imul rcx, rax                                # 23051
	{load} add rcx, r8                           # 23055
	mov ecx, dword ptr [r13 + 4*rcx]             # 23058 a
	{load} mov rsi, rdx                          # 23063
	imul rsi, rcx                                # 23066
	#         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rsi]
	{load} mov ecx, esi                          # 23070
	imul ecx, ecx, 4236238847                    # 23072
	#         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rcx p=rsi]
	imul rcx, rcx, 8380417                       # 23078
	{load} add rsi, rcx                          # 23085
	shr rsi, 32                                  # 23088
	#       uint32_t t = p_mont((uint64_t)z * a[j + 3 * h]);   [h=rax j=r8 a=r13 z=rdx]
	mov ecx, 3                                   # 23092
	imul rcx, rax                                # 23097
	{load} add rcx, r8                           # 23101
	mov ecx, dword ptr [r13 + 4*rcx]             # 23104 a
	{load} mov rdi, rdx                          # 23109
	imul rdi, rcx                                # 23112
	#         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rdi]
	{load} mov ecx, edi                          # 23116
	imul ecx, ecx, 4236238847                    # 23118
	#         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rcx p=rdi]
	imul rcx, rcx, 8380417                       # 23124
	{load} add rdi, rcx                          # 23131
	shr rdi, 32                                  # 23134
	#       uint32_t u = a[j];   [a=r13 j=r8]
	mov ecx, dword ptr [r13 + 4*r8]              # 23138 a
	#       uint32_t v = a[j + h];   [j=r8 h=rax a=r13]
	lea r10, [r8 + rax]                          # 23143
	mov r10d, dword ptr [r13 + 4*r10]            # 23147 a
	#       uint32_t e = v + t;   [v=r10 t=rdi]
	{load} mov r11, r10                          # 23152
	{load} add r11d, edi                         # 23155
	#       e = p_mont((uint64_t)y * e);   [e=r11]
	mov rbx, qword ptr [r15 + 32]                # 23158 y
	imul rbx, r11                                # 23162
	#         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rbx]
	{load} mov r11d, ebx                         # 23166
	imul r11d, r11d, 4236238847                  # 23169
	#         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=r11 p=rbx]
	imul r11, r11, 8380417                       # 23176
	{load} add rbx, r11                          # 23183
	shr rbx, 32                                  # 23186
	#       uint32_t f = v + 16760834 - t;   [v=r10 t=rdi]
	add r10d, 16760834                           # 23190
	{load} sub r10d, edi                         # 23197
	#       f = p_mont((uint64_t)x * f);   [f=r10]
	mov rdi, qword ptr [r15 + 40]                # 23200 x
	imul rdi, r10                                # 23204
	#         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rdi]
	{load} mov r10d, edi                         # 23208
	imul r10d, r10d, 4236238847                  # 23211
	#         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=r10 p=rdi]
	imul r10, r10, 8380417                       # 23218
	{load} add rdi, r10                          # 23225
	shr rdi, 32                                  # 23228
	#       a[j] = u + r + e;   [u=rcx r=rsi e=rbx a=r13 j=r8]
	{load} mov r10, rcx                          # 23232
	{load} add r10d, esi                         # 23235
	{load} add r10d, ebx                         # 23238
	mov dword ptr [r13 + 4*r8], r10d             # 23241 a
	#       a[j + h] = u + r + 16760834 - e;   [j=r8 h=rax u=rcx r=rsi e=rbx a=r13]
	lea r10, [r8 + rax]                          # 23246
	{load} mov r11, rcx                          # 23250
	{load} add r11d, esi                         # 23253
	add r11d, 16760834                           # 23256
	{load} sub r11d, ebx                         # 23263
	mov dword ptr [r13 + 4*r10], r11d            # 23266 a
	#       a[j + 2 * h] = u + 16760834 - r + f;   [h=rax j=r8 u=rcx r=rsi f=rdi a=r13]
	mov r10d, 2                                  # 23271
	imul r10, rax                                # 23277
	{load} add r10, r8                           # 23281
	{load} mov r11, rcx                          # 23284
	add r11d, 16760834                           # 23287
	{load} sub r11d, esi                         # 23294
	{load} add r11d, edi                         # 23297
	mov dword ptr [r13 + 4*r10], r11d            # 23300 a
	#       a[j + 3 * h] = u + 0x1ff8004 - r - f;   [h=rax j=r8 u=rcx r=rsi f=rdi a=r13]
	mov r10d, 3                                  # 23305
	imul r10, rax                                # 23311
	{load} add r10, r8                           # 23315
	add ecx, 33521668                            # 23318
	{load} sub ecx, esi                          # 23324
	{load} sub ecx, edi                          # 23326
	mov dword ptr [r13 + 4*r10], ecx             # 23328 a
	#     }   [j=r8 j_end=r9]
	add r8, 1                                    # 23333
	{load} cmp r8, r9                            # 23337
	jb .L23046                                   # 23340
	movq xmm15, qword ptr [r15 + 48]             # 23346 b
	movq r12, xmm15                              # 23352
.L23357:
	#   }   [b=r12]
	add r12, 1                                   # 23357
	movq xmm15, qword ptr [r15]                  # 23361 nb
	movq rdx, xmm15                              # 23366
	{load} cmp r12, rdx                          # 23371
	jb .L22923                                   # 23374
	movq xmm15, qword ptr [r15 + 16]             # 23380 l
	movq r14, xmm15                              # 23386
.L23391:
	# }   [l=r14]
	add r14, 1                                   # 23391
	lea r12, [rip + m_twiddles]                  # 23395
	cmp r14, 4                                   # 23402
	jb .L22853                                   # 23406
	{load} xor eax, eax                          # 23412
	ret                                          # 23414
	.fill 25, 1, 204

# ffrom(uint32_t x, uint32_t *restrict a, uint64_t a_len)
# frame of 32 bytes at r15: arguments and saved values from 0
m_ffrom:
	# p_turn(x, a, a_len);
	movq xmm15, qword ptr [r15]                  # 23440 io
	movq rax, xmm15                              # 23445
	mov qword ptr [r15 + 32], rax                # 23450 argument io
	movq xmm15, qword ptr [r15 + 8]              # 23454 x
	movq rdx, xmm15                              # 23460
	mov qword ptr [r15 + 40], rdx                # 23465 argument x
	movq xmm15, qword ptr [r15 + 16]             # 23469 a
	movq rdx, xmm15                              # 23475
	mov qword ptr [r15 + 48], rdx                # 23480 argument a
	movq xmm15, qword ptr [r15 + 24]             # 23484 a_len
	movq rcx, xmm15                              # 23490
	mov qword ptr [r15 + 56], rcx                # 23495 argument a_len
	lea r15, [r15 + 32]                          # 23499
	call m_turn                                  # 23503
	lea r15, [r15 - 32]                          # 23508
	# p_lower(a, a_len);
	movq xmm15, qword ptr [r15]                  # 23512 io
	movq rax, xmm15                              # 23517
	mov qword ptr [r15 + 32], rax                # 23522 argument io
	movq xmm15, qword ptr [r15 + 16]             # 23526 a
	movq rax, xmm15                              # 23532
	mov qword ptr [r15 + 40], rax                # 23537 argument a
	movq xmm15, qword ptr [r15 + 24]             # 23541 a_len
	movq rax, xmm15                              # 23547
	mov qword ptr [r15 + 48], rax                # 23552 argument a_len
	lea r15, [r15 + 32]                          # 23556
	call m_lower                                 # 23560
	lea r15, [r15 - 32]                          # 23565
	{load} xor eax, eax                          # 23569
	ret                                          # 23571
	.fill 28, 1, 204

# lower(uint32_t *restrict a, uint64_t a_len)
# frame of 32 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_lower:
	# for (uint64_t i = 0; i < a_len; i++) {
	#   a[i] = a[i] - 8380417 + (8380417 & (0 - ((a[i] - 8380417) >> 30)));
	# }
	mov eax, 8380417                             # 23600
	movq xmm0, rax                               # 23605
	pshufd xmm0, xmm0, 0                         # 23610
	movq xmm15, qword ptr [r15 + 16]             # 23615 a_len
	movq rdx, xmm15                              # 23621
	and rdx, 3                                   # 23626
	movq xmm15, qword ptr [r15 + 16]             # 23630 a_len
	movq rcx, xmm15                              # 23636
	{load} sub rcx, rdx                          # 23641
	cmp rcx, 0                                   # 23644
	jbe .L23723                                  # 23648
	{load} xor r14d, r14d                        # 23650
	movq xmm15, qword ptr [r15 + 8]              # 23653 a
	movq r13, xmm15                              # 23659
.L23664:
	movdqu xmm1, xmmword ptr [r13 + 4*r14]       # 23664 a
	psubd xmm1, xmm0                             # 23671
	movdqu xmm2, xmmword ptr [r13 + 4*r14]       # 23675 a
	psubd xmm2, xmm0                             # 23682
	psrld xmm2, 30                               # 23686
	pxor xmm3, xmm3                              # 23691
	psubd xmm3, xmm2                             # 23695
	pand xmm3, xmm0                              # 23699
	paddd xmm1, xmm3                             # 23703
	movdqu xmmword ptr [r13 + 4*r14], xmm1       # 23707 a
	add r14, 4                                   # 23714
	{load} cmp r14, rcx                          # 23718
	jb .L23664                                   # 23721
.L23723:
	movq xmm15, qword ptr [r15 + 16]             # 23723 a_len
	movq rax, xmm15                              # 23729
	{load} cmp rcx, rax                          # 23734
	jae .L23798                                  # 23737
	movq xmm15, qword ptr [r15 + 8]              # 23739 a
	movq r14, xmm15                              # 23745
.L23750:
	mov edx, dword ptr [r14 + 4*rcx]             # 23750 a
	sub edx, 8380417                             # 23754
	mov esi, dword ptr [r14 + 4*rcx]             # 23760 a
	sub esi, 8380417                             # 23764
	shr esi, 30                                  # 23770
	{load} xor edi, edi                          # 23773
	{load} sub edi, esi                          # 23775
	and edi, 8380417                             # 23777
	{load} add edx, edi                          # 23783
	mov dword ptr [r14 + 4*rcx], edx             # 23785 a
	add rcx, 1                                   # 23789
	{load} cmp rcx, rax                          # 23793
	jb .L23750                                   # 23796
.L23798:
	{load} xor eax, eax                          # 23798
	ret                                          # 23800
	.fill 23, 1, 204

# turn(uint32_t x, uint32_t *restrict a, uint64_t a_len)
# frame of 32 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_turn:
	# for (uint64_t i = 0; i < a_len; i++) {
	#   a[i] = x + 8380417 - a[i];
	# }
	movq xmm0, qword ptr [r15 + 8]               # 23824 x
	pshufd xmm0, xmm0, 0                         # 23830
	mov eax, 8380417                             # 23835
	movq xmm1, rax                               # 23840
	pshufd xmm1, xmm1, 0                         # 23845
	movq xmm15, qword ptr [r15 + 24]             # 23850 a_len
	movq rdx, xmm15                              # 23856
	and rdx, 3                                   # 23861
	movq xmm15, qword ptr [r15 + 24]             # 23865 a_len
	movq rcx, xmm15                              # 23871
	{load} sub rcx, rdx                          # 23876
	cmp rcx, 0                                   # 23879
	jbe .L23934                                  # 23883
	{load} xor r14d, r14d                        # 23885
	movq xmm15, qword ptr [r15 + 16]             # 23888 a
	movq r13, xmm15                              # 23894
.L23899:
	movdqa xmm2, xmm0                            # 23899
	paddd xmm2, xmm1                             # 23903
	movdqu xmm3, xmmword ptr [r13 + 4*r14]       # 23907 a
	psubd xmm2, xmm3                             # 23914
	movdqu xmmword ptr [r13 + 4*r14], xmm2       # 23918 a
	add r14, 4                                   # 23925
	{load} cmp r14, rcx                          # 23929
	jb .L23899                                   # 23932
.L23934:
	movq xmm15, qword ptr [r15 + 24]             # 23934 a_len
	movq rax, xmm15                              # 23940
	{load} cmp rcx, rax                          # 23945
	jae .L24002                                  # 23948
	movq xmm15, qword ptr [r15 + 8]              # 23950 x
	movq r14, xmm15                              # 23956
	movq xmm15, qword ptr [r15 + 16]             # 23961 a
	movq r13, xmm15                              # 23967
.L23972:
	{load} mov rdx, r14                          # 23972
	add edx, 8380417                             # 23975
	mov esi, dword ptr [r13 + 4*rcx]             # 23981 a
	{load} sub edx, esi                          # 23986
	mov dword ptr [r13 + 4*rcx], edx             # 23988 a
	add rcx, 1                                   # 23993
	{load} cmp rcx, rax                          # 23997
	jb .L23972                                   # 24000
.L24002:
	{load} xor eax, eax                          # 24002
	ret                                          # 24004
	.fill 27, 1, 204

# pack(uint64_t c, uint8_t *restrict o, uint64_t o_len, const uint32_t *a, uint64_t a_len)
# frame of 48 bytes at r15: arguments and saved values from 0
m_pack:
	# uint64_t acc = 0;
	# for (uint64_t i = 0; i < a_len; i++) {
	movq xmm15, qword ptr [r15 + 40]             # 24032 a_len
	movq rax, xmm15                              # 24038
	cmp rax, 0                                   # 24043
	jbe .L24167                                  # 24047
	{load} xor r14d, r14d                        # 24049
	{load} xor r13d, r13d                        # 24052
	movq xmm15, qword ptr [r15 + 8]              # 24055 c
	movq r12, xmm15                              # 24061
	movq xmm15, qword ptr [r15 + 16]             # 24066 o
	movq rbx, xmm15                              # 24072
	movq xmm15, qword ptr [r15 + 32]             # 24077 a
	movq r11, xmm15                              # 24083
.L24088:
	#   acc += (uint64_t)a[i] << ((i * c) & 7);   [a=r11 i=r13 c=r12 acc=r14]
	mov edx, dword ptr [r11 + 4*r13]             # 24088 a
	{load} mov rcx, r13                          # 24092
	imul rcx, r12                                # 24095
	and rcx, 7                                   # 24099
	shl rdx, cl                                  # 24103
	{load} add r14, rdx                          # 24106
	#   for (uint64_t p = (i * c) >> 3, p_end = ((i + 1) * c) >> 3; p < p_end; p++) {   [i=r13 c=r12]
	{load} mov rdx, r13                          # 24109
	imul rdx, r12                                # 24112
	shr rdx, 3                                   # 24116
	lea rcx, [r13 + 1]                           # 24120
	imul rcx, r12                                # 24124
	shr rcx, 3                                   # 24128
	{load} cmp rdx, rcx                          # 24132
	jae .L24158                                  # 24135
.L24137:
	#     o[p] = (uint8_t)acc;   [acc=r14 o=rbx p=rdx]
	movzx esi, r14b                              # 24137
	mov byte ptr [rbx + rdx], sil                # 24141 o
	#     acc = acc >> 8;   [acc=r14]
	shr r14, 8                                   # 24145
	#   }   [p=rdx p_end=rcx]
	add rdx, 1                                   # 24149
	{load} cmp rdx, rcx                          # 24153
	jb .L24137                                   # 24156
.L24158:
	# }   [i=r13]
	add r13, 1                                   # 24158
	{load} cmp r13, rax                          # 24162
	jb .L24088                                   # 24165
.L24167:
	{load} xor eax, eax                          # 24167
	ret                                          # 24169
	.fill 22, 1, 204

# bounded(const mldsa_io *io, uint32_t a[256], const uint8_t s[512])
# frame of 2096 bytes at r15: arguments and saved values from 0, p from 32, m from 544, b from 1056
m_bounded:
	pxor xmm0, xmm0                              # 24192
	lea rax, [r15 + 32]                          # 24196 &p
	lea rdx, [r15 + 2096]                        # 24200 &next frame
.L24207:
	movdqu xmmword ptr [rax], xmm0               # 24207 zeros
	lea rax, [rax + 16]                          # 24211
	{load} cmp rax, rdx                          # 24215
	jb .L24207                                   # 24218
	# for (uint64_t t = 0; t < 512; t++) {
	{load} xor r14d, r14d                        # 24220
	movq xmm15, qword ptr [r15 + 16]             # 24223 s
	movq r13, xmm15                              # 24229
.L24234:
	#   p[t] = (uint8_t)(((uint8_t)((s[t] & 15) - 15) >> 7) + (uint8_t)((uint32_t)2 * ((uint8_t)((s[t] >> 4) - 15) >> 7)));   [s=r13 t=r14]
	movzx eax, byte ptr [r13 + r14]              # 24234 s
	and eax, 15                                  # 24240
	sub eax, 15                                  # 24243
	movzx eax, al                                # 24246
	shr eax, 7                                   # 24249
	movzx edx, byte ptr [r13 + r14]              # 24252 s
	shr edx, 4                                   # 24258
	sub edx, 15                                  # 24261
	movzx edx, dl                                # 24264
	shr edx, 7                                   # 24267
	imul edx, edx, 2                             # 24270
	{load} add eax, edx                          # 24273
	mov byte ptr [r15 + r14 + 32], al            # 24275 p
	# }   [t=r14]
	add r14, 1                                   # 24280
	cmp r14, 512                                 # 24284
	jb .L24234                                   # 24291
	# reveal(io, m, p, 512);
	{load} xor r14d, r14d                        # 24293
.L24296:
	movzx eax, byte ptr [r15 + r14 + 32]         # 24296 p
	mov byte ptr [r15 + r14 + 544], al           # 24302 m
	add r14, 1                                   # 24310
	cmp r14, 512                                 # 24314
	jb .L24296                                   # 24321
	movq xmm15, qword ptr [r15]                  # 24323 io
	movq rax, xmm15                              # 24328
	mov qword ptr [r15 + 2096], rax              # 24333 argument io
	lea rdx, [r15 + 544]                         # 24340 &m
	mov qword ptr [r15 + 2104], rdx              # 24347 argument p
	mov ecx, 512                                 # 24354
	mov qword ptr [r15 + 2112], rcx              # 24359 argument len
	mov esi, 1                                   # 24366
	mov qword ptr [r15 + 2120], rsi              # 24371 argument word
	lea r15, [r15 + 2096]                        # 24378
	call m_out1                                  # 24385
	lea r15, [r15 - 2096]                        # 24390
	# uint64_t n = 0;
	# for (uint64_t t = 0; t < 512; t++) {
	{load} xor r14d, r14d                        # 24397
	{load} xor r13d, r13d                        # 24400
	movq xmm15, qword ptr [r15 + 16]             # 24403 s
	movq r12, xmm15                              # 24409
.L24414:
	#   if (n < 256) {   [n=r14]
	cmp r14, 256                                 # 24414
	jae .L24487                                  # 24421
	#     b[n] = s[t] & 15;   [s=r12 t=r13 n=r14]
	movzx eax, byte ptr [r12 + r13]              # 24423 s
	and eax, 15                                  # 24428
	mov dword ptr [r15 + 4*r14 + 1056], eax      # 24431 b
	#     n += m[t] & 1;   [t=r13 n=r14]
	movzx eax, byte ptr [r15 + r13 + 544]        # 24439 m
	and rax, 1                                   # 24448
	{load} add r14, rax                          # 24452
	#     b[n] = s[t] >> 4;   [s=r12 t=r13 n=r14]
	movzx eax, byte ptr [r12 + r13]              # 24455 s
	shr eax, 4                                   # 24460
	mov dword ptr [r15 + 4*r14 + 1056], eax      # 24463 b
	#     n += (uint64_t)m[t] >> 1;   [t=r13 n=r14]
	movzx eax, byte ptr [r15 + r13 + 544]        # 24471 m
	shr rax, offset one                          # 24480
	{load} add r14, rax                          # 24484
.L24487:
	# }   [t=r13]
	add r13, 1                                   # 24487
	cmp r13, 512                                 # 24491
	jb .L24414                                   # 24498
	# p_vcopy(a, 256, b, 256);
	mov qword ptr [r15 + 16], r14                # 24500 n
	movq xmm15, qword ptr [r15]                  # 24504 io
	movq rax, xmm15                              # 24509
	mov qword ptr [r15 + 2096], rax              # 24514 argument io
	movq xmm15, qword ptr [r15 + 8]              # 24521 a
	movq rdx, xmm15                              # 24527
	mov qword ptr [r15 + 2104], rdx              # 24532 argument a
	mov ecx, 256                                 # 24539
	mov qword ptr [r15 + 2112], rcx              # 24544 argument a_len
	lea rsi, [r15 + 1056]                        # 24551 &b
	mov qword ptr [r15 + 2120], rsi              # 24558 argument b
	mov qword ptr [r15 + 2128], rcx              # 24565 argument b_len
	lea r15, [r15 + 2096]                        # 24572
	call m_vcopy                                 # 24579
	lea r15, [r15 - 2096]                        # 24584
	# p_fifth(a);
	movq xmm15, qword ptr [r15]                  # 24591 io
	movq rax, xmm15                              # 24596
	mov qword ptr [r15 + 2096], rax              # 24601 argument io
	movq xmm15, qword ptr [r15 + 8]              # 24608 a
	movq rax, xmm15                              # 24614
	mov qword ptr [r15 + 2104], rax              # 24619 argument a
	lea r15, [r15 + 2096]                        # 24626
	call m_fifth                                 # 24633
	lea r15, [r15 - 2096]                        # 24638
	# return n >> 8;
	movq xmm15, qword ptr [r15 + 16]             # 24645 n
	movq rax, xmm15                              # 24651
	shr rax, 8                                   # 24656
	ret                                          # 24660
	.fill 27, 1, 204

# fifth(uint32_t a[restrict 256])
# frame of 16 bytes at r15: arguments and saved values from 0
m_fifth:
	# for (uint64_t i = 0; i < 256; i++) {
	{load} xor r14d, r14d                        # 24688
	movq xmm15, qword ptr [r15 + 8]              # 24691 a
	movq r13, xmm15                              # 24697
.L24702:
	#   a[i] = (a[i] & 15) - 5 * ((205 * (a[i] & 15)) >> 10);   [a=r13 i=r14]
	mov eax, dword ptr [r13 + 4*r14]             # 24702 a
	and eax, 15                                  # 24707
	mov edx, dword ptr [r13 + 4*r14]             # 24710 a
	and edx, 15                                  # 24715
	imul edx, edx, 205                           # 24718
	shr edx, 10                                  # 24724
	imul edx, edx, 5                             # 24727
	{load} sub eax, edx                          # 24730
	mov dword ptr [r13 + 4*r14], eax             # 24732 a
	# }   [i=r14]
	add r14, 1                                   # 24737
	cmp r14, 256                                 # 24741
	jb .L24702                                   # 24748
	{load} xor eax, eax                          # 24750
	ret                                          # 24752
	.fill 15, 1, 204

# vcopy(uint32_t *restrict a, uint64_t a_len, const uint32_t *b, uint64_t b_len)
# frame of 48 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_vcopy:
	# for (uint64_t i = 0; i < a_len; i++) {
	#   a[i] = b[i];
	# }
	movq xmm15, qword ptr [r15 + 16]             # 24768 a_len
	movq rax, xmm15                              # 24774
	and rax, 3                                   # 24779
	movq xmm15, qword ptr [r15 + 16]             # 24783 a_len
	movq rdx, xmm15                              # 24789
	{load} sub rdx, rax                          # 24794
	cmp rdx, 0                                   # 24797
	jbe .L24850                                  # 24801
	{load} xor r14d, r14d                        # 24803
	movq xmm15, qword ptr [r15 + 8]              # 24806 a
	movq r13, xmm15                              # 24812
	movq xmm15, qword ptr [r15 + 24]             # 24817 b
	movq r12, xmm15                              # 24823
.L24828:
	movdqu xmm0, xmmword ptr [r12 + 4*r14]       # 24828 b
	movdqu xmmword ptr [r13 + 4*r14], xmm0       # 24834 a
	add r14, 4                                   # 24841
	{load} cmp r14, rdx                          # 24845
	jb .L24828                                   # 24848
.L24850:
	movq xmm15, qword ptr [r15 + 16]             # 24850 a_len
	movq rax, xmm15                              # 24856
	{load} cmp rdx, rax                          # 24861
	jae .L24906                                  # 24864
	movq xmm15, qword ptr [r15 + 8]              # 24866 a
	movq r14, xmm15                              # 24872
	movq xmm15, qword ptr [r15 + 24]             # 24877 b
	movq r13, xmm15                              # 24883
.L24888:
	mov ecx, dword ptr [r13 + 4*rdx]             # 24888 b
	mov dword ptr [r14 + 4*rdx], ecx             # 24893 a
	add rdx, 1                                   # 24897
	{load} cmp rdx, rax                          # 24901
	jb .L24888                                   # 24904
.L24906:
	{load} xor eax, eax                          # 24906
	ret                                          # 24908
	.fill 19, 1, 204

# expand(uint32_t A[restrict 4096], const uint8_t rho[32])
# frame of 1072 bytes at r15: arguments and saved values from 0, s from 48, ix from 1056
m_expand:
	pxor xmm0, xmm0                              # 24928
	lea rax, [r15 + 48]                          # 24932 &s
	lea rdx, [r15 + 1072]                        # 24936 &next frame
.L24943:
	movdqu xmmword ptr [rax], xmm0               # 24943 zeros
	lea rax, [rax + 16]                          # 24947
	{load} cmp rax, rdx                          # 24951
	jb .L24943                                   # 24954
	# uint64_t ok = 1;
	# for (uint64_t r = 0; r < 4; r++) {
	mov eax, 1                                   # 24956
	mov qword ptr [r15 + 24], rax                # 24961 =1
	{load} xor r14d, r14d                        # 24965
	movq xmm15, qword ptr [r15]                  # 24968 io
	movq r13, xmm15                              # 24973
	movq xmm15, qword ptr [r15 + 16]             # 24978 rho
	movq r12, xmm15                              # 24984
.L24989:
	#   for (uint64_t c = 0; c < 4; c++) {
	mov qword ptr [r15 + 32], r14                # 24989 r
	{load} xor ebx, ebx                          # 24993
.L24995:
	#     ix[0] = (uint8_t)c;   [c=rbx]
	mov byte ptr [r15 + 1056], bl                # 24995 ix
	#     ix[1] = (uint8_t)r;   [r=r14]
	mov byte ptr [r15 + 1057], r14b              # 25002 ix+1
	#     p_shake128_2(rho, 32, ix, 2, s, 840);   [rho=r12 io=r13]
	mov qword ptr [r15 + 40], rbx                # 25009 c
	mov qword ptr [r15 + 1072], r13              # 25013 argument io
	mov qword ptr [r15 + 1080], r12              # 25020 argument m0
	mov eax, 32                                  # 25027
	mov qword ptr [r15 + 1088], rax              # 25032 argument m0_len
	lea rdx, [r15 + 1056]                        # 25039 &ix
	mov qword ptr [r15 + 1096], rdx              # 25046 argument m1
	mov ecx, 2                                   # 25053
	mov qword ptr [r15 + 1104], rcx              # 25058 argument m1_len
	lea rsi, [r15 + 48]                          # 25065 &s
	mov qword ptr [r15 + 1112], rsi              # 25069 argument out
	mov edi, 840                                 # 25076
	mov qword ptr [r15 + 1120], rdi              # 25081 argument out_len
	lea r15, [r15 + 1072]                        # 25088
	call m_shake128_2                            # 25095
	lea r15, [r15 - 1072]                        # 25100
	#     uint64_t a = p_uniform(280, A + 256 * (4 * r + c), s);
	mov eax, 4                                   # 25107
	movq xmm15, qword ptr [r15 + 32]             # 25112 r
	movq rdx, xmm15                              # 25118
	imul rax, rdx                                # 25123
	movq xmm15, qword ptr [r15 + 40]             # 25127 c
	movq rcx, xmm15                              # 25133
	{load} add rax, rcx                          # 25138
	mov esi, 256                                 # 25141
	imul rsi, rax                                # 25146
	movq xmm15, qword ptr [r15 + 8]              # 25150 A
	movq rax, xmm15                              # 25156
	lea rsi, [rax + 4*rsi]                       # 25161
	mov qword ptr [r15 + 1088], rsi              # 25165 argument a
	movq xmm15, qword ptr [r15]                  # 25172 io
	movq rsi, xmm15                              # 25177
	mov qword ptr [r15 + 1072], rsi              # 25182 argument io
	mov edi, 280                                 # 25189
	mov qword ptr [r15 + 1080], rdi              # 25194 argument k
	lea r8, [r15 + 48]                           # 25201 &s
	mov qword ptr [r15 + 1096], r8               # 25205 argument s
	lea r15, [r15 + 1072]                        # 25212
	call m_uniform                               # 25219
	lea r15, [r15 - 1072]                        # 25224
	#     if (a == 0) {   [a=rax]
	cmp rax, 0                                   # 25231
	jne .L25481                                  # 25235
	#       p_shake128_2(rho, 32, ix, 2, s, 1008);
	movq xmm15, qword ptr [r15]                  # 25241 io
	movq rax, xmm15                              # 25246
	mov qword ptr [r15 + 1072], rax              # 25251 argument io
	movq xmm15, qword ptr [r15 + 16]             # 25258 rho
	movq rdx, xmm15                              # 25264
	mov qword ptr [r15 + 1080], rdx              # 25269 argument m0
	mov ecx, 32                                  # 25276
	mov qword ptr [r15 + 1088], rcx              # 25281 argument m0_len
	lea rsi, [r15 + 1056]                        # 25288 &ix
	mov qword ptr [r15 + 1096], rsi              # 25295 argument m1
	mov edi, 2                                   # 25302
	mov qword ptr [r15 + 1104], rdi              # 25307 argument m1_len
	lea r8, [r15 + 48]                           # 25314 &s
	mov qword ptr [r15 + 1112], r8               # 25318 argument out
	mov r9d, 1008                                # 25325
	mov qword ptr [r15 + 1120], r9               # 25331 argument out_len
	lea r15, [r15 + 1072]                        # 25338
	call m_shake128_2                            # 25345
	lea r15, [r15 - 1072]                        # 25350
	#       a = p_uniform(336, A + 256 * (4 * r + c), s);
	mov eax, 4                                   # 25357
	movq xmm15, qword ptr [r15 + 32]             # 25362 r
	movq rdx, xmm15                              # 25368
	imul rax, rdx                                # 25373
	movq xmm15, qword ptr [r15 + 40]             # 25377 c
	movq rcx, xmm15                              # 25383
	{load} add rax, rcx                          # 25388
	mov esi, 256                                 # 25391
	imul rsi, rax                                # 25396
	movq xmm15, qword ptr [r15 + 8]              # 25400 A
	movq rax, xmm15                              # 25406
	lea rsi, [rax + 4*rsi]                       # 25411
	mov qword ptr [r15 + 1088], rsi              # 25415 argument a
	movq xmm15, qword ptr [r15]                  # 25422 io
	movq rsi, xmm15                              # 25427
	mov qword ptr [r15 + 1072], rsi              # 25432 argument io
	mov edi, 336                                 # 25439
	mov qword ptr [r15 + 1080], rdi              # 25444 argument k
	lea r8, [r15 + 48]                           # 25451 &s
	mov qword ptr [r15 + 1096], r8               # 25455 argument s
	lea r15, [r15 + 1072]                        # 25462
	call m_uniform                               # 25469
	lea r15, [r15 - 1072]                        # 25474
.L25481:
	#     ok &= a;   [a=rax]
	movq xmm15, qword ptr [r15 + 24]             # 25481 ok
	movq rdx, xmm15                              # 25487
	{load} and rax, rdx                          # 25492
	#   }
	movq xmm15, qword ptr [r15 + 40]             # 25495 c
	movq rbx, xmm15                              # 25501
	add rbx, 1                                   # 25506
	mov qword ptr [r15 + 24], rax                # 25510 ok
	movq xmm15, qword ptr [r15]                  # 25514 io
	movq r13, xmm15                              # 25519
	movq xmm15, qword ptr [r15 + 32]             # 25524 r
	movq r14, xmm15                              # 25530
	movq xmm15, qword ptr [r15 + 16]             # 25535 rho
	movq r12, xmm15                              # 25541
	cmp rbx, 4                                   # 25546
	jb .L24995                                   # 25550
	# }   [r=r14]
	add r14, 1                                   # 25556
	cmp r14, 4                                   # 25560
	jb .L24989                                   # 25564
	# return ok;
	ret                                          # 25570
	.fill 29, 1, 204

# uniform(uint64_t k, uint32_t a[restrict 256], const uint8_t s[1008])
# frame of 32 bytes at r15: arguments and saved values from 0
m_uniform:
	# uint64_t n = 0;
	# for (uint64_t t = 0, t_end = k; t < t_end; t++) {
	{load} xor eax, eax                          # 25600
	movq xmm15, qword ptr [r15 + 8]              # 25602 k
	movq rdx, xmm15                              # 25608
	cmp rdx, 0                                   # 25613
	jbe .L25731                                  # 25617
	{load} xor r14d, r14d                        # 25619
	movq xmm15, qword ptr [r15 + 16]             # 25622 a
	movq r13, xmm15                              # 25628
	movq xmm15, qword ptr [r15 + 24]             # 25633 s
	movq r12, xmm15                              # 25639
.L25644:
	#   uint32_t load24_r = p_load24(s + 3 * t);   [t=r14 s=r12]
	mov ecx, 3                                   # 25644
	imul rcx, r14                                # 25649
	lea rcx, [r12 + rcx]                         # 25653
	#     load24: return s[0] + ((uint32_t)s[1] << 8) + ((uint32_t)s[2] << 16);
	movzx esi, word ptr [rcx]                    # 25657
	movzx ecx, byte ptr [rcx + 2]                # 25660
	shl rcx, 16                                  # 25664
	{load} add rsi, rcx                          # 25668
	#   uint32_t z = load24_r & 0x7fffff;   [load24_r=rsi]
	and esi, 8388607                             # 25671
	#   if (z < 8380417 && n < 256) {   [z=rsi n=rax]
	cmp rsi, 8380417                             # 25677
	setb cl                                      # 25684
	movzx ecx, cl                                # 25687
	{load} cmp rax, 256                          # 25690
	setb dil                                     # 25697
	movzx edi, dil                               # 25701
	{load} and ecx, edi                          # 25705
	cmp rcx, 0                                   # 25707
	je .L25722                                   # 25711
	#     a[n] = z;   [a=r13 n=rax z=rsi]
	mov dword ptr [r13 + 4*rax], esi             # 25713 a
	#     n += 1;   [n=rax]
	add rax, 1                                   # 25718
.L25722:
	# }   [t=r14 t_end=rdx]
	add r14, 1                                   # 25722
	{load} cmp r14, rdx                          # 25726
	jb .L25644                                   # 25729
.L25731:
	# return n >> 8;   [n=rax]
	shr rax, 8                                   # 25731
	ret                                          # 25735
	.fill 24, 1, 204

# shake128_2(const uint8_t *m0, uint64_t m0_len, const uint8_t *m1, uint64_t m1_len, uint8_t *restrict out, uint64_t out_len)
# frame of 272 bytes at r15: arguments and saved values from 0, state from 64
m_shake128_2:
	pxor xmm0, xmm0                              # 25760
	lea rax, [r15 + 64]                          # 25764 &state
	lea rdx, [r15 + 272]                         # 25768 &next frame
.L25775:
	movdqu xmmword ptr [rax], xmm0               # 25775 zeros
	lea rax, [rax + 16]                          # 25779
	{load} cmp rax, rdx                          # 25783
	jb .L25775                                   # 25786
	# uint64_t pos = 0;
	# pos = p_sponge_absorb(pos, 168, state, m0, m0_len);   [pos=0]
	movq xmm15, qword ptr [r15]                  # 25788 io
	movq rax, xmm15                              # 25793
	mov qword ptr [r15 + 272], rax               # 25798 argument io
	{load} xor ecx, ecx                          # 25805
	mov qword ptr [r15 + 280], rcx               # 25807 argument p
	mov esi, 168                                 # 25814
	mov qword ptr [r15 + 288], rsi               # 25819 argument rate
	lea rdi, [r15 + 64]                          # 25826 &state
	mov qword ptr [r15 + 296], rdi               # 25830 argument a
	movq xmm15, qword ptr [r15 + 8]              # 25837 m0
	movq r8, xmm15                               # 25843
	mov qword ptr [r15 + 304], r8                # 25848 argument m
	movq xmm15, qword ptr [r15 + 16]             # 25855 m0_len
	movq r8, xmm15                               # 25861
	mov qword ptr [r15 + 312], r8                # 25866 argument m_len
	lea r15, [r15 + 272]                         # 25873
	call m_sponge_absorb                         # 25880
	lea r15, [r15 - 272]                         # 25885
	# pos = p_sponge_absorb(pos, 168, state, m1, m1_len);   [pos=rax]
	mov qword ptr [r15 + 280], rax               # 25892 argument p
	movq xmm15, qword ptr [r15]                  # 25899 io
	movq rax, xmm15                              # 25904
	mov qword ptr [r15 + 272], rax               # 25909 argument io
	mov edx, 168                                 # 25916
	mov qword ptr [r15 + 288], rdx               # 25921 argument rate
	lea rcx, [r15 + 64]                          # 25928 &state
	mov qword ptr [r15 + 296], rcx               # 25932 argument a
	movq xmm15, qword ptr [r15 + 24]             # 25939 m1
	movq rsi, xmm15                              # 25945
	mov qword ptr [r15 + 304], rsi               # 25950 argument m
	movq xmm15, qword ptr [r15 + 32]             # 25957 m1_len
	movq rsi, xmm15                              # 25963
	mov qword ptr [r15 + 312], rsi               # 25968 argument m_len
	lea r15, [r15 + 272]                         # 25975
	call m_sponge_absorb                         # 25982
	lea r15, [r15 - 272]                         # 25987
	# p_sponge_squeeze(pos, 168, 31, state, out, out_len);   [pos=rax]
	mov qword ptr [r15 + 280], rax               # 25994 argument p
	movq xmm15, qword ptr [r15]                  # 26001 io
	movq rax, xmm15                              # 26006
	mov qword ptr [r15 + 272], rax               # 26011 argument io
	mov eax, 168                                 # 26018
	mov qword ptr [r15 + 288], rax               # 26023 argument rate
	mov edx, 31                                  # 26030
	mov qword ptr [r15 + 296], rdx               # 26035 argument d
	lea rcx, [r15 + 64]                          # 26042 &state
	mov qword ptr [r15 + 304], rcx               # 26046 argument a
	movq xmm15, qword ptr [r15 + 40]             # 26053 out
	movq rsi, xmm15                              # 26059
	mov qword ptr [r15 + 312], rsi               # 26064 argument out
	movq xmm15, qword ptr [r15 + 48]             # 26071 out_len
	movq rsi, xmm15                              # 26077
	mov qword ptr [r15 + 320], rsi               # 26082 argument out_len
	lea r15, [r15 + 272]                         # 26089
	call m_sponge_squeeze                        # 26096
	lea r15, [r15 - 272]                         # 26101
	{load} xor eax, eax                          # 26108
	ret                                          # 26110
	.fill 17, 1, 204

# shake256_2(const uint8_t *m0, uint64_t m0_len, const uint8_t *m1, uint64_t m1_len, uint8_t *restrict out, uint64_t out_len)
# frame of 272 bytes at r15: arguments and saved values from 0, state from 64
m_shake256_2:
	pxor xmm0, xmm0                              # 26128
	lea rax, [r15 + 64]                          # 26132 &state
	lea rdx, [r15 + 272]                         # 26136 &next frame
.L26143:
	movdqu xmmword ptr [rax], xmm0               # 26143 zeros
	lea rax, [rax + 16]                          # 26147
	{load} cmp rax, rdx                          # 26151
	jb .L26143                                   # 26154
	# uint64_t pos = 0;
	# pos = p_sponge_absorb(pos, 136, state, m0, m0_len);   [pos=0]
	movq xmm15, qword ptr [r15]                  # 26156 io
	movq rax, xmm15                              # 26161
	mov qword ptr [r15 + 272], rax               # 26166 argument io
	{load} xor ecx, ecx                          # 26173
	mov qword ptr [r15 + 280], rcx               # 26175 argument p
	mov esi, 136                                 # 26182
	mov qword ptr [r15 + 288], rsi               # 26187 argument rate
	lea rdi, [r15 + 64]                          # 26194 &state
	mov qword ptr [r15 + 296], rdi               # 26198 argument a
	movq xmm15, qword ptr [r15 + 8]              # 26205 m0
	movq r8, xmm15                               # 26211
	mov qword ptr [r15 + 304], r8                # 26216 argument m
	movq xmm15, qword ptr [r15 + 16]             # 26223 m0_len
	movq r8, xmm15                               # 26229
	mov qword ptr [r15 + 312], r8                # 26234 argument m_len
	lea r15, [r15 + 272]                         # 26241
	call m_sponge_absorb                         # 26248
	lea r15, [r15 - 272]                         # 26253
	# pos = p_sponge_absorb(pos, 136, state, m1, m1_len);   [pos=rax]
	mov qword ptr [r15 + 280], rax               # 26260 argument p
	movq xmm15, qword ptr [r15]                  # 26267 io
	movq rax, xmm15                              # 26272
	mov qword ptr [r15 + 272], rax               # 26277 argument io
	mov edx, 136                                 # 26284
	mov qword ptr [r15 + 288], rdx               # 26289 argument rate
	lea rcx, [r15 + 64]                          # 26296 &state
	mov qword ptr [r15 + 296], rcx               # 26300 argument a
	movq xmm15, qword ptr [r15 + 24]             # 26307 m1
	movq rsi, xmm15                              # 26313
	mov qword ptr [r15 + 304], rsi               # 26318 argument m
	movq xmm15, qword ptr [r15 + 32]             # 26325 m1_len
	movq rsi, xmm15                              # 26331
	mov qword ptr [r15 + 312], rsi               # 26336 argument m_len
	lea r15, [r15 + 272]                         # 26343
	call m_sponge_absorb                         # 26350
	lea r15, [r15 - 272]                         # 26355
	# p_sponge_squeeze(pos, 136, 31, state, out, out_len);   [pos=rax]
	mov qword ptr [r15 + 280], rax               # 26362 argument p
	movq xmm15, qword ptr [r15]                  # 26369 io
	movq rax, xmm15                              # 26374
	mov qword ptr [r15 + 272], rax               # 26379 argument io
	mov eax, 136                                 # 26386
	mov qword ptr [r15 + 288], rax               # 26391 argument rate
	mov edx, 31                                  # 26398
	mov qword ptr [r15 + 296], rdx               # 26403 argument d
	lea rcx, [r15 + 64]                          # 26410 &state
	mov qword ptr [r15 + 304], rcx               # 26414 argument a
	movq xmm15, qword ptr [r15 + 40]             # 26421 out
	movq rsi, xmm15                              # 26427
	mov qword ptr [r15 + 312], rsi               # 26432 argument out
	movq xmm15, qword ptr [r15 + 48]             # 26439 out_len
	movq rsi, xmm15                              # 26445
	mov qword ptr [r15 + 320], rsi               # 26450 argument out_len
	lea r15, [r15 + 272]                         # 26457
	call m_sponge_squeeze                        # 26464
	lea r15, [r15 - 272]                         # 26469
	{load} xor eax, eax                          # 26476
	ret                                          # 26478
	.fill 17, 1, 204

# shake256_1(const uint8_t *m0, uint64_t m0_len, uint8_t *restrict out, uint64_t out_len)
# frame of 256 bytes at r15: arguments and saved values from 0, state from 48
m_shake256_1:
	pxor xmm0, xmm0                              # 26496
	lea rax, [r15 + 48]                          # 26500 &state
	lea rdx, [r15 + 256]                         # 26504 &next frame
.L26511:
	movdqu xmmword ptr [rax], xmm0               # 26511 zeros
	lea rax, [rax + 16]                          # 26515
	{load} cmp rax, rdx                          # 26519
	jb .L26511                                   # 26522
	# uint64_t pos = 0;
	# pos = p_sponge_absorb(pos, 136, state, m0, m0_len);   [pos=0]
	movq xmm15, qword ptr [r15]                  # 26524 io
	movq rax, xmm15                              # 26529
	mov qword ptr [r15 + 256], rax               # 26534 argument io
	{load} xor ecx, ecx                          # 26541
	mov qword ptr [r15 + 264], rcx               # 26543 argument p
	mov esi, 136                                 # 26550
	mov qword ptr [r15 + 272], rsi               # 26555 argument rate
	lea rdi, [r15 + 48]                          # 26562 &state
	mov qword ptr [r15 + 280], rdi               # 26566 argument a
	movq xmm15, qword ptr [r15 + 8]              # 26573 m0
	movq r8, xmm15                               # 26579
	mov qword ptr [r15 + 288], r8                # 26584 argument m
	movq xmm15, qword ptr [r15 + 16]             # 26591 m0_len
	movq r8, xmm15                               # 26597
	mov qword ptr [r15 + 296], r8                # 26602 argument m_len
	lea r15, [r15 + 256]                         # 26609
	call m_sponge_absorb                         # 26616
	lea r15, [r15 - 256]                         # 26621
	# p_sponge_squeeze(pos, 136, 31, state, out, out_len);   [pos=rax]
	mov qword ptr [r15 + 264], rax               # 26628 argument p
	movq xmm15, qword ptr [r15]                  # 26635 io
	movq rax, xmm15                              # 26640
	mov qword ptr [r15 + 256], rax               # 26645 argument io
	mov eax, 136                                 # 26652
	mov qword ptr [r15 + 272], rax               # 26657 argument rate
	mov edx, 31                                  # 26664
	mov qword ptr [r15 + 280], rdx               # 26669 argument d
	lea rcx, [r15 + 48]                          # 26676 &state
	mov qword ptr [r15 + 288], rcx               # 26680 argument a
	movq xmm15, qword ptr [r15 + 24]             # 26687 out
	movq rsi, xmm15                              # 26693
	mov qword ptr [r15 + 296], rsi               # 26698 argument out
	movq xmm15, qword ptr [r15 + 32]             # 26705 out_len
	movq rsi, xmm15                              # 26711
	mov qword ptr [r15 + 304], rsi               # 26716 argument out_len
	lea r15, [r15 + 256]                         # 26723
	call m_sponge_squeeze                        # 26730
	lea r15, [r15 - 256]                         # 26735
	{load} xor eax, eax                          # 26742
	ret                                          # 26744
	.fill 23, 1, 204

# shake256_3(const uint8_t *m0, uint64_t m0_len, const uint8_t *m1, uint64_t m1_len, const uint8_t *m2, uint64_t m2_len, uint8_t *restrict out, uint64_t out_len)
# frame of 288 bytes at r15: arguments and saved values from 0, state from 80
m_shake256_3:
	pxor xmm0, xmm0                              # 26768
	lea rax, [r15 + 80]                          # 26772 &state
	lea rdx, [r15 + 288]                         # 26776 &next frame
.L26783:
	movdqu xmmword ptr [rax], xmm0               # 26783 zeros
	lea rax, [rax + 16]                          # 26787
	{load} cmp rax, rdx                          # 26791
	jb .L26783                                   # 26794
	# uint64_t pos = 0;
	# pos = p_sponge_absorb(pos, 136, state, m0, m0_len);   [pos=0]
	movq xmm15, qword ptr [r15]                  # 26796 io
	movq rax, xmm15                              # 26801
	mov qword ptr [r15 + 288], rax               # 26806 argument io
	{load} xor ecx, ecx                          # 26813
	mov qword ptr [r15 + 296], rcx               # 26815 argument p
	mov esi, 136                                 # 26822
	mov qword ptr [r15 + 304], rsi               # 26827 argument rate
	lea rdi, [r15 + 80]                          # 26834 &state
	mov qword ptr [r15 + 312], rdi               # 26838 argument a
	movq xmm15, qword ptr [r15 + 8]              # 26845 m0
	movq r8, xmm15                               # 26851
	mov qword ptr [r15 + 320], r8                # 26856 argument m
	movq xmm15, qword ptr [r15 + 16]             # 26863 m0_len
	movq r8, xmm15                               # 26869
	mov qword ptr [r15 + 328], r8                # 26874 argument m_len
	lea r15, [r15 + 288]                         # 26881
	call m_sponge_absorb                         # 26888
	lea r15, [r15 - 288]                         # 26893
	# pos = p_sponge_absorb(pos, 136, state, m1, m1_len);   [pos=rax]
	mov qword ptr [r15 + 296], rax               # 26900 argument p
	movq xmm15, qword ptr [r15]                  # 26907 io
	movq rax, xmm15                              # 26912
	mov qword ptr [r15 + 288], rax               # 26917 argument io
	mov edx, 136                                 # 26924
	mov qword ptr [r15 + 304], rdx               # 26929 argument rate
	lea rcx, [r15 + 80]                          # 26936 &state
	mov qword ptr [r15 + 312], rcx               # 26940 argument a
	movq xmm15, qword ptr [r15 + 24]             # 26947 m1
	movq rsi, xmm15                              # 26953
	mov qword ptr [r15 + 320], rsi               # 26958 argument m
	movq xmm15, qword ptr [r15 + 32]             # 26965 m1_len
	movq rsi, xmm15                              # 26971
	mov qword ptr [r15 + 328], rsi               # 26976 argument m_len
	lea r15, [r15 + 288]                         # 26983
	call m_sponge_absorb                         # 26990
	lea r15, [r15 - 288]                         # 26995
	# pos = p_sponge_absorb(pos, 136, state, m2, m2_len);   [pos=rax]
	mov qword ptr [r15 + 296], rax               # 27002 argument p
	movq xmm15, qword ptr [r15]                  # 27009 io
	movq rax, xmm15                              # 27014
	mov qword ptr [r15 + 288], rax               # 27019 argument io
	mov edx, 136                                 # 27026
	mov qword ptr [r15 + 304], rdx               # 27031 argument rate
	lea rcx, [r15 + 80]                          # 27038 &state
	mov qword ptr [r15 + 312], rcx               # 27042 argument a
	movq xmm15, qword ptr [r15 + 40]             # 27049 m2
	movq rsi, xmm15                              # 27055
	mov qword ptr [r15 + 320], rsi               # 27060 argument m
	movq xmm15, qword ptr [r15 + 48]             # 27067 m2_len
	movq rsi, xmm15                              # 27073
	mov qword ptr [r15 + 328], rsi               # 27078 argument m_len
	lea r15, [r15 + 288]                         # 27085
	call m_sponge_absorb                         # 27092
	lea r15, [r15 - 288]                         # 27097
	# p_sponge_squeeze(pos, 136, 31, state, out, out_len);   [pos=rax]
	mov qword ptr [r15 + 296], rax               # 27104 argument p
	movq xmm15, qword ptr [r15]                  # 27111 io
	movq rax, xmm15                              # 27116
	mov qword ptr [r15 + 288], rax               # 27121 argument io
	mov eax, 136                                 # 27128
	mov qword ptr [r15 + 304], rax               # 27133 argument rate
	mov edx, 31                                  # 27140
	mov qword ptr [r15 + 312], rdx               # 27145 argument d
	lea rcx, [r15 + 80]                          # 27152 &state
	mov qword ptr [r15 + 320], rcx               # 27156 argument a
	movq xmm15, qword ptr [r15 + 56]             # 27163 out
	movq rsi, xmm15                              # 27169
	mov qword ptr [r15 + 328], rsi               # 27174 argument out
	movq xmm15, qword ptr [r15 + 64]             # 27181 out_len
	movq rsi, xmm15                              # 27187
	mov qword ptr [r15 + 336], rsi               # 27192 argument out_len
	lea r15, [r15 + 288]                         # 27199
	call m_sponge_squeeze                        # 27206
	lea r15, [r15 - 288]                         # 27211
	{load} xor eax, eax                          # 27218
	ret                                          # 27220
	.fill 27, 1, 204

# sponge_squeeze(uint64_t p, uint64_t rate, uint64_t d, uint64_t a[restrict 25], uint8_t *restrict out, uint64_t out_len)
# frame of 64 bytes at r15: arguments and saved values from 0
m_sponge_squeeze:
	# p_sponge_xor(p, d, a);
	#   sponge_xor: a[p >> 3] ^= (uint64_t)(uint8_t)b << (8 * (p & 7));
	movq xmm15, qword ptr [r15 + 8]              # 27248 p
	movq rax, xmm15                              # 27254
	shr rax, 3                                   # 27259
	movq xmm15, qword ptr [r15 + 8]              # 27263 p
	movq rdx, xmm15                              # 27269
	shr rdx, 3                                   # 27274
	movq xmm15, qword ptr [r15 + 32]             # 27278 sponge_squeeze.a
	movq rcx, xmm15                              # 27284
	mov rdx, qword ptr [rcx + 8*rdx]             # 27289 sponge_squeeze.a
	movq xmm15, qword ptr [r15 + 24]             # 27293 b
	movq rsi, xmm15                              # 27299
	movzx esi, sil                               # 27304
	movq xmm15, qword ptr [r15 + 8]              # 27308 p
	movq rdi, xmm15                              # 27314
	and rdi, 7                                   # 27319
	mov r8d, 8                                   # 27323
	imul r8, rdi                                 # 27329
	{load} mov rcx, r8                           # 27333
	shl rsi, cl                                  # 27336
	{load} xor rdx, rsi                          # 27339
	movq xmm15, qword ptr [r15 + 32]             # 27342 sponge_squeeze.a
	movq rcx, xmm15                              # 27348
	mov qword ptr [rcx + 8*rax], rdx             # 27353 sponge_squeeze.a
	# p_sponge_xor(rate - 1, 128, a);
	movq xmm15, qword ptr [r15 + 16]             # 27357 rate
	movq rax, xmm15                              # 27363
	sub rax, 1                                   # 27368
	#   sponge_xor: a[p >> 3] ^= (uint64_t)(uint8_t)b << (8 * (p & 7));   [p=rax sponge_squeeze.a=rcx b=128]
	{load} mov rdx, rax                          # 27372
	shr rdx, 3                                   # 27375
	{load} mov rsi, rax                          # 27379
	shr rsi, 3                                   # 27382
	mov rsi, qword ptr [rcx + 8*rsi]             # 27386 sponge_squeeze.a
	and rax, 7                                   # 27390
	mov edi, 8                                   # 27394
	imul rdi, rax                                # 27399
	{load} mov rcx, rdi                          # 27403
	mov eax, 128                                 # 27406
	shl rax, cl                                  # 27411
	{load} xor rsi, rax                          # 27414
	movq xmm15, qword ptr [r15 + 32]             # 27417 sponge_squeeze.a
	movq rax, xmm15                              # 27423
	mov qword ptr [rax + 8*rdx], rsi             # 27428 sponge_squeeze.a
	# uint64_t blocks = out_len / rate;
	movq xmm15, qword ptr [r15 + 16]             # 27432 rate
	movq rcx, xmm15                              # 27438
	movq xmm15, qword ptr [r15 + 48]             # 27443 out_len
	movq rax, xmm15                              # 27449
	{load} xor edx, edx                          # 27454
	div rcx                                      # 27456
	# for (uint64_t i = 0, i_end = blocks; i < i_end; i++) {   [blocks=rax]
	cmp rax, 0                                   # 27459
	jbe .L27697                                  # 27463
	mov qword ptr [r15 + 24], rax                # 27469 blocks
	{load} xor edx, edx                          # 27473
	mov qword ptr [r15 + 8], rdx                 # 27475 =0
	movq xmm15, qword ptr [r15]                  # 27479 io
	movq r14, xmm15                              # 27484
	movq xmm15, qword ptr [r15 + 32]             # 27489 a
	movq r13, xmm15                              # 27495
.L27500:
	#   p_keccak_f(a);   [a=r13 io=r14]
	mov qword ptr [r15 + 64], r14                # 27500 argument io
	mov qword ptr [r15 + 72], r13                # 27504 argument a
	lea r15, [r15 + 64]                          # 27508
	call m_keccak_f                              # 27512
	lea r15, [r15 - 64]                          # 27517
	#   p_sponge_read(out + rate * i, rate, a);
	movq xmm15, qword ptr [r15 + 16]             # 27521 rate
	movq rax, xmm15                              # 27527
	movq xmm15, qword ptr [r15 + 8]              # 27532 i
	movq rdx, xmm15                              # 27538
	imul rax, rdx                                # 27543
	movq xmm15, qword ptr [r15 + 40]             # 27547 out
	movq rcx, xmm15                              # 27553
	lea rax, [rcx + rax]                         # 27558
	mov qword ptr [r15 + 72], rax                # 27562 argument out
	movq xmm15, qword ptr [r15]                  # 27566 io
	movq rax, xmm15                              # 27571
	mov qword ptr [r15 + 64], rax                # 27576 argument io
	movq xmm15, qword ptr [r15 + 16]             # 27580 rate
	movq rsi, xmm15                              # 27586
	mov qword ptr [r15 + 80], rsi                # 27591 argument out_len
	movq xmm15, qword ptr [r15 + 32]             # 27595 a
	movq rdi, xmm15                              # 27601
	mov qword ptr [r15 + 88], rdi                # 27606 argument a
	lea r15, [r15 + 64]                          # 27610
	call m_sponge_read                           # 27614
	lea r15, [r15 - 64]                          # 27619
	# }
	movq xmm15, qword ptr [r15 + 8]              # 27623 i
	movq rax, xmm15                              # 27629
	add rax, 1                                   # 27634
	mov qword ptr [r15 + 8], rax                 # 27638 i
	movq xmm15, qword ptr [r15]                  # 27642 io
	movq r14, xmm15                              # 27647
	movq xmm15, qword ptr [r15 + 32]             # 27652 a
	movq r13, xmm15                              # 27658
	movq xmm15, qword ptr [r15 + 24]             # 27663 blocks
	movq rdx, xmm15                              # 27669
	{load} cmp rax, rdx                          # 27674
	jb .L27500                                   # 27677
	movq xmm15, qword ptr [r15 + 16]             # 27683 rate
	movq rcx, xmm15                              # 27689
	{load} mov rax, rdx                          # 27694
.L27697:
	# uint64_t rest = out_len % rate;   [rate=rcx]
	{load} mov rsi, rax                          # 27697
	movq xmm15, qword ptr [r15 + 48]             # 27700 out_len
	movq rax, xmm15                              # 27706
	{load} xor edx, edx                          # 27711
	div rcx                                      # 27713
	imul rax, rcx                                # 27716
	movq xmm15, qword ptr [r15 + 48]             # 27720 out_len
	movq rdx, xmm15                              # 27726
	{load} sub rdx, rax                          # 27731
	# if (rest != 0) {   [rest=rdx]
	cmp rdx, 0                                   # 27734
	je .L27896                                   # 27738
	#   p_keccak_f(a);
	mov qword ptr [r15 + 8], rdx                 # 27744 rest
	mov qword ptr [r15 + 24], rsi                # 27748 blocks
	movq xmm15, qword ptr [r15]                  # 27752 io
	movq rax, xmm15                              # 27757
	mov qword ptr [r15 + 64], rax                # 27762 argument io
	movq xmm15, qword ptr [r15 + 32]             # 27766 a
	movq rdi, xmm15                              # 27772
	mov qword ptr [r15 + 72], rdi                # 27777 argument a
	lea r15, [r15 + 64]                          # 27781
	call m_keccak_f                              # 27785
	lea r15, [r15 - 64]                          # 27790
	#   p_sponge_read(out + rate * blocks, rest, a);
	movq xmm15, qword ptr [r15 + 16]             # 27794 rate
	movq rax, xmm15                              # 27800
	movq xmm15, qword ptr [r15 + 24]             # 27805 blocks
	movq rdx, xmm15                              # 27811
	imul rax, rdx                                # 27816
	movq xmm15, qword ptr [r15 + 40]             # 27820 out
	movq rdx, xmm15                              # 27826
	lea rax, [rdx + rax]                         # 27831
	mov qword ptr [r15 + 72], rax                # 27835 argument out
	movq xmm15, qword ptr [r15]                  # 27839 io
	movq rax, xmm15                              # 27844
	mov qword ptr [r15 + 64], rax                # 27849 argument io
	movq xmm15, qword ptr [r15 + 8]              # 27853 rest
	movq rax, xmm15                              # 27859
	mov qword ptr [r15 + 80], rax                # 27864 argument out_len
	movq xmm15, qword ptr [r15 + 32]             # 27868 a
	movq rax, xmm15                              # 27874
	mov qword ptr [r15 + 88], rax                # 27879 argument a
	lea r15, [r15 + 64]                          # 27883
	call m_sponge_read                           # 27887
	lea r15, [r15 - 64]                          # 27892
.L27896:
	{load} xor eax, eax                          # 27896
	ret                                          # 27898
	.fill 21, 1, 204

# sponge_read(uint8_t *restrict out, uint64_t out_len, const uint64_t a[25])
# frame of 32 bytes at r15: arguments and saved values from 0
m_sponge_read:
	# for (uint64_t i = 0, i_end = out_len >> 3; i < i_end; i++) {
	movq xmm15, qword ptr [r15 + 16]             # 27920 out_len
	movq rax, xmm15                              # 27926
	shr rax, 3                                   # 27931
	cmp rax, 0                                   # 27935
	jbe .L28107                                  # 27939
	{load} xor r14d, r14d                        # 27945
	movq xmm15, qword ptr [r15 + 8]              # 27948 out
	movq r13, xmm15                              # 27954
	movq xmm15, qword ptr [r15 + 24]             # 27959 a
	movq r12, xmm15                              # 27965
.L27970:
	#   p_store_lane(a[i], out + 8 * i);   [a=r12 i=r14 out=r13]
	mov rdx, qword ptr [r12 + 8*r14]             # 27970 a
	mov ecx, 8                                   # 27974
	imul rcx, r14                                # 27979
	lea rcx, [r13 + rcx]                         # 27983
	#     store_lane: out[0] = (uint8_t)v;   [v=rdx]
	movzx esi, dl                                # 27988
	mov byte ptr [rcx], sil                      # 27991
	#     store_lane: out[1] = (uint8_t)(v >> 8);   [v=rdx]
	{load} mov rsi, rdx                          # 27994
	shr rsi, 8                                   # 27997
	movzx esi, sil                               # 28001
	mov byte ptr [rcx + 1], sil                  # 28005
	#     store_lane: out[2] = (uint8_t)(v >> 16);   [v=rdx]
	{load} mov rsi, rdx                          # 28009
	shr rsi, 16                                  # 28012
	movzx esi, sil                               # 28016
	mov byte ptr [rcx + 2], sil                  # 28020
	#     store_lane: out[3] = (uint8_t)(v >> 24);   [v=rdx]
	{load} mov rsi, rdx                          # 28024
	shr rsi, 24                                  # 28027
	movzx esi, sil                               # 28031
	mov byte ptr [rcx + 3], sil                  # 28035
	#     store_lane: out[4] = (uint8_t)(v >> 32);   [v=rdx]
	{load} mov rsi, rdx                          # 28039
	shr rsi, 32                                  # 28042
	movzx esi, sil                               # 28046
	mov byte ptr [rcx + 4], sil                  # 28050
	#     store_lane: out[5] = (uint8_t)(v >> 40);   [v=rdx]
	{load} mov rsi, rdx                          # 28054
	shr rsi, 40                                  # 28057
	movzx esi, sil                               # 28061
	mov byte ptr [rcx + 5], sil                  # 28065
	#     store_lane: out[6] = (uint8_t)(v >> 48);   [v=rdx]
	{load} mov rsi, rdx                          # 28069
	shr rsi, 48                                  # 28072
	movzx esi, sil                               # 28076
	mov byte ptr [rcx + 6], sil                  # 28080
	#     store_lane: out[7] = (uint8_t)(v >> 56);   [v=rdx]
	shr rdx, 56                                  # 28084
	movzx edx, dl                                # 28088
	mov byte ptr [rcx + 7], dl                   # 28091
	# }   [i=r14 i_end=rax]
	add r14, 1                                   # 28094
	{load} cmp r14, rax                          # 28098
	jb .L27970                                   # 28101
.L28107:
	# for (uint64_t j = out_len - (out_len & 7); j < out_len; j++) {
	movq xmm15, qword ptr [r15 + 16]             # 28107 out_len
	movq rax, xmm15                              # 28113
	and rax, 7                                   # 28118
	movq xmm15, qword ptr [r15 + 16]             # 28122 out_len
	movq rdx, xmm15                              # 28128
	{load} sub rdx, rax                          # 28133
	movq xmm15, qword ptr [r15 + 16]             # 28136 out_len
	movq rax, xmm15                              # 28142
	{load} cmp rdx, rax                          # 28147
	jae .L28228                                  # 28150
	movq xmm15, qword ptr [r15 + 8]              # 28152 out
	movq r14, xmm15                              # 28158
	movq xmm15, qword ptr [r15 + 24]             # 28163 a
	movq r13, xmm15                              # 28169
.L28174:
	#   out[j] = (uint8_t)(a[j >> 3] >> (8 * (j & 7)));   [j=rdx a=r13 out=r14]
	{load} mov rcx, rdx                          # 28174
	shr rcx, 3                                   # 28177
	mov rcx, qword ptr [r13 + 8*rcx]             # 28181 a
	{load} mov rsi, rdx                          # 28186
	and rsi, 7                                   # 28189
	mov edi, 8                                   # 28193
	imul rdi, rsi                                # 28198
	{load} mov rsi, rcx                          # 28202
	{load} mov rcx, rdi                          # 28205
	shr rsi, cl                                  # 28208
	movzx esi, sil                               # 28211
	mov byte ptr [r14 + rdx], sil                # 28215 out
	# }   [j=rdx]
	add rdx, 1                                   # 28219
	{load} cmp rdx, rax                          # 28223
	jb .L28174                                   # 28226
.L28228:
	{load} xor eax, eax                          # 28228
	ret                                          # 28230
	.fill 25, 1, 204

# sponge_absorb(uint64_t p, uint64_t rate, uint64_t a[restrict 25], const uint8_t *m, uint64_t m_len)
# frame of 48 bytes at r15: arguments and saved values from 0
m_sponge_absorb:
	# uint64_t pos = p;
	# for (uint64_t i = 0; i < m_len; i++) {
	movq xmm15, qword ptr [r15 + 40]             # 28256 m_len
	movq rax, xmm15                              # 28262
	cmp rax, 0                                   # 28267
	jbe .L28512                                  # 28271
	movq xmm15, qword ptr [r15 + 8]              # 28277 p
	movq r14, xmm15                              # 28283
	{load} xor r13d, r13d                        # 28288
	movq xmm15, qword ptr [r15]                  # 28291 io
	movq r12, xmm15                              # 28296
	movq xmm15, qword ptr [r15 + 16]             # 28301 rate
	movq rbx, xmm15                              # 28307
	movq xmm15, qword ptr [r15 + 24]             # 28312 a
	movq r11, xmm15                              # 28318
	movq xmm15, qword ptr [r15 + 32]             # 28323 m
	movq r10, xmm15                              # 28329
.L28334:
	#   p_sponge_xor(pos, m[i], a);   [m=r10 i=r13 pos=r14]
	movzx edx, byte ptr [r10 + r13]              # 28334 m
	#     sponge_xor: a[p >> 3] ^= (uint64_t)(uint8_t)b << (8 * (p & 7));   [p=r14 sponge_absorb.a=r11 b=rdx]
	{load} mov rcx, r14                          # 28339
	shr rcx, 3                                   # 28342
	{load} mov rsi, r14                          # 28346
	shr rsi, 3                                   # 28349
	mov rsi, qword ptr [r11 + 8*rsi]             # 28353 sponge_absorb.a
	movzx edx, dl                                # 28357
	{load} mov rdi, r14                          # 28360
	and rdi, 7                                   # 28363
	mov r8d, 8                                   # 28367
	imul r8, rdi                                 # 28373
	{load} mov rdi, rcx                          # 28377
	{load} mov rcx, r8                           # 28380
	shl rdx, cl                                  # 28383
	{load} xor rsi, rdx                          # 28386
	mov qword ptr [r11 + 8*rdi], rsi             # 28389 sponge_absorb.a
	#   pos += 1;   [pos=r14]
	add r14, 1                                   # 28393
	#   if (pos == rate) {   [pos=r14 rate=rbx]
	{load} cmp r14, rbx                          # 28397
	jne .L28495                                  # 28400
	#     p_keccak_f(a);   [a=r11 io=r12]
	mov qword ptr [r15 + 8], r13                 # 28402 i
	mov qword ptr [r15 + 48], r12                # 28406 argument io
	mov qword ptr [r15 + 56], r11                # 28410 argument a
	lea r15, [r15 + 48]                          # 28414
	call m_keccak_f                              # 28418
	lea r15, [r15 - 48]                          # 28423
	#     pos = 0;
	movq xmm15, qword ptr [r15]                  # 28427 io
	movq r12, xmm15                              # 28432
	movq xmm15, qword ptr [r15 + 16]             # 28437 rate
	movq rbx, xmm15                              # 28443
	{load} xor r14d, r14d                        # 28448
	movq xmm15, qword ptr [r15 + 24]             # 28451 a
	movq r11, xmm15                              # 28457
	movq xmm15, qword ptr [r15 + 32]             # 28462 m
	movq r10, xmm15                              # 28468
	movq xmm15, qword ptr [r15 + 8]              # 28473 i
	movq r13, xmm15                              # 28479
	movq xmm15, qword ptr [r15 + 40]             # 28484
	movq rax, xmm15                              # 28490
.L28495:
	# }   [i=r13]
	add r13, 1                                   # 28495
	{load} cmp r13, rax                          # 28499
	jb .L28334                                   # 28502
	mov qword ptr [r15 + 8], r14                 # 28508 pos
.L28512:
	# return pos;
	movq xmm15, qword ptr [r15 + 8]              # 28512 pos
	movq rax, xmm15                              # 28518
	ret                                          # 28523
	.fill 20, 1, 204

# keccak_f(uint64_t a[restrict 25])
# frame of 368 bytes at r15: arguments and saved values from 0
m_keccak_f:
	# uint64_t a0 = a[0];
	movq xmm15, qword ptr [r15 + 8]              # 28544 a
	movq rax, xmm15                              # 28550
	mov rdx, qword ptr [rax]                     # 28555 a
	# uint64_t a1 = a[1];   [a=rax]
	mov rcx, qword ptr [rax + 8]                 # 28558 a+8
	# uint64_t a2 = a[2];   [a=rax]
	mov rsi, qword ptr [rax + 16]                # 28562 a+16
	# uint64_t a3 = a[3];   [a=rax]
	mov rdi, qword ptr [rax + 24]                # 28566 a+24
	# uint64_t a4 = a[4];   [a=rax]
	mov r8, qword ptr [rax + 32]                 # 28570 a+32
	# uint64_t a5 = a[5];   [a=rax]
	mov r9, qword ptr [rax + 40]                 # 28574 a+40
	# uint64_t a6 = a[6];   [a=rax]
	mov r10, qword ptr [rax + 48]                # 28578 a+48
	# uint64_t a7 = a[7];   [a=rax]
	mov r11, qword ptr [rax + 56]                # 28582 a+56
	# uint64_t a8 = a[8];   [a=rax]
	mov rbx, qword ptr [rax + 64]                # 28586 a+64
	# uint64_t a9 = a[9];   [a=rax]
	mov r12, qword ptr [rax + 72]                # 28590 a+72
	# uint64_t a10 = a[10];   [a=rax]
	mov r13, qword ptr [rax + 80]                # 28594 a+80
	# uint64_t a11 = a[11];   [a=rax]
	mov r14, qword ptr [rax + 88]                # 28598 a+88
	# uint64_t a12 = a[12];   [a=rax]
	mov qword ptr [r15], r8                      # 28602 a4
	mov r8, qword ptr [rax + 96]                 # 28605 a+96
	# uint64_t a13 = a[13];   [a=rax]
	mov qword ptr [r15 + 16], r12                # 28609 a9
	mov r12, qword ptr [rax + 104]               # 28613 a+104
	# uint64_t a14 = a[14];   [a=rax]
	mov qword ptr [r15 + 24], r12                # 28617 a13
	mov r12, qword ptr [rax + 112]               # 28621 a+112
	# uint64_t a15 = a[15];   [a=rax]
	mov qword ptr [r15 + 32], r12                # 28625 a14
	mov r12, qword ptr [rax + 120]               # 28629 a+120
	# uint64_t a16 = a[16];   [a=rax]
	mov qword ptr [r15 + 40], rdi                # 28633 a3
	mov rdi, qword ptr [rax + 128]               # 28637 a+128
	# uint64_t a17 = a[17];   [a=rax]
	mov qword ptr [r15 + 48], rbx                # 28644 a8
	mov rbx, qword ptr [rax + 136]               # 28648 a+136
	# uint64_t a18 = a[18];   [a=rax]
	mov qword ptr [r15 + 56], rbx                # 28655 a17
	mov rbx, qword ptr [rax + 144]               # 28659 a+144
	# uint64_t a19 = a[19];   [a=rax]
	mov qword ptr [r15 + 64], rbx                # 28666 a18
	mov rbx, qword ptr [rax + 152]               # 28670 a+152
	# uint64_t a20 = a[20];   [a=rax]
	mov qword ptr [r15 + 72], rbx                # 28677 a19
	mov rbx, qword ptr [rax + 160]               # 28681 a+160
	# uint64_t a21 = a[21];   [a=rax]
	mov qword ptr [r15 + 80], r8                 # 28688 a12
	mov r8, qword ptr [rax + 168]                # 28692 a+168
	# uint64_t a22 = a[22];   [a=rax]
	mov qword ptr [r15 + 88], rsi                # 28699 a2
	mov rsi, qword ptr [rax + 176]               # 28703 a+176
	# uint64_t a23 = a[23];   [a=rax]
	mov qword ptr [r15 + 96], rsi                # 28710 a22
	mov rsi, qword ptr [rax + 184]               # 28714 a+184
	# uint64_t a24 = a[24];   [a=rax]
	mov rax, qword ptr [rax + 192]               # 28721 a+192
	# for (uint64_t r = 0; r < 12; r++) {
	mov qword ptr [r15 + 104], rdx               # 28728 a0
	mov qword ptr [r15 + 112], r9                # 28732 a5
	mov qword ptr [r15 + 120], r10               # 28736 a6
	mov qword ptr [r15 + 128], r11               # 28740 a7
	mov qword ptr [r15 + 136], r13               # 28747 a10
	mov qword ptr [r15 + 144], r14               # 28754 a11
	mov qword ptr [r15 + 152], r12               # 28761 a15
	mov qword ptr [r15 + 160], rdi               # 28768 a16
	mov qword ptr [r15 + 168], rbx               # 28775 a20
	mov qword ptr [r15 + 176], r8                # 28782 a21
	mov qword ptr [r15 + 184], rsi               # 28789 a23
	mov qword ptr [r15 + 192], rax               # 28796 a24
	mov r14, qword ptr [r15 + 24]                # 28803 a13
	{load} xor r13d, r13d                        # 28807
.L28810:
	#   uint64_t c0 = a0 ^ a5 ^ a10 ^ a15 ^ a20;
	mov rax, qword ptr [r15 + 104]               # 28810 a0
	mov rdx, qword ptr [r15 + 112]               # 28814 a5
	{load} xor rax, rdx                          # 28818
	mov rsi, qword ptr [r15 + 136]               # 28821 a10
	{load} xor rax, rsi                          # 28828
	mov rdi, qword ptr [r15 + 152]               # 28831 a15
	{load} xor rax, rdi                          # 28838
	mov r8, qword ptr [r15 + 168]                # 28841 a20
	{load} xor rax, r8                           # 28848
	#   uint64_t c1 = a1 ^ a6 ^ a11 ^ a16 ^ a21;   [a1=rcx]
	{load} mov r9, rcx                           # 28851
	mov r10, qword ptr [r15 + 120]               # 28854 a6
	{load} xor r9, r10                           # 28858
	mov r11, qword ptr [r15 + 144]               # 28861 a11
	{load} xor r9, r11                           # 28868
	mov rbx, qword ptr [r15 + 160]               # 28871 a16
	{load} xor r9, rbx                           # 28878
	mov r12, qword ptr [r15 + 176]               # 28881 a21
	{load} xor r9, r12                           # 28888
	#   uint64_t c2 = a2 ^ a7 ^ a12 ^ a17 ^ a22;
	mov r12, qword ptr [r15 + 88]                # 28891 a2
	xor r12, qword ptr [r15 + 128]               # 28895 a7
	xor r12, qword ptr [r15 + 80]                # 28902 a12
	xor r12, qword ptr [r15 + 56]                # 28906 a17
	xor r12, qword ptr [r15 + 96]                # 28910 a22
	#   uint64_t c3 = a3 ^ a8 ^ a13 ^ a18 ^ a23;   [a13=r14]
	mov rdi, qword ptr [r15 + 40]                # 28914 a3
	xor rdi, qword ptr [r15 + 48]                # 28918 a8
	{load} xor rdi, r14                          # 28922
	xor rdi, qword ptr [r15 + 64]                # 28925 a18
	xor rdi, qword ptr [r15 + 184]               # 28929 a23
	#   uint64_t c4 = a4 ^ a9 ^ a14 ^ a19 ^ a24;
	mov r11, qword ptr [r15]                     # 28936 a4
	xor r11, qword ptr [r15 + 16]                # 28939 a9
	xor r11, qword ptr [r15 + 32]                # 28943 a14
	xor r11, qword ptr [r15 + 72]                # 28947 a19
	xor r11, qword ptr [r15 + 192]               # 28951 a24
	#   uint64_t d0 = c4 ^ rotl64(c1, 1);   [c1=r9 c4=r11]
	{load} mov rdx, r9                           # 28958
	rol rdx, offset one                          # 28961
	{load} xor rdx, r11                          # 28965
	#   uint64_t d1 = c0 ^ rotl64(c2, 1);   [c2=r12 c0=rax]
	{load} mov r8, r12                           # 28968
	rol r8, offset one                           # 28971
	{load} xor r8, rax                           # 28975
	#   uint64_t d2 = c1 ^ rotl64(c3, 1);   [c3=rdi c1=r9]
	mov qword ptr [r15 + 24], r14                # 28978 a13
	{load} mov r14, rdi                          # 28982
	rol r14, offset one                          # 28985
	{load} xor r9, r14                           # 28989
	#   uint64_t d3 = c2 ^ rotl64(c4, 1);   [c4=r11 c2=r12]
	rol r11, offset one                          # 28992
	{load} xor r12, r11                          # 28996
	#   uint64_t d4 = c3 ^ rotl64(c0, 1);   [c0=rax c3=rdi]
	rol rax, offset one                          # 28999
	{load} xor rdi, rax                          # 29003
	#   uint64_t b0 = rotl64(a0 ^ d0, 0);   [d0=rdx]
	mov rax, qword ptr [r15 + 104]               # 29006 a0
	{load} xor rax, rdx                          # 29010
	#   uint64_t b1 = rotl64(a6 ^ d1, 44);   [a6=r10 d1=r8]
	{load} xor r10, r8                           # 29013
	rol r10, 44                                  # 29016
	#   uint64_t b2 = rotl64(a12 ^ d2, 43);   [d2=r9]
	mov r11, qword ptr [r15 + 80]                # 29020 a12
	{load} xor r11, r9                           # 29024
	rol r11, 43                                  # 29027
	#   uint64_t b3 = rotl64(a18 ^ d3, 21);   [d3=r12]
	mov r14, qword ptr [r15 + 64]                # 29031 a18
	{load} xor r14, r12                          # 29035
	rol r14, 21                                  # 29038
	#   uint64_t b4 = rotl64(a24 ^ d4, 14);   [d4=rdi]
	mov qword ptr [r15 + 200], rcx               # 29042 a1
	mov rcx, qword ptr [r15 + 192]               # 29049 a24
	{load} xor rcx, rdi                          # 29056
	rol rcx, 14                                  # 29059
	#   uint64_t e0 = b0 ^ (~b1 & b2) ^ p_keccak_rc[2 * r];   [b1=r10 b2=r11 b0=rax r=r13]
	{load} mov rbx, r10                          # 29063
	not rbx                                      # 29066
	{load} and rbx, r11                          # 29069
	{load} xor rbx, rax                          # 29072
	mov esi, 2                                   # 29075
	imul rsi, r13                                # 29080
	mov qword ptr [r15 + 208], r13               # 29084 r
	lea r13, [rip + m_keccak_rc]                 # 29091
	mov rsi, qword ptr [r13 + 8*rsi]             # 29098 keccak_rc
	{load} xor rbx, rsi                          # 29103
	#   uint64_t e1 = b1 ^ (~b2 & b3);   [b2=r11 b3=r14 b1=r10]
	{load} mov rsi, r11                          # 29106
	not rsi                                      # 29109
	{load} and rsi, r14                          # 29112
	{load} xor rsi, r10                          # 29115
	#   uint64_t e2 = b2 ^ (~b3 & b4);   [b3=r14 b4=rcx b2=r11]
	{load} mov r13, r14                          # 29118
	not r13                                      # 29121
	{load} and r13, rcx                          # 29124
	{load} xor r11, r13                          # 29127
	#   uint64_t e3 = b3 ^ (~b4 & b0);   [b4=rcx b0=rax b3=r14]
	{load} mov r13, rcx                          # 29130
	not r13                                      # 29133
	{load} and r13, rax                          # 29136
	{load} xor r14, r13                          # 29139
	#   uint64_t e4 = b4 ^ (~b0 & b1);   [b0=rax b1=r10 b4=rcx]
	not rax                                      # 29142
	{load} and rax, r10                          # 29145
	{load} xor rcx, rax                          # 29148
	#   uint64_t b5 = rotl64(a3 ^ d3, 28);   [d3=r12]
	mov rax, qword ptr [r15 + 40]                # 29151 a3
	{load} xor rax, r12                          # 29155
	rol rax, 28                                  # 29158
	#   uint64_t b6 = rotl64(a9 ^ d4, 20);   [d4=rdi]
	mov r10, qword ptr [r15 + 16]                # 29162 a9
	{load} xor r10, rdi                          # 29166
	rol r10, 20                                  # 29169
	#   uint64_t b7 = rotl64(a10 ^ d0, 3);   [d0=rdx]
	mov r13, qword ptr [r15 + 136]               # 29173 a10
	{load} xor r13, rdx                          # 29180
	rol r13, 3                                   # 29183
	#   uint64_t b8 = rotl64(a16 ^ d1, 45);   [d1=r8]
	mov qword ptr [r15 + 216], rcx               # 29187 e4
	mov rcx, qword ptr [r15 + 160]               # 29194 a16
	{load} xor rcx, r8                           # 29201
	rol rcx, 45                                  # 29204
	#   uint64_t b9 = rotl64(a22 ^ d2, 61);   [d2=r9]
	mov qword ptr [r15 + 224], r14               # 29208 e3
	mov r14, qword ptr [r15 + 96]                # 29215 a22
	{load} xor r14, r9                           # 29219
	rol r14, 61                                  # 29222
	#   uint64_t e5 = b5 ^ (~b6 & b7);   [b6=r10 b7=r13 b5=rax]
	mov qword ptr [r15 + 232], r11               # 29226 e2
	{load} mov r11, r10                          # 29233
	not r11                                      # 29236
	{load} and r11, r13                          # 29239
	{load} xor r11, rax                          # 29242
	#   uint64_t e6 = b6 ^ (~b7 & b8);   [b7=r13 b8=rcx b6=r10]
	mov qword ptr [r15 + 240], rsi               # 29245 e1
	{load} mov rsi, r13                          # 29252
	not rsi                                      # 29255
	{load} and rsi, rcx                          # 29258
	{load} xor rsi, r10                          # 29261
	#   uint64_t e7 = b7 ^ (~b8 & b9);   [b8=rcx b9=r14 b7=r13]
	mov qword ptr [r15 + 248], rsi               # 29264 e6
	{load} mov rsi, rcx                          # 29271
	not rsi                                      # 29274
	{load} and rsi, r14                          # 29277
	{load} xor r13, rsi                          # 29280
	#   uint64_t e8 = b8 ^ (~b9 & b5);   [b9=r14 b5=rax b8=rcx]
	{load} mov rsi, r14                          # 29283
	not rsi                                      # 29286
	{load} and rsi, rax                          # 29289
	{load} xor rcx, rsi                          # 29292
	#   uint64_t e9 = b9 ^ (~b5 & b6);   [b5=rax b6=r10 b9=r14]
	not rax                                      # 29295
	{load} and rax, r10                          # 29298
	{load} xor r14, rax                          # 29301
	#   uint64_t b10 = rotl64(a1 ^ d1, 1);   [d1=r8]
	mov rax, qword ptr [r15 + 200]               # 29304 a1
	{load} xor rax, r8                           # 29311
	rol rax, offset one                          # 29314
	#   uint64_t b11 = rotl64(a7 ^ d2, 6);   [d2=r9]
	mov rsi, qword ptr [r15 + 128]               # 29318 a7
	{load} xor rsi, r9                           # 29325
	rol rsi, 6                                   # 29328
	#   uint64_t b12 = rotl64(a13 ^ d3, 25);   [d3=r12]
	mov r10, qword ptr [r15 + 24]                # 29332 a13
	{load} xor r10, r12                          # 29336
	rol r10, 25                                  # 29339
	#   uint64_t b13 = rotl64(a19 ^ d4, 8);   [d4=rdi]
	mov qword ptr [r15 + 24], r14                # 29343 e9
	mov r14, qword ptr [r15 + 72]                # 29347 a19
	{load} xor r14, rdi                          # 29351
	rol r14, 8                                   # 29354
	#   uint64_t b14 = rotl64(a20 ^ d0, 18);   [d0=rdx]
	mov qword ptr [r15 + 200], rcx               # 29358 e8
	mov rcx, qword ptr [r15 + 168]               # 29365 a20
	{load} xor rcx, rdx                          # 29372
	rol rcx, 18                                  # 29375
	#   uint64_t e10 = b10 ^ (~b11 & b12);   [b11=rsi b12=r10 b10=rax]
	mov qword ptr [r15 + 256], r13               # 29379 e7
	{load} mov r13, rsi                          # 29386
	not r13                                      # 29389
	{load} and r13, r10                          # 29392
	{load} xor r13, rax                          # 29395
	#   uint64_t e11 = b11 ^ (~b12 & b13);   [b12=r10 b13=r14 b11=rsi]
	mov qword ptr [r15 + 264], r13               # 29398 e10
	{load} mov r13, r10                          # 29405
	not r13                                      # 29408
	{load} and r13, r14                          # 29411
	{load} xor r13, rsi                          # 29414
	#   uint64_t e12 = b12 ^ (~b13 & b14);   [b13=r14 b14=rcx b12=r10]
	mov qword ptr [r15 + 272], r13               # 29417 e11
	{load} mov r13, r14                          # 29424
	not r13                                      # 29427
	{load} and r13, rcx                          # 29430
	{load} xor r10, r13                          # 29433
	#   uint64_t e13 = b13 ^ (~b14 & b10);   [b14=rcx b10=rax b13=r14]
	{load} mov r13, rcx                          # 29436
	not r13                                      # 29439
	{load} and r13, rax                          # 29442
	{load} xor r14, r13                          # 29445
	#   uint64_t e14 = b14 ^ (~b10 & b11);   [b10=rax b11=rsi b14=rcx]
	not rax                                      # 29448
	{load} and rax, rsi                          # 29451
	{load} xor rcx, rax                          # 29454
	#   uint64_t b15 = rotl64(a4 ^ d4, 27);   [d4=rdi]
	mov rax, qword ptr [r15]                     # 29457 a4
	{load} xor rax, rdi                          # 29460
	rol rax, 27                                  # 29463
	#   uint64_t b16 = rotl64(a5 ^ d0, 36);   [d0=rdx]
	mov rsi, qword ptr [r15 + 112]               # 29467 a5
	{load} xor rsi, rdx                          # 29471
	rol rsi, 36                                  # 29474
	#   uint64_t b17 = rotl64(a11 ^ d1, 10);   [d1=r8]
	mov r13, qword ptr [r15 + 144]               # 29478 a11
	{load} xor r13, r8                           # 29485
	rol r13, 10                                  # 29488
	#   uint64_t b18 = rotl64(a17 ^ d2, 15);   [d2=r9]
	mov qword ptr [r15 + 280], rcx               # 29492 e14
	mov rcx, qword ptr [r15 + 56]                # 29499 a17
	{load} xor rcx, r9                           # 29503
	rol rcx, 15                                  # 29506
	#   uint64_t b19 = rotl64(a23 ^ d3, 56);   [d3=r12]
	mov qword ptr [r15 + 288], r14               # 29510 e13
	mov r14, qword ptr [r15 + 184]               # 29517 a23
	{load} xor r14, r12                          # 29524
	rol r14, 56                                  # 29527
	#   uint64_t e15 = b15 ^ (~b16 & b17);   [b16=rsi b17=r13 b15=rax]
	mov qword ptr [r15 + 296], r10               # 29531 e12
	{load} mov r10, rsi                          # 29538
	not r10                                      # 29541
	{load} and r10, r13                          # 29544
	{load} xor r10, rax                          # 29547
	#   uint64_t e16 = b16 ^ (~b17 & b18);   [b17=r13 b18=rcx b16=rsi]
	mov qword ptr [r15 + 304], r10               # 29550 e15
	{load} mov r10, r13                          # 29557
	not r10                                      # 29560
	{load} and r10, rcx                          # 29563
	{load} xor r10, rsi                          # 29566
	#   uint64_t e17 = b17 ^ (~b18 & b19);   [b18=rcx b19=r14 b17=r13]
	mov qword ptr [r15 + 312], r10               # 29569 e16
	{load} mov r10, rcx                          # 29576
	not r10                                      # 29579
	{load} and r10, r14                          # 29582
	{load} xor r13, r10                          # 29585
	#   uint64_t e18 = b18 ^ (~b19 & b15);   [b19=r14 b15=rax b18=rcx]
	{load} mov r10, r14                          # 29588
	not r10                                      # 29591
	{load} and r10, rax                          # 29594
	{load} xor rcx, r10                          # 29597
	#   uint64_t e19 = b19 ^ (~b15 & b16);   [b15=rax b16=rsi b19=r14]
	not rax                                      # 29600
	{load} and rax, rsi                          # 29603
	{load} xor r14, rax                          # 29606
	#   uint64_t b20 = rotl64(a2 ^ d2, 62);   [d2=r9]
	xor r9, qword ptr [r15 + 88]                 # 29609 a2
	rol r9, 62                                   # 29613
	#   uint64_t b21 = rotl64(a8 ^ d3, 55);   [d3=r12]
	xor r12, qword ptr [r15 + 48]                # 29617 a8
	rol r12, 55                                  # 29621
	#   uint64_t b22 = rotl64(a14 ^ d4, 39);   [d4=rdi]
	xor rdi, qword ptr [r15 + 32]                # 29625 a14
	rol rdi, 39                                  # 29629
	#   uint64_t b23 = rotl64(a15 ^ d0, 41);   [d0=rdx]
	xor rdx, qword ptr [r15 + 152]               # 29633 a15
	rol rdx, 41                                  # 29640
	#   uint64_t b24 = rotl64(a21 ^ d1, 2);   [d1=r8]
	xor r8, qword ptr [r15 + 176]                # 29644 a21
	rol r8, 2                                    # 29651
	#   uint64_t e20 = b20 ^ (~b21 & b22);   [b21=r12 b22=rdi b20=r9]
	{load} mov rax, r12                          # 29655
	not rax                                      # 29658
	{load} and rax, rdi                          # 29661
	{load} xor rax, r9                           # 29664
	#   uint64_t e21 = b21 ^ (~b22 & b23);   [b22=rdi b23=rdx b21=r12]
	{load} mov rsi, rdi                          # 29667
	not rsi                                      # 29670
	{load} and rsi, rdx                          # 29673
	{load} xor rsi, r12                          # 29676
	#   uint64_t e22 = b22 ^ (~b23 & b24);   [b23=rdx b24=r8 b22=rdi]
	{load} mov r10, rdx                          # 29679
	not r10                                      # 29682
	{load} and r10, r8                           # 29685
	{load} xor rdi, r10                          # 29688
	#   uint64_t e23 = b23 ^ (~b24 & b20);   [b24=r8 b20=r9 b23=rdx]
	{load} mov r10, r8                           # 29691
	not r10                                      # 29694
	{load} and r10, r9                           # 29697
	{load} xor rdx, r10                          # 29700
	#   uint64_t e24 = b24 ^ (~b20 & b21);   [b20=r9 b21=r12 b24=r8]
	not r9                                       # 29703
	{load} and r9, r12                           # 29706
	{load} xor r8, r9                            # 29709
	#   uint64_t cx0 = e0 ^ e5 ^ e10 ^ e15 ^ e20;   [e0=rbx e5=r11 e20=rax]
	{load} mov r9, rbx                           # 29712
	{load} xor r9, r11                           # 29715
	xor r9, qword ptr [r15 + 264]                # 29718 e10
	xor r9, qword ptr [r15 + 304]                # 29725 e15
	{load} xor r9, rax                           # 29732
	#   uint64_t cx1 = e1 ^ e6 ^ e11 ^ e16 ^ e21;   [e21=rsi]
	mov r10, qword ptr [r15 + 240]               # 29735 e1
	xor r10, qword ptr [r15 + 248]               # 29742 e6
	xor r10, qword ptr [r15 + 272]               # 29749 e11
	xor r10, qword ptr [r15 + 312]               # 29756 e16
	{load} xor r10, rsi                          # 29763
	#   uint64_t cx2 = e2 ^ e7 ^ e12 ^ e17 ^ e22;   [e17=r13 e22=rdi]
	mov r12, qword ptr [r15 + 232]               # 29766 e2
	xor r12, qword ptr [r15 + 256]               # 29773 e7
	xor r12, qword ptr [r15 + 296]               # 29780 e12
	{load} xor r12, r13                          # 29787
	{load} xor r12, rdi                          # 29790
	#   uint64_t cx3 = e3 ^ e8 ^ e13 ^ e18 ^ e23;   [e18=rcx e23=rdx]
	mov qword ptr [r15 + 320], rsi               # 29793 e21
	mov rsi, qword ptr [r15 + 224]               # 29800 e3
	xor rsi, qword ptr [r15 + 200]               # 29807 e8
	xor rsi, qword ptr [r15 + 288]               # 29814 e13
	{load} xor rsi, rcx                          # 29821
	{load} xor rsi, rdx                          # 29824
	#   uint64_t cx4 = e4 ^ e9 ^ e14 ^ e19 ^ e24;   [e19=r14 e24=r8]
	mov qword ptr [r15 + 328], rdx               # 29827 e23
	mov rdx, qword ptr [r15 + 216]               # 29834 e4
	xor rdx, qword ptr [r15 + 24]                # 29841 e9
	xor rdx, qword ptr [r15 + 280]               # 29845 e14
	{load} xor rdx, r14                          # 29852
	{load} xor rdx, r8                           # 29855
	#   uint64_t dx0 = cx4 ^ rotl64(cx1, 1);   [cx1=r10 cx4=rdx]
	mov qword ptr [r15 + 336], r13               # 29858 e17
	{load} mov r13, r10                          # 29865
	rol r13, offset one                          # 29868
	{load} xor r13, rdx                          # 29872
	#   uint64_t dx1 = cx0 ^ rotl64(cx2, 1);   [cx2=r12 cx0=r9]
	mov qword ptr [r15 + 344], r11               # 29875 e5
	{load} mov r11, r12                          # 29882
	rol r11, offset one                          # 29885
	{load} xor r11, r9                           # 29889
	#   uint64_t dx2 = cx1 ^ rotl64(cx3, 1);   [cx3=rsi cx1=r10]
	mov qword ptr [r15 + 352], rax               # 29892 e20
	{load} mov rax, rsi                          # 29899
	rol rax, offset one                          # 29902
	{load} xor r10, rax                          # 29906
	#   uint64_t dx3 = cx2 ^ rotl64(cx4, 1);   [cx4=rdx cx2=r12]
	rol rdx, offset one                          # 29909
	{load} xor r12, rdx                          # 29913
	#   uint64_t dx4 = cx3 ^ rotl64(cx0, 1);   [cx0=r9 cx3=rsi]
	rol r9, offset one                           # 29916
	{load} xor rsi, r9                           # 29920
	#   uint64_t bx0 = rotl64(e0 ^ dx0, 0);   [e0=rbx dx0=r13]
	{load} xor rbx, r13                          # 29923
	#   uint64_t bx1 = rotl64(e6 ^ dx1, 44);   [dx1=r11]
	mov rax, qword ptr [r15 + 248]               # 29926 e6
	{load} xor rax, r11                          # 29933
	rol rax, 44                                  # 29936
	#   uint64_t bx2 = rotl64(e12 ^ dx2, 43);   [dx2=r10]
	mov rdx, qword ptr [r15 + 296]               # 29940 e12
	{load} xor rdx, r10                          # 29947
	rol rdx, 43                                  # 29950
	#   uint64_t bx3 = rotl64(e18 ^ dx3, 21);   [e18=rcx dx3=r12]
	{load} xor rcx, r12                          # 29954
	rol rcx, 21                                  # 29957
	#   uint64_t bx4 = rotl64(e24 ^ dx4, 14);   [e24=r8 dx4=rsi]
	{load} xor r8, rsi                           # 29961
	rol r8, 14                                   # 29964
	#   a0 = bx0 ^ (~bx1 & bx2) ^ p_keccak_rc[2 * r + 1];   [bx1=rax bx2=rdx bx0=rbx]
	{load} mov r9, rax                           # 29968
	not r9                                       # 29971
	{load} and r9, rdx                           # 29974
	{load} xor r9, rbx                           # 29977
	mov qword ptr [r15 + 248], r14               # 29980 e19
	mov r14d, 2                                  # 29987
	mov qword ptr [r15 + 296], rdi               # 29993 e22
	movq xmm15, qword ptr [r15 + 208]            # 30000 r
	movq rdi, xmm15                              # 30009
	imul r14, rdi                                # 30014
	lea rdi, [rip + m_keccak_rc]                 # 30018
	mov r14, qword ptr [rdi + 8*r14 + 8]         # 30025 keccak_rc+8
	{load} xor r9, r14                           # 30030
	#   a1 = bx1 ^ (~bx2 & bx3);   [bx2=rdx bx3=rcx bx1=rax]
	{load} mov r14, rdx                          # 30033
	not r14                                      # 30036
	{load} and r14, rcx                          # 30039
	{load} xor r14, rax                          # 30042
	#   a2 = bx2 ^ (~bx3 & bx4);   [bx3=rcx bx4=r8 bx2=rdx]
	{load} mov rdi, rcx                          # 30045
	not rdi                                      # 30048
	{load} and rdi, r8                           # 30051
	{load} xor rdx, rdi                          # 30054
	#   a3 = bx3 ^ (~bx4 & bx0);   [bx4=r8 bx0=rbx bx3=rcx]
	{load} mov rdi, r8                           # 30057
	not rdi                                      # 30060
	{load} and rdi, rbx                          # 30063
	{load} xor rcx, rdi                          # 30066
	#   a4 = bx4 ^ (~bx0 & bx1);   [bx0=rbx bx1=rax bx4=r8]
	not rbx                                      # 30069
	{load} and rbx, rax                          # 30072
	{load} xor r8, rbx                           # 30075
	#   uint64_t bx5 = rotl64(e3 ^ dx3, 28);   [dx3=r12]
	mov rax, qword ptr [r15 + 224]               # 30078 e3
	{load} xor rax, r12                          # 30085
	rol rax, 28                                  # 30088
	#   uint64_t bx6 = rotl64(e9 ^ dx4, 20);   [dx4=rsi]
	mov rdi, qword ptr [r15 + 24]                # 30092 e9
	{load} xor rdi, rsi                          # 30096
	rol rdi, 20                                  # 30099
	#   uint64_t bx7 = rotl64(e10 ^ dx0, 3);   [dx0=r13]
	mov rbx, qword ptr [r15 + 264]               # 30103 e10
	{load} xor rbx, r13                          # 30110
	rol rbx, 3                                   # 30113
	#   uint64_t bx8 = rotl64(e16 ^ dx1, 45);   [dx1=r11]
	mov qword ptr [r15], r8                      # 30117 a4
	mov r8, qword ptr [r15 + 312]                # 30120 e16
	{load} xor r8, r11                           # 30127
	rol r8, 45                                   # 30130
	#   uint64_t bx9 = rotl64(e22 ^ dx2, 61);   [dx2=r10]
	mov qword ptr [r15 + 40], rcx                # 30134 a3
	mov rcx, qword ptr [r15 + 296]               # 30138 e22
	{load} xor rcx, r10                          # 30145
	rol rcx, 61                                  # 30148
	#   a5 = bx5 ^ (~bx6 & bx7);   [bx6=rdi bx7=rbx bx5=rax]
	mov qword ptr [r15 + 88], rdx                # 30152 a2
	{load} mov rdx, rdi                          # 30156
	not rdx                                      # 30159
	{load} and rdx, rbx                          # 30162
	{load} xor rdx, rax                          # 30165
	#   a6 = bx6 ^ (~bx7 & bx8);   [bx7=rbx bx8=r8 bx6=rdi]
	mov qword ptr [r15 + 24], r14                # 30168 a1
	{load} mov r14, rbx                          # 30172
	not r14                                      # 30175
	{load} and r14, r8                           # 30178
	{load} xor r14, rdi                          # 30181
	#   a7 = bx7 ^ (~bx8 & bx9);   [bx8=r8 bx9=rcx bx7=rbx]
	mov qword ptr [r15 + 120], r14               # 30184 a6
	{load} mov r14, r8                           # 30188
	not r14                                      # 30191
	{load} and r14, rcx                          # 30194
	{load} xor rbx, r14                          # 30197
	#   a8 = bx8 ^ (~bx9 & bx5);   [bx9=rcx bx5=rax bx8=r8]
	{load} mov r14, rcx                          # 30200
	not r14                                      # 30203
	{load} and r14, rax                          # 30206
	{load} xor r8, r14                           # 30209
	#   a9 = bx9 ^ (~bx5 & bx6);   [bx5=rax bx6=rdi bx9=rcx]
	not rax                                      # 30212
	{load} and rax, rdi                          # 30215
	{load} xor rcx, rax                          # 30218
	#   uint64_t bx10 = rotl64(e1 ^ dx1, 1);   [dx1=r11]
	mov rax, qword ptr [r15 + 240]               # 30221 e1
	{load} xor rax, r11                          # 30228
	rol rax, offset one                          # 30231
	#   uint64_t bx11 = rotl64(e7 ^ dx2, 6);   [dx2=r10]
	mov rdi, qword ptr [r15 + 256]               # 30235 e7
	{load} xor rdi, r10                          # 30242
	rol rdi, 6                                   # 30245
	#   uint64_t bx12 = rotl64(e13 ^ dx3, 25);   [dx3=r12]
	mov r14, qword ptr [r15 + 288]               # 30249 e13
	{load} xor r14, r12                          # 30256
	rol r14, 25                                  # 30259
	#   uint64_t bx13 = rotl64(e19 ^ dx4, 8);   [dx4=rsi]
	mov qword ptr [r15 + 16], rcx                # 30263 a9
	mov rcx, qword ptr [r15 + 248]               # 30267 e19
	{load} xor rcx, rsi                          # 30274
	rol rcx, 8                                   # 30277
	#   uint64_t bx14 = rotl64(e20 ^ dx0, 18);   [dx0=r13]
	mov qword ptr [r15 + 48], r8                 # 30281 a8
	mov r8, qword ptr [r15 + 352]                # 30285 e20
	{load} xor r8, r13                           # 30292
	rol r8, 18                                   # 30295
	#   a10 = bx10 ^ (~bx11 & bx12);   [bx11=rdi bx12=r14 bx10=rax]
	mov qword ptr [r15 + 128], rbx               # 30299 a7
	{load} mov rbx, rdi                          # 30306
	not rbx                                      # 30309
	{load} and rbx, r14                          # 30312
	{load} xor rbx, rax                          # 30315
	#   a11 = bx11 ^ (~bx12 & bx13);   [bx12=r14 bx13=rcx bx11=rdi]
	mov qword ptr [r15 + 136], rbx               # 30318 a10
	{load} mov rbx, r14                          # 30325
	not rbx                                      # 30328
	{load} and rbx, rcx                          # 30331
	{load} xor rbx, rdi                          # 30334
	#   a12 = bx12 ^ (~bx13 & bx14);   [bx13=rcx bx14=r8 bx12=r14]
	mov qword ptr [r15 + 144], rbx               # 30337 a11
	{load} mov rbx, rcx                          # 30344
	not rbx                                      # 30347
	{load} and rbx, r8                           # 30350
	{load} xor r14, rbx                          # 30353
	#   a13 = bx13 ^ (~bx14 & bx10);   [bx14=r8 bx10=rax bx13=rcx]
	{load} mov rbx, r8                           # 30356
	not rbx                                      # 30359
	{load} and rbx, rax                          # 30362
	{load} xor rcx, rbx                          # 30365
	#   a14 = bx14 ^ (~bx10 & bx11);   [bx10=rax bx11=rdi bx14=r8]
	not rax                                      # 30368
	{load} and rax, rdi                          # 30371
	{load} xor r8, rax                           # 30374
	#   uint64_t bx15 = rotl64(e4 ^ dx4, 27);   [dx4=rsi]
	mov rax, qword ptr [r15 + 216]               # 30377 e4
	{load} xor rax, rsi                          # 30384
	rol rax, 27                                  # 30387
	#   uint64_t bx16 = rotl64(e5 ^ dx0, 36);   [dx0=r13]
	mov rdi, qword ptr [r15 + 344]               # 30391 e5
	{load} xor rdi, r13                          # 30398
	rol rdi, 36                                  # 30401
	#   uint64_t bx17 = rotl64(e11 ^ dx1, 10);   [dx1=r11]
	mov rbx, qword ptr [r15 + 272]               # 30405 e11
	{load} xor rbx, r11                          # 30412
	rol rbx, 10                                  # 30415
	#   uint64_t bx18 = rotl64(e17 ^ dx2, 15);   [dx2=r10]
	mov qword ptr [r15 + 32], r8                 # 30419 a14
	mov r8, qword ptr [r15 + 336]                # 30423 e17
	{load} xor r8, r10                           # 30430
	rol r8, 15                                   # 30433
	#   uint64_t bx19 = rotl64(e23 ^ dx3, 56);   [dx3=r12]
	mov qword ptr [r15 + 216], rcx               # 30437 a13
	mov rcx, qword ptr [r15 + 328]               # 30444 e23
	{load} xor rcx, r12                          # 30451
	rol rcx, 56                                  # 30454
	#   a15 = bx15 ^ (~bx16 & bx17);   [bx16=rdi bx17=rbx bx15=rax]
	mov qword ptr [r15 + 80], r14                # 30458 a12
	{load} mov r14, rdi                          # 30462
	not r14                                      # 30465
	{load} and r14, rbx                          # 30468
	{load} xor r14, rax                          # 30471
	#   a16 = bx16 ^ (~bx17 & bx18);   [bx17=rbx bx18=r8 bx16=rdi]
	mov qword ptr [r15 + 152], r14               # 30474 a15
	{load} mov r14, rbx                          # 30481
	not r14                                      # 30484
	{load} and r14, r8                           # 30487
	{load} xor r14, rdi                          # 30490
	#   a17 = bx17 ^ (~bx18 & bx19);   [bx18=r8 bx19=rcx bx17=rbx]
	mov qword ptr [r15 + 160], r14               # 30493 a16
	{load} mov r14, r8                           # 30500
	not r14                                      # 30503
	{load} and r14, rcx                          # 30506
	{load} xor rbx, r14                          # 30509
	#   a18 = bx18 ^ (~bx19 & bx15);   [bx19=rcx bx15=rax bx18=r8]
	{load} mov r14, rcx                          # 30512
	not r14                                      # 30515
	{load} and r14, rax                          # 30518
	{load} xor r8, r14                           # 30521
	#   a19 = bx19 ^ (~bx15 & bx16);   [bx15=rax bx16=rdi bx19=rcx]
	not rax                                      # 30524
	{load} and rax, rdi                          # 30527
	{load} xor rcx, rax                          # 30530
	#   uint64_t bx20 = rotl64(e2 ^ dx2, 62);   [dx2=r10]
	xor r10, qword ptr [r15 + 232]               # 30533 e2
	rol r10, 62                                  # 30540
	#   uint64_t bx21 = rotl64(e8 ^ dx3, 55);   [dx3=r12]
	xor r12, qword ptr [r15 + 200]               # 30544 e8
	rol r12, 55                                  # 30551
	#   uint64_t bx22 = rotl64(e14 ^ dx4, 39);   [dx4=rsi]
	xor rsi, qword ptr [r15 + 280]               # 30555 e14
	rol rsi, 39                                  # 30562
	#   uint64_t bx23 = rotl64(e15 ^ dx0, 41);   [dx0=r13]
	xor r13, qword ptr [r15 + 304]               # 30566 e15
	rol r13, 41                                  # 30573
	#   uint64_t bx24 = rotl64(e21 ^ dx1, 2);   [dx1=r11]
	xor r11, qword ptr [r15 + 320]               # 30577 e21
	rol r11, 2                                   # 30584
	#   a20 = bx20 ^ (~bx21 & bx22);   [bx21=r12 bx22=rsi bx20=r10]
	{load} mov rax, r12                          # 30588
	not rax                                      # 30591
	{load} and rax, rsi                          # 30594
	{load} xor rax, r10                          # 30597
	#   a21 = bx21 ^ (~bx22 & bx23);   [bx22=rsi bx23=r13 bx21=r12]
	{load} mov rdi, rsi                          # 30600
	not rdi                                      # 30603
	{load} and rdi, r13                          # 30606
	{load} xor rdi, r12                          # 30609
	#   a22 = bx22 ^ (~bx23 & bx24);   [bx23=r13 bx24=r11 bx22=rsi]
	{load} mov r14, r13                          # 30612
	not r14                                      # 30615
	{load} and r14, r11                          # 30618
	{load} xor rsi, r14                          # 30621
	#   a23 = bx23 ^ (~bx24 & bx20);   [bx24=r11 bx20=r10 bx23=r13]
	{load} mov r14, r11                          # 30624
	not r14                                      # 30627
	{load} and r14, r10                          # 30630
	{load} xor r13, r14                          # 30633
	#   a24 = bx24 ^ (~bx20 & bx21);   [bx20=r10 bx21=r12 bx24=r11]
	not r10                                      # 30636
	{load} and r10, r12                          # 30639
	{load} xor r11, r10                          # 30642
	# }   [r=xmm15]
	movq xmm15, qword ptr [r15 + 208]            # 30645 r
	movq r10, xmm15                              # 30654
	add r10, 1                                   # 30659
	mov qword ptr [r15 + 104], r9                # 30663 a0
	mov qword ptr [r15 + 112], rdx               # 30667 a5
	mov qword ptr [r15 + 56], rbx                # 30671 a17
	mov qword ptr [r15 + 64], r8                 # 30675 a18
	mov qword ptr [r15 + 72], rcx                # 30679 a19
	mov qword ptr [r15 + 168], rax               # 30683 a20
	mov qword ptr [r15 + 176], rdi               # 30690 a21
	mov qword ptr [r15 + 96], rsi                # 30697 a22
	mov qword ptr [r15 + 184], r13               # 30701 a23
	mov qword ptr [r15 + 192], r11               # 30708 a24
	mov rcx, qword ptr [r15 + 24]                # 30715 a1
	mov r14, qword ptr [r15 + 216]               # 30719 a13
	{load} mov r13, r10                          # 30726
	cmp r10, 12                                  # 30729
	jb .L28810                                   # 30733
	# a[0] = a0;   [a0=r9]
	movq xmm15, qword ptr [r15 + 8]              # 30739 a
	movq r10, xmm15                              # 30745
	mov qword ptr [r10], r9                      # 30750 a
	# a[1] = a1;   [a=r10 a1=rcx]
	mov qword ptr [r10 + 8], rcx                 # 30753 a+8
	# a[2] = a2;   [a=r10]
	mov rcx, qword ptr [r15 + 88]                # 30757 a2
	mov qword ptr [r10 + 16], rcx                # 30761 a+16
	# a[3] = a3;   [a=r10]
	mov rcx, qword ptr [r15 + 40]                # 30765 a3
	mov qword ptr [r10 + 24], rcx                # 30769 a+24
	# a[4] = a4;   [a=r10]
	mov rcx, qword ptr [r15]                     # 30773 a4
	mov qword ptr [r10 + 32], rcx                # 30776 a+32
	# a[5] = a5;   [a=r10 a5=rdx]
	mov qword ptr [r10 + 40], rdx                # 30780 a+40
	# a[6] = a6;   [a=r10]
	mov rdx, qword ptr [r15 + 120]               # 30784 a6
	mov qword ptr [r10 + 48], rdx                # 30788 a+48
	# a[7] = a7;   [a=r10]
	mov rdx, qword ptr [r15 + 128]               # 30792 a7
	mov qword ptr [r10 + 56], rdx                # 30799 a+56
	# a[8] = a8;   [a=r10]
	mov rdx, qword ptr [r15 + 48]                # 30803 a8
	mov qword ptr [r10 + 64], rdx                # 30807 a+64
	# a[9] = a9;   [a=r10]
	mov rdx, qword ptr [r15 + 16]                # 30811 a9
	mov qword ptr [r10 + 72], rdx                # 30815 a+72
	# a[10] = a10;   [a=r10]
	mov rdx, qword ptr [r15 + 136]               # 30819 a10
	mov qword ptr [r10 + 80], rdx                # 30826 a+80
	# a[11] = a11;   [a=r10]
	mov rdx, qword ptr [r15 + 144]               # 30830 a11
	mov qword ptr [r10 + 88], rdx                # 30837 a+88
	# a[12] = a12;   [a=r10]
	mov rdx, qword ptr [r15 + 80]                # 30841 a12
	mov qword ptr [r10 + 96], rdx                # 30845 a+96
	# a[13] = a13;   [a=r10 a13=r14]
	mov qword ptr [r10 + 104], r14               # 30849 a+104
	# a[14] = a14;   [a=r10]
	mov rdx, qword ptr [r15 + 32]                # 30853 a14
	mov qword ptr [r10 + 112], rdx               # 30857 a+112
	# a[15] = a15;   [a=r10]
	mov rdx, qword ptr [r15 + 152]               # 30861 a15
	mov qword ptr [r10 + 120], rdx               # 30868 a+120
	# a[16] = a16;   [a=r10]
	mov rdx, qword ptr [r15 + 160]               # 30872 a16
	mov qword ptr [r10 + 128], rdx               # 30879 a+128
	# a[17] = a17;   [a=r10 a17=rbx]
	mov qword ptr [r10 + 136], rbx               # 30886 a+136
	# a[18] = a18;   [a=r10 a18=r8]
	mov qword ptr [r10 + 144], r8                # 30893 a+144
	# a[19] = a19;   [a=r10]
	mov rdx, qword ptr [r15 + 72]                # 30900 a19
	mov qword ptr [r10 + 152], rdx               # 30904 a+152
	# a[20] = a20;   [a=r10 a20=rax]
	mov qword ptr [r10 + 160], rax               # 30911 a+160
	# a[21] = a21;   [a=r10 a21=rdi]
	mov qword ptr [r10 + 168], rdi               # 30918 a+168
	# a[22] = a22;   [a=r10 a22=rsi]
	mov qword ptr [r10 + 176], rsi               # 30925 a+176
	# a[23] = a23;   [a=r10]
	mov rax, qword ptr [r15 + 184]               # 30932 a23
	mov qword ptr [r10 + 184], rax               # 30939 a+184
	# a[24] = a24;   [a=r10 a24=r11]
	mov qword ptr [r10 + 192], r11               # 30946 a+192
	{load} xor eax, eax                          # 30953
	ret                                          # 30955
	.fill 20, 1, 204

	.globl mldsa_keygen
mldsa_keygen:
	endbr64                                      # 30976
	push r15                                     # 30980
	push rbx                                     # 30982
	push r12                                     # 30983
	push r13                                     # 30985
	push r14                                     # 30987
	push rsi                                     # 30989
	{load} mov r15, rsi                          # 30990
	mov qword ptr [r15], rdi                     # 30993
	mov qword ptr [r15 + 8], rdx                 # 30996
	mov qword ptr [r15 + 16], rcx                # 31000
	mov qword ptr [r15 + 24], r8                 # 31004
	mov qword ptr [r15 + 32], r9                 # 31008
	mov rax, qword ptr [rsp + 56]                # 31012
	mov qword ptr [r15 + 40], rax                # 31017
	mov rax, qword ptr [rsp + 64]                # 31021
	mov qword ptr [r15 + 48], rax                # 31026
	mov rax, qword ptr [rsp + 72]                # 31030
	mov qword ptr [r15 + 56], rax                # 31035
	call m_keygen                                # 31039
	pop rsi                                      # 31044
	lea rdi, [rsi + 40960]                       # 31045
	lea rdi, [rdi + 1712]                        # 31052
	pxor xmm0, xmm0                              # 31059
	{load} cmp rsi, rdi                          # 31063
	jae .L31081                                  # 31066
.L31068:
	movdqu xmmword ptr [rsi], xmm0               # 31068
	lea rsi, [rsi + 16]                          # 31072
	{load} cmp rsi, rdi                          # 31076
	jb .L31068                                   # 31079
.L31081:
	pop r14                                      # 31081
	pop r13                                      # 31083
	pop r12                                      # 31085
	pop rbx                                      # 31087
	pop r15                                      # 31088
	{load} xor eax, eax                          # 31090
	{load} xor ecx, ecx                          # 31092
	{load} xor edx, edx                          # 31094
	{load} xor esi, esi                          # 31096
	{load} xor edi, edi                          # 31098
	{load} xor r8d, r8d                          # 31100
	{load} xor r9d, r9d                          # 31103
	{load} xor r10d, r10d                        # 31106
	{load} xor r11d, r11d                        # 31109
	pxor xmm0, xmm0                              # 31112
	pxor xmm1, xmm1                              # 31116
	pxor xmm2, xmm2                              # 31120
	pxor xmm3, xmm3                              # 31124
	pxor xmm4, xmm4                              # 31128
	pxor xmm5, xmm5                              # 31132
	pxor xmm6, xmm6                              # 31136
	pxor xmm7, xmm7                              # 31140
	pxor xmm8, xmm8                              # 31144
	pxor xmm9, xmm9                              # 31149
	pxor xmm10, xmm10                            # 31154
	pxor xmm11, xmm11                            # 31159
	pxor xmm12, xmm12                            # 31164
	pxor xmm13, xmm13                            # 31169
	pxor xmm14, xmm14                            # 31174
	pxor xmm15, xmm15                            # 31179
	mov edi, 2094                                # 31184
.L31189:
	push rax                                     # 31189
	lea rdi, [rdi - 1]                           # 31190
	cmp rdi, 0                                   # 31194
	jne .L31189                                  # 31198
	lea rsp, [rsp + 16384]                       # 31200
	lea rsp, [rsp + 368]                         # 31208
	cmp rax, 0                                   # 31216
	ret                                          # 31220
	.fill 27, 1, 204

	.globl mldsa_sign
mldsa_sign:
	endbr64                                      # 31248
	push r15                                     # 31252
	push rbx                                     # 31254
	push r12                                     # 31255
	push r13                                     # 31257
	push r14                                     # 31259
	push rsi                                     # 31261
	{load} mov r15, rsi                          # 31262
	mov qword ptr [r15], rdi                     # 31265
	mov qword ptr [r15 + 8], rdx                 # 31268
	mov qword ptr [r15 + 16], rcx                # 31272
	mov qword ptr [r15 + 24], r8                 # 31276
	mov qword ptr [r15 + 32], r9                 # 31280
	mov rax, qword ptr [rsp + 56]                # 31284
	mov qword ptr [r15 + 40], rax                # 31289
	mov rax, qword ptr [rsp + 64]                # 31293
	mov qword ptr [r15 + 48], rax                # 31298
	mov rax, qword ptr [rsp + 72]                # 31302
	mov qword ptr [r15 + 56], rax                # 31307
	call m_sign                                  # 31311
	pop rsi                                      # 31316
	lea rdi, [rsi + 49152]                       # 31317
	lea rdi, [rdi + 2016]                        # 31324
	pxor xmm0, xmm0                              # 31331
	{load} cmp rsi, rdi                          # 31335
	jae .L31353                                  # 31338
.L31340:
	movdqu xmmword ptr [rsi], xmm0               # 31340
	lea rsi, [rsi + 16]                          # 31344
	{load} cmp rsi, rdi                          # 31348
	jb .L31340                                   # 31351
.L31353:
	pop r14                                      # 31353
	pop r13                                      # 31355
	pop r12                                      # 31357
	pop rbx                                      # 31359
	pop r15                                      # 31360
	{load} xor eax, eax                          # 31362
	{load} xor ecx, ecx                          # 31364
	{load} xor edx, edx                          # 31366
	{load} xor esi, esi                          # 31368
	{load} xor edi, edi                          # 31370
	{load} xor r8d, r8d                          # 31372
	{load} xor r9d, r9d                          # 31375
	{load} xor r10d, r10d                        # 31378
	{load} xor r11d, r11d                        # 31381
	pxor xmm0, xmm0                              # 31384
	pxor xmm1, xmm1                              # 31388
	pxor xmm2, xmm2                              # 31392
	pxor xmm3, xmm3                              # 31396
	pxor xmm4, xmm4                              # 31400
	pxor xmm5, xmm5                              # 31404
	pxor xmm6, xmm6                              # 31408
	pxor xmm7, xmm7                              # 31412
	pxor xmm8, xmm8                              # 31416
	pxor xmm9, xmm9                              # 31421
	pxor xmm10, xmm10                            # 31426
	pxor xmm11, xmm11                            # 31431
	pxor xmm12, xmm12                            # 31436
	pxor xmm13, xmm13                            # 31441
	pxor xmm14, xmm14                            # 31446
	pxor xmm15, xmm15                            # 31451
	mov edi, 2094                                # 31456
.L31461:
	push rax                                     # 31461
	lea rdi, [rdi - 1]                           # 31462
	cmp rdi, 0                                   # 31466
	jne .L31461                                  # 31470
	lea rsp, [rsp + 16384]                       # 31472
	lea rsp, [rsp + 368]                         # 31480
	cmp rax, 0                                   # 31488
	ret                                          # 31492
	.fill 27, 1, 204

	.globl mldsa_sign_mu
mldsa_sign_mu:
	endbr64                                      # 31520
	push r15                                     # 31524
	push rbx                                     # 31526
	push r12                                     # 31527
	push r13                                     # 31529
	push r14                                     # 31531
	push rsi                                     # 31533
	{load} mov r15, rsi                          # 31534
	mov qword ptr [r15], rdi                     # 31537
	mov qword ptr [r15 + 8], rdx                 # 31540
	mov qword ptr [r15 + 16], rcx                # 31544
	mov qword ptr [r15 + 24], r8                 # 31548
	mov qword ptr [r15 + 32], r9                 # 31552
	mov rax, qword ptr [rsp + 56]                # 31556
	mov qword ptr [r15 + 40], rax                # 31561
	mov rax, qword ptr [rsp + 64]                # 31565
	mov qword ptr [r15 + 48], rax                # 31570
	mov rax, qword ptr [rsp + 72]                # 31574
	mov qword ptr [r15 + 56], rax                # 31579
	call m_sign_mu                               # 31583
	pop rsi                                      # 31588
	lea rdi, [rsi + 49152]                       # 31589
	lea rdi, [rdi + 2016]                        # 31596
	pxor xmm0, xmm0                              # 31603
	{load} cmp rsi, rdi                          # 31607
	jae .L31625                                  # 31610
.L31612:
	movdqu xmmword ptr [rsi], xmm0               # 31612
	lea rsi, [rsi + 16]                          # 31616
	{load} cmp rsi, rdi                          # 31620
	jb .L31612                                   # 31623
.L31625:
	pop r14                                      # 31625
	pop r13                                      # 31627
	pop r12                                      # 31629
	pop rbx                                      # 31631
	pop r15                                      # 31632
	{load} xor eax, eax                          # 31634
	{load} xor ecx, ecx                          # 31636
	{load} xor edx, edx                          # 31638
	{load} xor esi, esi                          # 31640
	{load} xor edi, edi                          # 31642
	{load} xor r8d, r8d                          # 31644
	{load} xor r9d, r9d                          # 31647
	{load} xor r10d, r10d                        # 31650
	{load} xor r11d, r11d                        # 31653
	pxor xmm0, xmm0                              # 31656
	pxor xmm1, xmm1                              # 31660
	pxor xmm2, xmm2                              # 31664
	pxor xmm3, xmm3                              # 31668
	pxor xmm4, xmm4                              # 31672
	pxor xmm5, xmm5                              # 31676
	pxor xmm6, xmm6                              # 31680
	pxor xmm7, xmm7                              # 31684
	pxor xmm8, xmm8                              # 31688
	pxor xmm9, xmm9                              # 31693
	pxor xmm10, xmm10                            # 31698
	pxor xmm11, xmm11                            # 31703
	pxor xmm12, xmm12                            # 31708
	pxor xmm13, xmm13                            # 31713
	pxor xmm14, xmm14                            # 31718
	pxor xmm15, xmm15                            # 31723
	mov edi, 2094                                # 31728
.L31733:
	push rax                                     # 31733
	lea rdi, [rdi - 1]                           # 31734
	cmp rdi, 0                                   # 31738
	jne .L31733                                  # 31742
	lea rsp, [rsp + 16384]                       # 31744
	lea rsp, [rsp + 368]                         # 31752
	cmp rax, 0                                   # 31760
	ret                                          # 31764
	.fill 27, 1, 204

	.globl mldsa_quick
mldsa_quick:
	endbr64                                      # 31792
	push r15                                     # 31796
	push rbx                                     # 31798
	push r12                                     # 31799
	push r13                                     # 31801
	push r14                                     # 31803
	push rsi                                     # 31805
	{load} mov r15, rsi                          # 31806
	mov qword ptr [r15], rdi                     # 31809
	mov qword ptr [r15 + 8], rdx                 # 31812
	mov qword ptr [r15 + 16], rcx                # 31816
	mov qword ptr [r15 + 24], r8                 # 31820
	mov qword ptr [r15 + 32], r9                 # 31824
	mov rax, qword ptr [rsp + 56]                # 31828
	mov qword ptr [r15 + 40], rax                # 31833
	mov rax, qword ptr [rsp + 64]                # 31837
	mov qword ptr [r15 + 48], rax                # 31842
	mov rax, qword ptr [rsp + 72]                # 31846
	mov qword ptr [r15 + 56], rax                # 31851
	call m_quick                                 # 31855
	pop rsi                                      # 31860
	lea rdi, [rsi + 49152]                       # 31861
	lea rdi, [rdi + 2016]                        # 31868
	pxor xmm0, xmm0                              # 31875
	{load} cmp rsi, rdi                          # 31879
	jae .L31897                                  # 31882
.L31884:
	movdqu xmmword ptr [rsi], xmm0               # 31884
	lea rsi, [rsi + 16]                          # 31888
	{load} cmp rsi, rdi                          # 31892
	jb .L31884                                   # 31895
.L31897:
	pop r14                                      # 31897
	pop r13                                      # 31899
	pop r12                                      # 31901
	pop rbx                                      # 31903
	pop r15                                      # 31904
	{load} xor eax, eax                          # 31906
	{load} xor ecx, ecx                          # 31908
	{load} xor edx, edx                          # 31910
	{load} xor esi, esi                          # 31912
	{load} xor edi, edi                          # 31914
	{load} xor r8d, r8d                          # 31916
	{load} xor r9d, r9d                          # 31919
	{load} xor r10d, r10d                        # 31922
	{load} xor r11d, r11d                        # 31925
	pxor xmm0, xmm0                              # 31928
	pxor xmm1, xmm1                              # 31932
	pxor xmm2, xmm2                              # 31936
	pxor xmm3, xmm3                              # 31940
	pxor xmm4, xmm4                              # 31944
	pxor xmm5, xmm5                              # 31948
	pxor xmm6, xmm6                              # 31952
	pxor xmm7, xmm7                              # 31956
	pxor xmm8, xmm8                              # 31960
	pxor xmm9, xmm9                              # 31965
	pxor xmm10, xmm10                            # 31970
	pxor xmm11, xmm11                            # 31975
	pxor xmm12, xmm12                            # 31980
	pxor xmm13, xmm13                            # 31985
	pxor xmm14, xmm14                            # 31990
	pxor xmm15, xmm15                            # 31995
	mov edi, 2094                                # 32000
.L32005:
	push rax                                     # 32005
	lea rdi, [rdi - 1]                           # 32006
	cmp rdi, 0                                   # 32010
	jne .L32005                                  # 32014
	lea rsp, [rsp + 16384]                       # 32016
	lea rsp, [rsp + 368]                         # 32024
	cmp rax, 0                                   # 32032
	ret                                          # 32036
	.fill 27, 1, 204

	.globl mldsa_quick_mu
mldsa_quick_mu:
	endbr64                                      # 32064
	push r15                                     # 32068
	push rbx                                     # 32070
	push r12                                     # 32071
	push r13                                     # 32073
	push r14                                     # 32075
	push rsi                                     # 32077
	{load} mov r15, rsi                          # 32078
	mov qword ptr [r15], rdi                     # 32081
	mov qword ptr [r15 + 8], rdx                 # 32084
	mov qword ptr [r15 + 16], rcx                # 32088
	mov qword ptr [r15 + 24], r8                 # 32092
	mov qword ptr [r15 + 32], r9                 # 32096
	mov rax, qword ptr [rsp + 56]                # 32100
	mov qword ptr [r15 + 40], rax                # 32105
	mov rax, qword ptr [rsp + 64]                # 32109
	mov qword ptr [r15 + 48], rax                # 32114
	mov rax, qword ptr [rsp + 72]                # 32118
	mov qword ptr [r15 + 56], rax                # 32123
	call m_quick_mu                              # 32127
	pop rsi                                      # 32132
	lea rdi, [rsi + 49152]                       # 32133
	lea rdi, [rdi + 2016]                        # 32140
	pxor xmm0, xmm0                              # 32147
	{load} cmp rsi, rdi                          # 32151
	jae .L32169                                  # 32154
.L32156:
	movdqu xmmword ptr [rsi], xmm0               # 32156
	lea rsi, [rsi + 16]                          # 32160
	{load} cmp rsi, rdi                          # 32164
	jb .L32156                                   # 32167
.L32169:
	pop r14                                      # 32169
	pop r13                                      # 32171
	pop r12                                      # 32173
	pop rbx                                      # 32175
	pop r15                                      # 32176
	{load} xor eax, eax                          # 32178
	{load} xor ecx, ecx                          # 32180
	{load} xor edx, edx                          # 32182
	{load} xor esi, esi                          # 32184
	{load} xor edi, edi                          # 32186
	{load} xor r8d, r8d                          # 32188
	{load} xor r9d, r9d                          # 32191
	{load} xor r10d, r10d                        # 32194
	{load} xor r11d, r11d                        # 32197
	pxor xmm0, xmm0                              # 32200
	pxor xmm1, xmm1                              # 32204
	pxor xmm2, xmm2                              # 32208
	pxor xmm3, xmm3                              # 32212
	pxor xmm4, xmm4                              # 32216
	pxor xmm5, xmm5                              # 32220
	pxor xmm6, xmm6                              # 32224
	pxor xmm7, xmm7                              # 32228
	pxor xmm8, xmm8                              # 32232
	pxor xmm9, xmm9                              # 32237
	pxor xmm10, xmm10                            # 32242
	pxor xmm11, xmm11                            # 32247
	pxor xmm12, xmm12                            # 32252
	pxor xmm13, xmm13                            # 32257
	pxor xmm14, xmm14                            # 32262
	pxor xmm15, xmm15                            # 32267
	mov edi, 2094                                # 32272
.L32277:
	push rax                                     # 32277
	lea rdi, [rdi - 1]                           # 32278
	cmp rdi, 0                                   # 32282
	jne .L32277                                  # 32286
	lea rsp, [rsp + 16384]                       # 32288
	lea rsp, [rsp + 368]                         # 32296
	cmp rax, 0                                   # 32304
	ret                                          # 32308
	.fill 27, 1, 204

	.globl mldsa_verify
mldsa_verify:
	endbr64                                      # 32336
	push r15                                     # 32340
	push rbx                                     # 32342
	push r12                                     # 32343
	push r13                                     # 32345
	push r14                                     # 32347
	push rsi                                     # 32349
	{load} mov r15, rsi                          # 32350
	mov qword ptr [r15], rdi                     # 32353
	mov qword ptr [r15 + 8], rdx                 # 32356
	mov qword ptr [r15 + 16], rcx                # 32360
	mov qword ptr [r15 + 24], r8                 # 32364
	mov qword ptr [r15 + 32], r9                 # 32368
	mov rax, qword ptr [rsp + 56]                # 32372
	mov qword ptr [r15 + 40], rax                # 32377
	mov rax, qword ptr [rsp + 64]                # 32381
	mov qword ptr [r15 + 48], rax                # 32386
	mov rax, qword ptr [rsp + 72]                # 32390
	mov qword ptr [r15 + 56], rax                # 32395
	mov rax, qword ptr [rsp + 80]                # 32399
	mov qword ptr [r15 + 64], rax                # 32404
	call m_verify                                # 32408
	pop rsi                                      # 32413
	lea rdi, [rsi + 40960]                       # 32414
	lea rdi, [rdi + 48]                          # 32421
	pxor xmm0, xmm0                              # 32425
	{load} cmp rsi, rdi                          # 32429
	jae .L32447                                  # 32432
.L32434:
	movdqu xmmword ptr [rsi], xmm0               # 32434
	lea rsi, [rsi + 16]                          # 32438
	{load} cmp rsi, rdi                          # 32442
	jb .L32434                                   # 32445
.L32447:
	pop r14                                      # 32447
	pop r13                                      # 32449
	pop r12                                      # 32451
	pop rbx                                      # 32453
	pop r15                                      # 32454
	{load} xor eax, eax                          # 32456
	{load} xor ecx, ecx                          # 32458
	{load} xor edx, edx                          # 32460
	{load} xor esi, esi                          # 32462
	{load} xor edi, edi                          # 32464
	{load} xor r8d, r8d                          # 32466
	{load} xor r9d, r9d                          # 32469
	{load} xor r10d, r10d                        # 32472
	{load} xor r11d, r11d                        # 32475
	pxor xmm0, xmm0                              # 32478
	pxor xmm1, xmm1                              # 32482
	pxor xmm2, xmm2                              # 32486
	pxor xmm3, xmm3                              # 32490
	pxor xmm4, xmm4                              # 32494
	pxor xmm5, xmm5                              # 32498
	pxor xmm6, xmm6                              # 32502
	pxor xmm7, xmm7                              # 32506
	pxor xmm8, xmm8                              # 32510
	pxor xmm9, xmm9                              # 32515
	pxor xmm10, xmm10                            # 32520
	pxor xmm11, xmm11                            # 32525
	pxor xmm12, xmm12                            # 32530
	pxor xmm13, xmm13                            # 32535
	pxor xmm14, xmm14                            # 32540
	pxor xmm15, xmm15                            # 32545
	mov edi, 2094                                # 32550
.L32555:
	push rax                                     # 32555
	lea rdi, [rdi - 1]                           # 32556
	cmp rdi, 0                                   # 32560
	jne .L32555                                  # 32564
	lea rsp, [rsp + 16384]                       # 32566
	lea rsp, [rsp + 368]                         # 32574
	cmp rax, 0                                   # 32582
	ret                                          # 32586
	.fill 21, 1, 204
	.set one, 1
