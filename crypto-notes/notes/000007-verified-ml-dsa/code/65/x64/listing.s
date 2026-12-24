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
# frame of 62384 bytes at r15: arguments and saved values from 0, ix from 64, x from 80, b from 208, pk from 2128, sk from 4080, A from 8112, s from 38832, t from 50096, u from 56240
m_keygen:
	pxor xmm0, xmm0                              # 1536
	lea rax, [r15 + 64]                          # 1540 &ix
	lea rdx, [r15 + 62384]                       # 1544 &next frame
.L1551:
	movdqu xmmword ptr [rax], xmm0               # 1551 zeros
	lea rax, [rax + 16]                          # 1555
	{load} cmp rax, rdx                          # 1559
	jb .L1551                                    # 1562
	# ix[0] = 6;
	mov eax, 6                                   # 1564
	mov byte ptr [r15 + 64], al                  # 1569 ix
	# ix[1] = 5;
	mov ecx, 5                                   # 1573
	mov byte ptr [r15 + 65], cl                  # 1578 ix+1
	# p_shake256_2(coins, 32, ix, 2, x, 128);
	movq xmm15, qword ptr [r15]                  # 1582 io
	movq rsi, xmm15                              # 1587
	mov qword ptr [r15 + 62384], rsi             # 1592 argument io
	movq xmm15, qword ptr [r15 + 56]             # 1599 coins
	movq rdi, xmm15                              # 1605
	mov qword ptr [r15 + 62392], rdi             # 1610 argument m0
	mov edi, 32                                  # 1617
	mov qword ptr [r15 + 62400], rdi             # 1622 argument m0_len
	lea r8, [r15 + 64]                           # 1629 &ix
	mov qword ptr [r15 + 62408], r8              # 1633 argument m1
	mov r9d, 2                                   # 1640
	mov qword ptr [r15 + 62416], r9              # 1646 argument m1_len
	lea r10, [r15 + 80]                          # 1653 &x
	mov qword ptr [r15 + 62424], r10             # 1657 argument out
	mov r11d, 128                                # 1664
	mov qword ptr [r15 + 62432], r11             # 1670 argument out_len
	lea r15, [r15 + 62384]                       # 1677
	call m_shake256_2                            # 1684
	lea r15, [r15 - 62384]                       # 1689
	# reveal(io, pk, x, 32);
	{load} xor r14d, r14d                        # 1696
.L1699:
	movzx eax, byte ptr [r15 + r14 + 80]         # 1699 x
	mov byte ptr [r15 + r14 + 2128], al          # 1705 pk
	add r14, 1                                   # 1713
	cmp r14, 32                                  # 1717
	jb .L1699                                    # 1721
	movq xmm15, qword ptr [r15]                  # 1723 io
	movq rax, xmm15                              # 1728
	mov qword ptr [r15 + 62384], rax             # 1733 argument io
	lea rdx, [r15 + 2128]                        # 1740 &pk
	mov qword ptr [r15 + 62392], rdx             # 1747 argument p
	mov ecx, 32                                  # 1754
	mov qword ptr [r15 + 62400], rcx             # 1759 argument len
	mov esi, 1                                   # 1766
	mov qword ptr [r15 + 62408], rsi             # 1771 argument word
	lea r15, [r15 + 62384]                       # 1778
	call m_out1                                  # 1785
	lea r15, [r15 - 62384]                       # 1790
	# uint64_t ok = p_expand(A, pk);
	movq xmm15, qword ptr [r15]                  # 1797 io
	movq rax, xmm15                              # 1802
	mov qword ptr [r15 + 62384], rax             # 1807 argument io
	lea rdx, [r15 + 8112]                        # 1814 &A
	mov qword ptr [r15 + 62392], rdx             # 1821 argument A
	lea rcx, [r15 + 2128]                        # 1828 &pk
	mov qword ptr [r15 + 62400], rcx             # 1835 argument rho
	lea r15, [r15 + 62384]                       # 1842
	call m_expand                                # 1849
	lea r15, [r15 - 62384]                       # 1854
	# ix[1] = 0;
	{load} xor edx, edx                          # 1861
	mov byte ptr [r15 + 65], dl                  # 1863 ix+1
	# for (uint64_t r = 0; r < 11; r++) {
	mov qword ptr [r15 + 8], rax                 # 1867 ok
	movq xmm15, qword ptr [r15]                  # 1871 io
	movq r14, xmm15                              # 1876
.L1881:
	#   ix[0] = (uint8_t)r;   [r=rdx]
	mov byte ptr [r15 + 64], dl                  # 1881 ix
	#   p_shake256_2(x + 32, 64, ix, 2, b, 512);   [io=r14]
	mov qword ptr [r15 + 16], rdx                # 1885 r
	mov qword ptr [r15 + 62384], r14             # 1889 argument io
	lea rax, [r15 + 112]                         # 1896 &x+32
	mov qword ptr [r15 + 62392], rax             # 1900 argument m0
	mov ecx, 64                                  # 1907
	mov qword ptr [r15 + 62400], rcx             # 1912 argument m0_len
	lea rsi, [r15 + 64]                          # 1919 &ix
	mov qword ptr [r15 + 62408], rsi             # 1923 argument m1
	mov edi, 2                                   # 1930
	mov qword ptr [r15 + 62416], rdi             # 1935 argument m1_len
	lea r8, [r15 + 208]                          # 1942 &b
	mov qword ptr [r15 + 62424], r8              # 1949 argument out
	mov r9d, 512                                 # 1956
	mov qword ptr [r15 + 62432], r9              # 1962 argument out_len
	lea r15, [r15 + 62384]                       # 1969
	call m_shake256_2                            # 1976
	lea r15, [r15 - 62384]                       # 1981
	#   uint64_t a = p_bounded(io, s + 256 * r, b);
	mov eax, 256                                 # 1988
	movq xmm15, qword ptr [r15 + 16]             # 1993 r
	movq rcx, xmm15                              # 1999
	imul rax, rcx                                # 2004
	lea rax, [r15 + 4*rax + 38832]               # 2008 &s
	mov qword ptr [r15 + 62392], rax             # 2016 argument a
	movq xmm15, qword ptr [r15]                  # 2023 io
	movq rax, xmm15                              # 2028
	mov qword ptr [r15 + 62384], rax             # 2033 argument io
	lea rsi, [r15 + 208]                         # 2040 &b
	mov qword ptr [r15 + 62400], rsi             # 2047 argument s
	lea r15, [r15 + 62384]                       # 2054
	call m_bounded                               # 2061
	lea r15, [r15 - 62384]                       # 2066
	#   ok &= a;   [a=rax]
	movq xmm15, qword ptr [r15 + 8]              # 2073 ok
	movq rcx, xmm15                              # 2079
	{load} and rax, rcx                          # 2084
	# }
	movq xmm15, qword ptr [r15 + 16]             # 2087 r
	movq rdx, xmm15                              # 2093
	add rdx, 1                                   # 2098
	mov qword ptr [r15 + 8], rax                 # 2102 ok
	movq xmm15, qword ptr [r15]                  # 2106 io
	movq r14, xmm15                              # 2111
	cmp rdx, 11                                  # 2116
	jb .L1881                                    # 2120
	# if (ok == 0) {   [ok=rax]
	cmp rax, 0                                   # 2126
	jne .L2196                                   # 2130
	#   io->reply(io->ctx, pk, 0, pk, 0);   [io=r14]
	mov qword ptr [r15 + 62384], r14             # 2132 argument io
	lea rax, [r15 + 2128]                        # 2139 &pk
	mov qword ptr [r15 + 62392], rax             # 2146 argument p
	{load} xor edx, edx                          # 2153
	mov qword ptr [r15 + 62400], rdx             # 2155 argument len
	mov qword ptr [r15 + 62408], rax             # 2162 argument q
	mov qword ptr [r15 + 62416], rdx             # 2169 argument q_len
	lea r15, [r15 + 62384]                       # 2176
	call m_out2                                  # 2183
	lea r15, [r15 - 62384]                       # 2188
	#   return;
	ret                                          # 2195
.L2196:
	# p_pack(4, sk + 128, 1408, s, 2816);   [io=r14]
	mov qword ptr [r15 + 62384], r14             # 2196 argument io
	mov eax, 4                                   # 2203
	mov qword ptr [r15 + 62392], rax             # 2208 argument c
	lea rdx, [r15 + 4208]                        # 2215 &sk+128
	mov qword ptr [r15 + 62400], rdx             # 2222 argument o
	mov ecx, 1408                                # 2229
	mov qword ptr [r15 + 62408], rcx             # 2234 argument o_len
	lea rsi, [r15 + 38832]                       # 2241 &s
	mov qword ptr [r15 + 62416], rsi             # 2248 argument a
	mov edi, 2816                                # 2255
	mov qword ptr [r15 + 62424], rdi             # 2260 argument a_len
	lea r15, [r15 + 62384]                       # 2267
	call m_pack                                  # 2274
	lea r15, [r15 - 62384]                       # 2279
	# p_ffrom(4, s, 2816);
	movq xmm15, qword ptr [r15]                  # 2286 io
	movq rax, xmm15                              # 2291
	mov qword ptr [r15 + 62384], rax             # 2296 argument io
	mov edx, 4                                   # 2303
	mov qword ptr [r15 + 62392], rdx             # 2308 argument x
	lea rcx, [r15 + 38832]                       # 2315 &s
	mov qword ptr [r15 + 62400], rcx             # 2322 argument a
	mov esi, 2816                                # 2329
	mov qword ptr [r15 + 62408], rsi             # 2334 argument a_len
	lea r15, [r15 + 62384]                       # 2341
	call m_ffrom                                 # 2348
	lea r15, [r15 - 62384]                       # 2353
	# p_fabar(t, A, s);
	movq xmm15, qword ptr [r15]                  # 2360 io
	movq rax, xmm15                              # 2365
	mov qword ptr [r15 + 62384], rax             # 2370 argument io
	lea rdx, [r15 + 50096]                       # 2377 &t
	mov qword ptr [r15 + 62392], rdx             # 2384 argument w
	lea rcx, [r15 + 8112]                        # 2391 &A
	mov qword ptr [r15 + 62400], rcx             # 2398 argument A
	lea rsi, [r15 + 38832]                       # 2405 &s
	mov qword ptr [r15 + 62408], rsi             # 2412 argument y
	lea r15, [r15 + 62384]                       # 2419
	call m_fabar                                 # 2426
	lea r15, [r15 - 62384]                       # 2431
	# p_split(u, t);
	movq xmm15, qword ptr [r15]                  # 2438 io
	movq rax, xmm15                              # 2443
	mov qword ptr [r15 + 62384], rax             # 2448 argument io
	lea rdx, [r15 + 56240]                       # 2455 &u
	mov qword ptr [r15 + 62392], rdx             # 2462 argument u
	lea rcx, [r15 + 50096]                       # 2469 &t
	mov qword ptr [r15 + 62400], rcx             # 2476 argument t
	lea r15, [r15 + 62384]                       # 2483
	call m_split                                 # 2490
	lea r15, [r15 - 62384]                       # 2495
	# p_pack(10, b, 1920, u, 1536);
	movq xmm15, qword ptr [r15]                  # 2502 io
	movq rax, xmm15                              # 2507
	mov qword ptr [r15 + 62384], rax             # 2512 argument io
	mov edx, 10                                  # 2519
	mov qword ptr [r15 + 62392], rdx             # 2524 argument c
	lea rcx, [r15 + 208]                         # 2531 &b
	mov qword ptr [r15 + 62400], rcx             # 2538 argument o
	mov esi, 1920                                # 2545
	mov qword ptr [r15 + 62408], rsi             # 2550 argument o_len
	lea rdi, [r15 + 56240]                       # 2557 &u
	mov qword ptr [r15 + 62416], rdi             # 2564 argument a
	mov r8d, 1536                                # 2571
	mov qword ptr [r15 + 62424], r8              # 2577 argument a_len
	lea r15, [r15 + 62384]                       # 2584
	call m_pack                                  # 2591
	lea r15, [r15 - 62384]                       # 2596
	# reveal(io, pk + 32, b, 1920);
	{load} xor r14d, r14d                        # 2603
.L2606:
	movzx eax, byte ptr [r15 + r14 + 208]        # 2606 b
	mov byte ptr [r15 + r14 + 2160], al          # 2615 pk+32
	add r14, 1                                   # 2623
	cmp r14, 1920                                # 2627
	jb .L2606                                    # 2634
	movq xmm15, qword ptr [r15]                  # 2636 io
	movq rax, xmm15                              # 2641
	mov qword ptr [r15 + 62384], rax             # 2646 argument io
	lea rdx, [r15 + 2160]                        # 2653 &pk+32
	mov qword ptr [r15 + 62392], rdx             # 2660 argument p
	mov ecx, 1920                                # 2667
	mov qword ptr [r15 + 62400], rcx             # 2672 argument len
	mov esi, 1                                   # 2679
	mov qword ptr [r15 + 62408], rsi             # 2684 argument word
	lea r15, [r15 + 62384]                       # 2691
	call m_out1                                  # 2698
	lea r15, [r15 - 62384]                       # 2703
	# p_pack(13, sk + 1536, 2496, t, 1536);
	movq xmm15, qword ptr [r15]                  # 2710 io
	movq rax, xmm15                              # 2715
	mov qword ptr [r15 + 62384], rax             # 2720 argument io
	mov edx, 13                                  # 2727
	mov qword ptr [r15 + 62392], rdx             # 2732 argument c
	lea rcx, [r15 + 5616]                        # 2739 &sk+1536
	mov qword ptr [r15 + 62400], rcx             # 2746 argument o
	mov esi, 2496                                # 2753
	mov qword ptr [r15 + 62408], rsi             # 2758 argument o_len
	lea rdi, [r15 + 50096]                       # 2765 &t
	mov qword ptr [r15 + 62416], rdi             # 2772 argument a
	mov r8d, 1536                                # 2779
	mov qword ptr [r15 + 62424], r8              # 2785 argument a_len
	lea r15, [r15 + 62384]                       # 2792
	call m_pack                                  # 2799
	lea r15, [r15 - 62384]                       # 2804
	# p_bcopy(sk, 32, x, 32);
	movq xmm15, qword ptr [r15]                  # 2811 io
	movq rax, xmm15                              # 2816
	mov qword ptr [r15 + 62384], rax             # 2821 argument io
	lea rdx, [r15 + 4080]                        # 2828 &sk
	mov qword ptr [r15 + 62392], rdx             # 2835 argument a
	mov ecx, 32                                  # 2842
	mov qword ptr [r15 + 62400], rcx             # 2847 argument a_len
	lea rsi, [r15 + 80]                          # 2854 &x
	mov qword ptr [r15 + 62408], rsi             # 2858 argument b
	mov qword ptr [r15 + 62416], rcx             # 2865 argument b_len
	lea r15, [r15 + 62384]                       # 2872
	call m_bcopy                                 # 2879
	lea r15, [r15 - 62384]                       # 2884
	# p_bcopy(sk + 32, 32, x + 96, 32);
	movq xmm15, qword ptr [r15]                  # 2891 io
	movq rax, xmm15                              # 2896
	mov qword ptr [r15 + 62384], rax             # 2901 argument io
	lea rdx, [r15 + 4112]                        # 2908 &sk+32
	mov qword ptr [r15 + 62392], rdx             # 2915 argument a
	mov ecx, 32                                  # 2922
	mov qword ptr [r15 + 62400], rcx             # 2927 argument a_len
	lea rsi, [r15 + 176]                         # 2934 &x+96
	mov qword ptr [r15 + 62408], rsi             # 2941 argument b
	mov qword ptr [r15 + 62416], rcx             # 2948 argument b_len
	lea r15, [r15 + 62384]                       # 2955
	call m_bcopy                                 # 2962
	lea r15, [r15 - 62384]                       # 2967
	# p_shake256_1(pk, 1952, sk + 64, 64);
	movq xmm15, qword ptr [r15]                  # 2974 io
	movq rax, xmm15                              # 2979
	mov qword ptr [r15 + 62384], rax             # 2984 argument io
	lea rdx, [r15 + 2128]                        # 2991 &pk
	mov qword ptr [r15 + 62392], rdx             # 2998 argument m0
	mov ecx, 1952                                # 3005
	mov qword ptr [r15 + 62400], rcx             # 3010 argument m0_len
	lea rsi, [r15 + 4144]                        # 3017 &sk+64
	mov qword ptr [r15 + 62408], rsi             # 3024 argument out
	mov edi, 64                                  # 3031
	mov qword ptr [r15 + 62416], rdi             # 3036 argument out_len
	lea r15, [r15 + 62384]                       # 3043
	call m_shake256_1                            # 3050
	lea r15, [r15 - 62384]                       # 3055
	# io->reply(io->ctx, pk, 1952, sk, 4032);
	movq xmm15, qword ptr [r15]                  # 3062 io
	movq rax, xmm15                              # 3067
	mov qword ptr [r15 + 62384], rax             # 3072 argument io
	lea rax, [r15 + 2128]                        # 3079 &pk
	mov qword ptr [r15 + 62392], rax             # 3086 argument p
	mov edx, 1952                                # 3093
	mov qword ptr [r15 + 62400], rdx             # 3098 argument len
	lea rcx, [r15 + 4080]                        # 3105 &sk
	mov qword ptr [r15 + 62408], rcx             # 3112 argument q
	mov esi, 4032                                # 3119
	mov qword ptr [r15 + 62416], rsi             # 3124 argument q_len
	lea r15, [r15 + 62384]                       # 3131
	call m_out2                                  # 3138
	lea r15, [r15 - 62384]                       # 3143
	{load} xor eax, eax                          # 3150
	ret                                          # 3152
	.fill 15, 1, 204

# sign(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32])
# frame of 3440 bytes at r15: arguments and saved values from 0, mu from 64, sig from 128
m_sign:
	pxor xmm0, xmm0                              # 3168
	lea rax, [r15 + 64]                          # 3172 &mu
	lea rdx, [r15 + 3440]                        # 3176 &next frame
.L3183:
	movdqu xmmword ptr [rax], xmm0               # 3183 zeros
	lea rax, [rax + 16]                          # 3187
	{load} cmp rax, rdx                          # 3191
	jb .L3183                                    # 3194
	# if (priv_len != 4032) {
	movq xmm15, qword ptr [r15 + 48]             # 3196 priv_len
	movq rax, xmm15                              # 3202
	{load} cmp rax, 4032                         # 3207
	je .L3290                                    # 3214
	#   io->reply(io->ctx, sig, 0, sig, 0);
	movq xmm15, qword ptr [r15]                  # 3216 io
	movq rax, xmm15                              # 3221
	mov qword ptr [r15 + 3440], rax              # 3226 argument io
	lea rax, [r15 + 128]                         # 3233 &sig
	mov qword ptr [r15 + 3448], rax              # 3240 argument p
	{load} xor ecx, ecx                          # 3247
	mov qword ptr [r15 + 3456], rcx              # 3249 argument len
	mov qword ptr [r15 + 3464], rax              # 3256 argument q
	mov qword ptr [r15 + 3472], rcx              # 3263 argument q_len
	lea r15, [r15 + 3440]                        # 3270
	call m_out2                                  # 3277
	lea r15, [r15 - 3440]                        # 3282
	#   return;
	ret                                          # 3289
.L3290:
	# p_shake256_2(priv + 64, 64, msg, msg_len, mu, 64);
	movq xmm15, qword ptr [r15 + 40]             # 3290 priv
	movq rax, xmm15                              # 3296
	lea rcx, [rax + 64]                          # 3301
	mov qword ptr [r15 + 3448], rcx              # 3305 argument m0
	movq xmm15, qword ptr [r15]                  # 3312 io
	movq rcx, xmm15                              # 3317
	mov qword ptr [r15 + 3440], rcx              # 3322 argument io
	mov esi, 64                                  # 3329
	mov qword ptr [r15 + 3456], rsi              # 3334 argument m0_len
	movq xmm15, qword ptr [r15 + 24]             # 3341 msg
	movq rdi, xmm15                              # 3347
	mov qword ptr [r15 + 3464], rdi              # 3352 argument m1
	movq xmm15, qword ptr [r15 + 32]             # 3359 msg_len
	movq rdi, xmm15                              # 3365
	mov qword ptr [r15 + 3472], rdi              # 3370 argument m1_len
	lea rdi, [r15 + 64]                          # 3377 &mu
	mov qword ptr [r15 + 3480], rdi              # 3381 argument out
	mov qword ptr [r15 + 3488], rsi              # 3388 argument out_len
	lea r15, [r15 + 3440]                        # 3395
	call m_shake256_2                            # 3402
	lea r15, [r15 - 3440]                        # 3407
	# uint64_t ok = p_signing(io, 0, sig, priv, mu, coins);
	movq xmm15, qword ptr [r15]                  # 3414 io
	movq rax, xmm15                              # 3419
	mov qword ptr [r15 + 3440], rax              # 3424 argument io
	{load} xor edx, edx                          # 3431
	mov qword ptr [r15 + 3448], rdx              # 3433 argument quick
	lea rcx, [r15 + 128]                         # 3440 &sig
	mov qword ptr [r15 + 3456], rcx              # 3447 argument sig
	movq xmm15, qword ptr [r15 + 40]             # 3454 priv
	movq rsi, xmm15                              # 3460
	mov qword ptr [r15 + 3464], rsi              # 3465 argument sk
	lea rsi, [r15 + 64]                          # 3472 &mu
	mov qword ptr [r15 + 3472], rsi              # 3476 argument mu
	movq xmm15, qword ptr [r15 + 56]             # 3483 coins
	movq rdi, xmm15                              # 3489
	mov qword ptr [r15 + 3480], rdi              # 3494 argument rnd
	lea r15, [r15 + 3440]                        # 3501
	call m_signing                               # 3508
	lea r15, [r15 - 3440]                        # 3513
	# io->reply(io->ctx, sig, 3309 * ok, sig, 0);   [ok=rax]
	mov edx, 3309                                # 3520
	imul rdx, rax                                # 3525
	mov qword ptr [r15 + 3456], rdx              # 3529 argument len
	movq xmm15, qword ptr [r15]                  # 3536 io
	movq rax, xmm15                              # 3541
	mov qword ptr [r15 + 3440], rax              # 3546 argument io
	lea rax, [r15 + 128]                         # 3553 &sig
	mov qword ptr [r15 + 3448], rax              # 3560 argument p
	mov qword ptr [r15 + 3464], rax              # 3567 argument q
	{load} xor edx, edx                          # 3574
	mov qword ptr [r15 + 3472], rdx              # 3576 argument q_len
	lea r15, [r15 + 3440]                        # 3583
	call m_out2                                  # 3590
	lea r15, [r15 - 3440]                        # 3595
	{load} xor eax, eax                          # 3602
	ret                                          # 3604
	.fill 27, 1, 204

# sign_mu(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32])
# frame of 3440 bytes at r15: arguments and saved values from 0, mu from 64, sig from 128
m_sign_mu:
	pxor xmm0, xmm0                              # 3632
	lea rax, [r15 + 64]                          # 3636 &mu
	lea rdx, [r15 + 3440]                        # 3640 &next frame
.L3647:
	movdqu xmmword ptr [rax], xmm0               # 3647 zeros
	lea rax, [rax + 16]                          # 3651
	{load} cmp rax, rdx                          # 3655
	jb .L3647                                    # 3658
	# if (priv_len != 4032 || msg_len != 64) {
	movq xmm15, qword ptr [r15 + 48]             # 3660 priv_len
	movq rax, xmm15                              # 3666
	{load} cmp rax, 4032                         # 3671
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
	mov qword ptr [r15 + 3440], rax              # 3725 argument io
	lea rax, [r15 + 128]                         # 3732 &sig
	mov qword ptr [r15 + 3448], rax              # 3739 argument p
	{load} xor ecx, ecx                          # 3746
	mov qword ptr [r15 + 3456], rcx              # 3748 argument len
	mov qword ptr [r15 + 3464], rax              # 3755 argument q
	mov qword ptr [r15 + 3472], rcx              # 3762 argument q_len
	lea r15, [r15 + 3440]                        # 3769
	call m_out2                                  # 3776
	lea r15, [r15 - 3440]                        # 3781
	#   return;
	ret                                          # 3788
.L3789:
	# p_bcopy(mu, 64, msg, msg_len);   [msg_len=rcx]
	mov qword ptr [r15 + 3472], rcx              # 3789 argument b_len
	movq xmm15, qword ptr [r15]                  # 3796 io
	movq rax, xmm15                              # 3801
	mov qword ptr [r15 + 3440], rax              # 3806 argument io
	lea rcx, [r15 + 64]                          # 3813 &mu
	mov qword ptr [r15 + 3448], rcx              # 3817 argument a
	mov esi, 64                                  # 3824
	mov qword ptr [r15 + 3456], rsi              # 3829 argument a_len
	movq xmm15, qword ptr [r15 + 24]             # 3836 msg
	movq rdi, xmm15                              # 3842
	mov qword ptr [r15 + 3464], rdi              # 3847 argument b
	lea r15, [r15 + 3440]                        # 3854
	call m_bcopy                                 # 3861
	lea r15, [r15 - 3440]                        # 3866
	# uint64_t ok = p_signing(io, 0, sig, priv, mu, coins);
	movq xmm15, qword ptr [r15]                  # 3873 io
	movq rax, xmm15                              # 3878
	mov qword ptr [r15 + 3440], rax              # 3883 argument io
	{load} xor edx, edx                          # 3890
	mov qword ptr [r15 + 3448], rdx              # 3892 argument quick
	lea rcx, [r15 + 128]                         # 3899 &sig
	mov qword ptr [r15 + 3456], rcx              # 3906 argument sig
	movq xmm15, qword ptr [r15 + 40]             # 3913 priv
	movq rsi, xmm15                              # 3919
	mov qword ptr [r15 + 3464], rsi              # 3924 argument sk
	lea rsi, [r15 + 64]                          # 3931 &mu
	mov qword ptr [r15 + 3472], rsi              # 3935 argument mu
	movq xmm15, qword ptr [r15 + 56]             # 3942 coins
	movq rdi, xmm15                              # 3948
	mov qword ptr [r15 + 3480], rdi              # 3953 argument rnd
	lea r15, [r15 + 3440]                        # 3960
	call m_signing                               # 3967
	lea r15, [r15 - 3440]                        # 3972
	# io->reply(io->ctx, sig, 3309 * ok, sig, 0);   [ok=rax]
	mov edx, 3309                                # 3979
	imul rdx, rax                                # 3984
	mov qword ptr [r15 + 3456], rdx              # 3988 argument len
	movq xmm15, qword ptr [r15]                  # 3995 io
	movq rax, xmm15                              # 4000
	mov qword ptr [r15 + 3440], rax              # 4005 argument io
	lea rax, [r15 + 128]                         # 4012 &sig
	mov qword ptr [r15 + 3448], rax              # 4019 argument p
	mov qword ptr [r15 + 3464], rax              # 4026 argument q
	{load} xor edx, edx                          # 4033
	mov qword ptr [r15 + 3472], rdx              # 4035 argument q_len
	lea r15, [r15 + 3440]                        # 4042
	call m_out2                                  # 4049
	lea r15, [r15 - 3440]                        # 4054
	{load} xor eax, eax                          # 4061
	ret                                          # 4063
	.fill 16, 1, 204

# quick(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32])
# frame of 3440 bytes at r15: arguments and saved values from 0, mu from 64, sig from 128
m_quick:
	pxor xmm0, xmm0                              # 4080
	lea rax, [r15 + 64]                          # 4084 &mu
	lea rdx, [r15 + 3440]                        # 4088 &next frame
.L4095:
	movdqu xmmword ptr [rax], xmm0               # 4095 zeros
	lea rax, [rax + 16]                          # 4099
	{load} cmp rax, rdx                          # 4103
	jb .L4095                                    # 4106
	# if (priv_len != 4032) {
	movq xmm15, qword ptr [r15 + 48]             # 4108 priv_len
	movq rax, xmm15                              # 4114
	{load} cmp rax, 4032                         # 4119
	je .L4202                                    # 4126
	#   io->reply(io->ctx, sig, 0, sig, 0);
	movq xmm15, qword ptr [r15]                  # 4128 io
	movq rax, xmm15                              # 4133
	mov qword ptr [r15 + 3440], rax              # 4138 argument io
	lea rax, [r15 + 128]                         # 4145 &sig
	mov qword ptr [r15 + 3448], rax              # 4152 argument p
	{load} xor ecx, ecx                          # 4159
	mov qword ptr [r15 + 3456], rcx              # 4161 argument len
	mov qword ptr [r15 + 3464], rax              # 4168 argument q
	mov qword ptr [r15 + 3472], rcx              # 4175 argument q_len
	lea r15, [r15 + 3440]                        # 4182
	call m_out2                                  # 4189
	lea r15, [r15 - 3440]                        # 4194
	#   return;
	ret                                          # 4201
.L4202:
	# p_shake256_2(priv + 64, 64, msg, msg_len, mu, 64);
	movq xmm15, qword ptr [r15 + 40]             # 4202 priv
	movq rax, xmm15                              # 4208
	lea rcx, [rax + 64]                          # 4213
	mov qword ptr [r15 + 3448], rcx              # 4217 argument m0
	movq xmm15, qword ptr [r15]                  # 4224 io
	movq rcx, xmm15                              # 4229
	mov qword ptr [r15 + 3440], rcx              # 4234 argument io
	mov esi, 64                                  # 4241
	mov qword ptr [r15 + 3456], rsi              # 4246 argument m0_len
	movq xmm15, qword ptr [r15 + 24]             # 4253 msg
	movq rdi, xmm15                              # 4259
	mov qword ptr [r15 + 3464], rdi              # 4264 argument m1
	movq xmm15, qword ptr [r15 + 32]             # 4271 msg_len
	movq rdi, xmm15                              # 4277
	mov qword ptr [r15 + 3472], rdi              # 4282 argument m1_len
	lea rdi, [r15 + 64]                          # 4289 &mu
	mov qword ptr [r15 + 3480], rdi              # 4293 argument out
	mov qword ptr [r15 + 3488], rsi              # 4300 argument out_len
	lea r15, [r15 + 3440]                        # 4307
	call m_shake256_2                            # 4314
	lea r15, [r15 - 3440]                        # 4319
	# uint64_t ok = p_signing(io, 1, sig, priv, mu, coins);
	movq xmm15, qword ptr [r15]                  # 4326 io
	movq rax, xmm15                              # 4331
	mov qword ptr [r15 + 3440], rax              # 4336 argument io
	mov edx, 1                                   # 4343
	mov qword ptr [r15 + 3448], rdx              # 4348 argument quick
	lea rcx, [r15 + 128]                         # 4355 &sig
	mov qword ptr [r15 + 3456], rcx              # 4362 argument sig
	movq xmm15, qword ptr [r15 + 40]             # 4369 priv
	movq rsi, xmm15                              # 4375
	mov qword ptr [r15 + 3464], rsi              # 4380 argument sk
	lea rsi, [r15 + 64]                          # 4387 &mu
	mov qword ptr [r15 + 3472], rsi              # 4391 argument mu
	movq xmm15, qword ptr [r15 + 56]             # 4398 coins
	movq rdi, xmm15                              # 4404
	mov qword ptr [r15 + 3480], rdi              # 4409 argument rnd
	lea r15, [r15 + 3440]                        # 4416
	call m_signing                               # 4423
	lea r15, [r15 - 3440]                        # 4428
	# io->reply(io->ctx, sig, 3309 * ok, sig, 0);   [ok=rax]
	mov edx, 3309                                # 4435
	imul rdx, rax                                # 4440
	mov qword ptr [r15 + 3456], rdx              # 4444 argument len
	movq xmm15, qword ptr [r15]                  # 4451 io
	movq rax, xmm15                              # 4456
	mov qword ptr [r15 + 3440], rax              # 4461 argument io
	lea rax, [r15 + 128]                         # 4468 &sig
	mov qword ptr [r15 + 3448], rax              # 4475 argument p
	mov qword ptr [r15 + 3464], rax              # 4482 argument q
	{load} xor edx, edx                          # 4489
	mov qword ptr [r15 + 3472], rdx              # 4491 argument q_len
	lea r15, [r15 + 3440]                        # 4498
	call m_out2                                  # 4505
	lea r15, [r15 - 3440]                        # 4510
	{load} xor eax, eax                          # 4517
	ret                                          # 4519
	.fill 24, 1, 204

# quick_mu(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32])
# frame of 3440 bytes at r15: arguments and saved values from 0, mu from 64, sig from 128
m_quick_mu:
	pxor xmm0, xmm0                              # 4544
	lea rax, [r15 + 64]                          # 4548 &mu
	lea rdx, [r15 + 3440]                        # 4552 &next frame
.L4559:
	movdqu xmmword ptr [rax], xmm0               # 4559 zeros
	lea rax, [rax + 16]                          # 4563
	{load} cmp rax, rdx                          # 4567
	jb .L4559                                    # 4570
	# if (priv_len != 4032 || msg_len != 64) {
	movq xmm15, qword ptr [r15 + 48]             # 4572 priv_len
	movq rax, xmm15                              # 4578
	{load} cmp rax, 4032                         # 4583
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
	mov qword ptr [r15 + 3440], rax              # 4637 argument io
	lea rax, [r15 + 128]                         # 4644 &sig
	mov qword ptr [r15 + 3448], rax              # 4651 argument p
	{load} xor ecx, ecx                          # 4658
	mov qword ptr [r15 + 3456], rcx              # 4660 argument len
	mov qword ptr [r15 + 3464], rax              # 4667 argument q
	mov qword ptr [r15 + 3472], rcx              # 4674 argument q_len
	lea r15, [r15 + 3440]                        # 4681
	call m_out2                                  # 4688
	lea r15, [r15 - 3440]                        # 4693
	#   return;
	ret                                          # 4700
.L4701:
	# p_bcopy(mu, 64, msg, msg_len);   [msg_len=rcx]
	mov qword ptr [r15 + 3472], rcx              # 4701 argument b_len
	movq xmm15, qword ptr [r15]                  # 4708 io
	movq rax, xmm15                              # 4713
	mov qword ptr [r15 + 3440], rax              # 4718 argument io
	lea rcx, [r15 + 64]                          # 4725 &mu
	mov qword ptr [r15 + 3448], rcx              # 4729 argument a
	mov esi, 64                                  # 4736
	mov qword ptr [r15 + 3456], rsi              # 4741 argument a_len
	movq xmm15, qword ptr [r15 + 24]             # 4748 msg
	movq rdi, xmm15                              # 4754
	mov qword ptr [r15 + 3464], rdi              # 4759 argument b
	lea r15, [r15 + 3440]                        # 4766
	call m_bcopy                                 # 4773
	lea r15, [r15 - 3440]                        # 4778
	# uint64_t ok = p_signing(io, 1, sig, priv, mu, coins);
	movq xmm15, qword ptr [r15]                  # 4785 io
	movq rax, xmm15                              # 4790
	mov qword ptr [r15 + 3440], rax              # 4795 argument io
	mov edx, 1                                   # 4802
	mov qword ptr [r15 + 3448], rdx              # 4807 argument quick
	lea rcx, [r15 + 128]                         # 4814 &sig
	mov qword ptr [r15 + 3456], rcx              # 4821 argument sig
	movq xmm15, qword ptr [r15 + 40]             # 4828 priv
	movq rsi, xmm15                              # 4834
	mov qword ptr [r15 + 3464], rsi              # 4839 argument sk
	lea rsi, [r15 + 64]                          # 4846 &mu
	mov qword ptr [r15 + 3472], rsi              # 4850 argument mu
	movq xmm15, qword ptr [r15 + 56]             # 4857 coins
	movq rdi, xmm15                              # 4863
	mov qword ptr [r15 + 3480], rdi              # 4868 argument rnd
	lea r15, [r15 + 3440]                        # 4875
	call m_signing                               # 4882
	lea r15, [r15 - 3440]                        # 4887
	# io->reply(io->ctx, sig, 3309 * ok, sig, 0);   [ok=rax]
	mov edx, 3309                                # 4894
	imul rdx, rax                                # 4899
	mov qword ptr [r15 + 3456], rdx              # 4903 argument len
	movq xmm15, qword ptr [r15]                  # 4910 io
	movq rax, xmm15                              # 4915
	mov qword ptr [r15 + 3440], rax              # 4920 argument io
	lea rax, [r15 + 128]                         # 4927 &sig
	mov qword ptr [r15 + 3448], rax              # 4934 argument p
	mov qword ptr [r15 + 3464], rax              # 4941 argument q
	{load} xor edx, edx                          # 4948
	mov qword ptr [r15 + 3472], rdx              # 4950 argument q_len
	lea r15, [r15 + 3440]                        # 4957
	call m_out2                                  # 4964
	lea r15, [r15 - 3440]                        # 4969
	{load} xor eax, eax                          # 4976
	ret                                          # 4978
	.fill 29, 1, 204

# verify(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len)
# frame of 56944 bytes at r15: arguments and saved values from 0, out from 80, pk from 96, sig from 2048, h from 5360, A from 6896, tr from 37616, mu from 37680, c from 37744, z from 38768, t from 43888, w from 50032, b from 56176
m_verify:
	pxor xmm0, xmm0                              # 5008
	lea rax, [r15 + 80]                          # 5012 &out
	lea rdx, [r15 + 56944]                       # 5016 &next frame
.L5023:
	movdqu xmmword ptr [rax], xmm0               # 5023 zeros
	lea rax, [rax + 16]                          # 5027
	{load} cmp rax, rdx                          # 5031
	jb .L5023                                    # 5034
	# if (inp_len != 1952 || priv_len != 3309) {
	movq xmm15, qword ptr [r15 + 16]             # 5036 inp_len
	movq rax, xmm15                              # 5042
	{load} cmp rax, 1952                         # 5047
	setne cl                                     # 5054
	movzx ecx, cl                                # 5057
	movq xmm15, qword ptr [r15 + 48]             # 5060 priv_len
	movq rsi, xmm15                              # 5066
	cmp rsi, 3309                                # 5071
	setne sil                                    # 5078
	movzx esi, sil                               # 5082
	{load} or ecx, esi                           # 5086
	cmp rcx, 0                                   # 5088
	je .L5170                                    # 5092
	#   io->reply(io->ctx, out, 1, out, 0);
	movq xmm15, qword ptr [r15]                  # 5094 io
	movq rax, xmm15                              # 5099
	mov qword ptr [r15 + 56944], rax             # 5104 argument io
	lea rax, [r15 + 80]                          # 5111 &out
	mov qword ptr [r15 + 56952], rax             # 5115 argument p
	mov ecx, 1                                   # 5122
	mov qword ptr [r15 + 56960], rcx             # 5127 argument len
	mov qword ptr [r15 + 56968], rax             # 5134 argument q
	{load} xor esi, esi                          # 5141
	mov qword ptr [r15 + 56976], rsi             # 5143 argument q_len
	lea r15, [r15 + 56944]                       # 5150
	call m_out2                                  # 5157
	lea r15, [r15 - 56944]                       # 5162
	#   return;
	ret                                          # 5169
.L5170:
	# p_bcopy(pk, 1952, inp, inp_len);   [inp_len=rax]
	mov qword ptr [r15 + 56976], rax             # 5170 argument b_len
	movq xmm15, qword ptr [r15]                  # 5177 io
	movq rax, xmm15                              # 5182
	mov qword ptr [r15 + 56944], rax             # 5187 argument io
	lea rcx, [r15 + 96]                          # 5194 &pk
	mov qword ptr [r15 + 56952], rcx             # 5198 argument a
	mov esi, 1952                                # 5205
	mov qword ptr [r15 + 56960], rsi             # 5210 argument a_len
	movq xmm15, qword ptr [r15 + 8]              # 5217 inp
	movq rdi, xmm15                              # 5223
	mov qword ptr [r15 + 56968], rdi             # 5228 argument b
	lea r15, [r15 + 56944]                       # 5235
	call m_bcopy                                 # 5242
	lea r15, [r15 - 56944]                       # 5247
	# reveal(io, sig, priv, priv_len);
	{load} xor r14d, r14d                        # 5254
	movq xmm15, qword ptr [r15 + 40]             # 5257 priv
	movq r13, xmm15                              # 5263
.L5268:
	movzx eax, byte ptr [r13 + r14]              # 5268
	mov byte ptr [r15 + r14 + 2048], al          # 5274 sig
	add r14, 1                                   # 5282
	cmp r14, 3309                                # 5286
	jb .L5268                                    # 5293
	movq xmm15, qword ptr [r15]                  # 5295 io
	movq rax, xmm15                              # 5300
	mov qword ptr [r15 + 56944], rax             # 5305 argument io
	lea rdx, [r15 + 2048]                        # 5312 &sig
	mov qword ptr [r15 + 56952], rdx             # 5319 argument p
	mov ecx, 3309                                # 5326
	mov qword ptr [r15 + 56960], rcx             # 5331 argument len
	mov esi, 1                                   # 5338
	mov qword ptr [r15 + 56968], rsi             # 5343 argument word
	lea r15, [r15 + 56944]                       # 5350
	call m_out1                                  # 5357
	lea r15, [r15 - 56944]                       # 5362
	# p_unpack20(z, 1280, sig + 48, 3200);
	movq xmm15, qword ptr [r15]                  # 5369 io
	movq rax, xmm15                              # 5374
	mov qword ptr [r15 + 56944], rax             # 5379 argument io
	lea rdx, [r15 + 38768]                       # 5386 &z
	mov qword ptr [r15 + 56952], rdx             # 5393 argument a
	mov ecx, 1280                                # 5400
	mov qword ptr [r15 + 56960], rcx             # 5405 argument a_len
	lea rsi, [r15 + 2096]                        # 5412 &sig+48
	mov qword ptr [r15 + 56968], rsi             # 5419 argument o
	mov edi, 3200                                # 5426
	mov qword ptr [r15 + 56976], rdi             # 5431 argument o_len
	lea r15, [r15 + 56944]                       # 5438
	call m_unpack20                              # 5445
	lea r15, [r15 - 56944]                       # 5450
	# uint64_t ok = p_unhint(h, sig + 3248);
	movq xmm15, qword ptr [r15]                  # 5457 io
	movq rax, xmm15                              # 5462
	mov qword ptr [r15 + 56944], rax             # 5467 argument io
	lea rdx, [r15 + 5360]                        # 5474 &h
	mov qword ptr [r15 + 56952], rdx             # 5481 argument h
	lea rcx, [r15 + 5296]                        # 5488 &sig+3248
	mov qword ptr [r15 + 56960], rcx             # 5495 argument y
	lea r15, [r15 + 56944]                       # 5502
	call m_unhint                                # 5509
	lea r15, [r15 - 56944]                       # 5514
	# uint64_t vin_r = p_vin(197, 1048380, z, 1280);
	mov qword ptr [r15 + 8], rax                 # 5521 ok
	movq xmm15, qword ptr [r15]                  # 5525 io
	movq rdx, xmm15                              # 5530
	mov qword ptr [r15 + 56944], rdx             # 5535 argument io
	mov ecx, 197                                 # 5542
	mov qword ptr [r15 + 56952], rcx             # 5547 argument lo
	mov esi, 1048380                             # 5554
	mov qword ptr [r15 + 56960], rsi             # 5559 argument hi
	lea rdi, [r15 + 38768]                       # 5566 &z
	mov qword ptr [r15 + 56968], rdi             # 5573 argument a
	mov r8d, 1280                                # 5580
	mov qword ptr [r15 + 56976], r8              # 5586 argument a_len
	lea r15, [r15 + 56944]                       # 5593
	call m_vin                                   # 5600
	lea r15, [r15 - 56944]                       # 5605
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
	mov qword ptr [r15 + 56944], rax             # 5661 argument io
	lea rax, [r15 + 80]                          # 5668 &out
	mov qword ptr [r15 + 56952], rax             # 5672 argument p
	mov edx, 1                                   # 5679
	mov qword ptr [r15 + 56960], rdx             # 5684 argument len
	mov qword ptr [r15 + 56968], rax             # 5691 argument q
	{load} xor ecx, ecx                          # 5698
	mov qword ptr [r15 + 56976], rcx             # 5700 argument q_len
	lea r15, [r15 + 56944]                       # 5707
	call m_out2                                  # 5714
	lea r15, [r15 - 56944]                       # 5719
	#   return;
	ret                                          # 5726
.L5727:
	# ok = p_expand(A, pk);
	movq xmm15, qword ptr [r15]                  # 5727 io
	movq rax, xmm15                              # 5732
	mov qword ptr [r15 + 56944], rax             # 5737 argument io
	lea rdx, [r15 + 6896]                        # 5744 &A
	mov qword ptr [r15 + 56952], rdx             # 5751 argument A
	lea rcx, [r15 + 96]                          # 5758 &pk
	mov qword ptr [r15 + 56960], rcx             # 5762 argument rho
	lea r15, [r15 + 56944]                       # 5769
	call m_expand                                # 5776
	lea r15, [r15 - 56944]                       # 5781
	# uint64_t full = p_open_ball(c, sig);
	mov qword ptr [r15 + 8], rax                 # 5788 ok
	movq xmm15, qword ptr [r15]                  # 5792 io
	movq rdx, xmm15                              # 5797
	mov qword ptr [r15 + 56944], rdx             # 5802 argument io
	lea rcx, [r15 + 37744]                       # 5809 &c
	mov qword ptr [r15 + 56952], rcx             # 5816 argument c
	lea rsi, [r15 + 2048]                        # 5823 &sig
	mov qword ptr [r15 + 56960], rsi             # 5830 argument ct
	lea r15, [r15 + 56944]                       # 5837
	call m_open_ball                             # 5844
	lea r15, [r15 - 56944]                       # 5849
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
	mov qword ptr [r15 + 56944], rax             # 5905 argument io
	lea rax, [r15 + 80]                          # 5912 &out
	mov qword ptr [r15 + 56952], rax             # 5916 argument p
	mov edx, 1                                   # 5923
	mov qword ptr [r15 + 56960], rdx             # 5928 argument len
	mov qword ptr [r15 + 56968], rax             # 5935 argument q
	{load} xor ecx, ecx                          # 5942
	mov qword ptr [r15 + 56976], rcx             # 5944 argument q_len
	lea r15, [r15 + 56944]                       # 5951
	call m_out2                                  # 5958
	lea r15, [r15 - 56944]                       # 5963
	#   return;
	ret                                          # 5970
.L5971:
	# p_shake256_1(pk, 1952, tr, 64);
	movq xmm15, qword ptr [r15]                  # 5971 io
	movq rax, xmm15                              # 5976
	mov qword ptr [r15 + 56944], rax             # 5981 argument io
	lea rdx, [r15 + 96]                          # 5988 &pk
	mov qword ptr [r15 + 56952], rdx             # 5992 argument m0
	mov ecx, 1952                                # 5999
	mov qword ptr [r15 + 56960], rcx             # 6004 argument m0_len
	lea rsi, [r15 + 37616]                       # 6011 &tr
	mov qword ptr [r15 + 56968], rsi             # 6018 argument out
	mov edi, 64                                  # 6025
	mov qword ptr [r15 + 56976], rdi             # 6030 argument out_len
	lea r15, [r15 + 56944]                       # 6037
	call m_shake256_1                            # 6044
	lea r15, [r15 - 56944]                       # 6049
	# p_shake256_2(tr, 64, msg, msg_len, mu, 64);
	movq xmm15, qword ptr [r15]                  # 6056 io
	movq rax, xmm15                              # 6061
	mov qword ptr [r15 + 56944], rax             # 6066 argument io
	lea rdx, [r15 + 37616]                       # 6073 &tr
	mov qword ptr [r15 + 56952], rdx             # 6080 argument m0
	mov ecx, 64                                  # 6087
	mov qword ptr [r15 + 56960], rcx             # 6092 argument m0_len
	movq xmm15, qword ptr [r15 + 24]             # 6099 msg
	movq rsi, xmm15                              # 6105
	mov qword ptr [r15 + 56968], rsi             # 6110 argument m1
	movq xmm15, qword ptr [r15 + 32]             # 6117 msg_len
	movq rsi, xmm15                              # 6123
	mov qword ptr [r15 + 56976], rsi             # 6128 argument m1_len
	lea rsi, [r15 + 37680]                       # 6135 &mu
	mov qword ptr [r15 + 56984], rsi             # 6142 argument out
	mov qword ptr [r15 + 56992], rcx             # 6149 argument out_len
	lea r15, [r15 + 56944]                       # 6156
	call m_shake256_2                            # 6163
	lea r15, [r15 - 56944]                       # 6168
	# p_ffrom(524288, z, 1280);
	movq xmm15, qword ptr [r15]                  # 6175 io
	movq rax, xmm15                              # 6180
	mov qword ptr [r15 + 56944], rax             # 6185 argument io
	mov edx, 524288                              # 6192
	mov qword ptr [r15 + 56952], rdx             # 6197 argument x
	lea rcx, [r15 + 38768]                       # 6204 &z
	mov qword ptr [r15 + 56960], rcx             # 6211 argument a
	mov esi, 1280                                # 6218
	mov qword ptr [r15 + 56968], rsi             # 6223 argument a_len
	lea r15, [r15 + 56944]                       # 6230
	call m_ffrom                                 # 6237
	lea r15, [r15 - 56944]                       # 6242
	# p_unpack10(t, 1536, pk + 32, 1920);
	movq xmm15, qword ptr [r15]                  # 6249 io
	movq rax, xmm15                              # 6254
	mov qword ptr [r15 + 56944], rax             # 6259 argument io
	lea rdx, [r15 + 43888]                       # 6266 &t
	mov qword ptr [r15 + 56952], rdx             # 6273 argument a
	mov ecx, 1536                                # 6280
	mov qword ptr [r15 + 56960], rcx             # 6285 argument a_len
	lea rsi, [r15 + 128]                         # 6292 &pk+32
	mov qword ptr [r15 + 56968], rsi             # 6299 argument o
	mov edi, 1920                                # 6306
	mov qword ptr [r15 + 56976], rdi             # 6311 argument o_len
	lea r15, [r15 + 56944]                       # 6318
	call m_unpack10                              # 6325
	lea r15, [r15 - 56944]                       # 6330
	# for (uint64_t n = 0; n < 1536; n++) {
	{load} xor r14d, r14d                        # 6337
.L6340:
	#   t[n] = 8192 * t[n];   [n=r14]
	mov eax, dword ptr [r15 + 4*r14 + 43888]     # 6340 t
	imul eax, eax, 8192                          # 6348
	mov dword ptr [r15 + 4*r14 + 43888], eax     # 6354 t
	# }   [n=r14]
	add r14, 1                                   # 6362
	cmp r14, 1536                                # 6366
	jb .L6340                                    # 6373
	# p_fback(w, A, z, c, t);
	movq xmm15, qword ptr [r15]                  # 6375 io
	movq rax, xmm15                              # 6380
	mov qword ptr [r15 + 56944], rax             # 6385 argument io
	lea rdx, [r15 + 50032]                       # 6392 &w
	mov qword ptr [r15 + 56952], rdx             # 6399 argument w
	lea rcx, [r15 + 6896]                        # 6406 &A
	mov qword ptr [r15 + 56960], rcx             # 6413 argument A
	lea rsi, [r15 + 38768]                       # 6420 &z
	mov qword ptr [r15 + 56968], rsi             # 6427 argument z
	lea rdi, [r15 + 37744]                       # 6434 &c
	mov qword ptr [r15 + 56976], rdi             # 6441 argument c
	lea r8, [r15 + 43888]                        # 6448 &t
	mov qword ptr [r15 + 56984], r8              # 6455 argument t
	lea r15, [r15 + 56944]                       # 6462
	call m_fback                                 # 6469
	lea r15, [r15 - 56944]                       # 6474
	# for (uint64_t n = 0; n < 768; n++) {
	{load} xor r14d, r14d                        # 6481
.L6484:
	#   uint32_t use_hint_r = p_use_hint(h[2 * n], w[2 * n]);   [n=r14]
	mov eax, 2                                   # 6484
	imul rax, r14                                # 6489
	movzx eax, byte ptr [r15 + rax + 5360]       # 6493 h
	mov edx, 2                                   # 6502
	imul rdx, r14                                # 6507
	mov edx, dword ptr [r15 + 4*rdx + 50032]     # 6511 w
	#     use_hint: uint32_t u = p_top(r);   [r=rdx]
	#       top: return (((a + 127) >> 7) * 1025 + 2097152) >> 22;   [a=rdx]
	{load} mov rcx, rdx                          # 6519
	add ecx, 127                                 # 6522
	shr ecx, 7                                   # 6525
	imul ecx, ecx, 1025                          # 6528
	add ecx, 2097152                             # 6534
	shr ecx, 22                                  # 6540
	#     use_hint: if (h == 1) {   [h=rax]
	cmp rax, 1                                   # 6543
	jne .L6568                                   # 6547
	#       use_hint: if (u * 523776 < r) {   [u=rcx r=rdx]
	imul eax, ecx, 523776                        # 6549
	{load} cmp rax, rdx                          # 6555
	jae .L6565                                   # 6558
	#         use_hint: u += 1;   [u=rcx]
	add ecx, 1                                   # 6560
	jmp .L6568                                   # 6563
.L6565:
	#       use_hint: } else {
	#         use_hint: u += 15;   [u=rcx]
	add ecx, 15                                  # 6565
.L6568:
	#     use_hint: return u & 15;   [u=rcx]
	and ecx, 15                                  # 6568
	#   uint32_t use_hint_r_2 = p_use_hint(h[2 * n + 1], w[2 * n + 1]);   [n=r14]
	mov eax, 2                                   # 6571
	imul rax, r14                                # 6576
	movzx eax, byte ptr [r15 + rax + 5361]       # 6580 h+1
	mov edx, 2                                   # 6589
	imul rdx, r14                                # 6594
	mov edx, dword ptr [r15 + 4*rdx + 50036]     # 6598 w+4
	#     use_hint: uint32_t u = p_top(r);   [r=rdx]
	#       top: return (((a + 127) >> 7) * 1025 + 2097152) >> 22;   [a=rdx]
	{load} mov rsi, rdx                          # 6606
	add esi, 127                                 # 6609
	shr esi, 7                                   # 6612
	imul esi, esi, 1025                          # 6615
	add esi, 2097152                             # 6621
	shr esi, 22                                  # 6627
	#     use_hint: if (h == 1) {   [h=rax]
	cmp rax, 1                                   # 6630
	jne .L6655                                   # 6634
	#       use_hint: if (u * 523776 < r) {   [u=rsi r=rdx]
	imul eax, esi, 523776                        # 6636
	{load} cmp rax, rdx                          # 6642
	jae .L6652                                   # 6645
	#         use_hint: u += 1;   [u=rsi]
	add esi, 1                                   # 6647
	jmp .L6655                                   # 6650
.L6652:
	#       use_hint: } else {
	#         use_hint: u += 15;   [u=rsi]
	add esi, 15                                  # 6652
.L6655:
	#     use_hint: return u & 15;   [u=rsi]
	and esi, 15                                  # 6655
	#   b[n] = (uint8_t)(use_hint_r + 16 * use_hint_r_2);   [use_hint_r_2=rsi use_hint_r=rcx n=r14]
	imul esi, esi, 16                            # 6658
	{load} add ecx, esi                          # 6661
	mov byte ptr [r15 + r14 + 56176], cl         # 6663 b
	# }   [n=r14]
	add r14, 1                                   # 6671
	cmp r14, 768                                 # 6675
	jb .L6484                                    # 6682
	# p_shake256_2(mu, 64, b, 768, tr, 48);
	movq xmm15, qword ptr [r15]                  # 6688 io
	movq rax, xmm15                              # 6693
	mov qword ptr [r15 + 56944], rax             # 6698 argument io
	lea rdx, [r15 + 37680]                       # 6705 &mu
	mov qword ptr [r15 + 56952], rdx             # 6712 argument m0
	mov ecx, 64                                  # 6719
	mov qword ptr [r15 + 56960], rcx             # 6724 argument m0_len
	lea rsi, [r15 + 56176]                       # 6731 &b
	mov qword ptr [r15 + 56968], rsi             # 6738 argument m1
	mov edi, 768                                 # 6745
	mov qword ptr [r15 + 56976], rdi             # 6750 argument m1_len
	lea r8, [r15 + 37616]                        # 6757 &tr
	mov qword ptr [r15 + 56984], r8              # 6764 argument out
	mov r9d, 48                                  # 6771
	mov qword ptr [r15 + 56992], r9              # 6777 argument out_len
	lea r15, [r15 + 56944]                       # 6784
	call m_shake256_2                            # 6791
	lea r15, [r15 - 56944]                       # 6796
	# uint64_t same_r = p_same(tr, 48, sig, 48);
	movq xmm15, qword ptr [r15]                  # 6803 io
	movq rax, xmm15                              # 6808
	mov qword ptr [r15 + 56944], rax             # 6813 argument io
	lea rdx, [r15 + 37616]                       # 6820 &tr
	mov qword ptr [r15 + 56952], rdx             # 6827 argument a
	mov ecx, 48                                  # 6834
	mov qword ptr [r15 + 56960], rcx             # 6839 argument a_len
	lea rsi, [r15 + 2048]                        # 6846 &sig
	mov qword ptr [r15 + 56968], rsi             # 6853 argument b
	mov qword ptr [r15 + 56976], rcx             # 6860 argument b_len
	lea r15, [r15 + 56944]                       # 6867
	call m_same                                  # 6874
	lea r15, [r15 - 56944]                       # 6879
	# uint8_t same_r_2 = (uint8_t)same_r;   [same_r=rax]
	# out[0] = same_r_2;   [same_r_2=rax]
	mov byte ptr [r15 + 80], al                  # 6886 out
	# io->reply(io->ctx, out, 1, out, 0);
	movq xmm15, qword ptr [r15]                  # 6890 io
	movq rax, xmm15                              # 6895
	mov qword ptr [r15 + 56944], rax             # 6900 argument io
	lea rax, [r15 + 80]                          # 6907 &out
	mov qword ptr [r15 + 56952], rax             # 6911 argument p
	mov edx, 1                                   # 6918
	mov qword ptr [r15 + 56960], rdx             # 6923 argument len
	mov qword ptr [r15 + 56968], rax             # 6930 argument q
	{load} xor ecx, ecx                          # 6937
	mov qword ptr [r15 + 56976], rcx             # 6939 argument q_len
	lea r15, [r15 + 56944]                       # 6946
	call m_out2                                  # 6953
	lea r15, [r15 - 56944]                       # 6958
	{load} xor eax, eax                          # 6965
	ret                                          # 6967
	.fill 24, 1, 204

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

# fback(uint32_t w[restrict 1536], const uint32_t A[7680], const uint32_t z[1280], const uint32_t c[256], const uint32_t t[1536])
# frame of 6192 bytes at r15: arguments and saved values from 0, y from 48, u from 5168
m_fback:
	pxor xmm0, xmm0                              # 7088
	lea rax, [r15 + 48]                          # 7092 &y
	lea rdx, [r15 + 6192]                        # 7096 &next frame
.L7103:
	movdqu xmmword ptr [rax], xmm0               # 7103 zeros
	lea rax, [rax + 16]                          # 7107
	{load} cmp rax, rdx                          # 7111
	jb .L7103                                    # 7114
	# p_vcopy(y, 1280, z, 1280);
	movq xmm15, qword ptr [r15]                  # 7116 io
	movq rax, xmm15                              # 7121
	mov qword ptr [r15 + 6192], rax              # 7126 argument io
	lea rcx, [r15 + 48]                          # 7133 &y
	mov qword ptr [r15 + 6200], rcx              # 7137 argument a
	mov esi, 1280                                # 7144
	mov qword ptr [r15 + 6208], rsi              # 7149 argument a_len
	movq xmm15, qword ptr [r15 + 24]             # 7156 z
	movq rdi, xmm15                              # 7162
	mov qword ptr [r15 + 6216], rdi              # 7167 argument b
	mov qword ptr [r15 + 6224], rsi              # 7174 argument b_len
	lea r15, [r15 + 6192]                        # 7181
	call m_vcopy                                 # 7188
	lea r15, [r15 - 6192]                        # 7193
	# for (uint64_t i = 0; i < 5; i++) {
	{load} xor r14d, r14d                        # 7200
	movq xmm15, qword ptr [r15]                  # 7203 io
	movq r13, xmm15                              # 7208
.L7213:
	#   p_forth(y + 256 * i);   [i=r14 io=r13]
	mov eax, 256                                 # 7213
	imul rax, r14                                # 7218
	lea rax, [r15 + 4*rax + 48]                  # 7222 &y
	mov qword ptr [r15 + 24], r14                # 7227 i
	mov qword ptr [r15 + 6192], r13              # 7231 argument io
	mov qword ptr [r15 + 6200], rax              # 7238 argument a
	lea r15, [r15 + 6192]                        # 7245
	call m_forth                                 # 7252
	lea r15, [r15 - 6192]                        # 7257
	# }
	movq xmm15, qword ptr [r15 + 24]             # 7264 i
	movq r14, xmm15                              # 7270
	add r14, 1                                   # 7275
	movq xmm15, qword ptr [r15]                  # 7279 io
	movq r13, xmm15                              # 7284
	cmp r14, 5                                   # 7289
	jb .L7213                                    # 7293
	# for (uint64_t r = 0; r < 6; r++) {
	{load} xor r14d, r14d                        # 7295
	movq xmm15, qword ptr [r15 + 40]             # 7298 t
	movq r12, xmm15                              # 7304
.L7309:
	#   p_vcopy(u, 256, t + 256 * r, 256);   [r=r14 t=r12 io=r13]
	mov eax, 256                                 # 7309
	imul rax, r14                                # 7314
	lea rax, [r12 + 4*rax]                       # 7318
	mov qword ptr [r15 + 24], r14                # 7322 r
	mov qword ptr [r15 + 6192], r13              # 7326 argument io
	mov qword ptr [r15 + 6216], rax              # 7333 argument b
	lea rax, [r15 + 5168]                        # 7340 &u
	mov qword ptr [r15 + 6200], rax              # 7347 argument a
	mov edx, 256                                 # 7354
	mov qword ptr [r15 + 6208], rdx              # 7359 argument a_len
	mov qword ptr [r15 + 6224], rdx              # 7366 argument b_len
	lea r15, [r15 + 6192]                        # 7373
	call m_vcopy                                 # 7380
	lea r15, [r15 - 6192]                        # 7385
	#   p_forth(u);
	movq xmm15, qword ptr [r15]                  # 7392 io
	movq rax, xmm15                              # 7397
	mov qword ptr [r15 + 6192], rax              # 7402 argument io
	lea rdx, [r15 + 5168]                        # 7409 &u
	mov qword ptr [r15 + 6200], rdx              # 7416 argument a
	lea r15, [r15 + 6192]                        # 7423
	call m_forth                                 # 7430
	lea r15, [r15 - 6192]                        # 7435
	#   p_frow(w + 256 * r, A + 1280 * r, y);
	mov eax, 256                                 # 7442
	movq xmm15, qword ptr [r15 + 24]             # 7447 r
	movq rdx, xmm15                              # 7453
	imul rax, rdx                                # 7458
	movq xmm15, qword ptr [r15 + 8]              # 7462 w
	movq rcx, xmm15                              # 7468
	lea rax, [rcx + 4*rax]                       # 7473
	mov esi, 1280                                # 7477
	imul rsi, rdx                                # 7482
	movq xmm15, qword ptr [r15 + 16]             # 7486 A
	movq rdi, xmm15                              # 7492
	lea rsi, [rdi + 4*rsi]                       # 7497
	mov qword ptr [r15 + 6200], rax              # 7501 argument w
	mov qword ptr [r15 + 6208], rsi              # 7508 argument A
	movq xmm15, qword ptr [r15]                  # 7515 io
	movq rax, xmm15                              # 7520
	mov qword ptr [r15 + 6192], rax              # 7525 argument io
	lea rsi, [r15 + 48]                          # 7532 &y
	mov qword ptr [r15 + 6216], rsi              # 7536 argument y
	lea r15, [r15 + 6192]                        # 7543
	call m_frow                                  # 7550
	lea r15, [r15 - 6192]                        # 7555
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
	mov edx, dword ptr [r15 + 4*r13 + 5168]      # 7602 u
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
	mov qword ptr [r15 + 6200], rax              # 7733 argument a
	movq xmm15, qword ptr [r15]                  # 7740 io
	movq rax, xmm15                              # 7745
	mov qword ptr [r15 + 6192], rax              # 7750 argument io
	lea r15, [r15 + 6192]                        # 7757
	call m_backward                              # 7764
	lea r15, [r15 - 6192]                        # 7769
	# }
	movq xmm15, qword ptr [r15 + 24]             # 7776 r
	movq r14, xmm15                              # 7782
	add r14, 1                                   # 7787
	movq xmm15, qword ptr [r15]                  # 7791 io
	movq r13, xmm15                              # 7796
	movq xmm15, qword ptr [r15 + 40]             # 7801 t
	movq r12, xmm15                              # 7807
	cmp r14, 6                                   # 7812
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

# unhint(uint8_t h[restrict 1536], const uint8_t y[61])
# frame of 32 bytes at r15: arguments and saved values from 0
m_unhint:
	# p_bzero(h, 1536);
	movq xmm15, qword ptr [r15]                  # 8192 io
	movq rax, xmm15                              # 8197
	mov qword ptr [r15 + 32], rax                # 8202 argument io
	movq xmm15, qword ptr [r15 + 8]              # 8206 h
	movq rax, xmm15                              # 8212
	mov qword ptr [r15 + 40], rax                # 8217 argument a
	mov edx, 1536                                # 8221
	mov qword ptr [r15 + 48], rdx                # 8226 argument a_len
	lea r15, [r15 + 32]                          # 8230
	call m_bzero                                 # 8234
	lea r15, [r15 - 32]                          # 8239
	# uint64_t ok = 1;
	# uint64_t a = 0;
	# for (uint64_t i = 0; i < 6; i++) {
	mov r14d, 1                                  # 8243
	{load} xor r13d, r13d                        # 8249
	{load} xor r12d, r12d                        # 8252
	movq xmm15, qword ptr [r15 + 16]             # 8255 y
	movq rbx, xmm15                              # 8261
	{load} mov r11, r14                          # 8266
.L8269:
	#   uint64_t e = y[55 + i];   [y=rbx i=r12]
	movzx eax, byte ptr [rbx + r12 + 55]         # 8269 y+55
	#   if (e < a || 55 < e) {   [e=rax a=r13]
	{load} cmp rax, r13                          # 8275
	setb dl                                      # 8278
	movzx edx, dl                                # 8281
	cmp rax, 55                                  # 8284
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
	cmp r12, 6                                   # 8396
	jb .L8269                                    # 8400
	# for (uint64_t j = a; j < 55; j++) {   [a=r13]
	cmp r13, 55                                  # 8406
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
	cmp r13, 55                                  # 8430
	jb .L8412                                    # 8434
.L8436:
	# return ok;
	{load} mov rax, r14                          # 8436
	ret                                          # 8439
	.fill 24, 1, 204

# signing(const mldsa_io *io, uint64_t quick, uint8_t sig[3309], const uint8_t sk[4032], const uint8_t mu[64], const uint8_t rnd[32])
# frame of 43152 bytes at r15: arguments and saved values from 0, rho from 48, seed from 80, A from 144, s from 30864, t from 37008
m_signing:
	pxor xmm0, xmm0                              # 8464
	lea rax, [r15 + 48]                          # 8468 &rho
	lea rdx, [r15 + 43152]                       # 8472 &next frame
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
	mov qword ptr [r15 + 43152], rax             # 8537 argument io
	lea rdx, [r15 + 48]                          # 8544 &rho
	mov qword ptr [r15 + 43160], rdx             # 8548 argument p
	mov ecx, 32                                  # 8555
	mov qword ptr [r15 + 43168], rcx             # 8560 argument len
	mov esi, 1                                   # 8567
	mov qword ptr [r15 + 43176], rsi             # 8572 argument word
	lea r15, [r15 + 43152]                       # 8579
	call m_out1                                  # 8586
	lea r15, [r15 - 43152]                       # 8591
	# uint64_t v = 2;
	# uint64_t ok = p_expand(A, rho);
	movq xmm15, qword ptr [r15]                  # 8598 io
	movq rax, xmm15                              # 8603
	mov qword ptr [r15 + 43152], rax             # 8608 argument io
	lea rdx, [r15 + 144]                         # 8615 &A
	mov qword ptr [r15 + 43160], rdx             # 8622 argument A
	lea rcx, [r15 + 48]                          # 8629 &rho
	mov qword ptr [r15 + 43168], rcx             # 8633 argument rho
	lea r15, [r15 + 43152]                       # 8640
	call m_expand                                # 8647
	lea r15, [r15 - 43152]                       # 8652
	# if (ok == 1) {   [ok=rax]
	mov edx, 2                                   # 8659
	cmp rax, 1                                   # 8664
	jne .L9487                                   # 8668
	#   p_shake256_3(sk + 32, 32, rnd, 32, mu, 64, seed, 64);
	movq xmm15, qword ptr [r15 + 24]             # 8674 sk
	movq rax, xmm15                              # 8680
	lea rcx, [rax + 32]                          # 8685
	mov qword ptr [r15 + 43160], rcx             # 8689 argument m0
	movq xmm15, qword ptr [r15]                  # 8696 io
	movq rcx, xmm15                              # 8701
	mov qword ptr [r15 + 43152], rcx             # 8706 argument io
	mov esi, 32                                  # 8713
	mov qword ptr [r15 + 43168], rsi             # 8718 argument m0_len
	movq xmm15, qword ptr [r15 + 40]             # 8725 rnd
	movq rdi, xmm15                              # 8731
	mov qword ptr [r15 + 43176], rdi             # 8736 argument m1
	mov qword ptr [r15 + 43184], rsi             # 8743 argument m1_len
	movq xmm15, qword ptr [r15 + 32]             # 8750 mu
	movq rdi, xmm15                              # 8756
	mov qword ptr [r15 + 43192], rdi             # 8761 argument m2
	mov r8d, 64                                  # 8768
	mov qword ptr [r15 + 43200], r8              # 8774 argument m2_len
	lea r9, [r15 + 80]                           # 8781 &seed
	mov qword ptr [r15 + 43208], r9              # 8785 argument out
	mov qword ptr [r15 + 43216], r8              # 8792 argument out_len
	lea r15, [r15 + 43152]                       # 8799
	call m_shake256_3                            # 8806
	lea r15, [r15 - 43152]                       # 8811
	#   p_secrets(s, sk + 128);
	movq xmm15, qword ptr [r15 + 24]             # 8818 sk
	movq rax, xmm15                              # 8824
	lea rdx, [rax + 128]                         # 8829
	mov qword ptr [r15 + 43168], rdx             # 8836 argument x
	movq xmm15, qword ptr [r15]                  # 8843 io
	movq rdx, xmm15                              # 8848
	mov qword ptr [r15 + 43152], rdx             # 8853 argument io
	lea rcx, [r15 + 30864]                       # 8860 &s
	mov qword ptr [r15 + 43160], rcx             # 8867 argument s
	lea r15, [r15 + 43152]                       # 8874
	call m_secrets                               # 8881
	lea r15, [r15 - 43152]                       # 8886
	#   p_unpack13(t, 1536, sk + 1536, 2496);
	movq xmm15, qword ptr [r15 + 24]             # 8893 sk
	movq rax, xmm15                              # 8899
	lea rax, [rax + 1536]                        # 8904
	mov qword ptr [r15 + 43176], rax             # 8911 argument o
	movq xmm15, qword ptr [r15]                  # 8918 io
	movq rax, xmm15                              # 8923
	mov qword ptr [r15 + 43152], rax             # 8928 argument io
	lea rdx, [r15 + 37008]                       # 8935 &t
	mov qword ptr [r15 + 43160], rdx             # 8942 argument a
	mov ecx, 1536                                # 8949
	mov qword ptr [r15 + 43168], rcx             # 8954 argument a_len
	mov esi, 2496                                # 8961
	mov qword ptr [r15 + 43184], rsi             # 8966 argument o_len
	lea r15, [r15 + 43152]                       # 8973
	call m_unpack13                              # 8980
	lea r15, [r15 - 43152]                       # 8985
	#   p_ffrom(4096, t, 1536);
	movq xmm15, qword ptr [r15]                  # 8992 io
	movq rax, xmm15                              # 8997
	mov qword ptr [r15 + 43152], rax             # 9002 argument io
	mov edx, 4096                                # 9009
	mov qword ptr [r15 + 43160], rdx             # 9014 argument x
	lea rcx, [r15 + 37008]                       # 9021 &t
	mov qword ptr [r15 + 43168], rcx             # 9028 argument a
	mov esi, 1536                                # 9035
	mov qword ptr [r15 + 43176], rsi             # 9040 argument a_len
	lea r15, [r15 + 43152]                       # 9047
	call m_ffrom                                 # 9054
	lea r15, [r15 - 43152]                       # 9059
	#   p_fntts(t, 1536);
	movq xmm15, qword ptr [r15]                  # 9066 io
	movq rax, xmm15                              # 9071
	mov qword ptr [r15 + 43152], rax             # 9076 argument io
	lea rdx, [r15 + 37008]                       # 9083 &t
	mov qword ptr [r15 + 43160], rdx             # 9090 argument a
	mov ecx, 1536                                # 9097
	mov qword ptr [r15 + 43168], rcx             # 9102 argument a_len
	lea r15, [r15 + 43152]                       # 9109
	call m_fntts                                 # 9116
	lea r15, [r15 - 43152]                       # 9121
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
	#         v = p_quick_pass(io, 5 * i, sig, A, s, t, mu, seed);   [i=r13 sig=rbx mu=r11 io=r12]
	mov edx, 5                                   # 9193
	imul rdx, r13                                # 9198
	mov qword ptr [r15 + 24], r13                # 9202 i
	mov qword ptr [r15 + 43152], r12             # 9206 argument io
	mov qword ptr [r15 + 43160], rdx             # 9213 argument k
	mov qword ptr [r15 + 43168], rbx             # 9220 argument sig
	mov qword ptr [r15 + 43200], r11             # 9227 argument mu
	lea rdx, [r15 + 144]                         # 9234 &A
	mov qword ptr [r15 + 43176], rdx             # 9241 argument A
	lea rcx, [r15 + 30864]                       # 9248 &s
	mov qword ptr [r15 + 43184], rcx             # 9255 argument s
	lea rsi, [r15 + 37008]                       # 9262 &t
	mov qword ptr [r15 + 43192], rsi             # 9269 argument t
	lea rdi, [r15 + 80]                          # 9276 &seed
	mov qword ptr [r15 + 43208], rdi             # 9280 argument rho
	lea r15, [r15 + 43152]                       # 9287
	call m_quick_pass                            # 9294
	lea r15, [r15 - 43152]                       # 9299
	jmp .L9421                                   # 9306
.L9308:
	#       } else {
	#         v = p_quiet_pass(io, 5 * i, sig, A, s, t, mu, seed);   [i=r13 sig=rbx mu=r11 io=r12]
	mov edx, 5                                   # 9308
	imul rdx, r13                                # 9313
	mov qword ptr [r15 + 24], r13                # 9317 i
	mov qword ptr [r15 + 43152], r12             # 9321 argument io
	mov qword ptr [r15 + 43160], rdx             # 9328 argument k
	mov qword ptr [r15 + 43168], rbx             # 9335 argument sig
	mov qword ptr [r15 + 43200], r11             # 9342 argument mu
	lea rdx, [r15 + 144]                         # 9349 &A
	mov qword ptr [r15 + 43176], rdx             # 9356 argument A
	lea rcx, [r15 + 30864]                       # 9363 &s
	mov qword ptr [r15 + 43184], rcx             # 9370 argument s
	lea rsi, [r15 + 37008]                       # 9377 &t
	mov qword ptr [r15 + 43192], rsi             # 9384 argument t
	lea rdi, [r15 + 80]                          # 9391 &seed
	mov qword ptr [r15 + 43208], rdi             # 9395 argument rho
	lea r15, [r15 + 43152]                       # 9402
	call m_quiet_pass                            # 9409
	lea r15, [r15 - 43152]                       # 9414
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

# quiet_pass(const mldsa_io *io, uint64_t k, uint8_t sig[3309], const uint32_t A[7680], const uint32_t s[1536], const uint32_t t[1536], const uint8_t mu[64], const uint8_t rho[64])
# frame of 20096 bytes at r15: arguments and saved values from 0, scratch from 64, ct from 80, c from 128, z from 1152, w from 6272, h from 12416, p from 13952
m_quiet_pass:
	pxor xmm0, xmm0                              # 9520
	lea rax, [r15 + 64]                          # 9524 &scratch
	lea rdx, [r15 + 20096]                       # 9528 &next frame
.L9535:
	movdqu xmmword ptr [rax], xmm0               # 9535 zeros
	lea rax, [rax + 16]                          # 9539
	{load} cmp rax, rdx                          # 9543
	jb .L9535                                    # 9546
	# p_commit_to(k, ct, z, w, A, mu, rho);
	movq xmm15, qword ptr [r15]                  # 9548 io
	movq rax, xmm15                              # 9553
	mov qword ptr [r15 + 20096], rax             # 9558 argument io
	movq xmm15, qword ptr [r15 + 8]              # 9565 k
	movq rcx, xmm15                              # 9571
	mov qword ptr [r15 + 20104], rcx             # 9576 argument k
	lea rcx, [r15 + 80]                          # 9583 &ct
	mov qword ptr [r15 + 20112], rcx             # 9587 argument ct
	lea rsi, [r15 + 1152]                        # 9594 &z
	mov qword ptr [r15 + 20120], rsi             # 9601 argument y
	lea rdi, [r15 + 6272]                        # 9608 &w
	mov qword ptr [r15 + 20128], rdi             # 9615 argument w
	movq xmm15, qword ptr [r15 + 24]             # 9622 A
	movq r8, xmm15                               # 9628
	mov qword ptr [r15 + 20136], r8              # 9633 argument A
	movq xmm15, qword ptr [r15 + 48]             # 9640 mu
	movq r8, xmm15                               # 9646
	mov qword ptr [r15 + 20144], r8              # 9651 argument mu
	movq xmm15, qword ptr [r15 + 56]             # 9658 rho
	movq r8, xmm15                               # 9664
	mov qword ptr [r15 + 20152], r8              # 9669 argument rho
	lea r15, [r15 + 20096]                       # 9676
	call m_commit_to                             # 9683
	lea r15, [r15 - 20096]                       # 9688
	# uint32_t full = p_hidden_ball(c, ct);
	movq xmm15, qword ptr [r15]                  # 9695 io
	movq rax, xmm15                              # 9700
	mov qword ptr [r15 + 20096], rax             # 9705 argument io
	lea rdx, [r15 + 128]                         # 9712 &c
	mov qword ptr [r15 + 20104], rdx             # 9719 argument c
	lea rcx, [r15 + 80]                          # 9726 &ct
	mov qword ptr [r15 + 20112], rcx             # 9730 argument ct
	lea r15, [r15 + 20096]                       # 9737
	call m_hidden_ball                           # 9744
	lea r15, [r15 - 20096]                       # 9749
	# uint32_t f = p_lows_joint(w, p, s, c);
	mov qword ptr [r15 + 8], rax                 # 9756 full
	movq xmm15, qword ptr [r15]                  # 9760 io
	movq rdx, xmm15                              # 9765
	mov qword ptr [r15 + 20096], rdx             # 9770 argument io
	lea rcx, [r15 + 6272]                        # 9777 &w
	mov qword ptr [r15 + 20104], rcx             # 9784 argument w
	lea rsi, [r15 + 13952]                       # 9791 &p
	mov qword ptr [r15 + 20112], rsi             # 9798 argument v
	movq xmm15, qword ptr [r15 + 32]             # 9805 s
	movq rdi, xmm15                              # 9811
	mov qword ptr [r15 + 20120], rdi             # 9816 argument s
	lea rdi, [r15 + 128]                         # 9823 &c
	mov qword ptr [r15 + 20128], rdi             # 9830 argument c
	lea r15, [r15 + 20096]                       # 9837
	call m_lows_joint                            # 9844
	lea r15, [r15 - 20096]                       # 9849
	# uint32_t g = p_answer_joint(z, p);
	mov qword ptr [r15 + 24], rax                # 9856 f
	movq xmm15, qword ptr [r15]                  # 9860 io
	movq rdx, xmm15                              # 9865
	mov qword ptr [r15 + 20096], rdx             # 9870 argument io
	lea rcx, [r15 + 1152]                        # 9877 &z
	mov qword ptr [r15 + 20104], rcx             # 9884 argument z
	lea rsi, [r15 + 13952]                       # 9891 &p
	mov qword ptr [r15 + 20112], rsi             # 9898 argument v
	lea r15, [r15 + 20096]                       # 9905
	call m_answer_joint                          # 9912
	lea r15, [r15 - 20096]                       # 9917
	# uint32_t e = p_hinted(h, w, t, c);
	mov qword ptr [r15 + 32], rax                # 9924 g
	movq xmm15, qword ptr [r15]                  # 9928 io
	movq rdx, xmm15                              # 9933
	mov qword ptr [r15 + 20096], rdx             # 9938 argument io
	lea rcx, [r15 + 12416]                       # 9945 &h
	mov qword ptr [r15 + 20104], rcx             # 9952 argument h
	lea rsi, [r15 + 6272]                        # 9959 &w
	mov qword ptr [r15 + 20112], rsi             # 9966 argument r
	movq xmm15, qword ptr [r15 + 40]             # 9973 t
	movq rdi, xmm15                              # 9979
	mov qword ptr [r15 + 20120], rdi             # 9984 argument t
	lea rdi, [r15 + 128]                         # 9991 &c
	mov qword ptr [r15 + 20128], rdi             # 9998 argument c
	lea r15, [r15 + 20096]                       # 10005
	call m_hinted                                # 10012
	lea r15, [r15 - 20096]                       # 10017
	# uint32_t u = (full & (1 - (f | g | e))) + 2 * (1 - full);   [e=rax]
	movq xmm15, qword ptr [r15 + 24]             # 10024 f
	movq rdx, xmm15                              # 10030
	movq xmm15, qword ptr [r15 + 32]             # 10035 g
	movq rcx, xmm15                              # 10041
	{load} or edx, ecx                           # 10046
	{load} or edx, eax                           # 10048
	mov eax, 1                                   # 10050
	{load} sub eax, edx                          # 10055
	movq xmm15, qword ptr [r15 + 8]              # 10057 full
	movq rdx, xmm15                              # 10063
	{load} and eax, edx                          # 10068
	mov ecx, 1                                   # 10070
	{load} sub ecx, edx                          # 10075
	imul ecx, ecx, 2                             # 10077
	{load} add eax, ecx                          # 10080
	# uint64_t v = (uint64_t)reveal64(io, u);   [u=rax]
	mov qword ptr [r15 + 64], rax                # 10082 scratch
	movq xmm15, qword ptr [r15]                  # 10086 io
	movq rax, xmm15                              # 10091
	mov qword ptr [r15 + 20096], rax             # 10096 argument io
	lea rdx, [r15 + 64]                          # 10103 &scratch
	mov qword ptr [r15 + 20104], rdx             # 10107 argument p
	mov ecx, 8                                   # 10114
	mov qword ptr [r15 + 20112], rcx             # 10119 argument len
	mov qword ptr [r15 + 20120], rcx             # 10126 argument word
	lea r15, [r15 + 20096]                       # 10133
	call m_out1                                  # 10140
	lea r15, [r15 - 20096]                       # 10145
	mov rax, qword ptr [r15 + 64]                # 10152 scratch
	# if (v == 1) {   [v=rax]
	cmp rax, 1                                   # 10156
	jne .L10365                                  # 10160
	#   reveal(io, sig, ct, 48);
	{load} xor r14d, r14d                        # 10166
	movq xmm15, qword ptr [r15 + 16]             # 10169 sig
	movq r13, xmm15                              # 10175
.L10180:
	movzx edx, byte ptr [r15 + r14 + 80]         # 10180 ct
	mov byte ptr [r13 + r14], dl                 # 10186 sig
	add r14, 1                                   # 10191
	cmp r14, 48                                  # 10195
	jb .L10180                                   # 10199
	mov qword ptr [r15 + 8], rax                 # 10201 v
	mov qword ptr [r15 + 20104], r13             # 10205 argument p
	movq xmm15, qword ptr [r15]                  # 10212 io
	movq rdx, xmm15                              # 10217
	mov qword ptr [r15 + 20096], rdx             # 10222 argument io
	mov ecx, 48                                  # 10229
	mov qword ptr [r15 + 20112], rcx             # 10234 argument len
	mov esi, 1                                   # 10241
	mov qword ptr [r15 + 20120], rsi             # 10246 argument word
	lea r15, [r15 + 20096]                       # 10253
	call m_out1                                  # 10260
	lea r15, [r15 - 20096]                       # 10265
	#   p_finish(io, sig, z, h);
	movq xmm15, qword ptr [r15]                  # 10272 io
	movq rax, xmm15                              # 10277
	mov qword ptr [r15 + 20096], rax             # 10282 argument io
	movq xmm15, qword ptr [r15 + 16]             # 10289 sig
	movq rax, xmm15                              # 10295
	mov qword ptr [r15 + 20104], rax             # 10300 argument sig
	lea rax, [r15 + 1152]                        # 10307 &z
	mov qword ptr [r15 + 20112], rax             # 10314 argument z
	lea rdx, [r15 + 12416]                       # 10321 &h
	mov qword ptr [r15 + 20120], rdx             # 10328 argument h
	lea r15, [r15 + 20096]                       # 10335
	call m_finish                                # 10342
	lea r15, [r15 - 20096]                       # 10347
	movq xmm15, qword ptr [r15 + 8]              # 10354 v
	movq rax, xmm15                              # 10360
.L10365:
	# return v;
	ret                                          # 10365
	.fill 18, 1, 204

# hidden_ball(uint32_t c[restrict 256], const uint8_t ct[48])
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
	# p_shake256_1(ct, 48, s, 256);
	movq xmm15, qword ptr [r15]                  # 10412 io
	movq rax, xmm15                              # 10417
	mov qword ptr [r15 + 1456], rax              # 10422 argument io
	movq xmm15, qword ptr [r15 + 16]             # 10429 ct
	movq rcx, xmm15                              # 10435
	mov qword ptr [r15 + 1464], rcx              # 10440 argument m0
	mov ecx, 48                                  # 10447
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
	# for (uint64_t i = 0; i < 49; i++) {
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
	#   d[207 + i] = pick16_r;   [pick16_r=rax]
	movq xmm15, qword ptr [r15 + 32]             # 10700 i
	movq rdx, xmm15                              # 10706
	mov word ptr [r15 + 2*rdx + 846], ax         # 10711 d+414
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
	cmp r14, 49                                  # 10859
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
	# return (uint32_t)1 - (pos[48] >> 8);
	movzx eax, word ptr [r15 + 400]              # 10965 pos+96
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
	#   uint16_t take = (uint16_t)(ct_lt32(n, 49) & ct_le32(j, (uint16_t)(n + 207)));   [n=r14 j=rax]
	cmp r14, 49                                  # 11522
	setb dl                                      # 11526
	movzx edx, dl                                # 11529
	{load} mov rcx, r14                          # 11532
	add ecx, 207                                 # 11535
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

# quick_pass(const mldsa_io *io, uint64_t k, uint8_t sig[3309], const uint32_t A[7680], const uint32_t s[1536], const uint32_t t[1536], const uint8_t mu[64], const uint8_t rho[64])
# frame of 20096 bytes at r15: arguments and saved values from 0, scratch from 64, ct from 80, c from 128, z from 1152, w from 6272, h from 12416, p from 13952
m_quick_pass:
	pxor xmm0, xmm0                              # 11920
	lea rax, [r15 + 64]                          # 11924 &scratch
	lea rdx, [r15 + 20096]                       # 11928 &next frame
.L11935:
	movdqu xmmword ptr [rax], xmm0               # 11935 zeros
	lea rax, [rax + 16]                          # 11939
	{load} cmp rax, rdx                          # 11943
	jb .L11935                                   # 11946
	# p_commit_to(k, ct, z, w, A, mu, rho);
	movq xmm15, qword ptr [r15]                  # 11948 io
	movq rax, xmm15                              # 11953
	mov qword ptr [r15 + 20096], rax             # 11958 argument io
	movq xmm15, qword ptr [r15 + 8]              # 11965 k
	movq rcx, xmm15                              # 11971
	mov qword ptr [r15 + 20104], rcx             # 11976 argument k
	lea rcx, [r15 + 80]                          # 11983 &ct
	mov qword ptr [r15 + 20112], rcx             # 11987 argument ct
	lea rsi, [r15 + 1152]                        # 11994 &z
	mov qword ptr [r15 + 20120], rsi             # 12001 argument y
	lea rdi, [r15 + 6272]                        # 12008 &w
	mov qword ptr [r15 + 20128], rdi             # 12015 argument w
	movq xmm15, qword ptr [r15 + 24]             # 12022 A
	movq r8, xmm15                               # 12028
	mov qword ptr [r15 + 20136], r8              # 12033 argument A
	movq xmm15, qword ptr [r15 + 48]             # 12040 mu
	movq r8, xmm15                               # 12046
	mov qword ptr [r15 + 20144], r8              # 12051 argument mu
	movq xmm15, qword ptr [r15 + 56]             # 12058 rho
	movq r8, xmm15                               # 12064
	mov qword ptr [r15 + 20152], r8              # 12069 argument rho
	lea r15, [r15 + 20096]                       # 12076
	call m_commit_to                             # 12083
	lea r15, [r15 - 20096]                       # 12088
	# reveal(io, sig, ct, 48);
	{load} xor r14d, r14d                        # 12095
	movq xmm15, qword ptr [r15 + 16]             # 12098 sig
	movq r13, xmm15                              # 12104
.L12109:
	movzx eax, byte ptr [r15 + r14 + 80]         # 12109 ct
	mov byte ptr [r13 + r14], al                 # 12115 sig
	add r14, 1                                   # 12120
	cmp r14, 48                                  # 12124
	jb .L12109                                   # 12128
	mov qword ptr [r15 + 20104], r13             # 12130 argument p
	movq xmm15, qword ptr [r15]                  # 12137 io
	movq rax, xmm15                              # 12142
	mov qword ptr [r15 + 20096], rax             # 12147 argument io
	mov edx, 48                                  # 12154
	mov qword ptr [r15 + 20112], rdx             # 12159 argument len
	mov ecx, 1                                   # 12166
	mov qword ptr [r15 + 20120], rcx             # 12171 argument word
	lea r15, [r15 + 20096]                       # 12178
	call m_out1                                  # 12185
	lea r15, [r15 - 20096]                       # 12190
	# uint64_t v = 2;
	# uint64_t full = p_open_ball(c, sig);
	movq xmm15, qword ptr [r15]                  # 12197 io
	movq rax, xmm15                              # 12202
	mov qword ptr [r15 + 20096], rax             # 12207 argument io
	lea rdx, [r15 + 128]                         # 12214 &c
	mov qword ptr [r15 + 20104], rdx             # 12221 argument c
	movq xmm15, qword ptr [r15 + 16]             # 12228 sig
	movq rcx, xmm15                              # 12234
	mov qword ptr [r15 + 20112], rcx             # 12239 argument ct
	lea r15, [r15 + 20096]                       # 12246
	call m_open_ball                             # 12253
	lea r15, [r15 - 20096]                       # 12258
	# if (full == 1) {   [full=rax]
	mov edx, 2                                   # 12265
	cmp rax, 1                                   # 12270
	jne .L12908                                  # 12274
	#   uint32_t f = p_lows_joint(w, p, s, c);
	movq xmm15, qword ptr [r15]                  # 12280 io
	movq rax, xmm15                              # 12285
	mov qword ptr [r15 + 20096], rax             # 12290 argument io
	lea rcx, [r15 + 6272]                        # 12297 &w
	mov qword ptr [r15 + 20104], rcx             # 12304 argument w
	lea rsi, [r15 + 13952]                       # 12311 &p
	mov qword ptr [r15 + 20112], rsi             # 12318 argument v
	movq xmm15, qword ptr [r15 + 32]             # 12325 s
	movq rdi, xmm15                              # 12331
	mov qword ptr [r15 + 20120], rdi             # 12336 argument s
	lea rdi, [r15 + 128]                         # 12343 &c
	mov qword ptr [r15 + 20128], rdi             # 12350 argument c
	lea r15, [r15 + 20096]                       # 12357
	call m_lows_joint                            # 12364
	lea r15, [r15 - 20096]                       # 12369
	#   v = (uint64_t)reveal64(io, (uint64_t)1 - f);   [f=rax]
	mov edx, 1                                   # 12376
	{load} sub rdx, rax                          # 12381
	mov qword ptr [r15 + 64], rdx                # 12384 scratch
	movq xmm15, qword ptr [r15]                  # 12388 io
	movq rax, xmm15                              # 12393
	mov qword ptr [r15 + 20096], rax             # 12398 argument io
	lea rdx, [r15 + 64]                          # 12405 &scratch
	mov qword ptr [r15 + 20104], rdx             # 12409 argument p
	mov ecx, 8                                   # 12416
	mov qword ptr [r15 + 20112], rcx             # 12421 argument len
	mov qword ptr [r15 + 20120], rcx             # 12428 argument word
	lea r15, [r15 + 20096]                       # 12435
	call m_out1                                  # 12442
	lea r15, [r15 - 20096]                       # 12447
	mov rax, qword ptr [r15 + 64]                # 12454 scratch
	#   if (v == 1) {   [v=rax]
	cmp rax, 1                                   # 12458
	jne .L12905                                  # 12462
	#     f = p_answer_joint(z, p);
	movq xmm15, qword ptr [r15]                  # 12468 io
	movq rax, xmm15                              # 12473
	mov qword ptr [r15 + 20096], rax             # 12478 argument io
	lea rdx, [r15 + 1152]                        # 12485 &z
	mov qword ptr [r15 + 20104], rdx             # 12492 argument z
	lea rcx, [r15 + 13952]                       # 12499 &p
	mov qword ptr [r15 + 20112], rcx             # 12506 argument v
	lea r15, [r15 + 20096]                       # 12513
	call m_answer_joint                          # 12520
	lea r15, [r15 - 20096]                       # 12525
	#     v = (uint64_t)reveal64(io, (uint64_t)1 - f);   [f=rax]
	mov edx, 1                                   # 12532
	{load} sub rdx, rax                          # 12537
	mov qword ptr [r15 + 64], rdx                # 12540 scratch
	movq xmm15, qword ptr [r15]                  # 12544 io
	movq rax, xmm15                              # 12549
	mov qword ptr [r15 + 20096], rax             # 12554 argument io
	lea rdx, [r15 + 64]                          # 12561 &scratch
	mov qword ptr [r15 + 20104], rdx             # 12565 argument p
	mov ecx, 8                                   # 12572
	mov qword ptr [r15 + 20112], rcx             # 12577 argument len
	mov qword ptr [r15 + 20120], rcx             # 12584 argument word
	lea r15, [r15 + 20096]                       # 12591
	call m_out1                                  # 12598
	lea r15, [r15 - 20096]                       # 12603
	mov rax, qword ptr [r15 + 64]                # 12610 scratch
	#     if (v == 1) {   [v=rax]
	cmp rax, 1                                   # 12614
	jne .L12905                                  # 12618
	#       f = p_hinted(h, w, t, c);
	movq xmm15, qword ptr [r15]                  # 12624 io
	movq rax, xmm15                              # 12629
	mov qword ptr [r15 + 20096], rax             # 12634 argument io
	lea rdx, [r15 + 12416]                       # 12641 &h
	mov qword ptr [r15 + 20104], rdx             # 12648 argument h
	lea rcx, [r15 + 6272]                        # 12655 &w
	mov qword ptr [r15 + 20112], rcx             # 12662 argument r
	movq xmm15, qword ptr [r15 + 40]             # 12669 t
	movq rsi, xmm15                              # 12675
	mov qword ptr [r15 + 20120], rsi             # 12680 argument t
	lea rsi, [r15 + 128]                         # 12687 &c
	mov qword ptr [r15 + 20128], rsi             # 12694 argument c
	lea r15, [r15 + 20096]                       # 12701
	call m_hinted                                # 12708
	lea r15, [r15 - 20096]                       # 12713
	#       v = (uint64_t)reveal64(io, (uint64_t)1 - f);   [f=rax]
	mov edx, 1                                   # 12720
	{load} sub rdx, rax                          # 12725
	mov qword ptr [r15 + 64], rdx                # 12728 scratch
	movq xmm15, qword ptr [r15]                  # 12732 io
	movq rax, xmm15                              # 12737
	mov qword ptr [r15 + 20096], rax             # 12742 argument io
	lea rdx, [r15 + 64]                          # 12749 &scratch
	mov qword ptr [r15 + 20104], rdx             # 12753 argument p
	mov ecx, 8                                   # 12760
	mov qword ptr [r15 + 20112], rcx             # 12765 argument len
	mov qword ptr [r15 + 20120], rcx             # 12772 argument word
	lea r15, [r15 + 20096]                       # 12779
	call m_out1                                  # 12786
	lea r15, [r15 - 20096]                       # 12791
	mov rax, qword ptr [r15 + 64]                # 12798 scratch
	#       if (v == 1) {   [v=rax]
	cmp rax, 1                                   # 12802
	jne .L12905                                  # 12806
	#         p_finish(io, sig, z, h);
	mov qword ptr [r15 + 8], rax                 # 12808 v
	movq xmm15, qword ptr [r15]                  # 12812 io
	movq rdx, xmm15                              # 12817
	mov qword ptr [r15 + 20096], rdx             # 12822 argument io
	movq xmm15, qword ptr [r15 + 16]             # 12829 sig
	movq rdx, xmm15                              # 12835
	mov qword ptr [r15 + 20104], rdx             # 12840 argument sig
	lea rdx, [r15 + 1152]                        # 12847 &z
	mov qword ptr [r15 + 20112], rdx             # 12854 argument z
	lea rcx, [r15 + 12416]                       # 12861 &h
	mov qword ptr [r15 + 20120], rcx             # 12868 argument h
	lea r15, [r15 + 20096]                       # 12875
	call m_finish                                # 12882
	lea r15, [r15 - 20096]                       # 12887
	movq xmm15, qword ptr [r15 + 8]              # 12894 v
	movq rax, xmm15                              # 12900
.L12905:
	{load} mov rdx, rax                          # 12905
.L12908:
	# return v;
	{load} mov rax, rdx                          # 12908
	ret                                          # 12911
	.fill 16, 1, 204

# finish(const mldsa_io *io, uint8_t sig[3309], const uint32_t z[1280], const uint8_t h[1536])
# frame of 4768 bytes at r15: arguments and saved values from 0, b from 32, g from 3232
m_finish:
	pxor xmm0, xmm0                              # 12928
	lea rax, [r15 + 32]                          # 12932 &b
	lea rdx, [r15 + 4768]                        # 12936 &next frame
.L12943:
	movdqu xmmword ptr [rax], xmm0               # 12943 zeros
	lea rax, [rax + 16]                          # 12947
	{load} cmp rax, rdx                          # 12951
	jb .L12943                                   # 12954
	# p_pack(20, b, 3200, z, 1280);
	movq xmm15, qword ptr [r15]                  # 12956 io
	movq rax, xmm15                              # 12961
	mov qword ptr [r15 + 4768], rax              # 12966 argument io
	mov ecx, 20                                  # 12973
	mov qword ptr [r15 + 4776], rcx              # 12978 argument c
	lea rsi, [r15 + 32]                          # 12985 &b
	mov qword ptr [r15 + 4784], rsi              # 12989 argument o
	mov edi, 3200                                # 12996
	mov qword ptr [r15 + 4792], rdi              # 13001 argument o_len
	movq xmm15, qword ptr [r15 + 16]             # 13008 z
	movq r8, xmm15                               # 13014
	mov qword ptr [r15 + 4800], r8               # 13019 argument a
	mov r8d, 1280                                # 13026
	mov qword ptr [r15 + 4808], r8               # 13032 argument a_len
	lea r15, [r15 + 4768]                        # 13039
	call m_pack                                  # 13046
	lea r15, [r15 - 4768]                        # 13051
	# reveal(io, sig + 48, b, 3200);
	movq xmm15, qword ptr [r15 + 8]              # 13058 sig
	movq rax, xmm15                              # 13064
	lea rdx, [rax + 48]                          # 13069
	{load} xor r14d, r14d                        # 13073
.L13076:
	movzx ecx, byte ptr [r15 + r14 + 32]         # 13076 b
	mov byte ptr [rdx + r14], cl                 # 13082
	add r14, 1                                   # 13086
	cmp r14, 3200                                # 13090
	jb .L13076                                   # 13097
	mov qword ptr [r15 + 4776], rdx              # 13099 argument p
	movq xmm15, qword ptr [r15]                  # 13106 io
	movq rdx, xmm15                              # 13111
	mov qword ptr [r15 + 4768], rdx              # 13116 argument io
	mov ecx, 3200                                # 13123
	mov qword ptr [r15 + 4784], rcx              # 13128 argument len
	mov esi, 1                                   # 13135
	mov qword ptr [r15 + 4792], rsi              # 13140 argument word
	lea r15, [r15 + 4768]                        # 13147
	call m_out1                                  # 13154
	lea r15, [r15 - 4768]                        # 13159
	# reveal(io, g, h, 1536);
	{load} xor r14d, r14d                        # 13166
	movq xmm15, qword ptr [r15 + 24]             # 13169 h
	movq r13, xmm15                              # 13175
.L13180:
	movzx eax, byte ptr [r13 + r14]              # 13180
	mov byte ptr [r15 + r14 + 3232], al          # 13186 g
	add r14, 1                                   # 13194
	cmp r14, 1536                                # 13198
	jb .L13180                                   # 13205
	movq xmm15, qword ptr [r15]                  # 13207 io
	movq rax, xmm15                              # 13212
	mov qword ptr [r15 + 4768], rax              # 13217 argument io
	lea rdx, [r15 + 3232]                        # 13224 &g
	mov qword ptr [r15 + 4776], rdx              # 13231 argument p
	mov ecx, 1536                                # 13238
	mov qword ptr [r15 + 4784], rcx              # 13243 argument len
	mov esi, 1                                   # 13250
	mov qword ptr [r15 + 4792], rsi              # 13255 argument word
	lea r15, [r15 + 4768]                        # 13262
	call m_out1                                  # 13269
	lea r15, [r15 - 4768]                        # 13274
	# p_bzero(sig + 3248, 61);
	movq xmm15, qword ptr [r15 + 8]              # 13281 sig
	movq rax, xmm15                              # 13287
	lea rdx, [rax + 3248]                        # 13292
	mov qword ptr [r15 + 4776], rdx              # 13299 argument a
	movq xmm15, qword ptr [r15]                  # 13306 io
	movq rdx, xmm15                              # 13311
	mov qword ptr [r15 + 4768], rdx              # 13316 argument io
	mov edx, 61                                  # 13323
	mov qword ptr [r15 + 4784], rdx              # 13328 argument a_len
	lea r15, [r15 + 4768]                        # 13335
	call m_bzero                                 # 13342
	lea r15, [r15 - 4768]                        # 13347
	# uint64_t n = 0;
	# for (uint64_t i = 0; i < 6; i++) {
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
	movzx eax, byte ptr [r15 + rax + 3232]       # 13385 g
	cmp rax, 1                                   # 13394
	jne .L13412                                  # 13398
	#       sig[3248 + n] = (uint8_t)j;   [sig=r12 n=r14 j=rbx]
	mov byte ptr [r12 + r14 + 3248], bl          # 13400 sig+3248
	#       n += 1;   [n=r14]
	add r14, 1                                   # 13408
.L13412:
	#   }   [j=rbx]
	add rbx, 1                                   # 13412
	cmp rbx, 256                                 # 13416
	jb .L13373                                   # 13423
	#   sig[3303 + i] = (uint8_t)n;   [sig=r12 i=r13 n=r14]
	mov byte ptr [r12 + r13 + 3303], r14b        # 13425 sig+3303
	# }   [i=r13]
	add r13, 1                                   # 13433
	{load} xor ebx, ebx                          # 13437
	cmp r13, 6                                   # 13439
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

# hinted(uint8_t h[restrict 1536], const uint32_t r[1536], const uint32_t t[1536], const uint32_t c[256])
# frame of 12336 bytes at r15: arguments and saved values from 0, v from 48, u from 6192
m_hinted:
	pxor xmm0, xmm0                              # 13616
	lea rax, [r15 + 48]                          # 13620 &v
	lea rdx, [r15 + 12336]                       # 13624 &next frame
.L13631:
	movdqu xmmword ptr [rax], xmm0               # 13631 zeros
	lea rax, [rax + 16]                          # 13635
	{load} cmp rax, rdx                          # 13639
	jb .L13631                                   # 13642
	# p_fcmul(v, 1536, t, 1536, c);
	movq xmm15, qword ptr [r15]                  # 13644 io
	movq rax, xmm15                              # 13649
	mov qword ptr [r15 + 12336], rax             # 13654 argument io
	lea rcx, [r15 + 48]                          # 13661 &v
	mov qword ptr [r15 + 12344], rcx             # 13665 argument v
	mov esi, 1536                                # 13672
	mov qword ptr [r15 + 12352], rsi             # 13677 argument v_len
	movq xmm15, qword ptr [r15 + 24]             # 13684 t
	movq rdi, xmm15                              # 13690
	mov qword ptr [r15 + 12360], rdi             # 13695 argument s
	mov qword ptr [r15 + 12368], rsi             # 13702 argument s_len
	movq xmm15, qword ptr [r15 + 32]             # 13709 c
	movq rdi, xmm15                              # 13715
	mov qword ptr [r15 + 12376], rdi             # 13720 argument c
	lea r15, [r15 + 12336]                       # 13727
	call m_fcmul                                 # 13734
	lea r15, [r15 - 12336]                       # 13739
	# uint32_t f = p_far(v);
	movq xmm15, qword ptr [r15]                  # 13746 io
	movq rax, xmm15                              # 13751
	mov qword ptr [r15 + 12336], rax             # 13756 argument io
	lea rdx, [r15 + 48]                          # 13763 &v
	mov qword ptr [r15 + 12344], rdx             # 13767 argument v
	lea r15, [r15 + 12336]                       # 13774
	call m_far                                   # 13781
	lea r15, [r15 - 12336]                       # 13786
	# p_fadd(v, 1536, r, 1536);
	mov qword ptr [r15 + 24], rax                # 13793 f
	movq xmm15, qword ptr [r15]                  # 13797 io
	movq rdx, xmm15                              # 13802
	mov qword ptr [r15 + 12336], rdx             # 13807 argument io
	lea rcx, [r15 + 48]                          # 13814 &v
	mov qword ptr [r15 + 12344], rcx             # 13818 argument a
	mov esi, 1536                                # 13825
	mov qword ptr [r15 + 12352], rsi             # 13830 argument a_len
	movq xmm15, qword ptr [r15 + 16]             # 13837 r
	movq rdi, xmm15                              # 13843
	mov qword ptr [r15 + 12360], rdi             # 13848 argument b
	mov qword ptr [r15 + 12368], rsi             # 13855 argument b_len
	lea r15, [r15 + 12336]                       # 13862
	call m_fadd                                  # 13869
	lea r15, [r15 - 12336]                       # 13874
	# p_tops(u, v);
	movq xmm15, qword ptr [r15]                  # 13881 io
	movq rax, xmm15                              # 13886
	mov qword ptr [r15 + 12336], rax             # 13891 argument io
	lea rdx, [r15 + 6192]                        # 13898 &u
	mov qword ptr [r15 + 12344], rdx             # 13905 argument a
	lea rcx, [r15 + 48]                          # 13912 &v
	mov qword ptr [r15 + 12352], rcx             # 13916 argument b
	lea r15, [r15 + 12336]                       # 13923
	call m_tops                                  # 13930
	lea r15, [r15 - 12336]                       # 13935
	# p_tops(v, r);
	movq xmm15, qword ptr [r15]                  # 13942 io
	movq rax, xmm15                              # 13947
	mov qword ptr [r15 + 12336], rax             # 13952 argument io
	lea rdx, [r15 + 48]                          # 13959 &v
	mov qword ptr [r15 + 12344], rdx             # 13963 argument a
	movq xmm15, qword ptr [r15 + 16]             # 13970 r
	movq rcx, xmm15                              # 13976
	mov qword ptr [r15 + 12352], rcx             # 13981 argument b
	lea r15, [r15 + 12336]                       # 13988
	call m_tops                                  # 13995
	lea r15, [r15 - 12336]                       # 14000
	# p_differ(u, v);
	movq xmm15, qword ptr [r15]                  # 14007 io
	movq rax, xmm15                              # 14012
	mov qword ptr [r15 + 12336], rax             # 14017 argument io
	lea rdx, [r15 + 6192]                        # 14024 &u
	mov qword ptr [r15 + 12344], rdx             # 14031 argument a
	lea rcx, [r15 + 48]                          # 14038 &v
	mov qword ptr [r15 + 12352], rcx             # 14042 argument b
	lea r15, [r15 + 12336]                       # 14049
	call m_differ                                # 14056
	lea r15, [r15 - 12336]                       # 14061
	# for (uint64_t n = 0; n < 1536; n++) {
	{load} xor r14d, r14d                        # 14068
	movq xmm15, qword ptr [r15 + 8]              # 14071 h
	movq r13, xmm15                              # 14077
.L14082:
	#   h[n] = (uint8_t)u[n];   [n=r14 h=r13]
	mov eax, dword ptr [r15 + 4*r14 + 6192]      # 14082 u
	mov byte ptr [r13 + r14], al                 # 14090 h
	# }   [n=r14]
	add r14, 1                                   # 14095
	cmp r14, 1536                                # 14099
	jb .L14082                                   # 14106
	# uint32_t total_r = p_total(u);
	movq xmm15, qword ptr [r15]                  # 14108 io
	movq rax, xmm15                              # 14113
	mov qword ptr [r15 + 12336], rax             # 14118 argument io
	lea rax, [r15 + 6192]                        # 14125 &u
	mov qword ptr [r15 + 12344], rax             # 14132 argument a
	lea r15, [r15 + 12336]                       # 14139
	call m_total                                 # 14146
	lea r15, [r15 - 12336]                       # 14151
	# return ((0 - f) | (55 - total_r)) >> 31;   [total_r=rax]
	{load} xor edx, edx                          # 14158
	movq xmm15, qword ptr [r15 + 24]             # 14160 f
	movq rcx, xmm15                              # 14166
	{load} sub edx, ecx                          # 14171
	mov ecx, 55                                  # 14173
	{load} sub ecx, eax                          # 14178
	{load} or edx, ecx                           # 14180
	shr edx, 31                                  # 14182
	{load} mov rax, rdx                          # 14185
	ret                                          # 14188
	.fill 19, 1, 204

# total(const uint32_t a[1536])
# frame of 32 bytes at r15: arguments and saved values from 0, scratch from 16; loops work on 128 bits at a time
m_total:
	# uint32_t f = 0;
	# for (uint64_t n = 0; n < 1536; n++) {
	#   f += a[n];
	# }
	# return f;
	pxor xmm0, xmm0                              # 14208
	lea rax, [r15 + 16]                          # 14212 &scratch
	lea rdx, [r15 + 32]                          # 14216 &next frame
.L14220:
	movdqu xmmword ptr [rax], xmm0               # 14220 zeros
	lea rax, [rax + 16]                          # 14224
	{load} cmp rax, rdx                          # 14228
	jb .L14220                                   # 14231
	{load} xor r14d, r14d                        # 14233
	movq xmm15, qword ptr [r15 + 8]              # 14236 a
	movq r13, xmm15                              # 14242
.L14247:
	movdqu xmm1, xmmword ptr [r13 + 4*r14]       # 14247 a
	paddd xmm0, xmm1                             # 14254
	add r14, 4                                   # 14258
	cmp r14, 1536                                # 14262
	jb .L14247                                   # 14269
	movdqu xmmword ptr [r15 + 16], xmm0          # 14271 scratch
	mov eax, dword ptr [r15 + 16]                # 14277 scratch
	add rax, 0                                   # 14281
	mov edx, dword ptr [r15 + 20]                # 14285 scratch+4
	{load} add rax, rdx                          # 14289
	mov edx, dword ptr [r15 + 24]                # 14292 scratch+8
	{load} add rax, rdx                          # 14296
	mov edx, dword ptr [r15 + 28]                # 14299 scratch+12
	{load} add rax, rdx                          # 14303
	{load} mov eax, eax                          # 14306
	ret                                          # 14308
	.fill 27, 1, 204

# differ(uint32_t a[restrict 1536], const uint32_t b[1536])
# frame of 32 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_differ:
	# for (uint64_t n = 0; n < 1536; n++) {
	#   a[n] = (((a[n] ^ b[n]) & 15) + 15) >> 4;
	# }
	mov eax, 15                                  # 14336
	movq xmm0, rax                               # 14341
	pshufd xmm0, xmm0, 0                         # 14346
	{load} xor r14d, r14d                        # 14351
	movq xmm15, qword ptr [r15 + 8]              # 14354 a
	movq r13, xmm15                              # 14360
	movq xmm15, qword ptr [r15 + 16]             # 14365 b
	movq r12, xmm15                              # 14371
.L14376:
	movdqu xmm1, xmmword ptr [r13 + 4*r14]       # 14376 a
	movdqu xmm2, xmmword ptr [r12 + 4*r14]       # 14383 b
	pxor xmm1, xmm2                              # 14389
	pand xmm1, xmm0                              # 14393
	paddd xmm1, xmm0                             # 14397
	psrld xmm1, 4                                # 14401
	movdqu xmmword ptr [r13 + 4*r14], xmm1       # 14406 a
	add r14, 4                                   # 14413
	cmp r14, 1536                                # 14417
	jb .L14376                                   # 14424
	{load} xor eax, eax                          # 14426
	ret                                          # 14428
	.fill 19, 1, 204

# tops(uint32_t a[restrict 1536], const uint32_t b[1536])
# frame of 32 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_tops:
	# for (uint64_t n = 0; n < 1536; n++) {
	#   a[n] = ((((b[n] + 127) >> 7) << 10) + ((b[n] + 127) >> 7) + 2097152) >> 22;
	# }
	mov eax, 127                                 # 14448
	movq xmm0, rax                               # 14453
	pshufd xmm0, xmm0, 0                         # 14458
	mov edx, 2097152                             # 14463
	movq xmm1, rdx                               # 14468
	pshufd xmm1, xmm1, 0                         # 14473
	{load} xor r14d, r14d                        # 14478
	movq xmm15, qword ptr [r15 + 8]              # 14481 a
	movq r13, xmm15                              # 14487
	movq xmm15, qword ptr [r15 + 16]             # 14492 b
	movq r12, xmm15                              # 14498
.L14503:
	movdqu xmm2, xmmword ptr [r12 + 4*r14]       # 14503 b
	paddd xmm2, xmm0                             # 14509
	psrld xmm2, 7                                # 14513
	pslld xmm2, 10                               # 14518
	movdqu xmm3, xmmword ptr [r12 + 4*r14]       # 14523 b
	paddd xmm3, xmm0                             # 14529
	psrld xmm3, 7                                # 14533
	paddd xmm2, xmm3                             # 14538
	paddd xmm2, xmm1                             # 14542
	psrld xmm2, 22                               # 14546
	movdqu xmmword ptr [r13 + 4*r14], xmm2       # 14551 a
	add r14, 4                                   # 14558
	cmp r14, 1536                                # 14562
	jb .L14503                                   # 14569
	{load} xor eax, eax                          # 14571
	ret                                          # 14573
	.fill 18, 1, 204

# far(const uint32_t v[1536])
# frame of 32 bytes at r15: arguments and saved values from 0, scratch from 16; loops work on 128 bits at a time
m_far:
	# uint32_t f = 0;
	# for (uint64_t n = 0; n < 1536; n++) {
	#   f += ((261887 - v[n]) & (v[n] - 8118530)) >> 30;
	# }
	# return f;
	pxor xmm0, xmm0                              # 14592
	lea rax, [r15 + 16]                          # 14596 &scratch
	lea rdx, [r15 + 32]                          # 14600 &next frame
.L14604:
	movdqu xmmword ptr [rax], xmm0               # 14604 zeros
	lea rax, [rax + 16]                          # 14608
	{load} cmp rax, rdx                          # 14612
	jb .L14604                                   # 14615
	mov eax, 261887                              # 14617
	movq xmm1, rax                               # 14622
	pshufd xmm1, xmm1, 0                         # 14627
	mov ecx, 8118530                             # 14632
	movq xmm2, rcx                               # 14637
	pshufd xmm2, xmm2, 0                         # 14642
	{load} xor r14d, r14d                        # 14647
	movq xmm15, qword ptr [r15 + 8]              # 14650 v
	movq r13, xmm15                              # 14656
.L14661:
	movdqu xmm3, xmmword ptr [r13 + 4*r14]       # 14661 v
	movdqa xmm4, xmm1                            # 14668
	psubd xmm4, xmm3                             # 14672
	movdqu xmm3, xmmword ptr [r13 + 4*r14]       # 14676 v
	psubd xmm3, xmm2                             # 14683
	pand xmm4, xmm3                              # 14687
	psrld xmm4, 30                               # 14691
	paddd xmm0, xmm4                             # 14696
	add r14, 4                                   # 14700
	cmp r14, 1536                                # 14704
	jb .L14661                                   # 14711
	movdqu xmmword ptr [r15 + 16], xmm0          # 14713 scratch
	mov eax, dword ptr [r15 + 16]                # 14719 scratch
	add rax, 0                                   # 14723
	mov edx, dword ptr [r15 + 20]                # 14727 scratch+4
	{load} add rax, rdx                          # 14731
	mov edx, dword ptr [r15 + 24]                # 14734 scratch+8
	{load} add rax, rdx                          # 14738
	mov edx, dword ptr [r15 + 28]                # 14741 scratch+12
	{load} add rax, rdx                          # 14745
	{load} mov eax, eax                          # 14748
	ret                                          # 14750
	.fill 17, 1, 204

# answer_joint(uint32_t z[restrict 1280], const uint32_t v[1280])
# frame of 32 bytes at r15: arguments and saved values from 0
m_answer_joint:
	# p_low11(z, v);
	movq xmm15, qword ptr [r15]                  # 14768 io
	movq rax, xmm15                              # 14773
	mov qword ptr [r15 + 32], rax                # 14778 argument io
	movq xmm15, qword ptr [r15 + 8]              # 14782 z
	movq rdx, xmm15                              # 14788
	mov qword ptr [r15 + 40], rdx                # 14793 argument z
	movq xmm15, qword ptr [r15 + 16]             # 14797 v
	movq rcx, xmm15                              # 14803
	mov qword ptr [r15 + 48], rcx                # 14808 argument v
	lea r15, [r15 + 32]                          # 14812
	call m_low11                                 # 14816
	lea r15, [r15 - 32]                          # 14821
	# p_lower(z, 1280);
	movq xmm15, qword ptr [r15]                  # 14825 io
	movq rax, xmm15                              # 14830
	mov qword ptr [r15 + 32], rax                # 14835 argument io
	movq xmm15, qword ptr [r15 + 8]              # 14839 z
	movq rdx, xmm15                              # 14845
	mov qword ptr [r15 + 40], rdx                # 14850 argument a
	mov ecx, 1280                                # 14854
	mov qword ptr [r15 + 48], rcx                # 14859 argument a_len
	lea r15, [r15 + 32]                          # 14863
	call m_lower                                 # 14867
	lea r15, [r15 - 32]                          # 14872
	# uint32_t out5_r = p_out5(197, 1048379, z);
	movq xmm15, qword ptr [r15]                  # 14876 io
	movq rax, xmm15                              # 14881
	mov qword ptr [r15 + 32], rax                # 14886 argument io
	mov eax, 197                                 # 14890
	mov qword ptr [r15 + 40], rax                # 14895 argument lo
	mov edx, 1048379                             # 14899
	mov qword ptr [r15 + 48], rdx                # 14904 argument hi
	movq xmm15, qword ptr [r15 + 8]              # 14908 z
	movq rcx, xmm15                              # 14914
	mov qword ptr [r15 + 56], rcx                # 14919 argument z
	lea r15, [r15 + 32]                          # 14923
	call m_out5                                  # 14927
	lea r15, [r15 - 32]                          # 14932
	# return (0 - out5_r) >> 31;   [out5_r=rax]
	{load} xor edx, edx                          # 14936
	{load} sub edx, eax                          # 14938
	shr edx, 31                                  # 14940
	{load} mov rax, rdx                          # 14943
	ret                                          # 14946
	.fill 29, 1, 204

# out5(uint32_t lo, uint32_t hi, const uint32_t z[1280])
# frame of 48 bytes at r15: arguments and saved values from 0, scratch from 32; loops work on 128 bits at a time
m_out5:
	# uint32_t f = 0;
	# for (uint64_t n = 0; n < 1280; n++) {
	#   f += ((z[n] - lo) | (hi - z[n])) >> 30;
	# }
	# return f;
	pxor xmm0, xmm0                              # 14976
	lea rax, [r15 + 32]                          # 14980 &scratch
	lea rdx, [r15 + 48]                          # 14984 &next frame
.L14988:
	movdqu xmmword ptr [rax], xmm0               # 14988 zeros
	lea rax, [rax + 16]                          # 14992
	{load} cmp rax, rdx                          # 14996
	jb .L14988                                   # 14999
	movq xmm1, qword ptr [r15 + 8]               # 15001 lo
	pshufd xmm1, xmm1, 0                         # 15007
	movq xmm2, qword ptr [r15 + 16]              # 15012 hi
	pshufd xmm2, xmm2, 0                         # 15018
	{load} xor r14d, r14d                        # 15023
	movq xmm15, qword ptr [r15 + 24]             # 15026 z
	movq r13, xmm15                              # 15032
.L15037:
	movdqu xmm3, xmmword ptr [r13 + 4*r14]       # 15037 z
	psubd xmm3, xmm1                             # 15044
	movdqu xmm4, xmmword ptr [r13 + 4*r14]       # 15048 z
	movdqa xmm5, xmm2                            # 15055
	psubd xmm5, xmm4                             # 15059
	por xmm3, xmm5                               # 15063
	psrld xmm3, 30                               # 15067
	paddd xmm0, xmm3                             # 15072
	add r14, 4                                   # 15076
	cmp r14, 1280                                # 15080
	jb .L15037                                   # 15087
	movdqu xmmword ptr [r15 + 32], xmm0          # 15089 scratch
	mov eax, dword ptr [r15 + 32]                # 15095 scratch
	add rax, 0                                   # 15099
	mov edx, dword ptr [r15 + 36]                # 15103 scratch+4
	{load} add rax, rdx                          # 15107
	mov edx, dword ptr [r15 + 40]                # 15110 scratch+8
	{load} add rax, rdx                          # 15114
	mov edx, dword ptr [r15 + 44]                # 15117 scratch+12
	{load} add rax, rdx                          # 15121
	{load} mov eax, eax                          # 15124
	ret                                          # 15126
	.fill 25, 1, 204

# low11(uint32_t z[restrict 1280], const uint32_t v[1280])
# frame of 32 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_low11:
	# for (uint64_t i = 0; i < 1280; i++) {
	#   z[i] = 8905729 - z[i] - (v[i] & 0x7ff);
	# }
	mov eax, 8905729                             # 15152
	movq xmm0, rax                               # 15157
	pshufd xmm0, xmm0, 0                         # 15162
	mov edx, 2047                                # 15167
	movq xmm1, rdx                               # 15172
	pshufd xmm1, xmm1, 0                         # 15177
	{load} xor r14d, r14d                        # 15182
	movq xmm15, qword ptr [r15 + 8]              # 15185 z
	movq r13, xmm15                              # 15191
	movq xmm15, qword ptr [r15 + 16]             # 15196 v
	movq r12, xmm15                              # 15202
.L15207:
	movdqu xmm2, xmmword ptr [r13 + 4*r14]       # 15207 z
	movdqa xmm3, xmm0                            # 15214
	psubd xmm3, xmm2                             # 15218
	movdqu xmm2, xmmword ptr [r12 + 4*r14]       # 15222 v
	pand xmm2, xmm1                              # 15228
	psubd xmm3, xmm2                             # 15232
	movdqu xmmword ptr [r13 + 4*r14], xmm3       # 15236 z
	add r14, 4                                   # 15243
	cmp r14, 1280                                # 15247
	jb .L15207                                   # 15254
	{load} xor eax, eax                          # 15256
	ret                                          # 15258
	.fill 21, 1, 204

# lows_joint(uint32_t w[restrict 1536], uint32_t v[restrict 1536], const uint32_t s[1536], const uint32_t c[256])
# frame of 48 bytes at r15: arguments and saved values from 0
m_lows_joint:
	# p_fcmul(v, 1536, s, 1536, c);
	movq xmm15, qword ptr [r15]                  # 15280 io
	movq rax, xmm15                              # 15285
	mov qword ptr [r15 + 48], rax                # 15290 argument io
	movq xmm15, qword ptr [r15 + 16]             # 15294 v
	movq rdx, xmm15                              # 15300
	mov qword ptr [r15 + 56], rdx                # 15305 argument v
	mov ecx, 1536                                # 15309
	mov qword ptr [r15 + 64], rcx                # 15314 argument v_len
	movq xmm15, qword ptr [r15 + 24]             # 15318 s
	movq rsi, xmm15                              # 15324
	mov qword ptr [r15 + 72], rsi                # 15329 argument s
	mov qword ptr [r15 + 80], rcx                # 15333 argument s_len
	movq xmm15, qword ptr [r15 + 32]             # 15337 c
	movq rsi, xmm15                              # 15343
	mov qword ptr [r15 + 88], rsi                # 15348 argument c
	lea r15, [r15 + 48]                          # 15352
	call m_fcmul                                 # 15356
	lea r15, [r15 - 48]                          # 15361
	# p_lift11(v);
	movq xmm15, qword ptr [r15]                  # 15365 io
	movq rax, xmm15                              # 15370
	mov qword ptr [r15 + 48], rax                # 15375 argument io
	movq xmm15, qword ptr [r15 + 16]             # 15379 v
	movq rdx, xmm15                              # 15385
	mov qword ptr [r15 + 56], rdx                # 15390 argument a
	lea r15, [r15 + 48]                          # 15394
	call m_lift11                                # 15398
	lea r15, [r15 - 48]                          # 15403
	# p_lower(v, 1280);
	movq xmm15, qword ptr [r15]                  # 15407 io
	movq rax, xmm15                              # 15412
	mov qword ptr [r15 + 48], rax                # 15417 argument io
	movq xmm15, qword ptr [r15 + 16]             # 15421 v
	movq rdx, xmm15                              # 15427
	mov qword ptr [r15 + 56], rdx                # 15432 argument a
	mov ecx, 1280                                # 15436
	mov qword ptr [r15 + 64], rcx                # 15441 argument a_len
	lea r15, [r15 + 48]                          # 15445
	call m_lower                                 # 15449
	lea r15, [r15 - 48]                          # 15454
	# p_high11(w, v);
	movq xmm15, qword ptr [r15]                  # 15458 io
	movq rax, xmm15                              # 15463
	mov qword ptr [r15 + 48], rax                # 15468 argument io
	movq xmm15, qword ptr [r15 + 8]              # 15472 w
	movq rdx, xmm15                              # 15478
	mov qword ptr [r15 + 56], rdx                # 15483 argument w
	movq xmm15, qword ptr [r15 + 16]             # 15487 v
	movq rcx, xmm15                              # 15493
	mov qword ptr [r15 + 64], rcx                # 15498 argument v
	lea r15, [r15 + 48]                          # 15502
	call m_high11                                # 15506
	lea r15, [r15 - 48]                          # 15511
	# p_fold(w, 1280);
	movq xmm15, qword ptr [r15]                  # 15515 io
	movq rax, xmm15                              # 15520
	mov qword ptr [r15 + 48], rax                # 15525 argument io
	movq xmm15, qword ptr [r15 + 8]              # 15529 w
	movq rdx, xmm15                              # 15535
	mov qword ptr [r15 + 56], rdx                # 15540 argument a
	mov ecx, 1280                                # 15544
	mov qword ptr [r15 + 64], rcx                # 15549 argument a_len
	lea r15, [r15 + 48]                          # 15553
	call m_fold                                  # 15557
	lea r15, [r15 - 48]                          # 15562
	# p_minus(w + 1280, 256, v + 1280, 256);
	movq xmm15, qword ptr [r15 + 8]              # 15566 w
	movq rax, xmm15                              # 15572
	lea rdx, [rax + 5120]                        # 15577
	movq xmm15, qword ptr [r15 + 16]             # 15584 v
	movq rcx, xmm15                              # 15590
	lea rcx, [rcx + 5120]                        # 15595
	mov qword ptr [r15 + 56], rdx                # 15602 argument a
	mov qword ptr [r15 + 72], rcx                # 15606 argument b
	movq xmm15, qword ptr [r15]                  # 15610 io
	movq rdx, xmm15                              # 15615
	mov qword ptr [r15 + 48], rdx                # 15620 argument io
	mov ecx, 256                                 # 15624
	mov qword ptr [r15 + 64], rcx                # 15629 argument a_len
	mov qword ptr [r15 + 80], rcx                # 15633 argument b_len
	lea r15, [r15 + 48]                          # 15637
	call m_minus                                 # 15641
	lea r15, [r15 - 48]                          # 15646
	# p_lower(w, 1536);
	movq xmm15, qword ptr [r15]                  # 15650 io
	movq rax, xmm15                              # 15655
	mov qword ptr [r15 + 48], rax                # 15660 argument io
	movq xmm15, qword ptr [r15 + 8]              # 15664 w
	movq rdx, xmm15                              # 15670
	mov qword ptr [r15 + 56], rdx                # 15675 argument a
	mov ecx, 1536                                # 15679
	mov qword ptr [r15 + 64], rcx                # 15684 argument a_len
	lea r15, [r15 + 48]                          # 15688
	call m_lower                                 # 15692
	lea r15, [r15 - 48]                          # 15697
	# uint32_t lowfails_r = p_lowfails(w);
	movq xmm15, qword ptr [r15]                  # 15701 io
	movq rax, xmm15                              # 15706
	mov qword ptr [r15 + 48], rax                # 15711 argument io
	movq xmm15, qword ptr [r15 + 8]              # 15715 w
	movq rax, xmm15                              # 15721
	mov qword ptr [r15 + 56], rax                # 15726 argument w
	lea r15, [r15 + 48]                          # 15730
	call m_lowfails                              # 15734
	lea r15, [r15 - 48]                          # 15739
	# return (0 - lowfails_r) >> 31;   [lowfails_r=rax]
	{load} xor edx, edx                          # 15743
	{load} sub edx, eax                          # 15745
	shr edx, 31                                  # 15747
	{load} mov rax, rdx                          # 15750
	ret                                          # 15753
	.fill 22, 1, 204

# lowfails(const uint32_t w[1536])
# frame of 32 bytes at r15: arguments and saved values from 0, scratch from 16; loops work on 128 bits at a time
m_lowfails:
	# uint32_t f = 0;
	# for (uint64_t n = 0; n < 1536; n++) {
	#   uint32_t u = p_ftop(w[n]);
	#   uint32_t x = w[n] + 261691 + (u << 9) - ((u << 19) + (u >> 4));
	#   f += (x | (523382 - x)) >> 30;
	# }
	# return f;
	pxor xmm0, xmm0                              # 15776
	lea rax, [r15 + 16]                          # 15780 &scratch
	lea rdx, [r15 + 32]                          # 15784 &next frame
.L15788:
	movdqu xmmword ptr [rax], xmm0               # 15788 zeros
	lea rax, [rax + 16]                          # 15792
	{load} cmp rax, rdx                          # 15796
	jb .L15788                                   # 15799
	mov eax, 127                                 # 15801
	movq xmm1, rax                               # 15806
	pshufd xmm1, xmm1, 0                         # 15811
	mov ecx, 2097152                             # 15816
	movq xmm2, rcx                               # 15821
	pshufd xmm2, xmm2, 0                         # 15826
	mov esi, 261691                              # 15831
	movq xmm3, rsi                               # 15836
	pshufd xmm3, xmm3, 0                         # 15841
	mov edi, 523382                              # 15846
	movq xmm4, rdi                               # 15851
	pshufd xmm4, xmm4, 0                         # 15856
	{load} xor r14d, r14d                        # 15861
	movq xmm15, qword ptr [r15 + 8]              # 15864 w
	movq r13, xmm15                              # 15870
.L15875:
	movdqu xmm5, xmmword ptr [r13 + 4*r14]       # 15875 w
	paddd xmm5, xmm1                             # 15882
	psrld xmm5, 7                                # 15886
	movdqa xmm6, xmm5                            # 15891
	pslld xmm6, 10                               # 15895
	paddd xmm6, xmm5                             # 15900
	paddd xmm6, xmm2                             # 15904
	psrld xmm6, 22                               # 15908
	movdqu xmm5, xmmword ptr [r13 + 4*r14]       # 15913 w
	paddd xmm5, xmm3                             # 15920
	movdqa xmm7, xmm6                            # 15924
	pslld xmm7, 9                                # 15928
	paddd xmm5, xmm7                             # 15933
	movdqa xmm7, xmm6                            # 15937
	pslld xmm7, 19                               # 15941
	psrld xmm6, 4                                # 15946
	paddd xmm7, xmm6                             # 15951
	psubd xmm5, xmm7                             # 15955
	movdqa xmm6, xmm4                            # 15959
	psubd xmm6, xmm5                             # 15963
	por xmm5, xmm6                               # 15967
	psrld xmm5, 30                               # 15971
	paddd xmm0, xmm5                             # 15976
	add r14, 4                                   # 15980
	cmp r14, 1536                                # 15984
	jb .L15875                                   # 15991
	movdqu xmmword ptr [r15 + 16], xmm0          # 15993 scratch
	mov eax, dword ptr [r15 + 16]                # 15999 scratch
	add rax, 0                                   # 16003
	mov edx, dword ptr [r15 + 20]                # 16007 scratch+4
	{load} add rax, rdx                          # 16011
	mov edx, dword ptr [r15 + 24]                # 16014 scratch+8
	{load} add rax, rdx                          # 16018
	mov edx, dword ptr [r15 + 28]                # 16021 scratch+12
	{load} add rax, rdx                          # 16025
	{load} mov eax, eax                          # 16028
	ret                                          # 16030
	.fill 17, 1, 204

# minus(uint32_t *restrict a, uint64_t a_len, const uint32_t *b, uint64_t b_len)
# frame of 48 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_minus:
	# for (uint64_t i = 0; i < a_len; i++) {
	#   a[i] = a[i] + 8380417 - b[i];
	# }
	mov eax, 8380417                             # 16048
	movq xmm0, rax                               # 16053
	pshufd xmm0, xmm0, 0                         # 16058
	movq xmm15, qword ptr [r15 + 16]             # 16063 a_len
	movq rdx, xmm15                              # 16069
	and rdx, 3                                   # 16074
	movq xmm15, qword ptr [r15 + 16]             # 16078 a_len
	movq rcx, xmm15                              # 16084
	{load} sub rcx, rdx                          # 16089
	cmp rcx, 0                                   # 16092
	jbe .L16160                                  # 16096
	{load} xor r14d, r14d                        # 16098
	movq xmm15, qword ptr [r15 + 8]              # 16101 a
	movq r13, xmm15                              # 16107
	movq xmm15, qword ptr [r15 + 24]             # 16112 b
	movq r12, xmm15                              # 16118
.L16123:
	movdqu xmm1, xmmword ptr [r13 + 4*r14]       # 16123 a
	paddd xmm1, xmm0                             # 16130
	movdqu xmm2, xmmword ptr [r12 + 4*r14]       # 16134 b
	psubd xmm1, xmm2                             # 16140
	movdqu xmmword ptr [r13 + 4*r14], xmm1       # 16144 a
	add r14, 4                                   # 16151
	{load} cmp r14, rcx                          # 16155
	jb .L16123                                   # 16158
.L16160:
	movq xmm15, qword ptr [r15 + 16]             # 16160 a_len
	movq rax, xmm15                              # 16166
	{load} cmp rcx, rax                          # 16171
	jae .L16228                                  # 16174
	movq xmm15, qword ptr [r15 + 8]              # 16176 a
	movq r14, xmm15                              # 16182
	movq xmm15, qword ptr [r15 + 24]             # 16187 b
	movq r13, xmm15                              # 16193
.L16198:
	mov edx, dword ptr [r14 + 4*rcx]             # 16198 a
	add edx, 8380417                             # 16202
	mov esi, dword ptr [r13 + 4*rcx]             # 16208 b
	{load} sub edx, esi                          # 16213
	mov dword ptr [r14 + 4*rcx], edx             # 16215 a
	add rcx, 1                                   # 16219
	{load} cmp rcx, rax                          # 16223
	jb .L16198                                   # 16226
.L16228:
	{load} xor eax, eax                          # 16228
	ret                                          # 16230
	.fill 25, 1, 204

# high11(uint32_t w[restrict 1280], const uint32_t v[1280])
# frame of 32 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_high11:
	# for (uint64_t i = 0; i < 1280; i++) {
	#   w[i] = w[i] + 8381441 - (v[i] >> 11);
	# }
	mov eax, 8381441                             # 16256
	movq xmm0, rax                               # 16261
	pshufd xmm0, xmm0, 0                         # 16266
	{load} xor r14d, r14d                        # 16271
	movq xmm15, qword ptr [r15 + 8]              # 16274 w
	movq r13, xmm15                              # 16280
	movq xmm15, qword ptr [r15 + 16]             # 16285 v
	movq r12, xmm15                              # 16291
.L16296:
	movdqu xmm1, xmmword ptr [r13 + 4*r14]       # 16296 w
	paddd xmm1, xmm0                             # 16303
	movdqu xmm2, xmmword ptr [r12 + 4*r14]       # 16307 v
	psrld xmm2, 11                               # 16313
	psubd xmm1, xmm2                             # 16318
	movdqu xmmword ptr [r13 + 4*r14], xmm1       # 16322 w
	add r14, 4                                   # 16329
	cmp r14, 1280                                # 16333
	jb .L16296                                   # 16340
	{load} xor eax, eax                          # 16342
	ret                                          # 16344
	.fill 23, 1, 204

# lift11(uint32_t a[restrict 1280])
# frame of 16 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_lift11:
	# for (uint64_t i = 0; i < 1280; i++) {
	#   a[i] += 2098176;
	# }
	mov eax, 2098176                             # 16368
	movq xmm0, rax                               # 16373
	pshufd xmm0, xmm0, 0                         # 16378
	{load} xor r14d, r14d                        # 16383
	movq xmm15, qword ptr [r15 + 8]              # 16386 a
	movq r13, xmm15                              # 16392
.L16397:
	movdqu xmm1, xmmword ptr [r13 + 4*r14]       # 16397 a
	paddd xmm1, xmm0                             # 16404
	movdqu xmmword ptr [r13 + 4*r14], xmm1       # 16408 a
	add r14, 4                                   # 16415
	cmp r14, 1280                                # 16419
	jb .L16397                                   # 16426
	{load} xor eax, eax                          # 16428
	ret                                          # 16430
	.fill 17, 1, 204

# fcmul(uint32_t *restrict v, uint64_t v_len, const uint32_t *s, uint64_t s_len, const uint32_t c[256])
# frame of 48 bytes at r15: arguments and saved values from 0
m_fcmul:
	# for (uint64_t i = 0, i_end = v_len >> 8; i < i_end; i++) {
	movq xmm15, qword ptr [r15 + 16]             # 16448 v_len
	movq rax, xmm15                              # 16454
	shr rax, 8                                   # 16459
	cmp rax, 0                                   # 16463
	jbe .L16709                                  # 16467
	mov qword ptr [r15 + 16], rax                # 16473 i_end
	{load} xor r14d, r14d                        # 16477
	movq xmm15, qword ptr [r15 + 8]              # 16480 v
	movq r13, xmm15                              # 16486
	movq xmm15, qword ptr [r15 + 24]             # 16491 s
	movq r12, xmm15                              # 16497
	movq xmm15, qword ptr [r15 + 40]             # 16502 c
	movq rbx, xmm15                              # 16508
.L16513:
	#   for (uint64_t j = 0; j < 256; j++) {
	{load} xor r11d, r11d                        # 16513
.L16516:
	#     uint32_t mont_r = p_mont((uint64_t)c[j] * s[256 * i + j]);   [c=rbx j=r11 i=r14 s=r12]
	mov eax, dword ptr [rbx + 4*r11]             # 16516 c
	mov edx, 256                                 # 16520
	imul rdx, r14                                # 16525
	{load} add rdx, r11                          # 16529
	mov edx, dword ptr [r12 + 4*rdx]             # 16532 s
	imul rax, rdx                                # 16536
	#       mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rax]
	{load} mov edx, eax                          # 16540
	imul edx, edx, 4236238847                    # 16542
	#       mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rdx p=rax]
	imul rdx, rdx, 8380417                       # 16548
	{load} add rax, rdx                          # 16555
	shr rax, 32                                  # 16558
	#     v[256 * i + j] = mont_r;   [i=r14 j=r11 v=r13 mont_r=rax]
	mov edx, 256                                 # 16562
	imul rdx, r14                                # 16567
	{load} add rdx, r11                          # 16571
	mov dword ptr [r13 + 4*rdx], eax             # 16574 v
	#   }   [j=r11]
	add r11, 1                                   # 16579
	cmp r11, 256                                 # 16583
	jb .L16516                                   # 16590
	#   p_backward(v + 256 * i);   [i=r14 v=r13]
	mov eax, 256                                 # 16592
	imul rax, r14                                # 16597
	lea rax, [r13 + 4*rax]                       # 16601
	mov qword ptr [r15 + 32], r14                # 16606 i
	mov qword ptr [r15 + 56], rax                # 16610 argument a
	movq xmm15, qword ptr [r15]                  # 16614 io
	movq rax, xmm15                              # 16619
	mov qword ptr [r15 + 48], rax                # 16624 argument io
	lea r15, [r15 + 48]                          # 16628
	call m_backward                              # 16632
	lea r15, [r15 - 48]                          # 16637
	# }
	movq xmm15, qword ptr [r15 + 32]             # 16641 i
	movq r14, xmm15                              # 16647
	add r14, 1                                   # 16652
	movq xmm15, qword ptr [r15 + 8]              # 16656 v
	movq r13, xmm15                              # 16662
	movq xmm15, qword ptr [r15 + 24]             # 16667 s
	movq r12, xmm15                              # 16673
	movq xmm15, qword ptr [r15 + 40]             # 16678 c
	movq rbx, xmm15                              # 16684
	movq xmm15, qword ptr [r15 + 16]             # 16689 i_end
	movq rax, xmm15                              # 16695
	{load} cmp r14, rax                          # 16700
	jb .L16513                                   # 16703
.L16709:
	{load} xor eax, eax                          # 16709
	ret                                          # 16711
	.fill 24, 1, 204

# open_ball(uint32_t c[restrict 256], const uint8_t ct[48])
# frame of 288 bytes at r15: arguments and saved values from 0, s from 32
m_open_ball:
	pxor xmm0, xmm0                              # 16736
	lea rax, [r15 + 32]                          # 16740 &s
	lea rdx, [r15 + 288]                         # 16744 &next frame
.L16751:
	movdqu xmmword ptr [rax], xmm0               # 16751 zeros
	lea rax, [rax + 16]                          # 16755
	{load} cmp rax, rdx                          # 16759
	jb .L16751                                   # 16762
	# p_shake256_1(ct, 48, s, 256);
	movq xmm15, qword ptr [r15]                  # 16764 io
	movq rax, xmm15                              # 16769
	mov qword ptr [r15 + 288], rax               # 16774 argument io
	movq xmm15, qword ptr [r15 + 16]             # 16781 ct
	movq rcx, xmm15                              # 16787
	mov qword ptr [r15 + 296], rcx               # 16792 argument m0
	mov ecx, 48                                  # 16799
	mov qword ptr [r15 + 304], rcx               # 16804 argument m0_len
	lea rsi, [r15 + 32]                          # 16811 &s
	mov qword ptr [r15 + 312], rsi               # 16815 argument out
	mov edi, 256                                 # 16822
	mov qword ptr [r15 + 320], rdi               # 16827 argument out_len
	lea r15, [r15 + 288]                         # 16834
	call m_shake256_1                            # 16841
	lea r15, [r15 - 288]                         # 16846
	# p_vzero(c, 256);
	movq xmm15, qword ptr [r15]                  # 16853 io
	movq rax, xmm15                              # 16858
	mov qword ptr [r15 + 288], rax               # 16863 argument io
	movq xmm15, qword ptr [r15 + 8]              # 16870 c
	movq rdx, xmm15                              # 16876
	mov qword ptr [r15 + 296], rdx               # 16881 argument a
	mov ecx, 256                                 # 16888
	mov qword ptr [r15 + 304], rcx               # 16893 argument a_len
	lea r15, [r15 + 288]                         # 16900
	call m_vzero                                 # 16907
	lea r15, [r15 - 288]                         # 16912
	# uint64_t signs = p_load64(s);
	#   load64: uint32_t load32_r = p_load32(s);
	#   load64: uint32_t load32_r_2 = p_load32(s + 4);
	#   load64: return load32_r + ((uint64_t)load32_r_2 << 32);
	mov rax, qword ptr [r15 + 32]                # 16919 s
	# uint64_t i = 207;
	# for (uint64_t t = 8; t < 256; t++) {
	mov r14d, 207                                # 16923
	mov r13d, 8                                  # 16929
	movq xmm15, qword ptr [r15 + 8]              # 16935 c
	movq r12, xmm15                              # 16941
.L16946:
	#   uint64_t j = s[t];   [t=r13]
	movzx edx, byte ptr [r15 + r13 + 32]         # 16946 s
	#   if (i < 256 && j <= i) {   [i=r14 j=rdx]
	cmp r14, 256                                 # 16952
	setb cl                                      # 16959
	movzx ecx, cl                                # 16962
	{load} cmp rdx, r14                          # 16965
	setbe sil                                    # 16968
	movzx esi, sil                               # 16972
	{load} and ecx, esi                          # 16976
	cmp rcx, 0                                   # 16978
	je .L17033                                   # 16982
	#     c[i] = c[j];   [c=r12 j=rdx i=r14]
	mov ecx, dword ptr [r12 + 4*rdx]             # 16984 c
	mov dword ptr [r12 + 4*r14], ecx             # 16988 c
	#     c[j] = (uint32_t)(1 + 8380415 * ((signs >> (i - 207)) & 1));   [i=r14 signs=rax c=r12 j=rdx]
	{load} mov rcx, r14                          # 16992
	sub rcx, 207                                 # 16995
	{load} mov rsi, rax                          # 17002
	shr rsi, cl                                  # 17005
	and rsi, 1                                   # 17008
	mov ecx, 8380415                             # 17012
	imul rcx, rsi                                # 17017
	add rcx, 1                                   # 17021
	mov dword ptr [r12 + 4*rdx], ecx             # 17025 c
	#     i += 1;   [i=r14]
	add r14, 1                                   # 17029
.L17033:
	# }   [t=r13]
	add r13, 1                                   # 17033
	cmp r13, 256                                 # 17037
	jb .L16946                                   # 17044
	# p_fntt(c);   [c=r12]
	mov qword ptr [r15 + 16], r14                # 17046 i
	mov qword ptr [r15 + 296], r12               # 17050 argument a
	movq xmm15, qword ptr [r15]                  # 17057 io
	movq rax, xmm15                              # 17062
	mov qword ptr [r15 + 288], rax               # 17067 argument io
	lea r15, [r15 + 288]                         # 17074
	call m_fntt                                  # 17081
	lea r15, [r15 - 288]                         # 17086
	# return i >> 8;
	movq xmm15, qword ptr [r15 + 16]             # 17093 i
	movq rax, xmm15                              # 17099
	shr rax, 8                                   # 17104
	ret                                          # 17108
	.fill 27, 1, 204

# vzero(uint32_t *restrict a, uint64_t a_len)
# frame of 32 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_vzero:
	# for (uint64_t i = 0; i < a_len; i++) {
	#   a[i] = 0;
	# }
	movq xmm15, qword ptr [r15 + 16]             # 17136 a_len
	movq rax, xmm15                              # 17142
	and rax, 3                                   # 17147
	movq xmm15, qword ptr [r15 + 16]             # 17151 a_len
	movq rdx, xmm15                              # 17157
	{load} sub rdx, rax                          # 17162
	cmp rdx, 0                                   # 17165
	jbe .L17205                                  # 17169
	{load} xor r14d, r14d                        # 17171
	movq xmm15, qword ptr [r15 + 8]              # 17174 a
	movq r13, xmm15                              # 17180
.L17185:
	pxor xmm0, xmm0                              # 17185
	movdqu xmmword ptr [r13 + 4*r14], xmm0       # 17189 a
	add r14, 4                                   # 17196
	{load} cmp r14, rdx                          # 17200
	jb .L17185                                   # 17203
.L17205:
	movq xmm15, qword ptr [r15 + 16]             # 17205 a_len
	movq rax, xmm15                              # 17211
	{load} cmp rdx, rax                          # 17216
	jae .L17248                                  # 17219
	movq xmm15, qword ptr [r15 + 8]              # 17221 a
	movq r14, xmm15                              # 17227
	{load} xor r13d, r13d                        # 17232
.L17235:
	mov dword ptr [r14 + 4*rdx], r13d            # 17235 a
	add rdx, 1                                   # 17239
	{load} cmp rdx, rax                          # 17243
	jb .L17235                                   # 17246
.L17248:
	{load} xor eax, eax                          # 17248
	ret                                          # 17250
	.fill 29, 1, 204

# commit_to(uint64_t k, uint8_t ct[restrict 48], uint32_t y[restrict 1280], uint32_t w[restrict 1536], const uint32_t A[7680], const uint8_t mu[64], const uint8_t rho[64])
# frame of 832 bytes at r15: arguments and saved values from 0, b from 64
m_commit_to:
	pxor xmm0, xmm0                              # 17280
	lea rax, [r15 + 64]                          # 17284 &b
	lea rdx, [r15 + 832]                         # 17288 &next frame
.L17295:
	movdqu xmmword ptr [rax], xmm0               # 17295 zeros
	lea rax, [rax + 16]                          # 17299
	{load} cmp rax, rdx                          # 17303
	jb .L17295                                   # 17306
	# p_mask(k, y, rho);
	movq xmm15, qword ptr [r15]                  # 17308 io
	movq rax, xmm15                              # 17313
	mov qword ptr [r15 + 832], rax               # 17318 argument io
	movq xmm15, qword ptr [r15 + 8]              # 17325 k
	movq rcx, xmm15                              # 17331
	mov qword ptr [r15 + 840], rcx               # 17336 argument k
	movq xmm15, qword ptr [r15 + 24]             # 17343 y
	movq rcx, xmm15                              # 17349
	mov qword ptr [r15 + 848], rcx               # 17354 argument y
	movq xmm15, qword ptr [r15 + 56]             # 17361 rho
	movq rsi, xmm15                              # 17367
	mov qword ptr [r15 + 856], rsi               # 17372 argument rho
	lea r15, [r15 + 832]                         # 17379
	call m_mask                                  # 17386
	lea r15, [r15 - 832]                         # 17391
	# p_famul(w, A, y);
	movq xmm15, qword ptr [r15]                  # 17398 io
	movq rax, xmm15                              # 17403
	mov qword ptr [r15 + 832], rax               # 17408 argument io
	movq xmm15, qword ptr [r15 + 32]             # 17415 w
	movq rdx, xmm15                              # 17421
	mov qword ptr [r15 + 840], rdx               # 17426 argument w
	movq xmm15, qword ptr [r15 + 40]             # 17433 A
	movq rcx, xmm15                              # 17439
	mov qword ptr [r15 + 848], rcx               # 17444 argument A
	movq xmm15, qword ptr [r15 + 24]             # 17451 y
	movq rcx, xmm15                              # 17457
	mov qword ptr [r15 + 856], rcx               # 17462 argument y
	lea r15, [r15 + 832]                         # 17469
	call m_famul                                 # 17476
	lea r15, [r15 - 832]                         # 17481
	# for (uint64_t n = 0; n < 768; n++) {
	{load} xor r14d, r14d                        # 17488
	movq xmm15, qword ptr [r15 + 32]             # 17491 w
	movq r13, xmm15                              # 17497
.L17502:
	#   uint32_t top_r = p_top(w[2 * n]);   [n=r14 w=r13]
	mov eax, 2                                   # 17502
	imul rax, r14                                # 17507
	mov eax, dword ptr [r13 + 4*rax]             # 17511 w
	#     top: return (((a + 127) >> 7) * 1025 + 2097152) >> 22;   [a=rax]
	add eax, 127                                 # 17516
	shr eax, 7                                   # 17519
	imul eax, eax, 1025                          # 17522
	{load} add eax, 2097152                      # 17528
	shr eax, 22                                  # 17534
	#   uint32_t top_r_2 = p_top(w[2 * n + 1]);   [n=r14 w=r13]
	mov edx, 2                                   # 17537
	imul rdx, r14                                # 17542
	mov edx, dword ptr [r13 + 4*rdx + 4]         # 17546 w+4
	#     top: return (((a + 127) >> 7) * 1025 + 2097152) >> 22;   [a=rdx]
	add edx, 127                                 # 17551
	shr edx, 7                                   # 17554
	imul edx, edx, 1025                          # 17557
	add edx, 2097152                             # 17563
	shr edx, 22                                  # 17569
	#   b[n] = (uint8_t)((top_r & 15) + 16 * (top_r_2 & 15));   [top_r=rax top_r_2=rdx n=r14]
	and eax, 15                                  # 17572
	and edx, 15                                  # 17575
	imul edx, edx, 16                            # 17578
	{load} add eax, edx                          # 17581
	mov byte ptr [r15 + r14 + 64], al            # 17583 b
	# }   [n=r14]
	add r14, 1                                   # 17588
	cmp r14, 768                                 # 17592
	jb .L17502                                   # 17599
	# p_shake256_2(mu, 64, b, 768, ct, 48);
	movq xmm15, qword ptr [r15]                  # 17601 io
	movq rax, xmm15                              # 17606
	mov qword ptr [r15 + 832], rax               # 17611 argument io
	movq xmm15, qword ptr [r15 + 48]             # 17618 mu
	movq rax, xmm15                              # 17624
	mov qword ptr [r15 + 840], rax               # 17629 argument m0
	mov eax, 64                                  # 17636
	mov qword ptr [r15 + 848], rax               # 17641 argument m0_len
	lea rdx, [r15 + 64]                          # 17648 &b
	mov qword ptr [r15 + 856], rdx               # 17652 argument m1
	mov ecx, 768                                 # 17659
	mov qword ptr [r15 + 864], rcx               # 17664 argument m1_len
	movq xmm15, qword ptr [r15 + 16]             # 17671 ct
	movq rsi, xmm15                              # 17677
	mov qword ptr [r15 + 872], rsi               # 17682 argument out
	mov esi, 48                                  # 17689
	mov qword ptr [r15 + 880], rsi               # 17694 argument out_len
	lea r15, [r15 + 832]                         # 17701
	call m_shake256_2                            # 17708
	lea r15, [r15 - 832]                         # 17713
	{load} xor eax, eax                          # 17720
	ret                                          # 17722
	.fill 21, 1, 204

# mask(uint64_t k, uint32_t y[restrict 1280], const uint8_t rho[64])
# frame of 704 bytes at r15: arguments and saved values from 0, b from 48, ix from 688
m_mask:
	pxor xmm0, xmm0                              # 17744
	lea rax, [r15 + 48]                          # 17748 &b
	lea rdx, [r15 + 704]                         # 17752 &next frame
.L17759:
	movdqu xmmword ptr [rax], xmm0               # 17759 zeros
	lea rax, [rax + 16]                          # 17763
	{load} cmp rax, rdx                          # 17767
	jb .L17759                                   # 17770
	# for (uint64_t r = 0; r < 5; r++) {
	{load} xor r14d, r14d                        # 17772
	movq xmm15, qword ptr [r15]                  # 17775 io
	movq r13, xmm15                              # 17780
	movq xmm15, qword ptr [r15 + 8]              # 17785 k
	movq r12, xmm15                              # 17791
	movq xmm15, qword ptr [r15 + 24]             # 17796 rho
	movq rbx, xmm15                              # 17802
.L17807:
	#   ix[0] = (uint8_t)(k + r);   [k=r12 r=r14]
	lea rax, [r12 + r14]                         # 17807
	movzx eax, al                                # 17811
	mov byte ptr [r15 + 688], al                 # 17814 ix
	#   ix[1] = (uint8_t)((k + r) >> 8);   [k=r12 r=r14]
	lea rax, [r12 + r14]                         # 17821
	shr rax, 8                                   # 17825
	movzx eax, al                                # 17829
	mov byte ptr [r15 + 689], al                 # 17832 ix+1
	#   p_shake256_2(rho, 64, ix, 2, b, 640);   [rho=rbx io=r13]
	mov qword ptr [r15 + 32], r14                # 17839 r
	mov qword ptr [r15 + 704], r13               # 17843 argument io
	mov qword ptr [r15 + 712], rbx               # 17850 argument m0
	mov eax, 64                                  # 17857
	mov qword ptr [r15 + 720], rax               # 17862 argument m0_len
	lea rdx, [r15 + 688]                         # 17869 &ix
	mov qword ptr [r15 + 728], rdx               # 17876 argument m1
	mov ecx, 2                                   # 17883
	mov qword ptr [r15 + 736], rcx               # 17888 argument m1_len
	lea rsi, [r15 + 48]                          # 17895 &b
	mov qword ptr [r15 + 744], rsi               # 17899 argument out
	mov edi, 640                                 # 17906
	mov qword ptr [r15 + 752], rdi               # 17911 argument out_len
	lea r15, [r15 + 704]                         # 17918
	call m_shake256_2                            # 17925
	lea r15, [r15 - 704]                         # 17930
	#   p_unpack20(y + 256 * r, 256, b, 640);
	mov eax, 256                                 # 17937
	movq xmm15, qword ptr [r15 + 32]             # 17942 r
	movq rdx, xmm15                              # 17948
	imul rax, rdx                                # 17953
	movq xmm15, qword ptr [r15 + 16]             # 17957 y
	movq rcx, xmm15                              # 17963
	lea rax, [rcx + 4*rax]                       # 17968
	mov qword ptr [r15 + 712], rax               # 17972 argument a
	movq xmm15, qword ptr [r15]                  # 17979 io
	movq rax, xmm15                              # 17984
	mov qword ptr [r15 + 704], rax               # 17989 argument io
	mov esi, 256                                 # 17996
	mov qword ptr [r15 + 720], rsi               # 18001 argument a_len
	lea rdi, [r15 + 48]                          # 18008 &b
	mov qword ptr [r15 + 728], rdi               # 18012 argument o
	mov r8d, 640                                 # 18019
	mov qword ptr [r15 + 736], r8                # 18025 argument o_len
	lea r15, [r15 + 704]                         # 18032
	call m_unpack20                              # 18039
	lea r15, [r15 - 704]                         # 18044
	# }
	movq xmm15, qword ptr [r15 + 32]             # 18051 r
	movq r14, xmm15                              # 18057
	add r14, 1                                   # 18062
	movq xmm15, qword ptr [r15]                  # 18066 io
	movq r13, xmm15                              # 18071
	movq xmm15, qword ptr [r15 + 8]              # 18076 k
	movq r12, xmm15                              # 18082
	movq xmm15, qword ptr [r15 + 24]             # 18087 rho
	movq rbx, xmm15                              # 18093
	cmp r14, 5                                   # 18098
	jb .L17807                                   # 18102
	# p_ffrom(524288, y, 1280);   [io=r13]
	mov qword ptr [r15 + 704], r13               # 18108 argument io
	mov eax, 524288                              # 18115
	mov qword ptr [r15 + 712], rax               # 18120 argument x
	movq xmm15, qword ptr [r15 + 16]             # 18127 y
	movq rdx, xmm15                              # 18133
	mov qword ptr [r15 + 720], rdx               # 18138 argument a
	mov edx, 1280                                # 18145
	mov qword ptr [r15 + 728], rdx               # 18150 argument a_len
	lea r15, [r15 + 704]                         # 18157
	call m_ffrom                                 # 18164
	lea r15, [r15 - 704]                         # 18169
	{load} xor eax, eax                          # 18176
	ret                                          # 18178
	.fill 29, 1, 204

# unpack20(uint32_t *restrict a, uint64_t a_len, const uint8_t *o, uint64_t o_len)
# frame of 48 bytes at r15: arguments and saved values from 0
m_unpack20:
	# for (uint64_t i = 0, i_end = a_len >> 1; i < i_end; i++) {
	movq xmm15, qword ptr [r15 + 16]             # 18208 a_len
	movq rax, xmm15                              # 18214
	shr rax, offset one                          # 18219
	cmp rax, 0                                   # 18223
	jbe .L18331                                  # 18227
	{load} xor r14d, r14d                        # 18229
	movq xmm15, qword ptr [r15 + 8]              # 18232 a
	movq r13, xmm15                              # 18238
	movq xmm15, qword ptr [r15 + 24]             # 18243 o
	movq r12, xmm15                              # 18249
.L18254:
	#   uint32_t load32_r = p_load32(o + 5 * i);   [i=r14 o=r12]
	mov edx, 5                                   # 18254
	imul rdx, r14                                # 18259
	lea rdx, [r12 + rdx]                         # 18263
	#     load32: return s[0] + ((uint32_t)s[1] << 8) + ((uint32_t)s[2] << 16) + ((uint32_t)s[3] << 24);
	mov edx, dword ptr [rdx]                     # 18267
	#   a[2 * i] = load32_r & 0xfffff;   [i=r14 load32_r=rdx a=r13]
	mov ecx, 2                                   # 18269
	imul rcx, r14                                # 18274
	and edx, 1048575                             # 18278
	mov dword ptr [r13 + 4*rcx], edx             # 18284 a
	#   uint32_t load32_r_2 = p_load32(o + (5 * i + 1));   [i=r14 o=r12]
	mov edx, 5                                   # 18289
	imul rdx, r14                                # 18294
	lea rdx, [r12 + rdx + 1]                     # 18298
	#     load32: return s[0] + ((uint32_t)s[1] << 8) + ((uint32_t)s[2] << 16) + ((uint32_t)s[3] << 24);
	mov edx, dword ptr [rdx]                     # 18303
	#   a[2 * i + 1] = load32_r_2 >> 12;   [i=r14 load32_r_2=rdx a=r13]
	mov ecx, 2                                   # 18305
	imul rcx, r14                                # 18310
	shr edx, 12                                  # 18314
	mov dword ptr [r13 + 4*rcx + 4], edx         # 18317 a+4
	# }   [i=r14 i_end=rax]
	add r14, 1                                   # 18322
	{load} cmp r14, rax                          # 18326
	jb .L18254                                   # 18329
.L18331:
	{load} xor eax, eax                          # 18331
	ret                                          # 18333
	.fill 18, 1, 204

# unpack13(uint32_t *restrict a, uint64_t a_len, const uint8_t *o, uint64_t o_len)
# frame of 48 bytes at r15: arguments and saved values from 0
m_unpack13:
	# for (uint64_t i = 0, i_end = a_len >> 3; i < i_end; i++) {
	movq xmm15, qword ptr [r15 + 16]             # 18352 a_len
	movq rax, xmm15                              # 18358
	shr rax, 3                                   # 18363
	cmp rax, 0                                   # 18367
	jbe .L18655                                  # 18371
	{load} xor r14d, r14d                        # 18377
	movq xmm15, qword ptr [r15 + 8]              # 18380 a
	movq r13, xmm15                              # 18386
	movq xmm15, qword ptr [r15 + 24]             # 18391 o
	movq r12, xmm15                              # 18397
.L18402:
	#   uint64_t x = p_load64(o + 13 * i);   [i=r14 o=r12]
	mov edx, 13                                  # 18402
	imul rdx, r14                                # 18407
	lea rdx, [r12 + rdx]                         # 18411
	#     load64: uint32_t load32_r = p_load32(s);
	#     load64: uint32_t load32_r_2 = p_load32(s + 4);
	#     load64: return load32_r + ((uint64_t)load32_r_2 << 32);
	mov rdx, qword ptr [rdx]                     # 18415
	#   uint64_t y = p_load64(o + (13 * i + 5));   [i=r14 o=r12]
	mov ecx, 13                                  # 18418
	imul rcx, r14                                # 18423
	lea rcx, [r12 + rcx + 5]                     # 18427
	#     load64: uint32_t load32_r = p_load32(s);
	#     load64: uint32_t load32_r_2 = p_load32(s + 4);
	#     load64: return load32_r + ((uint64_t)load32_r_2 << 32);
	mov rcx, qword ptr [rcx]                     # 18432
	#   a[8 * i] = (uint32_t)(x & 0x1fff);   [i=r14 x=rdx a=r13]
	mov esi, 8                                   # 18435
	imul rsi, r14                                # 18440
	{load} mov rdi, rdx                          # 18444
	and rdi, 8191                                # 18447
	mov dword ptr [r13 + 4*rsi], edi             # 18454 a
	#   a[8 * i + 1] = (uint32_t)((x >> 13) & 0x1fff);   [i=r14 x=rdx a=r13]
	mov esi, 8                                   # 18459
	imul rsi, r14                                # 18464
	{load} mov rdi, rdx                          # 18468
	shr rdi, 13                                  # 18471
	and rdi, 8191                                # 18475
	mov dword ptr [r13 + 4*rsi + 4], edi         # 18482 a+4
	#   a[8 * i + 2] = (uint32_t)((x >> 26) & 0x1fff);   [i=r14 x=rdx a=r13]
	mov esi, 8                                   # 18487
	imul rsi, r14                                # 18492
	{load} mov rdi, rdx                          # 18496
	shr rdi, 26                                  # 18499
	and rdi, 8191                                # 18503
	mov dword ptr [r13 + 4*rsi + 8], edi         # 18510 a+8
	#   a[8 * i + 3] = (uint32_t)((x >> 39) & 0x1fff);   [i=r14 x=rdx a=r13]
	mov esi, 8                                   # 18515
	imul rsi, r14                                # 18520
	shr rdx, 39                                  # 18524
	and rdx, 8191                                # 18528
	mov dword ptr [r13 + 4*rsi + 12], edx        # 18535 a+12
	#   a[8 * i + 4] = (uint32_t)((y >> 12) & 0x1fff);   [i=r14 y=rcx a=r13]
	mov edx, 8                                   # 18540
	imul rdx, r14                                # 18545
	{load} mov rsi, rcx                          # 18549
	shr rsi, 12                                  # 18552
	and rsi, 8191                                # 18556
	mov dword ptr [r13 + 4*rdx + 16], esi        # 18563 a+16
	#   a[8 * i + 5] = (uint32_t)((y >> 25) & 0x1fff);   [i=r14 y=rcx a=r13]
	mov edx, 8                                   # 18568
	imul rdx, r14                                # 18573
	{load} mov rsi, rcx                          # 18577
	shr rsi, 25                                  # 18580
	and rsi, 8191                                # 18584
	mov dword ptr [r13 + 4*rdx + 20], esi        # 18591 a+20
	#   a[8 * i + 6] = (uint32_t)((y >> 38) & 0x1fff);   [i=r14 y=rcx a=r13]
	mov edx, 8                                   # 18596
	imul rdx, r14                                # 18601
	{load} mov rsi, rcx                          # 18605
	shr rsi, 38                                  # 18608
	and rsi, 8191                                # 18612
	mov dword ptr [r13 + 4*rdx + 24], esi        # 18619 a+24
	#   a[8 * i + 7] = (uint32_t)(y >> 51);   [i=r14 y=rcx a=r13]
	mov edx, 8                                   # 18624
	imul rdx, r14                                # 18629
	shr rcx, 51                                  # 18633
	mov dword ptr [r13 + 4*rdx + 28], ecx        # 18637 a+28
	# }   [i=r14 i_end=rax]
	add r14, 1                                   # 18642
	{load} cmp r14, rax                          # 18646
	jb .L18402                                   # 18649
.L18655:
	{load} xor eax, eax                          # 18655
	ret                                          # 18657
	.fill 30, 1, 204

# secrets(uint32_t s[restrict 1536], const uint8_t x[1408])
# frame of 5152 bytes at r15: arguments and saved values from 0, t from 32
m_secrets:
	pxor xmm0, xmm0                              # 18688
	lea rax, [r15 + 32]                          # 18692 &t
	lea rdx, [r15 + 5152]                        # 18696 &next frame
.L18703:
	movdqu xmmword ptr [rax], xmm0               # 18703 zeros
	lea rax, [rax + 16]                          # 18707
	{load} cmp rax, rdx                          # 18711
	jb .L18703                                   # 18714
	# p_unpack4(t, 1280, x, 640);
	movq xmm15, qword ptr [r15]                  # 18716 io
	movq rax, xmm15                              # 18721
	mov qword ptr [r15 + 5152], rax              # 18726 argument io
	lea rcx, [r15 + 32]                          # 18733 &t
	mov qword ptr [r15 + 5160], rcx              # 18737 argument a
	mov esi, 1280                                # 18744
	mov qword ptr [r15 + 5168], rsi              # 18749 argument a_len
	movq xmm15, qword ptr [r15 + 16]             # 18756 x
	movq rdi, xmm15                              # 18762
	mov qword ptr [r15 + 5176], rdi              # 18767 argument o
	mov r8d, 640                                 # 18774
	mov qword ptr [r15 + 5184], r8               # 18780 argument o_len
	lea r15, [r15 + 5152]                        # 18787
	call m_unpack4                               # 18794
	lea r15, [r15 - 5152]                        # 18799
	# p_unpack4(s, 1536, x + 640, 768);
	movq xmm15, qword ptr [r15 + 16]             # 18806 x
	movq rax, xmm15                              # 18812
	lea rax, [rax + 640]                         # 18817
	mov qword ptr [r15 + 5176], rax              # 18824 argument o
	movq xmm15, qword ptr [r15]                  # 18831 io
	movq rax, xmm15                              # 18836
	mov qword ptr [r15 + 5152], rax              # 18841 argument io
	movq xmm15, qword ptr [r15 + 8]              # 18848 s
	movq rdx, xmm15                              # 18854
	mov qword ptr [r15 + 5160], rdx              # 18859 argument a
	mov ecx, 1536                                # 18866
	mov qword ptr [r15 + 5168], rcx              # 18871 argument a_len
	mov esi, 768                                 # 18878
	mov qword ptr [r15 + 5184], rsi              # 18883 argument o_len
	lea r15, [r15 + 5152]                        # 18890
	call m_unpack4                               # 18897
	lea r15, [r15 - 5152]                        # 18902
	# p_joint(s, t);
	movq xmm15, qword ptr [r15]                  # 18909 io
	movq rax, xmm15                              # 18914
	mov qword ptr [r15 + 5152], rax              # 18919 argument io
	movq xmm15, qword ptr [r15 + 8]              # 18926 s
	movq rdx, xmm15                              # 18932
	mov qword ptr [r15 + 5160], rdx              # 18937 argument a
	lea rcx, [r15 + 32]                          # 18944 &t
	mov qword ptr [r15 + 5168], rcx              # 18948 argument b
	lea r15, [r15 + 5152]                        # 18955
	call m_joint                                 # 18962
	lea r15, [r15 - 5152]                        # 18967
	# p_turn(4, s + 1280, 256);
	movq xmm15, qword ptr [r15 + 8]              # 18974 s
	movq rax, xmm15                              # 18980
	lea rdx, [rax + 5120]                        # 18985
	mov qword ptr [r15 + 5168], rdx              # 18992 argument a
	movq xmm15, qword ptr [r15]                  # 18999 io
	movq rdx, xmm15                              # 19004
	mov qword ptr [r15 + 5152], rdx              # 19009 argument io
	mov ecx, 4                                   # 19016
	mov qword ptr [r15 + 5160], rcx              # 19021 argument x
	mov esi, 256                                 # 19028
	mov qword ptr [r15 + 5176], rsi              # 19033 argument a_len
	lea r15, [r15 + 5152]                        # 19040
	call m_turn                                  # 19047
	lea r15, [r15 - 5152]                        # 19052
	# p_lower(s, 1536);
	movq xmm15, qword ptr [r15]                  # 19059 io
	movq rax, xmm15                              # 19064
	mov qword ptr [r15 + 5152], rax              # 19069 argument io
	movq xmm15, qword ptr [r15 + 8]              # 19076 s
	movq rdx, xmm15                              # 19082
	mov qword ptr [r15 + 5160], rdx              # 19087 argument a
	mov ecx, 1536                                # 19094
	mov qword ptr [r15 + 5168], rcx              # 19099 argument a_len
	lea r15, [r15 + 5152]                        # 19106
	call m_lower                                 # 19113
	lea r15, [r15 - 5152]                        # 19118
	# p_fntts(s, 1536);
	movq xmm15, qword ptr [r15]                  # 19125 io
	movq rax, xmm15                              # 19130
	mov qword ptr [r15 + 5152], rax              # 19135 argument io
	movq xmm15, qword ptr [r15 + 8]              # 19142 s
	movq rax, xmm15                              # 19148
	mov qword ptr [r15 + 5160], rax              # 19153 argument a
	mov eax, 1536                                # 19160
	mov qword ptr [r15 + 5168], rax              # 19165 argument a_len
	lea r15, [r15 + 5152]                        # 19172
	call m_fntts                                 # 19179
	lea r15, [r15 - 5152]                        # 19184
	{load} xor eax, eax                          # 19191
	ret                                          # 19193
	.fill 22, 1, 204

# fntts(uint32_t *restrict a, uint64_t a_len)
# frame of 32 bytes at r15: arguments and saved values from 0
m_fntts:
	# for (uint64_t i = 0, i_end = a_len >> 8; i < i_end; i++) {
	movq xmm15, qword ptr [r15 + 16]             # 19216 a_len
	movq rax, xmm15                              # 19222
	shr rax, 8                                   # 19227
	cmp rax, 0                                   # 19231
	jbe .L19355                                  # 19235
	mov qword ptr [r15 + 16], rax                # 19237 i_end
	{load} xor r14d, r14d                        # 19241
	movq xmm15, qword ptr [r15]                  # 19244 io
	movq r13, xmm15                              # 19249
	movq xmm15, qword ptr [r15 + 8]              # 19254 a
	movq r12, xmm15                              # 19260
.L19265:
	#   p_fntt(a + 256 * i);   [i=r14 a=r12 io=r13]
	mov eax, 256                                 # 19265
	imul rax, r14                                # 19270
	lea rax, [r12 + 4*rax]                       # 19274
	mov qword ptr [r15 + 24], r14                # 19278 i
	mov qword ptr [r15 + 32], r13                # 19282 argument io
	mov qword ptr [r15 + 40], rax                # 19286 argument a
	lea r15, [r15 + 32]                          # 19290
	call m_fntt                                  # 19294
	lea r15, [r15 - 32]                          # 19299
	# }
	movq xmm15, qword ptr [r15 + 24]             # 19303 i
	movq r14, xmm15                              # 19309
	add r14, 1                                   # 19314
	movq xmm15, qword ptr [r15]                  # 19318 io
	movq r13, xmm15                              # 19323
	movq xmm15, qword ptr [r15 + 8]              # 19328 a
	movq r12, xmm15                              # 19334
	movq xmm15, qword ptr [r15 + 16]             # 19339 i_end
	movq rax, xmm15                              # 19345
	{load} cmp r14, rax                          # 19350
	jb .L19265                                   # 19353
.L19355:
	{load} xor eax, eax                          # 19355
	ret                                          # 19357
	.fill 18, 1, 204

# fntt(uint32_t a[restrict 256])
# frame of 16 bytes at r15: arguments and saved values from 0
m_fntt:
	# p_forth(a);
	movq xmm15, qword ptr [r15]                  # 19376 io
	movq rax, xmm15                              # 19381
	mov qword ptr [r15 + 16], rax                # 19386 argument io
	movq xmm15, qword ptr [r15 + 8]              # 19390 a
	movq rdx, xmm15                              # 19396
	mov qword ptr [r15 + 24], rdx                # 19401 argument a
	lea r15, [r15 + 16]                          # 19405
	call m_forth                                 # 19409
	lea r15, [r15 - 16]                          # 19414
	# p_fold(a, 256);
	movq xmm15, qword ptr [r15]                  # 19418 io
	movq rax, xmm15                              # 19423
	mov qword ptr [r15 + 16], rax                # 19428 argument io
	movq xmm15, qword ptr [r15 + 8]              # 19432 a
	movq rdx, xmm15                              # 19438
	mov qword ptr [r15 + 24], rdx                # 19443 argument a
	mov ecx, 256                                 # 19447
	mov qword ptr [r15 + 32], rcx                # 19452 argument a_len
	lea r15, [r15 + 16]                          # 19456
	call m_fold                                  # 19460
	lea r15, [r15 - 16]                          # 19465
	# p_lower(a, 256);
	movq xmm15, qword ptr [r15]                  # 19469 io
	movq rax, xmm15                              # 19474
	mov qword ptr [r15 + 16], rax                # 19479 argument io
	movq xmm15, qword ptr [r15 + 8]              # 19483 a
	movq rax, xmm15                              # 19489
	mov qword ptr [r15 + 24], rax                # 19494 argument a
	mov eax, 256                                 # 19498
	mov qword ptr [r15 + 32], rax                # 19503 argument a_len
	lea r15, [r15 + 16]                          # 19507
	call m_lower                                 # 19511
	lea r15, [r15 - 16]                          # 19516
	{load} xor eax, eax                          # 19520
	ret                                          # 19522
	.fill 29, 1, 204

# joint(uint32_t a[restrict 1280], const uint32_t b[1280])
# frame of 32 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_joint:
	# for (uint64_t i = 0; i < 1280; i++) {
	#   a[i] = 8388613 - b[i] - (a[i] << 11);
	# }
	mov eax, 8388613                             # 19552
	movq xmm0, rax                               # 19557
	pshufd xmm0, xmm0, 0                         # 19562
	{load} xor r14d, r14d                        # 19567
	movq xmm15, qword ptr [r15 + 8]              # 19570 a
	movq r13, xmm15                              # 19576
	movq xmm15, qword ptr [r15 + 16]             # 19581 b
	movq r12, xmm15                              # 19587
.L19592:
	movdqu xmm1, xmmword ptr [r12 + 4*r14]       # 19592 b
	movdqa xmm2, xmm0                            # 19598
	psubd xmm2, xmm1                             # 19602
	movdqu xmm1, xmmword ptr [r13 + 4*r14]       # 19606 a
	pslld xmm1, 11                               # 19613
	psubd xmm2, xmm1                             # 19618
	movdqu xmmword ptr [r13 + 4*r14], xmm2       # 19622 a
	add r14, 4                                   # 19629
	cmp r14, 1280                                # 19633
	jb .L19592                                   # 19640
	{load} xor eax, eax                          # 19642
	ret                                          # 19644
	.fill 19, 1, 204

# unpack4(uint32_t *restrict a, uint64_t a_len, const uint8_t *o, uint64_t o_len)
# frame of 48 bytes at r15: arguments and saved values from 0
m_unpack4:
	# for (uint64_t i = 0; i < o_len; i++) {
	movq xmm15, qword ptr [r15 + 32]             # 19664 o_len
	movq rax, xmm15                              # 19670
	cmp rax, 0                                   # 19675
	jbe .L19759                                  # 19679
	{load} xor r14d, r14d                        # 19681
	movq xmm15, qword ptr [r15 + 8]              # 19684 a
	movq r13, xmm15                              # 19690
	movq xmm15, qword ptr [r15 + 24]             # 19695 o
	movq r12, xmm15                              # 19701
.L19706:
	#   a[2 * i] = o[i] & 15;   [i=r14 o=r12 a=r13]
	mov edx, 2                                   # 19706
	imul rdx, r14                                # 19711
	movzx ecx, byte ptr [r12 + r14]              # 19715 o
	and ecx, 15                                  # 19720
	mov dword ptr [r13 + 4*rdx], ecx             # 19723 a
	#   a[2 * i + 1] = o[i] >> 4;   [i=r14 o=r12 a=r13]
	mov edx, 2                                   # 19728
	imul rdx, r14                                # 19733
	movzx ecx, byte ptr [r12 + r14]              # 19737 o
	shr ecx, 4                                   # 19742
	mov dword ptr [r13 + 4*rdx + 4], ecx         # 19745 a+4
	# }   [i=r14]
	add r14, 1                                   # 19750
	{load} cmp r14, rax                          # 19754
	jb .L19706                                   # 19757
.L19759:
	{load} xor eax, eax                          # 19759
	ret                                          # 19761
	.fill 30, 1, 204

# bcopy(uint8_t *restrict a, uint64_t a_len, const uint8_t *b, uint64_t b_len)
# frame of 48 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_bcopy:
	# for (uint64_t i = 0; i < a_len; i++) {
	#   a[i] = b[i];
	# }
	movq xmm15, qword ptr [r15 + 16]             # 19792 a_len
	movq rax, xmm15                              # 19798
	and rax, 15                                  # 19803
	movq xmm15, qword ptr [r15 + 16]             # 19807 a_len
	movq rdx, xmm15                              # 19813
	{load} sub rdx, rax                          # 19818
	cmp rdx, 0                                   # 19821
	jbe .L19874                                  # 19825
	{load} xor r14d, r14d                        # 19827
	movq xmm15, qword ptr [r15 + 8]              # 19830 a
	movq r13, xmm15                              # 19836
	movq xmm15, qword ptr [r15 + 24]             # 19841 b
	movq r12, xmm15                              # 19847
.L19852:
	movdqu xmm0, xmmword ptr [r12 + r14]         # 19852 b
	movdqu xmmword ptr [r13 + r14], xmm0         # 19858 a
	add r14, 16                                  # 19865
	{load} cmp r14, rdx                          # 19869
	jb .L19852                                   # 19872
.L19874:
	movq xmm15, qword ptr [r15 + 16]             # 19874 a_len
	movq rax, xmm15                              # 19880
	{load} cmp rdx, rax                          # 19885
	jae .L19931                                  # 19888
	movq xmm15, qword ptr [r15 + 8]              # 19890 a
	movq r14, xmm15                              # 19896
	movq xmm15, qword ptr [r15 + 24]             # 19901 b
	movq r13, xmm15                              # 19907
.L19912:
	movzx ecx, byte ptr [r13 + rdx]              # 19912 b
	mov byte ptr [r14 + rdx], cl                 # 19918 a
	add rdx, 1                                   # 19922
	{load} cmp rdx, rax                          # 19926
	jb .L19912                                   # 19929
.L19931:
	{load} xor eax, eax                          # 19931
	ret                                          # 19933
	.fill 18, 1, 204

# split(uint32_t u[restrict 1536], uint32_t t[restrict 1536])
# frame of 32 bytes at r15: arguments and saved values from 0
m_split:
	# for (uint64_t n = 0; n < 1536; n++) {
	{load} xor r14d, r14d                        # 19952
	movq xmm15, qword ptr [r15 + 8]              # 19955 u
	movq r13, xmm15                              # 19961
	movq xmm15, qword ptr [r15 + 16]             # 19966 t
	movq r12, xmm15                              # 19972
.L19977:
	#   uint32_t a = (t[n] + 0xfff) >> 13;   [t=r12 n=r14]
	mov eax, dword ptr [r12 + 4*r14]             # 19977 t
	{load} add eax, 4095                         # 19981
	shr eax, 13                                  # 19987
	#   u[n] = a;   [u=r13 n=r14 a=rax]
	mov dword ptr [r13 + 4*r14], eax             # 19990 u
	#   t[n] = 4096 + (a << 13) - t[n];   [a=rax t=r12 n=r14]
	shl eax, 13                                  # 19995
	{load} add eax, 4096                         # 19998
	mov edx, dword ptr [r12 + 4*r14]             # 20004 t
	{load} sub eax, edx                          # 20008
	mov dword ptr [r12 + 4*r14], eax             # 20010 t
	# }   [n=r14]
	add r14, 1                                   # 20014
	cmp r14, 1536                                # 20018
	jb .L19977                                   # 20025
	{load} xor eax, eax                          # 20027
	ret                                          # 20029
	.fill 18, 1, 204

# fabar(uint32_t w[restrict 1536], const uint32_t A[7680], const uint32_t y[2816])
# frame of 32 bytes at r15: arguments and saved values from 0
m_fabar:
	# p_famul(w, A, y);
	movq xmm15, qword ptr [r15]                  # 20048 io
	movq rax, xmm15                              # 20053
	mov qword ptr [r15 + 32], rax                # 20058 argument io
	movq xmm15, qword ptr [r15 + 8]              # 20062 w
	movq rdx, xmm15                              # 20068
	mov qword ptr [r15 + 40], rdx                # 20073 argument w
	movq xmm15, qword ptr [r15 + 16]             # 20077 A
	movq rcx, xmm15                              # 20083
	mov qword ptr [r15 + 48], rcx                # 20088 argument A
	movq xmm15, qword ptr [r15 + 24]             # 20092 y
	movq rcx, xmm15                              # 20098
	mov qword ptr [r15 + 56], rcx                # 20103 argument y
	lea r15, [r15 + 32]                          # 20107
	call m_famul                                 # 20111
	lea r15, [r15 - 32]                          # 20116
	# p_fadd(w, 1536, y + 1280, 1536);
	movq xmm15, qword ptr [r15 + 24]             # 20120 y
	movq rax, xmm15                              # 20126
	lea rax, [rax + 5120]                        # 20131
	mov qword ptr [r15 + 56], rax                # 20138 argument b
	movq xmm15, qword ptr [r15]                  # 20142 io
	movq rax, xmm15                              # 20147
	mov qword ptr [r15 + 32], rax                # 20152 argument io
	movq xmm15, qword ptr [r15 + 8]              # 20156 w
	movq rax, xmm15                              # 20162
	mov qword ptr [r15 + 40], rax                # 20167 argument a
	mov eax, 1536                                # 20171
	mov qword ptr [r15 + 48], rax                # 20176 argument a_len
	mov qword ptr [r15 + 64], rax                # 20180 argument b_len
	lea r15, [r15 + 32]                          # 20184
	call m_fadd                                  # 20188
	lea r15, [r15 - 32]                          # 20193
	{load} xor eax, eax                          # 20197
	ret                                          # 20199
	.fill 24, 1, 204

# fadd(uint32_t *restrict a, uint64_t a_len, const uint32_t *b, uint64_t b_len)
# frame of 48 bytes at r15: arguments and saved values from 0
m_fadd:
	# p_plus(a, a_len, b, b_len);
	movq xmm15, qword ptr [r15]                  # 20224 io
	movq rax, xmm15                              # 20229
	mov qword ptr [r15 + 48], rax                # 20234 argument io
	movq xmm15, qword ptr [r15 + 8]              # 20238 a
	movq rdx, xmm15                              # 20244
	mov qword ptr [r15 + 56], rdx                # 20249 argument a
	movq xmm15, qword ptr [r15 + 16]             # 20253 a_len
	movq rcx, xmm15                              # 20259
	mov qword ptr [r15 + 64], rcx                # 20264 argument a_len
	movq xmm15, qword ptr [r15 + 24]             # 20268 b
	movq rsi, xmm15                              # 20274
	mov qword ptr [r15 + 72], rsi                # 20279 argument b
	movq xmm15, qword ptr [r15 + 32]             # 20283 b_len
	movq rsi, xmm15                              # 20289
	mov qword ptr [r15 + 80], rsi                # 20294 argument b_len
	lea r15, [r15 + 48]                          # 20298
	call m_plus                                  # 20302
	lea r15, [r15 - 48]                          # 20307
	# p_lower(a, a_len);
	movq xmm15, qword ptr [r15]                  # 20311 io
	movq rax, xmm15                              # 20316
	mov qword ptr [r15 + 48], rax                # 20321 argument io
	movq xmm15, qword ptr [r15 + 8]              # 20325 a
	movq rax, xmm15                              # 20331
	mov qword ptr [r15 + 56], rax                # 20336 argument a
	movq xmm15, qword ptr [r15 + 16]             # 20340 a_len
	movq rax, xmm15                              # 20346
	mov qword ptr [r15 + 64], rax                # 20351 argument a_len
	lea r15, [r15 + 48]                          # 20355
	call m_lower                                 # 20359
	lea r15, [r15 - 48]                          # 20364
	{load} xor eax, eax                          # 20368
	ret                                          # 20370
	.fill 29, 1, 204

# plus(uint32_t *restrict a, uint64_t a_len, const uint32_t *b, uint64_t b_len)
# frame of 48 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_plus:
	# for (uint64_t i = 0; i < a_len; i++) {
	#   a[i] += b[i];
	# }
	movq xmm15, qword ptr [r15 + 16]             # 20400 a_len
	movq rax, xmm15                              # 20406
	and rax, 3                                   # 20411
	movq xmm15, qword ptr [r15 + 16]             # 20415 a_len
	movq rdx, xmm15                              # 20421
	{load} sub rdx, rax                          # 20426
	cmp rdx, 0                                   # 20429
	jbe .L20493                                  # 20433
	{load} xor r14d, r14d                        # 20435
	movq xmm15, qword ptr [r15 + 8]              # 20438 a
	movq r13, xmm15                              # 20444
	movq xmm15, qword ptr [r15 + 24]             # 20449 b
	movq r12, xmm15                              # 20455
.L20460:
	movdqu xmm0, xmmword ptr [r13 + 4*r14]       # 20460 a
	movdqu xmm1, xmmword ptr [r12 + 4*r14]       # 20467 b
	paddd xmm0, xmm1                             # 20473
	movdqu xmmword ptr [r13 + 4*r14], xmm0       # 20477 a
	add r14, 4                                   # 20484
	{load} cmp r14, rdx                          # 20488
	jb .L20460                                   # 20491
.L20493:
	movq xmm15, qword ptr [r15 + 16]             # 20493 a_len
	movq rax, xmm15                              # 20499
	{load} cmp rdx, rax                          # 20504
	jae .L20555                                  # 20507
	movq xmm15, qword ptr [r15 + 8]              # 20509 a
	movq r14, xmm15                              # 20515
	movq xmm15, qword ptr [r15 + 24]             # 20520 b
	movq r13, xmm15                              # 20526
.L20531:
	mov ecx, dword ptr [r14 + 4*rdx]             # 20531 a
	mov esi, dword ptr [r13 + 4*rdx]             # 20535 b
	{load} add ecx, esi                          # 20540
	mov dword ptr [r14 + 4*rdx], ecx             # 20542 a
	add rdx, 1                                   # 20546
	{load} cmp rdx, rax                          # 20550
	jb .L20531                                   # 20553
.L20555:
	{load} xor eax, eax                          # 20555
	ret                                          # 20557
	.fill 18, 1, 204

# famul(uint32_t w[restrict 1536], const uint32_t A[7680], const uint32_t y[1280])
# frame of 5152 bytes at r15: arguments and saved values from 0, t from 32
m_famul:
	pxor xmm0, xmm0                              # 20576
	lea rax, [r15 + 32]                          # 20580 &t
	lea rdx, [r15 + 5152]                        # 20584 &next frame
.L20591:
	movdqu xmmword ptr [rax], xmm0               # 20591 zeros
	lea rax, [rax + 16]                          # 20595
	{load} cmp rax, rdx                          # 20599
	jb .L20591                                   # 20602
	# p_vcopy(t, 1280, y, 1280);
	movq xmm15, qword ptr [r15]                  # 20604 io
	movq rax, xmm15                              # 20609
	mov qword ptr [r15 + 5152], rax              # 20614 argument io
	lea rcx, [r15 + 32]                          # 20621 &t
	mov qword ptr [r15 + 5160], rcx              # 20625 argument a
	mov esi, 1280                                # 20632
	mov qword ptr [r15 + 5168], rsi              # 20637 argument a_len
	movq xmm15, qword ptr [r15 + 24]             # 20644 y
	movq rdi, xmm15                              # 20650
	mov qword ptr [r15 + 5176], rdi              # 20655 argument b
	mov qword ptr [r15 + 5184], rsi              # 20662 argument b_len
	lea r15, [r15 + 5152]                        # 20669
	call m_vcopy                                 # 20676
	lea r15, [r15 - 5152]                        # 20681
	# for (uint64_t i = 0; i < 5; i++) {
	{load} xor r14d, r14d                        # 20688
	movq xmm15, qword ptr [r15]                  # 20691 io
	movq r13, xmm15                              # 20696
.L20701:
	#   p_forth(t + 256 * i);   [i=r14 io=r13]
	mov eax, 256                                 # 20701
	imul rax, r14                                # 20706
	lea rax, [r15 + 4*rax + 32]                  # 20710 &t
	mov qword ptr [r15 + 24], r14                # 20715 i
	mov qword ptr [r15 + 5152], r13              # 20719 argument io
	mov qword ptr [r15 + 5160], rax              # 20726 argument a
	lea r15, [r15 + 5152]                        # 20733
	call m_forth                                 # 20740
	lea r15, [r15 - 5152]                        # 20745
	# }
	movq xmm15, qword ptr [r15 + 24]             # 20752 i
	movq r14, xmm15                              # 20758
	add r14, 1                                   # 20763
	movq xmm15, qword ptr [r15]                  # 20767 io
	movq r13, xmm15                              # 20772
	cmp r14, 5                                   # 20777
	jb .L20701                                   # 20781
	# for (uint64_t r = 0; r < 6; r++) {
	{load} xor r14d, r14d                        # 20783
	movq xmm15, qword ptr [r15 + 8]              # 20786 w
	movq r12, xmm15                              # 20792
	movq xmm15, qword ptr [r15 + 16]             # 20797 A
	movq rbx, xmm15                              # 20803
.L20808:
	#   p_frow(w + 256 * r, A + 1280 * r, t);   [r=r14 w=r12 A=rbx io=r13]
	mov eax, 256                                 # 20808
	imul rax, r14                                # 20813
	lea rax, [r12 + 4*rax]                       # 20817
	mov edx, 1280                                # 20821
	imul rdx, r14                                # 20826
	lea rdx, [rbx + 4*rdx]                       # 20830
	mov qword ptr [r15 + 24], r14                # 20834 r
	mov qword ptr [r15 + 5152], r13              # 20838 argument io
	mov qword ptr [r15 + 5160], rax              # 20845 argument w
	mov qword ptr [r15 + 5168], rdx              # 20852 argument A
	lea rax, [r15 + 32]                          # 20859 &t
	mov qword ptr [r15 + 5176], rax              # 20863 argument y
	lea r15, [r15 + 5152]                        # 20870
	call m_frow                                  # 20877
	lea r15, [r15 - 5152]                        # 20882
	#   p_backward(w + 256 * r);
	mov eax, 256                                 # 20889
	movq xmm15, qword ptr [r15 + 24]             # 20894 r
	movq rdx, xmm15                              # 20900
	imul rax, rdx                                # 20905
	movq xmm15, qword ptr [r15 + 8]              # 20909 w
	movq rcx, xmm15                              # 20915
	lea rax, [rcx + 4*rax]                       # 20920
	mov qword ptr [r15 + 5160], rax              # 20924 argument a
	movq xmm15, qword ptr [r15]                  # 20931 io
	movq rax, xmm15                              # 20936
	mov qword ptr [r15 + 5152], rax              # 20941 argument io
	lea r15, [r15 + 5152]                        # 20948
	call m_backward                              # 20955
	lea r15, [r15 - 5152]                        # 20960
	# }
	movq xmm15, qword ptr [r15 + 24]             # 20967 r
	movq r14, xmm15                              # 20973
	add r14, 1                                   # 20978
	movq xmm15, qword ptr [r15]                  # 20982 io
	movq r13, xmm15                              # 20987
	movq xmm15, qword ptr [r15 + 8]              # 20992 w
	movq r12, xmm15                              # 20998
	movq xmm15, qword ptr [r15 + 16]             # 21003 A
	movq rbx, xmm15                              # 21009
	cmp r14, 6                                   # 21014
	jb .L20808                                   # 21018
	{load} xor eax, eax                          # 21024
	ret                                          # 21026
	.fill 29, 1, 204

# backward(uint32_t a[restrict 256])
# frame of 96 bytes at r15: arguments and saved values from 0
m_backward:
	# for (uint64_t l = 0; l < 3; l++) {
	{load} xor r14d, r14d                        # 21056
	movq xmm15, qword ptr [r15 + 8]              # 21059 a
	movq r13, xmm15                              # 21065
	lea r12, [rip + m_twiddles]                  # 21070
.L21077:
	#   uint64_t h = (uint64_t)1 << (2 * l);   [l=r14]
	mov eax, 2                                   # 21077
	imul rax, r14                                # 21082
	{load} mov rcx, rax                          # 21086
	mov qword ptr [r15 + 16], rax                # 21089
	mov eax, 1                                   # 21093
	shl rax, cl                                  # 21098
	#   uint64_t top = ((uint64_t)128 >> (2 * l)) - 1;   [l=r14]
	mov edx, 2                                   # 21101
	imul rdx, r14                                # 21106
	{load} mov rcx, rdx                          # 21110
	mov qword ptr [r15 + 16], rdx                # 21113
	mov edx, 128                                 # 21117
	shr rdx, cl                                  # 21122
	sub rdx, 1                                   # 21125
	#   for (uint64_t b = 0, b_end = (uint64_t)64 >> (2 * l); b < b_end; b++) {   [l=r14]
	mov ecx, 2                                   # 21129
	imul rcx, r14                                # 21134
	mov esi, 64                                  # 21138
	shr rsi, cl                                  # 21143
	cmp rsi, 0                                   # 21146
	jbe .L21685                                  # 21150
	mov qword ptr [r15 + 16], rdx                # 21156 top
	mov qword ptr [r15 + 24], r14                # 21160 l
	mov qword ptr [r15 + 32], rsi                # 21164 b_end
	mov qword ptr [r15 + 40], rax                # 21168 h
	{load} xor r12d, r12d                        # 21172
.L21175:
	#     uint32_t z = p_twiddles[top - b];   [b=r12]
	movq xmm15, qword ptr [r15 + 16]             # 21175 top
	movq rdx, xmm15                              # 21181
	{load} sub rdx, r12                          # 21186
	lea rcx, [rip + m_twiddles]                  # 21189
	mov edx, dword ptr [rcx + 4*rdx]             # 21196 twiddles
	#     uint32_t y = p_twiddles[2 * (top - b) + 1];   [top=xmm15 b=r12]
	movq xmm15, qword ptr [r15 + 16]             # 21199 top
	movq rsi, xmm15                              # 21205
	{load} sub rsi, r12                          # 21210
	mov edi, 2                                   # 21213
	imul rdi, rsi                                # 21218
	mov esi, dword ptr [rcx + 4*rdi + 4]         # 21222 twiddles+4
	#     uint32_t x = p_twiddles[2 * (top - b)];   [top=xmm15 b=r12]
	movq xmm15, qword ptr [r15 + 16]             # 21226 top
	movq rdi, xmm15                              # 21232
	{load} sub rdi, r12                          # 21237
	mov r8d, 2                                   # 21240
	imul r8, rdi                                 # 21246
	mov edi, dword ptr [rcx + 4*r8]              # 21250 twiddles
	#     uint64_t s = 4 * h * b;   [h=rax b=r12]
	mov r8d, 4                                   # 21254
	imul r8, rax                                 # 21260
	imul r8, r12                                 # 21264
	#     for (uint64_t j = s, j_end = s + h; j < j_end; j++) {   [s=r8 h=rax]
	lea r9, [r8 + rax]                           # 21268
	{load} cmp r8, r9                            # 21272
	jae .L21650                                  # 21275
	mov qword ptr [r15 + 48], rdx                # 21281 z
	mov qword ptr [r15 + 56], rsi                # 21285 y
	mov qword ptr [r15 + 64], rdi                # 21289 x
	mov qword ptr [r15 + 72], r12                # 21293 b
	mov qword ptr [r15 + 80], r9                 # 21297 j_end
.L21301:
	#       uint32_t r = a[j];   [a=r13 j=r8]
	mov edx, dword ptr [r13 + 4*r8]              # 21301 a
	#       uint32_t t = a[j + h];   [j=r8 h=rax a=r13]
	lea rcx, [r8 + rax]                          # 21306
	mov ecx, dword ptr [r13 + 4*rcx]             # 21310 a
	#       uint32_t u = a[j + 2 * h];   [h=rax j=r8 a=r13]
	mov esi, 2                                   # 21315
	imul rsi, rax                                # 21320
	{load} add rsi, r8                           # 21324
	mov esi, dword ptr [r13 + 4*rsi]             # 21327 a
	#       uint32_t v = a[j + 3 * h];   [h=rax j=r8 a=r13]
	mov edi, 3                                   # 21332
	imul rdi, rax                                # 21337
	{load} add rdi, r8                           # 21341
	mov edi, dword ptr [r13 + 4*rdi]             # 21344 a
	#       uint32_t e = t + 0x3ff00080 - r;   [t=rcx r=rdx]
	{load} mov r9, rcx                           # 21349
	add r9d, 1072693376                          # 21352
	{load} sub r9d, edx                          # 21359
	#       e = p_mont((uint64_t)y * e);   [e=r9]
	movq xmm15, qword ptr [r15 + 56]             # 21362 y
	movq r10, xmm15                              # 21368
	imul r10, r9                                 # 21373
	#         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=r10]
	{load} mov r9d, r10d                         # 21377
	imul r9d, r9d, 4236238847                    # 21380
	#         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=r9 p=r10]
	imul r9, r9, 8380417                         # 21387
	{load} add r10, r9                           # 21394
	shr r10, 32                                  # 21397
	#       uint32_t f = v + 0x3ff00080 - u;   [v=rdi u=rsi]
	{load} mov r9, rdi                           # 21401
	add r9d, 1072693376                          # 21404
	{load} sub r9d, esi                          # 21411
	#       f = p_mont((uint64_t)x * f);   [f=r9]
	movq xmm15, qword ptr [r15 + 64]             # 21414 x
	movq r11, xmm15                              # 21420
	imul r11, r9                                 # 21425
	#         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=r11]
	{load} mov r9d, r11d                         # 21429
	imul r9d, r9d, 4236238847                    # 21432
	#         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=r9 p=r11]
	imul r9, r9, 8380417                         # 21439
	{load} add r11, r9                           # 21446
	shr r11, 32                                  # 21449
	#       a[j] = r + t + u + v;   [r=rdx t=rcx u=rsi v=rdi a=r13 j=r8]
	{load} mov r9, rdx                           # 21453
	{load} add r9d, ecx                          # 21456
	{load} add r9d, esi                          # 21459
	{load} add r9d, edi                          # 21462
	mov dword ptr [r13 + 4*r8], r9d              # 21465 a
	#       a[j + h] = e + f;   [j=r8 h=rax e=r10 f=r11 a=r13]
	lea r9, [r8 + rax]                           # 21470
	{load} mov rbx, r10                          # 21474
	{load} add ebx, r11d                         # 21477
	mov dword ptr [r13 + 4*r9], ebx              # 21480 a
	#       u = u + v + 0x7fe00100 - r - t;   [u=rsi v=rdi r=rdx t=rcx]
	{load} add esi, edi                          # 21485
	add esi, 2145386752                          # 21487
	{load} sub esi, edx                          # 21493
	{load} sub esi, ecx                          # 21495
	#       uint32_t mont_r = p_mont((uint64_t)z * u);   [u=rsi]
	movq xmm15, qword ptr [r15 + 48]             # 21497 z
	movq rdx, xmm15                              # 21503
	imul rdx, rsi                                # 21508
	#         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rdx]
	{load} mov ecx, edx                          # 21512
	imul ecx, ecx, 4236238847                    # 21514
	#         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rcx p=rdx]
	imul rcx, rcx, 8380417                       # 21520
	{load} add rdx, rcx                          # 21527
	shr rdx, 32                                  # 21530
	#       a[j + 2 * h] = mont_r;   [h=rax j=r8 a=r13 mont_r=rdx]
	mov ecx, 2                                   # 21534
	imul rcx, rax                                # 21539
	{load} add rcx, r8                           # 21543
	mov dword ptr [r13 + 4*rcx], edx             # 21546 a
	#       f = f + 16760834 - e;   [f=r11 e=r10]
	add r11d, 16760834                           # 21551
	{load} sub r11d, r10d                        # 21558
	#       uint32_t mont_r_2 = p_mont((uint64_t)z * f);   [z=xmm15 f=r11]
	movq xmm15, qword ptr [r15 + 48]             # 21561 z
	movq rdx, xmm15                              # 21567
	imul rdx, r11                                # 21572
	#         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rdx]
	{load} mov ecx, edx                          # 21576
	imul ecx, ecx, 4236238847                    # 21578
	#         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rcx p=rdx]
	imul rcx, rcx, 8380417                       # 21584
	{load} add rdx, rcx                          # 21591
	shr rdx, 32                                  # 21594
	#       a[j + 3 * h] = mont_r_2;   [h=rax j=r8 a=r13 mont_r_2=rdx]
	mov ecx, 3                                   # 21598
	imul rcx, rax                                # 21603
	{load} add rcx, r8                           # 21607
	mov dword ptr [r13 + 4*rcx], edx             # 21610 a
	#     }   [j=r8]
	add r8, 1                                    # 21615
	movq xmm15, qword ptr [r15 + 80]             # 21619 j_end
	movq rdx, xmm15                              # 21625
	{load} cmp r8, rdx                           # 21630
	jb .L21301                                   # 21633
	movq xmm15, qword ptr [r15 + 72]             # 21639 b
	movq r12, xmm15                              # 21645
.L21650:
	#   }   [b=r12]
	add r12, 1                                   # 21650
	movq xmm15, qword ptr [r15 + 32]             # 21654 b_end
	movq rdx, xmm15                              # 21660
	{load} cmp r12, rdx                          # 21665
	jb .L21175                                   # 21668
	movq xmm15, qword ptr [r15 + 24]             # 21674 l
	movq r14, xmm15                              # 21680
.L21685:
	# }   [l=r14]
	add r14, 1                                   # 21685
	lea r12, [rip + m_twiddles]                  # 21689
	cmp r14, 3                                   # 21696
	jb .L21077                                   # 21700
	# for (uint64_t j = 0; j < 64; j++) {
	{load} xor r14d, r14d                        # 21706
.L21709:
	#   uint32_t r_2 = a[j];   [a=r13 j=r14]
	mov eax, dword ptr [r13 + 4*r14]             # 21709 a
	#   uint32_t t_2 = a[j + 64];   [a=r13 j=r14]
	mov edx, dword ptr [r13 + 4*r14 + 256]       # 21714 a+256
	#   uint32_t u_2 = a[j + 128];   [a=r13 j=r14]
	mov ecx, dword ptr [r13 + 4*r14 + 512]       # 21722 a+512
	#   uint32_t v_2 = a[j + 192];   [a=r13 j=r14]
	mov esi, dword ptr [r13 + 4*r14 + 768]       # 21730 a+768
	#   uint32_t e_2 = t_2 + 0x3ff00080 - r_2;   [t_2=rdx r_2=rax]
	{load} mov rdi, rdx                          # 21738
	add edi, 1072693376                          # 21741
	{load} sub edi, eax                          # 21747
	#   e_2 = p_mont((uint64_t)5356017 * e_2);   [e_2=rdi]
	mov r8d, 5356017                             # 21749
	imul r8, rdi                                 # 21755
	#     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=r8]
	{load} mov edi, r8d                          # 21759
	imul edi, edi, 4236238847                    # 21762
	#     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rdi p=r8]
	imul rdi, rdi, 8380417                       # 21768
	{load} add r8, rdi                           # 21775
	shr r8, 32                                   # 21778
	#   uint32_t f_2 = v_2 + 0x3ff00080 - u_2;   [v_2=rsi u_2=rcx]
	{load} mov rdi, rsi                          # 21782
	add edi, 1072693376                          # 21785
	{load} sub edi, ecx                          # 21791
	#   f_2 = p_mont((uint64_t)1225192 * f_2);   [f_2=rdi]
	mov r9d, 1225192                             # 21793
	imul r9, rdi                                 # 21799
	#     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=r9]
	{load} mov edi, r9d                          # 21803
	imul edi, edi, 4236238847                    # 21806
	#     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rdi p=r9]
	imul rdi, rdi, 8380417                       # 21812
	{load} add r9, rdi                           # 21819
	shr r9, 32                                   # 21822
	#   uint32_t g = r_2 + t_2 + u_2 + v_2;   [r_2=rax t_2=rdx u_2=rcx v_2=rsi]
	{load} mov rdi, rax                          # 21826
	{load} add edi, edx                          # 21829
	{load} add edi, ecx                          # 21831
	{load} add edi, esi                          # 21833
	#   uint32_t mont_r_3 = p_mont((uint64_t)41978 * g);   [g=rdi]
	mov r10d, 41978                              # 21835
	imul r10, rdi                                # 21841
	#     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=r10]
	{load} mov edi, r10d                         # 21845
	imul edi, edi, 4236238847                    # 21848
	#     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rdi p=r10]
	imul rdi, rdi, 8380417                       # 21854
	{load} add r10, rdi                          # 21861
	shr r10, 32                                  # 21864
	#   a[j] = mont_r_3;   [a=r13 j=r14 mont_r_3=r10]
	mov dword ptr [r13 + 4*r14], r10d            # 21868 a
	#   a[j + 64] = e_2 + f_2;   [e_2=r8 f_2=r9 a=r13 j=r14]
	{load} mov rdi, r8                           # 21873
	{load} add edi, r9d                          # 21876
	mov dword ptr [r13 + 4*r14 + 256], edi       # 21879 a+256
	#   u_2 = u_2 + v_2 + 0x7fe00100 - r_2 - t_2;   [u_2=rcx v_2=rsi r_2=rax t_2=rdx]
	{load} add ecx, esi                          # 21887
	add ecx, 2145386752                          # 21889
	{load} sub ecx, eax                          # 21895
	{load} sub ecx, edx                          # 21897
	#   uint32_t mont_r_4 = p_mont((uint64_t)4404704 * u_2);   [u_2=rcx]
	mov eax, 4404704                             # 21899
	imul rax, rcx                                # 21904
	#     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rax]
	{load} mov edx, eax                          # 21908
	imul edx, edx, 4236238847                    # 21910
	#     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rdx p=rax]
	imul rdx, rdx, 8380417                       # 21916
	{load} add rax, rdx                          # 21923
	shr rax, 32                                  # 21926
	#   a[j + 128] = mont_r_4;   [a=r13 j=r14 mont_r_4=rax]
	mov dword ptr [r13 + 4*r14 + 512], eax       # 21930 a+512
	#   f_2 = f_2 + 16760834 - e_2;   [f_2=r9 e_2=r8]
	add r9d, 16760834                            # 21938
	{load} sub r9d, r8d                          # 21945
	#   uint32_t mont_r_5 = p_mont((uint64_t)25847 * f_2);   [f_2=r9]
	mov eax, 25847                               # 21948
	imul rax, r9                                 # 21953
	#     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rax]
	{load} mov edx, eax                          # 21957
	imul edx, edx, 4236238847                    # 21959
	#     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rdx p=rax]
	imul rdx, rdx, 8380417                       # 21965
	{load} add rax, rdx                          # 21972
	shr rax, 32                                  # 21975
	#   a[j + 192] = mont_r_5;   [a=r13 j=r14 mont_r_5=rax]
	mov dword ptr [r13 + 4*r14 + 768], eax       # 21979 a+768
	# }   [j=r14]
	add r14, 1                                   # 21987
	cmp r14, 64                                  # 21991
	jb .L21709                                   # 21995
	# p_fold(a, 256);   [a=r13]
	mov qword ptr [r15 + 104], r13               # 22001 argument a
	movq xmm15, qword ptr [r15]                  # 22005 io
	movq rax, xmm15                              # 22010
	mov qword ptr [r15 + 96], rax                # 22015 argument io
	mov edx, 256                                 # 22019
	mov qword ptr [r15 + 112], rdx               # 22024 argument a_len
	lea r15, [r15 + 96]                          # 22028
	call m_fold                                  # 22032
	lea r15, [r15 - 96]                          # 22037
	# p_lower(a, 256);
	movq xmm15, qword ptr [r15]                  # 22041 io
	movq rax, xmm15                              # 22046
	mov qword ptr [r15 + 96], rax                # 22051 argument io
	movq xmm15, qword ptr [r15 + 8]              # 22055 a
	movq rax, xmm15                              # 22061
	mov qword ptr [r15 + 104], rax               # 22066 argument a
	mov eax, 256                                 # 22070
	mov qword ptr [r15 + 112], rax               # 22075 argument a_len
	lea r15, [r15 + 96]                          # 22079
	call m_lower                                 # 22083
	lea r15, [r15 - 96]                          # 22088
	{load} xor eax, eax                          # 22092
	ret                                          # 22094
	.fill 17, 1, 204

# fold(uint32_t *restrict a, uint64_t a_len)
# frame of 32 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_fold:
	# for (uint64_t i = 0; i < a_len; i++) {
	#   a[i] = (a[i] & 0x7fffff) + ((a[i] >> 23) << 13) - (a[i] >> 23);
	# }
	mov eax, 8388607                             # 22112
	movq xmm0, rax                               # 22117
	pshufd xmm0, xmm0, 0                         # 22122
	movq xmm15, qword ptr [r15 + 16]             # 22127 a_len
	movq rdx, xmm15                              # 22133
	and rdx, 3                                   # 22138
	movq xmm15, qword ptr [r15 + 16]             # 22142 a_len
	movq rcx, xmm15                              # 22148
	{load} sub rcx, rdx                          # 22153
	cmp rcx, 0                                   # 22156
	jbe .L22240                                  # 22160
	{load} xor r14d, r14d                        # 22162
	movq xmm15, qword ptr [r15 + 8]              # 22165 a
	movq r13, xmm15                              # 22171
.L22176:
	movdqu xmm1, xmmword ptr [r13 + 4*r14]       # 22176 a
	pand xmm1, xmm0                              # 22183
	movdqu xmm2, xmmword ptr [r13 + 4*r14]       # 22187 a
	psrld xmm2, 23                               # 22194
	pslld xmm2, 13                               # 22199
	paddd xmm1, xmm2                             # 22204
	movdqu xmm2, xmmword ptr [r13 + 4*r14]       # 22208 a
	psrld xmm2, 23                               # 22215
	psubd xmm1, xmm2                             # 22220
	movdqu xmmword ptr [r13 + 4*r14], xmm1       # 22224 a
	add r14, 4                                   # 22231
	{load} cmp r14, rcx                          # 22235
	jb .L22176                                   # 22238
.L22240:
	movq xmm15, qword ptr [r15 + 16]             # 22240 a_len
	movq rax, xmm15                              # 22246
	{load} cmp rcx, rax                          # 22251
	jae .L22311                                  # 22254
	movq xmm15, qword ptr [r15 + 8]              # 22256 a
	movq r14, xmm15                              # 22262
.L22267:
	mov edx, dword ptr [r14 + 4*rcx]             # 22267 a
	and edx, 8388607                             # 22271
	mov esi, dword ptr [r14 + 4*rcx]             # 22277 a
	shr esi, 23                                  # 22281
	shl esi, 13                                  # 22284
	{load} add edx, esi                          # 22287
	mov esi, dword ptr [r14 + 4*rcx]             # 22289 a
	shr esi, 23                                  # 22293
	{load} sub edx, esi                          # 22296
	mov dword ptr [r14 + 4*rcx], edx             # 22298 a
	add rcx, 1                                   # 22302
	{load} cmp rcx, rax                          # 22306
	jb .L22267                                   # 22309
.L22311:
	{load} xor eax, eax                          # 22311
	ret                                          # 22313
	.fill 22, 1, 204

# frow(uint32_t w[restrict 256], const uint32_t A[1280], const uint32_t y[1280])
# frame of 32 bytes at r15: arguments and saved values from 0
m_frow:
	# for (uint64_t j = 0; j < 256; j++) {
	{load} xor r14d, r14d                        # 22336
	movq xmm15, qword ptr [r15 + 8]              # 22339 w
	movq r13, xmm15                              # 22345
	movq xmm15, qword ptr [r15 + 16]             # 22350 A
	movq r12, xmm15                              # 22356
	movq xmm15, qword ptr [r15 + 24]             # 22361 y
	movq rbx, xmm15                              # 22367
.L22372:
	#   uint32_t mont_r = p_mont((uint64_t)A[j] * y[j] + (uint64_t)A[256 + j] * y[256 + j] + (uint64_t)A[512 + j] * y[512 + j] + (uint64_t)A[768 + j] * y[768 + j] + (uint64_t)A[1024 + j] * y[1024 + j]);   [A=r12 j=r14 y=rbx]
	mov eax, dword ptr [r12 + 4*r14]             # 22372 A
	mov edx, dword ptr [rbx + 4*r14]             # 22376 y
	imul rax, rdx                                # 22380
	mov edx, dword ptr [r12 + 4*r14 + 1024]      # 22384 A+1024
	mov ecx, dword ptr [rbx + 4*r14 + 1024]      # 22392 y+1024
	imul rdx, rcx                                # 22400
	{load} add rax, rdx                          # 22404
	mov edx, dword ptr [r12 + 4*r14 + 2048]      # 22407 A+2048
	mov ecx, dword ptr [rbx + 4*r14 + 2048]      # 22415 y+2048
	imul rdx, rcx                                # 22423
	{load} add rax, rdx                          # 22427
	mov edx, dword ptr [r12 + 4*r14 + 3072]      # 22430 A+3072
	mov ecx, dword ptr [rbx + 4*r14 + 3072]      # 22438 y+3072
	imul rdx, rcx                                # 22446
	{load} add rax, rdx                          # 22450
	mov edx, dword ptr [r12 + 4*r14 + 4096]      # 22453 A+4096
	mov ecx, dword ptr [rbx + 4*r14 + 4096]      # 22461 y+4096
	imul rdx, rcx                                # 22469
	{load} add rax, rdx                          # 22473
	#     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rax]
	{load} mov edx, eax                          # 22476
	imul edx, edx, 4236238847                    # 22478
	#     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rdx p=rax]
	imul rdx, rdx, 8380417                       # 22484
	{load} add rax, rdx                          # 22491
	shr rax, 32                                  # 22494
	#   w[j] = mont_r;   [w=r13 j=r14 mont_r=rax]
	mov dword ptr [r13 + 4*r14], eax             # 22498 w
	# }   [j=r14]
	add r14, 1                                   # 22503
	cmp r14, 256                                 # 22507
	jb .L22372                                   # 22514
	{load} xor eax, eax                          # 22520
	ret                                          # 22522
	.fill 21, 1, 204

# forth(uint32_t a[restrict 256])
# frame of 80 bytes at r15: arguments and saved values from 0
m_forth:
	# for (uint64_t l = 0; l < 4; l++) {
	{load} xor r14d, r14d                        # 22544
	movq xmm15, qword ptr [r15 + 8]              # 22547 a
	movq r13, xmm15                              # 22553
	lea r12, [rip + m_twiddles]                  # 22558
.L22565:
	#   uint64_t h = (uint64_t)64 >> (2 * l);   [l=r14]
	mov eax, 2                                   # 22565
	imul rax, r14                                # 22570
	{load} mov rcx, rax                          # 22574
	mov qword ptr [r15], rax                     # 22577
	mov eax, 64                                  # 22580
	shr rax, cl                                  # 22585
	#   uint64_t nb = (uint64_t)1 << (2 * l);   [l=r14]
	mov edx, 2                                   # 22588
	imul rdx, r14                                # 22593
	{load} mov rcx, rdx                          # 22597
	mov qword ptr [r15], rdx                     # 22600
	mov edx, 1                                   # 22603
	shl rdx, cl                                  # 22608
	#   for (uint64_t b = 0, b_end = nb; b < b_end; b++) {   [nb=rdx]
	cmp rdx, 0                                   # 22611
	jbe .L23103                                  # 22615
	mov qword ptr [r15], rdx                     # 22621 nb
	mov qword ptr [r15 + 16], r14                # 22624 l
	mov qword ptr [r15 + 24], rax                # 22628 h
	{load} xor r12d, r12d                        # 22632
.L22635:
	#     uint32_t z = p_twiddles[nb + b];   [b=r12]
	movq xmm15, qword ptr [r15]                  # 22635 nb
	movq rdx, xmm15                              # 22640
	{load} add rdx, r12                          # 22645
	lea rcx, [rip + m_twiddles]                  # 22648
	mov edx, dword ptr [rcx + 4*rdx]             # 22655 twiddles
	#     uint32_t y = p_twiddles[2 * (nb + b)];   [nb=xmm15 b=r12]
	movq xmm15, qword ptr [r15]                  # 22658 nb
	movq rsi, xmm15                              # 22663
	{load} add rsi, r12                          # 22668
	mov edi, 2                                   # 22671
	imul rdi, rsi                                # 22676
	mov esi, dword ptr [rcx + 4*rdi]             # 22680 twiddles
	#     uint32_t x = p_twiddles[2 * (nb + b) + 1];   [nb=xmm15 b=r12]
	movq xmm15, qword ptr [r15]                  # 22683 nb
	movq rdi, xmm15                              # 22688
	{load} add rdi, r12                          # 22693
	mov r8d, 2                                   # 22696
	imul r8, rdi                                 # 22702
	mov edi, dword ptr [rcx + 4*r8 + 4]          # 22706 twiddles+4
	#     uint64_t s = 4 * h * b;   [h=rax b=r12]
	mov r8d, 4                                   # 22711
	imul r8, rax                                 # 22717
	imul r8, r12                                 # 22721
	#     for (uint64_t j = s, j_end = s + h; j < j_end; j++) {   [s=r8 h=rax]
	lea r9, [r8 + rax]                           # 22725
	{load} cmp r8, r9                            # 22729
	jae .L23069                                  # 22732
	mov qword ptr [r15 + 32], rsi                # 22738 y
	mov qword ptr [r15 + 40], rdi                # 22742 x
	mov qword ptr [r15 + 48], r12                # 22746 b
	mov qword ptr [r15 + 56], rdx                # 22750 z
	mov qword ptr [r15 + 64], r9                 # 22754 j_end
.L22758:
	#       uint32_t r = p_mont((uint64_t)z * a[j + 2 * h]);   [h=rax j=r8 a=r13 z=rdx]
	mov ecx, 2                                   # 22758
	imul rcx, rax                                # 22763
	{load} add rcx, r8                           # 22767
	mov ecx, dword ptr [r13 + 4*rcx]             # 22770 a
	{load} mov rsi, rdx                          # 22775
	imul rsi, rcx                                # 22778
	#         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rsi]
	{load} mov ecx, esi                          # 22782
	imul ecx, ecx, 4236238847                    # 22784
	#         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rcx p=rsi]
	imul rcx, rcx, 8380417                       # 22790
	{load} add rsi, rcx                          # 22797
	shr rsi, 32                                  # 22800
	#       uint32_t t = p_mont((uint64_t)z * a[j + 3 * h]);   [h=rax j=r8 a=r13 z=rdx]
	mov ecx, 3                                   # 22804
	imul rcx, rax                                # 22809
	{load} add rcx, r8                           # 22813
	mov ecx, dword ptr [r13 + 4*rcx]             # 22816 a
	{load} mov rdi, rdx                          # 22821
	imul rdi, rcx                                # 22824
	#         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rdi]
	{load} mov ecx, edi                          # 22828
	imul ecx, ecx, 4236238847                    # 22830
	#         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rcx p=rdi]
	imul rcx, rcx, 8380417                       # 22836
	{load} add rdi, rcx                          # 22843
	shr rdi, 32                                  # 22846
	#       uint32_t u = a[j];   [a=r13 j=r8]
	mov ecx, dword ptr [r13 + 4*r8]              # 22850 a
	#       uint32_t v = a[j + h];   [j=r8 h=rax a=r13]
	lea r10, [r8 + rax]                          # 22855
	mov r10d, dword ptr [r13 + 4*r10]            # 22859 a
	#       uint32_t e = v + t;   [v=r10 t=rdi]
	{load} mov r11, r10                          # 22864
	{load} add r11d, edi                         # 22867
	#       e = p_mont((uint64_t)y * e);   [e=r11]
	mov rbx, qword ptr [r15 + 32]                # 22870 y
	imul rbx, r11                                # 22874
	#         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rbx]
	{load} mov r11d, ebx                         # 22878
	imul r11d, r11d, 4236238847                  # 22881
	#         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=r11 p=rbx]
	imul r11, r11, 8380417                       # 22888
	{load} add rbx, r11                          # 22895
	shr rbx, 32                                  # 22898
	#       uint32_t f = v + 16760834 - t;   [v=r10 t=rdi]
	add r10d, 16760834                           # 22902
	{load} sub r10d, edi                         # 22909
	#       f = p_mont((uint64_t)x * f);   [f=r10]
	mov rdi, qword ptr [r15 + 40]                # 22912 x
	imul rdi, r10                                # 22916
	#         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rdi]
	{load} mov r10d, edi                         # 22920
	imul r10d, r10d, 4236238847                  # 22923
	#         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=r10 p=rdi]
	imul r10, r10, 8380417                       # 22930
	{load} add rdi, r10                          # 22937
	shr rdi, 32                                  # 22940
	#       a[j] = u + r + e;   [u=rcx r=rsi e=rbx a=r13 j=r8]
	{load} mov r10, rcx                          # 22944
	{load} add r10d, esi                         # 22947
	{load} add r10d, ebx                         # 22950
	mov dword ptr [r13 + 4*r8], r10d             # 22953 a
	#       a[j + h] = u + r + 16760834 - e;   [j=r8 h=rax u=rcx r=rsi e=rbx a=r13]
	lea r10, [r8 + rax]                          # 22958
	{load} mov r11, rcx                          # 22962
	{load} add r11d, esi                         # 22965
	add r11d, 16760834                           # 22968
	{load} sub r11d, ebx                         # 22975
	mov dword ptr [r13 + 4*r10], r11d            # 22978 a
	#       a[j + 2 * h] = u + 16760834 - r + f;   [h=rax j=r8 u=rcx r=rsi f=rdi a=r13]
	mov r10d, 2                                  # 22983
	imul r10, rax                                # 22989
	{load} add r10, r8                           # 22993
	{load} mov r11, rcx                          # 22996
	add r11d, 16760834                           # 22999
	{load} sub r11d, esi                         # 23006
	{load} add r11d, edi                         # 23009
	mov dword ptr [r13 + 4*r10], r11d            # 23012 a
	#       a[j + 3 * h] = u + 0x1ff8004 - r - f;   [h=rax j=r8 u=rcx r=rsi f=rdi a=r13]
	mov r10d, 3                                  # 23017
	imul r10, rax                                # 23023
	{load} add r10, r8                           # 23027
	add ecx, 33521668                            # 23030
	{load} sub ecx, esi                          # 23036
	{load} sub ecx, edi                          # 23038
	mov dword ptr [r13 + 4*r10], ecx             # 23040 a
	#     }   [j=r8 j_end=r9]
	add r8, 1                                    # 23045
	{load} cmp r8, r9                            # 23049
	jb .L22758                                   # 23052
	movq xmm15, qword ptr [r15 + 48]             # 23058 b
	movq r12, xmm15                              # 23064
.L23069:
	#   }   [b=r12]
	add r12, 1                                   # 23069
	movq xmm15, qword ptr [r15]                  # 23073 nb
	movq rdx, xmm15                              # 23078
	{load} cmp r12, rdx                          # 23083
	jb .L22635                                   # 23086
	movq xmm15, qword ptr [r15 + 16]             # 23092 l
	movq r14, xmm15                              # 23098
.L23103:
	# }   [l=r14]
	add r14, 1                                   # 23103
	lea r12, [rip + m_twiddles]                  # 23107
	cmp r14, 4                                   # 23114
	jb .L22565                                   # 23118
	{load} xor eax, eax                          # 23124
	ret                                          # 23126
	.fill 25, 1, 204

# ffrom(uint32_t x, uint32_t *restrict a, uint64_t a_len)
# frame of 32 bytes at r15: arguments and saved values from 0
m_ffrom:
	# p_turn(x, a, a_len);
	movq xmm15, qword ptr [r15]                  # 23152 io
	movq rax, xmm15                              # 23157
	mov qword ptr [r15 + 32], rax                # 23162 argument io
	movq xmm15, qword ptr [r15 + 8]              # 23166 x
	movq rdx, xmm15                              # 23172
	mov qword ptr [r15 + 40], rdx                # 23177 argument x
	movq xmm15, qword ptr [r15 + 16]             # 23181 a
	movq rdx, xmm15                              # 23187
	mov qword ptr [r15 + 48], rdx                # 23192 argument a
	movq xmm15, qword ptr [r15 + 24]             # 23196 a_len
	movq rcx, xmm15                              # 23202
	mov qword ptr [r15 + 56], rcx                # 23207 argument a_len
	lea r15, [r15 + 32]                          # 23211
	call m_turn                                  # 23215
	lea r15, [r15 - 32]                          # 23220
	# p_lower(a, a_len);
	movq xmm15, qword ptr [r15]                  # 23224 io
	movq rax, xmm15                              # 23229
	mov qword ptr [r15 + 32], rax                # 23234 argument io
	movq xmm15, qword ptr [r15 + 16]             # 23238 a
	movq rax, xmm15                              # 23244
	mov qword ptr [r15 + 40], rax                # 23249 argument a
	movq xmm15, qword ptr [r15 + 24]             # 23253 a_len
	movq rax, xmm15                              # 23259
	mov qword ptr [r15 + 48], rax                # 23264 argument a_len
	lea r15, [r15 + 32]                          # 23268
	call m_lower                                 # 23272
	lea r15, [r15 - 32]                          # 23277
	{load} xor eax, eax                          # 23281
	ret                                          # 23283
	.fill 28, 1, 204

# lower(uint32_t *restrict a, uint64_t a_len)
# frame of 32 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_lower:
	# for (uint64_t i = 0; i < a_len; i++) {
	#   a[i] = a[i] - 8380417 + (8380417 & (0 - ((a[i] - 8380417) >> 30)));
	# }
	mov eax, 8380417                             # 23312
	movq xmm0, rax                               # 23317
	pshufd xmm0, xmm0, 0                         # 23322
	movq xmm15, qword ptr [r15 + 16]             # 23327 a_len
	movq rdx, xmm15                              # 23333
	and rdx, 3                                   # 23338
	movq xmm15, qword ptr [r15 + 16]             # 23342 a_len
	movq rcx, xmm15                              # 23348
	{load} sub rcx, rdx                          # 23353
	cmp rcx, 0                                   # 23356
	jbe .L23435                                  # 23360
	{load} xor r14d, r14d                        # 23362
	movq xmm15, qword ptr [r15 + 8]              # 23365 a
	movq r13, xmm15                              # 23371
.L23376:
	movdqu xmm1, xmmword ptr [r13 + 4*r14]       # 23376 a
	psubd xmm1, xmm0                             # 23383
	movdqu xmm2, xmmword ptr [r13 + 4*r14]       # 23387 a
	psubd xmm2, xmm0                             # 23394
	psrld xmm2, 30                               # 23398
	pxor xmm3, xmm3                              # 23403
	psubd xmm3, xmm2                             # 23407
	pand xmm3, xmm0                              # 23411
	paddd xmm1, xmm3                             # 23415
	movdqu xmmword ptr [r13 + 4*r14], xmm1       # 23419 a
	add r14, 4                                   # 23426
	{load} cmp r14, rcx                          # 23430
	jb .L23376                                   # 23433
.L23435:
	movq xmm15, qword ptr [r15 + 16]             # 23435 a_len
	movq rax, xmm15                              # 23441
	{load} cmp rcx, rax                          # 23446
	jae .L23510                                  # 23449
	movq xmm15, qword ptr [r15 + 8]              # 23451 a
	movq r14, xmm15                              # 23457
.L23462:
	mov edx, dword ptr [r14 + 4*rcx]             # 23462 a
	sub edx, 8380417                             # 23466
	mov esi, dword ptr [r14 + 4*rcx]             # 23472 a
	sub esi, 8380417                             # 23476
	shr esi, 30                                  # 23482
	{load} xor edi, edi                          # 23485
	{load} sub edi, esi                          # 23487
	and edi, 8380417                             # 23489
	{load} add edx, edi                          # 23495
	mov dword ptr [r14 + 4*rcx], edx             # 23497 a
	add rcx, 1                                   # 23501
	{load} cmp rcx, rax                          # 23505
	jb .L23462                                   # 23508
.L23510:
	{load} xor eax, eax                          # 23510
	ret                                          # 23512
	.fill 23, 1, 204

# turn(uint32_t x, uint32_t *restrict a, uint64_t a_len)
# frame of 32 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_turn:
	# for (uint64_t i = 0; i < a_len; i++) {
	#   a[i] = x + 8380417 - a[i];
	# }
	movq xmm0, qword ptr [r15 + 8]               # 23536 x
	pshufd xmm0, xmm0, 0                         # 23542
	mov eax, 8380417                             # 23547
	movq xmm1, rax                               # 23552
	pshufd xmm1, xmm1, 0                         # 23557
	movq xmm15, qword ptr [r15 + 24]             # 23562 a_len
	movq rdx, xmm15                              # 23568
	and rdx, 3                                   # 23573
	movq xmm15, qword ptr [r15 + 24]             # 23577 a_len
	movq rcx, xmm15                              # 23583
	{load} sub rcx, rdx                          # 23588
	cmp rcx, 0                                   # 23591
	jbe .L23646                                  # 23595
	{load} xor r14d, r14d                        # 23597
	movq xmm15, qword ptr [r15 + 16]             # 23600 a
	movq r13, xmm15                              # 23606
.L23611:
	movdqa xmm2, xmm0                            # 23611
	paddd xmm2, xmm1                             # 23615
	movdqu xmm3, xmmword ptr [r13 + 4*r14]       # 23619 a
	psubd xmm2, xmm3                             # 23626
	movdqu xmmword ptr [r13 + 4*r14], xmm2       # 23630 a
	add r14, 4                                   # 23637
	{load} cmp r14, rcx                          # 23641
	jb .L23611                                   # 23644
.L23646:
	movq xmm15, qword ptr [r15 + 24]             # 23646 a_len
	movq rax, xmm15                              # 23652
	{load} cmp rcx, rax                          # 23657
	jae .L23714                                  # 23660
	movq xmm15, qword ptr [r15 + 8]              # 23662 x
	movq r14, xmm15                              # 23668
	movq xmm15, qword ptr [r15 + 16]             # 23673 a
	movq r13, xmm15                              # 23679
.L23684:
	{load} mov rdx, r14                          # 23684
	add edx, 8380417                             # 23687
	mov esi, dword ptr [r13 + 4*rcx]             # 23693 a
	{load} sub edx, esi                          # 23698
	mov dword ptr [r13 + 4*rcx], edx             # 23700 a
	add rcx, 1                                   # 23705
	{load} cmp rcx, rax                          # 23709
	jb .L23684                                   # 23712
.L23714:
	{load} xor eax, eax                          # 23714
	ret                                          # 23716
	.fill 27, 1, 204

# pack(uint64_t c, uint8_t *restrict o, uint64_t o_len, const uint32_t *a, uint64_t a_len)
# frame of 48 bytes at r15: arguments and saved values from 0
m_pack:
	# uint64_t acc = 0;
	# for (uint64_t i = 0; i < a_len; i++) {
	movq xmm15, qword ptr [r15 + 40]             # 23744 a_len
	movq rax, xmm15                              # 23750
	cmp rax, 0                                   # 23755
	jbe .L23879                                  # 23759
	{load} xor r14d, r14d                        # 23761
	{load} xor r13d, r13d                        # 23764
	movq xmm15, qword ptr [r15 + 8]              # 23767 c
	movq r12, xmm15                              # 23773
	movq xmm15, qword ptr [r15 + 16]             # 23778 o
	movq rbx, xmm15                              # 23784
	movq xmm15, qword ptr [r15 + 32]             # 23789 a
	movq r11, xmm15                              # 23795
.L23800:
	#   acc += (uint64_t)a[i] << ((i * c) & 7);   [a=r11 i=r13 c=r12 acc=r14]
	mov edx, dword ptr [r11 + 4*r13]             # 23800 a
	{load} mov rcx, r13                          # 23804
	imul rcx, r12                                # 23807
	and rcx, 7                                   # 23811
	shl rdx, cl                                  # 23815
	{load} add r14, rdx                          # 23818
	#   for (uint64_t p = (i * c) >> 3, p_end = ((i + 1) * c) >> 3; p < p_end; p++) {   [i=r13 c=r12]
	{load} mov rdx, r13                          # 23821
	imul rdx, r12                                # 23824
	shr rdx, 3                                   # 23828
	lea rcx, [r13 + 1]                           # 23832
	imul rcx, r12                                # 23836
	shr rcx, 3                                   # 23840
	{load} cmp rdx, rcx                          # 23844
	jae .L23870                                  # 23847
.L23849:
	#     o[p] = (uint8_t)acc;   [acc=r14 o=rbx p=rdx]
	movzx esi, r14b                              # 23849
	mov byte ptr [rbx + rdx], sil                # 23853 o
	#     acc = acc >> 8;   [acc=r14]
	shr r14, 8                                   # 23857
	#   }   [p=rdx p_end=rcx]
	add rdx, 1                                   # 23861
	{load} cmp rdx, rcx                          # 23865
	jb .L23849                                   # 23868
.L23870:
	# }   [i=r13]
	add r13, 1                                   # 23870
	{load} cmp r13, rax                          # 23874
	jb .L23800                                   # 23877
.L23879:
	{load} xor eax, eax                          # 23879
	ret                                          # 23881
	.fill 22, 1, 204

# bounded(const mldsa_io *io, uint32_t a[256], const uint8_t s[512])
# frame of 2096 bytes at r15: arguments and saved values from 0, p from 32, m from 544, b from 1056
m_bounded:
	pxor xmm0, xmm0                              # 23904
	lea rax, [r15 + 32]                          # 23908 &p
	lea rdx, [r15 + 2096]                        # 23912 &next frame
.L23919:
	movdqu xmmword ptr [rax], xmm0               # 23919 zeros
	lea rax, [rax + 16]                          # 23923
	{load} cmp rax, rdx                          # 23927
	jb .L23919                                   # 23930
	# for (uint64_t t = 0; t < 512; t++) {
	{load} xor r14d, r14d                        # 23932
	movq xmm15, qword ptr [r15 + 16]             # 23935 s
	movq r13, xmm15                              # 23941
.L23946:
	#   p[t] = (uint8_t)(((uint8_t)((s[t] & 15) - 9) >> 7) + (uint8_t)((uint32_t)2 * ((uint8_t)((s[t] >> 4) - 9) >> 7)));   [s=r13 t=r14]
	movzx eax, byte ptr [r13 + r14]              # 23946 s
	and eax, 15                                  # 23952
	sub eax, 9                                   # 23955
	movzx eax, al                                # 23958
	shr eax, 7                                   # 23961
	movzx edx, byte ptr [r13 + r14]              # 23964 s
	shr edx, 4                                   # 23970
	sub edx, 9                                   # 23973
	movzx edx, dl                                # 23976
	shr edx, 7                                   # 23979
	imul edx, edx, 2                             # 23982
	{load} add eax, edx                          # 23985
	mov byte ptr [r15 + r14 + 32], al            # 23987 p
	# }   [t=r14]
	add r14, 1                                   # 23992
	cmp r14, 512                                 # 23996
	jb .L23946                                   # 24003
	# reveal(io, m, p, 512);
	{load} xor r14d, r14d                        # 24005
.L24008:
	movzx eax, byte ptr [r15 + r14 + 32]         # 24008 p
	mov byte ptr [r15 + r14 + 544], al           # 24014 m
	add r14, 1                                   # 24022
	cmp r14, 512                                 # 24026
	jb .L24008                                   # 24033
	movq xmm15, qword ptr [r15]                  # 24035 io
	movq rax, xmm15                              # 24040
	mov qword ptr [r15 + 2096], rax              # 24045 argument io
	lea rdx, [r15 + 544]                         # 24052 &m
	mov qword ptr [r15 + 2104], rdx              # 24059 argument p
	mov ecx, 512                                 # 24066
	mov qword ptr [r15 + 2112], rcx              # 24071 argument len
	mov esi, 1                                   # 24078
	mov qword ptr [r15 + 2120], rsi              # 24083 argument word
	lea r15, [r15 + 2096]                        # 24090
	call m_out1                                  # 24097
	lea r15, [r15 - 2096]                        # 24102
	# uint64_t n = 0;
	# for (uint64_t t = 0; t < 512; t++) {
	{load} xor r14d, r14d                        # 24109
	{load} xor r13d, r13d                        # 24112
	movq xmm15, qword ptr [r15 + 16]             # 24115 s
	movq r12, xmm15                              # 24121
.L24126:
	#   if (n < 256) {   [n=r14]
	cmp r14, 256                                 # 24126
	jae .L24199                                  # 24133
	#     b[n] = s[t] & 15;   [s=r12 t=r13 n=r14]
	movzx eax, byte ptr [r12 + r13]              # 24135 s
	and eax, 15                                  # 24140
	mov dword ptr [r15 + 4*r14 + 1056], eax      # 24143 b
	#     n += m[t] & 1;   [t=r13 n=r14]
	movzx eax, byte ptr [r15 + r13 + 544]        # 24151 m
	and rax, 1                                   # 24160
	{load} add r14, rax                          # 24164
	#     b[n] = s[t] >> 4;   [s=r12 t=r13 n=r14]
	movzx eax, byte ptr [r12 + r13]              # 24167 s
	shr eax, 4                                   # 24172
	mov dword ptr [r15 + 4*r14 + 1056], eax      # 24175 b
	#     n += (uint64_t)m[t] >> 1;   [t=r13 n=r14]
	movzx eax, byte ptr [r15 + r13 + 544]        # 24183 m
	shr rax, offset one                          # 24192
	{load} add r14, rax                          # 24196
.L24199:
	# }   [t=r13]
	add r13, 1                                   # 24199
	cmp r13, 512                                 # 24203
	jb .L24126                                   # 24210
	# p_vcopy(a, 256, b, 256);
	mov qword ptr [r15 + 16], r14                # 24212 n
	movq xmm15, qword ptr [r15]                  # 24216 io
	movq rax, xmm15                              # 24221
	mov qword ptr [r15 + 2096], rax              # 24226 argument io
	movq xmm15, qword ptr [r15 + 8]              # 24233 a
	movq rax, xmm15                              # 24239
	mov qword ptr [r15 + 2104], rax              # 24244 argument a
	mov eax, 256                                 # 24251
	mov qword ptr [r15 + 2112], rax              # 24256 argument a_len
	lea rdx, [r15 + 1056]                        # 24263 &b
	mov qword ptr [r15 + 2120], rdx              # 24270 argument b
	mov qword ptr [r15 + 2128], rax              # 24277 argument b_len
	lea r15, [r15 + 2096]                        # 24284
	call m_vcopy                                 # 24291
	lea r15, [r15 - 2096]                        # 24296
	# return n >> 8;
	movq xmm15, qword ptr [r15 + 16]             # 24303 n
	movq rax, xmm15                              # 24309
	shr rax, 8                                   # 24314
	ret                                          # 24318
	.fill 17, 1, 204

# vcopy(uint32_t *restrict a, uint64_t a_len, const uint32_t *b, uint64_t b_len)
# frame of 48 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_vcopy:
	# for (uint64_t i = 0; i < a_len; i++) {
	#   a[i] = b[i];
	# }
	movq xmm15, qword ptr [r15 + 16]             # 24336 a_len
	movq rax, xmm15                              # 24342
	and rax, 3                                   # 24347
	movq xmm15, qword ptr [r15 + 16]             # 24351 a_len
	movq rdx, xmm15                              # 24357
	{load} sub rdx, rax                          # 24362
	cmp rdx, 0                                   # 24365
	jbe .L24418                                  # 24369
	{load} xor r14d, r14d                        # 24371
	movq xmm15, qword ptr [r15 + 8]              # 24374 a
	movq r13, xmm15                              # 24380
	movq xmm15, qword ptr [r15 + 24]             # 24385 b
	movq r12, xmm15                              # 24391
.L24396:
	movdqu xmm0, xmmword ptr [r12 + 4*r14]       # 24396 b
	movdqu xmmword ptr [r13 + 4*r14], xmm0       # 24402 a
	add r14, 4                                   # 24409
	{load} cmp r14, rdx                          # 24413
	jb .L24396                                   # 24416
.L24418:
	movq xmm15, qword ptr [r15 + 16]             # 24418 a_len
	movq rax, xmm15                              # 24424
	{load} cmp rdx, rax                          # 24429
	jae .L24474                                  # 24432
	movq xmm15, qword ptr [r15 + 8]              # 24434 a
	movq r14, xmm15                              # 24440
	movq xmm15, qword ptr [r15 + 24]             # 24445 b
	movq r13, xmm15                              # 24451
.L24456:
	mov ecx, dword ptr [r13 + 4*rdx]             # 24456 b
	mov dword ptr [r14 + 4*rdx], ecx             # 24461 a
	add rdx, 1                                   # 24465
	{load} cmp rdx, rax                          # 24469
	jb .L24456                                   # 24472
.L24474:
	{load} xor eax, eax                          # 24474
	ret                                          # 24476
	.fill 19, 1, 204

# expand(uint32_t A[restrict 7680], const uint8_t rho[32])
# frame of 1072 bytes at r15: arguments and saved values from 0, s from 48, ix from 1056
m_expand:
	pxor xmm0, xmm0                              # 24496
	lea rax, [r15 + 48]                          # 24500 &s
	lea rdx, [r15 + 1072]                        # 24504 &next frame
.L24511:
	movdqu xmmword ptr [rax], xmm0               # 24511 zeros
	lea rax, [rax + 16]                          # 24515
	{load} cmp rax, rdx                          # 24519
	jb .L24511                                   # 24522
	# uint64_t ok = 1;
	# for (uint64_t r = 0; r < 6; r++) {
	mov eax, 1                                   # 24524
	mov qword ptr [r15 + 24], rax                # 24529 =1
	{load} xor r14d, r14d                        # 24533
	movq xmm15, qword ptr [r15]                  # 24536 io
	movq r13, xmm15                              # 24541
	movq xmm15, qword ptr [r15 + 16]             # 24546 rho
	movq r12, xmm15                              # 24552
.L24557:
	#   for (uint64_t c = 0; c < 5; c++) {
	mov qword ptr [r15 + 32], r14                # 24557 r
	{load} xor ebx, ebx                          # 24561
.L24563:
	#     ix[0] = (uint8_t)c;   [c=rbx]
	mov byte ptr [r15 + 1056], bl                # 24563 ix
	#     ix[1] = (uint8_t)r;   [r=r14]
	mov byte ptr [r15 + 1057], r14b              # 24570 ix+1
	#     p_shake128_2(rho, 32, ix, 2, s, 840);   [rho=r12 io=r13]
	mov qword ptr [r15 + 40], rbx                # 24577 c
	mov qword ptr [r15 + 1072], r13              # 24581 argument io
	mov qword ptr [r15 + 1080], r12              # 24588 argument m0
	mov eax, 32                                  # 24595
	mov qword ptr [r15 + 1088], rax              # 24600 argument m0_len
	lea rdx, [r15 + 1056]                        # 24607 &ix
	mov qword ptr [r15 + 1096], rdx              # 24614 argument m1
	mov ecx, 2                                   # 24621
	mov qword ptr [r15 + 1104], rcx              # 24626 argument m1_len
	lea rsi, [r15 + 48]                          # 24633 &s
	mov qword ptr [r15 + 1112], rsi              # 24637 argument out
	mov edi, 840                                 # 24644
	mov qword ptr [r15 + 1120], rdi              # 24649 argument out_len
	lea r15, [r15 + 1072]                        # 24656
	call m_shake128_2                            # 24663
	lea r15, [r15 - 1072]                        # 24668
	#     uint64_t a = p_uniform(280, A + 256 * (5 * r + c), s);
	mov eax, 5                                   # 24675
	movq xmm15, qword ptr [r15 + 32]             # 24680 r
	movq rdx, xmm15                              # 24686
	imul rax, rdx                                # 24691
	movq xmm15, qword ptr [r15 + 40]             # 24695 c
	movq rcx, xmm15                              # 24701
	{load} add rax, rcx                          # 24706
	mov esi, 256                                 # 24709
	imul rsi, rax                                # 24714
	movq xmm15, qword ptr [r15 + 8]              # 24718 A
	movq rax, xmm15                              # 24724
	lea rsi, [rax + 4*rsi]                       # 24729
	mov qword ptr [r15 + 1088], rsi              # 24733 argument a
	movq xmm15, qword ptr [r15]                  # 24740 io
	movq rsi, xmm15                              # 24745
	mov qword ptr [r15 + 1072], rsi              # 24750 argument io
	mov edi, 280                                 # 24757
	mov qword ptr [r15 + 1080], rdi              # 24762 argument k
	lea r8, [r15 + 48]                           # 24769 &s
	mov qword ptr [r15 + 1096], r8               # 24773 argument s
	lea r15, [r15 + 1072]                        # 24780
	call m_uniform                               # 24787
	lea r15, [r15 - 1072]                        # 24792
	#     if (a == 0) {   [a=rax]
	cmp rax, 0                                   # 24799
	jne .L25049                                  # 24803
	#       p_shake128_2(rho, 32, ix, 2, s, 1008);
	movq xmm15, qword ptr [r15]                  # 24809 io
	movq rax, xmm15                              # 24814
	mov qword ptr [r15 + 1072], rax              # 24819 argument io
	movq xmm15, qword ptr [r15 + 16]             # 24826 rho
	movq rdx, xmm15                              # 24832
	mov qword ptr [r15 + 1080], rdx              # 24837 argument m0
	mov ecx, 32                                  # 24844
	mov qword ptr [r15 + 1088], rcx              # 24849 argument m0_len
	lea rsi, [r15 + 1056]                        # 24856 &ix
	mov qword ptr [r15 + 1096], rsi              # 24863 argument m1
	mov edi, 2                                   # 24870
	mov qword ptr [r15 + 1104], rdi              # 24875 argument m1_len
	lea r8, [r15 + 48]                           # 24882 &s
	mov qword ptr [r15 + 1112], r8               # 24886 argument out
	mov r9d, 1008                                # 24893
	mov qword ptr [r15 + 1120], r9               # 24899 argument out_len
	lea r15, [r15 + 1072]                        # 24906
	call m_shake128_2                            # 24913
	lea r15, [r15 - 1072]                        # 24918
	#       a = p_uniform(336, A + 256 * (5 * r + c), s);
	mov eax, 5                                   # 24925
	movq xmm15, qword ptr [r15 + 32]             # 24930 r
	movq rdx, xmm15                              # 24936
	imul rax, rdx                                # 24941
	movq xmm15, qword ptr [r15 + 40]             # 24945 c
	movq rcx, xmm15                              # 24951
	{load} add rax, rcx                          # 24956
	mov esi, 256                                 # 24959
	imul rsi, rax                                # 24964
	movq xmm15, qword ptr [r15 + 8]              # 24968 A
	movq rax, xmm15                              # 24974
	lea rsi, [rax + 4*rsi]                       # 24979
	mov qword ptr [r15 + 1088], rsi              # 24983 argument a
	movq xmm15, qword ptr [r15]                  # 24990 io
	movq rsi, xmm15                              # 24995
	mov qword ptr [r15 + 1072], rsi              # 25000 argument io
	mov edi, 336                                 # 25007
	mov qword ptr [r15 + 1080], rdi              # 25012 argument k
	lea r8, [r15 + 48]                           # 25019 &s
	mov qword ptr [r15 + 1096], r8               # 25023 argument s
	lea r15, [r15 + 1072]                        # 25030
	call m_uniform                               # 25037
	lea r15, [r15 - 1072]                        # 25042
.L25049:
	#     ok &= a;   [a=rax]
	movq xmm15, qword ptr [r15 + 24]             # 25049 ok
	movq rdx, xmm15                              # 25055
	{load} and rax, rdx                          # 25060
	#   }
	movq xmm15, qword ptr [r15 + 40]             # 25063 c
	movq rbx, xmm15                              # 25069
	add rbx, 1                                   # 25074
	mov qword ptr [r15 + 24], rax                # 25078 ok
	movq xmm15, qword ptr [r15]                  # 25082 io
	movq r13, xmm15                              # 25087
	movq xmm15, qword ptr [r15 + 32]             # 25092 r
	movq r14, xmm15                              # 25098
	movq xmm15, qword ptr [r15 + 16]             # 25103 rho
	movq r12, xmm15                              # 25109
	cmp rbx, 5                                   # 25114
	jb .L24563                                   # 25118
	# }   [r=r14]
	add r14, 1                                   # 25124
	cmp r14, 6                                   # 25128
	jb .L24557                                   # 25132
	# return ok;
	ret                                          # 25138
	.fill 29, 1, 204

# uniform(uint64_t k, uint32_t a[restrict 256], const uint8_t s[1008])
# frame of 32 bytes at r15: arguments and saved values from 0
m_uniform:
	# uint64_t n = 0;
	# for (uint64_t t = 0, t_end = k; t < t_end; t++) {
	{load} xor eax, eax                          # 25168
	movq xmm15, qword ptr [r15 + 8]              # 25170 k
	movq rdx, xmm15                              # 25176
	cmp rdx, 0                                   # 25181
	jbe .L25299                                  # 25185
	{load} xor r14d, r14d                        # 25187
	movq xmm15, qword ptr [r15 + 16]             # 25190 a
	movq r13, xmm15                              # 25196
	movq xmm15, qword ptr [r15 + 24]             # 25201 s
	movq r12, xmm15                              # 25207
.L25212:
	#   uint32_t load24_r = p_load24(s + 3 * t);   [t=r14 s=r12]
	mov ecx, 3                                   # 25212
	imul rcx, r14                                # 25217
	lea rcx, [r12 + rcx]                         # 25221
	#     load24: return s[0] + ((uint32_t)s[1] << 8) + ((uint32_t)s[2] << 16);
	movzx esi, word ptr [rcx]                    # 25225
	movzx ecx, byte ptr [rcx + 2]                # 25228
	shl rcx, 16                                  # 25232
	{load} add rsi, rcx                          # 25236
	#   uint32_t z = load24_r & 0x7fffff;   [load24_r=rsi]
	and esi, 8388607                             # 25239
	#   if (z < 8380417 && n < 256) {   [z=rsi n=rax]
	cmp rsi, 8380417                             # 25245
	setb cl                                      # 25252
	movzx ecx, cl                                # 25255
	{load} cmp rax, 256                          # 25258
	setb dil                                     # 25265
	movzx edi, dil                               # 25269
	{load} and ecx, edi                          # 25273
	cmp rcx, 0                                   # 25275
	je .L25290                                   # 25279
	#     a[n] = z;   [a=r13 n=rax z=rsi]
	mov dword ptr [r13 + 4*rax], esi             # 25281 a
	#     n += 1;   [n=rax]
	add rax, 1                                   # 25286
.L25290:
	# }   [t=r14 t_end=rdx]
	add r14, 1                                   # 25290
	{load} cmp r14, rdx                          # 25294
	jb .L25212                                   # 25297
.L25299:
	# return n >> 8;   [n=rax]
	shr rax, 8                                   # 25299
	ret                                          # 25303
	.fill 24, 1, 204

# shake128_2(const uint8_t *m0, uint64_t m0_len, const uint8_t *m1, uint64_t m1_len, uint8_t *restrict out, uint64_t out_len)
# frame of 272 bytes at r15: arguments and saved values from 0, state from 64
m_shake128_2:
	pxor xmm0, xmm0                              # 25328
	lea rax, [r15 + 64]                          # 25332 &state
	lea rdx, [r15 + 272]                         # 25336 &next frame
.L25343:
	movdqu xmmword ptr [rax], xmm0               # 25343 zeros
	lea rax, [rax + 16]                          # 25347
	{load} cmp rax, rdx                          # 25351
	jb .L25343                                   # 25354
	# uint64_t pos = 0;
	# pos = p_sponge_absorb(pos, 168, state, m0, m0_len);   [pos=0]
	movq xmm15, qword ptr [r15]                  # 25356 io
	movq rax, xmm15                              # 25361
	mov qword ptr [r15 + 272], rax               # 25366 argument io
	{load} xor ecx, ecx                          # 25373
	mov qword ptr [r15 + 280], rcx               # 25375 argument p
	mov esi, 168                                 # 25382
	mov qword ptr [r15 + 288], rsi               # 25387 argument rate
	lea rdi, [r15 + 64]                          # 25394 &state
	mov qword ptr [r15 + 296], rdi               # 25398 argument a
	movq xmm15, qword ptr [r15 + 8]              # 25405 m0
	movq r8, xmm15                               # 25411
	mov qword ptr [r15 + 304], r8                # 25416 argument m
	movq xmm15, qword ptr [r15 + 16]             # 25423 m0_len
	movq r8, xmm15                               # 25429
	mov qword ptr [r15 + 312], r8                # 25434 argument m_len
	lea r15, [r15 + 272]                         # 25441
	call m_sponge_absorb                         # 25448
	lea r15, [r15 - 272]                         # 25453
	# pos = p_sponge_absorb(pos, 168, state, m1, m1_len);   [pos=rax]
	mov qword ptr [r15 + 280], rax               # 25460 argument p
	movq xmm15, qword ptr [r15]                  # 25467 io
	movq rax, xmm15                              # 25472
	mov qword ptr [r15 + 272], rax               # 25477 argument io
	mov edx, 168                                 # 25484
	mov qword ptr [r15 + 288], rdx               # 25489 argument rate
	lea rcx, [r15 + 64]                          # 25496 &state
	mov qword ptr [r15 + 296], rcx               # 25500 argument a
	movq xmm15, qword ptr [r15 + 24]             # 25507 m1
	movq rsi, xmm15                              # 25513
	mov qword ptr [r15 + 304], rsi               # 25518 argument m
	movq xmm15, qword ptr [r15 + 32]             # 25525 m1_len
	movq rsi, xmm15                              # 25531
	mov qword ptr [r15 + 312], rsi               # 25536 argument m_len
	lea r15, [r15 + 272]                         # 25543
	call m_sponge_absorb                         # 25550
	lea r15, [r15 - 272]                         # 25555
	# p_sponge_squeeze(pos, 168, 31, state, out, out_len);   [pos=rax]
	mov qword ptr [r15 + 280], rax               # 25562 argument p
	movq xmm15, qword ptr [r15]                  # 25569 io
	movq rax, xmm15                              # 25574
	mov qword ptr [r15 + 272], rax               # 25579 argument io
	mov eax, 168                                 # 25586
	mov qword ptr [r15 + 288], rax               # 25591 argument rate
	mov edx, 31                                  # 25598
	mov qword ptr [r15 + 296], rdx               # 25603 argument d
	lea rcx, [r15 + 64]                          # 25610 &state
	mov qword ptr [r15 + 304], rcx               # 25614 argument a
	movq xmm15, qword ptr [r15 + 40]             # 25621 out
	movq rsi, xmm15                              # 25627
	mov qword ptr [r15 + 312], rsi               # 25632 argument out
	movq xmm15, qword ptr [r15 + 48]             # 25639 out_len
	movq rsi, xmm15                              # 25645
	mov qword ptr [r15 + 320], rsi               # 25650 argument out_len
	lea r15, [r15 + 272]                         # 25657
	call m_sponge_squeeze                        # 25664
	lea r15, [r15 - 272]                         # 25669
	{load} xor eax, eax                          # 25676
	ret                                          # 25678
	.fill 17, 1, 204

# shake256_2(const uint8_t *m0, uint64_t m0_len, const uint8_t *m1, uint64_t m1_len, uint8_t *restrict out, uint64_t out_len)
# frame of 272 bytes at r15: arguments and saved values from 0, state from 64
m_shake256_2:
	pxor xmm0, xmm0                              # 25696
	lea rax, [r15 + 64]                          # 25700 &state
	lea rdx, [r15 + 272]                         # 25704 &next frame
.L25711:
	movdqu xmmword ptr [rax], xmm0               # 25711 zeros
	lea rax, [rax + 16]                          # 25715
	{load} cmp rax, rdx                          # 25719
	jb .L25711                                   # 25722
	# uint64_t pos = 0;
	# pos = p_sponge_absorb(pos, 136, state, m0, m0_len);   [pos=0]
	movq xmm15, qword ptr [r15]                  # 25724 io
	movq rax, xmm15                              # 25729
	mov qword ptr [r15 + 272], rax               # 25734 argument io
	{load} xor ecx, ecx                          # 25741
	mov qword ptr [r15 + 280], rcx               # 25743 argument p
	mov esi, 136                                 # 25750
	mov qword ptr [r15 + 288], rsi               # 25755 argument rate
	lea rdi, [r15 + 64]                          # 25762 &state
	mov qword ptr [r15 + 296], rdi               # 25766 argument a
	movq xmm15, qword ptr [r15 + 8]              # 25773 m0
	movq r8, xmm15                               # 25779
	mov qword ptr [r15 + 304], r8                # 25784 argument m
	movq xmm15, qword ptr [r15 + 16]             # 25791 m0_len
	movq r8, xmm15                               # 25797
	mov qword ptr [r15 + 312], r8                # 25802 argument m_len
	lea r15, [r15 + 272]                         # 25809
	call m_sponge_absorb                         # 25816
	lea r15, [r15 - 272]                         # 25821
	# pos = p_sponge_absorb(pos, 136, state, m1, m1_len);   [pos=rax]
	mov qword ptr [r15 + 280], rax               # 25828 argument p
	movq xmm15, qword ptr [r15]                  # 25835 io
	movq rax, xmm15                              # 25840
	mov qword ptr [r15 + 272], rax               # 25845 argument io
	mov edx, 136                                 # 25852
	mov qword ptr [r15 + 288], rdx               # 25857 argument rate
	lea rcx, [r15 + 64]                          # 25864 &state
	mov qword ptr [r15 + 296], rcx               # 25868 argument a
	movq xmm15, qword ptr [r15 + 24]             # 25875 m1
	movq rsi, xmm15                              # 25881
	mov qword ptr [r15 + 304], rsi               # 25886 argument m
	movq xmm15, qword ptr [r15 + 32]             # 25893 m1_len
	movq rsi, xmm15                              # 25899
	mov qword ptr [r15 + 312], rsi               # 25904 argument m_len
	lea r15, [r15 + 272]                         # 25911
	call m_sponge_absorb                         # 25918
	lea r15, [r15 - 272]                         # 25923
	# p_sponge_squeeze(pos, 136, 31, state, out, out_len);   [pos=rax]
	mov qword ptr [r15 + 280], rax               # 25930 argument p
	movq xmm15, qword ptr [r15]                  # 25937 io
	movq rax, xmm15                              # 25942
	mov qword ptr [r15 + 272], rax               # 25947 argument io
	mov eax, 136                                 # 25954
	mov qword ptr [r15 + 288], rax               # 25959 argument rate
	mov edx, 31                                  # 25966
	mov qword ptr [r15 + 296], rdx               # 25971 argument d
	lea rcx, [r15 + 64]                          # 25978 &state
	mov qword ptr [r15 + 304], rcx               # 25982 argument a
	movq xmm15, qword ptr [r15 + 40]             # 25989 out
	movq rsi, xmm15                              # 25995
	mov qword ptr [r15 + 312], rsi               # 26000 argument out
	movq xmm15, qword ptr [r15 + 48]             # 26007 out_len
	movq rsi, xmm15                              # 26013
	mov qword ptr [r15 + 320], rsi               # 26018 argument out_len
	lea r15, [r15 + 272]                         # 26025
	call m_sponge_squeeze                        # 26032
	lea r15, [r15 - 272]                         # 26037
	{load} xor eax, eax                          # 26044
	ret                                          # 26046
	.fill 17, 1, 204

# shake256_1(const uint8_t *m0, uint64_t m0_len, uint8_t *restrict out, uint64_t out_len)
# frame of 256 bytes at r15: arguments and saved values from 0, state from 48
m_shake256_1:
	pxor xmm0, xmm0                              # 26064
	lea rax, [r15 + 48]                          # 26068 &state
	lea rdx, [r15 + 256]                         # 26072 &next frame
.L26079:
	movdqu xmmword ptr [rax], xmm0               # 26079 zeros
	lea rax, [rax + 16]                          # 26083
	{load} cmp rax, rdx                          # 26087
	jb .L26079                                   # 26090
	# uint64_t pos = 0;
	# pos = p_sponge_absorb(pos, 136, state, m0, m0_len);   [pos=0]
	movq xmm15, qword ptr [r15]                  # 26092 io
	movq rax, xmm15                              # 26097
	mov qword ptr [r15 + 256], rax               # 26102 argument io
	{load} xor ecx, ecx                          # 26109
	mov qword ptr [r15 + 264], rcx               # 26111 argument p
	mov esi, 136                                 # 26118
	mov qword ptr [r15 + 272], rsi               # 26123 argument rate
	lea rdi, [r15 + 48]                          # 26130 &state
	mov qword ptr [r15 + 280], rdi               # 26134 argument a
	movq xmm15, qword ptr [r15 + 8]              # 26141 m0
	movq r8, xmm15                               # 26147
	mov qword ptr [r15 + 288], r8                # 26152 argument m
	movq xmm15, qword ptr [r15 + 16]             # 26159 m0_len
	movq r8, xmm15                               # 26165
	mov qword ptr [r15 + 296], r8                # 26170 argument m_len
	lea r15, [r15 + 256]                         # 26177
	call m_sponge_absorb                         # 26184
	lea r15, [r15 - 256]                         # 26189
	# p_sponge_squeeze(pos, 136, 31, state, out, out_len);   [pos=rax]
	mov qword ptr [r15 + 264], rax               # 26196 argument p
	movq xmm15, qword ptr [r15]                  # 26203 io
	movq rax, xmm15                              # 26208
	mov qword ptr [r15 + 256], rax               # 26213 argument io
	mov eax, 136                                 # 26220
	mov qword ptr [r15 + 272], rax               # 26225 argument rate
	mov edx, 31                                  # 26232
	mov qword ptr [r15 + 280], rdx               # 26237 argument d
	lea rcx, [r15 + 48]                          # 26244 &state
	mov qword ptr [r15 + 288], rcx               # 26248 argument a
	movq xmm15, qword ptr [r15 + 24]             # 26255 out
	movq rsi, xmm15                              # 26261
	mov qword ptr [r15 + 296], rsi               # 26266 argument out
	movq xmm15, qword ptr [r15 + 32]             # 26273 out_len
	movq rsi, xmm15                              # 26279
	mov qword ptr [r15 + 304], rsi               # 26284 argument out_len
	lea r15, [r15 + 256]                         # 26291
	call m_sponge_squeeze                        # 26298
	lea r15, [r15 - 256]                         # 26303
	{load} xor eax, eax                          # 26310
	ret                                          # 26312
	.fill 23, 1, 204

# shake256_3(const uint8_t *m0, uint64_t m0_len, const uint8_t *m1, uint64_t m1_len, const uint8_t *m2, uint64_t m2_len, uint8_t *restrict out, uint64_t out_len)
# frame of 288 bytes at r15: arguments and saved values from 0, state from 80
m_shake256_3:
	pxor xmm0, xmm0                              # 26336
	lea rax, [r15 + 80]                          # 26340 &state
	lea rdx, [r15 + 288]                         # 26344 &next frame
.L26351:
	movdqu xmmword ptr [rax], xmm0               # 26351 zeros
	lea rax, [rax + 16]                          # 26355
	{load} cmp rax, rdx                          # 26359
	jb .L26351                                   # 26362
	# uint64_t pos = 0;
	# pos = p_sponge_absorb(pos, 136, state, m0, m0_len);   [pos=0]
	movq xmm15, qword ptr [r15]                  # 26364 io
	movq rax, xmm15                              # 26369
	mov qword ptr [r15 + 288], rax               # 26374 argument io
	{load} xor ecx, ecx                          # 26381
	mov qword ptr [r15 + 296], rcx               # 26383 argument p
	mov esi, 136                                 # 26390
	mov qword ptr [r15 + 304], rsi               # 26395 argument rate
	lea rdi, [r15 + 80]                          # 26402 &state
	mov qword ptr [r15 + 312], rdi               # 26406 argument a
	movq xmm15, qword ptr [r15 + 8]              # 26413 m0
	movq r8, xmm15                               # 26419
	mov qword ptr [r15 + 320], r8                # 26424 argument m
	movq xmm15, qword ptr [r15 + 16]             # 26431 m0_len
	movq r8, xmm15                               # 26437
	mov qword ptr [r15 + 328], r8                # 26442 argument m_len
	lea r15, [r15 + 288]                         # 26449
	call m_sponge_absorb                         # 26456
	lea r15, [r15 - 288]                         # 26461
	# pos = p_sponge_absorb(pos, 136, state, m1, m1_len);   [pos=rax]
	mov qword ptr [r15 + 296], rax               # 26468 argument p
	movq xmm15, qword ptr [r15]                  # 26475 io
	movq rax, xmm15                              # 26480
	mov qword ptr [r15 + 288], rax               # 26485 argument io
	mov edx, 136                                 # 26492
	mov qword ptr [r15 + 304], rdx               # 26497 argument rate
	lea rcx, [r15 + 80]                          # 26504 &state
	mov qword ptr [r15 + 312], rcx               # 26508 argument a
	movq xmm15, qword ptr [r15 + 24]             # 26515 m1
	movq rsi, xmm15                              # 26521
	mov qword ptr [r15 + 320], rsi               # 26526 argument m
	movq xmm15, qword ptr [r15 + 32]             # 26533 m1_len
	movq rsi, xmm15                              # 26539
	mov qword ptr [r15 + 328], rsi               # 26544 argument m_len
	lea r15, [r15 + 288]                         # 26551
	call m_sponge_absorb                         # 26558
	lea r15, [r15 - 288]                         # 26563
	# pos = p_sponge_absorb(pos, 136, state, m2, m2_len);   [pos=rax]
	mov qword ptr [r15 + 296], rax               # 26570 argument p
	movq xmm15, qword ptr [r15]                  # 26577 io
	movq rax, xmm15                              # 26582
	mov qword ptr [r15 + 288], rax               # 26587 argument io
	mov edx, 136                                 # 26594
	mov qword ptr [r15 + 304], rdx               # 26599 argument rate
	lea rcx, [r15 + 80]                          # 26606 &state
	mov qword ptr [r15 + 312], rcx               # 26610 argument a
	movq xmm15, qword ptr [r15 + 40]             # 26617 m2
	movq rsi, xmm15                              # 26623
	mov qword ptr [r15 + 320], rsi               # 26628 argument m
	movq xmm15, qword ptr [r15 + 48]             # 26635 m2_len
	movq rsi, xmm15                              # 26641
	mov qword ptr [r15 + 328], rsi               # 26646 argument m_len
	lea r15, [r15 + 288]                         # 26653
	call m_sponge_absorb                         # 26660
	lea r15, [r15 - 288]                         # 26665
	# p_sponge_squeeze(pos, 136, 31, state, out, out_len);   [pos=rax]
	mov qword ptr [r15 + 296], rax               # 26672 argument p
	movq xmm15, qword ptr [r15]                  # 26679 io
	movq rax, xmm15                              # 26684
	mov qword ptr [r15 + 288], rax               # 26689 argument io
	mov eax, 136                                 # 26696
	mov qword ptr [r15 + 304], rax               # 26701 argument rate
	mov edx, 31                                  # 26708
	mov qword ptr [r15 + 312], rdx               # 26713 argument d
	lea rcx, [r15 + 80]                          # 26720 &state
	mov qword ptr [r15 + 320], rcx               # 26724 argument a
	movq xmm15, qword ptr [r15 + 56]             # 26731 out
	movq rsi, xmm15                              # 26737
	mov qword ptr [r15 + 328], rsi               # 26742 argument out
	movq xmm15, qword ptr [r15 + 64]             # 26749 out_len
	movq rsi, xmm15                              # 26755
	mov qword ptr [r15 + 336], rsi               # 26760 argument out_len
	lea r15, [r15 + 288]                         # 26767
	call m_sponge_squeeze                        # 26774
	lea r15, [r15 - 288]                         # 26779
	{load} xor eax, eax                          # 26786
	ret                                          # 26788
	.fill 27, 1, 204

# sponge_squeeze(uint64_t p, uint64_t rate, uint64_t d, uint64_t a[restrict 25], uint8_t *restrict out, uint64_t out_len)
# frame of 64 bytes at r15: arguments and saved values from 0
m_sponge_squeeze:
	# p_sponge_xor(p, d, a);
	#   sponge_xor: a[p >> 3] ^= (uint64_t)(uint8_t)b << (8 * (p & 7));
	movq xmm15, qword ptr [r15 + 8]              # 26816 p
	movq rax, xmm15                              # 26822
	shr rax, 3                                   # 26827
	movq xmm15, qword ptr [r15 + 8]              # 26831 p
	movq rdx, xmm15                              # 26837
	shr rdx, 3                                   # 26842
	movq xmm15, qword ptr [r15 + 32]             # 26846 sponge_squeeze.a
	movq rcx, xmm15                              # 26852
	mov rdx, qword ptr [rcx + 8*rdx]             # 26857 sponge_squeeze.a
	movq xmm15, qword ptr [r15 + 24]             # 26861 b
	movq rsi, xmm15                              # 26867
	movzx esi, sil                               # 26872
	movq xmm15, qword ptr [r15 + 8]              # 26876 p
	movq rdi, xmm15                              # 26882
	and rdi, 7                                   # 26887
	mov r8d, 8                                   # 26891
	imul r8, rdi                                 # 26897
	{load} mov rcx, r8                           # 26901
	shl rsi, cl                                  # 26904
	{load} xor rdx, rsi                          # 26907
	movq xmm15, qword ptr [r15 + 32]             # 26910 sponge_squeeze.a
	movq rcx, xmm15                              # 26916
	mov qword ptr [rcx + 8*rax], rdx             # 26921 sponge_squeeze.a
	# p_sponge_xor(rate - 1, 128, a);
	movq xmm15, qword ptr [r15 + 16]             # 26925 rate
	movq rax, xmm15                              # 26931
	sub rax, 1                                   # 26936
	#   sponge_xor: a[p >> 3] ^= (uint64_t)(uint8_t)b << (8 * (p & 7));   [p=rax sponge_squeeze.a=rcx b=128]
	{load} mov rdx, rax                          # 26940
	shr rdx, 3                                   # 26943
	{load} mov rsi, rax                          # 26947
	shr rsi, 3                                   # 26950
	mov rsi, qword ptr [rcx + 8*rsi]             # 26954 sponge_squeeze.a
	and rax, 7                                   # 26958
	mov edi, 8                                   # 26962
	imul rdi, rax                                # 26967
	{load} mov rcx, rdi                          # 26971
	mov eax, 128                                 # 26974
	shl rax, cl                                  # 26979
	{load} xor rsi, rax                          # 26982
	movq xmm15, qword ptr [r15 + 32]             # 26985 sponge_squeeze.a
	movq rax, xmm15                              # 26991
	mov qword ptr [rax + 8*rdx], rsi             # 26996 sponge_squeeze.a
	# uint64_t blocks = out_len / rate;
	movq xmm15, qword ptr [r15 + 16]             # 27000 rate
	movq rcx, xmm15                              # 27006
	movq xmm15, qword ptr [r15 + 48]             # 27011 out_len
	movq rax, xmm15                              # 27017
	{load} xor edx, edx                          # 27022
	div rcx                                      # 27024
	# for (uint64_t i = 0, i_end = blocks; i < i_end; i++) {   [blocks=rax]
	cmp rax, 0                                   # 27027
	jbe .L27265                                  # 27031
	mov qword ptr [r15 + 24], rax                # 27037 blocks
	{load} xor edx, edx                          # 27041
	mov qword ptr [r15 + 8], rdx                 # 27043 =0
	movq xmm15, qword ptr [r15]                  # 27047 io
	movq r14, xmm15                              # 27052
	movq xmm15, qword ptr [r15 + 32]             # 27057 a
	movq r13, xmm15                              # 27063
.L27068:
	#   p_keccak_f(a);   [a=r13 io=r14]
	mov qword ptr [r15 + 64], r14                # 27068 argument io
	mov qword ptr [r15 + 72], r13                # 27072 argument a
	lea r15, [r15 + 64]                          # 27076
	call m_keccak_f                              # 27080
	lea r15, [r15 - 64]                          # 27085
	#   p_sponge_read(out + rate * i, rate, a);
	movq xmm15, qword ptr [r15 + 16]             # 27089 rate
	movq rax, xmm15                              # 27095
	movq xmm15, qword ptr [r15 + 8]              # 27100 i
	movq rdx, xmm15                              # 27106
	imul rax, rdx                                # 27111
	movq xmm15, qword ptr [r15 + 40]             # 27115 out
	movq rcx, xmm15                              # 27121
	lea rax, [rcx + rax]                         # 27126
	mov qword ptr [r15 + 72], rax                # 27130 argument out
	movq xmm15, qword ptr [r15]                  # 27134 io
	movq rax, xmm15                              # 27139
	mov qword ptr [r15 + 64], rax                # 27144 argument io
	movq xmm15, qword ptr [r15 + 16]             # 27148 rate
	movq rsi, xmm15                              # 27154
	mov qword ptr [r15 + 80], rsi                # 27159 argument out_len
	movq xmm15, qword ptr [r15 + 32]             # 27163 a
	movq rdi, xmm15                              # 27169
	mov qword ptr [r15 + 88], rdi                # 27174 argument a
	lea r15, [r15 + 64]                          # 27178
	call m_sponge_read                           # 27182
	lea r15, [r15 - 64]                          # 27187
	# }
	movq xmm15, qword ptr [r15 + 8]              # 27191 i
	movq rax, xmm15                              # 27197
	add rax, 1                                   # 27202
	mov qword ptr [r15 + 8], rax                 # 27206 i
	movq xmm15, qword ptr [r15]                  # 27210 io
	movq r14, xmm15                              # 27215
	movq xmm15, qword ptr [r15 + 32]             # 27220 a
	movq r13, xmm15                              # 27226
	movq xmm15, qword ptr [r15 + 24]             # 27231 blocks
	movq rdx, xmm15                              # 27237
	{load} cmp rax, rdx                          # 27242
	jb .L27068                                   # 27245
	movq xmm15, qword ptr [r15 + 16]             # 27251 rate
	movq rcx, xmm15                              # 27257
	{load} mov rax, rdx                          # 27262
.L27265:
	# uint64_t rest = out_len % rate;   [rate=rcx]
	{load} mov rsi, rax                          # 27265
	movq xmm15, qword ptr [r15 + 48]             # 27268 out_len
	movq rax, xmm15                              # 27274
	{load} xor edx, edx                          # 27279
	div rcx                                      # 27281
	imul rax, rcx                                # 27284
	movq xmm15, qword ptr [r15 + 48]             # 27288 out_len
	movq rdx, xmm15                              # 27294
	{load} sub rdx, rax                          # 27299
	# if (rest != 0) {   [rest=rdx]
	cmp rdx, 0                                   # 27302
	je .L27464                                   # 27306
	#   p_keccak_f(a);
	mov qword ptr [r15 + 8], rdx                 # 27312 rest
	mov qword ptr [r15 + 24], rsi                # 27316 blocks
	movq xmm15, qword ptr [r15]                  # 27320 io
	movq rax, xmm15                              # 27325
	mov qword ptr [r15 + 64], rax                # 27330 argument io
	movq xmm15, qword ptr [r15 + 32]             # 27334 a
	movq rdi, xmm15                              # 27340
	mov qword ptr [r15 + 72], rdi                # 27345 argument a
	lea r15, [r15 + 64]                          # 27349
	call m_keccak_f                              # 27353
	lea r15, [r15 - 64]                          # 27358
	#   p_sponge_read(out + rate * blocks, rest, a);
	movq xmm15, qword ptr [r15 + 16]             # 27362 rate
	movq rax, xmm15                              # 27368
	movq xmm15, qword ptr [r15 + 24]             # 27373 blocks
	movq rdx, xmm15                              # 27379
	imul rax, rdx                                # 27384
	movq xmm15, qword ptr [r15 + 40]             # 27388 out
	movq rdx, xmm15                              # 27394
	lea rax, [rdx + rax]                         # 27399
	mov qword ptr [r15 + 72], rax                # 27403 argument out
	movq xmm15, qword ptr [r15]                  # 27407 io
	movq rax, xmm15                              # 27412
	mov qword ptr [r15 + 64], rax                # 27417 argument io
	movq xmm15, qword ptr [r15 + 8]              # 27421 rest
	movq rax, xmm15                              # 27427
	mov qword ptr [r15 + 80], rax                # 27432 argument out_len
	movq xmm15, qword ptr [r15 + 32]             # 27436 a
	movq rax, xmm15                              # 27442
	mov qword ptr [r15 + 88], rax                # 27447 argument a
	lea r15, [r15 + 64]                          # 27451
	call m_sponge_read                           # 27455
	lea r15, [r15 - 64]                          # 27460
.L27464:
	{load} xor eax, eax                          # 27464
	ret                                          # 27466
	.fill 21, 1, 204

# sponge_read(uint8_t *restrict out, uint64_t out_len, const uint64_t a[25])
# frame of 32 bytes at r15: arguments and saved values from 0
m_sponge_read:
	# for (uint64_t i = 0, i_end = out_len >> 3; i < i_end; i++) {
	movq xmm15, qword ptr [r15 + 16]             # 27488 out_len
	movq rax, xmm15                              # 27494
	shr rax, 3                                   # 27499
	cmp rax, 0                                   # 27503
	jbe .L27675                                  # 27507
	{load} xor r14d, r14d                        # 27513
	movq xmm15, qword ptr [r15 + 8]              # 27516 out
	movq r13, xmm15                              # 27522
	movq xmm15, qword ptr [r15 + 24]             # 27527 a
	movq r12, xmm15                              # 27533
.L27538:
	#   p_store_lane(a[i], out + 8 * i);   [a=r12 i=r14 out=r13]
	mov rdx, qword ptr [r12 + 8*r14]             # 27538 a
	mov ecx, 8                                   # 27542
	imul rcx, r14                                # 27547
	lea rcx, [r13 + rcx]                         # 27551
	#     store_lane: out[0] = (uint8_t)v;   [v=rdx]
	movzx esi, dl                                # 27556
	mov byte ptr [rcx], sil                      # 27559
	#     store_lane: out[1] = (uint8_t)(v >> 8);   [v=rdx]
	{load} mov rsi, rdx                          # 27562
	shr rsi, 8                                   # 27565
	movzx esi, sil                               # 27569
	mov byte ptr [rcx + 1], sil                  # 27573
	#     store_lane: out[2] = (uint8_t)(v >> 16);   [v=rdx]
	{load} mov rsi, rdx                          # 27577
	shr rsi, 16                                  # 27580
	movzx esi, sil                               # 27584
	mov byte ptr [rcx + 2], sil                  # 27588
	#     store_lane: out[3] = (uint8_t)(v >> 24);   [v=rdx]
	{load} mov rsi, rdx                          # 27592
	shr rsi, 24                                  # 27595
	movzx esi, sil                               # 27599
	mov byte ptr [rcx + 3], sil                  # 27603
	#     store_lane: out[4] = (uint8_t)(v >> 32);   [v=rdx]
	{load} mov rsi, rdx                          # 27607
	shr rsi, 32                                  # 27610
	movzx esi, sil                               # 27614
	mov byte ptr [rcx + 4], sil                  # 27618
	#     store_lane: out[5] = (uint8_t)(v >> 40);   [v=rdx]
	{load} mov rsi, rdx                          # 27622
	shr rsi, 40                                  # 27625
	movzx esi, sil                               # 27629
	mov byte ptr [rcx + 5], sil                  # 27633
	#     store_lane: out[6] = (uint8_t)(v >> 48);   [v=rdx]
	{load} mov rsi, rdx                          # 27637
	shr rsi, 48                                  # 27640
	movzx esi, sil                               # 27644
	mov byte ptr [rcx + 6], sil                  # 27648
	#     store_lane: out[7] = (uint8_t)(v >> 56);   [v=rdx]
	shr rdx, 56                                  # 27652
	movzx edx, dl                                # 27656
	mov byte ptr [rcx + 7], dl                   # 27659
	# }   [i=r14 i_end=rax]
	add r14, 1                                   # 27662
	{load} cmp r14, rax                          # 27666
	jb .L27538                                   # 27669
.L27675:
	# for (uint64_t j = out_len - (out_len & 7); j < out_len; j++) {
	movq xmm15, qword ptr [r15 + 16]             # 27675 out_len
	movq rax, xmm15                              # 27681
	and rax, 7                                   # 27686
	movq xmm15, qword ptr [r15 + 16]             # 27690 out_len
	movq rdx, xmm15                              # 27696
	{load} sub rdx, rax                          # 27701
	movq xmm15, qword ptr [r15 + 16]             # 27704 out_len
	movq rax, xmm15                              # 27710
	{load} cmp rdx, rax                          # 27715
	jae .L27796                                  # 27718
	movq xmm15, qword ptr [r15 + 8]              # 27720 out
	movq r14, xmm15                              # 27726
	movq xmm15, qword ptr [r15 + 24]             # 27731 a
	movq r13, xmm15                              # 27737
.L27742:
	#   out[j] = (uint8_t)(a[j >> 3] >> (8 * (j & 7)));   [j=rdx a=r13 out=r14]
	{load} mov rcx, rdx                          # 27742
	shr rcx, 3                                   # 27745
	mov rcx, qword ptr [r13 + 8*rcx]             # 27749 a
	{load} mov rsi, rdx                          # 27754
	and rsi, 7                                   # 27757
	mov edi, 8                                   # 27761
	imul rdi, rsi                                # 27766
	{load} mov rsi, rcx                          # 27770
	{load} mov rcx, rdi                          # 27773
	shr rsi, cl                                  # 27776
	movzx esi, sil                               # 27779
	mov byte ptr [r14 + rdx], sil                # 27783 out
	# }   [j=rdx]
	add rdx, 1                                   # 27787
	{load} cmp rdx, rax                          # 27791
	jb .L27742                                   # 27794
.L27796:
	{load} xor eax, eax                          # 27796
	ret                                          # 27798
	.fill 25, 1, 204

# sponge_absorb(uint64_t p, uint64_t rate, uint64_t a[restrict 25], const uint8_t *m, uint64_t m_len)
# frame of 48 bytes at r15: arguments and saved values from 0
m_sponge_absorb:
	# uint64_t pos = p;
	# for (uint64_t i = 0; i < m_len; i++) {
	movq xmm15, qword ptr [r15 + 40]             # 27824 m_len
	movq rax, xmm15                              # 27830
	cmp rax, 0                                   # 27835
	jbe .L28080                                  # 27839
	movq xmm15, qword ptr [r15 + 8]              # 27845 p
	movq r14, xmm15                              # 27851
	{load} xor r13d, r13d                        # 27856
	movq xmm15, qword ptr [r15]                  # 27859 io
	movq r12, xmm15                              # 27864
	movq xmm15, qword ptr [r15 + 16]             # 27869 rate
	movq rbx, xmm15                              # 27875
	movq xmm15, qword ptr [r15 + 24]             # 27880 a
	movq r11, xmm15                              # 27886
	movq xmm15, qword ptr [r15 + 32]             # 27891 m
	movq r10, xmm15                              # 27897
.L27902:
	#   p_sponge_xor(pos, m[i], a);   [m=r10 i=r13 pos=r14]
	movzx edx, byte ptr [r10 + r13]              # 27902 m
	#     sponge_xor: a[p >> 3] ^= (uint64_t)(uint8_t)b << (8 * (p & 7));   [p=r14 sponge_absorb.a=r11 b=rdx]
	{load} mov rcx, r14                          # 27907
	shr rcx, 3                                   # 27910
	{load} mov rsi, r14                          # 27914
	shr rsi, 3                                   # 27917
	mov rsi, qword ptr [r11 + 8*rsi]             # 27921 sponge_absorb.a
	movzx edx, dl                                # 27925
	{load} mov rdi, r14                          # 27928
	and rdi, 7                                   # 27931
	mov r8d, 8                                   # 27935
	imul r8, rdi                                 # 27941
	{load} mov rdi, rcx                          # 27945
	{load} mov rcx, r8                           # 27948
	shl rdx, cl                                  # 27951
	{load} xor rsi, rdx                          # 27954
	mov qword ptr [r11 + 8*rdi], rsi             # 27957 sponge_absorb.a
	#   pos += 1;   [pos=r14]
	add r14, 1                                   # 27961
	#   if (pos == rate) {   [pos=r14 rate=rbx]
	{load} cmp r14, rbx                          # 27965
	jne .L28063                                  # 27968
	#     p_keccak_f(a);   [a=r11 io=r12]
	mov qword ptr [r15 + 8], r13                 # 27970 i
	mov qword ptr [r15 + 48], r12                # 27974 argument io
	mov qword ptr [r15 + 56], r11                # 27978 argument a
	lea r15, [r15 + 48]                          # 27982
	call m_keccak_f                              # 27986
	lea r15, [r15 - 48]                          # 27991
	#     pos = 0;
	movq xmm15, qword ptr [r15]                  # 27995 io
	movq r12, xmm15                              # 28000
	movq xmm15, qword ptr [r15 + 16]             # 28005 rate
	movq rbx, xmm15                              # 28011
	{load} xor r14d, r14d                        # 28016
	movq xmm15, qword ptr [r15 + 24]             # 28019 a
	movq r11, xmm15                              # 28025
	movq xmm15, qword ptr [r15 + 32]             # 28030 m
	movq r10, xmm15                              # 28036
	movq xmm15, qword ptr [r15 + 8]              # 28041 i
	movq r13, xmm15                              # 28047
	movq xmm15, qword ptr [r15 + 40]             # 28052
	movq rax, xmm15                              # 28058
.L28063:
	# }   [i=r13]
	add r13, 1                                   # 28063
	{load} cmp r13, rax                          # 28067
	jb .L27902                                   # 28070
	mov qword ptr [r15 + 8], r14                 # 28076 pos
.L28080:
	# return pos;
	movq xmm15, qword ptr [r15 + 8]              # 28080 pos
	movq rax, xmm15                              # 28086
	ret                                          # 28091
	.fill 20, 1, 204

# keccak_f(uint64_t a[restrict 25])
# frame of 368 bytes at r15: arguments and saved values from 0
m_keccak_f:
	# uint64_t a0 = a[0];
	movq xmm15, qword ptr [r15 + 8]              # 28112 a
	movq rax, xmm15                              # 28118
	mov rdx, qword ptr [rax]                     # 28123 a
	# uint64_t a1 = a[1];   [a=rax]
	mov rcx, qword ptr [rax + 8]                 # 28126 a+8
	# uint64_t a2 = a[2];   [a=rax]
	mov rsi, qword ptr [rax + 16]                # 28130 a+16
	# uint64_t a3 = a[3];   [a=rax]
	mov rdi, qword ptr [rax + 24]                # 28134 a+24
	# uint64_t a4 = a[4];   [a=rax]
	mov r8, qword ptr [rax + 32]                 # 28138 a+32
	# uint64_t a5 = a[5];   [a=rax]
	mov r9, qword ptr [rax + 40]                 # 28142 a+40
	# uint64_t a6 = a[6];   [a=rax]
	mov r10, qword ptr [rax + 48]                # 28146 a+48
	# uint64_t a7 = a[7];   [a=rax]
	mov r11, qword ptr [rax + 56]                # 28150 a+56
	# uint64_t a8 = a[8];   [a=rax]
	mov rbx, qword ptr [rax + 64]                # 28154 a+64
	# uint64_t a9 = a[9];   [a=rax]
	mov r12, qword ptr [rax + 72]                # 28158 a+72
	# uint64_t a10 = a[10];   [a=rax]
	mov r13, qword ptr [rax + 80]                # 28162 a+80
	# uint64_t a11 = a[11];   [a=rax]
	mov r14, qword ptr [rax + 88]                # 28166 a+88
	# uint64_t a12 = a[12];   [a=rax]
	mov qword ptr [r15], r8                      # 28170 a4
	mov r8, qword ptr [rax + 96]                 # 28173 a+96
	# uint64_t a13 = a[13];   [a=rax]
	mov qword ptr [r15 + 16], r12                # 28177 a9
	mov r12, qword ptr [rax + 104]               # 28181 a+104
	# uint64_t a14 = a[14];   [a=rax]
	mov qword ptr [r15 + 24], r12                # 28185 a13
	mov r12, qword ptr [rax + 112]               # 28189 a+112
	# uint64_t a15 = a[15];   [a=rax]
	mov qword ptr [r15 + 32], r12                # 28193 a14
	mov r12, qword ptr [rax + 120]               # 28197 a+120
	# uint64_t a16 = a[16];   [a=rax]
	mov qword ptr [r15 + 40], rdi                # 28201 a3
	mov rdi, qword ptr [rax + 128]               # 28205 a+128
	# uint64_t a17 = a[17];   [a=rax]
	mov qword ptr [r15 + 48], rbx                # 28212 a8
	mov rbx, qword ptr [rax + 136]               # 28216 a+136
	# uint64_t a18 = a[18];   [a=rax]
	mov qword ptr [r15 + 56], rbx                # 28223 a17
	mov rbx, qword ptr [rax + 144]               # 28227 a+144
	# uint64_t a19 = a[19];   [a=rax]
	mov qword ptr [r15 + 64], rbx                # 28234 a18
	mov rbx, qword ptr [rax + 152]               # 28238 a+152
	# uint64_t a20 = a[20];   [a=rax]
	mov qword ptr [r15 + 72], rbx                # 28245 a19
	mov rbx, qword ptr [rax + 160]               # 28249 a+160
	# uint64_t a21 = a[21];   [a=rax]
	mov qword ptr [r15 + 80], r8                 # 28256 a12
	mov r8, qword ptr [rax + 168]                # 28260 a+168
	# uint64_t a22 = a[22];   [a=rax]
	mov qword ptr [r15 + 88], rsi                # 28267 a2
	mov rsi, qword ptr [rax + 176]               # 28271 a+176
	# uint64_t a23 = a[23];   [a=rax]
	mov qword ptr [r15 + 96], rsi                # 28278 a22
	mov rsi, qword ptr [rax + 184]               # 28282 a+184
	# uint64_t a24 = a[24];   [a=rax]
	mov rax, qword ptr [rax + 192]               # 28289 a+192
	# for (uint64_t r = 0; r < 12; r++) {
	mov qword ptr [r15 + 104], rdx               # 28296 a0
	mov qword ptr [r15 + 112], r9                # 28300 a5
	mov qword ptr [r15 + 120], r10               # 28304 a6
	mov qword ptr [r15 + 128], r11               # 28308 a7
	mov qword ptr [r15 + 136], r13               # 28315 a10
	mov qword ptr [r15 + 144], r14               # 28322 a11
	mov qword ptr [r15 + 152], r12               # 28329 a15
	mov qword ptr [r15 + 160], rdi               # 28336 a16
	mov qword ptr [r15 + 168], rbx               # 28343 a20
	mov qword ptr [r15 + 176], r8                # 28350 a21
	mov qword ptr [r15 + 184], rsi               # 28357 a23
	mov qword ptr [r15 + 192], rax               # 28364 a24
	mov r14, qword ptr [r15 + 24]                # 28371 a13
	{load} xor r13d, r13d                        # 28375
.L28378:
	#   uint64_t c0 = a0 ^ a5 ^ a10 ^ a15 ^ a20;
	mov rax, qword ptr [r15 + 104]               # 28378 a0
	mov rdx, qword ptr [r15 + 112]               # 28382 a5
	{load} xor rax, rdx                          # 28386
	mov rsi, qword ptr [r15 + 136]               # 28389 a10
	{load} xor rax, rsi                          # 28396
	mov rdi, qword ptr [r15 + 152]               # 28399 a15
	{load} xor rax, rdi                          # 28406
	mov r8, qword ptr [r15 + 168]                # 28409 a20
	{load} xor rax, r8                           # 28416
	#   uint64_t c1 = a1 ^ a6 ^ a11 ^ a16 ^ a21;   [a1=rcx]
	{load} mov r9, rcx                           # 28419
	mov r10, qword ptr [r15 + 120]               # 28422 a6
	{load} xor r9, r10                           # 28426
	mov r11, qword ptr [r15 + 144]               # 28429 a11
	{load} xor r9, r11                           # 28436
	mov rbx, qword ptr [r15 + 160]               # 28439 a16
	{load} xor r9, rbx                           # 28446
	mov r12, qword ptr [r15 + 176]               # 28449 a21
	{load} xor r9, r12                           # 28456
	#   uint64_t c2 = a2 ^ a7 ^ a12 ^ a17 ^ a22;
	mov r12, qword ptr [r15 + 88]                # 28459 a2
	xor r12, qword ptr [r15 + 128]               # 28463 a7
	xor r12, qword ptr [r15 + 80]                # 28470 a12
	xor r12, qword ptr [r15 + 56]                # 28474 a17
	xor r12, qword ptr [r15 + 96]                # 28478 a22
	#   uint64_t c3 = a3 ^ a8 ^ a13 ^ a18 ^ a23;   [a13=r14]
	mov rdi, qword ptr [r15 + 40]                # 28482 a3
	xor rdi, qword ptr [r15 + 48]                # 28486 a8
	{load} xor rdi, r14                          # 28490
	xor rdi, qword ptr [r15 + 64]                # 28493 a18
	xor rdi, qword ptr [r15 + 184]               # 28497 a23
	#   uint64_t c4 = a4 ^ a9 ^ a14 ^ a19 ^ a24;
	mov r11, qword ptr [r15]                     # 28504 a4
	xor r11, qword ptr [r15 + 16]                # 28507 a9
	xor r11, qword ptr [r15 + 32]                # 28511 a14
	xor r11, qword ptr [r15 + 72]                # 28515 a19
	xor r11, qword ptr [r15 + 192]               # 28519 a24
	#   uint64_t d0 = c4 ^ rotl64(c1, 1);   [c1=r9 c4=r11]
	{load} mov rdx, r9                           # 28526
	rol rdx, offset one                          # 28529
	{load} xor rdx, r11                          # 28533
	#   uint64_t d1 = c0 ^ rotl64(c2, 1);   [c2=r12 c0=rax]
	{load} mov r8, r12                           # 28536
	rol r8, offset one                           # 28539
	{load} xor r8, rax                           # 28543
	#   uint64_t d2 = c1 ^ rotl64(c3, 1);   [c3=rdi c1=r9]
	mov qword ptr [r15 + 24], r14                # 28546 a13
	{load} mov r14, rdi                          # 28550
	rol r14, offset one                          # 28553
	{load} xor r9, r14                           # 28557
	#   uint64_t d3 = c2 ^ rotl64(c4, 1);   [c4=r11 c2=r12]
	rol r11, offset one                          # 28560
	{load} xor r12, r11                          # 28564
	#   uint64_t d4 = c3 ^ rotl64(c0, 1);   [c0=rax c3=rdi]
	rol rax, offset one                          # 28567
	{load} xor rdi, rax                          # 28571
	#   uint64_t b0 = rotl64(a0 ^ d0, 0);   [d0=rdx]
	mov rax, qword ptr [r15 + 104]               # 28574 a0
	{load} xor rax, rdx                          # 28578
	#   uint64_t b1 = rotl64(a6 ^ d1, 44);   [a6=r10 d1=r8]
	{load} xor r10, r8                           # 28581
	rol r10, 44                                  # 28584
	#   uint64_t b2 = rotl64(a12 ^ d2, 43);   [d2=r9]
	mov r11, qword ptr [r15 + 80]                # 28588 a12
	{load} xor r11, r9                           # 28592
	rol r11, 43                                  # 28595
	#   uint64_t b3 = rotl64(a18 ^ d3, 21);   [d3=r12]
	mov r14, qword ptr [r15 + 64]                # 28599 a18
	{load} xor r14, r12                          # 28603
	rol r14, 21                                  # 28606
	#   uint64_t b4 = rotl64(a24 ^ d4, 14);   [d4=rdi]
	mov qword ptr [r15 + 200], rcx               # 28610 a1
	mov rcx, qword ptr [r15 + 192]               # 28617 a24
	{load} xor rcx, rdi                          # 28624
	rol rcx, 14                                  # 28627
	#   uint64_t e0 = b0 ^ (~b1 & b2) ^ p_keccak_rc[2 * r];   [b1=r10 b2=r11 b0=rax r=r13]
	{load} mov rbx, r10                          # 28631
	not rbx                                      # 28634
	{load} and rbx, r11                          # 28637
	{load} xor rbx, rax                          # 28640
	mov esi, 2                                   # 28643
	imul rsi, r13                                # 28648
	mov qword ptr [r15 + 208], r13               # 28652 r
	lea r13, [rip + m_keccak_rc]                 # 28659
	mov rsi, qword ptr [r13 + 8*rsi]             # 28666 keccak_rc
	{load} xor rbx, rsi                          # 28671
	#   uint64_t e1 = b1 ^ (~b2 & b3);   [b2=r11 b3=r14 b1=r10]
	{load} mov rsi, r11                          # 28674
	not rsi                                      # 28677
	{load} and rsi, r14                          # 28680
	{load} xor rsi, r10                          # 28683
	#   uint64_t e2 = b2 ^ (~b3 & b4);   [b3=r14 b4=rcx b2=r11]
	{load} mov r13, r14                          # 28686
	not r13                                      # 28689
	{load} and r13, rcx                          # 28692
	{load} xor r11, r13                          # 28695
	#   uint64_t e3 = b3 ^ (~b4 & b0);   [b4=rcx b0=rax b3=r14]
	{load} mov r13, rcx                          # 28698
	not r13                                      # 28701
	{load} and r13, rax                          # 28704
	{load} xor r14, r13                          # 28707
	#   uint64_t e4 = b4 ^ (~b0 & b1);   [b0=rax b1=r10 b4=rcx]
	not rax                                      # 28710
	{load} and rax, r10                          # 28713
	{load} xor rcx, rax                          # 28716
	#   uint64_t b5 = rotl64(a3 ^ d3, 28);   [d3=r12]
	mov rax, qword ptr [r15 + 40]                # 28719 a3
	{load} xor rax, r12                          # 28723
	rol rax, 28                                  # 28726
	#   uint64_t b6 = rotl64(a9 ^ d4, 20);   [d4=rdi]
	mov r10, qword ptr [r15 + 16]                # 28730 a9
	{load} xor r10, rdi                          # 28734
	rol r10, 20                                  # 28737
	#   uint64_t b7 = rotl64(a10 ^ d0, 3);   [d0=rdx]
	mov r13, qword ptr [r15 + 136]               # 28741 a10
	{load} xor r13, rdx                          # 28748
	rol r13, 3                                   # 28751
	#   uint64_t b8 = rotl64(a16 ^ d1, 45);   [d1=r8]
	mov qword ptr [r15 + 216], rcx               # 28755 e4
	mov rcx, qword ptr [r15 + 160]               # 28762 a16
	{load} xor rcx, r8                           # 28769
	rol rcx, 45                                  # 28772
	#   uint64_t b9 = rotl64(a22 ^ d2, 61);   [d2=r9]
	mov qword ptr [r15 + 224], r14               # 28776 e3
	mov r14, qword ptr [r15 + 96]                # 28783 a22
	{load} xor r14, r9                           # 28787
	rol r14, 61                                  # 28790
	#   uint64_t e5 = b5 ^ (~b6 & b7);   [b6=r10 b7=r13 b5=rax]
	mov qword ptr [r15 + 232], r11               # 28794 e2
	{load} mov r11, r10                          # 28801
	not r11                                      # 28804
	{load} and r11, r13                          # 28807
	{load} xor r11, rax                          # 28810
	#   uint64_t e6 = b6 ^ (~b7 & b8);   [b7=r13 b8=rcx b6=r10]
	mov qword ptr [r15 + 240], rsi               # 28813 e1
	{load} mov rsi, r13                          # 28820
	not rsi                                      # 28823
	{load} and rsi, rcx                          # 28826
	{load} xor rsi, r10                          # 28829
	#   uint64_t e7 = b7 ^ (~b8 & b9);   [b8=rcx b9=r14 b7=r13]
	mov qword ptr [r15 + 248], rsi               # 28832 e6
	{load} mov rsi, rcx                          # 28839
	not rsi                                      # 28842
	{load} and rsi, r14                          # 28845
	{load} xor r13, rsi                          # 28848
	#   uint64_t e8 = b8 ^ (~b9 & b5);   [b9=r14 b5=rax b8=rcx]
	{load} mov rsi, r14                          # 28851
	not rsi                                      # 28854
	{load} and rsi, rax                          # 28857
	{load} xor rcx, rsi                          # 28860
	#   uint64_t e9 = b9 ^ (~b5 & b6);   [b5=rax b6=r10 b9=r14]
	not rax                                      # 28863
	{load} and rax, r10                          # 28866
	{load} xor r14, rax                          # 28869
	#   uint64_t b10 = rotl64(a1 ^ d1, 1);   [d1=r8]
	mov rax, qword ptr [r15 + 200]               # 28872 a1
	{load} xor rax, r8                           # 28879
	rol rax, offset one                          # 28882
	#   uint64_t b11 = rotl64(a7 ^ d2, 6);   [d2=r9]
	mov rsi, qword ptr [r15 + 128]               # 28886 a7
	{load} xor rsi, r9                           # 28893
	rol rsi, 6                                   # 28896
	#   uint64_t b12 = rotl64(a13 ^ d3, 25);   [d3=r12]
	mov r10, qword ptr [r15 + 24]                # 28900 a13
	{load} xor r10, r12                          # 28904
	rol r10, 25                                  # 28907
	#   uint64_t b13 = rotl64(a19 ^ d4, 8);   [d4=rdi]
	mov qword ptr [r15 + 24], r14                # 28911 e9
	mov r14, qword ptr [r15 + 72]                # 28915 a19
	{load} xor r14, rdi                          # 28919
	rol r14, 8                                   # 28922
	#   uint64_t b14 = rotl64(a20 ^ d0, 18);   [d0=rdx]
	mov qword ptr [r15 + 200], rcx               # 28926 e8
	mov rcx, qword ptr [r15 + 168]               # 28933 a20
	{load} xor rcx, rdx                          # 28940
	rol rcx, 18                                  # 28943
	#   uint64_t e10 = b10 ^ (~b11 & b12);   [b11=rsi b12=r10 b10=rax]
	mov qword ptr [r15 + 256], r13               # 28947 e7
	{load} mov r13, rsi                          # 28954
	not r13                                      # 28957
	{load} and r13, r10                          # 28960
	{load} xor r13, rax                          # 28963
	#   uint64_t e11 = b11 ^ (~b12 & b13);   [b12=r10 b13=r14 b11=rsi]
	mov qword ptr [r15 + 264], r13               # 28966 e10
	{load} mov r13, r10                          # 28973
	not r13                                      # 28976
	{load} and r13, r14                          # 28979
	{load} xor r13, rsi                          # 28982
	#   uint64_t e12 = b12 ^ (~b13 & b14);   [b13=r14 b14=rcx b12=r10]
	mov qword ptr [r15 + 272], r13               # 28985 e11
	{load} mov r13, r14                          # 28992
	not r13                                      # 28995
	{load} and r13, rcx                          # 28998
	{load} xor r10, r13                          # 29001
	#   uint64_t e13 = b13 ^ (~b14 & b10);   [b14=rcx b10=rax b13=r14]
	{load} mov r13, rcx                          # 29004
	not r13                                      # 29007
	{load} and r13, rax                          # 29010
	{load} xor r14, r13                          # 29013
	#   uint64_t e14 = b14 ^ (~b10 & b11);   [b10=rax b11=rsi b14=rcx]
	not rax                                      # 29016
	{load} and rax, rsi                          # 29019
	{load} xor rcx, rax                          # 29022
	#   uint64_t b15 = rotl64(a4 ^ d4, 27);   [d4=rdi]
	mov rax, qword ptr [r15]                     # 29025 a4
	{load} xor rax, rdi                          # 29028
	rol rax, 27                                  # 29031
	#   uint64_t b16 = rotl64(a5 ^ d0, 36);   [d0=rdx]
	mov rsi, qword ptr [r15 + 112]               # 29035 a5
	{load} xor rsi, rdx                          # 29039
	rol rsi, 36                                  # 29042
	#   uint64_t b17 = rotl64(a11 ^ d1, 10);   [d1=r8]
	mov r13, qword ptr [r15 + 144]               # 29046 a11
	{load} xor r13, r8                           # 29053
	rol r13, 10                                  # 29056
	#   uint64_t b18 = rotl64(a17 ^ d2, 15);   [d2=r9]
	mov qword ptr [r15 + 280], rcx               # 29060 e14
	mov rcx, qword ptr [r15 + 56]                # 29067 a17
	{load} xor rcx, r9                           # 29071
	rol rcx, 15                                  # 29074
	#   uint64_t b19 = rotl64(a23 ^ d3, 56);   [d3=r12]
	mov qword ptr [r15 + 288], r14               # 29078 e13
	mov r14, qword ptr [r15 + 184]               # 29085 a23
	{load} xor r14, r12                          # 29092
	rol r14, 56                                  # 29095
	#   uint64_t e15 = b15 ^ (~b16 & b17);   [b16=rsi b17=r13 b15=rax]
	mov qword ptr [r15 + 296], r10               # 29099 e12
	{load} mov r10, rsi                          # 29106
	not r10                                      # 29109
	{load} and r10, r13                          # 29112
	{load} xor r10, rax                          # 29115
	#   uint64_t e16 = b16 ^ (~b17 & b18);   [b17=r13 b18=rcx b16=rsi]
	mov qword ptr [r15 + 304], r10               # 29118 e15
	{load} mov r10, r13                          # 29125
	not r10                                      # 29128
	{load} and r10, rcx                          # 29131
	{load} xor r10, rsi                          # 29134
	#   uint64_t e17 = b17 ^ (~b18 & b19);   [b18=rcx b19=r14 b17=r13]
	mov qword ptr [r15 + 312], r10               # 29137 e16
	{load} mov r10, rcx                          # 29144
	not r10                                      # 29147
	{load} and r10, r14                          # 29150
	{load} xor r13, r10                          # 29153
	#   uint64_t e18 = b18 ^ (~b19 & b15);   [b19=r14 b15=rax b18=rcx]
	{load} mov r10, r14                          # 29156
	not r10                                      # 29159
	{load} and r10, rax                          # 29162
	{load} xor rcx, r10                          # 29165
	#   uint64_t e19 = b19 ^ (~b15 & b16);   [b15=rax b16=rsi b19=r14]
	not rax                                      # 29168
	{load} and rax, rsi                          # 29171
	{load} xor r14, rax                          # 29174
	#   uint64_t b20 = rotl64(a2 ^ d2, 62);   [d2=r9]
	xor r9, qword ptr [r15 + 88]                 # 29177 a2
	rol r9, 62                                   # 29181
	#   uint64_t b21 = rotl64(a8 ^ d3, 55);   [d3=r12]
	xor r12, qword ptr [r15 + 48]                # 29185 a8
	rol r12, 55                                  # 29189
	#   uint64_t b22 = rotl64(a14 ^ d4, 39);   [d4=rdi]
	xor rdi, qword ptr [r15 + 32]                # 29193 a14
	rol rdi, 39                                  # 29197
	#   uint64_t b23 = rotl64(a15 ^ d0, 41);   [d0=rdx]
	xor rdx, qword ptr [r15 + 152]               # 29201 a15
	rol rdx, 41                                  # 29208
	#   uint64_t b24 = rotl64(a21 ^ d1, 2);   [d1=r8]
	xor r8, qword ptr [r15 + 176]                # 29212 a21
	rol r8, 2                                    # 29219
	#   uint64_t e20 = b20 ^ (~b21 & b22);   [b21=r12 b22=rdi b20=r9]
	{load} mov rax, r12                          # 29223
	not rax                                      # 29226
	{load} and rax, rdi                          # 29229
	{load} xor rax, r9                           # 29232
	#   uint64_t e21 = b21 ^ (~b22 & b23);   [b22=rdi b23=rdx b21=r12]
	{load} mov rsi, rdi                          # 29235
	not rsi                                      # 29238
	{load} and rsi, rdx                          # 29241
	{load} xor rsi, r12                          # 29244
	#   uint64_t e22 = b22 ^ (~b23 & b24);   [b23=rdx b24=r8 b22=rdi]
	{load} mov r10, rdx                          # 29247
	not r10                                      # 29250
	{load} and r10, r8                           # 29253
	{load} xor rdi, r10                          # 29256
	#   uint64_t e23 = b23 ^ (~b24 & b20);   [b24=r8 b20=r9 b23=rdx]
	{load} mov r10, r8                           # 29259
	not r10                                      # 29262
	{load} and r10, r9                           # 29265
	{load} xor rdx, r10                          # 29268
	#   uint64_t e24 = b24 ^ (~b20 & b21);   [b20=r9 b21=r12 b24=r8]
	not r9                                       # 29271
	{load} and r9, r12                           # 29274
	{load} xor r8, r9                            # 29277
	#   uint64_t cx0 = e0 ^ e5 ^ e10 ^ e15 ^ e20;   [e0=rbx e5=r11 e20=rax]
	{load} mov r9, rbx                           # 29280
	{load} xor r9, r11                           # 29283
	xor r9, qword ptr [r15 + 264]                # 29286 e10
	xor r9, qword ptr [r15 + 304]                # 29293 e15
	{load} xor r9, rax                           # 29300
	#   uint64_t cx1 = e1 ^ e6 ^ e11 ^ e16 ^ e21;   [e21=rsi]
	mov r10, qword ptr [r15 + 240]               # 29303 e1
	xor r10, qword ptr [r15 + 248]               # 29310 e6
	xor r10, qword ptr [r15 + 272]               # 29317 e11
	xor r10, qword ptr [r15 + 312]               # 29324 e16
	{load} xor r10, rsi                          # 29331
	#   uint64_t cx2 = e2 ^ e7 ^ e12 ^ e17 ^ e22;   [e17=r13 e22=rdi]
	mov r12, qword ptr [r15 + 232]               # 29334 e2
	xor r12, qword ptr [r15 + 256]               # 29341 e7
	xor r12, qword ptr [r15 + 296]               # 29348 e12
	{load} xor r12, r13                          # 29355
	{load} xor r12, rdi                          # 29358
	#   uint64_t cx3 = e3 ^ e8 ^ e13 ^ e18 ^ e23;   [e18=rcx e23=rdx]
	mov qword ptr [r15 + 320], rsi               # 29361 e21
	mov rsi, qword ptr [r15 + 224]               # 29368 e3
	xor rsi, qword ptr [r15 + 200]               # 29375 e8
	xor rsi, qword ptr [r15 + 288]               # 29382 e13
	{load} xor rsi, rcx                          # 29389
	{load} xor rsi, rdx                          # 29392
	#   uint64_t cx4 = e4 ^ e9 ^ e14 ^ e19 ^ e24;   [e19=r14 e24=r8]
	mov qword ptr [r15 + 328], rdx               # 29395 e23
	mov rdx, qword ptr [r15 + 216]               # 29402 e4
	xor rdx, qword ptr [r15 + 24]                # 29409 e9
	xor rdx, qword ptr [r15 + 280]               # 29413 e14
	{load} xor rdx, r14                          # 29420
	{load} xor rdx, r8                           # 29423
	#   uint64_t dx0 = cx4 ^ rotl64(cx1, 1);   [cx1=r10 cx4=rdx]
	mov qword ptr [r15 + 336], r13               # 29426 e17
	{load} mov r13, r10                          # 29433
	rol r13, offset one                          # 29436
	{load} xor r13, rdx                          # 29440
	#   uint64_t dx1 = cx0 ^ rotl64(cx2, 1);   [cx2=r12 cx0=r9]
	mov qword ptr [r15 + 344], r11               # 29443 e5
	{load} mov r11, r12                          # 29450
	rol r11, offset one                          # 29453
	{load} xor r11, r9                           # 29457
	#   uint64_t dx2 = cx1 ^ rotl64(cx3, 1);   [cx3=rsi cx1=r10]
	mov qword ptr [r15 + 352], rax               # 29460 e20
	{load} mov rax, rsi                          # 29467
	rol rax, offset one                          # 29470
	{load} xor r10, rax                          # 29474
	#   uint64_t dx3 = cx2 ^ rotl64(cx4, 1);   [cx4=rdx cx2=r12]
	rol rdx, offset one                          # 29477
	{load} xor r12, rdx                          # 29481
	#   uint64_t dx4 = cx3 ^ rotl64(cx0, 1);   [cx0=r9 cx3=rsi]
	rol r9, offset one                           # 29484
	{load} xor rsi, r9                           # 29488
	#   uint64_t bx0 = rotl64(e0 ^ dx0, 0);   [e0=rbx dx0=r13]
	{load} xor rbx, r13                          # 29491
	#   uint64_t bx1 = rotl64(e6 ^ dx1, 44);   [dx1=r11]
	mov rax, qword ptr [r15 + 248]               # 29494 e6
	{load} xor rax, r11                          # 29501
	rol rax, 44                                  # 29504
	#   uint64_t bx2 = rotl64(e12 ^ dx2, 43);   [dx2=r10]
	mov rdx, qword ptr [r15 + 296]               # 29508 e12
	{load} xor rdx, r10                          # 29515
	rol rdx, 43                                  # 29518
	#   uint64_t bx3 = rotl64(e18 ^ dx3, 21);   [e18=rcx dx3=r12]
	{load} xor rcx, r12                          # 29522
	rol rcx, 21                                  # 29525
	#   uint64_t bx4 = rotl64(e24 ^ dx4, 14);   [e24=r8 dx4=rsi]
	{load} xor r8, rsi                           # 29529
	rol r8, 14                                   # 29532
	#   a0 = bx0 ^ (~bx1 & bx2) ^ p_keccak_rc[2 * r + 1];   [bx1=rax bx2=rdx bx0=rbx]
	{load} mov r9, rax                           # 29536
	not r9                                       # 29539
	{load} and r9, rdx                           # 29542
	{load} xor r9, rbx                           # 29545
	mov qword ptr [r15 + 248], r14               # 29548 e19
	mov r14d, 2                                  # 29555
	mov qword ptr [r15 + 296], rdi               # 29561 e22
	movq xmm15, qword ptr [r15 + 208]            # 29568 r
	movq rdi, xmm15                              # 29577
	imul r14, rdi                                # 29582
	lea rdi, [rip + m_keccak_rc]                 # 29586
	mov r14, qword ptr [rdi + 8*r14 + 8]         # 29593 keccak_rc+8
	{load} xor r9, r14                           # 29598
	#   a1 = bx1 ^ (~bx2 & bx3);   [bx2=rdx bx3=rcx bx1=rax]
	{load} mov r14, rdx                          # 29601
	not r14                                      # 29604
	{load} and r14, rcx                          # 29607
	{load} xor r14, rax                          # 29610
	#   a2 = bx2 ^ (~bx3 & bx4);   [bx3=rcx bx4=r8 bx2=rdx]
	{load} mov rdi, rcx                          # 29613
	not rdi                                      # 29616
	{load} and rdi, r8                           # 29619
	{load} xor rdx, rdi                          # 29622
	#   a3 = bx3 ^ (~bx4 & bx0);   [bx4=r8 bx0=rbx bx3=rcx]
	{load} mov rdi, r8                           # 29625
	not rdi                                      # 29628
	{load} and rdi, rbx                          # 29631
	{load} xor rcx, rdi                          # 29634
	#   a4 = bx4 ^ (~bx0 & bx1);   [bx0=rbx bx1=rax bx4=r8]
	not rbx                                      # 29637
	{load} and rbx, rax                          # 29640
	{load} xor r8, rbx                           # 29643
	#   uint64_t bx5 = rotl64(e3 ^ dx3, 28);   [dx3=r12]
	mov rax, qword ptr [r15 + 224]               # 29646 e3
	{load} xor rax, r12                          # 29653
	rol rax, 28                                  # 29656
	#   uint64_t bx6 = rotl64(e9 ^ dx4, 20);   [dx4=rsi]
	mov rdi, qword ptr [r15 + 24]                # 29660 e9
	{load} xor rdi, rsi                          # 29664
	rol rdi, 20                                  # 29667
	#   uint64_t bx7 = rotl64(e10 ^ dx0, 3);   [dx0=r13]
	mov rbx, qword ptr [r15 + 264]               # 29671 e10
	{load} xor rbx, r13                          # 29678
	rol rbx, 3                                   # 29681
	#   uint64_t bx8 = rotl64(e16 ^ dx1, 45);   [dx1=r11]
	mov qword ptr [r15], r8                      # 29685 a4
	mov r8, qword ptr [r15 + 312]                # 29688 e16
	{load} xor r8, r11                           # 29695
	rol r8, 45                                   # 29698
	#   uint64_t bx9 = rotl64(e22 ^ dx2, 61);   [dx2=r10]
	mov qword ptr [r15 + 40], rcx                # 29702 a3
	mov rcx, qword ptr [r15 + 296]               # 29706 e22
	{load} xor rcx, r10                          # 29713
	rol rcx, 61                                  # 29716
	#   a5 = bx5 ^ (~bx6 & bx7);   [bx6=rdi bx7=rbx bx5=rax]
	mov qword ptr [r15 + 88], rdx                # 29720 a2
	{load} mov rdx, rdi                          # 29724
	not rdx                                      # 29727
	{load} and rdx, rbx                          # 29730
	{load} xor rdx, rax                          # 29733
	#   a6 = bx6 ^ (~bx7 & bx8);   [bx7=rbx bx8=r8 bx6=rdi]
	mov qword ptr [r15 + 24], r14                # 29736 a1
	{load} mov r14, rbx                          # 29740
	not r14                                      # 29743
	{load} and r14, r8                           # 29746
	{load} xor r14, rdi                          # 29749
	#   a7 = bx7 ^ (~bx8 & bx9);   [bx8=r8 bx9=rcx bx7=rbx]
	mov qword ptr [r15 + 120], r14               # 29752 a6
	{load} mov r14, r8                           # 29756
	not r14                                      # 29759
	{load} and r14, rcx                          # 29762
	{load} xor rbx, r14                          # 29765
	#   a8 = bx8 ^ (~bx9 & bx5);   [bx9=rcx bx5=rax bx8=r8]
	{load} mov r14, rcx                          # 29768
	not r14                                      # 29771
	{load} and r14, rax                          # 29774
	{load} xor r8, r14                           # 29777
	#   a9 = bx9 ^ (~bx5 & bx6);   [bx5=rax bx6=rdi bx9=rcx]
	not rax                                      # 29780
	{load} and rax, rdi                          # 29783
	{load} xor rcx, rax                          # 29786
	#   uint64_t bx10 = rotl64(e1 ^ dx1, 1);   [dx1=r11]
	mov rax, qword ptr [r15 + 240]               # 29789 e1
	{load} xor rax, r11                          # 29796
	rol rax, offset one                          # 29799
	#   uint64_t bx11 = rotl64(e7 ^ dx2, 6);   [dx2=r10]
	mov rdi, qword ptr [r15 + 256]               # 29803 e7
	{load} xor rdi, r10                          # 29810
	rol rdi, 6                                   # 29813
	#   uint64_t bx12 = rotl64(e13 ^ dx3, 25);   [dx3=r12]
	mov r14, qword ptr [r15 + 288]               # 29817 e13
	{load} xor r14, r12                          # 29824
	rol r14, 25                                  # 29827
	#   uint64_t bx13 = rotl64(e19 ^ dx4, 8);   [dx4=rsi]
	mov qword ptr [r15 + 16], rcx                # 29831 a9
	mov rcx, qword ptr [r15 + 248]               # 29835 e19
	{load} xor rcx, rsi                          # 29842
	rol rcx, 8                                   # 29845
	#   uint64_t bx14 = rotl64(e20 ^ dx0, 18);   [dx0=r13]
	mov qword ptr [r15 + 48], r8                 # 29849 a8
	mov r8, qword ptr [r15 + 352]                # 29853 e20
	{load} xor r8, r13                           # 29860
	rol r8, 18                                   # 29863
	#   a10 = bx10 ^ (~bx11 & bx12);   [bx11=rdi bx12=r14 bx10=rax]
	mov qword ptr [r15 + 128], rbx               # 29867 a7
	{load} mov rbx, rdi                          # 29874
	not rbx                                      # 29877
	{load} and rbx, r14                          # 29880
	{load} xor rbx, rax                          # 29883
	#   a11 = bx11 ^ (~bx12 & bx13);   [bx12=r14 bx13=rcx bx11=rdi]
	mov qword ptr [r15 + 136], rbx               # 29886 a10
	{load} mov rbx, r14                          # 29893
	not rbx                                      # 29896
	{load} and rbx, rcx                          # 29899
	{load} xor rbx, rdi                          # 29902
	#   a12 = bx12 ^ (~bx13 & bx14);   [bx13=rcx bx14=r8 bx12=r14]
	mov qword ptr [r15 + 144], rbx               # 29905 a11
	{load} mov rbx, rcx                          # 29912
	not rbx                                      # 29915
	{load} and rbx, r8                           # 29918
	{load} xor r14, rbx                          # 29921
	#   a13 = bx13 ^ (~bx14 & bx10);   [bx14=r8 bx10=rax bx13=rcx]
	{load} mov rbx, r8                           # 29924
	not rbx                                      # 29927
	{load} and rbx, rax                          # 29930
	{load} xor rcx, rbx                          # 29933
	#   a14 = bx14 ^ (~bx10 & bx11);   [bx10=rax bx11=rdi bx14=r8]
	not rax                                      # 29936
	{load} and rax, rdi                          # 29939
	{load} xor r8, rax                           # 29942
	#   uint64_t bx15 = rotl64(e4 ^ dx4, 27);   [dx4=rsi]
	mov rax, qword ptr [r15 + 216]               # 29945 e4
	{load} xor rax, rsi                          # 29952
	rol rax, 27                                  # 29955
	#   uint64_t bx16 = rotl64(e5 ^ dx0, 36);   [dx0=r13]
	mov rdi, qword ptr [r15 + 344]               # 29959 e5
	{load} xor rdi, r13                          # 29966
	rol rdi, 36                                  # 29969
	#   uint64_t bx17 = rotl64(e11 ^ dx1, 10);   [dx1=r11]
	mov rbx, qword ptr [r15 + 272]               # 29973 e11
	{load} xor rbx, r11                          # 29980
	rol rbx, 10                                  # 29983
	#   uint64_t bx18 = rotl64(e17 ^ dx2, 15);   [dx2=r10]
	mov qword ptr [r15 + 32], r8                 # 29987 a14
	mov r8, qword ptr [r15 + 336]                # 29991 e17
	{load} xor r8, r10                           # 29998
	rol r8, 15                                   # 30001
	#   uint64_t bx19 = rotl64(e23 ^ dx3, 56);   [dx3=r12]
	mov qword ptr [r15 + 216], rcx               # 30005 a13
	mov rcx, qword ptr [r15 + 328]               # 30012 e23
	{load} xor rcx, r12                          # 30019
	rol rcx, 56                                  # 30022
	#   a15 = bx15 ^ (~bx16 & bx17);   [bx16=rdi bx17=rbx bx15=rax]
	mov qword ptr [r15 + 80], r14                # 30026 a12
	{load} mov r14, rdi                          # 30030
	not r14                                      # 30033
	{load} and r14, rbx                          # 30036
	{load} xor r14, rax                          # 30039
	#   a16 = bx16 ^ (~bx17 & bx18);   [bx17=rbx bx18=r8 bx16=rdi]
	mov qword ptr [r15 + 152], r14               # 30042 a15
	{load} mov r14, rbx                          # 30049
	not r14                                      # 30052
	{load} and r14, r8                           # 30055
	{load} xor r14, rdi                          # 30058
	#   a17 = bx17 ^ (~bx18 & bx19);   [bx18=r8 bx19=rcx bx17=rbx]
	mov qword ptr [r15 + 160], r14               # 30061 a16
	{load} mov r14, r8                           # 30068
	not r14                                      # 30071
	{load} and r14, rcx                          # 30074
	{load} xor rbx, r14                          # 30077
	#   a18 = bx18 ^ (~bx19 & bx15);   [bx19=rcx bx15=rax bx18=r8]
	{load} mov r14, rcx                          # 30080
	not r14                                      # 30083
	{load} and r14, rax                          # 30086
	{load} xor r8, r14                           # 30089
	#   a19 = bx19 ^ (~bx15 & bx16);   [bx15=rax bx16=rdi bx19=rcx]
	not rax                                      # 30092
	{load} and rax, rdi                          # 30095
	{load} xor rcx, rax                          # 30098
	#   uint64_t bx20 = rotl64(e2 ^ dx2, 62);   [dx2=r10]
	xor r10, qword ptr [r15 + 232]               # 30101 e2
	rol r10, 62                                  # 30108
	#   uint64_t bx21 = rotl64(e8 ^ dx3, 55);   [dx3=r12]
	xor r12, qword ptr [r15 + 200]               # 30112 e8
	rol r12, 55                                  # 30119
	#   uint64_t bx22 = rotl64(e14 ^ dx4, 39);   [dx4=rsi]
	xor rsi, qword ptr [r15 + 280]               # 30123 e14
	rol rsi, 39                                  # 30130
	#   uint64_t bx23 = rotl64(e15 ^ dx0, 41);   [dx0=r13]
	xor r13, qword ptr [r15 + 304]               # 30134 e15
	rol r13, 41                                  # 30141
	#   uint64_t bx24 = rotl64(e21 ^ dx1, 2);   [dx1=r11]
	xor r11, qword ptr [r15 + 320]               # 30145 e21
	rol r11, 2                                   # 30152
	#   a20 = bx20 ^ (~bx21 & bx22);   [bx21=r12 bx22=rsi bx20=r10]
	{load} mov rax, r12                          # 30156
	not rax                                      # 30159
	{load} and rax, rsi                          # 30162
	{load} xor rax, r10                          # 30165
	#   a21 = bx21 ^ (~bx22 & bx23);   [bx22=rsi bx23=r13 bx21=r12]
	{load} mov rdi, rsi                          # 30168
	not rdi                                      # 30171
	{load} and rdi, r13                          # 30174
	{load} xor rdi, r12                          # 30177
	#   a22 = bx22 ^ (~bx23 & bx24);   [bx23=r13 bx24=r11 bx22=rsi]
	{load} mov r14, r13                          # 30180
	not r14                                      # 30183
	{load} and r14, r11                          # 30186
	{load} xor rsi, r14                          # 30189
	#   a23 = bx23 ^ (~bx24 & bx20);   [bx24=r11 bx20=r10 bx23=r13]
	{load} mov r14, r11                          # 30192
	not r14                                      # 30195
	{load} and r14, r10                          # 30198
	{load} xor r13, r14                          # 30201
	#   a24 = bx24 ^ (~bx20 & bx21);   [bx20=r10 bx21=r12 bx24=r11]
	not r10                                      # 30204
	{load} and r10, r12                          # 30207
	{load} xor r11, r10                          # 30210
	# }   [r=xmm15]
	movq xmm15, qword ptr [r15 + 208]            # 30213 r
	movq r10, xmm15                              # 30222
	add r10, 1                                   # 30227
	mov qword ptr [r15 + 104], r9                # 30231 a0
	mov qword ptr [r15 + 112], rdx               # 30235 a5
	mov qword ptr [r15 + 56], rbx                # 30239 a17
	mov qword ptr [r15 + 64], r8                 # 30243 a18
	mov qword ptr [r15 + 72], rcx                # 30247 a19
	mov qword ptr [r15 + 168], rax               # 30251 a20
	mov qword ptr [r15 + 176], rdi               # 30258 a21
	mov qword ptr [r15 + 96], rsi                # 30265 a22
	mov qword ptr [r15 + 184], r13               # 30269 a23
	mov qword ptr [r15 + 192], r11               # 30276 a24
	mov rcx, qword ptr [r15 + 24]                # 30283 a1
	mov r14, qword ptr [r15 + 216]               # 30287 a13
	{load} mov r13, r10                          # 30294
	cmp r10, 12                                  # 30297
	jb .L28378                                   # 30301
	# a[0] = a0;   [a0=r9]
	movq xmm15, qword ptr [r15 + 8]              # 30307 a
	movq r10, xmm15                              # 30313
	mov qword ptr [r10], r9                      # 30318 a
	# a[1] = a1;   [a=r10 a1=rcx]
	mov qword ptr [r10 + 8], rcx                 # 30321 a+8
	# a[2] = a2;   [a=r10]
	mov rcx, qword ptr [r15 + 88]                # 30325 a2
	mov qword ptr [r10 + 16], rcx                # 30329 a+16
	# a[3] = a3;   [a=r10]
	mov rcx, qword ptr [r15 + 40]                # 30333 a3
	mov qword ptr [r10 + 24], rcx                # 30337 a+24
	# a[4] = a4;   [a=r10]
	mov rcx, qword ptr [r15]                     # 30341 a4
	mov qword ptr [r10 + 32], rcx                # 30344 a+32
	# a[5] = a5;   [a=r10 a5=rdx]
	mov qword ptr [r10 + 40], rdx                # 30348 a+40
	# a[6] = a6;   [a=r10]
	mov rdx, qword ptr [r15 + 120]               # 30352 a6
	mov qword ptr [r10 + 48], rdx                # 30356 a+48
	# a[7] = a7;   [a=r10]
	mov rdx, qword ptr [r15 + 128]               # 30360 a7
	mov qword ptr [r10 + 56], rdx                # 30367 a+56
	# a[8] = a8;   [a=r10]
	mov rdx, qword ptr [r15 + 48]                # 30371 a8
	mov qword ptr [r10 + 64], rdx                # 30375 a+64
	# a[9] = a9;   [a=r10]
	mov rdx, qword ptr [r15 + 16]                # 30379 a9
	mov qword ptr [r10 + 72], rdx                # 30383 a+72
	# a[10] = a10;   [a=r10]
	mov rdx, qword ptr [r15 + 136]               # 30387 a10
	mov qword ptr [r10 + 80], rdx                # 30394 a+80
	# a[11] = a11;   [a=r10]
	mov rdx, qword ptr [r15 + 144]               # 30398 a11
	mov qword ptr [r10 + 88], rdx                # 30405 a+88
	# a[12] = a12;   [a=r10]
	mov rdx, qword ptr [r15 + 80]                # 30409 a12
	mov qword ptr [r10 + 96], rdx                # 30413 a+96
	# a[13] = a13;   [a=r10 a13=r14]
	mov qword ptr [r10 + 104], r14               # 30417 a+104
	# a[14] = a14;   [a=r10]
	mov rdx, qword ptr [r15 + 32]                # 30421 a14
	mov qword ptr [r10 + 112], rdx               # 30425 a+112
	# a[15] = a15;   [a=r10]
	mov rdx, qword ptr [r15 + 152]               # 30429 a15
	mov qword ptr [r10 + 120], rdx               # 30436 a+120
	# a[16] = a16;   [a=r10]
	mov rdx, qword ptr [r15 + 160]               # 30440 a16
	mov qword ptr [r10 + 128], rdx               # 30447 a+128
	# a[17] = a17;   [a=r10 a17=rbx]
	mov qword ptr [r10 + 136], rbx               # 30454 a+136
	# a[18] = a18;   [a=r10 a18=r8]
	mov qword ptr [r10 + 144], r8                # 30461 a+144
	# a[19] = a19;   [a=r10]
	mov rdx, qword ptr [r15 + 72]                # 30468 a19
	mov qword ptr [r10 + 152], rdx               # 30472 a+152
	# a[20] = a20;   [a=r10 a20=rax]
	mov qword ptr [r10 + 160], rax               # 30479 a+160
	# a[21] = a21;   [a=r10 a21=rdi]
	mov qword ptr [r10 + 168], rdi               # 30486 a+168
	# a[22] = a22;   [a=r10 a22=rsi]
	mov qword ptr [r10 + 176], rsi               # 30493 a+176
	# a[23] = a23;   [a=r10]
	mov rax, qword ptr [r15 + 184]               # 30500 a23
	mov qword ptr [r10 + 184], rax               # 30507 a+184
	# a[24] = a24;   [a=r10 a24=r11]
	mov qword ptr [r10 + 192], r11               # 30514 a+192
	{load} xor eax, eax                          # 30521
	ret                                          # 30523
	.fill 20, 1, 204

	.globl mldsa_keygen
mldsa_keygen:
	endbr64                                      # 30544
	push r15                                     # 30548
	push rbx                                     # 30550
	push r12                                     # 30551
	push r13                                     # 30553
	push r14                                     # 30555
	push rsi                                     # 30557
	{load} mov r15, rsi                          # 30558
	mov qword ptr [r15], rdi                     # 30561
	mov qword ptr [r15 + 8], rdx                 # 30564
	mov qword ptr [r15 + 16], rcx                # 30568
	mov qword ptr [r15 + 24], r8                 # 30572
	mov qword ptr [r15 + 32], r9                 # 30576
	mov rax, qword ptr [rsp + 56]                # 30580
	mov qword ptr [r15 + 40], rax                # 30585
	mov rax, qword ptr [rsp + 64]                # 30589
	mov qword ptr [r15 + 48], rax                # 30594
	mov rax, qword ptr [rsp + 72]                # 30598
	mov qword ptr [r15 + 56], rax                # 30603
	call m_keygen                                # 30607
	pop rsi                                      # 30612
	lea rdi, [rsi + 65536]                       # 30613
	lea rdi, [rdi + 2416]                        # 30620
	pxor xmm0, xmm0                              # 30627
	{load} cmp rsi, rdi                          # 30631
	jae .L30649                                  # 30634
.L30636:
	movdqu xmmword ptr [rsi], xmm0               # 30636
	lea rsi, [rsi + 16]                          # 30640
	{load} cmp rsi, rdi                          # 30644
	jb .L30636                                   # 30647
.L30649:
	pop r14                                      # 30649
	pop r13                                      # 30651
	pop r12                                      # 30653
	pop rbx                                      # 30655
	pop r15                                      # 30656
	{load} xor eax, eax                          # 30658
	{load} xor ecx, ecx                          # 30660
	{load} xor edx, edx                          # 30662
	{load} xor esi, esi                          # 30664
	{load} xor edi, edi                          # 30666
	{load} xor r8d, r8d                          # 30668
	{load} xor r9d, r9d                          # 30671
	{load} xor r10d, r10d                        # 30674
	{load} xor r11d, r11d                        # 30677
	pxor xmm0, xmm0                              # 30680
	pxor xmm1, xmm1                              # 30684
	pxor xmm2, xmm2                              # 30688
	pxor xmm3, xmm3                              # 30692
	pxor xmm4, xmm4                              # 30696
	pxor xmm5, xmm5                              # 30700
	pxor xmm6, xmm6                              # 30704
	pxor xmm7, xmm7                              # 30708
	pxor xmm8, xmm8                              # 30712
	pxor xmm9, xmm9                              # 30717
	pxor xmm10, xmm10                            # 30722
	pxor xmm11, xmm11                            # 30727
	pxor xmm12, xmm12                            # 30732
	pxor xmm13, xmm13                            # 30737
	pxor xmm14, xmm14                            # 30742
	pxor xmm15, xmm15                            # 30747
	mov edi, 2094                                # 30752
.L30757:
	push rax                                     # 30757
	lea rdi, [rdi - 1]                           # 30758
	cmp rdi, 0                                   # 30762
	jne .L30757                                  # 30766
	lea rsp, [rsp + 16384]                       # 30768
	lea rsp, [rsp + 368]                         # 30776
	cmp rax, 0                                   # 30784
	ret                                          # 30788
	.fill 27, 1, 204

	.globl mldsa_sign
mldsa_sign:
	endbr64                                      # 30816
	push r15                                     # 30820
	push rbx                                     # 30822
	push r12                                     # 30823
	push r13                                     # 30825
	push r14                                     # 30827
	push rsi                                     # 30829
	{load} mov r15, rsi                          # 30830
	mov qword ptr [r15], rdi                     # 30833
	mov qword ptr [r15 + 8], rdx                 # 30836
	mov qword ptr [r15 + 16], rcx                # 30840
	mov qword ptr [r15 + 24], r8                 # 30844
	mov qword ptr [r15 + 32], r9                 # 30848
	mov rax, qword ptr [rsp + 56]                # 30852
	mov qword ptr [r15 + 40], rax                # 30857
	mov rax, qword ptr [rsp + 64]                # 30861
	mov qword ptr [r15 + 48], rax                # 30866
	mov rax, qword ptr [rsp + 72]                # 30870
	mov qword ptr [r15 + 56], rax                # 30875
	call m_sign                                  # 30879
	pop rsi                                      # 30884
	lea rdi, [rsi + 77824]                       # 30885
	lea rdi, [rdi + 1632]                        # 30892
	pxor xmm0, xmm0                              # 30899
	{load} cmp rsi, rdi                          # 30903
	jae .L30921                                  # 30906
.L30908:
	movdqu xmmword ptr [rsi], xmm0               # 30908
	lea rsi, [rsi + 16]                          # 30912
	{load} cmp rsi, rdi                          # 30916
	jb .L30908                                   # 30919
.L30921:
	pop r14                                      # 30921
	pop r13                                      # 30923
	pop r12                                      # 30925
	pop rbx                                      # 30927
	pop r15                                      # 30928
	{load} xor eax, eax                          # 30930
	{load} xor ecx, ecx                          # 30932
	{load} xor edx, edx                          # 30934
	{load} xor esi, esi                          # 30936
	{load} xor edi, edi                          # 30938
	{load} xor r8d, r8d                          # 30940
	{load} xor r9d, r9d                          # 30943
	{load} xor r10d, r10d                        # 30946
	{load} xor r11d, r11d                        # 30949
	pxor xmm0, xmm0                              # 30952
	pxor xmm1, xmm1                              # 30956
	pxor xmm2, xmm2                              # 30960
	pxor xmm3, xmm3                              # 30964
	pxor xmm4, xmm4                              # 30968
	pxor xmm5, xmm5                              # 30972
	pxor xmm6, xmm6                              # 30976
	pxor xmm7, xmm7                              # 30980
	pxor xmm8, xmm8                              # 30984
	pxor xmm9, xmm9                              # 30989
	pxor xmm10, xmm10                            # 30994
	pxor xmm11, xmm11                            # 30999
	pxor xmm12, xmm12                            # 31004
	pxor xmm13, xmm13                            # 31009
	pxor xmm14, xmm14                            # 31014
	pxor xmm15, xmm15                            # 31019
	mov edi, 2094                                # 31024
.L31029:
	push rax                                     # 31029
	lea rdi, [rdi - 1]                           # 31030
	cmp rdi, 0                                   # 31034
	jne .L31029                                  # 31038
	lea rsp, [rsp + 16384]                       # 31040
	lea rsp, [rsp + 368]                         # 31048
	cmp rax, 0                                   # 31056
	ret                                          # 31060
	.fill 27, 1, 204

	.globl mldsa_sign_mu
mldsa_sign_mu:
	endbr64                                      # 31088
	push r15                                     # 31092
	push rbx                                     # 31094
	push r12                                     # 31095
	push r13                                     # 31097
	push r14                                     # 31099
	push rsi                                     # 31101
	{load} mov r15, rsi                          # 31102
	mov qword ptr [r15], rdi                     # 31105
	mov qword ptr [r15 + 8], rdx                 # 31108
	mov qword ptr [r15 + 16], rcx                # 31112
	mov qword ptr [r15 + 24], r8                 # 31116
	mov qword ptr [r15 + 32], r9                 # 31120
	mov rax, qword ptr [rsp + 56]                # 31124
	mov qword ptr [r15 + 40], rax                # 31129
	mov rax, qword ptr [rsp + 64]                # 31133
	mov qword ptr [r15 + 48], rax                # 31138
	mov rax, qword ptr [rsp + 72]                # 31142
	mov qword ptr [r15 + 56], rax                # 31147
	call m_sign_mu                               # 31151
	pop rsi                                      # 31156
	lea rdi, [rsi + 77824]                       # 31157
	lea rdi, [rdi + 1632]                        # 31164
	pxor xmm0, xmm0                              # 31171
	{load} cmp rsi, rdi                          # 31175
	jae .L31193                                  # 31178
.L31180:
	movdqu xmmword ptr [rsi], xmm0               # 31180
	lea rsi, [rsi + 16]                          # 31184
	{load} cmp rsi, rdi                          # 31188
	jb .L31180                                   # 31191
.L31193:
	pop r14                                      # 31193
	pop r13                                      # 31195
	pop r12                                      # 31197
	pop rbx                                      # 31199
	pop r15                                      # 31200
	{load} xor eax, eax                          # 31202
	{load} xor ecx, ecx                          # 31204
	{load} xor edx, edx                          # 31206
	{load} xor esi, esi                          # 31208
	{load} xor edi, edi                          # 31210
	{load} xor r8d, r8d                          # 31212
	{load} xor r9d, r9d                          # 31215
	{load} xor r10d, r10d                        # 31218
	{load} xor r11d, r11d                        # 31221
	pxor xmm0, xmm0                              # 31224
	pxor xmm1, xmm1                              # 31228
	pxor xmm2, xmm2                              # 31232
	pxor xmm3, xmm3                              # 31236
	pxor xmm4, xmm4                              # 31240
	pxor xmm5, xmm5                              # 31244
	pxor xmm6, xmm6                              # 31248
	pxor xmm7, xmm7                              # 31252
	pxor xmm8, xmm8                              # 31256
	pxor xmm9, xmm9                              # 31261
	pxor xmm10, xmm10                            # 31266
	pxor xmm11, xmm11                            # 31271
	pxor xmm12, xmm12                            # 31276
	pxor xmm13, xmm13                            # 31281
	pxor xmm14, xmm14                            # 31286
	pxor xmm15, xmm15                            # 31291
	mov edi, 2094                                # 31296
.L31301:
	push rax                                     # 31301
	lea rdi, [rdi - 1]                           # 31302
	cmp rdi, 0                                   # 31306
	jne .L31301                                  # 31310
	lea rsp, [rsp + 16384]                       # 31312
	lea rsp, [rsp + 368]                         # 31320
	cmp rax, 0                                   # 31328
	ret                                          # 31332
	.fill 27, 1, 204

	.globl mldsa_quick
mldsa_quick:
	endbr64                                      # 31360
	push r15                                     # 31364
	push rbx                                     # 31366
	push r12                                     # 31367
	push r13                                     # 31369
	push r14                                     # 31371
	push rsi                                     # 31373
	{load} mov r15, rsi                          # 31374
	mov qword ptr [r15], rdi                     # 31377
	mov qword ptr [r15 + 8], rdx                 # 31380
	mov qword ptr [r15 + 16], rcx                # 31384
	mov qword ptr [r15 + 24], r8                 # 31388
	mov qword ptr [r15 + 32], r9                 # 31392
	mov rax, qword ptr [rsp + 56]                # 31396
	mov qword ptr [r15 + 40], rax                # 31401
	mov rax, qword ptr [rsp + 64]                # 31405
	mov qword ptr [r15 + 48], rax                # 31410
	mov rax, qword ptr [rsp + 72]                # 31414
	mov qword ptr [r15 + 56], rax                # 31419
	call m_quick                                 # 31423
	pop rsi                                      # 31428
	lea rdi, [rsi + 77824]                       # 31429
	lea rdi, [rdi + 1632]                        # 31436
	pxor xmm0, xmm0                              # 31443
	{load} cmp rsi, rdi                          # 31447
	jae .L31465                                  # 31450
.L31452:
	movdqu xmmword ptr [rsi], xmm0               # 31452
	lea rsi, [rsi + 16]                          # 31456
	{load} cmp rsi, rdi                          # 31460
	jb .L31452                                   # 31463
.L31465:
	pop r14                                      # 31465
	pop r13                                      # 31467
	pop r12                                      # 31469
	pop rbx                                      # 31471
	pop r15                                      # 31472
	{load} xor eax, eax                          # 31474
	{load} xor ecx, ecx                          # 31476
	{load} xor edx, edx                          # 31478
	{load} xor esi, esi                          # 31480
	{load} xor edi, edi                          # 31482
	{load} xor r8d, r8d                          # 31484
	{load} xor r9d, r9d                          # 31487
	{load} xor r10d, r10d                        # 31490
	{load} xor r11d, r11d                        # 31493
	pxor xmm0, xmm0                              # 31496
	pxor xmm1, xmm1                              # 31500
	pxor xmm2, xmm2                              # 31504
	pxor xmm3, xmm3                              # 31508
	pxor xmm4, xmm4                              # 31512
	pxor xmm5, xmm5                              # 31516
	pxor xmm6, xmm6                              # 31520
	pxor xmm7, xmm7                              # 31524
	pxor xmm8, xmm8                              # 31528
	pxor xmm9, xmm9                              # 31533
	pxor xmm10, xmm10                            # 31538
	pxor xmm11, xmm11                            # 31543
	pxor xmm12, xmm12                            # 31548
	pxor xmm13, xmm13                            # 31553
	pxor xmm14, xmm14                            # 31558
	pxor xmm15, xmm15                            # 31563
	mov edi, 2094                                # 31568
.L31573:
	push rax                                     # 31573
	lea rdi, [rdi - 1]                           # 31574
	cmp rdi, 0                                   # 31578
	jne .L31573                                  # 31582
	lea rsp, [rsp + 16384]                       # 31584
	lea rsp, [rsp + 368]                         # 31592
	cmp rax, 0                                   # 31600
	ret                                          # 31604
	.fill 27, 1, 204

	.globl mldsa_quick_mu
mldsa_quick_mu:
	endbr64                                      # 31632
	push r15                                     # 31636
	push rbx                                     # 31638
	push r12                                     # 31639
	push r13                                     # 31641
	push r14                                     # 31643
	push rsi                                     # 31645
	{load} mov r15, rsi                          # 31646
	mov qword ptr [r15], rdi                     # 31649
	mov qword ptr [r15 + 8], rdx                 # 31652
	mov qword ptr [r15 + 16], rcx                # 31656
	mov qword ptr [r15 + 24], r8                 # 31660
	mov qword ptr [r15 + 32], r9                 # 31664
	mov rax, qword ptr [rsp + 56]                # 31668
	mov qword ptr [r15 + 40], rax                # 31673
	mov rax, qword ptr [rsp + 64]                # 31677
	mov qword ptr [r15 + 48], rax                # 31682
	mov rax, qword ptr [rsp + 72]                # 31686
	mov qword ptr [r15 + 56], rax                # 31691
	call m_quick_mu                              # 31695
	pop rsi                                      # 31700
	lea rdi, [rsi + 77824]                       # 31701
	lea rdi, [rdi + 1632]                        # 31708
	pxor xmm0, xmm0                              # 31715
	{load} cmp rsi, rdi                          # 31719
	jae .L31737                                  # 31722
.L31724:
	movdqu xmmword ptr [rsi], xmm0               # 31724
	lea rsi, [rsi + 16]                          # 31728
	{load} cmp rsi, rdi                          # 31732
	jb .L31724                                   # 31735
.L31737:
	pop r14                                      # 31737
	pop r13                                      # 31739
	pop r12                                      # 31741
	pop rbx                                      # 31743
	pop r15                                      # 31744
	{load} xor eax, eax                          # 31746
	{load} xor ecx, ecx                          # 31748
	{load} xor edx, edx                          # 31750
	{load} xor esi, esi                          # 31752
	{load} xor edi, edi                          # 31754
	{load} xor r8d, r8d                          # 31756
	{load} xor r9d, r9d                          # 31759
	{load} xor r10d, r10d                        # 31762
	{load} xor r11d, r11d                        # 31765
	pxor xmm0, xmm0                              # 31768
	pxor xmm1, xmm1                              # 31772
	pxor xmm2, xmm2                              # 31776
	pxor xmm3, xmm3                              # 31780
	pxor xmm4, xmm4                              # 31784
	pxor xmm5, xmm5                              # 31788
	pxor xmm6, xmm6                              # 31792
	pxor xmm7, xmm7                              # 31796
	pxor xmm8, xmm8                              # 31800
	pxor xmm9, xmm9                              # 31805
	pxor xmm10, xmm10                            # 31810
	pxor xmm11, xmm11                            # 31815
	pxor xmm12, xmm12                            # 31820
	pxor xmm13, xmm13                            # 31825
	pxor xmm14, xmm14                            # 31830
	pxor xmm15, xmm15                            # 31835
	mov edi, 2094                                # 31840
.L31845:
	push rax                                     # 31845
	lea rdi, [rdi - 1]                           # 31846
	cmp rdi, 0                                   # 31850
	jne .L31845                                  # 31854
	lea rsp, [rsp + 16384]                       # 31856
	lea rsp, [rsp + 368]                         # 31864
	cmp rax, 0                                   # 31872
	ret                                          # 31876
	.fill 27, 1, 204

	.globl mldsa_verify
mldsa_verify:
	endbr64                                      # 31904
	push r15                                     # 31908
	push rbx                                     # 31910
	push r12                                     # 31911
	push r13                                     # 31913
	push r14                                     # 31915
	push rsi                                     # 31917
	{load} mov r15, rsi                          # 31918
	mov qword ptr [r15], rdi                     # 31921
	mov qword ptr [r15 + 8], rdx                 # 31924
	mov qword ptr [r15 + 16], rcx                # 31928
	mov qword ptr [r15 + 24], r8                 # 31932
	mov qword ptr [r15 + 32], r9                 # 31936
	mov rax, qword ptr [rsp + 56]                # 31940
	mov qword ptr [r15 + 40], rax                # 31945
	mov rax, qword ptr [rsp + 64]                # 31949
	mov qword ptr [r15 + 48], rax                # 31954
	mov rax, qword ptr [rsp + 72]                # 31958
	mov qword ptr [r15 + 56], rax                # 31963
	mov rax, qword ptr [rsp + 80]                # 31967
	mov qword ptr [r15 + 64], rax                # 31972
	call m_verify                                # 31976
	pop rsi                                      # 31981
	lea rdi, [rsi + 61440]                       # 31982
	lea rdi, [rdi + 2080]                        # 31989
	pxor xmm0, xmm0                              # 31996
	{load} cmp rsi, rdi                          # 32000
	jae .L32018                                  # 32003
.L32005:
	movdqu xmmword ptr [rsi], xmm0               # 32005
	lea rsi, [rsi + 16]                          # 32009
	{load} cmp rsi, rdi                          # 32013
	jb .L32005                                   # 32016
.L32018:
	pop r14                                      # 32018
	pop r13                                      # 32020
	pop r12                                      # 32022
	pop rbx                                      # 32024
	pop r15                                      # 32025
	{load} xor eax, eax                          # 32027
	{load} xor ecx, ecx                          # 32029
	{load} xor edx, edx                          # 32031
	{load} xor esi, esi                          # 32033
	{load} xor edi, edi                          # 32035
	{load} xor r8d, r8d                          # 32037
	{load} xor r9d, r9d                          # 32040
	{load} xor r10d, r10d                        # 32043
	{load} xor r11d, r11d                        # 32046
	pxor xmm0, xmm0                              # 32049
	pxor xmm1, xmm1                              # 32053
	pxor xmm2, xmm2                              # 32057
	pxor xmm3, xmm3                              # 32061
	pxor xmm4, xmm4                              # 32065
	pxor xmm5, xmm5                              # 32069
	pxor xmm6, xmm6                              # 32073
	pxor xmm7, xmm7                              # 32077
	pxor xmm8, xmm8                              # 32081
	pxor xmm9, xmm9                              # 32086
	pxor xmm10, xmm10                            # 32091
	pxor xmm11, xmm11                            # 32096
	pxor xmm12, xmm12                            # 32101
	pxor xmm13, xmm13                            # 32106
	pxor xmm14, xmm14                            # 32111
	pxor xmm15, xmm15                            # 32116
	mov edi, 2094                                # 32121
.L32126:
	push rax                                     # 32126
	lea rdi, [rdi - 1]                           # 32127
	cmp rdi, 0                                   # 32131
	jne .L32126                                  # 32135
	lea rsp, [rsp + 16384]                       # 32137
	lea rsp, [rsp + 368]                         # 32145
	cmp rax, 0                                   # 32153
	ret                                          # 32157
	.fill 18, 1, 204
	.set one, 1
