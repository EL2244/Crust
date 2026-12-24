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
# frame of 99344 bytes at r15: arguments and saved values from 0, ix from 64, x from 80, b from 208, pk from 2768, sk from 5360, A from 10256, s from 67600, t from 82960, u from 91152
m_keygen:
	pxor xmm0, xmm0                              # 1536
	lea rax, [r15 + 64]                          # 1540 &ix
	lea rdx, [r15 + 99344]                       # 1544 &next frame
.L1551:
	movdqu xmmword ptr [rax], xmm0               # 1551 zeros
	lea rax, [rax + 16]                          # 1555
	{load} cmp rax, rdx                          # 1559
	jb .L1551                                    # 1562
	# ix[0] = 8;
	mov eax, 8                                   # 1564
	mov byte ptr [r15 + 64], al                  # 1569 ix
	# ix[1] = 7;
	mov ecx, 7                                   # 1573
	mov byte ptr [r15 + 65], cl                  # 1578 ix+1
	# p_shake256_2(coins, 32, ix, 2, x, 128);
	movq xmm15, qword ptr [r15]                  # 1582 io
	movq rsi, xmm15                              # 1587
	mov qword ptr [r15 + 99344], rsi             # 1592 argument io
	movq xmm15, qword ptr [r15 + 56]             # 1599 coins
	movq rdi, xmm15                              # 1605
	mov qword ptr [r15 + 99352], rdi             # 1610 argument m0
	mov edi, 32                                  # 1617
	mov qword ptr [r15 + 99360], rdi             # 1622 argument m0_len
	lea r8, [r15 + 64]                           # 1629 &ix
	mov qword ptr [r15 + 99368], r8              # 1633 argument m1
	mov r9d, 2                                   # 1640
	mov qword ptr [r15 + 99376], r9              # 1646 argument m1_len
	lea r10, [r15 + 80]                          # 1653 &x
	mov qword ptr [r15 + 99384], r10             # 1657 argument out
	mov r11d, 128                                # 1664
	mov qword ptr [r15 + 99392], r11             # 1670 argument out_len
	lea r15, [r15 + 99344]                       # 1677
	call m_shake256_2                            # 1684
	lea r15, [r15 - 99344]                       # 1689
	# reveal(io, pk, x, 32);
	{load} xor r14d, r14d                        # 1696
.L1699:
	movzx eax, byte ptr [r15 + r14 + 80]         # 1699 x
	mov byte ptr [r15 + r14 + 2768], al          # 1705 pk
	add r14, 1                                   # 1713
	cmp r14, 32                                  # 1717
	jb .L1699                                    # 1721
	movq xmm15, qword ptr [r15]                  # 1723 io
	movq rax, xmm15                              # 1728
	mov qword ptr [r15 + 99344], rax             # 1733 argument io
	lea rdx, [r15 + 2768]                        # 1740 &pk
	mov qword ptr [r15 + 99352], rdx             # 1747 argument p
	mov ecx, 32                                  # 1754
	mov qword ptr [r15 + 99360], rcx             # 1759 argument len
	mov esi, 1                                   # 1766
	mov qword ptr [r15 + 99368], rsi             # 1771 argument word
	lea r15, [r15 + 99344]                       # 1778
	call m_out1                                  # 1785
	lea r15, [r15 - 99344]                       # 1790
	# uint64_t ok = p_expand(A, pk);
	movq xmm15, qword ptr [r15]                  # 1797 io
	movq rax, xmm15                              # 1802
	mov qword ptr [r15 + 99344], rax             # 1807 argument io
	lea rdx, [r15 + 10256]                       # 1814 &A
	mov qword ptr [r15 + 99352], rdx             # 1821 argument A
	lea rcx, [r15 + 2768]                        # 1828 &pk
	mov qword ptr [r15 + 99360], rcx             # 1835 argument rho
	lea r15, [r15 + 99344]                       # 1842
	call m_expand                                # 1849
	lea r15, [r15 - 99344]                       # 1854
	# ix[1] = 0;
	{load} xor edx, edx                          # 1861
	mov byte ptr [r15 + 65], dl                  # 1863 ix+1
	# for (uint64_t r = 0; r < 15; r++) {
	mov qword ptr [r15 + 8], rax                 # 1867 ok
	movq xmm15, qword ptr [r15]                  # 1871 io
	movq r14, xmm15                              # 1876
.L1881:
	#   ix[0] = (uint8_t)r;   [r=rdx]
	mov byte ptr [r15 + 64], dl                  # 1881 ix
	#   p_shake256_2(x + 32, 64, ix, 2, b, 512);   [io=r14]
	mov qword ptr [r15 + 16], rdx                # 1885 r
	mov qword ptr [r15 + 99344], r14             # 1889 argument io
	lea rax, [r15 + 112]                         # 1896 &x+32
	mov qword ptr [r15 + 99352], rax             # 1900 argument m0
	mov ecx, 64                                  # 1907
	mov qword ptr [r15 + 99360], rcx             # 1912 argument m0_len
	lea rsi, [r15 + 64]                          # 1919 &ix
	mov qword ptr [r15 + 99368], rsi             # 1923 argument m1
	mov edi, 2                                   # 1930
	mov qword ptr [r15 + 99376], rdi             # 1935 argument m1_len
	lea r8, [r15 + 208]                          # 1942 &b
	mov qword ptr [r15 + 99384], r8              # 1949 argument out
	mov r9d, 512                                 # 1956
	mov qword ptr [r15 + 99392], r9              # 1962 argument out_len
	lea r15, [r15 + 99344]                       # 1969
	call m_shake256_2                            # 1976
	lea r15, [r15 - 99344]                       # 1981
	#   uint64_t a = p_bounded(io, s + 256 * r, b);
	mov eax, 256                                 # 1988
	movq xmm15, qword ptr [r15 + 16]             # 1993 r
	movq rcx, xmm15                              # 1999
	imul rax, rcx                                # 2004
	lea rax, [r15 + 4*rax + 67600]               # 2008 &s
	mov qword ptr [r15 + 99352], rax             # 2016 argument a
	movq xmm15, qword ptr [r15]                  # 2023 io
	movq rax, xmm15                              # 2028
	mov qword ptr [r15 + 99344], rax             # 2033 argument io
	lea rsi, [r15 + 208]                         # 2040 &b
	mov qword ptr [r15 + 99360], rsi             # 2047 argument s
	lea r15, [r15 + 99344]                       # 2054
	call m_bounded                               # 2061
	lea r15, [r15 - 99344]                       # 2066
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
	cmp rdx, 15                                  # 2116
	jb .L1881                                    # 2120
	# if (ok == 0) {   [ok=rax]
	cmp rax, 0                                   # 2126
	jne .L2196                                   # 2130
	#   io->reply(io->ctx, pk, 0, pk, 0);   [io=r14]
	mov qword ptr [r15 + 99344], r14             # 2132 argument io
	lea rax, [r15 + 2768]                        # 2139 &pk
	mov qword ptr [r15 + 99352], rax             # 2146 argument p
	{load} xor edx, edx                          # 2153
	mov qword ptr [r15 + 99360], rdx             # 2155 argument len
	mov qword ptr [r15 + 99368], rax             # 2162 argument q
	mov qword ptr [r15 + 99376], rdx             # 2169 argument q_len
	lea r15, [r15 + 99344]                       # 2176
	call m_out2                                  # 2183
	lea r15, [r15 - 99344]                       # 2188
	#   return;
	ret                                          # 2195
.L2196:
	# p_pack(3, sk + 128, 1440, s, 3840);   [io=r14]
	mov qword ptr [r15 + 99344], r14             # 2196 argument io
	mov eax, 3                                   # 2203
	mov qword ptr [r15 + 99352], rax             # 2208 argument c
	lea rdx, [r15 + 5488]                        # 2215 &sk+128
	mov qword ptr [r15 + 99360], rdx             # 2222 argument o
	mov ecx, 1440                                # 2229
	mov qword ptr [r15 + 99368], rcx             # 2234 argument o_len
	lea rsi, [r15 + 67600]                       # 2241 &s
	mov qword ptr [r15 + 99376], rsi             # 2248 argument a
	mov edi, 3840                                # 2255
	mov qword ptr [r15 + 99384], rdi             # 2260 argument a_len
	lea r15, [r15 + 99344]                       # 2267
	call m_pack                                  # 2274
	lea r15, [r15 - 99344]                       # 2279
	# p_ffrom(2, s, 3840);
	movq xmm15, qword ptr [r15]                  # 2286 io
	movq rax, xmm15                              # 2291
	mov qword ptr [r15 + 99344], rax             # 2296 argument io
	mov edx, 2                                   # 2303
	mov qword ptr [r15 + 99352], rdx             # 2308 argument x
	lea rcx, [r15 + 67600]                       # 2315 &s
	mov qword ptr [r15 + 99360], rcx             # 2322 argument a
	mov esi, 3840                                # 2329
	mov qword ptr [r15 + 99368], rsi             # 2334 argument a_len
	lea r15, [r15 + 99344]                       # 2341
	call m_ffrom                                 # 2348
	lea r15, [r15 - 99344]                       # 2353
	# p_fabar(t, A, s);
	movq xmm15, qword ptr [r15]                  # 2360 io
	movq rax, xmm15                              # 2365
	mov qword ptr [r15 + 99344], rax             # 2370 argument io
	lea rdx, [r15 + 82960]                       # 2377 &t
	mov qword ptr [r15 + 99352], rdx             # 2384 argument w
	lea rcx, [r15 + 10256]                       # 2391 &A
	mov qword ptr [r15 + 99360], rcx             # 2398 argument A
	lea rsi, [r15 + 67600]                       # 2405 &s
	mov qword ptr [r15 + 99368], rsi             # 2412 argument y
	lea r15, [r15 + 99344]                       # 2419
	call m_fabar                                 # 2426
	lea r15, [r15 - 99344]                       # 2431
	# p_split(u, t);
	movq xmm15, qword ptr [r15]                  # 2438 io
	movq rax, xmm15                              # 2443
	mov qword ptr [r15 + 99344], rax             # 2448 argument io
	lea rdx, [r15 + 91152]                       # 2455 &u
	mov qword ptr [r15 + 99352], rdx             # 2462 argument u
	lea rcx, [r15 + 82960]                       # 2469 &t
	mov qword ptr [r15 + 99360], rcx             # 2476 argument t
	lea r15, [r15 + 99344]                       # 2483
	call m_split                                 # 2490
	lea r15, [r15 - 99344]                       # 2495
	# p_pack(10, b, 2560, u, 2048);
	movq xmm15, qword ptr [r15]                  # 2502 io
	movq rax, xmm15                              # 2507
	mov qword ptr [r15 + 99344], rax             # 2512 argument io
	mov edx, 10                                  # 2519
	mov qword ptr [r15 + 99352], rdx             # 2524 argument c
	lea rcx, [r15 + 208]                         # 2531 &b
	mov qword ptr [r15 + 99360], rcx             # 2538 argument o
	mov esi, 2560                                # 2545
	mov qword ptr [r15 + 99368], rsi             # 2550 argument o_len
	lea rdi, [r15 + 91152]                       # 2557 &u
	mov qword ptr [r15 + 99376], rdi             # 2564 argument a
	mov r8d, 2048                                # 2571
	mov qword ptr [r15 + 99384], r8              # 2577 argument a_len
	lea r15, [r15 + 99344]                       # 2584
	call m_pack                                  # 2591
	lea r15, [r15 - 99344]                       # 2596
	# reveal(io, pk + 32, b, 2560);
	{load} xor r14d, r14d                        # 2603
.L2606:
	movzx eax, byte ptr [r15 + r14 + 208]        # 2606 b
	mov byte ptr [r15 + r14 + 2800], al          # 2615 pk+32
	add r14, 1                                   # 2623
	cmp r14, 2560                                # 2627
	jb .L2606                                    # 2634
	movq xmm15, qword ptr [r15]                  # 2636 io
	movq rax, xmm15                              # 2641
	mov qword ptr [r15 + 99344], rax             # 2646 argument io
	lea rdx, [r15 + 2800]                        # 2653 &pk+32
	mov qword ptr [r15 + 99352], rdx             # 2660 argument p
	mov ecx, 2560                                # 2667
	mov qword ptr [r15 + 99360], rcx             # 2672 argument len
	mov esi, 1                                   # 2679
	mov qword ptr [r15 + 99368], rsi             # 2684 argument word
	lea r15, [r15 + 99344]                       # 2691
	call m_out1                                  # 2698
	lea r15, [r15 - 99344]                       # 2703
	# p_pack(13, sk + 1568, 3328, t, 2048);
	movq xmm15, qword ptr [r15]                  # 2710 io
	movq rax, xmm15                              # 2715
	mov qword ptr [r15 + 99344], rax             # 2720 argument io
	mov edx, 13                                  # 2727
	mov qword ptr [r15 + 99352], rdx             # 2732 argument c
	lea rcx, [r15 + 6928]                        # 2739 &sk+1568
	mov qword ptr [r15 + 99360], rcx             # 2746 argument o
	mov esi, 3328                                # 2753
	mov qword ptr [r15 + 99368], rsi             # 2758 argument o_len
	lea rdi, [r15 + 82960]                       # 2765 &t
	mov qword ptr [r15 + 99376], rdi             # 2772 argument a
	mov r8d, 2048                                # 2779
	mov qword ptr [r15 + 99384], r8              # 2785 argument a_len
	lea r15, [r15 + 99344]                       # 2792
	call m_pack                                  # 2799
	lea r15, [r15 - 99344]                       # 2804
	# p_bcopy(sk, 32, x, 32);
	movq xmm15, qword ptr [r15]                  # 2811 io
	movq rax, xmm15                              # 2816
	mov qword ptr [r15 + 99344], rax             # 2821 argument io
	lea rdx, [r15 + 5360]                        # 2828 &sk
	mov qword ptr [r15 + 99352], rdx             # 2835 argument a
	mov ecx, 32                                  # 2842
	mov qword ptr [r15 + 99360], rcx             # 2847 argument a_len
	lea rsi, [r15 + 80]                          # 2854 &x
	mov qword ptr [r15 + 99368], rsi             # 2858 argument b
	mov qword ptr [r15 + 99376], rcx             # 2865 argument b_len
	lea r15, [r15 + 99344]                       # 2872
	call m_bcopy                                 # 2879
	lea r15, [r15 - 99344]                       # 2884
	# p_bcopy(sk + 32, 32, x + 96, 32);
	movq xmm15, qword ptr [r15]                  # 2891 io
	movq rax, xmm15                              # 2896
	mov qword ptr [r15 + 99344], rax             # 2901 argument io
	lea rdx, [r15 + 5392]                        # 2908 &sk+32
	mov qword ptr [r15 + 99352], rdx             # 2915 argument a
	mov ecx, 32                                  # 2922
	mov qword ptr [r15 + 99360], rcx             # 2927 argument a_len
	lea rsi, [r15 + 176]                         # 2934 &x+96
	mov qword ptr [r15 + 99368], rsi             # 2941 argument b
	mov qword ptr [r15 + 99376], rcx             # 2948 argument b_len
	lea r15, [r15 + 99344]                       # 2955
	call m_bcopy                                 # 2962
	lea r15, [r15 - 99344]                       # 2967
	# p_shake256_1(pk, 2592, sk + 64, 64);
	movq xmm15, qword ptr [r15]                  # 2974 io
	movq rax, xmm15                              # 2979
	mov qword ptr [r15 + 99344], rax             # 2984 argument io
	lea rdx, [r15 + 2768]                        # 2991 &pk
	mov qword ptr [r15 + 99352], rdx             # 2998 argument m0
	mov ecx, 2592                                # 3005
	mov qword ptr [r15 + 99360], rcx             # 3010 argument m0_len
	lea rsi, [r15 + 5424]                        # 3017 &sk+64
	mov qword ptr [r15 + 99368], rsi             # 3024 argument out
	mov edi, 64                                  # 3031
	mov qword ptr [r15 + 99376], rdi             # 3036 argument out_len
	lea r15, [r15 + 99344]                       # 3043
	call m_shake256_1                            # 3050
	lea r15, [r15 - 99344]                       # 3055
	# io->reply(io->ctx, pk, 2592, sk, 4896);
	movq xmm15, qword ptr [r15]                  # 3062 io
	movq rax, xmm15                              # 3067
	mov qword ptr [r15 + 99344], rax             # 3072 argument io
	lea rax, [r15 + 2768]                        # 3079 &pk
	mov qword ptr [r15 + 99352], rax             # 3086 argument p
	mov edx, 2592                                # 3093
	mov qword ptr [r15 + 99360], rdx             # 3098 argument len
	lea rcx, [r15 + 5360]                        # 3105 &sk
	mov qword ptr [r15 + 99368], rcx             # 3112 argument q
	mov esi, 4896                                # 3119
	mov qword ptr [r15 + 99376], rsi             # 3124 argument q_len
	lea r15, [r15 + 99344]                       # 3131
	call m_out2                                  # 3138
	lea r15, [r15 - 99344]                       # 3143
	{load} xor eax, eax                          # 3150
	ret                                          # 3152
	.fill 15, 1, 204

# sign(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32])
# frame of 4768 bytes at r15: arguments and saved values from 0, mu from 64, sig from 128
m_sign:
	pxor xmm0, xmm0                              # 3168
	lea rax, [r15 + 64]                          # 3172 &mu
	lea rdx, [r15 + 4768]                        # 3176 &next frame
.L3183:
	movdqu xmmword ptr [rax], xmm0               # 3183 zeros
	lea rax, [rax + 16]                          # 3187
	{load} cmp rax, rdx                          # 3191
	jb .L3183                                    # 3194
	# if (priv_len != 4896 || msg_len == 0) {
	movq xmm15, qword ptr [r15 + 48]             # 3196 priv_len
	movq rax, xmm15                              # 3202
	{load} cmp rax, 4896                         # 3207
	setne al                                     # 3214
	movzx eax, al                                # 3217
	movq xmm15, qword ptr [r15 + 32]             # 3220 msg_len
	movq rcx, xmm15                              # 3226
	cmp rcx, 0                                   # 3231
	sete sil                                     # 3235
	movzx esi, sil                               # 3239
	{load} or eax, esi                           # 3243
	cmp rax, 0                                   # 3245
	je .L3325                                    # 3249
	#   io->reply(io->ctx, sig, 0, sig, 0);
	movq xmm15, qword ptr [r15]                  # 3251 io
	movq rax, xmm15                              # 3256
	mov qword ptr [r15 + 4768], rax              # 3261 argument io
	lea rax, [r15 + 128]                         # 3268 &sig
	mov qword ptr [r15 + 4776], rax              # 3275 argument p
	{load} xor ecx, ecx                          # 3282
	mov qword ptr [r15 + 4784], rcx              # 3284 argument len
	mov qword ptr [r15 + 4792], rax              # 3291 argument q
	mov qword ptr [r15 + 4800], rcx              # 3298 argument q_len
	lea r15, [r15 + 4768]                        # 3305
	call m_out2                                  # 3312
	lea r15, [r15 - 4768]                        # 3317
	#   return;
	ret                                          # 3324
.L3325:
	# p_shake256_2(priv + 64, 64, msg, msg_len, mu, 64);   [msg_len=rcx]
	movq xmm15, qword ptr [r15 + 40]             # 3325 priv
	movq rax, xmm15                              # 3331
	lea rsi, [rax + 64]                          # 3336
	mov qword ptr [r15 + 4776], rsi              # 3340 argument m0
	mov qword ptr [r15 + 4800], rcx              # 3347 argument m1_len
	movq xmm15, qword ptr [r15]                  # 3354 io
	movq rcx, xmm15                              # 3359
	mov qword ptr [r15 + 4768], rcx              # 3364 argument io
	mov esi, 64                                  # 3371
	mov qword ptr [r15 + 4784], rsi              # 3376 argument m0_len
	movq xmm15, qword ptr [r15 + 24]             # 3383 msg
	movq rdi, xmm15                              # 3389
	mov qword ptr [r15 + 4792], rdi              # 3394 argument m1
	lea rdi, [r15 + 64]                          # 3401 &mu
	mov qword ptr [r15 + 4808], rdi              # 3405 argument out
	mov qword ptr [r15 + 4816], rsi              # 3412 argument out_len
	lea r15, [r15 + 4768]                        # 3419
	call m_shake256_2                            # 3426
	lea r15, [r15 - 4768]                        # 3431
	# uint64_t ok = p_signing(io, 0, sig, priv, mu, coins);
	movq xmm15, qword ptr [r15]                  # 3438 io
	movq rax, xmm15                              # 3443
	mov qword ptr [r15 + 4768], rax              # 3448 argument io
	{load} xor edx, edx                          # 3455
	mov qword ptr [r15 + 4776], rdx              # 3457 argument quick
	lea rcx, [r15 + 128]                         # 3464 &sig
	mov qword ptr [r15 + 4784], rcx              # 3471 argument sig
	movq xmm15, qword ptr [r15 + 40]             # 3478 priv
	movq rsi, xmm15                              # 3484
	mov qword ptr [r15 + 4792], rsi              # 3489 argument sk
	lea rsi, [r15 + 64]                          # 3496 &mu
	mov qword ptr [r15 + 4800], rsi              # 3500 argument mu
	movq xmm15, qword ptr [r15 + 56]             # 3507 coins
	movq rdi, xmm15                              # 3513
	mov qword ptr [r15 + 4808], rdi              # 3518 argument rnd
	lea r15, [r15 + 4768]                        # 3525
	call m_signing                               # 3532
	lea r15, [r15 - 4768]                        # 3537
	# io->reply(io->ctx, sig, 4627 * ok, sig, 0);   [ok=rax]
	mov edx, 4627                                # 3544
	imul rdx, rax                                # 3549
	mov qword ptr [r15 + 4784], rdx              # 3553 argument len
	movq xmm15, qword ptr [r15]                  # 3560 io
	movq rax, xmm15                              # 3565
	mov qword ptr [r15 + 4768], rax              # 3570 argument io
	lea rax, [r15 + 128]                         # 3577 &sig
	mov qword ptr [r15 + 4776], rax              # 3584 argument p
	mov qword ptr [r15 + 4792], rax              # 3591 argument q
	{load} xor edx, edx                          # 3598
	mov qword ptr [r15 + 4800], rdx              # 3600 argument q_len
	lea r15, [r15 + 4768]                        # 3607
	call m_out2                                  # 3614
	lea r15, [r15 - 4768]                        # 3619
	{load} xor eax, eax                          # 3626
	ret                                          # 3628
	.fill 19, 1, 204

# sign_mu(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32])
# frame of 4768 bytes at r15: arguments and saved values from 0, mu from 64, sig from 128
m_sign_mu:
	pxor xmm0, xmm0                              # 3648
	lea rax, [r15 + 64]                          # 3652 &mu
	lea rdx, [r15 + 4768]                        # 3656 &next frame
.L3663:
	movdqu xmmword ptr [rax], xmm0               # 3663 zeros
	lea rax, [rax + 16]                          # 3667
	{load} cmp rax, rdx                          # 3671
	jb .L3663                                    # 3674
	# if (priv_len != 4896 || msg_len != 64) {
	movq xmm15, qword ptr [r15 + 48]             # 3676 priv_len
	movq rax, xmm15                              # 3682
	{load} cmp rax, 4896                         # 3687
	setne al                                     # 3694
	movzx eax, al                                # 3697
	movq xmm15, qword ptr [r15 + 32]             # 3700 msg_len
	movq rcx, xmm15                              # 3706
	cmp rcx, 64                                  # 3711
	setne sil                                    # 3715
	movzx esi, sil                               # 3719
	{load} or eax, esi                           # 3723
	cmp rax, 0                                   # 3725
	je .L3805                                    # 3729
	#   io->reply(io->ctx, sig, 0, sig, 0);
	movq xmm15, qword ptr [r15]                  # 3731 io
	movq rax, xmm15                              # 3736
	mov qword ptr [r15 + 4768], rax              # 3741 argument io
	lea rax, [r15 + 128]                         # 3748 &sig
	mov qword ptr [r15 + 4776], rax              # 3755 argument p
	{load} xor ecx, ecx                          # 3762
	mov qword ptr [r15 + 4784], rcx              # 3764 argument len
	mov qword ptr [r15 + 4792], rax              # 3771 argument q
	mov qword ptr [r15 + 4800], rcx              # 3778 argument q_len
	lea r15, [r15 + 4768]                        # 3785
	call m_out2                                  # 3792
	lea r15, [r15 - 4768]                        # 3797
	#   return;
	ret                                          # 3804
.L3805:
	# p_bcopy(mu, 64, msg, msg_len);   [msg_len=rcx]
	mov qword ptr [r15 + 4800], rcx              # 3805 argument b_len
	movq xmm15, qword ptr [r15]                  # 3812 io
	movq rax, xmm15                              # 3817
	mov qword ptr [r15 + 4768], rax              # 3822 argument io
	lea rcx, [r15 + 64]                          # 3829 &mu
	mov qword ptr [r15 + 4776], rcx              # 3833 argument a
	mov esi, 64                                  # 3840
	mov qword ptr [r15 + 4784], rsi              # 3845 argument a_len
	movq xmm15, qword ptr [r15 + 24]             # 3852 msg
	movq rdi, xmm15                              # 3858
	mov qword ptr [r15 + 4792], rdi              # 3863 argument b
	lea r15, [r15 + 4768]                        # 3870
	call m_bcopy                                 # 3877
	lea r15, [r15 - 4768]                        # 3882
	# uint64_t ok = p_signing(io, 0, sig, priv, mu, coins);
	movq xmm15, qword ptr [r15]                  # 3889 io
	movq rax, xmm15                              # 3894
	mov qword ptr [r15 + 4768], rax              # 3899 argument io
	{load} xor edx, edx                          # 3906
	mov qword ptr [r15 + 4776], rdx              # 3908 argument quick
	lea rcx, [r15 + 128]                         # 3915 &sig
	mov qword ptr [r15 + 4784], rcx              # 3922 argument sig
	movq xmm15, qword ptr [r15 + 40]             # 3929 priv
	movq rsi, xmm15                              # 3935
	mov qword ptr [r15 + 4792], rsi              # 3940 argument sk
	lea rsi, [r15 + 64]                          # 3947 &mu
	mov qword ptr [r15 + 4800], rsi              # 3951 argument mu
	movq xmm15, qword ptr [r15 + 56]             # 3958 coins
	movq rdi, xmm15                              # 3964
	mov qword ptr [r15 + 4808], rdi              # 3969 argument rnd
	lea r15, [r15 + 4768]                        # 3976
	call m_signing                               # 3983
	lea r15, [r15 - 4768]                        # 3988
	# io->reply(io->ctx, sig, 4627 * ok, sig, 0);   [ok=rax]
	mov edx, 4627                                # 3995
	imul rdx, rax                                # 4000
	mov qword ptr [r15 + 4784], rdx              # 4004 argument len
	movq xmm15, qword ptr [r15]                  # 4011 io
	movq rax, xmm15                              # 4016
	mov qword ptr [r15 + 4768], rax              # 4021 argument io
	lea rax, [r15 + 128]                         # 4028 &sig
	mov qword ptr [r15 + 4776], rax              # 4035 argument p
	mov qword ptr [r15 + 4792], rax              # 4042 argument q
	{load} xor edx, edx                          # 4049
	mov qword ptr [r15 + 4800], rdx              # 4051 argument q_len
	lea r15, [r15 + 4768]                        # 4058
	call m_out2                                  # 4065
	lea r15, [r15 - 4768]                        # 4070
	{load} xor eax, eax                          # 4077
	ret                                          # 4079
	.fill 16, 1, 204

# quick(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32])
# frame of 4768 bytes at r15: arguments and saved values from 0, mu from 64, sig from 128
m_quick:
	pxor xmm0, xmm0                              # 4096
	lea rax, [r15 + 64]                          # 4100 &mu
	lea rdx, [r15 + 4768]                        # 4104 &next frame
.L4111:
	movdqu xmmword ptr [rax], xmm0               # 4111 zeros
	lea rax, [rax + 16]                          # 4115
	{load} cmp rax, rdx                          # 4119
	jb .L4111                                    # 4122
	# if (priv_len != 4896 || msg_len == 0) {
	movq xmm15, qword ptr [r15 + 48]             # 4124 priv_len
	movq rax, xmm15                              # 4130
	{load} cmp rax, 4896                         # 4135
	setne al                                     # 4142
	movzx eax, al                                # 4145
	movq xmm15, qword ptr [r15 + 32]             # 4148 msg_len
	movq rcx, xmm15                              # 4154
	cmp rcx, 0                                   # 4159
	sete sil                                     # 4163
	movzx esi, sil                               # 4167
	{load} or eax, esi                           # 4171
	cmp rax, 0                                   # 4173
	je .L4253                                    # 4177
	#   io->reply(io->ctx, sig, 0, sig, 0);
	movq xmm15, qword ptr [r15]                  # 4179 io
	movq rax, xmm15                              # 4184
	mov qword ptr [r15 + 4768], rax              # 4189 argument io
	lea rax, [r15 + 128]                         # 4196 &sig
	mov qword ptr [r15 + 4776], rax              # 4203 argument p
	{load} xor ecx, ecx                          # 4210
	mov qword ptr [r15 + 4784], rcx              # 4212 argument len
	mov qword ptr [r15 + 4792], rax              # 4219 argument q
	mov qword ptr [r15 + 4800], rcx              # 4226 argument q_len
	lea r15, [r15 + 4768]                        # 4233
	call m_out2                                  # 4240
	lea r15, [r15 - 4768]                        # 4245
	#   return;
	ret                                          # 4252
.L4253:
	# p_shake256_2(priv + 64, 64, msg, msg_len, mu, 64);   [msg_len=rcx]
	movq xmm15, qword ptr [r15 + 40]             # 4253 priv
	movq rax, xmm15                              # 4259
	lea rsi, [rax + 64]                          # 4264
	mov qword ptr [r15 + 4776], rsi              # 4268 argument m0
	mov qword ptr [r15 + 4800], rcx              # 4275 argument m1_len
	movq xmm15, qword ptr [r15]                  # 4282 io
	movq rcx, xmm15                              # 4287
	mov qword ptr [r15 + 4768], rcx              # 4292 argument io
	mov esi, 64                                  # 4299
	mov qword ptr [r15 + 4784], rsi              # 4304 argument m0_len
	movq xmm15, qword ptr [r15 + 24]             # 4311 msg
	movq rdi, xmm15                              # 4317
	mov qword ptr [r15 + 4792], rdi              # 4322 argument m1
	lea rdi, [r15 + 64]                          # 4329 &mu
	mov qword ptr [r15 + 4808], rdi              # 4333 argument out
	mov qword ptr [r15 + 4816], rsi              # 4340 argument out_len
	lea r15, [r15 + 4768]                        # 4347
	call m_shake256_2                            # 4354
	lea r15, [r15 - 4768]                        # 4359
	# uint64_t ok = p_signing(io, 1, sig, priv, mu, coins);
	movq xmm15, qword ptr [r15]                  # 4366 io
	movq rax, xmm15                              # 4371
	mov qword ptr [r15 + 4768], rax              # 4376 argument io
	mov edx, 1                                   # 4383
	mov qword ptr [r15 + 4776], rdx              # 4388 argument quick
	lea rcx, [r15 + 128]                         # 4395 &sig
	mov qword ptr [r15 + 4784], rcx              # 4402 argument sig
	movq xmm15, qword ptr [r15 + 40]             # 4409 priv
	movq rsi, xmm15                              # 4415
	mov qword ptr [r15 + 4792], rsi              # 4420 argument sk
	lea rsi, [r15 + 64]                          # 4427 &mu
	mov qword ptr [r15 + 4800], rsi              # 4431 argument mu
	movq xmm15, qword ptr [r15 + 56]             # 4438 coins
	movq rdi, xmm15                              # 4444
	mov qword ptr [r15 + 4808], rdi              # 4449 argument rnd
	lea r15, [r15 + 4768]                        # 4456
	call m_signing                               # 4463
	lea r15, [r15 - 4768]                        # 4468
	# io->reply(io->ctx, sig, 4627 * ok, sig, 0);   [ok=rax]
	mov edx, 4627                                # 4475
	imul rdx, rax                                # 4480
	mov qword ptr [r15 + 4784], rdx              # 4484 argument len
	movq xmm15, qword ptr [r15]                  # 4491 io
	movq rax, xmm15                              # 4496
	mov qword ptr [r15 + 4768], rax              # 4501 argument io
	lea rax, [r15 + 128]                         # 4508 &sig
	mov qword ptr [r15 + 4776], rax              # 4515 argument p
	mov qword ptr [r15 + 4792], rax              # 4522 argument q
	{load} xor edx, edx                          # 4529
	mov qword ptr [r15 + 4800], rdx              # 4531 argument q_len
	lea r15, [r15 + 4768]                        # 4538
	call m_out2                                  # 4545
	lea r15, [r15 - 4768]                        # 4550
	{load} xor eax, eax                          # 4557
	ret                                          # 4559
	.fill 16, 1, 204

# quick_mu(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32])
# frame of 4768 bytes at r15: arguments and saved values from 0, mu from 64, sig from 128
m_quick_mu:
	pxor xmm0, xmm0                              # 4576
	lea rax, [r15 + 64]                          # 4580 &mu
	lea rdx, [r15 + 4768]                        # 4584 &next frame
.L4591:
	movdqu xmmword ptr [rax], xmm0               # 4591 zeros
	lea rax, [rax + 16]                          # 4595
	{load} cmp rax, rdx                          # 4599
	jb .L4591                                    # 4602
	# if (priv_len != 4896 || msg_len != 64) {
	movq xmm15, qword ptr [r15 + 48]             # 4604 priv_len
	movq rax, xmm15                              # 4610
	{load} cmp rax, 4896                         # 4615
	setne al                                     # 4622
	movzx eax, al                                # 4625
	movq xmm15, qword ptr [r15 + 32]             # 4628 msg_len
	movq rcx, xmm15                              # 4634
	cmp rcx, 64                                  # 4639
	setne sil                                    # 4643
	movzx esi, sil                               # 4647
	{load} or eax, esi                           # 4651
	cmp rax, 0                                   # 4653
	je .L4733                                    # 4657
	#   io->reply(io->ctx, sig, 0, sig, 0);
	movq xmm15, qword ptr [r15]                  # 4659 io
	movq rax, xmm15                              # 4664
	mov qword ptr [r15 + 4768], rax              # 4669 argument io
	lea rax, [r15 + 128]                         # 4676 &sig
	mov qword ptr [r15 + 4776], rax              # 4683 argument p
	{load} xor ecx, ecx                          # 4690
	mov qword ptr [r15 + 4784], rcx              # 4692 argument len
	mov qword ptr [r15 + 4792], rax              # 4699 argument q
	mov qword ptr [r15 + 4800], rcx              # 4706 argument q_len
	lea r15, [r15 + 4768]                        # 4713
	call m_out2                                  # 4720
	lea r15, [r15 - 4768]                        # 4725
	#   return;
	ret                                          # 4732
.L4733:
	# p_bcopy(mu, 64, msg, msg_len);   [msg_len=rcx]
	mov qword ptr [r15 + 4800], rcx              # 4733 argument b_len
	movq xmm15, qword ptr [r15]                  # 4740 io
	movq rax, xmm15                              # 4745
	mov qword ptr [r15 + 4768], rax              # 4750 argument io
	lea rcx, [r15 + 64]                          # 4757 &mu
	mov qword ptr [r15 + 4776], rcx              # 4761 argument a
	mov esi, 64                                  # 4768
	mov qword ptr [r15 + 4784], rsi              # 4773 argument a_len
	movq xmm15, qword ptr [r15 + 24]             # 4780 msg
	movq rdi, xmm15                              # 4786
	mov qword ptr [r15 + 4792], rdi              # 4791 argument b
	lea r15, [r15 + 4768]                        # 4798
	call m_bcopy                                 # 4805
	lea r15, [r15 - 4768]                        # 4810
	# uint64_t ok = p_signing(io, 1, sig, priv, mu, coins);
	movq xmm15, qword ptr [r15]                  # 4817 io
	movq rax, xmm15                              # 4822
	mov qword ptr [r15 + 4768], rax              # 4827 argument io
	mov edx, 1                                   # 4834
	mov qword ptr [r15 + 4776], rdx              # 4839 argument quick
	lea rcx, [r15 + 128]                         # 4846 &sig
	mov qword ptr [r15 + 4784], rcx              # 4853 argument sig
	movq xmm15, qword ptr [r15 + 40]             # 4860 priv
	movq rsi, xmm15                              # 4866
	mov qword ptr [r15 + 4792], rsi              # 4871 argument sk
	lea rsi, [r15 + 64]                          # 4878 &mu
	mov qword ptr [r15 + 4800], rsi              # 4882 argument mu
	movq xmm15, qword ptr [r15 + 56]             # 4889 coins
	movq rdi, xmm15                              # 4895
	mov qword ptr [r15 + 4808], rdi              # 4900 argument rnd
	lea r15, [r15 + 4768]                        # 4907
	call m_signing                               # 4914
	lea r15, [r15 - 4768]                        # 4919
	# io->reply(io->ctx, sig, 4627 * ok, sig, 0);   [ok=rax]
	mov edx, 4627                                # 4926
	imul rdx, rax                                # 4931
	mov qword ptr [r15 + 4784], rdx              # 4935 argument len
	movq xmm15, qword ptr [r15]                  # 4942 io
	movq rax, xmm15                              # 4947
	mov qword ptr [r15 + 4768], rax              # 4952 argument io
	lea rax, [r15 + 128]                         # 4959 &sig
	mov qword ptr [r15 + 4776], rax              # 4966 argument p
	mov qword ptr [r15 + 4792], rax              # 4973 argument q
	{load} xor edx, edx                          # 4980
	mov qword ptr [r15 + 4800], rdx              # 4982 argument q_len
	lea r15, [r15 + 4768]                        # 4989
	call m_out2                                  # 4996
	lea r15, [r15 - 4768]                        # 5001
	{load} xor eax, eax                          # 5008
	ret                                          # 5010
	.fill 29, 1, 204

# verify(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len)
# frame of 92448 bytes at r15: arguments and saved values from 0, out from 80, pk from 96, sig from 2688, h from 7328, A from 9376, tr from 66720, mu from 66784, c from 66848, z from 67872, t from 75040, w from 83232, b from 91424
m_verify:
	pxor xmm0, xmm0                              # 5040
	lea rax, [r15 + 80]                          # 5044 &out
	lea rdx, [r15 + 92448]                       # 5048 &next frame
.L5055:
	movdqu xmmword ptr [rax], xmm0               # 5055 zeros
	lea rax, [rax + 16]                          # 5059
	{load} cmp rax, rdx                          # 5063
	jb .L5055                                    # 5066
	# if (inp_len != 2592 || priv_len != 4627 || msg_len == 0) {
	movq xmm15, qword ptr [r15 + 16]             # 5068 inp_len
	movq rax, xmm15                              # 5074
	{load} cmp rax, 2592                         # 5079
	setne cl                                     # 5086
	movzx ecx, cl                                # 5089
	movq xmm15, qword ptr [r15 + 48]             # 5092 priv_len
	movq rsi, xmm15                              # 5098
	cmp rsi, 4627                                # 5103
	setne sil                                    # 5110
	movzx esi, sil                               # 5114
	{load} or ecx, esi                           # 5118
	movq xmm15, qword ptr [r15 + 32]             # 5120 msg_len
	movq rsi, xmm15                              # 5126
	cmp rsi, 0                                   # 5131
	sete dil                                     # 5135
	movzx edi, dil                               # 5139
	{load} or ecx, edi                           # 5143
	cmp rcx, 0                                   # 5145
	je .L5227                                    # 5149
	#   io->reply(io->ctx, out, 1, out, 0);
	movq xmm15, qword ptr [r15]                  # 5151 io
	movq rax, xmm15                              # 5156
	mov qword ptr [r15 + 92448], rax             # 5161 argument io
	lea rax, [r15 + 80]                          # 5168 &out
	mov qword ptr [r15 + 92456], rax             # 5172 argument p
	mov ecx, 1                                   # 5179
	mov qword ptr [r15 + 92464], rcx             # 5184 argument len
	mov qword ptr [r15 + 92472], rax             # 5191 argument q
	{load} xor esi, esi                          # 5198
	mov qword ptr [r15 + 92480], rsi             # 5200 argument q_len
	lea r15, [r15 + 92448]                       # 5207
	call m_out2                                  # 5214
	lea r15, [r15 - 92448]                       # 5219
	#   return;
	ret                                          # 5226
.L5227:
	# p_bcopy(pk, 2592, inp, inp_len);   [inp_len=rax]
	mov qword ptr [r15 + 92480], rax             # 5227 argument b_len
	movq xmm15, qword ptr [r15]                  # 5234 io
	movq rax, xmm15                              # 5239
	mov qword ptr [r15 + 92448], rax             # 5244 argument io
	lea rcx, [r15 + 96]                          # 5251 &pk
	mov qword ptr [r15 + 92456], rcx             # 5255 argument a
	mov edi, 2592                                # 5262
	mov qword ptr [r15 + 92464], rdi             # 5267 argument a_len
	movq xmm15, qword ptr [r15 + 8]              # 5274 inp
	movq r8, xmm15                               # 5280
	mov qword ptr [r15 + 92472], r8              # 5285 argument b
	lea r15, [r15 + 92448]                       # 5292
	call m_bcopy                                 # 5299
	lea r15, [r15 - 92448]                       # 5304
	# reveal(io, sig, priv, priv_len);
	{load} xor r14d, r14d                        # 5311
	movq xmm15, qword ptr [r15 + 40]             # 5314 priv
	movq r13, xmm15                              # 5320
.L5325:
	movzx eax, byte ptr [r13 + r14]              # 5325
	mov byte ptr [r15 + r14 + 2688], al          # 5331 sig
	add r14, 1                                   # 5339
	cmp r14, 4627                                # 5343
	jb .L5325                                    # 5350
	movq xmm15, qword ptr [r15]                  # 5352 io
	movq rax, xmm15                              # 5357
	mov qword ptr [r15 + 92448], rax             # 5362 argument io
	lea rdx, [r15 + 2688]                        # 5369 &sig
	mov qword ptr [r15 + 92456], rdx             # 5376 argument p
	mov ecx, 4627                                # 5383
	mov qword ptr [r15 + 92464], rcx             # 5388 argument len
	mov esi, 1                                   # 5395
	mov qword ptr [r15 + 92472], rsi             # 5400 argument word
	lea r15, [r15 + 92448]                       # 5407
	call m_out1                                  # 5414
	lea r15, [r15 - 92448]                       # 5419
	# p_unpack20(z, 1792, sig + 64, 4480);
	movq xmm15, qword ptr [r15]                  # 5426 io
	movq rax, xmm15                              # 5431
	mov qword ptr [r15 + 92448], rax             # 5436 argument io
	lea rdx, [r15 + 67872]                       # 5443 &z
	mov qword ptr [r15 + 92456], rdx             # 5450 argument a
	mov ecx, 1792                                # 5457
	mov qword ptr [r15 + 92464], rcx             # 5462 argument a_len
	lea rsi, [r15 + 2752]                        # 5469 &sig+64
	mov qword ptr [r15 + 92472], rsi             # 5476 argument o
	mov edi, 4480                                # 5483
	mov qword ptr [r15 + 92480], rdi             # 5488 argument o_len
	lea r15, [r15 + 92448]                       # 5495
	call m_unpack20                              # 5502
	lea r15, [r15 - 92448]                       # 5507
	# uint64_t ok = p_unhint(h, sig + 4544);
	movq xmm15, qword ptr [r15]                  # 5514 io
	movq rax, xmm15                              # 5519
	mov qword ptr [r15 + 92448], rax             # 5524 argument io
	lea rdx, [r15 + 7328]                        # 5531 &h
	mov qword ptr [r15 + 92456], rdx             # 5538 argument h
	lea rcx, [r15 + 7232]                        # 5545 &sig+4544
	mov qword ptr [r15 + 92464], rcx             # 5552 argument y
	lea r15, [r15 + 92448]                       # 5559
	call m_unhint                                # 5566
	lea r15, [r15 - 92448]                       # 5571
	# uint64_t vin_r = p_vin(121, 1048456, z, 1792);
	mov qword ptr [r15 + 8], rax                 # 5578 ok
	movq xmm15, qword ptr [r15]                  # 5582 io
	movq rdx, xmm15                              # 5587
	mov qword ptr [r15 + 92448], rdx             # 5592 argument io
	mov ecx, 121                                 # 5599
	mov qword ptr [r15 + 92456], rcx             # 5604 argument lo
	mov esi, 1048456                             # 5611
	mov qword ptr [r15 + 92464], rsi             # 5616 argument hi
	lea rdi, [r15 + 67872]                       # 5623 &z
	mov qword ptr [r15 + 92472], rdi             # 5630 argument a
	mov r8d, 1792                                # 5637
	mov qword ptr [r15 + 92480], r8              # 5643 argument a_len
	lea r15, [r15 + 92448]                       # 5650
	call m_vin                                   # 5657
	lea r15, [r15 - 92448]                       # 5662
	# if (ok == 0 || vin_r == 0) {   [vin_r=rax]
	movq xmm15, qword ptr [r15 + 8]              # 5669 ok
	movq rdx, xmm15                              # 5675
	cmp rdx, 0                                   # 5680
	sete dl                                      # 5684
	movzx edx, dl                                # 5687
	cmp rax, 0                                   # 5690
	sete al                                      # 5694
	movzx eax, al                                # 5697
	{load} or edx, eax                           # 5700
	cmp rdx, 0                                   # 5702
	je .L5784                                    # 5706
	#   io->reply(io->ctx, out, 1, out, 0);
	movq xmm15, qword ptr [r15]                  # 5708 io
	movq rax, xmm15                              # 5713
	mov qword ptr [r15 + 92448], rax             # 5718 argument io
	lea rax, [r15 + 80]                          # 5725 &out
	mov qword ptr [r15 + 92456], rax             # 5729 argument p
	mov edx, 1                                   # 5736
	mov qword ptr [r15 + 92464], rdx             # 5741 argument len
	mov qword ptr [r15 + 92472], rax             # 5748 argument q
	{load} xor ecx, ecx                          # 5755
	mov qword ptr [r15 + 92480], rcx             # 5757 argument q_len
	lea r15, [r15 + 92448]                       # 5764
	call m_out2                                  # 5771
	lea r15, [r15 - 92448]                       # 5776
	#   return;
	ret                                          # 5783
.L5784:
	# ok = p_expand(A, pk);
	movq xmm15, qword ptr [r15]                  # 5784 io
	movq rax, xmm15                              # 5789
	mov qword ptr [r15 + 92448], rax             # 5794 argument io
	lea rdx, [r15 + 9376]                        # 5801 &A
	mov qword ptr [r15 + 92456], rdx             # 5808 argument A
	lea rcx, [r15 + 96]                          # 5815 &pk
	mov qword ptr [r15 + 92464], rcx             # 5819 argument rho
	lea r15, [r15 + 92448]                       # 5826
	call m_expand                                # 5833
	lea r15, [r15 - 92448]                       # 5838
	# uint64_t full = p_open_ball(c, sig);
	mov qword ptr [r15 + 8], rax                 # 5845 ok
	movq xmm15, qword ptr [r15]                  # 5849 io
	movq rdx, xmm15                              # 5854
	mov qword ptr [r15 + 92448], rdx             # 5859 argument io
	lea rcx, [r15 + 66848]                       # 5866 &c
	mov qword ptr [r15 + 92456], rcx             # 5873 argument c
	lea rsi, [r15 + 2688]                        # 5880 &sig
	mov qword ptr [r15 + 92464], rsi             # 5887 argument ct
	lea r15, [r15 + 92448]                       # 5894
	call m_open_ball                             # 5901
	lea r15, [r15 - 92448]                       # 5906
	# if (ok == 0 || full == 0) {   [full=rax]
	movq xmm15, qword ptr [r15 + 8]              # 5913 ok
	movq rdx, xmm15                              # 5919
	cmp rdx, 0                                   # 5924
	sete dl                                      # 5928
	movzx edx, dl                                # 5931
	cmp rax, 0                                   # 5934
	sete al                                      # 5938
	movzx eax, al                                # 5941
	{load} or edx, eax                           # 5944
	cmp rdx, 0                                   # 5946
	je .L6028                                    # 5950
	#   io->reply(io->ctx, out, 1, out, 0);
	movq xmm15, qword ptr [r15]                  # 5952 io
	movq rax, xmm15                              # 5957
	mov qword ptr [r15 + 92448], rax             # 5962 argument io
	lea rax, [r15 + 80]                          # 5969 &out
	mov qword ptr [r15 + 92456], rax             # 5973 argument p
	mov edx, 1                                   # 5980
	mov qword ptr [r15 + 92464], rdx             # 5985 argument len
	mov qword ptr [r15 + 92472], rax             # 5992 argument q
	{load} xor ecx, ecx                          # 5999
	mov qword ptr [r15 + 92480], rcx             # 6001 argument q_len
	lea r15, [r15 + 92448]                       # 6008
	call m_out2                                  # 6015
	lea r15, [r15 - 92448]                       # 6020
	#   return;
	ret                                          # 6027
.L6028:
	# p_shake256_1(pk, 2592, tr, 64);
	movq xmm15, qword ptr [r15]                  # 6028 io
	movq rax, xmm15                              # 6033
	mov qword ptr [r15 + 92448], rax             # 6038 argument io
	lea rdx, [r15 + 96]                          # 6045 &pk
	mov qword ptr [r15 + 92456], rdx             # 6049 argument m0
	mov ecx, 2592                                # 6056
	mov qword ptr [r15 + 92464], rcx             # 6061 argument m0_len
	lea rsi, [r15 + 66720]                       # 6068 &tr
	mov qword ptr [r15 + 92472], rsi             # 6075 argument out
	mov edi, 64                                  # 6082
	mov qword ptr [r15 + 92480], rdi             # 6087 argument out_len
	lea r15, [r15 + 92448]                       # 6094
	call m_shake256_1                            # 6101
	lea r15, [r15 - 92448]                       # 6106
	# p_shake256_2(tr, 64, msg, msg_len, mu, 64);
	movq xmm15, qword ptr [r15]                  # 6113 io
	movq rax, xmm15                              # 6118
	mov qword ptr [r15 + 92448], rax             # 6123 argument io
	lea rdx, [r15 + 66720]                       # 6130 &tr
	mov qword ptr [r15 + 92456], rdx             # 6137 argument m0
	mov ecx, 64                                  # 6144
	mov qword ptr [r15 + 92464], rcx             # 6149 argument m0_len
	movq xmm15, qword ptr [r15 + 24]             # 6156 msg
	movq rsi, xmm15                              # 6162
	mov qword ptr [r15 + 92472], rsi             # 6167 argument m1
	movq xmm15, qword ptr [r15 + 32]             # 6174 msg_len
	movq rsi, xmm15                              # 6180
	mov qword ptr [r15 + 92480], rsi             # 6185 argument m1_len
	lea rsi, [r15 + 66784]                       # 6192 &mu
	mov qword ptr [r15 + 92488], rsi             # 6199 argument out
	mov qword ptr [r15 + 92496], rcx             # 6206 argument out_len
	lea r15, [r15 + 92448]                       # 6213
	call m_shake256_2                            # 6220
	lea r15, [r15 - 92448]                       # 6225
	# p_ffrom(524288, z, 1792);
	movq xmm15, qword ptr [r15]                  # 6232 io
	movq rax, xmm15                              # 6237
	mov qword ptr [r15 + 92448], rax             # 6242 argument io
	mov edx, 524288                              # 6249
	mov qword ptr [r15 + 92456], rdx             # 6254 argument x
	lea rcx, [r15 + 67872]                       # 6261 &z
	mov qword ptr [r15 + 92464], rcx             # 6268 argument a
	mov esi, 1792                                # 6275
	mov qword ptr [r15 + 92472], rsi             # 6280 argument a_len
	lea r15, [r15 + 92448]                       # 6287
	call m_ffrom                                 # 6294
	lea r15, [r15 - 92448]                       # 6299
	# p_unpack10(t, 2048, pk + 32, 2560);
	movq xmm15, qword ptr [r15]                  # 6306 io
	movq rax, xmm15                              # 6311
	mov qword ptr [r15 + 92448], rax             # 6316 argument io
	lea rdx, [r15 + 75040]                       # 6323 &t
	mov qword ptr [r15 + 92456], rdx             # 6330 argument a
	mov ecx, 2048                                # 6337
	mov qword ptr [r15 + 92464], rcx             # 6342 argument a_len
	lea rsi, [r15 + 128]                         # 6349 &pk+32
	mov qword ptr [r15 + 92472], rsi             # 6356 argument o
	mov edi, 2560                                # 6363
	mov qword ptr [r15 + 92480], rdi             # 6368 argument o_len
	lea r15, [r15 + 92448]                       # 6375
	call m_unpack10                              # 6382
	lea r15, [r15 - 92448]                       # 6387
	# for (uint64_t n = 0; n < 2048; n++) {
	{load} xor r14d, r14d                        # 6394
.L6397:
	#   t[n] = 8192 * t[n];   [n=r14]
	mov eax, dword ptr [r15 + 4*r14 + 75040]     # 6397 t
	imul eax, eax, 8192                          # 6405
	mov dword ptr [r15 + 4*r14 + 75040], eax     # 6411 t
	# }   [n=r14]
	add r14, 1                                   # 6419
	cmp r14, 2048                                # 6423
	jb .L6397                                    # 6430
	# p_fback(w, A, z, c, t);
	movq xmm15, qword ptr [r15]                  # 6432 io
	movq rax, xmm15                              # 6437
	mov qword ptr [r15 + 92448], rax             # 6442 argument io
	lea rdx, [r15 + 83232]                       # 6449 &w
	mov qword ptr [r15 + 92456], rdx             # 6456 argument w
	lea rcx, [r15 + 9376]                        # 6463 &A
	mov qword ptr [r15 + 92464], rcx             # 6470 argument A
	lea rsi, [r15 + 67872]                       # 6477 &z
	mov qword ptr [r15 + 92472], rsi             # 6484 argument z
	lea rdi, [r15 + 66848]                       # 6491 &c
	mov qword ptr [r15 + 92480], rdi             # 6498 argument c
	lea r8, [r15 + 75040]                        # 6505 &t
	mov qword ptr [r15 + 92488], r8              # 6512 argument t
	lea r15, [r15 + 92448]                       # 6519
	call m_fback                                 # 6526
	lea r15, [r15 - 92448]                       # 6531
	# for (uint64_t n = 0; n < 1024; n++) {
	{load} xor r14d, r14d                        # 6538
.L6541:
	#   uint32_t use_hint_r = p_use_hint(h[2 * n], w[2 * n]);   [n=r14]
	mov eax, 2                                   # 6541
	imul rax, r14                                # 6546
	movzx eax, byte ptr [r15 + rax + 7328]       # 6550 h
	mov edx, 2                                   # 6559
	imul rdx, r14                                # 6564
	mov edx, dword ptr [r15 + 4*rdx + 83232]     # 6568 w
	#     use_hint: uint32_t u = p_top(r);   [r=rdx]
	#       top: return (((a + 127) >> 7) * 1025 + 2097152) >> 22;   [a=rdx]
	{load} mov rcx, rdx                          # 6576
	add ecx, 127                                 # 6579
	shr ecx, 7                                   # 6582
	imul ecx, ecx, 1025                          # 6585
	add ecx, 2097152                             # 6591
	shr ecx, 22                                  # 6597
	#     use_hint: if (h == 1) {   [h=rax]
	cmp rax, 1                                   # 6600
	jne .L6625                                   # 6604
	#       use_hint: if (u * 523776 < r) {   [u=rcx r=rdx]
	imul eax, ecx, 523776                        # 6606
	{load} cmp rax, rdx                          # 6612
	jae .L6622                                   # 6615
	#         use_hint: u += 1;   [u=rcx]
	add ecx, 1                                   # 6617
	jmp .L6625                                   # 6620
.L6622:
	#       use_hint: } else {
	#         use_hint: u += 15;   [u=rcx]
	add ecx, 15                                  # 6622
.L6625:
	#     use_hint: return u & 15;   [u=rcx]
	and ecx, 15                                  # 6625
	#   uint32_t use_hint_r_2 = p_use_hint(h[2 * n + 1], w[2 * n + 1]);   [n=r14]
	mov eax, 2                                   # 6628
	imul rax, r14                                # 6633
	movzx eax, byte ptr [r15 + rax + 7329]       # 6637 h+1
	mov edx, 2                                   # 6646
	imul rdx, r14                                # 6651
	mov edx, dword ptr [r15 + 4*rdx + 83236]     # 6655 w+4
	#     use_hint: uint32_t u = p_top(r);   [r=rdx]
	#       top: return (((a + 127) >> 7) * 1025 + 2097152) >> 22;   [a=rdx]
	{load} mov rsi, rdx                          # 6663
	add esi, 127                                 # 6666
	shr esi, 7                                   # 6669
	imul esi, esi, 1025                          # 6672
	add esi, 2097152                             # 6678
	shr esi, 22                                  # 6684
	#     use_hint: if (h == 1) {   [h=rax]
	cmp rax, 1                                   # 6687
	jne .L6712                                   # 6691
	#       use_hint: if (u * 523776 < r) {   [u=rsi r=rdx]
	imul eax, esi, 523776                        # 6693
	{load} cmp rax, rdx                          # 6699
	jae .L6709                                   # 6702
	#         use_hint: u += 1;   [u=rsi]
	add esi, 1                                   # 6704
	jmp .L6712                                   # 6707
.L6709:
	#       use_hint: } else {
	#         use_hint: u += 15;   [u=rsi]
	add esi, 15                                  # 6709
.L6712:
	#     use_hint: return u & 15;   [u=rsi]
	and esi, 15                                  # 6712
	#   b[n] = (uint8_t)(use_hint_r + 16 * use_hint_r_2);   [use_hint_r_2=rsi use_hint_r=rcx n=r14]
	imul esi, esi, 16                            # 6715
	{load} add ecx, esi                          # 6718
	mov byte ptr [r15 + r14 + 91424], cl         # 6720 b
	# }   [n=r14]
	add r14, 1                                   # 6728
	cmp r14, 1024                                # 6732
	jb .L6541                                    # 6739
	# p_shake256_2(mu, 64, b, 1024, tr, 64);
	movq xmm15, qword ptr [r15]                  # 6745 io
	movq rax, xmm15                              # 6750
	mov qword ptr [r15 + 92448], rax             # 6755 argument io
	lea rdx, [r15 + 66784]                       # 6762 &mu
	mov qword ptr [r15 + 92456], rdx             # 6769 argument m0
	mov ecx, 64                                  # 6776
	mov qword ptr [r15 + 92464], rcx             # 6781 argument m0_len
	lea rsi, [r15 + 91424]                       # 6788 &b
	mov qword ptr [r15 + 92472], rsi             # 6795 argument m1
	mov edi, 1024                                # 6802
	mov qword ptr [r15 + 92480], rdi             # 6807 argument m1_len
	lea r8, [r15 + 66720]                        # 6814 &tr
	mov qword ptr [r15 + 92488], r8              # 6821 argument out
	mov qword ptr [r15 + 92496], rcx             # 6828 argument out_len
	lea r15, [r15 + 92448]                       # 6835
	call m_shake256_2                            # 6842
	lea r15, [r15 - 92448]                       # 6847
	# uint64_t same_r = p_same(tr, 64, sig, 64);
	movq xmm15, qword ptr [r15]                  # 6854 io
	movq rax, xmm15                              # 6859
	mov qword ptr [r15 + 92448], rax             # 6864 argument io
	lea rdx, [r15 + 66720]                       # 6871 &tr
	mov qword ptr [r15 + 92456], rdx             # 6878 argument a
	mov ecx, 64                                  # 6885
	mov qword ptr [r15 + 92464], rcx             # 6890 argument a_len
	lea rsi, [r15 + 2688]                        # 6897 &sig
	mov qword ptr [r15 + 92472], rsi             # 6904 argument b
	mov qword ptr [r15 + 92480], rcx             # 6911 argument b_len
	lea r15, [r15 + 92448]                       # 6918
	call m_same                                  # 6925
	lea r15, [r15 - 92448]                       # 6930
	# uint8_t same_r_2 = (uint8_t)same_r;   [same_r=rax]
	# out[0] = same_r_2;   [same_r_2=rax]
	mov byte ptr [r15 + 80], al                  # 6937 out
	# io->reply(io->ctx, out, 1, out, 0);
	movq xmm15, qword ptr [r15]                  # 6941 io
	movq rax, xmm15                              # 6946
	mov qword ptr [r15 + 92448], rax             # 6951 argument io
	lea rax, [r15 + 80]                          # 6958 &out
	mov qword ptr [r15 + 92456], rax             # 6962 argument p
	mov edx, 1                                   # 6969
	mov qword ptr [r15 + 92464], rdx             # 6974 argument len
	mov qword ptr [r15 + 92472], rax             # 6981 argument q
	{load} xor ecx, ecx                          # 6988
	mov qword ptr [r15 + 92480], rcx             # 6990 argument q_len
	lea r15, [r15 + 92448]                       # 6997
	call m_out2                                  # 7004
	lea r15, [r15 - 92448]                       # 7009
	{load} xor eax, eax                          # 7016
	ret                                          # 7018
	.fill 21, 1, 204

# same(const uint8_t *a, uint64_t a_len, const uint8_t *b, uint64_t b_len)
# frame of 48 bytes at r15: arguments and saved values from 0
m_same:
	# uint8_t d = 0;
	# for (uint64_t i = 0; i < a_len; i++) {
	{load} xor eax, eax                          # 7040
	movq xmm15, qword ptr [r15 + 16]             # 7042 a_len
	movq rdx, xmm15                              # 7048
	cmp rdx, 0                                   # 7053
	jbe .L7108                                   # 7057
	{load} xor r14d, r14d                        # 7059
	movq xmm15, qword ptr [r15 + 8]              # 7062 a
	movq r13, xmm15                              # 7068
	movq xmm15, qword ptr [r15 + 24]             # 7073 b
	movq r12, xmm15                              # 7079
.L7084:
	#   d |= (uint8_t)(a[i] ^ b[i]);   [a=r13 i=r14 b=r12 d=rax]
	movzx ecx, byte ptr [r13 + r14]              # 7084 a
	movzx esi, byte ptr [r12 + r14]              # 7090 b
	{load} xor ecx, esi                          # 7095
	{load} or eax, ecx                           # 7097
	# }   [i=r14]
	add r14, 1                                   # 7099
	{load} cmp r14, rdx                          # 7103
	jb .L7084                                    # 7106
.L7108:
	# return (uint8_t)ct_eq32(d, 0);   [d=rax]
	cmp rax, 0                                   # 7108
	sete al                                      # 7112
	movzx eax, al                                # 7115
	ret                                          # 7118
	.fill 17, 1, 204

# fback(uint32_t w[restrict 2048], const uint32_t A[14336], const uint32_t z[1792], const uint32_t c[256], const uint32_t t[2048])
# frame of 8240 bytes at r15: arguments and saved values from 0, y from 48, u from 7216
m_fback:
	pxor xmm0, xmm0                              # 7136
	lea rax, [r15 + 48]                          # 7140 &y
	lea rdx, [r15 + 8240]                        # 7144 &next frame
.L7151:
	movdqu xmmword ptr [rax], xmm0               # 7151 zeros
	lea rax, [rax + 16]                          # 7155
	{load} cmp rax, rdx                          # 7159
	jb .L7151                                    # 7162
	# p_vcopy(y, 1792, z, 1792);
	movq xmm15, qword ptr [r15]                  # 7164 io
	movq rax, xmm15                              # 7169
	mov qword ptr [r15 + 8240], rax              # 7174 argument io
	lea rcx, [r15 + 48]                          # 7181 &y
	mov qword ptr [r15 + 8248], rcx              # 7185 argument a
	mov esi, 1792                                # 7192
	mov qword ptr [r15 + 8256], rsi              # 7197 argument a_len
	movq xmm15, qword ptr [r15 + 24]             # 7204 z
	movq rdi, xmm15                              # 7210
	mov qword ptr [r15 + 8264], rdi              # 7215 argument b
	mov qword ptr [r15 + 8272], rsi              # 7222 argument b_len
	lea r15, [r15 + 8240]                        # 7229
	call m_vcopy                                 # 7236
	lea r15, [r15 - 8240]                        # 7241
	# for (uint64_t i = 0; i < 7; i++) {
	{load} xor r14d, r14d                        # 7248
	movq xmm15, qword ptr [r15]                  # 7251 io
	movq r13, xmm15                              # 7256
.L7261:
	#   p_forth(y + 256 * i);   [i=r14 io=r13]
	mov eax, 256                                 # 7261
	imul rax, r14                                # 7266
	lea rax, [r15 + 4*rax + 48]                  # 7270 &y
	mov qword ptr [r15 + 24], r14                # 7275 i
	mov qword ptr [r15 + 8240], r13              # 7279 argument io
	mov qword ptr [r15 + 8248], rax              # 7286 argument a
	lea r15, [r15 + 8240]                        # 7293
	call m_forth                                 # 7300
	lea r15, [r15 - 8240]                        # 7305
	# }
	movq xmm15, qword ptr [r15 + 24]             # 7312 i
	movq r14, xmm15                              # 7318
	add r14, 1                                   # 7323
	movq xmm15, qword ptr [r15]                  # 7327 io
	movq r13, xmm15                              # 7332
	cmp r14, 7                                   # 7337
	jb .L7261                                    # 7341
	# for (uint64_t r = 0; r < 8; r++) {
	{load} xor r14d, r14d                        # 7343
	movq xmm15, qword ptr [r15 + 40]             # 7346 t
	movq r12, xmm15                              # 7352
.L7357:
	#   p_vcopy(u, 256, t + 256 * r, 256);   [r=r14 t=r12 io=r13]
	mov eax, 256                                 # 7357
	imul rax, r14                                # 7362
	lea rax, [r12 + 4*rax]                       # 7366
	mov qword ptr [r15 + 24], r14                # 7370 r
	mov qword ptr [r15 + 8240], r13              # 7374 argument io
	mov qword ptr [r15 + 8264], rax              # 7381 argument b
	lea rax, [r15 + 7216]                        # 7388 &u
	mov qword ptr [r15 + 8248], rax              # 7395 argument a
	mov edx, 256                                 # 7402
	mov qword ptr [r15 + 8256], rdx              # 7407 argument a_len
	mov qword ptr [r15 + 8272], rdx              # 7414 argument b_len
	lea r15, [r15 + 8240]                        # 7421
	call m_vcopy                                 # 7428
	lea r15, [r15 - 8240]                        # 7433
	#   p_forth(u);
	movq xmm15, qword ptr [r15]                  # 7440 io
	movq rax, xmm15                              # 7445
	mov qword ptr [r15 + 8240], rax              # 7450 argument io
	lea rdx, [r15 + 7216]                        # 7457 &u
	mov qword ptr [r15 + 8248], rdx              # 7464 argument a
	lea r15, [r15 + 8240]                        # 7471
	call m_forth                                 # 7478
	lea r15, [r15 - 8240]                        # 7483
	#   p_frow(w + 256 * r, A + 1792 * r, y);
	mov eax, 256                                 # 7490
	movq xmm15, qword ptr [r15 + 24]             # 7495 r
	movq rdx, xmm15                              # 7501
	imul rax, rdx                                # 7506
	movq xmm15, qword ptr [r15 + 8]              # 7510 w
	movq rcx, xmm15                              # 7516
	lea rax, [rcx + 4*rax]                       # 7521
	mov esi, 1792                                # 7525
	imul rsi, rdx                                # 7530
	movq xmm15, qword ptr [r15 + 16]             # 7534 A
	movq rdi, xmm15                              # 7540
	lea rsi, [rdi + 4*rsi]                       # 7545
	mov qword ptr [r15 + 8248], rax              # 7549 argument w
	mov qword ptr [r15 + 8256], rsi              # 7556 argument A
	movq xmm15, qword ptr [r15]                  # 7563 io
	movq rax, xmm15                              # 7568
	mov qword ptr [r15 + 8240], rax              # 7573 argument io
	lea rsi, [r15 + 48]                          # 7580 &y
	mov qword ptr [r15 + 8264], rsi              # 7584 argument y
	lea r15, [r15 + 8240]                        # 7591
	call m_frow                                  # 7598
	lea r15, [r15 - 8240]                        # 7603
	#   for (uint64_t j = 0; j < 256; j++) {
	{load} xor r13d, r13d                        # 7610
	movq xmm15, qword ptr [r15 + 24]             # 7613 r
	movq r14, xmm15                              # 7619
	movq xmm15, qword ptr [r15 + 8]              # 7624 w
	movq r12, xmm15                              # 7630
	movq xmm15, qword ptr [r15 + 32]             # 7635 c
	movq rbx, xmm15                              # 7641
.L7646:
	#     uint32_t mont_r = p_mont((uint64_t)c[j] * u[j]);   [c=rbx j=r13]
	mov eax, dword ptr [rbx + 4*r13]             # 7646 c
	mov edx, dword ptr [r15 + 4*r13 + 7216]      # 7650 u
	imul rax, rdx                                # 7658
	#       mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rax]
	{load} mov edx, eax                          # 7662
	imul edx, edx, 4236238847                    # 7664
	#       mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rdx p=rax]
	imul rdx, rdx, 8380417                       # 7670
	{load} add rax, rdx                          # 7677
	shr rax, 32                                  # 7680
	#     uint32_t x = w[256 * r + j] + 16760834 - mont_r;   [r=r14 j=r13 w=r12 mont_r=rax]
	mov edx, 256                                 # 7684
	imul rdx, r14                                # 7689
	{load} add rdx, r13                          # 7693
	mov edx, dword ptr [r12 + 4*rdx]             # 7696 w
	add edx, 16760834                            # 7700
	{load} sub edx, eax                          # 7706
	#     uint32_t mont_r_2 = p_mont((uint64_t)4193792 * x);   [x=rdx]
	mov eax, 4193792                             # 7708
	imul rax, rdx                                # 7713
	#       mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rax]
	{load} mov edx, eax                          # 7717
	imul edx, edx, 4236238847                    # 7719
	#       mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rdx p=rax]
	imul rdx, rdx, 8380417                       # 7725
	{load} add rax, rdx                          # 7732
	shr rax, 32                                  # 7735
	#     w[256 * r + j] = mont_r_2;   [r=r14 j=r13 w=r12 mont_r_2=rax]
	mov edx, 256                                 # 7739
	imul rdx, r14                                # 7744
	{load} add rdx, r13                          # 7748
	mov dword ptr [r12 + 4*rdx], eax             # 7751 w
	#   }   [j=r13]
	add r13, 1                                   # 7755
	cmp r13, 256                                 # 7759
	jb .L7646                                    # 7766
	#   p_backward(w + 256 * r);   [r=r14 w=r12]
	mov eax, 256                                 # 7768
	imul rax, r14                                # 7773
	lea rax, [r12 + 4*rax]                       # 7777
	mov qword ptr [r15 + 8248], rax              # 7781 argument a
	movq xmm15, qword ptr [r15]                  # 7788 io
	movq rax, xmm15                              # 7793
	mov qword ptr [r15 + 8240], rax              # 7798 argument io
	lea r15, [r15 + 8240]                        # 7805
	call m_backward                              # 7812
	lea r15, [r15 - 8240]                        # 7817
	# }
	movq xmm15, qword ptr [r15 + 24]             # 7824 r
	movq r14, xmm15                              # 7830
	add r14, 1                                   # 7835
	movq xmm15, qword ptr [r15]                  # 7839 io
	movq r13, xmm15                              # 7844
	movq xmm15, qword ptr [r15 + 40]             # 7849 t
	movq r12, xmm15                              # 7855
	cmp r14, 8                                   # 7860
	jb .L7357                                    # 7864
	{load} xor eax, eax                          # 7870
	ret                                          # 7872
	.fill 15, 1, 204

# unpack10(uint32_t *restrict a, uint64_t a_len, const uint8_t *o, uint64_t o_len)
# frame of 48 bytes at r15: arguments and saved values from 0
m_unpack10:
	# for (uint64_t i = 0, i_end = a_len >> 2; i < i_end; i++) {
	movq xmm15, qword ptr [r15 + 16]             # 7888 a_len
	movq rax, xmm15                              # 7894
	shr rax, 2                                   # 7899
	cmp rax, 0                                   # 7903
	jbe .L8071                                   # 7907
	{load} xor r14d, r14d                        # 7913
	movq xmm15, qword ptr [r15 + 8]              # 7916 a
	movq r13, xmm15                              # 7922
	movq xmm15, qword ptr [r15 + 24]             # 7927 o
	movq r12, xmm15                              # 7933
.L7938:
	#   uint32_t x = p_load32(o + 5 * i);   [i=r14 o=r12]
	mov edx, 5                                   # 7938
	imul rdx, r14                                # 7943
	lea rdx, [r12 + rdx]                         # 7947
	#     load32: return s[0] + ((uint32_t)s[1] << 8) + ((uint32_t)s[2] << 16) + ((uint32_t)s[3] << 24);
	mov edx, dword ptr [rdx]                     # 7951
	#   a[4 * i] = x & 0x3ff;   [i=r14 x=rdx a=r13]
	mov ecx, 4                                   # 7953
	imul rcx, r14                                # 7958
	{load} mov rsi, rdx                          # 7962
	and esi, 1023                                # 7965
	mov dword ptr [r13 + 4*rcx], esi             # 7971 a
	#   a[4 * i + 1] = (x >> 10) & 0x3ff;   [i=r14 x=rdx a=r13]
	mov ecx, 4                                   # 7976
	imul rcx, r14                                # 7981
	{load} mov rsi, rdx                          # 7985
	shr esi, 10                                  # 7988
	and esi, 1023                                # 7991
	mov dword ptr [r13 + 4*rcx + 4], esi         # 7997 a+4
	#   a[4 * i + 2] = (x >> 20) & 0x3ff;   [i=r14 x=rdx a=r13]
	mov ecx, 4                                   # 8002
	imul rcx, r14                                # 8007
	shr edx, 20                                  # 8011
	and edx, 1023                                # 8014
	mov dword ptr [r13 + 4*rcx + 8], edx         # 8020 a+8
	#   uint32_t load32_r = p_load32(o + (5 * i + 1));   [i=r14 o=r12]
	mov edx, 5                                   # 8025
	imul rdx, r14                                # 8030
	lea rdx, [r12 + rdx + 1]                     # 8034
	#     load32: return s[0] + ((uint32_t)s[1] << 8) + ((uint32_t)s[2] << 16) + ((uint32_t)s[3] << 24);
	mov edx, dword ptr [rdx]                     # 8039
	#   a[4 * i + 3] = load32_r >> 22;   [i=r14 load32_r=rdx a=r13]
	mov ecx, 4                                   # 8041
	imul rcx, r14                                # 8046
	shr edx, 22                                  # 8050
	mov dword ptr [r13 + 4*rcx + 12], edx        # 8053 a+12
	# }   [i=r14 i_end=rax]
	add r14, 1                                   # 8058
	{load} cmp r14, rax                          # 8062
	jb .L7938                                    # 8065
.L8071:
	{load} xor eax, eax                          # 8071
	ret                                          # 8073
	.fill 22, 1, 204

# vin(uint32_t lo, uint32_t hi, const uint32_t *a, uint64_t a_len)
# frame of 48 bytes at r15: arguments and saved values from 0
m_vin:
	# uint64_t ok = 1;
	# for (uint64_t i = 0; i < a_len; i++) {
	mov eax, 1                                   # 8096
	movq xmm15, qword ptr [r15 + 32]             # 8101 a_len
	movq rdx, xmm15                              # 8107
	cmp rdx, 0                                   # 8112
	jbe .L8215                                   # 8116
	mov qword ptr [r15], rax                     # 8118 =1
	{load} xor r14d, r14d                        # 8121
	movq xmm15, qword ptr [r15 + 8]              # 8124 lo
	movq r13, xmm15                              # 8130
	movq xmm15, qword ptr [r15 + 16]             # 8135 hi
	movq r12, xmm15                              # 8141
	movq xmm15, qword ptr [r15 + 24]             # 8146 a
	movq rbx, xmm15                              # 8152
.L8157:
	#   if (a[i] < lo || hi <= a[i]) {   [a=rbx i=r14 lo=r13 hi=r12]
	mov eax, dword ptr [rbx + 4*r14]             # 8157 a
	{load} cmp rax, r13                          # 8161
	setb al                                      # 8164
	movzx eax, al                                # 8167
	mov ecx, dword ptr [rbx + 4*r14]             # 8170 a
	{load} cmp r12, rcx                          # 8174
	setbe cl                                     # 8177
	movzx ecx, cl                                # 8180
	{load} or eax, ecx                           # 8183
	cmp rax, 0                                   # 8185
	je .L8196                                    # 8189
	#     ok = 0;
	{load} xor eax, eax                          # 8191
	mov qword ptr [r15], rax                     # 8193 =0
.L8196:
	# }   [i=r14]
	add r14, 1                                   # 8196
	{load} cmp r14, rdx                          # 8200
	jb .L8157                                    # 8203
	movq xmm15, qword ptr [r15]                  # 8205 ok
	movq rax, xmm15                              # 8210
.L8215:
	# return ok;
	ret                                          # 8215
	.fill 24, 1, 204

# unhint(uint8_t h[restrict 2048], const uint8_t y[83])
# frame of 32 bytes at r15: arguments and saved values from 0
m_unhint:
	# p_bzero(h, 2048);
	movq xmm15, qword ptr [r15]                  # 8240 io
	movq rax, xmm15                              # 8245
	mov qword ptr [r15 + 32], rax                # 8250 argument io
	movq xmm15, qword ptr [r15 + 8]              # 8254 h
	movq rax, xmm15                              # 8260
	mov qword ptr [r15 + 40], rax                # 8265 argument a
	mov edx, 2048                                # 8269
	mov qword ptr [r15 + 48], rdx                # 8274 argument a_len
	lea r15, [r15 + 32]                          # 8278
	call m_bzero                                 # 8282
	lea r15, [r15 - 32]                          # 8287
	# uint64_t ok = 1;
	# uint64_t a = 0;
	# for (uint64_t i = 0; i < 8; i++) {
	mov r14d, 1                                  # 8291
	{load} xor r13d, r13d                        # 8297
	{load} xor r12d, r12d                        # 8300
	movq xmm15, qword ptr [r15 + 16]             # 8303 y
	movq rbx, xmm15                              # 8309
	{load} mov r11, r14                          # 8314
.L8317:
	#   uint64_t e = y[75 + i];   [y=rbx i=r12]
	movzx eax, byte ptr [rbx + r12 + 75]         # 8317 y+75
	#   if (e < a || 75 < e) {   [e=rax a=r13]
	{load} cmp rax, r13                          # 8323
	setb dl                                      # 8326
	movzx edx, dl                                # 8329
	cmp rax, 75                                  # 8332
	seta cl                                      # 8336
	movzx ecx, cl                                # 8339
	{load} or edx, ecx                           # 8342
	cmp rdx, 0                                   # 8344
	je .L8353                                    # 8348
	#     ok = 0;
	{load} xor r14d, r14d                        # 8350
.L8353:
	#   if (ok == 1) {   [ok=r14]
	cmp r14, 1                                   # 8353
	jne .L8440                                   # 8357
	#     for (uint64_t j = a, j_end = e; j < j_end; j++) {   [e=rax a=r13]
	{load} cmp r13, rax                          # 8359
	jae .L8437                                   # 8362
	{load} mov r10, r13                          # 8364
	movq xmm15, qword ptr [r15 + 8]              # 8367 h
	movq r9, xmm15                               # 8373
.L8378:
	#       if (a < j) {   [a=r10 j=r13]
	{load} cmp r10, r13                          # 8378
	jae .L8407                                   # 8381
	#         if (y[j] <= y[j - 1]) {   [y=rbx j=r13]
	movzx edx, byte ptr [rbx + r13]              # 8383 y
	{load} mov rcx, r13                          # 8388
	sub rcx, 1                                   # 8391
	movzx ecx, byte ptr [rbx + rcx]              # 8395 y
	{load} cmp rdx, rcx                          # 8399
	ja .L8407                                    # 8402
	#           ok = 0;
	{load} xor r14d, r14d                        # 8404
.L8407:
	#       h[256 * i + y[j]] = 1;   [i=r12 y=rbx j=r13 h=r9]
	mov edx, 256                                 # 8407
	imul rdx, r12                                # 8412
	movzx ecx, byte ptr [rbx + r13]              # 8416 y
	{load} add rdx, rcx                          # 8421
	mov byte ptr [r9 + rdx], r11b                # 8424 h
	#     }   [j=r13 j_end=rax]
	add r13, 1                                   # 8428
	{load} cmp r13, rax                          # 8432
	jb .L8378                                    # 8435
.L8437:
	#     a = e;   [e=rax]
	{load} mov r13, rax                          # 8437
.L8440:
	# }   [i=r12]
	add r12, 1                                   # 8440
	cmp r12, 8                                   # 8444
	jb .L8317                                    # 8448
	# for (uint64_t j = a; j < 75; j++) {   [a=r13]
	cmp r13, 75                                  # 8454
	jae .L8484                                   # 8458
.L8460:
	#   if (y[j] != 0) {   [y=rbx j=r13]
	movzx eax, byte ptr [rbx + r13]              # 8460 y
	cmp rax, 0                                   # 8465
	je .L8474                                    # 8469
	#     ok = 0;
	{load} xor r14d, r14d                        # 8471
.L8474:
	# }   [j=r13]
	add r13, 1                                   # 8474
	cmp r13, 75                                  # 8478
	jb .L8460                                    # 8482
.L8484:
	# return ok;
	{load} mov rax, r14                          # 8484
	ret                                          # 8487
	.fill 24, 1, 204

# signing(const mldsa_io *io, uint64_t quick, uint8_t sig[4627], const uint8_t sk[4896], const uint8_t mu[64], const uint8_t rnd[32])
# frame of 73872 bytes at r15: arguments and saved values from 0, rho from 48, seed from 80, A from 144, s from 57488, t from 65680
m_signing:
	pxor xmm0, xmm0                              # 8512
	lea rax, [r15 + 48]                          # 8516 &rho
	lea rdx, [r15 + 73872]                       # 8520 &next frame
.L8527:
	movdqu xmmword ptr [rax], xmm0               # 8527 zeros
	lea rax, [rax + 16]                          # 8531
	{load} cmp rax, rdx                          # 8535
	jb .L8527                                    # 8538
	# reveal(io, rho, sk, 32);
	{load} xor r14d, r14d                        # 8540
	movq xmm15, qword ptr [r15 + 24]             # 8543 sk
	movq r13, xmm15                              # 8549
.L8554:
	movzx eax, byte ptr [r13 + r14]              # 8554 sk
	mov byte ptr [r15 + r14 + 48], al            # 8560 rho
	add r14, 1                                   # 8565
	cmp r14, 32                                  # 8569
	jb .L8554                                    # 8573
	movq xmm15, qword ptr [r15]                  # 8575 io
	movq rax, xmm15                              # 8580
	mov qword ptr [r15 + 73872], rax             # 8585 argument io
	lea rdx, [r15 + 48]                          # 8592 &rho
	mov qword ptr [r15 + 73880], rdx             # 8596 argument p
	mov ecx, 32                                  # 8603
	mov qword ptr [r15 + 73888], rcx             # 8608 argument len
	mov esi, 1                                   # 8615
	mov qword ptr [r15 + 73896], rsi             # 8620 argument word
	lea r15, [r15 + 73872]                       # 8627
	call m_out1                                  # 8634
	lea r15, [r15 - 73872]                       # 8639
	# uint64_t v = 2;
	# uint64_t ok = p_expand(A, rho);
	movq xmm15, qword ptr [r15]                  # 8646 io
	movq rax, xmm15                              # 8651
	mov qword ptr [r15 + 73872], rax             # 8656 argument io
	lea rdx, [r15 + 144]                         # 8663 &A
	mov qword ptr [r15 + 73880], rdx             # 8670 argument A
	lea rcx, [r15 + 48]                          # 8677 &rho
	mov qword ptr [r15 + 73888], rcx             # 8681 argument rho
	lea r15, [r15 + 73872]                       # 8688
	call m_expand                                # 8695
	lea r15, [r15 - 73872]                       # 8700
	# if (ok == 1) {   [ok=rax]
	mov edx, 2                                   # 8707
	cmp rax, 1                                   # 8712
	jne .L9535                                   # 8716
	#   p_shake256_3(sk + 32, 32, rnd, 32, mu, 64, seed, 64);
	movq xmm15, qword ptr [r15 + 24]             # 8722 sk
	movq rax, xmm15                              # 8728
	lea rcx, [rax + 32]                          # 8733
	mov qword ptr [r15 + 73880], rcx             # 8737 argument m0
	movq xmm15, qword ptr [r15]                  # 8744 io
	movq rcx, xmm15                              # 8749
	mov qword ptr [r15 + 73872], rcx             # 8754 argument io
	mov esi, 32                                  # 8761
	mov qword ptr [r15 + 73888], rsi             # 8766 argument m0_len
	movq xmm15, qword ptr [r15 + 40]             # 8773 rnd
	movq rdi, xmm15                              # 8779
	mov qword ptr [r15 + 73896], rdi             # 8784 argument m1
	mov qword ptr [r15 + 73904], rsi             # 8791 argument m1_len
	movq xmm15, qword ptr [r15 + 32]             # 8798 mu
	movq rdi, xmm15                              # 8804
	mov qword ptr [r15 + 73912], rdi             # 8809 argument m2
	mov r8d, 64                                  # 8816
	mov qword ptr [r15 + 73920], r8              # 8822 argument m2_len
	lea r9, [r15 + 80]                           # 8829 &seed
	mov qword ptr [r15 + 73928], r9              # 8833 argument out
	mov qword ptr [r15 + 73936], r8              # 8840 argument out_len
	lea r15, [r15 + 73872]                       # 8847
	call m_shake256_3                            # 8854
	lea r15, [r15 - 73872]                       # 8859
	#   p_secrets(s, sk + 128);
	movq xmm15, qword ptr [r15 + 24]             # 8866 sk
	movq rax, xmm15                              # 8872
	lea rdx, [rax + 128]                         # 8877
	mov qword ptr [r15 + 73888], rdx             # 8884 argument x
	movq xmm15, qword ptr [r15]                  # 8891 io
	movq rdx, xmm15                              # 8896
	mov qword ptr [r15 + 73872], rdx             # 8901 argument io
	lea rcx, [r15 + 57488]                       # 8908 &s
	mov qword ptr [r15 + 73880], rcx             # 8915 argument s
	lea r15, [r15 + 73872]                       # 8922
	call m_secrets                               # 8929
	lea r15, [r15 - 73872]                       # 8934
	#   p_unpack13(t, 2048, sk + 1568, 3328);
	movq xmm15, qword ptr [r15 + 24]             # 8941 sk
	movq rax, xmm15                              # 8947
	lea rax, [rax + 1568]                        # 8952
	mov qword ptr [r15 + 73896], rax             # 8959 argument o
	movq xmm15, qword ptr [r15]                  # 8966 io
	movq rax, xmm15                              # 8971
	mov qword ptr [r15 + 73872], rax             # 8976 argument io
	lea rdx, [r15 + 65680]                       # 8983 &t
	mov qword ptr [r15 + 73880], rdx             # 8990 argument a
	mov ecx, 2048                                # 8997
	mov qword ptr [r15 + 73888], rcx             # 9002 argument a_len
	mov esi, 3328                                # 9009
	mov qword ptr [r15 + 73904], rsi             # 9014 argument o_len
	lea r15, [r15 + 73872]                       # 9021
	call m_unpack13                              # 9028
	lea r15, [r15 - 73872]                       # 9033
	#   p_ffrom(4096, t, 2048);
	movq xmm15, qword ptr [r15]                  # 9040 io
	movq rax, xmm15                              # 9045
	mov qword ptr [r15 + 73872], rax             # 9050 argument io
	mov edx, 4096                                # 9057
	mov qword ptr [r15 + 73880], rdx             # 9062 argument x
	lea rcx, [r15 + 65680]                       # 9069 &t
	mov qword ptr [r15 + 73888], rcx             # 9076 argument a
	mov esi, 2048                                # 9083
	mov qword ptr [r15 + 73896], rsi             # 9088 argument a_len
	lea r15, [r15 + 73872]                       # 9095
	call m_ffrom                                 # 9102
	lea r15, [r15 - 73872]                       # 9107
	#   p_fntts(t, 2048);
	movq xmm15, qword ptr [r15]                  # 9114 io
	movq rax, xmm15                              # 9119
	mov qword ptr [r15 + 73872], rax             # 9124 argument io
	lea rdx, [r15 + 65680]                       # 9131 &t
	mov qword ptr [r15 + 73880], rdx             # 9138 argument a
	mov ecx, 2048                                # 9145
	mov qword ptr [r15 + 73888], rcx             # 9150 argument a_len
	lea r15, [r15 + 73872]                       # 9157
	call m_fntts                                 # 9164
	lea r15, [r15 - 73872]                       # 9169
	#   v = 0;
	#   for (uint64_t i = 0; i < 1024; i++) {
	{load} xor r14d, r14d                        # 9176
	{load} xor r13d, r13d                        # 9179
	movq xmm15, qword ptr [r15]                  # 9182 io
	movq r12, xmm15                              # 9187
	movq xmm15, qword ptr [r15 + 16]             # 9192 sig
	movq rbx, xmm15                              # 9198
	movq xmm15, qword ptr [r15 + 32]             # 9203 mu
	movq r11, xmm15                              # 9209
.L9214:
	#     if (v == 0) {   [v=r14]
	cmp r14, 0                                   # 9214
	jne .L9515                                   # 9218
	#       if (quick == 1) {
	movq xmm15, qword ptr [r15 + 8]              # 9224 quick
	movq rax, xmm15                              # 9230
	cmp rax, 1                                   # 9235
	jne .L9356                                   # 9239
	#         v = p_quick_pass(io, 7 * i, sig, A, s, t, mu, seed);   [i=r13 sig=rbx mu=r11 io=r12]
	mov edx, 7                                   # 9241
	imul rdx, r13                                # 9246
	mov qword ptr [r15 + 24], r13                # 9250 i
	mov qword ptr [r15 + 73872], r12             # 9254 argument io
	mov qword ptr [r15 + 73880], rdx             # 9261 argument k
	mov qword ptr [r15 + 73888], rbx             # 9268 argument sig
	mov qword ptr [r15 + 73920], r11             # 9275 argument mu
	lea rdx, [r15 + 144]                         # 9282 &A
	mov qword ptr [r15 + 73896], rdx             # 9289 argument A
	lea rcx, [r15 + 57488]                       # 9296 &s
	mov qword ptr [r15 + 73904], rcx             # 9303 argument s
	lea rsi, [r15 + 65680]                       # 9310 &t
	mov qword ptr [r15 + 73912], rsi             # 9317 argument t
	lea rdi, [r15 + 80]                          # 9324 &seed
	mov qword ptr [r15 + 73928], rdi             # 9328 argument rho
	lea r15, [r15 + 73872]                       # 9335
	call m_quick_pass                            # 9342
	lea r15, [r15 - 73872]                       # 9347
	jmp .L9469                                   # 9354
.L9356:
	#       } else {
	#         v = p_quiet_pass(io, 7 * i, sig, A, s, t, mu, seed);   [i=r13 sig=rbx mu=r11 io=r12]
	mov edx, 7                                   # 9356
	imul rdx, r13                                # 9361
	mov qword ptr [r15 + 24], r13                # 9365 i
	mov qword ptr [r15 + 73872], r12             # 9369 argument io
	mov qword ptr [r15 + 73880], rdx             # 9376 argument k
	mov qword ptr [r15 + 73888], rbx             # 9383 argument sig
	mov qword ptr [r15 + 73920], r11             # 9390 argument mu
	lea rdx, [r15 + 144]                         # 9397 &A
	mov qword ptr [r15 + 73896], rdx             # 9404 argument A
	lea rcx, [r15 + 57488]                       # 9411 &s
	mov qword ptr [r15 + 73904], rcx             # 9418 argument s
	lea rsi, [r15 + 65680]                       # 9425 &t
	mov qword ptr [r15 + 73912], rsi             # 9432 argument t
	lea rdi, [r15 + 80]                          # 9439 &seed
	mov qword ptr [r15 + 73928], rdi             # 9443 argument rho
	lea r15, [r15 + 73872]                       # 9450
	call m_quiet_pass                            # 9457
	lea r15, [r15 - 73872]                       # 9462
.L9469:
	movq xmm15, qword ptr [r15]                  # 9469 io
	movq r12, xmm15                              # 9474
	{load} mov r14, rax                          # 9479
	movq xmm15, qword ptr [r15 + 16]             # 9482 sig
	movq rbx, xmm15                              # 9488
	movq xmm15, qword ptr [r15 + 32]             # 9493 mu
	movq r11, xmm15                              # 9499
	movq xmm15, qword ptr [r15 + 24]             # 9504 i
	movq r13, xmm15                              # 9510
.L9515:
	#   }   [i=r13]
	add r13, 1                                   # 9515
	cmp r13, 1024                                # 9519
	jb .L9214                                    # 9526
	{load} mov rdx, r14                          # 9532
.L9535:
	# return v & 1;   [v=rdx]
	and rdx, 1                                   # 9535
	{load} mov rax, rdx                          # 9539
	ret                                          # 9542
	.fill 25, 1, 204

# quiet_pass(const mldsa_io *io, uint64_t k, uint8_t sig[4627], const uint32_t A[14336], const uint32_t s[2048], const uint32_t t[2048], const uint8_t mu[64], const uint8_t rho[64])
# frame of 26768 bytes at r15: arguments and saved values from 0, scratch from 64, ct from 80, c from 144, z from 1168, w from 8336, h from 16528, p from 18576
m_quiet_pass:
	pxor xmm0, xmm0                              # 9568
	lea rax, [r15 + 64]                          # 9572 &scratch
	lea rdx, [r15 + 26768]                       # 9576 &next frame
.L9583:
	movdqu xmmword ptr [rax], xmm0               # 9583 zeros
	lea rax, [rax + 16]                          # 9587
	{load} cmp rax, rdx                          # 9591
	jb .L9583                                    # 9594
	# p_commit_to(k, ct, z, w, A, mu, rho);
	movq xmm15, qword ptr [r15]                  # 9596 io
	movq rax, xmm15                              # 9601
	mov qword ptr [r15 + 26768], rax             # 9606 argument io
	movq xmm15, qword ptr [r15 + 8]              # 9613 k
	movq rcx, xmm15                              # 9619
	mov qword ptr [r15 + 26776], rcx             # 9624 argument k
	lea rcx, [r15 + 80]                          # 9631 &ct
	mov qword ptr [r15 + 26784], rcx             # 9635 argument ct
	lea rsi, [r15 + 1168]                        # 9642 &z
	mov qword ptr [r15 + 26792], rsi             # 9649 argument y
	lea rdi, [r15 + 8336]                        # 9656 &w
	mov qword ptr [r15 + 26800], rdi             # 9663 argument w
	movq xmm15, qword ptr [r15 + 24]             # 9670 A
	movq r8, xmm15                               # 9676
	mov qword ptr [r15 + 26808], r8              # 9681 argument A
	movq xmm15, qword ptr [r15 + 48]             # 9688 mu
	movq r8, xmm15                               # 9694
	mov qword ptr [r15 + 26816], r8              # 9699 argument mu
	movq xmm15, qword ptr [r15 + 56]             # 9706 rho
	movq r8, xmm15                               # 9712
	mov qword ptr [r15 + 26824], r8              # 9717 argument rho
	lea r15, [r15 + 26768]                       # 9724
	call m_commit_to                             # 9731
	lea r15, [r15 - 26768]                       # 9736
	# uint32_t full = p_hidden_ball(c, ct);
	movq xmm15, qword ptr [r15]                  # 9743 io
	movq rax, xmm15                              # 9748
	mov qword ptr [r15 + 26768], rax             # 9753 argument io
	lea rdx, [r15 + 144]                         # 9760 &c
	mov qword ptr [r15 + 26776], rdx             # 9767 argument c
	lea rcx, [r15 + 80]                          # 9774 &ct
	mov qword ptr [r15 + 26784], rcx             # 9778 argument ct
	lea r15, [r15 + 26768]                       # 9785
	call m_hidden_ball                           # 9792
	lea r15, [r15 - 26768]                       # 9797
	# uint32_t f = p_lows_joint(w, p, s, c);
	mov qword ptr [r15 + 8], rax                 # 9804 full
	movq xmm15, qword ptr [r15]                  # 9808 io
	movq rdx, xmm15                              # 9813
	mov qword ptr [r15 + 26768], rdx             # 9818 argument io
	lea rcx, [r15 + 8336]                        # 9825 &w
	mov qword ptr [r15 + 26776], rcx             # 9832 argument w
	lea rsi, [r15 + 18576]                       # 9839 &p
	mov qword ptr [r15 + 26784], rsi             # 9846 argument v
	movq xmm15, qword ptr [r15 + 32]             # 9853 s
	movq rdi, xmm15                              # 9859
	mov qword ptr [r15 + 26792], rdi             # 9864 argument s
	lea rdi, [r15 + 144]                         # 9871 &c
	mov qword ptr [r15 + 26800], rdi             # 9878 argument c
	lea r15, [r15 + 26768]                       # 9885
	call m_lows_joint                            # 9892
	lea r15, [r15 - 26768]                       # 9897
	# uint32_t g = p_answer_joint(z, p);
	mov qword ptr [r15 + 24], rax                # 9904 f
	movq xmm15, qword ptr [r15]                  # 9908 io
	movq rdx, xmm15                              # 9913
	mov qword ptr [r15 + 26768], rdx             # 9918 argument io
	lea rcx, [r15 + 1168]                        # 9925 &z
	mov qword ptr [r15 + 26776], rcx             # 9932 argument z
	lea rsi, [r15 + 18576]                       # 9939 &p
	mov qword ptr [r15 + 26784], rsi             # 9946 argument v
	lea r15, [r15 + 26768]                       # 9953
	call m_answer_joint                          # 9960
	lea r15, [r15 - 26768]                       # 9965
	# uint32_t e = p_hinted(h, w, t, c);
	mov qword ptr [r15 + 32], rax                # 9972 g
	movq xmm15, qword ptr [r15]                  # 9976 io
	movq rdx, xmm15                              # 9981
	mov qword ptr [r15 + 26768], rdx             # 9986 argument io
	lea rcx, [r15 + 16528]                       # 9993 &h
	mov qword ptr [r15 + 26776], rcx             # 10000 argument h
	lea rsi, [r15 + 8336]                        # 10007 &w
	mov qword ptr [r15 + 26784], rsi             # 10014 argument r
	movq xmm15, qword ptr [r15 + 40]             # 10021 t
	movq rdi, xmm15                              # 10027
	mov qword ptr [r15 + 26792], rdi             # 10032 argument t
	lea rdi, [r15 + 144]                         # 10039 &c
	mov qword ptr [r15 + 26800], rdi             # 10046 argument c
	lea r15, [r15 + 26768]                       # 10053
	call m_hinted                                # 10060
	lea r15, [r15 - 26768]                       # 10065
	# uint32_t u = (full & (1 - (f | g | e))) + 2 * (1 - full);   [e=rax]
	movq xmm15, qword ptr [r15 + 24]             # 10072 f
	movq rdx, xmm15                              # 10078
	movq xmm15, qword ptr [r15 + 32]             # 10083 g
	movq rcx, xmm15                              # 10089
	{load} or edx, ecx                           # 10094
	{load} or edx, eax                           # 10096
	mov eax, 1                                   # 10098
	{load} sub eax, edx                          # 10103
	movq xmm15, qword ptr [r15 + 8]              # 10105 full
	movq rdx, xmm15                              # 10111
	{load} and eax, edx                          # 10116
	mov ecx, 1                                   # 10118
	{load} sub ecx, edx                          # 10123
	imul ecx, ecx, 2                             # 10125
	{load} add eax, ecx                          # 10128
	# uint64_t v = (uint64_t)reveal64(io, u);   [u=rax]
	mov qword ptr [r15 + 64], rax                # 10130 scratch
	movq xmm15, qword ptr [r15]                  # 10134 io
	movq rax, xmm15                              # 10139
	mov qword ptr [r15 + 26768], rax             # 10144 argument io
	lea rdx, [r15 + 64]                          # 10151 &scratch
	mov qword ptr [r15 + 26776], rdx             # 10155 argument p
	mov ecx, 8                                   # 10162
	mov qword ptr [r15 + 26784], rcx             # 10167 argument len
	mov qword ptr [r15 + 26792], rcx             # 10174 argument word
	lea r15, [r15 + 26768]                       # 10181
	call m_out1                                  # 10188
	lea r15, [r15 - 26768]                       # 10193
	mov rax, qword ptr [r15 + 64]                # 10200 scratch
	# if (v == 1) {   [v=rax]
	cmp rax, 1                                   # 10204
	jne .L10413                                  # 10208
	#   reveal(io, sig, ct, 64);
	{load} xor r14d, r14d                        # 10214
	movq xmm15, qword ptr [r15 + 16]             # 10217 sig
	movq r13, xmm15                              # 10223
.L10228:
	movzx edx, byte ptr [r15 + r14 + 80]         # 10228 ct
	mov byte ptr [r13 + r14], dl                 # 10234 sig
	add r14, 1                                   # 10239
	cmp r14, 64                                  # 10243
	jb .L10228                                   # 10247
	mov qword ptr [r15 + 8], rax                 # 10249 v
	mov qword ptr [r15 + 26776], r13             # 10253 argument p
	movq xmm15, qword ptr [r15]                  # 10260 io
	movq rdx, xmm15                              # 10265
	mov qword ptr [r15 + 26768], rdx             # 10270 argument io
	mov ecx, 64                                  # 10277
	mov qword ptr [r15 + 26784], rcx             # 10282 argument len
	mov esi, 1                                   # 10289
	mov qword ptr [r15 + 26792], rsi             # 10294 argument word
	lea r15, [r15 + 26768]                       # 10301
	call m_out1                                  # 10308
	lea r15, [r15 - 26768]                       # 10313
	#   p_finish(io, sig, z, h);
	movq xmm15, qword ptr [r15]                  # 10320 io
	movq rax, xmm15                              # 10325
	mov qword ptr [r15 + 26768], rax             # 10330 argument io
	movq xmm15, qword ptr [r15 + 16]             # 10337 sig
	movq rax, xmm15                              # 10343
	mov qword ptr [r15 + 26776], rax             # 10348 argument sig
	lea rax, [r15 + 1168]                        # 10355 &z
	mov qword ptr [r15 + 26784], rax             # 10362 argument z
	lea rdx, [r15 + 16528]                       # 10369 &h
	mov qword ptr [r15 + 26792], rdx             # 10376 argument h
	lea r15, [r15 + 26768]                       # 10383
	call m_finish                                # 10390
	lea r15, [r15 - 26768]                       # 10395
	movq xmm15, qword ptr [r15 + 8]              # 10402 v
	movq rax, xmm15                              # 10408
.L10413:
	# return v;
	ret                                          # 10413
	.fill 18, 1, 204

# hidden_ball(uint32_t c[restrict 256], const uint8_t ct[64])
# frame of 1584 bytes at r15: arguments and saved values from 0, s from 48, pos from 432, d from 560, r from 1072
m_hidden_ball:
	pxor xmm0, xmm0                              # 10432
	lea rax, [r15 + 48]                          # 10436 &s
	lea rdx, [r15 + 1584]                        # 10440 &next frame
.L10447:
	movdqu xmmword ptr [rax], xmm0               # 10447 zeros
	lea rax, [rax + 16]                          # 10451
	{load} cmp rax, rdx                          # 10455
	jb .L10447                                   # 10458
	# p_shake256_1(ct, 64, s, 384);
	movq xmm15, qword ptr [r15]                  # 10460 io
	movq rax, xmm15                              # 10465
	mov qword ptr [r15 + 1584], rax              # 10470 argument io
	movq xmm15, qword ptr [r15 + 16]             # 10477 ct
	movq rcx, xmm15                              # 10483
	mov qword ptr [r15 + 1592], rcx              # 10488 argument m0
	mov ecx, 64                                  # 10495
	mov qword ptr [r15 + 1600], rcx              # 10500 argument m0_len
	lea rsi, [r15 + 48]                          # 10507 &s
	mov qword ptr [r15 + 1608], rsi              # 10511 argument out
	mov edi, 384                                 # 10518
	mov qword ptr [r15 + 1616], rdi              # 10523 argument out_len
	lea r15, [r15 + 1584]                        # 10530
	call m_shake256_1                            # 10537
	lea r15, [r15 - 1584]                        # 10542
	# for (uint64_t k = 0; k < 256; k++) {
	{load} xor r14d, r14d                        # 10549
.L10552:
	#   r[k] = (uint16_t)k;   [k=r14]
	mov word ptr [r15 + 2*r14 + 1072], r14w      # 10552 r
	# }   [k=r14]
	add r14, 1                                   # 10561
	cmp r14, 256                                 # 10565
	jb .L10552                                   # 10572
	# p_fplaces(pos, s, r);
	movq xmm15, qword ptr [r15]                  # 10574 io
	movq rax, xmm15                              # 10579
	mov qword ptr [r15 + 1584], rax              # 10584 argument io
	lea rdx, [r15 + 432]                         # 10591 &pos
	mov qword ptr [r15 + 1592], rdx              # 10598 argument pos
	lea rcx, [r15 + 48]                          # 10605 &s
	mov qword ptr [r15 + 1600], rcx              # 10609 argument s
	lea rsi, [r15 + 1072]                        # 10616 &r
	mov qword ptr [r15 + 1608], rsi              # 10623 argument r
	lea r15, [r15 + 1584]                        # 10630
	call m_fplaces                               # 10637
	lea r15, [r15 - 1584]                        # 10642
	# uint64_t signs = p_load64(s);
	#   load64: uint32_t load32_r = p_load32(s);
	#   load64: uint32_t load32_r_2 = p_load32(s + 4);
	#   load64: return load32_r + ((uint64_t)load32_r_2 << 32);
	mov rax, qword ptr [r15 + 48]                # 10649 s
	# for (uint64_t i = 0; i < 60; i++) {
	mov qword ptr [r15 + 16], rax                # 10653 signs
	{load} xor r14d, r14d                        # 10657
	movq xmm15, qword ptr [r15]                  # 10660 io
	movq r13, xmm15                              # 10665
.L10670:
	#   uint16_t j = pos[i];   [i=r14]
	movzx eax, word ptr [r15 + 2*r14 + 432]      # 10670 pos
	#   uint16_t pick16_r = p_pick16(j, d, r);   [io=r13 j=rax]
	mov qword ptr [r15 + 24], rax                # 10679 j
	mov qword ptr [r15 + 32], r14                # 10683 i
	mov qword ptr [r15 + 1584], r13              # 10687 argument io
	mov qword ptr [r15 + 1592], rax              # 10694 argument j
	lea rdx, [r15 + 560]                         # 10701 &d
	mov qword ptr [r15 + 1600], rdx              # 10708 argument d
	lea rcx, [r15 + 1072]                        # 10715 &r
	mov qword ptr [r15 + 1608], rcx              # 10722 argument r
	lea r15, [r15 + 1584]                        # 10729
	call m_pick16                                # 10736
	lea r15, [r15 - 1584]                        # 10741
	#   d[196 + i] = pick16_r;   [pick16_r=rax]
	movq xmm15, qword ptr [r15 + 32]             # 10748 i
	movq rdx, xmm15                              # 10754
	mov word ptr [r15 + 2*rdx + 952], ax         # 10759 d+392
	#   p_put16(j, (uint16_t)(1 + ((signs >> i) & 1)), d, r);   [i=rdx]
	{load} mov rcx, rdx                          # 10768
	movq xmm15, qword ptr [r15 + 16]             # 10771 signs
	movq rax, xmm15                              # 10777
	shr rax, cl                                  # 10782
	and rax, 1                                   # 10785
	add rax, 1                                   # 10789
	mov qword ptr [r15 + 1600], rax              # 10793 argument v
	movq xmm15, qword ptr [r15]                  # 10800 io
	movq rax, xmm15                              # 10805
	mov qword ptr [r15 + 1584], rax              # 10810 argument io
	movq xmm15, qword ptr [r15 + 24]             # 10817 j
	movq rdx, xmm15                              # 10823
	mov qword ptr [r15 + 1592], rdx              # 10828 argument j
	lea rdx, [r15 + 560]                         # 10835 &d
	mov qword ptr [r15 + 1608], rdx              # 10842 argument d
	lea rsi, [r15 + 1072]                        # 10849 &r
	mov qword ptr [r15 + 1616], rsi              # 10856 argument r
	lea r15, [r15 + 1584]                        # 10863
	call m_put16                                 # 10870
	lea r15, [r15 - 1584]                        # 10875
	# }
	movq xmm15, qword ptr [r15 + 32]             # 10882 i
	movq r14, xmm15                              # 10888
	add r14, 1                                   # 10893
	movq xmm15, qword ptr [r15]                  # 10897 io
	movq r13, xmm15                              # 10902
	cmp r14, 60                                  # 10907
	jb .L10670                                   # 10911
	# for (uint64_t k = 0; k < 256; k++) {
	{load} xor r14d, r14d                        # 10917
	movq xmm15, qword ptr [r15 + 8]              # 10920 c
	movq r12, xmm15                              # 10926
.L10931:
	#   c[k] = (d[k] & 1) + (uint32_t)8380416 * (d[k] >> 1);   [k=r14 c=r12]
	movzx eax, word ptr [r15 + 2*r14 + 560]      # 10931 d
	and eax, 1                                   # 10940
	movzx edx, word ptr [r15 + 2*r14 + 560]      # 10943 d
	shr edx, offset one                          # 10952
	imul edx, edx, 8380416                       # 10955
	{load} add eax, edx                          # 10961
	mov dword ptr [r12 + 4*r14], eax             # 10963 c
	# }   [k=r14]
	add r14, 1                                   # 10967
	cmp r14, 256                                 # 10971
	jb .L10931                                   # 10978
	# p_fntt(c);   [c=r12 io=r13]
	mov qword ptr [r15 + 1584], r13              # 10980 argument io
	mov qword ptr [r15 + 1592], r12              # 10987 argument a
	lea r15, [r15 + 1584]                        # 10994
	call m_fntt                                  # 11001
	lea r15, [r15 - 1584]                        # 11006
	# return (uint32_t)1 - (pos[59] >> 8);
	movzx eax, word ptr [r15 + 550]              # 11013 pos+118
	shr eax, 8                                   # 11021
	mov edx, 1                                   # 11024
	{load} sub edx, eax                          # 11029
	{load} mov rax, rdx                          # 11031
	ret                                          # 11034
	.fill 21, 1, 204

# put16(uint16_t j, uint16_t v, uint16_t d[restrict 256], const uint16_t r[256])
# frame of 48 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_put16:
	# for (uint64_t k = 0; k < 256; k++) {
	#   d[k] ^= (uint16_t)((d[k] ^ v) & ((uint16_t)((r[k] ^ j) - 1) >> 9));
	# }
	movq xmm15, qword ptr [r15 + 16]             # 11056 v
	movq rax, xmm15                              # 11062
	imul eax, eax, 65537                         # 11067
	movq xmm0, rax                               # 11073
	pshufd xmm0, xmm0, 0                         # 11078
	movq xmm15, qword ptr [r15 + 8]              # 11083 j
	movq rax, xmm15                              # 11089
	imul eax, eax, 65537                         # 11094
	movq xmm1, rax                               # 11100
	pshufd xmm1, xmm1, 0                         # 11105
	mov eax, 65537                               # 11110
	movq xmm2, rax                               # 11115
	pshufd xmm2, xmm2, 0                         # 11120
	{load} xor r14d, r14d                        # 11125
	movq xmm15, qword ptr [r15 + 24]             # 11128 d
	movq r13, xmm15                              # 11134
	movq xmm15, qword ptr [r15 + 32]             # 11139 r
	movq r12, xmm15                              # 11145
.L11150:
	movdqu xmm3, xmmword ptr [r13 + 2*r14]       # 11150 d
	movdqu xmm4, xmmword ptr [r13 + 2*r14]       # 11157 d
	pxor xmm4, xmm0                              # 11164
	movdqu xmm5, xmmword ptr [r12 + 2*r14]       # 11168 r
	pxor xmm5, xmm1                              # 11174
	psubw xmm5, xmm2                             # 11178
	psrlw xmm5, 9                                # 11182
	pand xmm4, xmm5                              # 11187
	pxor xmm3, xmm4                              # 11191
	movdqu xmmword ptr [r13 + 2*r14], xmm3       # 11195 d
	add r14, 8                                   # 11202
	cmp r14, 256                                 # 11206
	jb .L11150                                   # 11213
	{load} xor eax, eax                          # 11215
	ret                                          # 11217
	.fill 30, 1, 204

# pick16(uint16_t j, const uint16_t d[256], const uint16_t r[256])
# frame of 48 bytes at r15: arguments and saved values from 0, scratch from 32; loops work on 128 bits at a time
m_pick16:
	# uint16_t old = 0;
	# for (uint64_t k = 0; k < 256; k++) {
	#   old += (uint16_t)(d[k] & ((uint16_t)((r[k] ^ j) - 1) >> 9));
	# }
	# return old;
	pxor xmm0, xmm0                              # 11248
	lea rax, [r15 + 32]                          # 11252 &scratch
	lea rdx, [r15 + 48]                          # 11256 &next frame
.L11260:
	movdqu xmmword ptr [rax], xmm0               # 11260 zeros
	lea rax, [rax + 16]                          # 11264
	{load} cmp rax, rdx                          # 11268
	jb .L11260                                   # 11271
	movq xmm15, qword ptr [r15 + 8]              # 11273 j
	movq rax, xmm15                              # 11279
	imul eax, eax, 65537                         # 11284
	movq xmm1, rax                               # 11290
	pshufd xmm1, xmm1, 0                         # 11295
	mov eax, 65537                               # 11300
	movq xmm2, rax                               # 11305
	pshufd xmm2, xmm2, 0                         # 11310
	{load} xor r14d, r14d                        # 11315
	movq xmm15, qword ptr [r15 + 16]             # 11318 d
	movq r13, xmm15                              # 11324
	movq xmm15, qword ptr [r15 + 24]             # 11329 r
	movq r12, xmm15                              # 11335
.L11340:
	movdqu xmm3, xmmword ptr [r13 + 2*r14]       # 11340 d
	movdqu xmm4, xmmword ptr [r12 + 2*r14]       # 11347 r
	pxor xmm4, xmm1                              # 11353
	psubw xmm4, xmm2                             # 11357
	psrlw xmm4, 9                                # 11361
	pand xmm3, xmm4                              # 11366
	paddw xmm0, xmm3                             # 11370
	add r14, 8                                   # 11374
	cmp r14, 256                                 # 11378
	jb .L11340                                   # 11385
	movdqu xmmword ptr [r15 + 32], xmm0          # 11387 scratch
	movzx eax, word ptr [r15 + 32]               # 11393 scratch
	add rax, 0                                   # 11398
	movzx edx, word ptr [r15 + 34]               # 11402 scratch+2
	{load} add rax, rdx                          # 11407
	movzx edx, word ptr [r15 + 36]               # 11410 scratch+4
	{load} add rax, rdx                          # 11415
	movzx edx, word ptr [r15 + 38]               # 11418 scratch+6
	{load} add rax, rdx                          # 11423
	movzx edx, word ptr [r15 + 40]               # 11426 scratch+8
	{load} add rax, rdx                          # 11431
	movzx edx, word ptr [r15 + 42]               # 11434 scratch+10
	{load} add rax, rdx                          # 11439
	movzx edx, word ptr [r15 + 44]               # 11442 scratch+12
	{load} add rax, rdx                          # 11447
	movzx edx, word ptr [r15 + 46]               # 11450 scratch+14
	{load} add rax, rdx                          # 11455
	movzx eax, ax                                # 11458
	ret                                          # 11461
	.fill 26, 1, 204

# fplaces(uint16_t pos[restrict 64], const uint8_t s[384], const uint16_t r[256])
# frame of 64 bytes at r15: arguments and saved values from 0
m_fplaces:
	# for (uint64_t k = 0; k < 64; k++) {
	{load} xor r14d, r14d                        # 11488
	movq xmm15, qword ptr [r15 + 8]              # 11491 pos
	movq r13, xmm15                              # 11497
	mov r12d, 256                                # 11502
.L11508:
	#   pos[k] = 256;   [pos=r13 k=r14]
	mov word ptr [r13 + 2*r14], r12w             # 11508 pos
	# }   [k=r14]
	add r14, 1                                   # 11514
	cmp r14, 64                                  # 11518
	jb .L11508                                   # 11522
	# uint16_t n = 0;
	# for (uint64_t t = 8; t < 384; t++) {
	{load} xor r14d, r14d                        # 11524
	mov r12d, 8                                  # 11527
	movq xmm15, qword ptr [r15]                  # 11533 io
	movq rbx, xmm15                              # 11538
	movq xmm15, qword ptr [r15 + 16]             # 11543 s
	movq r11, xmm15                              # 11549
	movq xmm15, qword ptr [r15 + 24]             # 11554 r
	movq r10, xmm15                              # 11560
.L11565:
	#   uint16_t j = s[t];   [s=r11 t=r12]
	movzx eax, byte ptr [r11 + r12]              # 11565 s
	#   uint16_t take = (uint16_t)(ct_lt32(n, 60) & ct_le32(j, (uint16_t)(n + 196)));   [n=r14 j=rax]
	cmp r14, 60                                  # 11570
	setb dl                                      # 11574
	movzx edx, dl                                # 11577
	{load} mov rcx, r14                          # 11580
	add ecx, 196                                 # 11583
	{load} cmp rax, rcx                          # 11589
	setbe cl                                     # 11592
	movzx ecx, cl                                # 11595
	{load} and edx, ecx                          # 11598
	#   p_take16((uint16_t)(n + (uint16_t)((uint32_t)64 * (uint16_t)(1 - take))), (uint16_t)(256 - j), pos, r);   [take=rdx n=r14 j=rax pos=r13 r=r10 io=rbx]
	mov ecx, 1                                   # 11600
	{load} sub ecx, edx                          # 11605
	imul ecx, ecx, 64                            # 11607
	{load} add ecx, r14d                         # 11610
	mov esi, 256                                 # 11613
	{load} sub esi, eax                          # 11618
	mov qword ptr [r15 + 32], rdx                # 11620 take
	mov qword ptr [r15 + 40], r12                # 11624 t
	mov qword ptr [r15 + 48], r14                # 11628 n
	mov qword ptr [r15 + 64], rbx                # 11632 argument io
	mov qword ptr [r15 + 72], rcx                # 11636 argument j
	mov qword ptr [r15 + 80], rsi                # 11640 argument d
	mov qword ptr [r15 + 88], r13                # 11644 argument p
	mov qword ptr [r15 + 96], r10                # 11648 argument r
	lea r15, [r15 + 64]                          # 11652
	call m_take16                                # 11656
	lea r15, [r15 - 64]                          # 11661
	#   n += take;
	movq xmm15, qword ptr [r15 + 48]             # 11665 n
	movq r14, xmm15                              # 11671
	movq xmm15, qword ptr [r15 + 32]             # 11676 take
	movq rax, xmm15                              # 11682
	{load} add r14d, eax                         # 11687
	# }
	movq xmm15, qword ptr [r15 + 40]             # 11690 t
	movq r12, xmm15                              # 11696
	add r12, 1                                   # 11701
	movq xmm15, qword ptr [r15]                  # 11705 io
	movq rbx, xmm15                              # 11710
	movq xmm15, qword ptr [r15 + 8]              # 11715 pos
	movq r13, xmm15                              # 11721
	movq xmm15, qword ptr [r15 + 16]             # 11726 s
	movq r11, xmm15                              # 11732
	movq xmm15, qword ptr [r15 + 24]             # 11737 r
	movq r10, xmm15                              # 11743
	cmp r12, 384                                 # 11748
	jb .L11565                                   # 11755
	{load} xor eax, eax                          # 11761
	ret                                          # 11763
	.fill 28, 1, 204

# take16(uint16_t j, uint16_t d, uint16_t p[restrict 64], const uint16_t r[64])
# frame of 48 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_take16:
	# for (uint64_t k = 0; k < 64; k++) {
	#   p[k] -= (uint16_t)(d & ((uint16_t)((r[k] ^ j) - 1) >> 7));
	# }
	movq xmm15, qword ptr [r15 + 16]             # 11792 d
	movq rax, xmm15                              # 11798
	imul eax, eax, 65537                         # 11803
	movq xmm0, rax                               # 11809
	pshufd xmm0, xmm0, 0                         # 11814
	movq xmm15, qword ptr [r15 + 8]              # 11819 j
	movq rax, xmm15                              # 11825
	imul eax, eax, 65537                         # 11830
	movq xmm1, rax                               # 11836
	pshufd xmm1, xmm1, 0                         # 11841
	mov eax, 65537                               # 11846
	movq xmm2, rax                               # 11851
	pshufd xmm2, xmm2, 0                         # 11856
	{load} xor r14d, r14d                        # 11861
	movq xmm15, qword ptr [r15 + 24]             # 11864 p
	movq r13, xmm15                              # 11870
	movq xmm15, qword ptr [r15 + 32]             # 11875 r
	movq r12, xmm15                              # 11881
.L11886:
	movdqu xmm3, xmmword ptr [r13 + 2*r14]       # 11886 p
	movdqu xmm4, xmmword ptr [r12 + 2*r14]       # 11893 r
	pxor xmm4, xmm1                              # 11899
	psubw xmm4, xmm2                             # 11903
	psrlw xmm4, 7                                # 11907
	pand xmm4, xmm0                              # 11912
	psubw xmm3, xmm4                             # 11916
	movdqu xmmword ptr [r13 + 2*r14], xmm3       # 11920 p
	add r14, 8                                   # 11927
	cmp r14, 64                                  # 11931
	jb .L11886                                   # 11935
	{load} xor eax, eax                          # 11937
	ret                                          # 11939
	.fill 28, 1, 204

# quick_pass(const mldsa_io *io, uint64_t k, uint8_t sig[4627], const uint32_t A[14336], const uint32_t s[2048], const uint32_t t[2048], const uint8_t mu[64], const uint8_t rho[64])
# frame of 26768 bytes at r15: arguments and saved values from 0, scratch from 64, ct from 80, c from 144, z from 1168, w from 8336, h from 16528, p from 18576
m_quick_pass:
	pxor xmm0, xmm0                              # 11968
	lea rax, [r15 + 64]                          # 11972 &scratch
	lea rdx, [r15 + 26768]                       # 11976 &next frame
.L11983:
	movdqu xmmword ptr [rax], xmm0               # 11983 zeros
	lea rax, [rax + 16]                          # 11987
	{load} cmp rax, rdx                          # 11991
	jb .L11983                                   # 11994
	# p_commit_to(k, ct, z, w, A, mu, rho);
	movq xmm15, qword ptr [r15]                  # 11996 io
	movq rax, xmm15                              # 12001
	mov qword ptr [r15 + 26768], rax             # 12006 argument io
	movq xmm15, qword ptr [r15 + 8]              # 12013 k
	movq rcx, xmm15                              # 12019
	mov qword ptr [r15 + 26776], rcx             # 12024 argument k
	lea rcx, [r15 + 80]                          # 12031 &ct
	mov qword ptr [r15 + 26784], rcx             # 12035 argument ct
	lea rsi, [r15 + 1168]                        # 12042 &z
	mov qword ptr [r15 + 26792], rsi             # 12049 argument y
	lea rdi, [r15 + 8336]                        # 12056 &w
	mov qword ptr [r15 + 26800], rdi             # 12063 argument w
	movq xmm15, qword ptr [r15 + 24]             # 12070 A
	movq r8, xmm15                               # 12076
	mov qword ptr [r15 + 26808], r8              # 12081 argument A
	movq xmm15, qword ptr [r15 + 48]             # 12088 mu
	movq r8, xmm15                               # 12094
	mov qword ptr [r15 + 26816], r8              # 12099 argument mu
	movq xmm15, qword ptr [r15 + 56]             # 12106 rho
	movq r8, xmm15                               # 12112
	mov qword ptr [r15 + 26824], r8              # 12117 argument rho
	lea r15, [r15 + 26768]                       # 12124
	call m_commit_to                             # 12131
	lea r15, [r15 - 26768]                       # 12136
	# reveal(io, sig, ct, 64);
	{load} xor r14d, r14d                        # 12143
	movq xmm15, qword ptr [r15 + 16]             # 12146 sig
	movq r13, xmm15                              # 12152
.L12157:
	movzx eax, byte ptr [r15 + r14 + 80]         # 12157 ct
	mov byte ptr [r13 + r14], al                 # 12163 sig
	add r14, 1                                   # 12168
	cmp r14, 64                                  # 12172
	jb .L12157                                   # 12176
	mov qword ptr [r15 + 26776], r13             # 12178 argument p
	movq xmm15, qword ptr [r15]                  # 12185 io
	movq rax, xmm15                              # 12190
	mov qword ptr [r15 + 26768], rax             # 12195 argument io
	mov edx, 64                                  # 12202
	mov qword ptr [r15 + 26784], rdx             # 12207 argument len
	mov ecx, 1                                   # 12214
	mov qword ptr [r15 + 26792], rcx             # 12219 argument word
	lea r15, [r15 + 26768]                       # 12226
	call m_out1                                  # 12233
	lea r15, [r15 - 26768]                       # 12238
	# uint64_t v = 2;
	# uint64_t full = p_open_ball(c, sig);
	movq xmm15, qword ptr [r15]                  # 12245 io
	movq rax, xmm15                              # 12250
	mov qword ptr [r15 + 26768], rax             # 12255 argument io
	lea rdx, [r15 + 144]                         # 12262 &c
	mov qword ptr [r15 + 26776], rdx             # 12269 argument c
	movq xmm15, qword ptr [r15 + 16]             # 12276 sig
	movq rcx, xmm15                              # 12282
	mov qword ptr [r15 + 26784], rcx             # 12287 argument ct
	lea r15, [r15 + 26768]                       # 12294
	call m_open_ball                             # 12301
	lea r15, [r15 - 26768]                       # 12306
	# if (full == 1) {   [full=rax]
	mov edx, 2                                   # 12313
	cmp rax, 1                                   # 12318
	jne .L12956                                  # 12322
	#   uint32_t f = p_lows_joint(w, p, s, c);
	movq xmm15, qword ptr [r15]                  # 12328 io
	movq rax, xmm15                              # 12333
	mov qword ptr [r15 + 26768], rax             # 12338 argument io
	lea rcx, [r15 + 8336]                        # 12345 &w
	mov qword ptr [r15 + 26776], rcx             # 12352 argument w
	lea rsi, [r15 + 18576]                       # 12359 &p
	mov qword ptr [r15 + 26784], rsi             # 12366 argument v
	movq xmm15, qword ptr [r15 + 32]             # 12373 s
	movq rdi, xmm15                              # 12379
	mov qword ptr [r15 + 26792], rdi             # 12384 argument s
	lea rdi, [r15 + 144]                         # 12391 &c
	mov qword ptr [r15 + 26800], rdi             # 12398 argument c
	lea r15, [r15 + 26768]                       # 12405
	call m_lows_joint                            # 12412
	lea r15, [r15 - 26768]                       # 12417
	#   v = (uint64_t)reveal64(io, (uint64_t)1 - f);   [f=rax]
	mov edx, 1                                   # 12424
	{load} sub rdx, rax                          # 12429
	mov qword ptr [r15 + 64], rdx                # 12432 scratch
	movq xmm15, qword ptr [r15]                  # 12436 io
	movq rax, xmm15                              # 12441
	mov qword ptr [r15 + 26768], rax             # 12446 argument io
	lea rdx, [r15 + 64]                          # 12453 &scratch
	mov qword ptr [r15 + 26776], rdx             # 12457 argument p
	mov ecx, 8                                   # 12464
	mov qword ptr [r15 + 26784], rcx             # 12469 argument len
	mov qword ptr [r15 + 26792], rcx             # 12476 argument word
	lea r15, [r15 + 26768]                       # 12483
	call m_out1                                  # 12490
	lea r15, [r15 - 26768]                       # 12495
	mov rax, qword ptr [r15 + 64]                # 12502 scratch
	#   if (v == 1) {   [v=rax]
	cmp rax, 1                                   # 12506
	jne .L12953                                  # 12510
	#     f = p_answer_joint(z, p);
	movq xmm15, qword ptr [r15]                  # 12516 io
	movq rax, xmm15                              # 12521
	mov qword ptr [r15 + 26768], rax             # 12526 argument io
	lea rdx, [r15 + 1168]                        # 12533 &z
	mov qword ptr [r15 + 26776], rdx             # 12540 argument z
	lea rcx, [r15 + 18576]                       # 12547 &p
	mov qword ptr [r15 + 26784], rcx             # 12554 argument v
	lea r15, [r15 + 26768]                       # 12561
	call m_answer_joint                          # 12568
	lea r15, [r15 - 26768]                       # 12573
	#     v = (uint64_t)reveal64(io, (uint64_t)1 - f);   [f=rax]
	mov edx, 1                                   # 12580
	{load} sub rdx, rax                          # 12585
	mov qword ptr [r15 + 64], rdx                # 12588 scratch
	movq xmm15, qword ptr [r15]                  # 12592 io
	movq rax, xmm15                              # 12597
	mov qword ptr [r15 + 26768], rax             # 12602 argument io
	lea rdx, [r15 + 64]                          # 12609 &scratch
	mov qword ptr [r15 + 26776], rdx             # 12613 argument p
	mov ecx, 8                                   # 12620
	mov qword ptr [r15 + 26784], rcx             # 12625 argument len
	mov qword ptr [r15 + 26792], rcx             # 12632 argument word
	lea r15, [r15 + 26768]                       # 12639
	call m_out1                                  # 12646
	lea r15, [r15 - 26768]                       # 12651
	mov rax, qword ptr [r15 + 64]                # 12658 scratch
	#     if (v == 1) {   [v=rax]
	cmp rax, 1                                   # 12662
	jne .L12953                                  # 12666
	#       f = p_hinted(h, w, t, c);
	movq xmm15, qword ptr [r15]                  # 12672 io
	movq rax, xmm15                              # 12677
	mov qword ptr [r15 + 26768], rax             # 12682 argument io
	lea rdx, [r15 + 16528]                       # 12689 &h
	mov qword ptr [r15 + 26776], rdx             # 12696 argument h
	lea rcx, [r15 + 8336]                        # 12703 &w
	mov qword ptr [r15 + 26784], rcx             # 12710 argument r
	movq xmm15, qword ptr [r15 + 40]             # 12717 t
	movq rsi, xmm15                              # 12723
	mov qword ptr [r15 + 26792], rsi             # 12728 argument t
	lea rsi, [r15 + 144]                         # 12735 &c
	mov qword ptr [r15 + 26800], rsi             # 12742 argument c
	lea r15, [r15 + 26768]                       # 12749
	call m_hinted                                # 12756
	lea r15, [r15 - 26768]                       # 12761
	#       v = (uint64_t)reveal64(io, (uint64_t)1 - f);   [f=rax]
	mov edx, 1                                   # 12768
	{load} sub rdx, rax                          # 12773
	mov qword ptr [r15 + 64], rdx                # 12776 scratch
	movq xmm15, qword ptr [r15]                  # 12780 io
	movq rax, xmm15                              # 12785
	mov qword ptr [r15 + 26768], rax             # 12790 argument io
	lea rdx, [r15 + 64]                          # 12797 &scratch
	mov qword ptr [r15 + 26776], rdx             # 12801 argument p
	mov ecx, 8                                   # 12808
	mov qword ptr [r15 + 26784], rcx             # 12813 argument len
	mov qword ptr [r15 + 26792], rcx             # 12820 argument word
	lea r15, [r15 + 26768]                       # 12827
	call m_out1                                  # 12834
	lea r15, [r15 - 26768]                       # 12839
	mov rax, qword ptr [r15 + 64]                # 12846 scratch
	#       if (v == 1) {   [v=rax]
	cmp rax, 1                                   # 12850
	jne .L12953                                  # 12854
	#         p_finish(io, sig, z, h);
	mov qword ptr [r15 + 8], rax                 # 12856 v
	movq xmm15, qword ptr [r15]                  # 12860 io
	movq rdx, xmm15                              # 12865
	mov qword ptr [r15 + 26768], rdx             # 12870 argument io
	movq xmm15, qword ptr [r15 + 16]             # 12877 sig
	movq rdx, xmm15                              # 12883
	mov qword ptr [r15 + 26776], rdx             # 12888 argument sig
	lea rdx, [r15 + 1168]                        # 12895 &z
	mov qword ptr [r15 + 26784], rdx             # 12902 argument z
	lea rcx, [r15 + 16528]                       # 12909 &h
	mov qword ptr [r15 + 26792], rcx             # 12916 argument h
	lea r15, [r15 + 26768]                       # 12923
	call m_finish                                # 12930
	lea r15, [r15 - 26768]                       # 12935
	movq xmm15, qword ptr [r15 + 8]              # 12942 v
	movq rax, xmm15                              # 12948
.L12953:
	{load} mov rdx, rax                          # 12953
.L12956:
	# return v;
	{load} mov rax, rdx                          # 12956
	ret                                          # 12959
	.fill 16, 1, 204

# finish(const mldsa_io *io, uint8_t sig[4627], const uint32_t z[1792], const uint8_t h[2048])
# frame of 6560 bytes at r15: arguments and saved values from 0, b from 32, g from 4512
m_finish:
	pxor xmm0, xmm0                              # 12976
	lea rax, [r15 + 32]                          # 12980 &b
	lea rdx, [r15 + 6560]                        # 12984 &next frame
.L12991:
	movdqu xmmword ptr [rax], xmm0               # 12991 zeros
	lea rax, [rax + 16]                          # 12995
	{load} cmp rax, rdx                          # 12999
	jb .L12991                                   # 13002
	# p_pack(20, b, 4480, z, 1792);
	movq xmm15, qword ptr [r15]                  # 13004 io
	movq rax, xmm15                              # 13009
	mov qword ptr [r15 + 6560], rax              # 13014 argument io
	mov ecx, 20                                  # 13021
	mov qword ptr [r15 + 6568], rcx              # 13026 argument c
	lea rsi, [r15 + 32]                          # 13033 &b
	mov qword ptr [r15 + 6576], rsi              # 13037 argument o
	mov edi, 4480                                # 13044
	mov qword ptr [r15 + 6584], rdi              # 13049 argument o_len
	movq xmm15, qword ptr [r15 + 16]             # 13056 z
	movq r8, xmm15                               # 13062
	mov qword ptr [r15 + 6592], r8               # 13067 argument a
	mov r8d, 1792                                # 13074
	mov qword ptr [r15 + 6600], r8               # 13080 argument a_len
	lea r15, [r15 + 6560]                        # 13087
	call m_pack                                  # 13094
	lea r15, [r15 - 6560]                        # 13099
	# reveal(io, sig + 64, b, 4480);
	movq xmm15, qword ptr [r15 + 8]              # 13106 sig
	movq rax, xmm15                              # 13112
	lea rdx, [rax + 64]                          # 13117
	{load} xor r14d, r14d                        # 13121
.L13124:
	movzx ecx, byte ptr [r15 + r14 + 32]         # 13124 b
	mov byte ptr [rdx + r14], cl                 # 13130
	add r14, 1                                   # 13134
	cmp r14, 4480                                # 13138
	jb .L13124                                   # 13145
	mov qword ptr [r15 + 6568], rdx              # 13147 argument p
	movq xmm15, qword ptr [r15]                  # 13154 io
	movq rdx, xmm15                              # 13159
	mov qword ptr [r15 + 6560], rdx              # 13164 argument io
	mov ecx, 4480                                # 13171
	mov qword ptr [r15 + 6576], rcx              # 13176 argument len
	mov esi, 1                                   # 13183
	mov qword ptr [r15 + 6584], rsi              # 13188 argument word
	lea r15, [r15 + 6560]                        # 13195
	call m_out1                                  # 13202
	lea r15, [r15 - 6560]                        # 13207
	# reveal(io, g, h, 2048);
	{load} xor r14d, r14d                        # 13214
	movq xmm15, qword ptr [r15 + 24]             # 13217 h
	movq r13, xmm15                              # 13223
.L13228:
	movzx eax, byte ptr [r13 + r14]              # 13228
	mov byte ptr [r15 + r14 + 4512], al          # 13234 g
	add r14, 1                                   # 13242
	cmp r14, 2048                                # 13246
	jb .L13228                                   # 13253
	movq xmm15, qword ptr [r15]                  # 13255 io
	movq rax, xmm15                              # 13260
	mov qword ptr [r15 + 6560], rax              # 13265 argument io
	lea rdx, [r15 + 4512]                        # 13272 &g
	mov qword ptr [r15 + 6568], rdx              # 13279 argument p
	mov ecx, 2048                                # 13286
	mov qword ptr [r15 + 6576], rcx              # 13291 argument len
	mov esi, 1                                   # 13298
	mov qword ptr [r15 + 6584], rsi              # 13303 argument word
	lea r15, [r15 + 6560]                        # 13310
	call m_out1                                  # 13317
	lea r15, [r15 - 6560]                        # 13322
	# p_bzero(sig + 4544, 83);
	movq xmm15, qword ptr [r15 + 8]              # 13329 sig
	movq rax, xmm15                              # 13335
	lea rdx, [rax + 4544]                        # 13340
	mov qword ptr [r15 + 6568], rdx              # 13347 argument a
	movq xmm15, qword ptr [r15]                  # 13354 io
	movq rdx, xmm15                              # 13359
	mov qword ptr [r15 + 6560], rdx              # 13364 argument io
	mov edx, 83                                  # 13371
	mov qword ptr [r15 + 6576], rdx              # 13376 argument a_len
	lea r15, [r15 + 6560]                        # 13383
	call m_bzero                                 # 13390
	lea r15, [r15 - 6560]                        # 13395
	# uint64_t n = 0;
	# for (uint64_t i = 0; i < 8; i++) {
	{load} xor r14d, r14d                        # 13402
	{load} xor r13d, r13d                        # 13405
	movq xmm15, qword ptr [r15 + 8]              # 13408 sig
	movq r12, xmm15                              # 13414
	{load} xor ebx, ebx                          # 13419
.L13421:
	#   for (uint64_t j = 0; j < 256; j++) {
	#     if (g[256 * i + j] == 1) {   [i=r13 j=rbx]
	mov eax, 256                                 # 13421
	imul rax, r13                                # 13426
	{load} add rax, rbx                          # 13430
	movzx eax, byte ptr [r15 + rax + 4512]       # 13433 g
	cmp rax, 1                                   # 13442
	jne .L13460                                  # 13446
	#       sig[4544 + n] = (uint8_t)j;   [sig=r12 n=r14 j=rbx]
	mov byte ptr [r12 + r14 + 4544], bl          # 13448 sig+4544
	#       n += 1;   [n=r14]
	add r14, 1                                   # 13456
.L13460:
	#   }   [j=rbx]
	add rbx, 1                                   # 13460
	cmp rbx, 256                                 # 13464
	jb .L13421                                   # 13471
	#   sig[4619 + i] = (uint8_t)n;   [sig=r12 i=r13 n=r14]
	mov byte ptr [r12 + r13 + 4619], r14b        # 13473 sig+4619
	# }   [i=r13]
	add r13, 1                                   # 13481
	{load} xor ebx, ebx                          # 13485
	cmp r13, 8                                   # 13487
	jb .L13421                                   # 13491
	{load} xor eax, eax                          # 13493
	ret                                          # 13495
	.fill 24, 1, 204

# bzero(uint8_t *restrict a, uint64_t a_len)
# frame of 32 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_bzero:
	# for (uint64_t i = 0; i < a_len; i++) {
	#   a[i] = 0;
	# }
	movq xmm15, qword ptr [r15 + 16]             # 13520 a_len
	movq rax, xmm15                              # 13526
	and rax, 15                                  # 13531
	movq xmm15, qword ptr [r15 + 16]             # 13535 a_len
	movq rdx, xmm15                              # 13541
	{load} sub rdx, rax                          # 13546
	cmp rdx, 0                                   # 13549
	jbe .L13589                                  # 13553
	{load} xor r14d, r14d                        # 13555
	movq xmm15, qword ptr [r15 + 8]              # 13558 a
	movq r13, xmm15                              # 13564
.L13569:
	pxor xmm0, xmm0                              # 13569
	movdqu xmmword ptr [r13 + r14], xmm0         # 13573 a
	add r14, 16                                  # 13580
	{load} cmp r14, rdx                          # 13584
	jb .L13569                                   # 13587
.L13589:
	movq xmm15, qword ptr [r15 + 16]             # 13589 a_len
	movq rax, xmm15                              # 13595
	{load} cmp rdx, rax                          # 13600
	jae .L13632                                  # 13603
	movq xmm15, qword ptr [r15 + 8]              # 13605 a
	movq r14, xmm15                              # 13611
	{load} xor r13d, r13d                        # 13616
.L13619:
	mov byte ptr [r14 + rdx], r13b               # 13619 a
	add rdx, 1                                   # 13623
	{load} cmp rdx, rax                          # 13627
	jb .L13619                                   # 13630
.L13632:
	{load} xor eax, eax                          # 13632
	ret                                          # 13634
	.fill 29, 1, 204

# hinted(uint8_t h[restrict 2048], const uint32_t r[2048], const uint32_t t[2048], const uint32_t c[256])
# frame of 16432 bytes at r15: arguments and saved values from 0, v from 48, u from 8240
m_hinted:
	pxor xmm0, xmm0                              # 13664
	lea rax, [r15 + 48]                          # 13668 &v
	lea rdx, [r15 + 16432]                       # 13672 &next frame
.L13679:
	movdqu xmmword ptr [rax], xmm0               # 13679 zeros
	lea rax, [rax + 16]                          # 13683
	{load} cmp rax, rdx                          # 13687
	jb .L13679                                   # 13690
	# p_fcmul(v, 2048, t, 2048, c);
	movq xmm15, qword ptr [r15]                  # 13692 io
	movq rax, xmm15                              # 13697
	mov qword ptr [r15 + 16432], rax             # 13702 argument io
	lea rcx, [r15 + 48]                          # 13709 &v
	mov qword ptr [r15 + 16440], rcx             # 13713 argument v
	mov esi, 2048                                # 13720
	mov qword ptr [r15 + 16448], rsi             # 13725 argument v_len
	movq xmm15, qword ptr [r15 + 24]             # 13732 t
	movq rdi, xmm15                              # 13738
	mov qword ptr [r15 + 16456], rdi             # 13743 argument s
	mov qword ptr [r15 + 16464], rsi             # 13750 argument s_len
	movq xmm15, qword ptr [r15 + 32]             # 13757 c
	movq rdi, xmm15                              # 13763
	mov qword ptr [r15 + 16472], rdi             # 13768 argument c
	lea r15, [r15 + 16432]                       # 13775
	call m_fcmul                                 # 13782
	lea r15, [r15 - 16432]                       # 13787
	# uint32_t f = p_far(v);
	movq xmm15, qword ptr [r15]                  # 13794 io
	movq rax, xmm15                              # 13799
	mov qword ptr [r15 + 16432], rax             # 13804 argument io
	lea rdx, [r15 + 48]                          # 13811 &v
	mov qword ptr [r15 + 16440], rdx             # 13815 argument v
	lea r15, [r15 + 16432]                       # 13822
	call m_far                                   # 13829
	lea r15, [r15 - 16432]                       # 13834
	# p_fadd(v, 2048, r, 2048);
	mov qword ptr [r15 + 24], rax                # 13841 f
	movq xmm15, qword ptr [r15]                  # 13845 io
	movq rdx, xmm15                              # 13850
	mov qword ptr [r15 + 16432], rdx             # 13855 argument io
	lea rcx, [r15 + 48]                          # 13862 &v
	mov qword ptr [r15 + 16440], rcx             # 13866 argument a
	mov esi, 2048                                # 13873
	mov qword ptr [r15 + 16448], rsi             # 13878 argument a_len
	movq xmm15, qword ptr [r15 + 16]             # 13885 r
	movq rdi, xmm15                              # 13891
	mov qword ptr [r15 + 16456], rdi             # 13896 argument b
	mov qword ptr [r15 + 16464], rsi             # 13903 argument b_len
	lea r15, [r15 + 16432]                       # 13910
	call m_fadd                                  # 13917
	lea r15, [r15 - 16432]                       # 13922
	# p_tops(u, v);
	movq xmm15, qword ptr [r15]                  # 13929 io
	movq rax, xmm15                              # 13934
	mov qword ptr [r15 + 16432], rax             # 13939 argument io
	lea rdx, [r15 + 8240]                        # 13946 &u
	mov qword ptr [r15 + 16440], rdx             # 13953 argument a
	lea rcx, [r15 + 48]                          # 13960 &v
	mov qword ptr [r15 + 16448], rcx             # 13964 argument b
	lea r15, [r15 + 16432]                       # 13971
	call m_tops                                  # 13978
	lea r15, [r15 - 16432]                       # 13983
	# p_tops(v, r);
	movq xmm15, qword ptr [r15]                  # 13990 io
	movq rax, xmm15                              # 13995
	mov qword ptr [r15 + 16432], rax             # 14000 argument io
	lea rdx, [r15 + 48]                          # 14007 &v
	mov qword ptr [r15 + 16440], rdx             # 14011 argument a
	movq xmm15, qword ptr [r15 + 16]             # 14018 r
	movq rcx, xmm15                              # 14024
	mov qword ptr [r15 + 16448], rcx             # 14029 argument b
	lea r15, [r15 + 16432]                       # 14036
	call m_tops                                  # 14043
	lea r15, [r15 - 16432]                       # 14048
	# p_differ(u, v);
	movq xmm15, qword ptr [r15]                  # 14055 io
	movq rax, xmm15                              # 14060
	mov qword ptr [r15 + 16432], rax             # 14065 argument io
	lea rdx, [r15 + 8240]                        # 14072 &u
	mov qword ptr [r15 + 16440], rdx             # 14079 argument a
	lea rcx, [r15 + 48]                          # 14086 &v
	mov qword ptr [r15 + 16448], rcx             # 14090 argument b
	lea r15, [r15 + 16432]                       # 14097
	call m_differ                                # 14104
	lea r15, [r15 - 16432]                       # 14109
	# for (uint64_t n = 0; n < 2048; n++) {
	{load} xor r14d, r14d                        # 14116
	movq xmm15, qword ptr [r15 + 8]              # 14119 h
	movq r13, xmm15                              # 14125
.L14130:
	#   h[n] = (uint8_t)u[n];   [n=r14 h=r13]
	mov eax, dword ptr [r15 + 4*r14 + 8240]      # 14130 u
	mov byte ptr [r13 + r14], al                 # 14138 h
	# }   [n=r14]
	add r14, 1                                   # 14143
	cmp r14, 2048                                # 14147
	jb .L14130                                   # 14154
	# uint32_t total_r = p_total(u);
	movq xmm15, qword ptr [r15]                  # 14156 io
	movq rax, xmm15                              # 14161
	mov qword ptr [r15 + 16432], rax             # 14166 argument io
	lea rax, [r15 + 8240]                        # 14173 &u
	mov qword ptr [r15 + 16440], rax             # 14180 argument a
	lea r15, [r15 + 16432]                       # 14187
	call m_total                                 # 14194
	lea r15, [r15 - 16432]                       # 14199
	# return ((0 - f) | (75 - total_r)) >> 31;   [total_r=rax]
	{load} xor edx, edx                          # 14206
	movq xmm15, qword ptr [r15 + 24]             # 14208 f
	movq rcx, xmm15                              # 14214
	{load} sub edx, ecx                          # 14219
	mov ecx, 75                                  # 14221
	{load} sub ecx, eax                          # 14226
	{load} or edx, ecx                           # 14228
	shr edx, 31                                  # 14230
	{load} mov rax, rdx                          # 14233
	ret                                          # 14236
	.fill 19, 1, 204

# total(const uint32_t a[2048])
# frame of 32 bytes at r15: arguments and saved values from 0, scratch from 16; loops work on 128 bits at a time
m_total:
	# uint32_t f = 0;
	# for (uint64_t n = 0; n < 2048; n++) {
	#   f += a[n];
	# }
	# return f;
	pxor xmm0, xmm0                              # 14256
	lea rax, [r15 + 16]                          # 14260 &scratch
	lea rdx, [r15 + 32]                          # 14264 &next frame
.L14268:
	movdqu xmmword ptr [rax], xmm0               # 14268 zeros
	lea rax, [rax + 16]                          # 14272
	{load} cmp rax, rdx                          # 14276
	jb .L14268                                   # 14279
	{load} xor r14d, r14d                        # 14281
	movq xmm15, qword ptr [r15 + 8]              # 14284 a
	movq r13, xmm15                              # 14290
.L14295:
	movdqu xmm1, xmmword ptr [r13 + 4*r14]       # 14295 a
	paddd xmm0, xmm1                             # 14302
	add r14, 4                                   # 14306
	cmp r14, 2048                                # 14310
	jb .L14295                                   # 14317
	movdqu xmmword ptr [r15 + 16], xmm0          # 14319 scratch
	mov eax, dword ptr [r15 + 16]                # 14325 scratch
	add rax, 0                                   # 14329
	mov edx, dword ptr [r15 + 20]                # 14333 scratch+4
	{load} add rax, rdx                          # 14337
	mov edx, dword ptr [r15 + 24]                # 14340 scratch+8
	{load} add rax, rdx                          # 14344
	mov edx, dword ptr [r15 + 28]                # 14347 scratch+12
	{load} add rax, rdx                          # 14351
	{load} mov eax, eax                          # 14354
	ret                                          # 14356
	.fill 27, 1, 204

# differ(uint32_t a[restrict 2048], const uint32_t b[2048])
# frame of 32 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_differ:
	# for (uint64_t n = 0; n < 2048; n++) {
	#   a[n] = (((a[n] ^ b[n]) & 15) + 15) >> 4;
	# }
	mov eax, 15                                  # 14384
	movq xmm0, rax                               # 14389
	pshufd xmm0, xmm0, 0                         # 14394
	{load} xor r14d, r14d                        # 14399
	movq xmm15, qword ptr [r15 + 8]              # 14402 a
	movq r13, xmm15                              # 14408
	movq xmm15, qword ptr [r15 + 16]             # 14413 b
	movq r12, xmm15                              # 14419
.L14424:
	movdqu xmm1, xmmword ptr [r13 + 4*r14]       # 14424 a
	movdqu xmm2, xmmword ptr [r12 + 4*r14]       # 14431 b
	pxor xmm1, xmm2                              # 14437
	pand xmm1, xmm0                              # 14441
	paddd xmm1, xmm0                             # 14445
	psrld xmm1, 4                                # 14449
	movdqu xmmword ptr [r13 + 4*r14], xmm1       # 14454 a
	add r14, 4                                   # 14461
	cmp r14, 2048                                # 14465
	jb .L14424                                   # 14472
	{load} xor eax, eax                          # 14474
	ret                                          # 14476
	.fill 19, 1, 204

# tops(uint32_t a[restrict 2048], const uint32_t b[2048])
# frame of 32 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_tops:
	# for (uint64_t n = 0; n < 2048; n++) {
	#   a[n] = ((((b[n] + 127) >> 7) << 10) + ((b[n] + 127) >> 7) + 2097152) >> 22;
	# }
	mov eax, 127                                 # 14496
	movq xmm0, rax                               # 14501
	pshufd xmm0, xmm0, 0                         # 14506
	mov edx, 2097152                             # 14511
	movq xmm1, rdx                               # 14516
	pshufd xmm1, xmm1, 0                         # 14521
	{load} xor r14d, r14d                        # 14526
	movq xmm15, qword ptr [r15 + 8]              # 14529 a
	movq r13, xmm15                              # 14535
	movq xmm15, qword ptr [r15 + 16]             # 14540 b
	movq r12, xmm15                              # 14546
.L14551:
	movdqu xmm2, xmmword ptr [r12 + 4*r14]       # 14551 b
	paddd xmm2, xmm0                             # 14557
	psrld xmm2, 7                                # 14561
	pslld xmm2, 10                               # 14566
	movdqu xmm3, xmmword ptr [r12 + 4*r14]       # 14571 b
	paddd xmm3, xmm0                             # 14577
	psrld xmm3, 7                                # 14581
	paddd xmm2, xmm3                             # 14586
	paddd xmm2, xmm1                             # 14590
	psrld xmm2, 22                               # 14594
	movdqu xmmword ptr [r13 + 4*r14], xmm2       # 14599 a
	add r14, 4                                   # 14606
	cmp r14, 2048                                # 14610
	jb .L14551                                   # 14617
	{load} xor eax, eax                          # 14619
	ret                                          # 14621
	.fill 18, 1, 204

# far(const uint32_t v[2048])
# frame of 32 bytes at r15: arguments and saved values from 0, scratch from 16; loops work on 128 bits at a time
m_far:
	# uint32_t f = 0;
	# for (uint64_t n = 0; n < 2048; n++) {
	#   f += ((261887 - v[n]) & (v[n] - 8118530)) >> 30;
	# }
	# return f;
	pxor xmm0, xmm0                              # 14640
	lea rax, [r15 + 16]                          # 14644 &scratch
	lea rdx, [r15 + 32]                          # 14648 &next frame
.L14652:
	movdqu xmmword ptr [rax], xmm0               # 14652 zeros
	lea rax, [rax + 16]                          # 14656
	{load} cmp rax, rdx                          # 14660
	jb .L14652                                   # 14663
	mov eax, 261887                              # 14665
	movq xmm1, rax                               # 14670
	pshufd xmm1, xmm1, 0                         # 14675
	mov ecx, 8118530                             # 14680
	movq xmm2, rcx                               # 14685
	pshufd xmm2, xmm2, 0                         # 14690
	{load} xor r14d, r14d                        # 14695
	movq xmm15, qword ptr [r15 + 8]              # 14698 v
	movq r13, xmm15                              # 14704
.L14709:
	movdqu xmm3, xmmword ptr [r13 + 4*r14]       # 14709 v
	movdqa xmm4, xmm1                            # 14716
	psubd xmm4, xmm3                             # 14720
	movdqu xmm3, xmmword ptr [r13 + 4*r14]       # 14724 v
	psubd xmm3, xmm2                             # 14731
	pand xmm4, xmm3                              # 14735
	psrld xmm4, 30                               # 14739
	paddd xmm0, xmm4                             # 14744
	add r14, 4                                   # 14748
	cmp r14, 2048                                # 14752
	jb .L14709                                   # 14759
	movdqu xmmword ptr [r15 + 16], xmm0          # 14761 scratch
	mov eax, dword ptr [r15 + 16]                # 14767 scratch
	add rax, 0                                   # 14771
	mov edx, dword ptr [r15 + 20]                # 14775 scratch+4
	{load} add rax, rdx                          # 14779
	mov edx, dword ptr [r15 + 24]                # 14782 scratch+8
	{load} add rax, rdx                          # 14786
	mov edx, dword ptr [r15 + 28]                # 14789 scratch+12
	{load} add rax, rdx                          # 14793
	{load} mov eax, eax                          # 14796
	ret                                          # 14798
	.fill 17, 1, 204

# answer_joint(uint32_t z[restrict 1792], const uint32_t v[1792])
# frame of 32 bytes at r15: arguments and saved values from 0
m_answer_joint:
	# p_low11(z, v);
	movq xmm15, qword ptr [r15]                  # 14816 io
	movq rax, xmm15                              # 14821
	mov qword ptr [r15 + 32], rax                # 14826 argument io
	movq xmm15, qword ptr [r15 + 8]              # 14830 z
	movq rdx, xmm15                              # 14836
	mov qword ptr [r15 + 40], rdx                # 14841 argument z
	movq xmm15, qword ptr [r15 + 16]             # 14845 v
	movq rcx, xmm15                              # 14851
	mov qword ptr [r15 + 48], rcx                # 14856 argument v
	lea r15, [r15 + 32]                          # 14860
	call m_low11                                 # 14864
	lea r15, [r15 - 32]                          # 14869
	# p_lower(z, 1792);
	movq xmm15, qword ptr [r15]                  # 14873 io
	movq rax, xmm15                              # 14878
	mov qword ptr [r15 + 32], rax                # 14883 argument io
	movq xmm15, qword ptr [r15 + 8]              # 14887 z
	movq rdx, xmm15                              # 14893
	mov qword ptr [r15 + 40], rdx                # 14898 argument a
	mov ecx, 1792                                # 14902
	mov qword ptr [r15 + 48], rcx                # 14907 argument a_len
	lea r15, [r15 + 32]                          # 14911
	call m_lower                                 # 14915
	lea r15, [r15 - 32]                          # 14920
	# uint32_t out5_r = p_out5(121, 1048455, z);
	movq xmm15, qword ptr [r15]                  # 14924 io
	movq rax, xmm15                              # 14929
	mov qword ptr [r15 + 32], rax                # 14934 argument io
	mov eax, 121                                 # 14938
	mov qword ptr [r15 + 40], rax                # 14943 argument lo
	mov edx, 1048455                             # 14947
	mov qword ptr [r15 + 48], rdx                # 14952 argument hi
	movq xmm15, qword ptr [r15 + 8]              # 14956 z
	movq rcx, xmm15                              # 14962
	mov qword ptr [r15 + 56], rcx                # 14967 argument z
	lea r15, [r15 + 32]                          # 14971
	call m_out5                                  # 14975
	lea r15, [r15 - 32]                          # 14980
	# return (0 - out5_r) >> 31;   [out5_r=rax]
	{load} xor edx, edx                          # 14984
	{load} sub edx, eax                          # 14986
	shr edx, 31                                  # 14988
	{load} mov rax, rdx                          # 14991
	ret                                          # 14994
	.fill 29, 1, 204

# out5(uint32_t lo, uint32_t hi, const uint32_t z[1792])
# frame of 48 bytes at r15: arguments and saved values from 0, scratch from 32; loops work on 128 bits at a time
m_out5:
	# uint32_t f = 0;
	# for (uint64_t n = 0; n < 1792; n++) {
	#   f += ((z[n] - lo) | (hi - z[n])) >> 30;
	# }
	# return f;
	pxor xmm0, xmm0                              # 15024
	lea rax, [r15 + 32]                          # 15028 &scratch
	lea rdx, [r15 + 48]                          # 15032 &next frame
.L15036:
	movdqu xmmword ptr [rax], xmm0               # 15036 zeros
	lea rax, [rax + 16]                          # 15040
	{load} cmp rax, rdx                          # 15044
	jb .L15036                                   # 15047
	movq xmm1, qword ptr [r15 + 8]               # 15049 lo
	pshufd xmm1, xmm1, 0                         # 15055
	movq xmm2, qword ptr [r15 + 16]              # 15060 hi
	pshufd xmm2, xmm2, 0                         # 15066
	{load} xor r14d, r14d                        # 15071
	movq xmm15, qword ptr [r15 + 24]             # 15074 z
	movq r13, xmm15                              # 15080
.L15085:
	movdqu xmm3, xmmword ptr [r13 + 4*r14]       # 15085 z
	psubd xmm3, xmm1                             # 15092
	movdqu xmm4, xmmword ptr [r13 + 4*r14]       # 15096 z
	movdqa xmm5, xmm2                            # 15103
	psubd xmm5, xmm4                             # 15107
	por xmm3, xmm5                               # 15111
	psrld xmm3, 30                               # 15115
	paddd xmm0, xmm3                             # 15120
	add r14, 4                                   # 15124
	cmp r14, 1792                                # 15128
	jb .L15085                                   # 15135
	movdqu xmmword ptr [r15 + 32], xmm0          # 15137 scratch
	mov eax, dword ptr [r15 + 32]                # 15143 scratch
	add rax, 0                                   # 15147
	mov edx, dword ptr [r15 + 36]                # 15151 scratch+4
	{load} add rax, rdx                          # 15155
	mov edx, dword ptr [r15 + 40]                # 15158 scratch+8
	{load} add rax, rdx                          # 15162
	mov edx, dword ptr [r15 + 44]                # 15165 scratch+12
	{load} add rax, rdx                          # 15169
	{load} mov eax, eax                          # 15172
	ret                                          # 15174
	.fill 25, 1, 204

# low11(uint32_t z[restrict 1792], const uint32_t v[1792])
# frame of 32 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_low11:
	# for (uint64_t i = 0; i < 1792; i++) {
	#   z[i] = 8905729 - z[i] - (v[i] & 0x7ff);
	# }
	mov eax, 8905729                             # 15200
	movq xmm0, rax                               # 15205
	pshufd xmm0, xmm0, 0                         # 15210
	mov edx, 2047                                # 15215
	movq xmm1, rdx                               # 15220
	pshufd xmm1, xmm1, 0                         # 15225
	{load} xor r14d, r14d                        # 15230
	movq xmm15, qword ptr [r15 + 8]              # 15233 z
	movq r13, xmm15                              # 15239
	movq xmm15, qword ptr [r15 + 16]             # 15244 v
	movq r12, xmm15                              # 15250
.L15255:
	movdqu xmm2, xmmword ptr [r13 + 4*r14]       # 15255 z
	movdqa xmm3, xmm0                            # 15262
	psubd xmm3, xmm2                             # 15266
	movdqu xmm2, xmmword ptr [r12 + 4*r14]       # 15270 v
	pand xmm2, xmm1                              # 15276
	psubd xmm3, xmm2                             # 15280
	movdqu xmmword ptr [r13 + 4*r14], xmm3       # 15284 z
	add r14, 4                                   # 15291
	cmp r14, 1792                                # 15295
	jb .L15255                                   # 15302
	{load} xor eax, eax                          # 15304
	ret                                          # 15306
	.fill 21, 1, 204

# lows_joint(uint32_t w[restrict 2048], uint32_t v[restrict 2048], const uint32_t s[2048], const uint32_t c[256])
# frame of 48 bytes at r15: arguments and saved values from 0
m_lows_joint:
	# p_fcmul(v, 2048, s, 2048, c);
	movq xmm15, qword ptr [r15]                  # 15328 io
	movq rax, xmm15                              # 15333
	mov qword ptr [r15 + 48], rax                # 15338 argument io
	movq xmm15, qword ptr [r15 + 16]             # 15342 v
	movq rdx, xmm15                              # 15348
	mov qword ptr [r15 + 56], rdx                # 15353 argument v
	mov ecx, 2048                                # 15357
	mov qword ptr [r15 + 64], rcx                # 15362 argument v_len
	movq xmm15, qword ptr [r15 + 24]             # 15366 s
	movq rsi, xmm15                              # 15372
	mov qword ptr [r15 + 72], rsi                # 15377 argument s
	mov qword ptr [r15 + 80], rcx                # 15381 argument s_len
	movq xmm15, qword ptr [r15 + 32]             # 15385 c
	movq rsi, xmm15                              # 15391
	mov qword ptr [r15 + 88], rsi                # 15396 argument c
	lea r15, [r15 + 48]                          # 15400
	call m_fcmul                                 # 15404
	lea r15, [r15 - 48]                          # 15409
	# p_lift11(v);
	movq xmm15, qword ptr [r15]                  # 15413 io
	movq rax, xmm15                              # 15418
	mov qword ptr [r15 + 48], rax                # 15423 argument io
	movq xmm15, qword ptr [r15 + 16]             # 15427 v
	movq rdx, xmm15                              # 15433
	mov qword ptr [r15 + 56], rdx                # 15438 argument a
	lea r15, [r15 + 48]                          # 15442
	call m_lift11                                # 15446
	lea r15, [r15 - 48]                          # 15451
	# p_lower(v, 1792);
	movq xmm15, qword ptr [r15]                  # 15455 io
	movq rax, xmm15                              # 15460
	mov qword ptr [r15 + 48], rax                # 15465 argument io
	movq xmm15, qword ptr [r15 + 16]             # 15469 v
	movq rdx, xmm15                              # 15475
	mov qword ptr [r15 + 56], rdx                # 15480 argument a
	mov ecx, 1792                                # 15484
	mov qword ptr [r15 + 64], rcx                # 15489 argument a_len
	lea r15, [r15 + 48]                          # 15493
	call m_lower                                 # 15497
	lea r15, [r15 - 48]                          # 15502
	# p_high11(w, v);
	movq xmm15, qword ptr [r15]                  # 15506 io
	movq rax, xmm15                              # 15511
	mov qword ptr [r15 + 48], rax                # 15516 argument io
	movq xmm15, qword ptr [r15 + 8]              # 15520 w
	movq rdx, xmm15                              # 15526
	mov qword ptr [r15 + 56], rdx                # 15531 argument w
	movq xmm15, qword ptr [r15 + 16]             # 15535 v
	movq rcx, xmm15                              # 15541
	mov qword ptr [r15 + 64], rcx                # 15546 argument v
	lea r15, [r15 + 48]                          # 15550
	call m_high11                                # 15554
	lea r15, [r15 - 48]                          # 15559
	# p_fold(w, 1792);
	movq xmm15, qword ptr [r15]                  # 15563 io
	movq rax, xmm15                              # 15568
	mov qword ptr [r15 + 48], rax                # 15573 argument io
	movq xmm15, qword ptr [r15 + 8]              # 15577 w
	movq rdx, xmm15                              # 15583
	mov qword ptr [r15 + 56], rdx                # 15588 argument a
	mov ecx, 1792                                # 15592
	mov qword ptr [r15 + 64], rcx                # 15597 argument a_len
	lea r15, [r15 + 48]                          # 15601
	call m_fold                                  # 15605
	lea r15, [r15 - 48]                          # 15610
	# p_minus(w + 1792, 256, v + 1792, 256);
	movq xmm15, qword ptr [r15 + 8]              # 15614 w
	movq rax, xmm15                              # 15620
	lea rdx, [rax + 7168]                        # 15625
	movq xmm15, qword ptr [r15 + 16]             # 15632 v
	movq rcx, xmm15                              # 15638
	lea rcx, [rcx + 7168]                        # 15643
	mov qword ptr [r15 + 56], rdx                # 15650 argument a
	mov qword ptr [r15 + 72], rcx                # 15654 argument b
	movq xmm15, qword ptr [r15]                  # 15658 io
	movq rdx, xmm15                              # 15663
	mov qword ptr [r15 + 48], rdx                # 15668 argument io
	mov ecx, 256                                 # 15672
	mov qword ptr [r15 + 64], rcx                # 15677 argument a_len
	mov qword ptr [r15 + 80], rcx                # 15681 argument b_len
	lea r15, [r15 + 48]                          # 15685
	call m_minus                                 # 15689
	lea r15, [r15 - 48]                          # 15694
	# p_lower(w, 2048);
	movq xmm15, qword ptr [r15]                  # 15698 io
	movq rax, xmm15                              # 15703
	mov qword ptr [r15 + 48], rax                # 15708 argument io
	movq xmm15, qword ptr [r15 + 8]              # 15712 w
	movq rdx, xmm15                              # 15718
	mov qword ptr [r15 + 56], rdx                # 15723 argument a
	mov ecx, 2048                                # 15727
	mov qword ptr [r15 + 64], rcx                # 15732 argument a_len
	lea r15, [r15 + 48]                          # 15736
	call m_lower                                 # 15740
	lea r15, [r15 - 48]                          # 15745
	# uint32_t lowfails_r = p_lowfails(w);
	movq xmm15, qword ptr [r15]                  # 15749 io
	movq rax, xmm15                              # 15754
	mov qword ptr [r15 + 48], rax                # 15759 argument io
	movq xmm15, qword ptr [r15 + 8]              # 15763 w
	movq rax, xmm15                              # 15769
	mov qword ptr [r15 + 56], rax                # 15774 argument w
	lea r15, [r15 + 48]                          # 15778
	call m_lowfails                              # 15782
	lea r15, [r15 - 48]                          # 15787
	# return (0 - lowfails_r) >> 31;   [lowfails_r=rax]
	{load} xor edx, edx                          # 15791
	{load} sub edx, eax                          # 15793
	shr edx, 31                                  # 15795
	{load} mov rax, rdx                          # 15798
	ret                                          # 15801
	.fill 22, 1, 204

# lowfails(const uint32_t w[2048])
# frame of 32 bytes at r15: arguments and saved values from 0, scratch from 16; loops work on 128 bits at a time
m_lowfails:
	# uint32_t f = 0;
	# for (uint64_t n = 0; n < 2048; n++) {
	#   uint32_t u = p_ftop(w[n]);
	#   uint32_t x = w[n] + 261767 + (u << 9) - ((u << 19) + (u >> 4));
	#   f += (x | (523534 - x)) >> 30;
	# }
	# return f;
	pxor xmm0, xmm0                              # 15824
	lea rax, [r15 + 16]                          # 15828 &scratch
	lea rdx, [r15 + 32]                          # 15832 &next frame
.L15836:
	movdqu xmmword ptr [rax], xmm0               # 15836 zeros
	lea rax, [rax + 16]                          # 15840
	{load} cmp rax, rdx                          # 15844
	jb .L15836                                   # 15847
	mov eax, 127                                 # 15849
	movq xmm1, rax                               # 15854
	pshufd xmm1, xmm1, 0                         # 15859
	mov ecx, 2097152                             # 15864
	movq xmm2, rcx                               # 15869
	pshufd xmm2, xmm2, 0                         # 15874
	mov esi, 261767                              # 15879
	movq xmm3, rsi                               # 15884
	pshufd xmm3, xmm3, 0                         # 15889
	mov edi, 523534                              # 15894
	movq xmm4, rdi                               # 15899
	pshufd xmm4, xmm4, 0                         # 15904
	{load} xor r14d, r14d                        # 15909
	movq xmm15, qword ptr [r15 + 8]              # 15912 w
	movq r13, xmm15                              # 15918
.L15923:
	movdqu xmm5, xmmword ptr [r13 + 4*r14]       # 15923 w
	paddd xmm5, xmm1                             # 15930
	psrld xmm5, 7                                # 15934
	movdqa xmm6, xmm5                            # 15939
	pslld xmm6, 10                               # 15943
	paddd xmm6, xmm5                             # 15948
	paddd xmm6, xmm2                             # 15952
	psrld xmm6, 22                               # 15956
	movdqu xmm5, xmmword ptr [r13 + 4*r14]       # 15961 w
	paddd xmm5, xmm3                             # 15968
	movdqa xmm7, xmm6                            # 15972
	pslld xmm7, 9                                # 15976
	paddd xmm5, xmm7                             # 15981
	movdqa xmm7, xmm6                            # 15985
	pslld xmm7, 19                               # 15989
	psrld xmm6, 4                                # 15994
	paddd xmm7, xmm6                             # 15999
	psubd xmm5, xmm7                             # 16003
	movdqa xmm6, xmm4                            # 16007
	psubd xmm6, xmm5                             # 16011
	por xmm5, xmm6                               # 16015
	psrld xmm5, 30                               # 16019
	paddd xmm0, xmm5                             # 16024
	add r14, 4                                   # 16028
	cmp r14, 2048                                # 16032
	jb .L15923                                   # 16039
	movdqu xmmword ptr [r15 + 16], xmm0          # 16041 scratch
	mov eax, dword ptr [r15 + 16]                # 16047 scratch
	add rax, 0                                   # 16051
	mov edx, dword ptr [r15 + 20]                # 16055 scratch+4
	{load} add rax, rdx                          # 16059
	mov edx, dword ptr [r15 + 24]                # 16062 scratch+8
	{load} add rax, rdx                          # 16066
	mov edx, dword ptr [r15 + 28]                # 16069 scratch+12
	{load} add rax, rdx                          # 16073
	{load} mov eax, eax                          # 16076
	ret                                          # 16078
	.fill 17, 1, 204

# minus(uint32_t *restrict a, uint64_t a_len, const uint32_t *b, uint64_t b_len)
# frame of 48 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_minus:
	# for (uint64_t i = 0; i < a_len; i++) {
	#   a[i] = a[i] + 8380417 - b[i];
	# }
	mov eax, 8380417                             # 16096
	movq xmm0, rax                               # 16101
	pshufd xmm0, xmm0, 0                         # 16106
	movq xmm15, qword ptr [r15 + 16]             # 16111 a_len
	movq rdx, xmm15                              # 16117
	and rdx, 3                                   # 16122
	movq xmm15, qword ptr [r15 + 16]             # 16126 a_len
	movq rcx, xmm15                              # 16132
	{load} sub rcx, rdx                          # 16137
	cmp rcx, 0                                   # 16140
	jbe .L16208                                  # 16144
	{load} xor r14d, r14d                        # 16146
	movq xmm15, qword ptr [r15 + 8]              # 16149 a
	movq r13, xmm15                              # 16155
	movq xmm15, qword ptr [r15 + 24]             # 16160 b
	movq r12, xmm15                              # 16166
.L16171:
	movdqu xmm1, xmmword ptr [r13 + 4*r14]       # 16171 a
	paddd xmm1, xmm0                             # 16178
	movdqu xmm2, xmmword ptr [r12 + 4*r14]       # 16182 b
	psubd xmm1, xmm2                             # 16188
	movdqu xmmword ptr [r13 + 4*r14], xmm1       # 16192 a
	add r14, 4                                   # 16199
	{load} cmp r14, rcx                          # 16203
	jb .L16171                                   # 16206
.L16208:
	movq xmm15, qword ptr [r15 + 16]             # 16208 a_len
	movq rax, xmm15                              # 16214
	{load} cmp rcx, rax                          # 16219
	jae .L16276                                  # 16222
	movq xmm15, qword ptr [r15 + 8]              # 16224 a
	movq r14, xmm15                              # 16230
	movq xmm15, qword ptr [r15 + 24]             # 16235 b
	movq r13, xmm15                              # 16241
.L16246:
	mov edx, dword ptr [r14 + 4*rcx]             # 16246 a
	add edx, 8380417                             # 16250
	mov esi, dword ptr [r13 + 4*rcx]             # 16256 b
	{load} sub edx, esi                          # 16261
	mov dword ptr [r14 + 4*rcx], edx             # 16263 a
	add rcx, 1                                   # 16267
	{load} cmp rcx, rax                          # 16271
	jb .L16246                                   # 16274
.L16276:
	{load} xor eax, eax                          # 16276
	ret                                          # 16278
	.fill 25, 1, 204

# high11(uint32_t w[restrict 1792], const uint32_t v[1792])
# frame of 32 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_high11:
	# for (uint64_t i = 0; i < 1792; i++) {
	#   w[i] = w[i] + 8381441 - (v[i] >> 11);
	# }
	mov eax, 8381441                             # 16304
	movq xmm0, rax                               # 16309
	pshufd xmm0, xmm0, 0                         # 16314
	{load} xor r14d, r14d                        # 16319
	movq xmm15, qword ptr [r15 + 8]              # 16322 w
	movq r13, xmm15                              # 16328
	movq xmm15, qword ptr [r15 + 16]             # 16333 v
	movq r12, xmm15                              # 16339
.L16344:
	movdqu xmm1, xmmword ptr [r13 + 4*r14]       # 16344 w
	paddd xmm1, xmm0                             # 16351
	movdqu xmm2, xmmword ptr [r12 + 4*r14]       # 16355 v
	psrld xmm2, 11                               # 16361
	psubd xmm1, xmm2                             # 16366
	movdqu xmmword ptr [r13 + 4*r14], xmm1       # 16370 w
	add r14, 4                                   # 16377
	cmp r14, 1792                                # 16381
	jb .L16344                                   # 16388
	{load} xor eax, eax                          # 16390
	ret                                          # 16392
	.fill 23, 1, 204

# lift11(uint32_t a[restrict 1792])
# frame of 16 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_lift11:
	# for (uint64_t i = 0; i < 1792; i++) {
	#   a[i] += 2098176;
	# }
	mov eax, 2098176                             # 16416
	movq xmm0, rax                               # 16421
	pshufd xmm0, xmm0, 0                         # 16426
	{load} xor r14d, r14d                        # 16431
	movq xmm15, qword ptr [r15 + 8]              # 16434 a
	movq r13, xmm15                              # 16440
.L16445:
	movdqu xmm1, xmmword ptr [r13 + 4*r14]       # 16445 a
	paddd xmm1, xmm0                             # 16452
	movdqu xmmword ptr [r13 + 4*r14], xmm1       # 16456 a
	add r14, 4                                   # 16463
	cmp r14, 1792                                # 16467
	jb .L16445                                   # 16474
	{load} xor eax, eax                          # 16476
	ret                                          # 16478
	.fill 17, 1, 204

# fcmul(uint32_t *restrict v, uint64_t v_len, const uint32_t *s, uint64_t s_len, const uint32_t c[256])
# frame of 48 bytes at r15: arguments and saved values from 0
m_fcmul:
	# for (uint64_t i = 0, i_end = v_len >> 8; i < i_end; i++) {
	movq xmm15, qword ptr [r15 + 16]             # 16496 v_len
	movq rax, xmm15                              # 16502
	shr rax, 8                                   # 16507
	cmp rax, 0                                   # 16511
	jbe .L16757                                  # 16515
	mov qword ptr [r15 + 16], rax                # 16521 i_end
	{load} xor r14d, r14d                        # 16525
	movq xmm15, qword ptr [r15 + 8]              # 16528 v
	movq r13, xmm15                              # 16534
	movq xmm15, qword ptr [r15 + 24]             # 16539 s
	movq r12, xmm15                              # 16545
	movq xmm15, qword ptr [r15 + 40]             # 16550 c
	movq rbx, xmm15                              # 16556
.L16561:
	#   for (uint64_t j = 0; j < 256; j++) {
	{load} xor r11d, r11d                        # 16561
.L16564:
	#     uint32_t mont_r = p_mont((uint64_t)c[j] * s[256 * i + j]);   [c=rbx j=r11 i=r14 s=r12]
	mov eax, dword ptr [rbx + 4*r11]             # 16564 c
	mov edx, 256                                 # 16568
	imul rdx, r14                                # 16573
	{load} add rdx, r11                          # 16577
	mov edx, dword ptr [r12 + 4*rdx]             # 16580 s
	imul rax, rdx                                # 16584
	#       mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rax]
	{load} mov edx, eax                          # 16588
	imul edx, edx, 4236238847                    # 16590
	#       mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rdx p=rax]
	imul rdx, rdx, 8380417                       # 16596
	{load} add rax, rdx                          # 16603
	shr rax, 32                                  # 16606
	#     v[256 * i + j] = mont_r;   [i=r14 j=r11 v=r13 mont_r=rax]
	mov edx, 256                                 # 16610
	imul rdx, r14                                # 16615
	{load} add rdx, r11                          # 16619
	mov dword ptr [r13 + 4*rdx], eax             # 16622 v
	#   }   [j=r11]
	add r11, 1                                   # 16627
	cmp r11, 256                                 # 16631
	jb .L16564                                   # 16638
	#   p_backward(v + 256 * i);   [i=r14 v=r13]
	mov eax, 256                                 # 16640
	imul rax, r14                                # 16645
	lea rax, [r13 + 4*rax]                       # 16649
	mov qword ptr [r15 + 32], r14                # 16654 i
	mov qword ptr [r15 + 56], rax                # 16658 argument a
	movq xmm15, qword ptr [r15]                  # 16662 io
	movq rax, xmm15                              # 16667
	mov qword ptr [r15 + 48], rax                # 16672 argument io
	lea r15, [r15 + 48]                          # 16676
	call m_backward                              # 16680
	lea r15, [r15 - 48]                          # 16685
	# }
	movq xmm15, qword ptr [r15 + 32]             # 16689 i
	movq r14, xmm15                              # 16695
	add r14, 1                                   # 16700
	movq xmm15, qword ptr [r15 + 8]              # 16704 v
	movq r13, xmm15                              # 16710
	movq xmm15, qword ptr [r15 + 24]             # 16715 s
	movq r12, xmm15                              # 16721
	movq xmm15, qword ptr [r15 + 40]             # 16726 c
	movq rbx, xmm15                              # 16732
	movq xmm15, qword ptr [r15 + 16]             # 16737 i_end
	movq rax, xmm15                              # 16743
	{load} cmp r14, rax                          # 16748
	jb .L16561                                   # 16751
.L16757:
	{load} xor eax, eax                          # 16757
	ret                                          # 16759
	.fill 24, 1, 204

# open_ball(uint32_t c[restrict 256], const uint8_t ct[64])
# frame of 416 bytes at r15: arguments and saved values from 0, s from 32
m_open_ball:
	pxor xmm0, xmm0                              # 16784
	lea rax, [r15 + 32]                          # 16788 &s
	lea rdx, [r15 + 416]                         # 16792 &next frame
.L16799:
	movdqu xmmword ptr [rax], xmm0               # 16799 zeros
	lea rax, [rax + 16]                          # 16803
	{load} cmp rax, rdx                          # 16807
	jb .L16799                                   # 16810
	# p_shake256_1(ct, 64, s, 384);
	movq xmm15, qword ptr [r15]                  # 16812 io
	movq rax, xmm15                              # 16817
	mov qword ptr [r15 + 416], rax               # 16822 argument io
	movq xmm15, qword ptr [r15 + 16]             # 16829 ct
	movq rcx, xmm15                              # 16835
	mov qword ptr [r15 + 424], rcx               # 16840 argument m0
	mov ecx, 64                                  # 16847
	mov qword ptr [r15 + 432], rcx               # 16852 argument m0_len
	lea rsi, [r15 + 32]                          # 16859 &s
	mov qword ptr [r15 + 440], rsi               # 16863 argument out
	mov edi, 384                                 # 16870
	mov qword ptr [r15 + 448], rdi               # 16875 argument out_len
	lea r15, [r15 + 416]                         # 16882
	call m_shake256_1                            # 16889
	lea r15, [r15 - 416]                         # 16894
	# p_vzero(c, 256);
	movq xmm15, qword ptr [r15]                  # 16901 io
	movq rax, xmm15                              # 16906
	mov qword ptr [r15 + 416], rax               # 16911 argument io
	movq xmm15, qword ptr [r15 + 8]              # 16918 c
	movq rdx, xmm15                              # 16924
	mov qword ptr [r15 + 424], rdx               # 16929 argument a
	mov ecx, 256                                 # 16936
	mov qword ptr [r15 + 432], rcx               # 16941 argument a_len
	lea r15, [r15 + 416]                         # 16948
	call m_vzero                                 # 16955
	lea r15, [r15 - 416]                         # 16960
	# uint64_t signs = p_load64(s);
	#   load64: uint32_t load32_r = p_load32(s);
	#   load64: uint32_t load32_r_2 = p_load32(s + 4);
	#   load64: return load32_r + ((uint64_t)load32_r_2 << 32);
	mov rax, qword ptr [r15 + 32]                # 16967 s
	# uint64_t i = 196;
	# for (uint64_t t = 8; t < 384; t++) {
	mov r14d, 196                                # 16971
	mov r13d, 8                                  # 16977
	movq xmm15, qword ptr [r15 + 8]              # 16983 c
	movq r12, xmm15                              # 16989
.L16994:
	#   uint64_t j = s[t];   [t=r13]
	movzx edx, byte ptr [r15 + r13 + 32]         # 16994 s
	#   if (i < 256 && j <= i) {   [i=r14 j=rdx]
	cmp r14, 256                                 # 17000
	setb cl                                      # 17007
	movzx ecx, cl                                # 17010
	{load} cmp rdx, r14                          # 17013
	setbe sil                                    # 17016
	movzx esi, sil                               # 17020
	{load} and ecx, esi                          # 17024
	cmp rcx, 0                                   # 17026
	je .L17081                                   # 17030
	#     c[i] = c[j];   [c=r12 j=rdx i=r14]
	mov ecx, dword ptr [r12 + 4*rdx]             # 17032 c
	mov dword ptr [r12 + 4*r14], ecx             # 17036 c
	#     c[j] = (uint32_t)(1 + 8380415 * ((signs >> (i - 196)) & 1));   [i=r14 signs=rax c=r12 j=rdx]
	{load} mov rcx, r14                          # 17040
	sub rcx, 196                                 # 17043
	{load} mov rsi, rax                          # 17050
	shr rsi, cl                                  # 17053
	and rsi, 1                                   # 17056
	mov ecx, 8380415                             # 17060
	imul rcx, rsi                                # 17065
	add rcx, 1                                   # 17069
	mov dword ptr [r12 + 4*rdx], ecx             # 17073 c
	#     i += 1;   [i=r14]
	add r14, 1                                   # 17077
.L17081:
	# }   [t=r13]
	add r13, 1                                   # 17081
	cmp r13, 384                                 # 17085
	jb .L16994                                   # 17092
	# p_fntt(c);   [c=r12]
	mov qword ptr [r15 + 16], r14                # 17094 i
	mov qword ptr [r15 + 424], r12               # 17098 argument a
	movq xmm15, qword ptr [r15]                  # 17105 io
	movq rax, xmm15                              # 17110
	mov qword ptr [r15 + 416], rax               # 17115 argument io
	lea r15, [r15 + 416]                         # 17122
	call m_fntt                                  # 17129
	lea r15, [r15 - 416]                         # 17134
	# return i >> 8;
	movq xmm15, qword ptr [r15 + 16]             # 17141 i
	movq rax, xmm15                              # 17147
	shr rax, 8                                   # 17152
	ret                                          # 17156
	.fill 27, 1, 204

# vzero(uint32_t *restrict a, uint64_t a_len)
# frame of 32 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_vzero:
	# for (uint64_t i = 0; i < a_len; i++) {
	#   a[i] = 0;
	# }
	movq xmm15, qword ptr [r15 + 16]             # 17184 a_len
	movq rax, xmm15                              # 17190
	and rax, 3                                   # 17195
	movq xmm15, qword ptr [r15 + 16]             # 17199 a_len
	movq rdx, xmm15                              # 17205
	{load} sub rdx, rax                          # 17210
	cmp rdx, 0                                   # 17213
	jbe .L17253                                  # 17217
	{load} xor r14d, r14d                        # 17219
	movq xmm15, qword ptr [r15 + 8]              # 17222 a
	movq r13, xmm15                              # 17228
.L17233:
	pxor xmm0, xmm0                              # 17233
	movdqu xmmword ptr [r13 + 4*r14], xmm0       # 17237 a
	add r14, 4                                   # 17244
	{load} cmp r14, rdx                          # 17248
	jb .L17233                                   # 17251
.L17253:
	movq xmm15, qword ptr [r15 + 16]             # 17253 a_len
	movq rax, xmm15                              # 17259
	{load} cmp rdx, rax                          # 17264
	jae .L17296                                  # 17267
	movq xmm15, qword ptr [r15 + 8]              # 17269 a
	movq r14, xmm15                              # 17275
	{load} xor r13d, r13d                        # 17280
.L17283:
	mov dword ptr [r14 + 4*rdx], r13d            # 17283 a
	add rdx, 1                                   # 17287
	{load} cmp rdx, rax                          # 17291
	jb .L17283                                   # 17294
.L17296:
	{load} xor eax, eax                          # 17296
	ret                                          # 17298
	.fill 29, 1, 204

# commit_to(uint64_t k, uint8_t ct[restrict 64], uint32_t y[restrict 1792], uint32_t w[restrict 2048], const uint32_t A[14336], const uint8_t mu[64], const uint8_t rho[64])
# frame of 1088 bytes at r15: arguments and saved values from 0, b from 64
m_commit_to:
	pxor xmm0, xmm0                              # 17328
	lea rax, [r15 + 64]                          # 17332 &b
	lea rdx, [r15 + 1088]                        # 17336 &next frame
.L17343:
	movdqu xmmword ptr [rax], xmm0               # 17343 zeros
	lea rax, [rax + 16]                          # 17347
	{load} cmp rax, rdx                          # 17351
	jb .L17343                                   # 17354
	# p_mask(k, y, rho);
	movq xmm15, qword ptr [r15]                  # 17356 io
	movq rax, xmm15                              # 17361
	mov qword ptr [r15 + 1088], rax              # 17366 argument io
	movq xmm15, qword ptr [r15 + 8]              # 17373 k
	movq rcx, xmm15                              # 17379
	mov qword ptr [r15 + 1096], rcx              # 17384 argument k
	movq xmm15, qword ptr [r15 + 24]             # 17391 y
	movq rcx, xmm15                              # 17397
	mov qword ptr [r15 + 1104], rcx              # 17402 argument y
	movq xmm15, qword ptr [r15 + 56]             # 17409 rho
	movq rsi, xmm15                              # 17415
	mov qword ptr [r15 + 1112], rsi              # 17420 argument rho
	lea r15, [r15 + 1088]                        # 17427
	call m_mask                                  # 17434
	lea r15, [r15 - 1088]                        # 17439
	# p_famul(w, A, y);
	movq xmm15, qword ptr [r15]                  # 17446 io
	movq rax, xmm15                              # 17451
	mov qword ptr [r15 + 1088], rax              # 17456 argument io
	movq xmm15, qword ptr [r15 + 32]             # 17463 w
	movq rdx, xmm15                              # 17469
	mov qword ptr [r15 + 1096], rdx              # 17474 argument w
	movq xmm15, qword ptr [r15 + 40]             # 17481 A
	movq rcx, xmm15                              # 17487
	mov qword ptr [r15 + 1104], rcx              # 17492 argument A
	movq xmm15, qword ptr [r15 + 24]             # 17499 y
	movq rcx, xmm15                              # 17505
	mov qword ptr [r15 + 1112], rcx              # 17510 argument y
	lea r15, [r15 + 1088]                        # 17517
	call m_famul                                 # 17524
	lea r15, [r15 - 1088]                        # 17529
	# for (uint64_t n = 0; n < 1024; n++) {
	{load} xor r14d, r14d                        # 17536
	movq xmm15, qword ptr [r15 + 32]             # 17539 w
	movq r13, xmm15                              # 17545
.L17550:
	#   uint32_t top_r = p_top(w[2 * n]);   [n=r14 w=r13]
	mov eax, 2                                   # 17550
	imul rax, r14                                # 17555
	mov eax, dword ptr [r13 + 4*rax]             # 17559 w
	#     top: return (((a + 127) >> 7) * 1025 + 2097152) >> 22;   [a=rax]
	add eax, 127                                 # 17564
	shr eax, 7                                   # 17567
	imul eax, eax, 1025                          # 17570
	{load} add eax, 2097152                      # 17576
	shr eax, 22                                  # 17582
	#   uint32_t top_r_2 = p_top(w[2 * n + 1]);   [n=r14 w=r13]
	mov edx, 2                                   # 17585
	imul rdx, r14                                # 17590
	mov edx, dword ptr [r13 + 4*rdx + 4]         # 17594 w+4
	#     top: return (((a + 127) >> 7) * 1025 + 2097152) >> 22;   [a=rdx]
	add edx, 127                                 # 17599
	shr edx, 7                                   # 17602
	imul edx, edx, 1025                          # 17605
	add edx, 2097152                             # 17611
	shr edx, 22                                  # 17617
	#   b[n] = (uint8_t)((top_r & 15) + 16 * (top_r_2 & 15));   [top_r=rax top_r_2=rdx n=r14]
	and eax, 15                                  # 17620
	and edx, 15                                  # 17623
	imul edx, edx, 16                            # 17626
	{load} add eax, edx                          # 17629
	mov byte ptr [r15 + r14 + 64], al            # 17631 b
	# }   [n=r14]
	add r14, 1                                   # 17636
	cmp r14, 1024                                # 17640
	jb .L17550                                   # 17647
	# p_shake256_2(mu, 64, b, 1024, ct, 64);
	movq xmm15, qword ptr [r15]                  # 17649 io
	movq rax, xmm15                              # 17654
	mov qword ptr [r15 + 1088], rax              # 17659 argument io
	movq xmm15, qword ptr [r15 + 48]             # 17666 mu
	movq rax, xmm15                              # 17672
	mov qword ptr [r15 + 1096], rax              # 17677 argument m0
	mov eax, 64                                  # 17684
	mov qword ptr [r15 + 1104], rax              # 17689 argument m0_len
	lea rdx, [r15 + 64]                          # 17696 &b
	mov qword ptr [r15 + 1112], rdx              # 17700 argument m1
	mov ecx, 1024                                # 17707
	mov qword ptr [r15 + 1120], rcx              # 17712 argument m1_len
	movq xmm15, qword ptr [r15 + 16]             # 17719 ct
	movq rsi, xmm15                              # 17725
	mov qword ptr [r15 + 1128], rsi              # 17730 argument out
	mov qword ptr [r15 + 1136], rax              # 17737 argument out_len
	lea r15, [r15 + 1088]                        # 17744
	call m_shake256_2                            # 17751
	lea r15, [r15 - 1088]                        # 17756
	{load} xor eax, eax                          # 17763
	ret                                          # 17765
	.fill 26, 1, 204

# mask(uint64_t k, uint32_t y[restrict 1792], const uint8_t rho[64])
# frame of 704 bytes at r15: arguments and saved values from 0, b from 48, ix from 688
m_mask:
	pxor xmm0, xmm0                              # 17792
	lea rax, [r15 + 48]                          # 17796 &b
	lea rdx, [r15 + 704]                         # 17800 &next frame
.L17807:
	movdqu xmmword ptr [rax], xmm0               # 17807 zeros
	lea rax, [rax + 16]                          # 17811
	{load} cmp rax, rdx                          # 17815
	jb .L17807                                   # 17818
	# for (uint64_t r = 0; r < 7; r++) {
	{load} xor r14d, r14d                        # 17820
	movq xmm15, qword ptr [r15]                  # 17823 io
	movq r13, xmm15                              # 17828
	movq xmm15, qword ptr [r15 + 8]              # 17833 k
	movq r12, xmm15                              # 17839
	movq xmm15, qword ptr [r15 + 24]             # 17844 rho
	movq rbx, xmm15                              # 17850
.L17855:
	#   ix[0] = (uint8_t)(k + r);   [k=r12 r=r14]
	lea rax, [r12 + r14]                         # 17855
	movzx eax, al                                # 17859
	mov byte ptr [r15 + 688], al                 # 17862 ix
	#   ix[1] = (uint8_t)((k + r) >> 8);   [k=r12 r=r14]
	lea rax, [r12 + r14]                         # 17869
	shr rax, 8                                   # 17873
	movzx eax, al                                # 17877
	mov byte ptr [r15 + 689], al                 # 17880 ix+1
	#   p_shake256_2(rho, 64, ix, 2, b, 640);   [rho=rbx io=r13]
	mov qword ptr [r15 + 32], r14                # 17887 r
	mov qword ptr [r15 + 704], r13               # 17891 argument io
	mov qword ptr [r15 + 712], rbx               # 17898 argument m0
	mov eax, 64                                  # 17905
	mov qword ptr [r15 + 720], rax               # 17910 argument m0_len
	lea rdx, [r15 + 688]                         # 17917 &ix
	mov qword ptr [r15 + 728], rdx               # 17924 argument m1
	mov ecx, 2                                   # 17931
	mov qword ptr [r15 + 736], rcx               # 17936 argument m1_len
	lea rsi, [r15 + 48]                          # 17943 &b
	mov qword ptr [r15 + 744], rsi               # 17947 argument out
	mov edi, 640                                 # 17954
	mov qword ptr [r15 + 752], rdi               # 17959 argument out_len
	lea r15, [r15 + 704]                         # 17966
	call m_shake256_2                            # 17973
	lea r15, [r15 - 704]                         # 17978
	#   p_unpack20(y + 256 * r, 256, b, 640);
	mov eax, 256                                 # 17985
	movq xmm15, qword ptr [r15 + 32]             # 17990 r
	movq rdx, xmm15                              # 17996
	imul rax, rdx                                # 18001
	movq xmm15, qword ptr [r15 + 16]             # 18005 y
	movq rcx, xmm15                              # 18011
	lea rax, [rcx + 4*rax]                       # 18016
	mov qword ptr [r15 + 712], rax               # 18020 argument a
	movq xmm15, qword ptr [r15]                  # 18027 io
	movq rax, xmm15                              # 18032
	mov qword ptr [r15 + 704], rax               # 18037 argument io
	mov esi, 256                                 # 18044
	mov qword ptr [r15 + 720], rsi               # 18049 argument a_len
	lea rdi, [r15 + 48]                          # 18056 &b
	mov qword ptr [r15 + 728], rdi               # 18060 argument o
	mov r8d, 640                                 # 18067
	mov qword ptr [r15 + 736], r8                # 18073 argument o_len
	lea r15, [r15 + 704]                         # 18080
	call m_unpack20                              # 18087
	lea r15, [r15 - 704]                         # 18092
	# }
	movq xmm15, qword ptr [r15 + 32]             # 18099 r
	movq r14, xmm15                              # 18105
	add r14, 1                                   # 18110
	movq xmm15, qword ptr [r15]                  # 18114 io
	movq r13, xmm15                              # 18119
	movq xmm15, qword ptr [r15 + 8]              # 18124 k
	movq r12, xmm15                              # 18130
	movq xmm15, qword ptr [r15 + 24]             # 18135 rho
	movq rbx, xmm15                              # 18141
	cmp r14, 7                                   # 18146
	jb .L17855                                   # 18150
	# p_ffrom(524288, y, 1792);   [io=r13]
	mov qword ptr [r15 + 704], r13               # 18156 argument io
	mov eax, 524288                              # 18163
	mov qword ptr [r15 + 712], rax               # 18168 argument x
	movq xmm15, qword ptr [r15 + 16]             # 18175 y
	movq rdx, xmm15                              # 18181
	mov qword ptr [r15 + 720], rdx               # 18186 argument a
	mov edx, 1792                                # 18193
	mov qword ptr [r15 + 728], rdx               # 18198 argument a_len
	lea r15, [r15 + 704]                         # 18205
	call m_ffrom                                 # 18212
	lea r15, [r15 - 704]                         # 18217
	{load} xor eax, eax                          # 18224
	ret                                          # 18226
	.fill 29, 1, 204

# unpack20(uint32_t *restrict a, uint64_t a_len, const uint8_t *o, uint64_t o_len)
# frame of 48 bytes at r15: arguments and saved values from 0
m_unpack20:
	# for (uint64_t i = 0, i_end = a_len >> 1; i < i_end; i++) {
	movq xmm15, qword ptr [r15 + 16]             # 18256 a_len
	movq rax, xmm15                              # 18262
	shr rax, offset one                          # 18267
	cmp rax, 0                                   # 18271
	jbe .L18379                                  # 18275
	{load} xor r14d, r14d                        # 18277
	movq xmm15, qword ptr [r15 + 8]              # 18280 a
	movq r13, xmm15                              # 18286
	movq xmm15, qword ptr [r15 + 24]             # 18291 o
	movq r12, xmm15                              # 18297
.L18302:
	#   uint32_t load32_r = p_load32(o + 5 * i);   [i=r14 o=r12]
	mov edx, 5                                   # 18302
	imul rdx, r14                                # 18307
	lea rdx, [r12 + rdx]                         # 18311
	#     load32: return s[0] + ((uint32_t)s[1] << 8) + ((uint32_t)s[2] << 16) + ((uint32_t)s[3] << 24);
	mov edx, dword ptr [rdx]                     # 18315
	#   a[2 * i] = load32_r & 0xfffff;   [i=r14 load32_r=rdx a=r13]
	mov ecx, 2                                   # 18317
	imul rcx, r14                                # 18322
	and edx, 1048575                             # 18326
	mov dword ptr [r13 + 4*rcx], edx             # 18332 a
	#   uint32_t load32_r_2 = p_load32(o + (5 * i + 1));   [i=r14 o=r12]
	mov edx, 5                                   # 18337
	imul rdx, r14                                # 18342
	lea rdx, [r12 + rdx + 1]                     # 18346
	#     load32: return s[0] + ((uint32_t)s[1] << 8) + ((uint32_t)s[2] << 16) + ((uint32_t)s[3] << 24);
	mov edx, dword ptr [rdx]                     # 18351
	#   a[2 * i + 1] = load32_r_2 >> 12;   [i=r14 load32_r_2=rdx a=r13]
	mov ecx, 2                                   # 18353
	imul rcx, r14                                # 18358
	shr edx, 12                                  # 18362
	mov dword ptr [r13 + 4*rcx + 4], edx         # 18365 a+4
	# }   [i=r14 i_end=rax]
	add r14, 1                                   # 18370
	{load} cmp r14, rax                          # 18374
	jb .L18302                                   # 18377
.L18379:
	{load} xor eax, eax                          # 18379
	ret                                          # 18381
	.fill 18, 1, 204

# unpack13(uint32_t *restrict a, uint64_t a_len, const uint8_t *o, uint64_t o_len)
# frame of 48 bytes at r15: arguments and saved values from 0
m_unpack13:
	# for (uint64_t i = 0, i_end = a_len >> 3; i < i_end; i++) {
	movq xmm15, qword ptr [r15 + 16]             # 18400 a_len
	movq rax, xmm15                              # 18406
	shr rax, 3                                   # 18411
	cmp rax, 0                                   # 18415
	jbe .L18703                                  # 18419
	{load} xor r14d, r14d                        # 18425
	movq xmm15, qword ptr [r15 + 8]              # 18428 a
	movq r13, xmm15                              # 18434
	movq xmm15, qword ptr [r15 + 24]             # 18439 o
	movq r12, xmm15                              # 18445
.L18450:
	#   uint64_t x = p_load64(o + 13 * i);   [i=r14 o=r12]
	mov edx, 13                                  # 18450
	imul rdx, r14                                # 18455
	lea rdx, [r12 + rdx]                         # 18459
	#     load64: uint32_t load32_r = p_load32(s);
	#     load64: uint32_t load32_r_2 = p_load32(s + 4);
	#     load64: return load32_r + ((uint64_t)load32_r_2 << 32);
	mov rdx, qword ptr [rdx]                     # 18463
	#   uint64_t y = p_load64(o + (13 * i + 5));   [i=r14 o=r12]
	mov ecx, 13                                  # 18466
	imul rcx, r14                                # 18471
	lea rcx, [r12 + rcx + 5]                     # 18475
	#     load64: uint32_t load32_r = p_load32(s);
	#     load64: uint32_t load32_r_2 = p_load32(s + 4);
	#     load64: return load32_r + ((uint64_t)load32_r_2 << 32);
	mov rcx, qword ptr [rcx]                     # 18480
	#   a[8 * i] = (uint32_t)(x & 0x1fff);   [i=r14 x=rdx a=r13]
	mov esi, 8                                   # 18483
	imul rsi, r14                                # 18488
	{load} mov rdi, rdx                          # 18492
	and rdi, 8191                                # 18495
	mov dword ptr [r13 + 4*rsi], edi             # 18502 a
	#   a[8 * i + 1] = (uint32_t)((x >> 13) & 0x1fff);   [i=r14 x=rdx a=r13]
	mov esi, 8                                   # 18507
	imul rsi, r14                                # 18512
	{load} mov rdi, rdx                          # 18516
	shr rdi, 13                                  # 18519
	and rdi, 8191                                # 18523
	mov dword ptr [r13 + 4*rsi + 4], edi         # 18530 a+4
	#   a[8 * i + 2] = (uint32_t)((x >> 26) & 0x1fff);   [i=r14 x=rdx a=r13]
	mov esi, 8                                   # 18535
	imul rsi, r14                                # 18540
	{load} mov rdi, rdx                          # 18544
	shr rdi, 26                                  # 18547
	and rdi, 8191                                # 18551
	mov dword ptr [r13 + 4*rsi + 8], edi         # 18558 a+8
	#   a[8 * i + 3] = (uint32_t)((x >> 39) & 0x1fff);   [i=r14 x=rdx a=r13]
	mov esi, 8                                   # 18563
	imul rsi, r14                                # 18568
	shr rdx, 39                                  # 18572
	and rdx, 8191                                # 18576
	mov dword ptr [r13 + 4*rsi + 12], edx        # 18583 a+12
	#   a[8 * i + 4] = (uint32_t)((y >> 12) & 0x1fff);   [i=r14 y=rcx a=r13]
	mov edx, 8                                   # 18588
	imul rdx, r14                                # 18593
	{load} mov rsi, rcx                          # 18597
	shr rsi, 12                                  # 18600
	and rsi, 8191                                # 18604
	mov dword ptr [r13 + 4*rdx + 16], esi        # 18611 a+16
	#   a[8 * i + 5] = (uint32_t)((y >> 25) & 0x1fff);   [i=r14 y=rcx a=r13]
	mov edx, 8                                   # 18616
	imul rdx, r14                                # 18621
	{load} mov rsi, rcx                          # 18625
	shr rsi, 25                                  # 18628
	and rsi, 8191                                # 18632
	mov dword ptr [r13 + 4*rdx + 20], esi        # 18639 a+20
	#   a[8 * i + 6] = (uint32_t)((y >> 38) & 0x1fff);   [i=r14 y=rcx a=r13]
	mov edx, 8                                   # 18644
	imul rdx, r14                                # 18649
	{load} mov rsi, rcx                          # 18653
	shr rsi, 38                                  # 18656
	and rsi, 8191                                # 18660
	mov dword ptr [r13 + 4*rdx + 24], esi        # 18667 a+24
	#   a[8 * i + 7] = (uint32_t)(y >> 51);   [i=r14 y=rcx a=r13]
	mov edx, 8                                   # 18672
	imul rdx, r14                                # 18677
	shr rcx, 51                                  # 18681
	mov dword ptr [r13 + 4*rdx + 28], ecx        # 18685 a+28
	# }   [i=r14 i_end=rax]
	add r14, 1                                   # 18690
	{load} cmp r14, rax                          # 18694
	jb .L18450                                   # 18697
.L18703:
	{load} xor eax, eax                          # 18703
	ret                                          # 18705
	.fill 30, 1, 204

# secrets(uint32_t s[restrict 2048], const uint8_t x[1440])
# frame of 7200 bytes at r15: arguments and saved values from 0, t from 32
m_secrets:
	pxor xmm0, xmm0                              # 18736
	lea rax, [r15 + 32]                          # 18740 &t
	lea rdx, [r15 + 7200]                        # 18744 &next frame
.L18751:
	movdqu xmmword ptr [rax], xmm0               # 18751 zeros
	lea rax, [rax + 16]                          # 18755
	{load} cmp rax, rdx                          # 18759
	jb .L18751                                   # 18762
	# p_unpack3(t, 1792, x, 672);
	movq xmm15, qword ptr [r15]                  # 18764 io
	movq rax, xmm15                              # 18769
	mov qword ptr [r15 + 7200], rax              # 18774 argument io
	lea rcx, [r15 + 32]                          # 18781 &t
	mov qword ptr [r15 + 7208], rcx              # 18785 argument a
	mov esi, 1792                                # 18792
	mov qword ptr [r15 + 7216], rsi              # 18797 argument a_len
	movq xmm15, qword ptr [r15 + 16]             # 18804 x
	movq rdi, xmm15                              # 18810
	mov qword ptr [r15 + 7224], rdi              # 18815 argument o
	mov r8d, 672                                 # 18822
	mov qword ptr [r15 + 7232], r8               # 18828 argument o_len
	lea r15, [r15 + 7200]                        # 18835
	call m_unpack3                               # 18842
	lea r15, [r15 - 7200]                        # 18847
	# p_unpack3(s, 2048, x + 672, 768);
	movq xmm15, qword ptr [r15 + 16]             # 18854 x
	movq rax, xmm15                              # 18860
	lea rax, [rax + 672]                         # 18865
	mov qword ptr [r15 + 7224], rax              # 18872 argument o
	movq xmm15, qword ptr [r15]                  # 18879 io
	movq rax, xmm15                              # 18884
	mov qword ptr [r15 + 7200], rax              # 18889 argument io
	movq xmm15, qword ptr [r15 + 8]              # 18896 s
	movq rdx, xmm15                              # 18902
	mov qword ptr [r15 + 7208], rdx              # 18907 argument a
	mov ecx, 2048                                # 18914
	mov qword ptr [r15 + 7216], rcx              # 18919 argument a_len
	mov esi, 768                                 # 18926
	mov qword ptr [r15 + 7232], rsi              # 18931 argument o_len
	lea r15, [r15 + 7200]                        # 18938
	call m_unpack3                               # 18945
	lea r15, [r15 - 7200]                        # 18950
	# p_joint(s, t);
	movq xmm15, qword ptr [r15]                  # 18957 io
	movq rax, xmm15                              # 18962
	mov qword ptr [r15 + 7200], rax              # 18967 argument io
	movq xmm15, qword ptr [r15 + 8]              # 18974 s
	movq rdx, xmm15                              # 18980
	mov qword ptr [r15 + 7208], rdx              # 18985 argument a
	lea rcx, [r15 + 32]                          # 18992 &t
	mov qword ptr [r15 + 7216], rcx              # 18996 argument b
	lea r15, [r15 + 7200]                        # 19003
	call m_joint                                 # 19010
	lea r15, [r15 - 7200]                        # 19015
	# p_turn(2, s + 1792, 256);
	movq xmm15, qword ptr [r15 + 8]              # 19022 s
	movq rax, xmm15                              # 19028
	lea rdx, [rax + 7168]                        # 19033
	mov qword ptr [r15 + 7216], rdx              # 19040 argument a
	movq xmm15, qword ptr [r15]                  # 19047 io
	movq rdx, xmm15                              # 19052
	mov qword ptr [r15 + 7200], rdx              # 19057 argument io
	mov ecx, 2                                   # 19064
	mov qword ptr [r15 + 7208], rcx              # 19069 argument x
	mov esi, 256                                 # 19076
	mov qword ptr [r15 + 7224], rsi              # 19081 argument a_len
	lea r15, [r15 + 7200]                        # 19088
	call m_turn                                  # 19095
	lea r15, [r15 - 7200]                        # 19100
	# p_lower(s, 2048);
	movq xmm15, qword ptr [r15]                  # 19107 io
	movq rax, xmm15                              # 19112
	mov qword ptr [r15 + 7200], rax              # 19117 argument io
	movq xmm15, qword ptr [r15 + 8]              # 19124 s
	movq rdx, xmm15                              # 19130
	mov qword ptr [r15 + 7208], rdx              # 19135 argument a
	mov ecx, 2048                                # 19142
	mov qword ptr [r15 + 7216], rcx              # 19147 argument a_len
	lea r15, [r15 + 7200]                        # 19154
	call m_lower                                 # 19161
	lea r15, [r15 - 7200]                        # 19166
	# p_fntts(s, 2048);
	movq xmm15, qword ptr [r15]                  # 19173 io
	movq rax, xmm15                              # 19178
	mov qword ptr [r15 + 7200], rax              # 19183 argument io
	movq xmm15, qword ptr [r15 + 8]              # 19190 s
	movq rax, xmm15                              # 19196
	mov qword ptr [r15 + 7208], rax              # 19201 argument a
	mov eax, 2048                                # 19208
	mov qword ptr [r15 + 7216], rax              # 19213 argument a_len
	lea r15, [r15 + 7200]                        # 19220
	call m_fntts                                 # 19227
	lea r15, [r15 - 7200]                        # 19232
	{load} xor eax, eax                          # 19239
	ret                                          # 19241
	.fill 22, 1, 204

# fntts(uint32_t *restrict a, uint64_t a_len)
# frame of 32 bytes at r15: arguments and saved values from 0
m_fntts:
	# for (uint64_t i = 0, i_end = a_len >> 8; i < i_end; i++) {
	movq xmm15, qword ptr [r15 + 16]             # 19264 a_len
	movq rax, xmm15                              # 19270
	shr rax, 8                                   # 19275
	cmp rax, 0                                   # 19279
	jbe .L19403                                  # 19283
	mov qword ptr [r15 + 16], rax                # 19285 i_end
	{load} xor r14d, r14d                        # 19289
	movq xmm15, qword ptr [r15]                  # 19292 io
	movq r13, xmm15                              # 19297
	movq xmm15, qword ptr [r15 + 8]              # 19302 a
	movq r12, xmm15                              # 19308
.L19313:
	#   p_fntt(a + 256 * i);   [i=r14 a=r12 io=r13]
	mov eax, 256                                 # 19313
	imul rax, r14                                # 19318
	lea rax, [r12 + 4*rax]                       # 19322
	mov qword ptr [r15 + 24], r14                # 19326 i
	mov qword ptr [r15 + 32], r13                # 19330 argument io
	mov qword ptr [r15 + 40], rax                # 19334 argument a
	lea r15, [r15 + 32]                          # 19338
	call m_fntt                                  # 19342
	lea r15, [r15 - 32]                          # 19347
	# }
	movq xmm15, qword ptr [r15 + 24]             # 19351 i
	movq r14, xmm15                              # 19357
	add r14, 1                                   # 19362
	movq xmm15, qword ptr [r15]                  # 19366 io
	movq r13, xmm15                              # 19371
	movq xmm15, qword ptr [r15 + 8]              # 19376 a
	movq r12, xmm15                              # 19382
	movq xmm15, qword ptr [r15 + 16]             # 19387 i_end
	movq rax, xmm15                              # 19393
	{load} cmp r14, rax                          # 19398
	jb .L19313                                   # 19401
.L19403:
	{load} xor eax, eax                          # 19403
	ret                                          # 19405
	.fill 18, 1, 204

# fntt(uint32_t a[restrict 256])
# frame of 16 bytes at r15: arguments and saved values from 0
m_fntt:
	# p_forth(a);
	movq xmm15, qword ptr [r15]                  # 19424 io
	movq rax, xmm15                              # 19429
	mov qword ptr [r15 + 16], rax                # 19434 argument io
	movq xmm15, qword ptr [r15 + 8]              # 19438 a
	movq rdx, xmm15                              # 19444
	mov qword ptr [r15 + 24], rdx                # 19449 argument a
	lea r15, [r15 + 16]                          # 19453
	call m_forth                                 # 19457
	lea r15, [r15 - 16]                          # 19462
	# p_fold(a, 256);
	movq xmm15, qword ptr [r15]                  # 19466 io
	movq rax, xmm15                              # 19471
	mov qword ptr [r15 + 16], rax                # 19476 argument io
	movq xmm15, qword ptr [r15 + 8]              # 19480 a
	movq rdx, xmm15                              # 19486
	mov qword ptr [r15 + 24], rdx                # 19491 argument a
	mov ecx, 256                                 # 19495
	mov qword ptr [r15 + 32], rcx                # 19500 argument a_len
	lea r15, [r15 + 16]                          # 19504
	call m_fold                                  # 19508
	lea r15, [r15 - 16]                          # 19513
	# p_lower(a, 256);
	movq xmm15, qword ptr [r15]                  # 19517 io
	movq rax, xmm15                              # 19522
	mov qword ptr [r15 + 16], rax                # 19527 argument io
	movq xmm15, qword ptr [r15 + 8]              # 19531 a
	movq rax, xmm15                              # 19537
	mov qword ptr [r15 + 24], rax                # 19542 argument a
	mov eax, 256                                 # 19546
	mov qword ptr [r15 + 32], rax                # 19551 argument a_len
	lea r15, [r15 + 16]                          # 19555
	call m_lower                                 # 19559
	lea r15, [r15 - 16]                          # 19564
	{load} xor eax, eax                          # 19568
	ret                                          # 19570
	.fill 29, 1, 204

# joint(uint32_t a[restrict 1792], const uint32_t b[1792])
# frame of 32 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_joint:
	# for (uint64_t i = 0; i < 1792; i++) {
	#   a[i] = 8384515 - b[i] - (a[i] << 11);
	# }
	mov eax, 8384515                             # 19600
	movq xmm0, rax                               # 19605
	pshufd xmm0, xmm0, 0                         # 19610
	{load} xor r14d, r14d                        # 19615
	movq xmm15, qword ptr [r15 + 8]              # 19618 a
	movq r13, xmm15                              # 19624
	movq xmm15, qword ptr [r15 + 16]             # 19629 b
	movq r12, xmm15                              # 19635
.L19640:
	movdqu xmm1, xmmword ptr [r12 + 4*r14]       # 19640 b
	movdqa xmm2, xmm0                            # 19646
	psubd xmm2, xmm1                             # 19650
	movdqu xmm1, xmmword ptr [r13 + 4*r14]       # 19654 a
	pslld xmm1, 11                               # 19661
	psubd xmm2, xmm1                             # 19666
	movdqu xmmword ptr [r13 + 4*r14], xmm2       # 19670 a
	add r14, 4                                   # 19677
	cmp r14, 1792                                # 19681
	jb .L19640                                   # 19688
	{load} xor eax, eax                          # 19690
	ret                                          # 19692
	.fill 19, 1, 204

# unpack3(uint32_t *restrict a, uint64_t a_len, const uint8_t *o, uint64_t o_len)
# frame of 48 bytes at r15: arguments and saved values from 0
m_unpack3:
	# p_unpack(3, a, a_len, o, o_len);
	movq xmm15, qword ptr [r15]                  # 19712 io
	movq rax, xmm15                              # 19717
	mov qword ptr [r15 + 48], rax                # 19722 argument io
	mov eax, 3                                   # 19726
	mov qword ptr [r15 + 56], rax                # 19731 argument c
	movq xmm15, qword ptr [r15 + 8]              # 19735 a
	movq rdx, xmm15                              # 19741
	mov qword ptr [r15 + 64], rdx                # 19746 argument a
	movq xmm15, qword ptr [r15 + 16]             # 19750 a_len
	movq rdx, xmm15                              # 19756
	mov qword ptr [r15 + 72], rdx                # 19761 argument a_len
	movq xmm15, qword ptr [r15 + 24]             # 19765 o
	movq rdx, xmm15                              # 19771
	mov qword ptr [r15 + 80], rdx                # 19776 argument o
	movq xmm15, qword ptr [r15 + 32]             # 19780 o_len
	movq rdx, xmm15                              # 19786
	mov qword ptr [r15 + 88], rdx                # 19791 argument o_len
	lea r15, [r15 + 48]                          # 19795
	call m_unpack                                # 19799
	lea r15, [r15 - 48]                          # 19804
	{load} xor eax, eax                          # 19808
	ret                                          # 19810
	.fill 29, 1, 204

# unpack(uint64_t c, uint32_t *restrict a, uint64_t a_len, const uint8_t *o, uint64_t o_len)
# frame of 48 bytes at r15: arguments and saved values from 0
m_unpack:
	# uint64_t acc = 0;
	# for (uint64_t i = 0; i < a_len; i++) {
	movq xmm15, qword ptr [r15 + 24]             # 19840 a_len
	movq rax, xmm15                              # 19846
	cmp rax, 0                                   # 19851
	jbe .L20018                                  # 19855
	{load} xor r14d, r14d                        # 19861
	{load} xor r13d, r13d                        # 19864
	movq xmm15, qword ptr [r15 + 8]              # 19867 c
	movq r12, xmm15                              # 19873
	movq xmm15, qword ptr [r15 + 16]             # 19878 a
	movq rbx, xmm15                              # 19884
	movq xmm15, qword ptr [r15 + 32]             # 19889 o
	movq r11, xmm15                              # 19895
.L19900:
	#   for (uint64_t p = (i * c + 7) >> 3, p_end = ((i + 1) * c + 7) >> 3; p < p_end; p++) {   [i=r13 c=r12]
	{load} mov rdx, r13                          # 19900
	imul rdx, r12                                # 19903
	add rdx, 7                                   # 19907
	shr rdx, 3                                   # 19911
	lea rcx, [r13 + 1]                           # 19915
	imul rcx, r12                                # 19919
	add rcx, 7                                   # 19923
	shr rcx, 3                                   # 19927
	{load} cmp rdx, rcx                          # 19931
	jae .L19984                                  # 19934
.L19936:
	#     acc += (uint64_t)o[p] << (8 * p - i * c);   [o=r11 p=rdx i=r13 c=r12 acc=r14]
	movzx esi, byte ptr [r11 + rdx]              # 19936 o
	mov edi, 8                                   # 19941
	imul rdi, rdx                                # 19946
	{load} mov r8, r13                           # 19950
	imul r8, r12                                 # 19953
	{load} sub rdi, r8                           # 19957
	{load} mov r8, rcx                           # 19960
	{load} mov rcx, rdi                          # 19963
	shl rsi, cl                                  # 19966
	{load} add r14, rsi                          # 19969
	#   }   [p=rdx p_end=r8]
	add rdx, 1                                   # 19972
	{load} mov rcx, r8                           # 19976
	{load} cmp rdx, rcx                          # 19979
	jb .L19936                                   # 19982
.L19984:
	#   a[i] = (uint32_t)(acc & (((uint64_t)1 << c) - 1));   [c=r12 acc=r14 a=rbx i=r13]
	{load} mov rcx, r12                          # 19984
	mov edx, 1                                   # 19987
	shl rdx, cl                                  # 19992
	sub rdx, 1                                   # 19995
	{load} and rdx, r14                          # 19999
	mov dword ptr [rbx + 4*r13], edx             # 20002 a
	#   acc = acc >> c;   [acc=r14 c=rcx]
	shr r14, cl                                  # 20006
	# }   [i=r13]
	add r13, 1                                   # 20009
	{load} cmp r13, rax                          # 20013
	jb .L19900                                   # 20016
.L20018:
	{load} xor eax, eax                          # 20018
	ret                                          # 20020
	.fill 27, 1, 204

# bcopy(uint8_t *restrict a, uint64_t a_len, const uint8_t *b, uint64_t b_len)
# frame of 48 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_bcopy:
	# for (uint64_t i = 0; i < a_len; i++) {
	#   a[i] = b[i];
	# }
	movq xmm15, qword ptr [r15 + 16]             # 20048 a_len
	movq rax, xmm15                              # 20054
	and rax, 15                                  # 20059
	movq xmm15, qword ptr [r15 + 16]             # 20063 a_len
	movq rdx, xmm15                              # 20069
	{load} sub rdx, rax                          # 20074
	cmp rdx, 0                                   # 20077
	jbe .L20130                                  # 20081
	{load} xor r14d, r14d                        # 20083
	movq xmm15, qword ptr [r15 + 8]              # 20086 a
	movq r13, xmm15                              # 20092
	movq xmm15, qword ptr [r15 + 24]             # 20097 b
	movq r12, xmm15                              # 20103
.L20108:
	movdqu xmm0, xmmword ptr [r12 + r14]         # 20108 b
	movdqu xmmword ptr [r13 + r14], xmm0         # 20114 a
	add r14, 16                                  # 20121
	{load} cmp r14, rdx                          # 20125
	jb .L20108                                   # 20128
.L20130:
	movq xmm15, qword ptr [r15 + 16]             # 20130 a_len
	movq rax, xmm15                              # 20136
	{load} cmp rdx, rax                          # 20141
	jae .L20187                                  # 20144
	movq xmm15, qword ptr [r15 + 8]              # 20146 a
	movq r14, xmm15                              # 20152
	movq xmm15, qword ptr [r15 + 24]             # 20157 b
	movq r13, xmm15                              # 20163
.L20168:
	movzx ecx, byte ptr [r13 + rdx]              # 20168 b
	mov byte ptr [r14 + rdx], cl                 # 20174 a
	add rdx, 1                                   # 20178
	{load} cmp rdx, rax                          # 20182
	jb .L20168                                   # 20185
.L20187:
	{load} xor eax, eax                          # 20187
	ret                                          # 20189
	.fill 18, 1, 204

# split(uint32_t u[restrict 2048], uint32_t t[restrict 2048])
# frame of 32 bytes at r15: arguments and saved values from 0
m_split:
	# for (uint64_t n = 0; n < 2048; n++) {
	{load} xor r14d, r14d                        # 20208
	movq xmm15, qword ptr [r15 + 8]              # 20211 u
	movq r13, xmm15                              # 20217
	movq xmm15, qword ptr [r15 + 16]             # 20222 t
	movq r12, xmm15                              # 20228
.L20233:
	#   uint32_t a = (t[n] + 0xfff) >> 13;   [t=r12 n=r14]
	mov eax, dword ptr [r12 + 4*r14]             # 20233 t
	{load} add eax, 4095                         # 20237
	shr eax, 13                                  # 20243
	#   u[n] = a;   [u=r13 n=r14 a=rax]
	mov dword ptr [r13 + 4*r14], eax             # 20246 u
	#   t[n] = 4096 + (a << 13) - t[n];   [a=rax t=r12 n=r14]
	shl eax, 13                                  # 20251
	{load} add eax, 4096                         # 20254
	mov edx, dword ptr [r12 + 4*r14]             # 20260 t
	{load} sub eax, edx                          # 20264
	mov dword ptr [r12 + 4*r14], eax             # 20266 t
	# }   [n=r14]
	add r14, 1                                   # 20270
	cmp r14, 2048                                # 20274
	jb .L20233                                   # 20281
	{load} xor eax, eax                          # 20283
	ret                                          # 20285
	.fill 18, 1, 204

# fabar(uint32_t w[restrict 2048], const uint32_t A[14336], const uint32_t y[3840])
# frame of 32 bytes at r15: arguments and saved values from 0
m_fabar:
	# p_famul(w, A, y);
	movq xmm15, qword ptr [r15]                  # 20304 io
	movq rax, xmm15                              # 20309
	mov qword ptr [r15 + 32], rax                # 20314 argument io
	movq xmm15, qword ptr [r15 + 8]              # 20318 w
	movq rdx, xmm15                              # 20324
	mov qword ptr [r15 + 40], rdx                # 20329 argument w
	movq xmm15, qword ptr [r15 + 16]             # 20333 A
	movq rcx, xmm15                              # 20339
	mov qword ptr [r15 + 48], rcx                # 20344 argument A
	movq xmm15, qword ptr [r15 + 24]             # 20348 y
	movq rcx, xmm15                              # 20354
	mov qword ptr [r15 + 56], rcx                # 20359 argument y
	lea r15, [r15 + 32]                          # 20363
	call m_famul                                 # 20367
	lea r15, [r15 - 32]                          # 20372
	# p_fadd(w, 2048, y + 1792, 2048);
	movq xmm15, qword ptr [r15 + 24]             # 20376 y
	movq rax, xmm15                              # 20382
	lea rax, [rax + 7168]                        # 20387
	mov qword ptr [r15 + 56], rax                # 20394 argument b
	movq xmm15, qword ptr [r15]                  # 20398 io
	movq rax, xmm15                              # 20403
	mov qword ptr [r15 + 32], rax                # 20408 argument io
	movq xmm15, qword ptr [r15 + 8]              # 20412 w
	movq rax, xmm15                              # 20418
	mov qword ptr [r15 + 40], rax                # 20423 argument a
	mov eax, 2048                                # 20427
	mov qword ptr [r15 + 48], rax                # 20432 argument a_len
	mov qword ptr [r15 + 64], rax                # 20436 argument b_len
	lea r15, [r15 + 32]                          # 20440
	call m_fadd                                  # 20444
	lea r15, [r15 - 32]                          # 20449
	{load} xor eax, eax                          # 20453
	ret                                          # 20455
	.fill 24, 1, 204

# fadd(uint32_t *restrict a, uint64_t a_len, const uint32_t *b, uint64_t b_len)
# frame of 48 bytes at r15: arguments and saved values from 0
m_fadd:
	# p_plus(a, a_len, b, b_len);
	movq xmm15, qword ptr [r15]                  # 20480 io
	movq rax, xmm15                              # 20485
	mov qword ptr [r15 + 48], rax                # 20490 argument io
	movq xmm15, qword ptr [r15 + 8]              # 20494 a
	movq rdx, xmm15                              # 20500
	mov qword ptr [r15 + 56], rdx                # 20505 argument a
	movq xmm15, qword ptr [r15 + 16]             # 20509 a_len
	movq rcx, xmm15                              # 20515
	mov qword ptr [r15 + 64], rcx                # 20520 argument a_len
	movq xmm15, qword ptr [r15 + 24]             # 20524 b
	movq rsi, xmm15                              # 20530
	mov qword ptr [r15 + 72], rsi                # 20535 argument b
	movq xmm15, qword ptr [r15 + 32]             # 20539 b_len
	movq rsi, xmm15                              # 20545
	mov qword ptr [r15 + 80], rsi                # 20550 argument b_len
	lea r15, [r15 + 48]                          # 20554
	call m_plus                                  # 20558
	lea r15, [r15 - 48]                          # 20563
	# p_lower(a, a_len);
	movq xmm15, qword ptr [r15]                  # 20567 io
	movq rax, xmm15                              # 20572
	mov qword ptr [r15 + 48], rax                # 20577 argument io
	movq xmm15, qword ptr [r15 + 8]              # 20581 a
	movq rax, xmm15                              # 20587
	mov qword ptr [r15 + 56], rax                # 20592 argument a
	movq xmm15, qword ptr [r15 + 16]             # 20596 a_len
	movq rax, xmm15                              # 20602
	mov qword ptr [r15 + 64], rax                # 20607 argument a_len
	lea r15, [r15 + 48]                          # 20611
	call m_lower                                 # 20615
	lea r15, [r15 - 48]                          # 20620
	{load} xor eax, eax                          # 20624
	ret                                          # 20626
	.fill 29, 1, 204

# plus(uint32_t *restrict a, uint64_t a_len, const uint32_t *b, uint64_t b_len)
# frame of 48 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_plus:
	# for (uint64_t i = 0; i < a_len; i++) {
	#   a[i] += b[i];
	# }
	movq xmm15, qword ptr [r15 + 16]             # 20656 a_len
	movq rax, xmm15                              # 20662
	and rax, 3                                   # 20667
	movq xmm15, qword ptr [r15 + 16]             # 20671 a_len
	movq rdx, xmm15                              # 20677
	{load} sub rdx, rax                          # 20682
	cmp rdx, 0                                   # 20685
	jbe .L20749                                  # 20689
	{load} xor r14d, r14d                        # 20691
	movq xmm15, qword ptr [r15 + 8]              # 20694 a
	movq r13, xmm15                              # 20700
	movq xmm15, qword ptr [r15 + 24]             # 20705 b
	movq r12, xmm15                              # 20711
.L20716:
	movdqu xmm0, xmmword ptr [r13 + 4*r14]       # 20716 a
	movdqu xmm1, xmmword ptr [r12 + 4*r14]       # 20723 b
	paddd xmm0, xmm1                             # 20729
	movdqu xmmword ptr [r13 + 4*r14], xmm0       # 20733 a
	add r14, 4                                   # 20740
	{load} cmp r14, rdx                          # 20744
	jb .L20716                                   # 20747
.L20749:
	movq xmm15, qword ptr [r15 + 16]             # 20749 a_len
	movq rax, xmm15                              # 20755
	{load} cmp rdx, rax                          # 20760
	jae .L20811                                  # 20763
	movq xmm15, qword ptr [r15 + 8]              # 20765 a
	movq r14, xmm15                              # 20771
	movq xmm15, qword ptr [r15 + 24]             # 20776 b
	movq r13, xmm15                              # 20782
.L20787:
	mov ecx, dword ptr [r14 + 4*rdx]             # 20787 a
	mov esi, dword ptr [r13 + 4*rdx]             # 20791 b
	{load} add ecx, esi                          # 20796
	mov dword ptr [r14 + 4*rdx], ecx             # 20798 a
	add rdx, 1                                   # 20802
	{load} cmp rdx, rax                          # 20806
	jb .L20787                                   # 20809
.L20811:
	{load} xor eax, eax                          # 20811
	ret                                          # 20813
	.fill 18, 1, 204

# famul(uint32_t w[restrict 2048], const uint32_t A[14336], const uint32_t y[1792])
# frame of 7200 bytes at r15: arguments and saved values from 0, t from 32
m_famul:
	pxor xmm0, xmm0                              # 20832
	lea rax, [r15 + 32]                          # 20836 &t
	lea rdx, [r15 + 7200]                        # 20840 &next frame
.L20847:
	movdqu xmmword ptr [rax], xmm0               # 20847 zeros
	lea rax, [rax + 16]                          # 20851
	{load} cmp rax, rdx                          # 20855
	jb .L20847                                   # 20858
	# p_vcopy(t, 1792, y, 1792);
	movq xmm15, qword ptr [r15]                  # 20860 io
	movq rax, xmm15                              # 20865
	mov qword ptr [r15 + 7200], rax              # 20870 argument io
	lea rcx, [r15 + 32]                          # 20877 &t
	mov qword ptr [r15 + 7208], rcx              # 20881 argument a
	mov esi, 1792                                # 20888
	mov qword ptr [r15 + 7216], rsi              # 20893 argument a_len
	movq xmm15, qword ptr [r15 + 24]             # 20900 y
	movq rdi, xmm15                              # 20906
	mov qword ptr [r15 + 7224], rdi              # 20911 argument b
	mov qword ptr [r15 + 7232], rsi              # 20918 argument b_len
	lea r15, [r15 + 7200]                        # 20925
	call m_vcopy                                 # 20932
	lea r15, [r15 - 7200]                        # 20937
	# for (uint64_t i = 0; i < 7; i++) {
	{load} xor r14d, r14d                        # 20944
	movq xmm15, qword ptr [r15]                  # 20947 io
	movq r13, xmm15                              # 20952
.L20957:
	#   p_forth(t + 256 * i);   [i=r14 io=r13]
	mov eax, 256                                 # 20957
	imul rax, r14                                # 20962
	lea rax, [r15 + 4*rax + 32]                  # 20966 &t
	mov qword ptr [r15 + 24], r14                # 20971 i
	mov qword ptr [r15 + 7200], r13              # 20975 argument io
	mov qword ptr [r15 + 7208], rax              # 20982 argument a
	lea r15, [r15 + 7200]                        # 20989
	call m_forth                                 # 20996
	lea r15, [r15 - 7200]                        # 21001
	# }
	movq xmm15, qword ptr [r15 + 24]             # 21008 i
	movq r14, xmm15                              # 21014
	add r14, 1                                   # 21019
	movq xmm15, qword ptr [r15]                  # 21023 io
	movq r13, xmm15                              # 21028
	cmp r14, 7                                   # 21033
	jb .L20957                                   # 21037
	# for (uint64_t r = 0; r < 8; r++) {
	{load} xor r14d, r14d                        # 21039
	movq xmm15, qword ptr [r15 + 8]              # 21042 w
	movq r12, xmm15                              # 21048
	movq xmm15, qword ptr [r15 + 16]             # 21053 A
	movq rbx, xmm15                              # 21059
.L21064:
	#   p_frow(w + 256 * r, A + 1792 * r, t);   [r=r14 w=r12 A=rbx io=r13]
	mov eax, 256                                 # 21064
	imul rax, r14                                # 21069
	lea rax, [r12 + 4*rax]                       # 21073
	mov edx, 1792                                # 21077
	imul rdx, r14                                # 21082
	lea rdx, [rbx + 4*rdx]                       # 21086
	mov qword ptr [r15 + 24], r14                # 21090 r
	mov qword ptr [r15 + 7200], r13              # 21094 argument io
	mov qword ptr [r15 + 7208], rax              # 21101 argument w
	mov qword ptr [r15 + 7216], rdx              # 21108 argument A
	lea rax, [r15 + 32]                          # 21115 &t
	mov qword ptr [r15 + 7224], rax              # 21119 argument y
	lea r15, [r15 + 7200]                        # 21126
	call m_frow                                  # 21133
	lea r15, [r15 - 7200]                        # 21138
	#   p_backward(w + 256 * r);
	mov eax, 256                                 # 21145
	movq xmm15, qword ptr [r15 + 24]             # 21150 r
	movq rdx, xmm15                              # 21156
	imul rax, rdx                                # 21161
	movq xmm15, qword ptr [r15 + 8]              # 21165 w
	movq rcx, xmm15                              # 21171
	lea rax, [rcx + 4*rax]                       # 21176
	mov qword ptr [r15 + 7208], rax              # 21180 argument a
	movq xmm15, qword ptr [r15]                  # 21187 io
	movq rax, xmm15                              # 21192
	mov qword ptr [r15 + 7200], rax              # 21197 argument io
	lea r15, [r15 + 7200]                        # 21204
	call m_backward                              # 21211
	lea r15, [r15 - 7200]                        # 21216
	# }
	movq xmm15, qword ptr [r15 + 24]             # 21223 r
	movq r14, xmm15                              # 21229
	add r14, 1                                   # 21234
	movq xmm15, qword ptr [r15]                  # 21238 io
	movq r13, xmm15                              # 21243
	movq xmm15, qword ptr [r15 + 8]              # 21248 w
	movq r12, xmm15                              # 21254
	movq xmm15, qword ptr [r15 + 16]             # 21259 A
	movq rbx, xmm15                              # 21265
	cmp r14, 8                                   # 21270
	jb .L21064                                   # 21274
	{load} xor eax, eax                          # 21280
	ret                                          # 21282
	.fill 29, 1, 204

# backward(uint32_t a[restrict 256])
# frame of 96 bytes at r15: arguments and saved values from 0
m_backward:
	# for (uint64_t l = 0; l < 3; l++) {
	{load} xor r14d, r14d                        # 21312
	movq xmm15, qword ptr [r15 + 8]              # 21315 a
	movq r13, xmm15                              # 21321
	lea r12, [rip + m_twiddles]                  # 21326
.L21333:
	#   uint64_t h = (uint64_t)1 << (2 * l);   [l=r14]
	mov eax, 2                                   # 21333
	imul rax, r14                                # 21338
	{load} mov rcx, rax                          # 21342
	mov qword ptr [r15 + 16], rax                # 21345
	mov eax, 1                                   # 21349
	shl rax, cl                                  # 21354
	#   uint64_t top = ((uint64_t)128 >> (2 * l)) - 1;   [l=r14]
	mov edx, 2                                   # 21357
	imul rdx, r14                                # 21362
	{load} mov rcx, rdx                          # 21366
	mov qword ptr [r15 + 16], rdx                # 21369
	mov edx, 128                                 # 21373
	shr rdx, cl                                  # 21378
	sub rdx, 1                                   # 21381
	#   for (uint64_t b = 0, b_end = (uint64_t)64 >> (2 * l); b < b_end; b++) {   [l=r14]
	mov ecx, 2                                   # 21385
	imul rcx, r14                                # 21390
	mov esi, 64                                  # 21394
	shr rsi, cl                                  # 21399
	cmp rsi, 0                                   # 21402
	jbe .L21941                                  # 21406
	mov qword ptr [r15 + 16], rdx                # 21412 top
	mov qword ptr [r15 + 24], r14                # 21416 l
	mov qword ptr [r15 + 32], rsi                # 21420 b_end
	mov qword ptr [r15 + 40], rax                # 21424 h
	{load} xor r12d, r12d                        # 21428
.L21431:
	#     uint32_t z = p_twiddles[top - b];   [b=r12]
	movq xmm15, qword ptr [r15 + 16]             # 21431 top
	movq rdx, xmm15                              # 21437
	{load} sub rdx, r12                          # 21442
	lea rcx, [rip + m_twiddles]                  # 21445
	mov edx, dword ptr [rcx + 4*rdx]             # 21452 twiddles
	#     uint32_t y = p_twiddles[2 * (top - b) + 1];   [top=xmm15 b=r12]
	movq xmm15, qword ptr [r15 + 16]             # 21455 top
	movq rsi, xmm15                              # 21461
	{load} sub rsi, r12                          # 21466
	mov edi, 2                                   # 21469
	imul rdi, rsi                                # 21474
	mov esi, dword ptr [rcx + 4*rdi + 4]         # 21478 twiddles+4
	#     uint32_t x = p_twiddles[2 * (top - b)];   [top=xmm15 b=r12]
	movq xmm15, qword ptr [r15 + 16]             # 21482 top
	movq rdi, xmm15                              # 21488
	{load} sub rdi, r12                          # 21493
	mov r8d, 2                                   # 21496
	imul r8, rdi                                 # 21502
	mov edi, dword ptr [rcx + 4*r8]              # 21506 twiddles
	#     uint64_t s = 4 * h * b;   [h=rax b=r12]
	mov r8d, 4                                   # 21510
	imul r8, rax                                 # 21516
	imul r8, r12                                 # 21520
	#     for (uint64_t j = s, j_end = s + h; j < j_end; j++) {   [s=r8 h=rax]
	lea r9, [r8 + rax]                           # 21524
	{load} cmp r8, r9                            # 21528
	jae .L21906                                  # 21531
	mov qword ptr [r15 + 48], rdx                # 21537 z
	mov qword ptr [r15 + 56], rsi                # 21541 y
	mov qword ptr [r15 + 64], rdi                # 21545 x
	mov qword ptr [r15 + 72], r12                # 21549 b
	mov qword ptr [r15 + 80], r9                 # 21553 j_end
.L21557:
	#       uint32_t r = a[j];   [a=r13 j=r8]
	mov edx, dword ptr [r13 + 4*r8]              # 21557 a
	#       uint32_t t = a[j + h];   [j=r8 h=rax a=r13]
	lea rcx, [r8 + rax]                          # 21562
	mov ecx, dword ptr [r13 + 4*rcx]             # 21566 a
	#       uint32_t u = a[j + 2 * h];   [h=rax j=r8 a=r13]
	mov esi, 2                                   # 21571
	imul rsi, rax                                # 21576
	{load} add rsi, r8                           # 21580
	mov esi, dword ptr [r13 + 4*rsi]             # 21583 a
	#       uint32_t v = a[j + 3 * h];   [h=rax j=r8 a=r13]
	mov edi, 3                                   # 21588
	imul rdi, rax                                # 21593
	{load} add rdi, r8                           # 21597
	mov edi, dword ptr [r13 + 4*rdi]             # 21600 a
	#       uint32_t e = t + 0x3ff00080 - r;   [t=rcx r=rdx]
	{load} mov r9, rcx                           # 21605
	add r9d, 1072693376                          # 21608
	{load} sub r9d, edx                          # 21615
	#       e = p_mont((uint64_t)y * e);   [e=r9]
	movq xmm15, qword ptr [r15 + 56]             # 21618 y
	movq r10, xmm15                              # 21624
	imul r10, r9                                 # 21629
	#         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=r10]
	{load} mov r9d, r10d                         # 21633
	imul r9d, r9d, 4236238847                    # 21636
	#         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=r9 p=r10]
	imul r9, r9, 8380417                         # 21643
	{load} add r10, r9                           # 21650
	shr r10, 32                                  # 21653
	#       uint32_t f = v + 0x3ff00080 - u;   [v=rdi u=rsi]
	{load} mov r9, rdi                           # 21657
	add r9d, 1072693376                          # 21660
	{load} sub r9d, esi                          # 21667
	#       f = p_mont((uint64_t)x * f);   [f=r9]
	movq xmm15, qword ptr [r15 + 64]             # 21670 x
	movq r11, xmm15                              # 21676
	imul r11, r9                                 # 21681
	#         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=r11]
	{load} mov r9d, r11d                         # 21685
	imul r9d, r9d, 4236238847                    # 21688
	#         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=r9 p=r11]
	imul r9, r9, 8380417                         # 21695
	{load} add r11, r9                           # 21702
	shr r11, 32                                  # 21705
	#       a[j] = r + t + u + v;   [r=rdx t=rcx u=rsi v=rdi a=r13 j=r8]
	{load} mov r9, rdx                           # 21709
	{load} add r9d, ecx                          # 21712
	{load} add r9d, esi                          # 21715
	{load} add r9d, edi                          # 21718
	mov dword ptr [r13 + 4*r8], r9d              # 21721 a
	#       a[j + h] = e + f;   [j=r8 h=rax e=r10 f=r11 a=r13]
	lea r9, [r8 + rax]                           # 21726
	{load} mov rbx, r10                          # 21730
	{load} add ebx, r11d                         # 21733
	mov dword ptr [r13 + 4*r9], ebx              # 21736 a
	#       u = u + v + 0x7fe00100 - r - t;   [u=rsi v=rdi r=rdx t=rcx]
	{load} add esi, edi                          # 21741
	add esi, 2145386752                          # 21743
	{load} sub esi, edx                          # 21749
	{load} sub esi, ecx                          # 21751
	#       uint32_t mont_r = p_mont((uint64_t)z * u);   [u=rsi]
	movq xmm15, qword ptr [r15 + 48]             # 21753 z
	movq rdx, xmm15                              # 21759
	imul rdx, rsi                                # 21764
	#         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rdx]
	{load} mov ecx, edx                          # 21768
	imul ecx, ecx, 4236238847                    # 21770
	#         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rcx p=rdx]
	imul rcx, rcx, 8380417                       # 21776
	{load} add rdx, rcx                          # 21783
	shr rdx, 32                                  # 21786
	#       a[j + 2 * h] = mont_r;   [h=rax j=r8 a=r13 mont_r=rdx]
	mov ecx, 2                                   # 21790
	imul rcx, rax                                # 21795
	{load} add rcx, r8                           # 21799
	mov dword ptr [r13 + 4*rcx], edx             # 21802 a
	#       f = f + 16760834 - e;   [f=r11 e=r10]
	add r11d, 16760834                           # 21807
	{load} sub r11d, r10d                        # 21814
	#       uint32_t mont_r_2 = p_mont((uint64_t)z * f);   [z=xmm15 f=r11]
	movq xmm15, qword ptr [r15 + 48]             # 21817 z
	movq rdx, xmm15                              # 21823
	imul rdx, r11                                # 21828
	#         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rdx]
	{load} mov ecx, edx                          # 21832
	imul ecx, ecx, 4236238847                    # 21834
	#         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rcx p=rdx]
	imul rcx, rcx, 8380417                       # 21840
	{load} add rdx, rcx                          # 21847
	shr rdx, 32                                  # 21850
	#       a[j + 3 * h] = mont_r_2;   [h=rax j=r8 a=r13 mont_r_2=rdx]
	mov ecx, 3                                   # 21854
	imul rcx, rax                                # 21859
	{load} add rcx, r8                           # 21863
	mov dword ptr [r13 + 4*rcx], edx             # 21866 a
	#     }   [j=r8]
	add r8, 1                                    # 21871
	movq xmm15, qword ptr [r15 + 80]             # 21875 j_end
	movq rdx, xmm15                              # 21881
	{load} cmp r8, rdx                           # 21886
	jb .L21557                                   # 21889
	movq xmm15, qword ptr [r15 + 72]             # 21895 b
	movq r12, xmm15                              # 21901
.L21906:
	#   }   [b=r12]
	add r12, 1                                   # 21906
	movq xmm15, qword ptr [r15 + 32]             # 21910 b_end
	movq rdx, xmm15                              # 21916
	{load} cmp r12, rdx                          # 21921
	jb .L21431                                   # 21924
	movq xmm15, qword ptr [r15 + 24]             # 21930 l
	movq r14, xmm15                              # 21936
.L21941:
	# }   [l=r14]
	add r14, 1                                   # 21941
	lea r12, [rip + m_twiddles]                  # 21945
	cmp r14, 3                                   # 21952
	jb .L21333                                   # 21956
	# for (uint64_t j = 0; j < 64; j++) {
	{load} xor r14d, r14d                        # 21962
.L21965:
	#   uint32_t r_2 = a[j];   [a=r13 j=r14]
	mov eax, dword ptr [r13 + 4*r14]             # 21965 a
	#   uint32_t t_2 = a[j + 64];   [a=r13 j=r14]
	mov edx, dword ptr [r13 + 4*r14 + 256]       # 21970 a+256
	#   uint32_t u_2 = a[j + 128];   [a=r13 j=r14]
	mov ecx, dword ptr [r13 + 4*r14 + 512]       # 21978 a+512
	#   uint32_t v_2 = a[j + 192];   [a=r13 j=r14]
	mov esi, dword ptr [r13 + 4*r14 + 768]       # 21986 a+768
	#   uint32_t e_2 = t_2 + 0x3ff00080 - r_2;   [t_2=rdx r_2=rax]
	{load} mov rdi, rdx                          # 21994
	add edi, 1072693376                          # 21997
	{load} sub edi, eax                          # 22003
	#   e_2 = p_mont((uint64_t)5356017 * e_2);   [e_2=rdi]
	mov r8d, 5356017                             # 22005
	imul r8, rdi                                 # 22011
	#     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=r8]
	{load} mov edi, r8d                          # 22015
	imul edi, edi, 4236238847                    # 22018
	#     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rdi p=r8]
	imul rdi, rdi, 8380417                       # 22024
	{load} add r8, rdi                           # 22031
	shr r8, 32                                   # 22034
	#   uint32_t f_2 = v_2 + 0x3ff00080 - u_2;   [v_2=rsi u_2=rcx]
	{load} mov rdi, rsi                          # 22038
	add edi, 1072693376                          # 22041
	{load} sub edi, ecx                          # 22047
	#   f_2 = p_mont((uint64_t)1225192 * f_2);   [f_2=rdi]
	mov r9d, 1225192                             # 22049
	imul r9, rdi                                 # 22055
	#     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=r9]
	{load} mov edi, r9d                          # 22059
	imul edi, edi, 4236238847                    # 22062
	#     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rdi p=r9]
	imul rdi, rdi, 8380417                       # 22068
	{load} add r9, rdi                           # 22075
	shr r9, 32                                   # 22078
	#   uint32_t g = r_2 + t_2 + u_2 + v_2;   [r_2=rax t_2=rdx u_2=rcx v_2=rsi]
	{load} mov rdi, rax                          # 22082
	{load} add edi, edx                          # 22085
	{load} add edi, ecx                          # 22087
	{load} add edi, esi                          # 22089
	#   uint32_t mont_r_3 = p_mont((uint64_t)41978 * g);   [g=rdi]
	mov r10d, 41978                              # 22091
	imul r10, rdi                                # 22097
	#     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=r10]
	{load} mov edi, r10d                         # 22101
	imul edi, edi, 4236238847                    # 22104
	#     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rdi p=r10]
	imul rdi, rdi, 8380417                       # 22110
	{load} add r10, rdi                          # 22117
	shr r10, 32                                  # 22120
	#   a[j] = mont_r_3;   [a=r13 j=r14 mont_r_3=r10]
	mov dword ptr [r13 + 4*r14], r10d            # 22124 a
	#   a[j + 64] = e_2 + f_2;   [e_2=r8 f_2=r9 a=r13 j=r14]
	{load} mov rdi, r8                           # 22129
	{load} add edi, r9d                          # 22132
	mov dword ptr [r13 + 4*r14 + 256], edi       # 22135 a+256
	#   u_2 = u_2 + v_2 + 0x7fe00100 - r_2 - t_2;   [u_2=rcx v_2=rsi r_2=rax t_2=rdx]
	{load} add ecx, esi                          # 22143
	add ecx, 2145386752                          # 22145
	{load} sub ecx, eax                          # 22151
	{load} sub ecx, edx                          # 22153
	#   uint32_t mont_r_4 = p_mont((uint64_t)4404704 * u_2);   [u_2=rcx]
	mov eax, 4404704                             # 22155
	imul rax, rcx                                # 22160
	#     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rax]
	{load} mov edx, eax                          # 22164
	imul edx, edx, 4236238847                    # 22166
	#     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rdx p=rax]
	imul rdx, rdx, 8380417                       # 22172
	{load} add rax, rdx                          # 22179
	shr rax, 32                                  # 22182
	#   a[j + 128] = mont_r_4;   [a=r13 j=r14 mont_r_4=rax]
	mov dword ptr [r13 + 4*r14 + 512], eax       # 22186 a+512
	#   f_2 = f_2 + 16760834 - e_2;   [f_2=r9 e_2=r8]
	add r9d, 16760834                            # 22194
	{load} sub r9d, r8d                          # 22201
	#   uint32_t mont_r_5 = p_mont((uint64_t)25847 * f_2);   [f_2=r9]
	mov eax, 25847                               # 22204
	imul rax, r9                                 # 22209
	#     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rax]
	{load} mov edx, eax                          # 22213
	imul edx, edx, 4236238847                    # 22215
	#     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rdx p=rax]
	imul rdx, rdx, 8380417                       # 22221
	{load} add rax, rdx                          # 22228
	shr rax, 32                                  # 22231
	#   a[j + 192] = mont_r_5;   [a=r13 j=r14 mont_r_5=rax]
	mov dword ptr [r13 + 4*r14 + 768], eax       # 22235 a+768
	# }   [j=r14]
	add r14, 1                                   # 22243
	cmp r14, 64                                  # 22247
	jb .L21965                                   # 22251
	# p_fold(a, 256);   [a=r13]
	mov qword ptr [r15 + 104], r13               # 22257 argument a
	movq xmm15, qword ptr [r15]                  # 22261 io
	movq rax, xmm15                              # 22266
	mov qword ptr [r15 + 96], rax                # 22271 argument io
	mov edx, 256                                 # 22275
	mov qword ptr [r15 + 112], rdx               # 22280 argument a_len
	lea r15, [r15 + 96]                          # 22284
	call m_fold                                  # 22288
	lea r15, [r15 - 96]                          # 22293
	# p_lower(a, 256);
	movq xmm15, qword ptr [r15]                  # 22297 io
	movq rax, xmm15                              # 22302
	mov qword ptr [r15 + 96], rax                # 22307 argument io
	movq xmm15, qword ptr [r15 + 8]              # 22311 a
	movq rax, xmm15                              # 22317
	mov qword ptr [r15 + 104], rax               # 22322 argument a
	mov eax, 256                                 # 22326
	mov qword ptr [r15 + 112], rax               # 22331 argument a_len
	lea r15, [r15 + 96]                          # 22335
	call m_lower                                 # 22339
	lea r15, [r15 - 96]                          # 22344
	{load} xor eax, eax                          # 22348
	ret                                          # 22350
	.fill 17, 1, 204

# fold(uint32_t *restrict a, uint64_t a_len)
# frame of 32 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_fold:
	# for (uint64_t i = 0; i < a_len; i++) {
	#   a[i] = (a[i] & 0x7fffff) + ((a[i] >> 23) << 13) - (a[i] >> 23);
	# }
	mov eax, 8388607                             # 22368
	movq xmm0, rax                               # 22373
	pshufd xmm0, xmm0, 0                         # 22378
	movq xmm15, qword ptr [r15 + 16]             # 22383 a_len
	movq rdx, xmm15                              # 22389
	and rdx, 3                                   # 22394
	movq xmm15, qword ptr [r15 + 16]             # 22398 a_len
	movq rcx, xmm15                              # 22404
	{load} sub rcx, rdx                          # 22409
	cmp rcx, 0                                   # 22412
	jbe .L22496                                  # 22416
	{load} xor r14d, r14d                        # 22418
	movq xmm15, qword ptr [r15 + 8]              # 22421 a
	movq r13, xmm15                              # 22427
.L22432:
	movdqu xmm1, xmmword ptr [r13 + 4*r14]       # 22432 a
	pand xmm1, xmm0                              # 22439
	movdqu xmm2, xmmword ptr [r13 + 4*r14]       # 22443 a
	psrld xmm2, 23                               # 22450
	pslld xmm2, 13                               # 22455
	paddd xmm1, xmm2                             # 22460
	movdqu xmm2, xmmword ptr [r13 + 4*r14]       # 22464 a
	psrld xmm2, 23                               # 22471
	psubd xmm1, xmm2                             # 22476
	movdqu xmmword ptr [r13 + 4*r14], xmm1       # 22480 a
	add r14, 4                                   # 22487
	{load} cmp r14, rcx                          # 22491
	jb .L22432                                   # 22494
.L22496:
	movq xmm15, qword ptr [r15 + 16]             # 22496 a_len
	movq rax, xmm15                              # 22502
	{load} cmp rcx, rax                          # 22507
	jae .L22567                                  # 22510
	movq xmm15, qword ptr [r15 + 8]              # 22512 a
	movq r14, xmm15                              # 22518
.L22523:
	mov edx, dword ptr [r14 + 4*rcx]             # 22523 a
	and edx, 8388607                             # 22527
	mov esi, dword ptr [r14 + 4*rcx]             # 22533 a
	shr esi, 23                                  # 22537
	shl esi, 13                                  # 22540
	{load} add edx, esi                          # 22543
	mov esi, dword ptr [r14 + 4*rcx]             # 22545 a
	shr esi, 23                                  # 22549
	{load} sub edx, esi                          # 22552
	mov dword ptr [r14 + 4*rcx], edx             # 22554 a
	add rcx, 1                                   # 22558
	{load} cmp rcx, rax                          # 22562
	jb .L22523                                   # 22565
.L22567:
	{load} xor eax, eax                          # 22567
	ret                                          # 22569
	.fill 22, 1, 204

# frow(uint32_t w[restrict 256], const uint32_t A[1792], const uint32_t y[1792])
# frame of 32 bytes at r15: arguments and saved values from 0
m_frow:
	# for (uint64_t j = 0; j < 256; j++) {
	{load} xor r14d, r14d                        # 22592
	movq xmm15, qword ptr [r15 + 8]              # 22595 w
	movq r13, xmm15                              # 22601
	movq xmm15, qword ptr [r15 + 16]             # 22606 A
	movq r12, xmm15                              # 22612
	movq xmm15, qword ptr [r15 + 24]             # 22617 y
	movq rbx, xmm15                              # 22623
.L22628:
	#   uint32_t mont_r = p_mont((uint64_t)A[j] * y[j] + (uint64_t)A[256 + j] * y[256 + j] + (uint64_t)A[512 + j] * y[512 + j] + (uint64_t)A[768 + j] * y[768 + j] + (uint64_t)A[1024 + j] * y[1024 + j] + (uint64_t)A[1280 + j] * y[1280 + j] + (uint64_t)A[1536 + j] * y[1536 + j]);   [A=r12 j=r14 y=rbx]
	mov eax, dword ptr [r12 + 4*r14]             # 22628 A
	mov edx, dword ptr [rbx + 4*r14]             # 22632 y
	imul rax, rdx                                # 22636
	mov edx, dword ptr [r12 + 4*r14 + 1024]      # 22640 A+1024
	mov ecx, dword ptr [rbx + 4*r14 + 1024]      # 22648 y+1024
	imul rdx, rcx                                # 22656
	{load} add rax, rdx                          # 22660
	mov edx, dword ptr [r12 + 4*r14 + 2048]      # 22663 A+2048
	mov ecx, dword ptr [rbx + 4*r14 + 2048]      # 22671 y+2048
	imul rdx, rcx                                # 22679
	{load} add rax, rdx                          # 22683
	mov edx, dword ptr [r12 + 4*r14 + 3072]      # 22686 A+3072
	mov ecx, dword ptr [rbx + 4*r14 + 3072]      # 22694 y+3072
	imul rdx, rcx                                # 22702
	{load} add rax, rdx                          # 22706
	mov edx, dword ptr [r12 + 4*r14 + 4096]      # 22709 A+4096
	mov ecx, dword ptr [rbx + 4*r14 + 4096]      # 22717 y+4096
	imul rdx, rcx                                # 22725
	{load} add rax, rdx                          # 22729
	mov edx, dword ptr [r12 + 4*r14 + 5120]      # 22732 A+5120
	mov ecx, dword ptr [rbx + 4*r14 + 5120]      # 22740 y+5120
	imul rdx, rcx                                # 22748
	{load} add rax, rdx                          # 22752
	mov edx, dword ptr [r12 + 4*r14 + 6144]      # 22755 A+6144
	mov ecx, dword ptr [rbx + 4*r14 + 6144]      # 22763 y+6144
	imul rdx, rcx                                # 22771
	{load} add rax, rdx                          # 22775
	#     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rax]
	{load} mov edx, eax                          # 22778
	imul edx, edx, 4236238847                    # 22780
	#     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rdx p=rax]
	imul rdx, rdx, 8380417                       # 22786
	{load} add rax, rdx                          # 22793
	shr rax, 32                                  # 22796
	#   w[j] = mont_r;   [w=r13 j=r14 mont_r=rax]
	mov dword ptr [r13 + 4*r14], eax             # 22800 w
	# }   [j=r14]
	add r14, 1                                   # 22805
	cmp r14, 256                                 # 22809
	jb .L22628                                   # 22816
	{load} xor eax, eax                          # 22822
	ret                                          # 22824
	.fill 23, 1, 204

# forth(uint32_t a[restrict 256])
# frame of 80 bytes at r15: arguments and saved values from 0
m_forth:
	# for (uint64_t l = 0; l < 4; l++) {
	{load} xor r14d, r14d                        # 22848
	movq xmm15, qword ptr [r15 + 8]              # 22851 a
	movq r13, xmm15                              # 22857
	lea r12, [rip + m_twiddles]                  # 22862
.L22869:
	#   uint64_t h = (uint64_t)64 >> (2 * l);   [l=r14]
	mov eax, 2                                   # 22869
	imul rax, r14                                # 22874
	{load} mov rcx, rax                          # 22878
	mov qword ptr [r15], rax                     # 22881
	mov eax, 64                                  # 22884
	shr rax, cl                                  # 22889
	#   uint64_t nb = (uint64_t)1 << (2 * l);   [l=r14]
	mov edx, 2                                   # 22892
	imul rdx, r14                                # 22897
	{load} mov rcx, rdx                          # 22901
	mov qword ptr [r15], rdx                     # 22904
	mov edx, 1                                   # 22907
	shl rdx, cl                                  # 22912
	#   for (uint64_t b = 0, b_end = nb; b < b_end; b++) {   [nb=rdx]
	cmp rdx, 0                                   # 22915
	jbe .L23407                                  # 22919
	mov qword ptr [r15], rdx                     # 22925 nb
	mov qword ptr [r15 + 16], r14                # 22928 l
	mov qword ptr [r15 + 24], rax                # 22932 h
	{load} xor r12d, r12d                        # 22936
.L22939:
	#     uint32_t z = p_twiddles[nb + b];   [b=r12]
	movq xmm15, qword ptr [r15]                  # 22939 nb
	movq rdx, xmm15                              # 22944
	{load} add rdx, r12                          # 22949
	lea rcx, [rip + m_twiddles]                  # 22952
	mov edx, dword ptr [rcx + 4*rdx]             # 22959 twiddles
	#     uint32_t y = p_twiddles[2 * (nb + b)];   [nb=xmm15 b=r12]
	movq xmm15, qword ptr [r15]                  # 22962 nb
	movq rsi, xmm15                              # 22967
	{load} add rsi, r12                          # 22972
	mov edi, 2                                   # 22975
	imul rdi, rsi                                # 22980
	mov esi, dword ptr [rcx + 4*rdi]             # 22984 twiddles
	#     uint32_t x = p_twiddles[2 * (nb + b) + 1];   [nb=xmm15 b=r12]
	movq xmm15, qword ptr [r15]                  # 22987 nb
	movq rdi, xmm15                              # 22992
	{load} add rdi, r12                          # 22997
	mov r8d, 2                                   # 23000
	imul r8, rdi                                 # 23006
	mov edi, dword ptr [rcx + 4*r8 + 4]          # 23010 twiddles+4
	#     uint64_t s = 4 * h * b;   [h=rax b=r12]
	mov r8d, 4                                   # 23015
	imul r8, rax                                 # 23021
	imul r8, r12                                 # 23025
	#     for (uint64_t j = s, j_end = s + h; j < j_end; j++) {   [s=r8 h=rax]
	lea r9, [r8 + rax]                           # 23029
	{load} cmp r8, r9                            # 23033
	jae .L23373                                  # 23036
	mov qword ptr [r15 + 32], rsi                # 23042 y
	mov qword ptr [r15 + 40], rdi                # 23046 x
	mov qword ptr [r15 + 48], r12                # 23050 b
	mov qword ptr [r15 + 56], rdx                # 23054 z
	mov qword ptr [r15 + 64], r9                 # 23058 j_end
.L23062:
	#       uint32_t r = p_mont((uint64_t)z * a[j + 2 * h]);   [h=rax j=r8 a=r13 z=rdx]
	mov ecx, 2                                   # 23062
	imul rcx, rax                                # 23067
	{load} add rcx, r8                           # 23071
	mov ecx, dword ptr [r13 + 4*rcx]             # 23074 a
	{load} mov rsi, rdx                          # 23079
	imul rsi, rcx                                # 23082
	#         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rsi]
	{load} mov ecx, esi                          # 23086
	imul ecx, ecx, 4236238847                    # 23088
	#         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rcx p=rsi]
	imul rcx, rcx, 8380417                       # 23094
	{load} add rsi, rcx                          # 23101
	shr rsi, 32                                  # 23104
	#       uint32_t t = p_mont((uint64_t)z * a[j + 3 * h]);   [h=rax j=r8 a=r13 z=rdx]
	mov ecx, 3                                   # 23108
	imul rcx, rax                                # 23113
	{load} add rcx, r8                           # 23117
	mov ecx, dword ptr [r13 + 4*rcx]             # 23120 a
	{load} mov rdi, rdx                          # 23125
	imul rdi, rcx                                # 23128
	#         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rdi]
	{load} mov ecx, edi                          # 23132
	imul ecx, ecx, 4236238847                    # 23134
	#         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=rcx p=rdi]
	imul rcx, rcx, 8380417                       # 23140
	{load} add rdi, rcx                          # 23147
	shr rdi, 32                                  # 23150
	#       uint32_t u = a[j];   [a=r13 j=r8]
	mov ecx, dword ptr [r13 + 4*r8]              # 23154 a
	#       uint32_t v = a[j + h];   [j=r8 h=rax a=r13]
	lea r10, [r8 + rax]                          # 23159
	mov r10d, dword ptr [r13 + 4*r10]            # 23163 a
	#       uint32_t e = v + t;   [v=r10 t=rdi]
	{load} mov r11, r10                          # 23168
	{load} add r11d, edi                         # 23171
	#       e = p_mont((uint64_t)y * e);   [e=r11]
	mov rbx, qword ptr [r15 + 32]                # 23174 y
	imul rbx, r11                                # 23178
	#         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rbx]
	{load} mov r11d, ebx                         # 23182
	imul r11d, r11d, 4236238847                  # 23185
	#         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=r11 p=rbx]
	imul r11, r11, 8380417                       # 23192
	{load} add rbx, r11                          # 23199
	shr rbx, 32                                  # 23202
	#       uint32_t f = v + 16760834 - t;   [v=r10 t=rdi]
	add r10d, 16760834                           # 23206
	{load} sub r10d, edi                         # 23213
	#       f = p_mont((uint64_t)x * f);   [f=r10]
	mov rdi, qword ptr [r15 + 40]                # 23216 x
	imul rdi, r10                                # 23220
	#         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=rdi]
	{load} mov r10d, edi                         # 23224
	imul r10d, r10d, 4236238847                  # 23227
	#         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=r10 p=rdi]
	imul r10, r10, 8380417                       # 23234
	{load} add rdi, r10                          # 23241
	shr rdi, 32                                  # 23244
	#       a[j] = u + r + e;   [u=rcx r=rsi e=rbx a=r13 j=r8]
	{load} mov r10, rcx                          # 23248
	{load} add r10d, esi                         # 23251
	{load} add r10d, ebx                         # 23254
	mov dword ptr [r13 + 4*r8], r10d             # 23257 a
	#       a[j + h] = u + r + 16760834 - e;   [j=r8 h=rax u=rcx r=rsi e=rbx a=r13]
	lea r10, [r8 + rax]                          # 23262
	{load} mov r11, rcx                          # 23266
	{load} add r11d, esi                         # 23269
	add r11d, 16760834                           # 23272
	{load} sub r11d, ebx                         # 23279
	mov dword ptr [r13 + 4*r10], r11d            # 23282 a
	#       a[j + 2 * h] = u + 16760834 - r + f;   [h=rax j=r8 u=rcx r=rsi f=rdi a=r13]
	mov r10d, 2                                  # 23287
	imul r10, rax                                # 23293
	{load} add r10, r8                           # 23297
	{load} mov r11, rcx                          # 23300
	add r11d, 16760834                           # 23303
	{load} sub r11d, esi                         # 23310
	{load} add r11d, edi                         # 23313
	mov dword ptr [r13 + 4*r10], r11d            # 23316 a
	#       a[j + 3 * h] = u + 0x1ff8004 - r - f;   [h=rax j=r8 u=rcx r=rsi f=rdi a=r13]
	mov r10d, 3                                  # 23321
	imul r10, rax                                # 23327
	{load} add r10, r8                           # 23331
	add ecx, 33521668                            # 23334
	{load} sub ecx, esi                          # 23340
	{load} sub ecx, edi                          # 23342
	mov dword ptr [r13 + 4*r10], ecx             # 23344 a
	#     }   [j=r8 j_end=r9]
	add r8, 1                                    # 23349
	{load} cmp r8, r9                            # 23353
	jb .L23062                                   # 23356
	movq xmm15, qword ptr [r15 + 48]             # 23362 b
	movq r12, xmm15                              # 23368
.L23373:
	#   }   [b=r12]
	add r12, 1                                   # 23373
	movq xmm15, qword ptr [r15]                  # 23377 nb
	movq rdx, xmm15                              # 23382
	{load} cmp r12, rdx                          # 23387
	jb .L22939                                   # 23390
	movq xmm15, qword ptr [r15 + 16]             # 23396 l
	movq r14, xmm15                              # 23402
.L23407:
	# }   [l=r14]
	add r14, 1                                   # 23407
	lea r12, [rip + m_twiddles]                  # 23411
	cmp r14, 4                                   # 23418
	jb .L22869                                   # 23422
	{load} xor eax, eax                          # 23428
	ret                                          # 23430
	.fill 25, 1, 204

# ffrom(uint32_t x, uint32_t *restrict a, uint64_t a_len)
# frame of 32 bytes at r15: arguments and saved values from 0
m_ffrom:
	# p_turn(x, a, a_len);
	movq xmm15, qword ptr [r15]                  # 23456 io
	movq rax, xmm15                              # 23461
	mov qword ptr [r15 + 32], rax                # 23466 argument io
	movq xmm15, qword ptr [r15 + 8]              # 23470 x
	movq rdx, xmm15                              # 23476
	mov qword ptr [r15 + 40], rdx                # 23481 argument x
	movq xmm15, qword ptr [r15 + 16]             # 23485 a
	movq rdx, xmm15                              # 23491
	mov qword ptr [r15 + 48], rdx                # 23496 argument a
	movq xmm15, qword ptr [r15 + 24]             # 23500 a_len
	movq rcx, xmm15                              # 23506
	mov qword ptr [r15 + 56], rcx                # 23511 argument a_len
	lea r15, [r15 + 32]                          # 23515
	call m_turn                                  # 23519
	lea r15, [r15 - 32]                          # 23524
	# p_lower(a, a_len);
	movq xmm15, qword ptr [r15]                  # 23528 io
	movq rax, xmm15                              # 23533
	mov qword ptr [r15 + 32], rax                # 23538 argument io
	movq xmm15, qword ptr [r15 + 16]             # 23542 a
	movq rax, xmm15                              # 23548
	mov qword ptr [r15 + 40], rax                # 23553 argument a
	movq xmm15, qword ptr [r15 + 24]             # 23557 a_len
	movq rax, xmm15                              # 23563
	mov qword ptr [r15 + 48], rax                # 23568 argument a_len
	lea r15, [r15 + 32]                          # 23572
	call m_lower                                 # 23576
	lea r15, [r15 - 32]                          # 23581
	{load} xor eax, eax                          # 23585
	ret                                          # 23587
	.fill 28, 1, 204

# lower(uint32_t *restrict a, uint64_t a_len)
# frame of 32 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_lower:
	# for (uint64_t i = 0; i < a_len; i++) {
	#   a[i] = a[i] - 8380417 + (8380417 & (0 - ((a[i] - 8380417) >> 30)));
	# }
	mov eax, 8380417                             # 23616
	movq xmm0, rax                               # 23621
	pshufd xmm0, xmm0, 0                         # 23626
	movq xmm15, qword ptr [r15 + 16]             # 23631 a_len
	movq rdx, xmm15                              # 23637
	and rdx, 3                                   # 23642
	movq xmm15, qword ptr [r15 + 16]             # 23646 a_len
	movq rcx, xmm15                              # 23652
	{load} sub rcx, rdx                          # 23657
	cmp rcx, 0                                   # 23660
	jbe .L23739                                  # 23664
	{load} xor r14d, r14d                        # 23666
	movq xmm15, qword ptr [r15 + 8]              # 23669 a
	movq r13, xmm15                              # 23675
.L23680:
	movdqu xmm1, xmmword ptr [r13 + 4*r14]       # 23680 a
	psubd xmm1, xmm0                             # 23687
	movdqu xmm2, xmmword ptr [r13 + 4*r14]       # 23691 a
	psubd xmm2, xmm0                             # 23698
	psrld xmm2, 30                               # 23702
	pxor xmm3, xmm3                              # 23707
	psubd xmm3, xmm2                             # 23711
	pand xmm3, xmm0                              # 23715
	paddd xmm1, xmm3                             # 23719
	movdqu xmmword ptr [r13 + 4*r14], xmm1       # 23723 a
	add r14, 4                                   # 23730
	{load} cmp r14, rcx                          # 23734
	jb .L23680                                   # 23737
.L23739:
	movq xmm15, qword ptr [r15 + 16]             # 23739 a_len
	movq rax, xmm15                              # 23745
	{load} cmp rcx, rax                          # 23750
	jae .L23814                                  # 23753
	movq xmm15, qword ptr [r15 + 8]              # 23755 a
	movq r14, xmm15                              # 23761
.L23766:
	mov edx, dword ptr [r14 + 4*rcx]             # 23766 a
	sub edx, 8380417                             # 23770
	mov esi, dword ptr [r14 + 4*rcx]             # 23776 a
	sub esi, 8380417                             # 23780
	shr esi, 30                                  # 23786
	{load} xor edi, edi                          # 23789
	{load} sub edi, esi                          # 23791
	and edi, 8380417                             # 23793
	{load} add edx, edi                          # 23799
	mov dword ptr [r14 + 4*rcx], edx             # 23801 a
	add rcx, 1                                   # 23805
	{load} cmp rcx, rax                          # 23809
	jb .L23766                                   # 23812
.L23814:
	{load} xor eax, eax                          # 23814
	ret                                          # 23816
	.fill 23, 1, 204

# turn(uint32_t x, uint32_t *restrict a, uint64_t a_len)
# frame of 32 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_turn:
	# for (uint64_t i = 0; i < a_len; i++) {
	#   a[i] = x + 8380417 - a[i];
	# }
	movq xmm0, qword ptr [r15 + 8]               # 23840 x
	pshufd xmm0, xmm0, 0                         # 23846
	mov eax, 8380417                             # 23851
	movq xmm1, rax                               # 23856
	pshufd xmm1, xmm1, 0                         # 23861
	movq xmm15, qword ptr [r15 + 24]             # 23866 a_len
	movq rdx, xmm15                              # 23872
	and rdx, 3                                   # 23877
	movq xmm15, qword ptr [r15 + 24]             # 23881 a_len
	movq rcx, xmm15                              # 23887
	{load} sub rcx, rdx                          # 23892
	cmp rcx, 0                                   # 23895
	jbe .L23950                                  # 23899
	{load} xor r14d, r14d                        # 23901
	movq xmm15, qword ptr [r15 + 16]             # 23904 a
	movq r13, xmm15                              # 23910
.L23915:
	movdqa xmm2, xmm0                            # 23915
	paddd xmm2, xmm1                             # 23919
	movdqu xmm3, xmmword ptr [r13 + 4*r14]       # 23923 a
	psubd xmm2, xmm3                             # 23930
	movdqu xmmword ptr [r13 + 4*r14], xmm2       # 23934 a
	add r14, 4                                   # 23941
	{load} cmp r14, rcx                          # 23945
	jb .L23915                                   # 23948
.L23950:
	movq xmm15, qword ptr [r15 + 24]             # 23950 a_len
	movq rax, xmm15                              # 23956
	{load} cmp rcx, rax                          # 23961
	jae .L24018                                  # 23964
	movq xmm15, qword ptr [r15 + 8]              # 23966 x
	movq r14, xmm15                              # 23972
	movq xmm15, qword ptr [r15 + 16]             # 23977 a
	movq r13, xmm15                              # 23983
.L23988:
	{load} mov rdx, r14                          # 23988
	add edx, 8380417                             # 23991
	mov esi, dword ptr [r13 + 4*rcx]             # 23997 a
	{load} sub edx, esi                          # 24002
	mov dword ptr [r13 + 4*rcx], edx             # 24004 a
	add rcx, 1                                   # 24009
	{load} cmp rcx, rax                          # 24013
	jb .L23988                                   # 24016
.L24018:
	{load} xor eax, eax                          # 24018
	ret                                          # 24020
	.fill 27, 1, 204

# pack(uint64_t c, uint8_t *restrict o, uint64_t o_len, const uint32_t *a, uint64_t a_len)
# frame of 48 bytes at r15: arguments and saved values from 0
m_pack:
	# uint64_t acc = 0;
	# for (uint64_t i = 0; i < a_len; i++) {
	movq xmm15, qword ptr [r15 + 40]             # 24048 a_len
	movq rax, xmm15                              # 24054
	cmp rax, 0                                   # 24059
	jbe .L24183                                  # 24063
	{load} xor r14d, r14d                        # 24065
	{load} xor r13d, r13d                        # 24068
	movq xmm15, qword ptr [r15 + 8]              # 24071 c
	movq r12, xmm15                              # 24077
	movq xmm15, qword ptr [r15 + 16]             # 24082 o
	movq rbx, xmm15                              # 24088
	movq xmm15, qword ptr [r15 + 32]             # 24093 a
	movq r11, xmm15                              # 24099
.L24104:
	#   acc += (uint64_t)a[i] << ((i * c) & 7);   [a=r11 i=r13 c=r12 acc=r14]
	mov edx, dword ptr [r11 + 4*r13]             # 24104 a
	{load} mov rcx, r13                          # 24108
	imul rcx, r12                                # 24111
	and rcx, 7                                   # 24115
	shl rdx, cl                                  # 24119
	{load} add r14, rdx                          # 24122
	#   for (uint64_t p = (i * c) >> 3, p_end = ((i + 1) * c) >> 3; p < p_end; p++) {   [i=r13 c=r12]
	{load} mov rdx, r13                          # 24125
	imul rdx, r12                                # 24128
	shr rdx, 3                                   # 24132
	lea rcx, [r13 + 1]                           # 24136
	imul rcx, r12                                # 24140
	shr rcx, 3                                   # 24144
	{load} cmp rdx, rcx                          # 24148
	jae .L24174                                  # 24151
.L24153:
	#     o[p] = (uint8_t)acc;   [acc=r14 o=rbx p=rdx]
	movzx esi, r14b                              # 24153
	mov byte ptr [rbx + rdx], sil                # 24157 o
	#     acc = acc >> 8;   [acc=r14]
	shr r14, 8                                   # 24161
	#   }   [p=rdx p_end=rcx]
	add rdx, 1                                   # 24165
	{load} cmp rdx, rcx                          # 24169
	jb .L24153                                   # 24172
.L24174:
	# }   [i=r13]
	add r13, 1                                   # 24174
	{load} cmp r13, rax                          # 24178
	jb .L24104                                   # 24181
.L24183:
	{load} xor eax, eax                          # 24183
	ret                                          # 24185
	.fill 22, 1, 204

# bounded(const mldsa_io *io, uint32_t a[256], const uint8_t s[512])
# frame of 2096 bytes at r15: arguments and saved values from 0, p from 32, m from 544, b from 1056
m_bounded:
	pxor xmm0, xmm0                              # 24208
	lea rax, [r15 + 32]                          # 24212 &p
	lea rdx, [r15 + 2096]                        # 24216 &next frame
.L24223:
	movdqu xmmword ptr [rax], xmm0               # 24223 zeros
	lea rax, [rax + 16]                          # 24227
	{load} cmp rax, rdx                          # 24231
	jb .L24223                                   # 24234
	# for (uint64_t t = 0; t < 512; t++) {
	{load} xor r14d, r14d                        # 24236
	movq xmm15, qword ptr [r15 + 16]             # 24239 s
	movq r13, xmm15                              # 24245
.L24250:
	#   p[t] = (uint8_t)(((uint8_t)((s[t] & 15) - 15) >> 7) + (uint8_t)((uint32_t)2 * ((uint8_t)((s[t] >> 4) - 15) >> 7)));   [s=r13 t=r14]
	movzx eax, byte ptr [r13 + r14]              # 24250 s
	and eax, 15                                  # 24256
	sub eax, 15                                  # 24259
	movzx eax, al                                # 24262
	shr eax, 7                                   # 24265
	movzx edx, byte ptr [r13 + r14]              # 24268 s
	shr edx, 4                                   # 24274
	sub edx, 15                                  # 24277
	movzx edx, dl                                # 24280
	shr edx, 7                                   # 24283
	imul edx, edx, 2                             # 24286
	{load} add eax, edx                          # 24289
	mov byte ptr [r15 + r14 + 32], al            # 24291 p
	# }   [t=r14]
	add r14, 1                                   # 24296
	cmp r14, 512                                 # 24300
	jb .L24250                                   # 24307
	# reveal(io, m, p, 512);
	{load} xor r14d, r14d                        # 24309
.L24312:
	movzx eax, byte ptr [r15 + r14 + 32]         # 24312 p
	mov byte ptr [r15 + r14 + 544], al           # 24318 m
	add r14, 1                                   # 24326
	cmp r14, 512                                 # 24330
	jb .L24312                                   # 24337
	movq xmm15, qword ptr [r15]                  # 24339 io
	movq rax, xmm15                              # 24344
	mov qword ptr [r15 + 2096], rax              # 24349 argument io
	lea rdx, [r15 + 544]                         # 24356 &m
	mov qword ptr [r15 + 2104], rdx              # 24363 argument p
	mov ecx, 512                                 # 24370
	mov qword ptr [r15 + 2112], rcx              # 24375 argument len
	mov esi, 1                                   # 24382
	mov qword ptr [r15 + 2120], rsi              # 24387 argument word
	lea r15, [r15 + 2096]                        # 24394
	call m_out1                                  # 24401
	lea r15, [r15 - 2096]                        # 24406
	# uint64_t n = 0;
	# for (uint64_t t = 0; t < 512; t++) {
	{load} xor r14d, r14d                        # 24413
	{load} xor r13d, r13d                        # 24416
	movq xmm15, qword ptr [r15 + 16]             # 24419 s
	movq r12, xmm15                              # 24425
.L24430:
	#   if (n < 256) {   [n=r14]
	cmp r14, 256                                 # 24430
	jae .L24503                                  # 24437
	#     b[n] = s[t] & 15;   [s=r12 t=r13 n=r14]
	movzx eax, byte ptr [r12 + r13]              # 24439 s
	and eax, 15                                  # 24444
	mov dword ptr [r15 + 4*r14 + 1056], eax      # 24447 b
	#     n += m[t] & 1;   [t=r13 n=r14]
	movzx eax, byte ptr [r15 + r13 + 544]        # 24455 m
	and rax, 1                                   # 24464
	{load} add r14, rax                          # 24468
	#     b[n] = s[t] >> 4;   [s=r12 t=r13 n=r14]
	movzx eax, byte ptr [r12 + r13]              # 24471 s
	shr eax, 4                                   # 24476
	mov dword ptr [r15 + 4*r14 + 1056], eax      # 24479 b
	#     n += (uint64_t)m[t] >> 1;   [t=r13 n=r14]
	movzx eax, byte ptr [r15 + r13 + 544]        # 24487 m
	shr rax, offset one                          # 24496
	{load} add r14, rax                          # 24500
.L24503:
	# }   [t=r13]
	add r13, 1                                   # 24503
	cmp r13, 512                                 # 24507
	jb .L24430                                   # 24514
	# p_vcopy(a, 256, b, 256);
	mov qword ptr [r15 + 16], r14                # 24516 n
	movq xmm15, qword ptr [r15]                  # 24520 io
	movq rax, xmm15                              # 24525
	mov qword ptr [r15 + 2096], rax              # 24530 argument io
	movq xmm15, qword ptr [r15 + 8]              # 24537 a
	movq rdx, xmm15                              # 24543
	mov qword ptr [r15 + 2104], rdx              # 24548 argument a
	mov ecx, 256                                 # 24555
	mov qword ptr [r15 + 2112], rcx              # 24560 argument a_len
	lea rsi, [r15 + 1056]                        # 24567 &b
	mov qword ptr [r15 + 2120], rsi              # 24574 argument b
	mov qword ptr [r15 + 2128], rcx              # 24581 argument b_len
	lea r15, [r15 + 2096]                        # 24588
	call m_vcopy                                 # 24595
	lea r15, [r15 - 2096]                        # 24600
	# p_fifth(a);
	movq xmm15, qword ptr [r15]                  # 24607 io
	movq rax, xmm15                              # 24612
	mov qword ptr [r15 + 2096], rax              # 24617 argument io
	movq xmm15, qword ptr [r15 + 8]              # 24624 a
	movq rax, xmm15                              # 24630
	mov qword ptr [r15 + 2104], rax              # 24635 argument a
	lea r15, [r15 + 2096]                        # 24642
	call m_fifth                                 # 24649
	lea r15, [r15 - 2096]                        # 24654
	# return n >> 8;
	movq xmm15, qword ptr [r15 + 16]             # 24661 n
	movq rax, xmm15                              # 24667
	shr rax, 8                                   # 24672
	ret                                          # 24676
	.fill 27, 1, 204

# fifth(uint32_t a[restrict 256])
# frame of 16 bytes at r15: arguments and saved values from 0
m_fifth:
	# for (uint64_t i = 0; i < 256; i++) {
	{load} xor r14d, r14d                        # 24704
	movq xmm15, qword ptr [r15 + 8]              # 24707 a
	movq r13, xmm15                              # 24713
.L24718:
	#   a[i] = (a[i] & 15) - 5 * ((205 * (a[i] & 15)) >> 10);   [a=r13 i=r14]
	mov eax, dword ptr [r13 + 4*r14]             # 24718 a
	and eax, 15                                  # 24723
	mov edx, dword ptr [r13 + 4*r14]             # 24726 a
	and edx, 15                                  # 24731
	imul edx, edx, 205                           # 24734
	shr edx, 10                                  # 24740
	imul edx, edx, 5                             # 24743
	{load} sub eax, edx                          # 24746
	mov dword ptr [r13 + 4*r14], eax             # 24748 a
	# }   [i=r14]
	add r14, 1                                   # 24753
	cmp r14, 256                                 # 24757
	jb .L24718                                   # 24764
	{load} xor eax, eax                          # 24766
	ret                                          # 24768
	.fill 15, 1, 204

# vcopy(uint32_t *restrict a, uint64_t a_len, const uint32_t *b, uint64_t b_len)
# frame of 48 bytes at r15: arguments and saved values from 0; loops work on 128 bits at a time
m_vcopy:
	# for (uint64_t i = 0; i < a_len; i++) {
	#   a[i] = b[i];
	# }
	movq xmm15, qword ptr [r15 + 16]             # 24784 a_len
	movq rax, xmm15                              # 24790
	and rax, 3                                   # 24795
	movq xmm15, qword ptr [r15 + 16]             # 24799 a_len
	movq rdx, xmm15                              # 24805
	{load} sub rdx, rax                          # 24810
	cmp rdx, 0                                   # 24813
	jbe .L24866                                  # 24817
	{load} xor r14d, r14d                        # 24819
	movq xmm15, qword ptr [r15 + 8]              # 24822 a
	movq r13, xmm15                              # 24828
	movq xmm15, qword ptr [r15 + 24]             # 24833 b
	movq r12, xmm15                              # 24839
.L24844:
	movdqu xmm0, xmmword ptr [r12 + 4*r14]       # 24844 b
	movdqu xmmword ptr [r13 + 4*r14], xmm0       # 24850 a
	add r14, 4                                   # 24857
	{load} cmp r14, rdx                          # 24861
	jb .L24844                                   # 24864
.L24866:
	movq xmm15, qword ptr [r15 + 16]             # 24866 a_len
	movq rax, xmm15                              # 24872
	{load} cmp rdx, rax                          # 24877
	jae .L24922                                  # 24880
	movq xmm15, qword ptr [r15 + 8]              # 24882 a
	movq r14, xmm15                              # 24888
	movq xmm15, qword ptr [r15 + 24]             # 24893 b
	movq r13, xmm15                              # 24899
.L24904:
	mov ecx, dword ptr [r13 + 4*rdx]             # 24904 b
	mov dword ptr [r14 + 4*rdx], ecx             # 24909 a
	add rdx, 1                                   # 24913
	{load} cmp rdx, rax                          # 24917
	jb .L24904                                   # 24920
.L24922:
	{load} xor eax, eax                          # 24922
	ret                                          # 24924
	.fill 19, 1, 204

# expand(uint32_t A[restrict 14336], const uint8_t rho[32])
# frame of 1072 bytes at r15: arguments and saved values from 0, s from 48, ix from 1056
m_expand:
	pxor xmm0, xmm0                              # 24944
	lea rax, [r15 + 48]                          # 24948 &s
	lea rdx, [r15 + 1072]                        # 24952 &next frame
.L24959:
	movdqu xmmword ptr [rax], xmm0               # 24959 zeros
	lea rax, [rax + 16]                          # 24963
	{load} cmp rax, rdx                          # 24967
	jb .L24959                                   # 24970
	# uint64_t ok = 1;
	# for (uint64_t r = 0; r < 8; r++) {
	mov eax, 1                                   # 24972
	mov qword ptr [r15 + 24], rax                # 24977 =1
	{load} xor r14d, r14d                        # 24981
	movq xmm15, qword ptr [r15]                  # 24984 io
	movq r13, xmm15                              # 24989
	movq xmm15, qword ptr [r15 + 16]             # 24994 rho
	movq r12, xmm15                              # 25000
.L25005:
	#   for (uint64_t c = 0; c < 7; c++) {
	mov qword ptr [r15 + 32], r14                # 25005 r
	{load} xor ebx, ebx                          # 25009
.L25011:
	#     ix[0] = (uint8_t)c;   [c=rbx]
	mov byte ptr [r15 + 1056], bl                # 25011 ix
	#     ix[1] = (uint8_t)r;   [r=r14]
	mov byte ptr [r15 + 1057], r14b              # 25018 ix+1
	#     p_shake128_2(rho, 32, ix, 2, s, 840);   [rho=r12 io=r13]
	mov qword ptr [r15 + 40], rbx                # 25025 c
	mov qword ptr [r15 + 1072], r13              # 25029 argument io
	mov qword ptr [r15 + 1080], r12              # 25036 argument m0
	mov eax, 32                                  # 25043
	mov qword ptr [r15 + 1088], rax              # 25048 argument m0_len
	lea rdx, [r15 + 1056]                        # 25055 &ix
	mov qword ptr [r15 + 1096], rdx              # 25062 argument m1
	mov ecx, 2                                   # 25069
	mov qword ptr [r15 + 1104], rcx              # 25074 argument m1_len
	lea rsi, [r15 + 48]                          # 25081 &s
	mov qword ptr [r15 + 1112], rsi              # 25085 argument out
	mov edi, 840                                 # 25092
	mov qword ptr [r15 + 1120], rdi              # 25097 argument out_len
	lea r15, [r15 + 1072]                        # 25104
	call m_shake128_2                            # 25111
	lea r15, [r15 - 1072]                        # 25116
	#     uint64_t a = p_uniform(280, A + 256 * (7 * r + c), s);
	mov eax, 7                                   # 25123
	movq xmm15, qword ptr [r15 + 32]             # 25128 r
	movq rdx, xmm15                              # 25134
	imul rax, rdx                                # 25139
	movq xmm15, qword ptr [r15 + 40]             # 25143 c
	movq rcx, xmm15                              # 25149
	{load} add rax, rcx                          # 25154
	mov esi, 256                                 # 25157
	imul rsi, rax                                # 25162
	movq xmm15, qword ptr [r15 + 8]              # 25166 A
	movq rax, xmm15                              # 25172
	lea rsi, [rax + 4*rsi]                       # 25177
	mov qword ptr [r15 + 1088], rsi              # 25181 argument a
	movq xmm15, qword ptr [r15]                  # 25188 io
	movq rsi, xmm15                              # 25193
	mov qword ptr [r15 + 1072], rsi              # 25198 argument io
	mov edi, 280                                 # 25205
	mov qword ptr [r15 + 1080], rdi              # 25210 argument k
	lea r8, [r15 + 48]                           # 25217 &s
	mov qword ptr [r15 + 1096], r8               # 25221 argument s
	lea r15, [r15 + 1072]                        # 25228
	call m_uniform                               # 25235
	lea r15, [r15 - 1072]                        # 25240
	#     if (a == 0) {   [a=rax]
	cmp rax, 0                                   # 25247
	jne .L25497                                  # 25251
	#       p_shake128_2(rho, 32, ix, 2, s, 1008);
	movq xmm15, qword ptr [r15]                  # 25257 io
	movq rax, xmm15                              # 25262
	mov qword ptr [r15 + 1072], rax              # 25267 argument io
	movq xmm15, qword ptr [r15 + 16]             # 25274 rho
	movq rdx, xmm15                              # 25280
	mov qword ptr [r15 + 1080], rdx              # 25285 argument m0
	mov ecx, 32                                  # 25292
	mov qword ptr [r15 + 1088], rcx              # 25297 argument m0_len
	lea rsi, [r15 + 1056]                        # 25304 &ix
	mov qword ptr [r15 + 1096], rsi              # 25311 argument m1
	mov edi, 2                                   # 25318
	mov qword ptr [r15 + 1104], rdi              # 25323 argument m1_len
	lea r8, [r15 + 48]                           # 25330 &s
	mov qword ptr [r15 + 1112], r8               # 25334 argument out
	mov r9d, 1008                                # 25341
	mov qword ptr [r15 + 1120], r9               # 25347 argument out_len
	lea r15, [r15 + 1072]                        # 25354
	call m_shake128_2                            # 25361
	lea r15, [r15 - 1072]                        # 25366
	#       a = p_uniform(336, A + 256 * (7 * r + c), s);
	mov eax, 7                                   # 25373
	movq xmm15, qword ptr [r15 + 32]             # 25378 r
	movq rdx, xmm15                              # 25384
	imul rax, rdx                                # 25389
	movq xmm15, qword ptr [r15 + 40]             # 25393 c
	movq rcx, xmm15                              # 25399
	{load} add rax, rcx                          # 25404
	mov esi, 256                                 # 25407
	imul rsi, rax                                # 25412
	movq xmm15, qword ptr [r15 + 8]              # 25416 A
	movq rax, xmm15                              # 25422
	lea rsi, [rax + 4*rsi]                       # 25427
	mov qword ptr [r15 + 1088], rsi              # 25431 argument a
	movq xmm15, qword ptr [r15]                  # 25438 io
	movq rsi, xmm15                              # 25443
	mov qword ptr [r15 + 1072], rsi              # 25448 argument io
	mov edi, 336                                 # 25455
	mov qword ptr [r15 + 1080], rdi              # 25460 argument k
	lea r8, [r15 + 48]                           # 25467 &s
	mov qword ptr [r15 + 1096], r8               # 25471 argument s
	lea r15, [r15 + 1072]                        # 25478
	call m_uniform                               # 25485
	lea r15, [r15 - 1072]                        # 25490
.L25497:
	#     ok &= a;   [a=rax]
	movq xmm15, qword ptr [r15 + 24]             # 25497 ok
	movq rdx, xmm15                              # 25503
	{load} and rax, rdx                          # 25508
	#   }
	movq xmm15, qword ptr [r15 + 40]             # 25511 c
	movq rbx, xmm15                              # 25517
	add rbx, 1                                   # 25522
	mov qword ptr [r15 + 24], rax                # 25526 ok
	movq xmm15, qword ptr [r15]                  # 25530 io
	movq r13, xmm15                              # 25535
	movq xmm15, qword ptr [r15 + 32]             # 25540 r
	movq r14, xmm15                              # 25546
	movq xmm15, qword ptr [r15 + 16]             # 25551 rho
	movq r12, xmm15                              # 25557
	cmp rbx, 7                                   # 25562
	jb .L25011                                   # 25566
	# }   [r=r14]
	add r14, 1                                   # 25572
	cmp r14, 8                                   # 25576
	jb .L25005                                   # 25580
	# return ok;
	ret                                          # 25586
	.fill 29, 1, 204

# uniform(uint64_t k, uint32_t a[restrict 256], const uint8_t s[1008])
# frame of 32 bytes at r15: arguments and saved values from 0
m_uniform:
	# uint64_t n = 0;
	# for (uint64_t t = 0, t_end = k; t < t_end; t++) {
	{load} xor eax, eax                          # 25616
	movq xmm15, qword ptr [r15 + 8]              # 25618 k
	movq rdx, xmm15                              # 25624
	cmp rdx, 0                                   # 25629
	jbe .L25747                                  # 25633
	{load} xor r14d, r14d                        # 25635
	movq xmm15, qword ptr [r15 + 16]             # 25638 a
	movq r13, xmm15                              # 25644
	movq xmm15, qword ptr [r15 + 24]             # 25649 s
	movq r12, xmm15                              # 25655
.L25660:
	#   uint32_t load24_r = p_load24(s + 3 * t);   [t=r14 s=r12]
	mov ecx, 3                                   # 25660
	imul rcx, r14                                # 25665
	lea rcx, [r12 + rcx]                         # 25669
	#     load24: return s[0] + ((uint32_t)s[1] << 8) + ((uint32_t)s[2] << 16);
	movzx esi, word ptr [rcx]                    # 25673
	movzx ecx, byte ptr [rcx + 2]                # 25676
	shl rcx, 16                                  # 25680
	{load} add rsi, rcx                          # 25684
	#   uint32_t z = load24_r & 0x7fffff;   [load24_r=rsi]
	and esi, 8388607                             # 25687
	#   if (z < 8380417 && n < 256) {   [z=rsi n=rax]
	cmp rsi, 8380417                             # 25693
	setb cl                                      # 25700
	movzx ecx, cl                                # 25703
	{load} cmp rax, 256                          # 25706
	setb dil                                     # 25713
	movzx edi, dil                               # 25717
	{load} and ecx, edi                          # 25721
	cmp rcx, 0                                   # 25723
	je .L25738                                   # 25727
	#     a[n] = z;   [a=r13 n=rax z=rsi]
	mov dword ptr [r13 + 4*rax], esi             # 25729 a
	#     n += 1;   [n=rax]
	add rax, 1                                   # 25734
.L25738:
	# }   [t=r14 t_end=rdx]
	add r14, 1                                   # 25738
	{load} cmp r14, rdx                          # 25742
	jb .L25660                                   # 25745
.L25747:
	# return n >> 8;   [n=rax]
	shr rax, 8                                   # 25747
	ret                                          # 25751
	.fill 24, 1, 204

# shake128_2(const uint8_t *m0, uint64_t m0_len, const uint8_t *m1, uint64_t m1_len, uint8_t *restrict out, uint64_t out_len)
# frame of 272 bytes at r15: arguments and saved values from 0, state from 64
m_shake128_2:
	pxor xmm0, xmm0                              # 25776
	lea rax, [r15 + 64]                          # 25780 &state
	lea rdx, [r15 + 272]                         # 25784 &next frame
.L25791:
	movdqu xmmword ptr [rax], xmm0               # 25791 zeros
	lea rax, [rax + 16]                          # 25795
	{load} cmp rax, rdx                          # 25799
	jb .L25791                                   # 25802
	# uint64_t pos = 0;
	# pos = p_sponge_absorb(pos, 168, state, m0, m0_len);   [pos=0]
	movq xmm15, qword ptr [r15]                  # 25804 io
	movq rax, xmm15                              # 25809
	mov qword ptr [r15 + 272], rax               # 25814 argument io
	{load} xor ecx, ecx                          # 25821
	mov qword ptr [r15 + 280], rcx               # 25823 argument p
	mov esi, 168                                 # 25830
	mov qword ptr [r15 + 288], rsi               # 25835 argument rate
	lea rdi, [r15 + 64]                          # 25842 &state
	mov qword ptr [r15 + 296], rdi               # 25846 argument a
	movq xmm15, qword ptr [r15 + 8]              # 25853 m0
	movq r8, xmm15                               # 25859
	mov qword ptr [r15 + 304], r8                # 25864 argument m
	movq xmm15, qword ptr [r15 + 16]             # 25871 m0_len
	movq r8, xmm15                               # 25877
	mov qword ptr [r15 + 312], r8                # 25882 argument m_len
	lea r15, [r15 + 272]                         # 25889
	call m_sponge_absorb                         # 25896
	lea r15, [r15 - 272]                         # 25901
	# pos = p_sponge_absorb(pos, 168, state, m1, m1_len);   [pos=rax]
	mov qword ptr [r15 + 280], rax               # 25908 argument p
	movq xmm15, qword ptr [r15]                  # 25915 io
	movq rax, xmm15                              # 25920
	mov qword ptr [r15 + 272], rax               # 25925 argument io
	mov edx, 168                                 # 25932
	mov qword ptr [r15 + 288], rdx               # 25937 argument rate
	lea rcx, [r15 + 64]                          # 25944 &state
	mov qword ptr [r15 + 296], rcx               # 25948 argument a
	movq xmm15, qword ptr [r15 + 24]             # 25955 m1
	movq rsi, xmm15                              # 25961
	mov qword ptr [r15 + 304], rsi               # 25966 argument m
	movq xmm15, qword ptr [r15 + 32]             # 25973 m1_len
	movq rsi, xmm15                              # 25979
	mov qword ptr [r15 + 312], rsi               # 25984 argument m_len
	lea r15, [r15 + 272]                         # 25991
	call m_sponge_absorb                         # 25998
	lea r15, [r15 - 272]                         # 26003
	# p_sponge_squeeze(pos, 168, 31, state, out, out_len);   [pos=rax]
	mov qword ptr [r15 + 280], rax               # 26010 argument p
	movq xmm15, qword ptr [r15]                  # 26017 io
	movq rax, xmm15                              # 26022
	mov qword ptr [r15 + 272], rax               # 26027 argument io
	mov eax, 168                                 # 26034
	mov qword ptr [r15 + 288], rax               # 26039 argument rate
	mov edx, 31                                  # 26046
	mov qword ptr [r15 + 296], rdx               # 26051 argument d
	lea rcx, [r15 + 64]                          # 26058 &state
	mov qword ptr [r15 + 304], rcx               # 26062 argument a
	movq xmm15, qword ptr [r15 + 40]             # 26069 out
	movq rsi, xmm15                              # 26075
	mov qword ptr [r15 + 312], rsi               # 26080 argument out
	movq xmm15, qword ptr [r15 + 48]             # 26087 out_len
	movq rsi, xmm15                              # 26093
	mov qword ptr [r15 + 320], rsi               # 26098 argument out_len
	lea r15, [r15 + 272]                         # 26105
	call m_sponge_squeeze                        # 26112
	lea r15, [r15 - 272]                         # 26117
	{load} xor eax, eax                          # 26124
	ret                                          # 26126
	.fill 17, 1, 204

# shake256_2(const uint8_t *m0, uint64_t m0_len, const uint8_t *m1, uint64_t m1_len, uint8_t *restrict out, uint64_t out_len)
# frame of 272 bytes at r15: arguments and saved values from 0, state from 64
m_shake256_2:
	pxor xmm0, xmm0                              # 26144
	lea rax, [r15 + 64]                          # 26148 &state
	lea rdx, [r15 + 272]                         # 26152 &next frame
.L26159:
	movdqu xmmword ptr [rax], xmm0               # 26159 zeros
	lea rax, [rax + 16]                          # 26163
	{load} cmp rax, rdx                          # 26167
	jb .L26159                                   # 26170
	# uint64_t pos = 0;
	# pos = p_sponge_absorb(pos, 136, state, m0, m0_len);   [pos=0]
	movq xmm15, qword ptr [r15]                  # 26172 io
	movq rax, xmm15                              # 26177
	mov qword ptr [r15 + 272], rax               # 26182 argument io
	{load} xor ecx, ecx                          # 26189
	mov qword ptr [r15 + 280], rcx               # 26191 argument p
	mov esi, 136                                 # 26198
	mov qword ptr [r15 + 288], rsi               # 26203 argument rate
	lea rdi, [r15 + 64]                          # 26210 &state
	mov qword ptr [r15 + 296], rdi               # 26214 argument a
	movq xmm15, qword ptr [r15 + 8]              # 26221 m0
	movq r8, xmm15                               # 26227
	mov qword ptr [r15 + 304], r8                # 26232 argument m
	movq xmm15, qword ptr [r15 + 16]             # 26239 m0_len
	movq r8, xmm15                               # 26245
	mov qword ptr [r15 + 312], r8                # 26250 argument m_len
	lea r15, [r15 + 272]                         # 26257
	call m_sponge_absorb                         # 26264
	lea r15, [r15 - 272]                         # 26269
	# pos = p_sponge_absorb(pos, 136, state, m1, m1_len);   [pos=rax]
	mov qword ptr [r15 + 280], rax               # 26276 argument p
	movq xmm15, qword ptr [r15]                  # 26283 io
	movq rax, xmm15                              # 26288
	mov qword ptr [r15 + 272], rax               # 26293 argument io
	mov edx, 136                                 # 26300
	mov qword ptr [r15 + 288], rdx               # 26305 argument rate
	lea rcx, [r15 + 64]                          # 26312 &state
	mov qword ptr [r15 + 296], rcx               # 26316 argument a
	movq xmm15, qword ptr [r15 + 24]             # 26323 m1
	movq rsi, xmm15                              # 26329
	mov qword ptr [r15 + 304], rsi               # 26334 argument m
	movq xmm15, qword ptr [r15 + 32]             # 26341 m1_len
	movq rsi, xmm15                              # 26347
	mov qword ptr [r15 + 312], rsi               # 26352 argument m_len
	lea r15, [r15 + 272]                         # 26359
	call m_sponge_absorb                         # 26366
	lea r15, [r15 - 272]                         # 26371
	# p_sponge_squeeze(pos, 136, 31, state, out, out_len);   [pos=rax]
	mov qword ptr [r15 + 280], rax               # 26378 argument p
	movq xmm15, qword ptr [r15]                  # 26385 io
	movq rax, xmm15                              # 26390
	mov qword ptr [r15 + 272], rax               # 26395 argument io
	mov eax, 136                                 # 26402
	mov qword ptr [r15 + 288], rax               # 26407 argument rate
	mov edx, 31                                  # 26414
	mov qword ptr [r15 + 296], rdx               # 26419 argument d
	lea rcx, [r15 + 64]                          # 26426 &state
	mov qword ptr [r15 + 304], rcx               # 26430 argument a
	movq xmm15, qword ptr [r15 + 40]             # 26437 out
	movq rsi, xmm15                              # 26443
	mov qword ptr [r15 + 312], rsi               # 26448 argument out
	movq xmm15, qword ptr [r15 + 48]             # 26455 out_len
	movq rsi, xmm15                              # 26461
	mov qword ptr [r15 + 320], rsi               # 26466 argument out_len
	lea r15, [r15 + 272]                         # 26473
	call m_sponge_squeeze                        # 26480
	lea r15, [r15 - 272]                         # 26485
	{load} xor eax, eax                          # 26492
	ret                                          # 26494
	.fill 17, 1, 204

# shake256_1(const uint8_t *m0, uint64_t m0_len, uint8_t *restrict out, uint64_t out_len)
# frame of 256 bytes at r15: arguments and saved values from 0, state from 48
m_shake256_1:
	pxor xmm0, xmm0                              # 26512
	lea rax, [r15 + 48]                          # 26516 &state
	lea rdx, [r15 + 256]                         # 26520 &next frame
.L26527:
	movdqu xmmword ptr [rax], xmm0               # 26527 zeros
	lea rax, [rax + 16]                          # 26531
	{load} cmp rax, rdx                          # 26535
	jb .L26527                                   # 26538
	# uint64_t pos = 0;
	# pos = p_sponge_absorb(pos, 136, state, m0, m0_len);   [pos=0]
	movq xmm15, qword ptr [r15]                  # 26540 io
	movq rax, xmm15                              # 26545
	mov qword ptr [r15 + 256], rax               # 26550 argument io
	{load} xor ecx, ecx                          # 26557
	mov qword ptr [r15 + 264], rcx               # 26559 argument p
	mov esi, 136                                 # 26566
	mov qword ptr [r15 + 272], rsi               # 26571 argument rate
	lea rdi, [r15 + 48]                          # 26578 &state
	mov qword ptr [r15 + 280], rdi               # 26582 argument a
	movq xmm15, qword ptr [r15 + 8]              # 26589 m0
	movq r8, xmm15                               # 26595
	mov qword ptr [r15 + 288], r8                # 26600 argument m
	movq xmm15, qword ptr [r15 + 16]             # 26607 m0_len
	movq r8, xmm15                               # 26613
	mov qword ptr [r15 + 296], r8                # 26618 argument m_len
	lea r15, [r15 + 256]                         # 26625
	call m_sponge_absorb                         # 26632
	lea r15, [r15 - 256]                         # 26637
	# p_sponge_squeeze(pos, 136, 31, state, out, out_len);   [pos=rax]
	mov qword ptr [r15 + 264], rax               # 26644 argument p
	movq xmm15, qword ptr [r15]                  # 26651 io
	movq rax, xmm15                              # 26656
	mov qword ptr [r15 + 256], rax               # 26661 argument io
	mov eax, 136                                 # 26668
	mov qword ptr [r15 + 272], rax               # 26673 argument rate
	mov edx, 31                                  # 26680
	mov qword ptr [r15 + 280], rdx               # 26685 argument d
	lea rcx, [r15 + 48]                          # 26692 &state
	mov qword ptr [r15 + 288], rcx               # 26696 argument a
	movq xmm15, qword ptr [r15 + 24]             # 26703 out
	movq rsi, xmm15                              # 26709
	mov qword ptr [r15 + 296], rsi               # 26714 argument out
	movq xmm15, qword ptr [r15 + 32]             # 26721 out_len
	movq rsi, xmm15                              # 26727
	mov qword ptr [r15 + 304], rsi               # 26732 argument out_len
	lea r15, [r15 + 256]                         # 26739
	call m_sponge_squeeze                        # 26746
	lea r15, [r15 - 256]                         # 26751
	{load} xor eax, eax                          # 26758
	ret                                          # 26760
	.fill 23, 1, 204

# shake256_3(const uint8_t *m0, uint64_t m0_len, const uint8_t *m1, uint64_t m1_len, const uint8_t *m2, uint64_t m2_len, uint8_t *restrict out, uint64_t out_len)
# frame of 288 bytes at r15: arguments and saved values from 0, state from 80
m_shake256_3:
	pxor xmm0, xmm0                              # 26784
	lea rax, [r15 + 80]                          # 26788 &state
	lea rdx, [r15 + 288]                         # 26792 &next frame
.L26799:
	movdqu xmmword ptr [rax], xmm0               # 26799 zeros
	lea rax, [rax + 16]                          # 26803
	{load} cmp rax, rdx                          # 26807
	jb .L26799                                   # 26810
	# uint64_t pos = 0;
	# pos = p_sponge_absorb(pos, 136, state, m0, m0_len);   [pos=0]
	movq xmm15, qword ptr [r15]                  # 26812 io
	movq rax, xmm15                              # 26817
	mov qword ptr [r15 + 288], rax               # 26822 argument io
	{load} xor ecx, ecx                          # 26829
	mov qword ptr [r15 + 296], rcx               # 26831 argument p
	mov esi, 136                                 # 26838
	mov qword ptr [r15 + 304], rsi               # 26843 argument rate
	lea rdi, [r15 + 80]                          # 26850 &state
	mov qword ptr [r15 + 312], rdi               # 26854 argument a
	movq xmm15, qword ptr [r15 + 8]              # 26861 m0
	movq r8, xmm15                               # 26867
	mov qword ptr [r15 + 320], r8                # 26872 argument m
	movq xmm15, qword ptr [r15 + 16]             # 26879 m0_len
	movq r8, xmm15                               # 26885
	mov qword ptr [r15 + 328], r8                # 26890 argument m_len
	lea r15, [r15 + 288]                         # 26897
	call m_sponge_absorb                         # 26904
	lea r15, [r15 - 288]                         # 26909
	# pos = p_sponge_absorb(pos, 136, state, m1, m1_len);   [pos=rax]
	mov qword ptr [r15 + 296], rax               # 26916 argument p
	movq xmm15, qword ptr [r15]                  # 26923 io
	movq rax, xmm15                              # 26928
	mov qword ptr [r15 + 288], rax               # 26933 argument io
	mov edx, 136                                 # 26940
	mov qword ptr [r15 + 304], rdx               # 26945 argument rate
	lea rcx, [r15 + 80]                          # 26952 &state
	mov qword ptr [r15 + 312], rcx               # 26956 argument a
	movq xmm15, qword ptr [r15 + 24]             # 26963 m1
	movq rsi, xmm15                              # 26969
	mov qword ptr [r15 + 320], rsi               # 26974 argument m
	movq xmm15, qword ptr [r15 + 32]             # 26981 m1_len
	movq rsi, xmm15                              # 26987
	mov qword ptr [r15 + 328], rsi               # 26992 argument m_len
	lea r15, [r15 + 288]                         # 26999
	call m_sponge_absorb                         # 27006
	lea r15, [r15 - 288]                         # 27011
	# pos = p_sponge_absorb(pos, 136, state, m2, m2_len);   [pos=rax]
	mov qword ptr [r15 + 296], rax               # 27018 argument p
	movq xmm15, qword ptr [r15]                  # 27025 io
	movq rax, xmm15                              # 27030
	mov qword ptr [r15 + 288], rax               # 27035 argument io
	mov edx, 136                                 # 27042
	mov qword ptr [r15 + 304], rdx               # 27047 argument rate
	lea rcx, [r15 + 80]                          # 27054 &state
	mov qword ptr [r15 + 312], rcx               # 27058 argument a
	movq xmm15, qword ptr [r15 + 40]             # 27065 m2
	movq rsi, xmm15                              # 27071
	mov qword ptr [r15 + 320], rsi               # 27076 argument m
	movq xmm15, qword ptr [r15 + 48]             # 27083 m2_len
	movq rsi, xmm15                              # 27089
	mov qword ptr [r15 + 328], rsi               # 27094 argument m_len
	lea r15, [r15 + 288]                         # 27101
	call m_sponge_absorb                         # 27108
	lea r15, [r15 - 288]                         # 27113
	# p_sponge_squeeze(pos, 136, 31, state, out, out_len);   [pos=rax]
	mov qword ptr [r15 + 296], rax               # 27120 argument p
	movq xmm15, qword ptr [r15]                  # 27127 io
	movq rax, xmm15                              # 27132
	mov qword ptr [r15 + 288], rax               # 27137 argument io
	mov eax, 136                                 # 27144
	mov qword ptr [r15 + 304], rax               # 27149 argument rate
	mov edx, 31                                  # 27156
	mov qword ptr [r15 + 312], rdx               # 27161 argument d
	lea rcx, [r15 + 80]                          # 27168 &state
	mov qword ptr [r15 + 320], rcx               # 27172 argument a
	movq xmm15, qword ptr [r15 + 56]             # 27179 out
	movq rsi, xmm15                              # 27185
	mov qword ptr [r15 + 328], rsi               # 27190 argument out
	movq xmm15, qword ptr [r15 + 64]             # 27197 out_len
	movq rsi, xmm15                              # 27203
	mov qword ptr [r15 + 336], rsi               # 27208 argument out_len
	lea r15, [r15 + 288]                         # 27215
	call m_sponge_squeeze                        # 27222
	lea r15, [r15 - 288]                         # 27227
	{load} xor eax, eax                          # 27234
	ret                                          # 27236
	.fill 27, 1, 204

# sponge_squeeze(uint64_t p, uint64_t rate, uint64_t d, uint64_t a[restrict 25], uint8_t *restrict out, uint64_t out_len)
# frame of 64 bytes at r15: arguments and saved values from 0
m_sponge_squeeze:
	# p_sponge_xor(p, d, a);
	#   sponge_xor: a[p >> 3] ^= (uint64_t)(uint8_t)b << (8 * (p & 7));
	movq xmm15, qword ptr [r15 + 8]              # 27264 p
	movq rax, xmm15                              # 27270
	shr rax, 3                                   # 27275
	movq xmm15, qword ptr [r15 + 8]              # 27279 p
	movq rdx, xmm15                              # 27285
	shr rdx, 3                                   # 27290
	movq xmm15, qword ptr [r15 + 32]             # 27294 sponge_squeeze.a
	movq rcx, xmm15                              # 27300
	mov rdx, qword ptr [rcx + 8*rdx]             # 27305 sponge_squeeze.a
	movq xmm15, qword ptr [r15 + 24]             # 27309 b
	movq rsi, xmm15                              # 27315
	movzx esi, sil                               # 27320
	movq xmm15, qword ptr [r15 + 8]              # 27324 p
	movq rdi, xmm15                              # 27330
	and rdi, 7                                   # 27335
	mov r8d, 8                                   # 27339
	imul r8, rdi                                 # 27345
	{load} mov rcx, r8                           # 27349
	shl rsi, cl                                  # 27352
	{load} xor rdx, rsi                          # 27355
	movq xmm15, qword ptr [r15 + 32]             # 27358 sponge_squeeze.a
	movq rcx, xmm15                              # 27364
	mov qword ptr [rcx + 8*rax], rdx             # 27369 sponge_squeeze.a
	# p_sponge_xor(rate - 1, 128, a);
	movq xmm15, qword ptr [r15 + 16]             # 27373 rate
	movq rax, xmm15                              # 27379
	sub rax, 1                                   # 27384
	#   sponge_xor: a[p >> 3] ^= (uint64_t)(uint8_t)b << (8 * (p & 7));   [p=rax sponge_squeeze.a=rcx b=128]
	{load} mov rdx, rax                          # 27388
	shr rdx, 3                                   # 27391
	{load} mov rsi, rax                          # 27395
	shr rsi, 3                                   # 27398
	mov rsi, qword ptr [rcx + 8*rsi]             # 27402 sponge_squeeze.a
	and rax, 7                                   # 27406
	mov edi, 8                                   # 27410
	imul rdi, rax                                # 27415
	{load} mov rcx, rdi                          # 27419
	mov eax, 128                                 # 27422
	shl rax, cl                                  # 27427
	{load} xor rsi, rax                          # 27430
	movq xmm15, qword ptr [r15 + 32]             # 27433 sponge_squeeze.a
	movq rax, xmm15                              # 27439
	mov qword ptr [rax + 8*rdx], rsi             # 27444 sponge_squeeze.a
	# uint64_t blocks = out_len / rate;
	movq xmm15, qword ptr [r15 + 16]             # 27448 rate
	movq rcx, xmm15                              # 27454
	movq xmm15, qword ptr [r15 + 48]             # 27459 out_len
	movq rax, xmm15                              # 27465
	{load} xor edx, edx                          # 27470
	div rcx                                      # 27472
	# for (uint64_t i = 0, i_end = blocks; i < i_end; i++) {   [blocks=rax]
	cmp rax, 0                                   # 27475
	jbe .L27713                                  # 27479
	mov qword ptr [r15 + 24], rax                # 27485 blocks
	{load} xor edx, edx                          # 27489
	mov qword ptr [r15 + 8], rdx                 # 27491 =0
	movq xmm15, qword ptr [r15]                  # 27495 io
	movq r14, xmm15                              # 27500
	movq xmm15, qword ptr [r15 + 32]             # 27505 a
	movq r13, xmm15                              # 27511
.L27516:
	#   p_keccak_f(a);   [a=r13 io=r14]
	mov qword ptr [r15 + 64], r14                # 27516 argument io
	mov qword ptr [r15 + 72], r13                # 27520 argument a
	lea r15, [r15 + 64]                          # 27524
	call m_keccak_f                              # 27528
	lea r15, [r15 - 64]                          # 27533
	#   p_sponge_read(out + rate * i, rate, a);
	movq xmm15, qword ptr [r15 + 16]             # 27537 rate
	movq rax, xmm15                              # 27543
	movq xmm15, qword ptr [r15 + 8]              # 27548 i
	movq rdx, xmm15                              # 27554
	imul rax, rdx                                # 27559
	movq xmm15, qword ptr [r15 + 40]             # 27563 out
	movq rcx, xmm15                              # 27569
	lea rax, [rcx + rax]                         # 27574
	mov qword ptr [r15 + 72], rax                # 27578 argument out
	movq xmm15, qword ptr [r15]                  # 27582 io
	movq rax, xmm15                              # 27587
	mov qword ptr [r15 + 64], rax                # 27592 argument io
	movq xmm15, qword ptr [r15 + 16]             # 27596 rate
	movq rsi, xmm15                              # 27602
	mov qword ptr [r15 + 80], rsi                # 27607 argument out_len
	movq xmm15, qword ptr [r15 + 32]             # 27611 a
	movq rdi, xmm15                              # 27617
	mov qword ptr [r15 + 88], rdi                # 27622 argument a
	lea r15, [r15 + 64]                          # 27626
	call m_sponge_read                           # 27630
	lea r15, [r15 - 64]                          # 27635
	# }
	movq xmm15, qword ptr [r15 + 8]              # 27639 i
	movq rax, xmm15                              # 27645
	add rax, 1                                   # 27650
	mov qword ptr [r15 + 8], rax                 # 27654 i
	movq xmm15, qword ptr [r15]                  # 27658 io
	movq r14, xmm15                              # 27663
	movq xmm15, qword ptr [r15 + 32]             # 27668 a
	movq r13, xmm15                              # 27674
	movq xmm15, qword ptr [r15 + 24]             # 27679 blocks
	movq rdx, xmm15                              # 27685
	{load} cmp rax, rdx                          # 27690
	jb .L27516                                   # 27693
	movq xmm15, qword ptr [r15 + 16]             # 27699 rate
	movq rcx, xmm15                              # 27705
	{load} mov rax, rdx                          # 27710
.L27713:
	# uint64_t rest = out_len % rate;   [rate=rcx]
	{load} mov rsi, rax                          # 27713
	movq xmm15, qword ptr [r15 + 48]             # 27716 out_len
	movq rax, xmm15                              # 27722
	{load} xor edx, edx                          # 27727
	div rcx                                      # 27729
	imul rax, rcx                                # 27732
	movq xmm15, qword ptr [r15 + 48]             # 27736 out_len
	movq rdx, xmm15                              # 27742
	{load} sub rdx, rax                          # 27747
	# if (rest != 0) {   [rest=rdx]
	cmp rdx, 0                                   # 27750
	je .L27912                                   # 27754
	#   p_keccak_f(a);
	mov qword ptr [r15 + 8], rdx                 # 27760 rest
	mov qword ptr [r15 + 24], rsi                # 27764 blocks
	movq xmm15, qword ptr [r15]                  # 27768 io
	movq rax, xmm15                              # 27773
	mov qword ptr [r15 + 64], rax                # 27778 argument io
	movq xmm15, qword ptr [r15 + 32]             # 27782 a
	movq rdi, xmm15                              # 27788
	mov qword ptr [r15 + 72], rdi                # 27793 argument a
	lea r15, [r15 + 64]                          # 27797
	call m_keccak_f                              # 27801
	lea r15, [r15 - 64]                          # 27806
	#   p_sponge_read(out + rate * blocks, rest, a);
	movq xmm15, qword ptr [r15 + 16]             # 27810 rate
	movq rax, xmm15                              # 27816
	movq xmm15, qword ptr [r15 + 24]             # 27821 blocks
	movq rdx, xmm15                              # 27827
	imul rax, rdx                                # 27832
	movq xmm15, qword ptr [r15 + 40]             # 27836 out
	movq rdx, xmm15                              # 27842
	lea rax, [rdx + rax]                         # 27847
	mov qword ptr [r15 + 72], rax                # 27851 argument out
	movq xmm15, qword ptr [r15]                  # 27855 io
	movq rax, xmm15                              # 27860
	mov qword ptr [r15 + 64], rax                # 27865 argument io
	movq xmm15, qword ptr [r15 + 8]              # 27869 rest
	movq rax, xmm15                              # 27875
	mov qword ptr [r15 + 80], rax                # 27880 argument out_len
	movq xmm15, qword ptr [r15 + 32]             # 27884 a
	movq rax, xmm15                              # 27890
	mov qword ptr [r15 + 88], rax                # 27895 argument a
	lea r15, [r15 + 64]                          # 27899
	call m_sponge_read                           # 27903
	lea r15, [r15 - 64]                          # 27908
.L27912:
	{load} xor eax, eax                          # 27912
	ret                                          # 27914
	.fill 21, 1, 204

# sponge_read(uint8_t *restrict out, uint64_t out_len, const uint64_t a[25])
# frame of 32 bytes at r15: arguments and saved values from 0
m_sponge_read:
	# for (uint64_t i = 0, i_end = out_len >> 3; i < i_end; i++) {
	movq xmm15, qword ptr [r15 + 16]             # 27936 out_len
	movq rax, xmm15                              # 27942
	shr rax, 3                                   # 27947
	cmp rax, 0                                   # 27951
	jbe .L28123                                  # 27955
	{load} xor r14d, r14d                        # 27961
	movq xmm15, qword ptr [r15 + 8]              # 27964 out
	movq r13, xmm15                              # 27970
	movq xmm15, qword ptr [r15 + 24]             # 27975 a
	movq r12, xmm15                              # 27981
.L27986:
	#   p_store_lane(a[i], out + 8 * i);   [a=r12 i=r14 out=r13]
	mov rdx, qword ptr [r12 + 8*r14]             # 27986 a
	mov ecx, 8                                   # 27990
	imul rcx, r14                                # 27995
	lea rcx, [r13 + rcx]                         # 27999
	#     store_lane: out[0] = (uint8_t)v;   [v=rdx]
	movzx esi, dl                                # 28004
	mov byte ptr [rcx], sil                      # 28007
	#     store_lane: out[1] = (uint8_t)(v >> 8);   [v=rdx]
	{load} mov rsi, rdx                          # 28010
	shr rsi, 8                                   # 28013
	movzx esi, sil                               # 28017
	mov byte ptr [rcx + 1], sil                  # 28021
	#     store_lane: out[2] = (uint8_t)(v >> 16);   [v=rdx]
	{load} mov rsi, rdx                          # 28025
	shr rsi, 16                                  # 28028
	movzx esi, sil                               # 28032
	mov byte ptr [rcx + 2], sil                  # 28036
	#     store_lane: out[3] = (uint8_t)(v >> 24);   [v=rdx]
	{load} mov rsi, rdx                          # 28040
	shr rsi, 24                                  # 28043
	movzx esi, sil                               # 28047
	mov byte ptr [rcx + 3], sil                  # 28051
	#     store_lane: out[4] = (uint8_t)(v >> 32);   [v=rdx]
	{load} mov rsi, rdx                          # 28055
	shr rsi, 32                                  # 28058
	movzx esi, sil                               # 28062
	mov byte ptr [rcx + 4], sil                  # 28066
	#     store_lane: out[5] = (uint8_t)(v >> 40);   [v=rdx]
	{load} mov rsi, rdx                          # 28070
	shr rsi, 40                                  # 28073
	movzx esi, sil                               # 28077
	mov byte ptr [rcx + 5], sil                  # 28081
	#     store_lane: out[6] = (uint8_t)(v >> 48);   [v=rdx]
	{load} mov rsi, rdx                          # 28085
	shr rsi, 48                                  # 28088
	movzx esi, sil                               # 28092
	mov byte ptr [rcx + 6], sil                  # 28096
	#     store_lane: out[7] = (uint8_t)(v >> 56);   [v=rdx]
	shr rdx, 56                                  # 28100
	movzx edx, dl                                # 28104
	mov byte ptr [rcx + 7], dl                   # 28107
	# }   [i=r14 i_end=rax]
	add r14, 1                                   # 28110
	{load} cmp r14, rax                          # 28114
	jb .L27986                                   # 28117
.L28123:
	# for (uint64_t j = out_len - (out_len & 7); j < out_len; j++) {
	movq xmm15, qword ptr [r15 + 16]             # 28123 out_len
	movq rax, xmm15                              # 28129
	and rax, 7                                   # 28134
	movq xmm15, qword ptr [r15 + 16]             # 28138 out_len
	movq rdx, xmm15                              # 28144
	{load} sub rdx, rax                          # 28149
	movq xmm15, qword ptr [r15 + 16]             # 28152 out_len
	movq rax, xmm15                              # 28158
	{load} cmp rdx, rax                          # 28163
	jae .L28244                                  # 28166
	movq xmm15, qword ptr [r15 + 8]              # 28168 out
	movq r14, xmm15                              # 28174
	movq xmm15, qword ptr [r15 + 24]             # 28179 a
	movq r13, xmm15                              # 28185
.L28190:
	#   out[j] = (uint8_t)(a[j >> 3] >> (8 * (j & 7)));   [j=rdx a=r13 out=r14]
	{load} mov rcx, rdx                          # 28190
	shr rcx, 3                                   # 28193
	mov rcx, qword ptr [r13 + 8*rcx]             # 28197 a
	{load} mov rsi, rdx                          # 28202
	and rsi, 7                                   # 28205
	mov edi, 8                                   # 28209
	imul rdi, rsi                                # 28214
	{load} mov rsi, rcx                          # 28218
	{load} mov rcx, rdi                          # 28221
	shr rsi, cl                                  # 28224
	movzx esi, sil                               # 28227
	mov byte ptr [r14 + rdx], sil                # 28231 out
	# }   [j=rdx]
	add rdx, 1                                   # 28235
	{load} cmp rdx, rax                          # 28239
	jb .L28190                                   # 28242
.L28244:
	{load} xor eax, eax                          # 28244
	ret                                          # 28246
	.fill 25, 1, 204

# sponge_absorb(uint64_t p, uint64_t rate, uint64_t a[restrict 25], const uint8_t *m, uint64_t m_len)
# frame of 48 bytes at r15: arguments and saved values from 0
m_sponge_absorb:
	# uint64_t pos = p;
	# for (uint64_t i = 0; i < m_len; i++) {
	movq xmm15, qword ptr [r15 + 40]             # 28272 m_len
	movq rax, xmm15                              # 28278
	cmp rax, 0                                   # 28283
	jbe .L28528                                  # 28287
	movq xmm15, qword ptr [r15 + 8]              # 28293 p
	movq r14, xmm15                              # 28299
	{load} xor r13d, r13d                        # 28304
	movq xmm15, qword ptr [r15]                  # 28307 io
	movq r12, xmm15                              # 28312
	movq xmm15, qword ptr [r15 + 16]             # 28317 rate
	movq rbx, xmm15                              # 28323
	movq xmm15, qword ptr [r15 + 24]             # 28328 a
	movq r11, xmm15                              # 28334
	movq xmm15, qword ptr [r15 + 32]             # 28339 m
	movq r10, xmm15                              # 28345
.L28350:
	#   p_sponge_xor(pos, m[i], a);   [m=r10 i=r13 pos=r14]
	movzx edx, byte ptr [r10 + r13]              # 28350 m
	#     sponge_xor: a[p >> 3] ^= (uint64_t)(uint8_t)b << (8 * (p & 7));   [p=r14 sponge_absorb.a=r11 b=rdx]
	{load} mov rcx, r14                          # 28355
	shr rcx, 3                                   # 28358
	{load} mov rsi, r14                          # 28362
	shr rsi, 3                                   # 28365
	mov rsi, qword ptr [r11 + 8*rsi]             # 28369 sponge_absorb.a
	movzx edx, dl                                # 28373
	{load} mov rdi, r14                          # 28376
	and rdi, 7                                   # 28379
	mov r8d, 8                                   # 28383
	imul r8, rdi                                 # 28389
	{load} mov rdi, rcx                          # 28393
	{load} mov rcx, r8                           # 28396
	shl rdx, cl                                  # 28399
	{load} xor rsi, rdx                          # 28402
	mov qword ptr [r11 + 8*rdi], rsi             # 28405 sponge_absorb.a
	#   pos += 1;   [pos=r14]
	add r14, 1                                   # 28409
	#   if (pos == rate) {   [pos=r14 rate=rbx]
	{load} cmp r14, rbx                          # 28413
	jne .L28511                                  # 28416
	#     p_keccak_f(a);   [a=r11 io=r12]
	mov qword ptr [r15 + 8], r13                 # 28418 i
	mov qword ptr [r15 + 48], r12                # 28422 argument io
	mov qword ptr [r15 + 56], r11                # 28426 argument a
	lea r15, [r15 + 48]                          # 28430
	call m_keccak_f                              # 28434
	lea r15, [r15 - 48]                          # 28439
	#     pos = 0;
	movq xmm15, qword ptr [r15]                  # 28443 io
	movq r12, xmm15                              # 28448
	movq xmm15, qword ptr [r15 + 16]             # 28453 rate
	movq rbx, xmm15                              # 28459
	{load} xor r14d, r14d                        # 28464
	movq xmm15, qword ptr [r15 + 24]             # 28467 a
	movq r11, xmm15                              # 28473
	movq xmm15, qword ptr [r15 + 32]             # 28478 m
	movq r10, xmm15                              # 28484
	movq xmm15, qword ptr [r15 + 8]              # 28489 i
	movq r13, xmm15                              # 28495
	movq xmm15, qword ptr [r15 + 40]             # 28500
	movq rax, xmm15                              # 28506
.L28511:
	# }   [i=r13]
	add r13, 1                                   # 28511
	{load} cmp r13, rax                          # 28515
	jb .L28350                                   # 28518
	mov qword ptr [r15 + 8], r14                 # 28524 pos
.L28528:
	# return pos;
	movq xmm15, qword ptr [r15 + 8]              # 28528 pos
	movq rax, xmm15                              # 28534
	ret                                          # 28539
	.fill 20, 1, 204

# keccak_f(uint64_t a[restrict 25])
# frame of 368 bytes at r15: arguments and saved values from 0
m_keccak_f:
	# uint64_t a0 = a[0];
	movq xmm15, qword ptr [r15 + 8]              # 28560 a
	movq rax, xmm15                              # 28566
	mov rdx, qword ptr [rax]                     # 28571 a
	# uint64_t a1 = a[1];   [a=rax]
	mov rcx, qword ptr [rax + 8]                 # 28574 a+8
	# uint64_t a2 = a[2];   [a=rax]
	mov rsi, qword ptr [rax + 16]                # 28578 a+16
	# uint64_t a3 = a[3];   [a=rax]
	mov rdi, qword ptr [rax + 24]                # 28582 a+24
	# uint64_t a4 = a[4];   [a=rax]
	mov r8, qword ptr [rax + 32]                 # 28586 a+32
	# uint64_t a5 = a[5];   [a=rax]
	mov r9, qword ptr [rax + 40]                 # 28590 a+40
	# uint64_t a6 = a[6];   [a=rax]
	mov r10, qword ptr [rax + 48]                # 28594 a+48
	# uint64_t a7 = a[7];   [a=rax]
	mov r11, qword ptr [rax + 56]                # 28598 a+56
	# uint64_t a8 = a[8];   [a=rax]
	mov rbx, qword ptr [rax + 64]                # 28602 a+64
	# uint64_t a9 = a[9];   [a=rax]
	mov r12, qword ptr [rax + 72]                # 28606 a+72
	# uint64_t a10 = a[10];   [a=rax]
	mov r13, qword ptr [rax + 80]                # 28610 a+80
	# uint64_t a11 = a[11];   [a=rax]
	mov r14, qword ptr [rax + 88]                # 28614 a+88
	# uint64_t a12 = a[12];   [a=rax]
	mov qword ptr [r15], r8                      # 28618 a4
	mov r8, qword ptr [rax + 96]                 # 28621 a+96
	# uint64_t a13 = a[13];   [a=rax]
	mov qword ptr [r15 + 16], r12                # 28625 a9
	mov r12, qword ptr [rax + 104]               # 28629 a+104
	# uint64_t a14 = a[14];   [a=rax]
	mov qword ptr [r15 + 24], r12                # 28633 a13
	mov r12, qword ptr [rax + 112]               # 28637 a+112
	# uint64_t a15 = a[15];   [a=rax]
	mov qword ptr [r15 + 32], r12                # 28641 a14
	mov r12, qword ptr [rax + 120]               # 28645 a+120
	# uint64_t a16 = a[16];   [a=rax]
	mov qword ptr [r15 + 40], rdi                # 28649 a3
	mov rdi, qword ptr [rax + 128]               # 28653 a+128
	# uint64_t a17 = a[17];   [a=rax]
	mov qword ptr [r15 + 48], rbx                # 28660 a8
	mov rbx, qword ptr [rax + 136]               # 28664 a+136
	# uint64_t a18 = a[18];   [a=rax]
	mov qword ptr [r15 + 56], rbx                # 28671 a17
	mov rbx, qword ptr [rax + 144]               # 28675 a+144
	# uint64_t a19 = a[19];   [a=rax]
	mov qword ptr [r15 + 64], rbx                # 28682 a18
	mov rbx, qword ptr [rax + 152]               # 28686 a+152
	# uint64_t a20 = a[20];   [a=rax]
	mov qword ptr [r15 + 72], rbx                # 28693 a19
	mov rbx, qword ptr [rax + 160]               # 28697 a+160
	# uint64_t a21 = a[21];   [a=rax]
	mov qword ptr [r15 + 80], r8                 # 28704 a12
	mov r8, qword ptr [rax + 168]                # 28708 a+168
	# uint64_t a22 = a[22];   [a=rax]
	mov qword ptr [r15 + 88], rsi                # 28715 a2
	mov rsi, qword ptr [rax + 176]               # 28719 a+176
	# uint64_t a23 = a[23];   [a=rax]
	mov qword ptr [r15 + 96], rsi                # 28726 a22
	mov rsi, qword ptr [rax + 184]               # 28730 a+184
	# uint64_t a24 = a[24];   [a=rax]
	mov rax, qword ptr [rax + 192]               # 28737 a+192
	# for (uint64_t r = 0; r < 12; r++) {
	mov qword ptr [r15 + 104], rdx               # 28744 a0
	mov qword ptr [r15 + 112], r9                # 28748 a5
	mov qword ptr [r15 + 120], r10               # 28752 a6
	mov qword ptr [r15 + 128], r11               # 28756 a7
	mov qword ptr [r15 + 136], r13               # 28763 a10
	mov qword ptr [r15 + 144], r14               # 28770 a11
	mov qword ptr [r15 + 152], r12               # 28777 a15
	mov qword ptr [r15 + 160], rdi               # 28784 a16
	mov qword ptr [r15 + 168], rbx               # 28791 a20
	mov qword ptr [r15 + 176], r8                # 28798 a21
	mov qword ptr [r15 + 184], rsi               # 28805 a23
	mov qword ptr [r15 + 192], rax               # 28812 a24
	mov r14, qword ptr [r15 + 24]                # 28819 a13
	{load} xor r13d, r13d                        # 28823
.L28826:
	#   uint64_t c0 = a0 ^ a5 ^ a10 ^ a15 ^ a20;
	mov rax, qword ptr [r15 + 104]               # 28826 a0
	mov rdx, qword ptr [r15 + 112]               # 28830 a5
	{load} xor rax, rdx                          # 28834
	mov rsi, qword ptr [r15 + 136]               # 28837 a10
	{load} xor rax, rsi                          # 28844
	mov rdi, qword ptr [r15 + 152]               # 28847 a15
	{load} xor rax, rdi                          # 28854
	mov r8, qword ptr [r15 + 168]                # 28857 a20
	{load} xor rax, r8                           # 28864
	#   uint64_t c1 = a1 ^ a6 ^ a11 ^ a16 ^ a21;   [a1=rcx]
	{load} mov r9, rcx                           # 28867
	mov r10, qword ptr [r15 + 120]               # 28870 a6
	{load} xor r9, r10                           # 28874
	mov r11, qword ptr [r15 + 144]               # 28877 a11
	{load} xor r9, r11                           # 28884
	mov rbx, qword ptr [r15 + 160]               # 28887 a16
	{load} xor r9, rbx                           # 28894
	mov r12, qword ptr [r15 + 176]               # 28897 a21
	{load} xor r9, r12                           # 28904
	#   uint64_t c2 = a2 ^ a7 ^ a12 ^ a17 ^ a22;
	mov r12, qword ptr [r15 + 88]                # 28907 a2
	xor r12, qword ptr [r15 + 128]               # 28911 a7
	xor r12, qword ptr [r15 + 80]                # 28918 a12
	xor r12, qword ptr [r15 + 56]                # 28922 a17
	xor r12, qword ptr [r15 + 96]                # 28926 a22
	#   uint64_t c3 = a3 ^ a8 ^ a13 ^ a18 ^ a23;   [a13=r14]
	mov rdi, qword ptr [r15 + 40]                # 28930 a3
	xor rdi, qword ptr [r15 + 48]                # 28934 a8
	{load} xor rdi, r14                          # 28938
	xor rdi, qword ptr [r15 + 64]                # 28941 a18
	xor rdi, qword ptr [r15 + 184]               # 28945 a23
	#   uint64_t c4 = a4 ^ a9 ^ a14 ^ a19 ^ a24;
	mov r11, qword ptr [r15]                     # 28952 a4
	xor r11, qword ptr [r15 + 16]                # 28955 a9
	xor r11, qword ptr [r15 + 32]                # 28959 a14
	xor r11, qword ptr [r15 + 72]                # 28963 a19
	xor r11, qword ptr [r15 + 192]               # 28967 a24
	#   uint64_t d0 = c4 ^ rotl64(c1, 1);   [c1=r9 c4=r11]
	{load} mov rdx, r9                           # 28974
	rol rdx, offset one                          # 28977
	{load} xor rdx, r11                          # 28981
	#   uint64_t d1 = c0 ^ rotl64(c2, 1);   [c2=r12 c0=rax]
	{load} mov r8, r12                           # 28984
	rol r8, offset one                           # 28987
	{load} xor r8, rax                           # 28991
	#   uint64_t d2 = c1 ^ rotl64(c3, 1);   [c3=rdi c1=r9]
	mov qword ptr [r15 + 24], r14                # 28994 a13
	{load} mov r14, rdi                          # 28998
	rol r14, offset one                          # 29001
	{load} xor r9, r14                           # 29005
	#   uint64_t d3 = c2 ^ rotl64(c4, 1);   [c4=r11 c2=r12]
	rol r11, offset one                          # 29008
	{load} xor r12, r11                          # 29012
	#   uint64_t d4 = c3 ^ rotl64(c0, 1);   [c0=rax c3=rdi]
	rol rax, offset one                          # 29015
	{load} xor rdi, rax                          # 29019
	#   uint64_t b0 = rotl64(a0 ^ d0, 0);   [d0=rdx]
	mov rax, qword ptr [r15 + 104]               # 29022 a0
	{load} xor rax, rdx                          # 29026
	#   uint64_t b1 = rotl64(a6 ^ d1, 44);   [a6=r10 d1=r8]
	{load} xor r10, r8                           # 29029
	rol r10, 44                                  # 29032
	#   uint64_t b2 = rotl64(a12 ^ d2, 43);   [d2=r9]
	mov r11, qword ptr [r15 + 80]                # 29036 a12
	{load} xor r11, r9                           # 29040
	rol r11, 43                                  # 29043
	#   uint64_t b3 = rotl64(a18 ^ d3, 21);   [d3=r12]
	mov r14, qword ptr [r15 + 64]                # 29047 a18
	{load} xor r14, r12                          # 29051
	rol r14, 21                                  # 29054
	#   uint64_t b4 = rotl64(a24 ^ d4, 14);   [d4=rdi]
	mov qword ptr [r15 + 200], rcx               # 29058 a1
	mov rcx, qword ptr [r15 + 192]               # 29065 a24
	{load} xor rcx, rdi                          # 29072
	rol rcx, 14                                  # 29075
	#   uint64_t e0 = b0 ^ (~b1 & b2) ^ p_keccak_rc[2 * r];   [b1=r10 b2=r11 b0=rax r=r13]
	{load} mov rbx, r10                          # 29079
	not rbx                                      # 29082
	{load} and rbx, r11                          # 29085
	{load} xor rbx, rax                          # 29088
	mov esi, 2                                   # 29091
	imul rsi, r13                                # 29096
	mov qword ptr [r15 + 208], r13               # 29100 r
	lea r13, [rip + m_keccak_rc]                 # 29107
	mov rsi, qword ptr [r13 + 8*rsi]             # 29114 keccak_rc
	{load} xor rbx, rsi                          # 29119
	#   uint64_t e1 = b1 ^ (~b2 & b3);   [b2=r11 b3=r14 b1=r10]
	{load} mov rsi, r11                          # 29122
	not rsi                                      # 29125
	{load} and rsi, r14                          # 29128
	{load} xor rsi, r10                          # 29131
	#   uint64_t e2 = b2 ^ (~b3 & b4);   [b3=r14 b4=rcx b2=r11]
	{load} mov r13, r14                          # 29134
	not r13                                      # 29137
	{load} and r13, rcx                          # 29140
	{load} xor r11, r13                          # 29143
	#   uint64_t e3 = b3 ^ (~b4 & b0);   [b4=rcx b0=rax b3=r14]
	{load} mov r13, rcx                          # 29146
	not r13                                      # 29149
	{load} and r13, rax                          # 29152
	{load} xor r14, r13                          # 29155
	#   uint64_t e4 = b4 ^ (~b0 & b1);   [b0=rax b1=r10 b4=rcx]
	not rax                                      # 29158
	{load} and rax, r10                          # 29161
	{load} xor rcx, rax                          # 29164
	#   uint64_t b5 = rotl64(a3 ^ d3, 28);   [d3=r12]
	mov rax, qword ptr [r15 + 40]                # 29167 a3
	{load} xor rax, r12                          # 29171
	rol rax, 28                                  # 29174
	#   uint64_t b6 = rotl64(a9 ^ d4, 20);   [d4=rdi]
	mov r10, qword ptr [r15 + 16]                # 29178 a9
	{load} xor r10, rdi                          # 29182
	rol r10, 20                                  # 29185
	#   uint64_t b7 = rotl64(a10 ^ d0, 3);   [d0=rdx]
	mov r13, qword ptr [r15 + 136]               # 29189 a10
	{load} xor r13, rdx                          # 29196
	rol r13, 3                                   # 29199
	#   uint64_t b8 = rotl64(a16 ^ d1, 45);   [d1=r8]
	mov qword ptr [r15 + 216], rcx               # 29203 e4
	mov rcx, qword ptr [r15 + 160]               # 29210 a16
	{load} xor rcx, r8                           # 29217
	rol rcx, 45                                  # 29220
	#   uint64_t b9 = rotl64(a22 ^ d2, 61);   [d2=r9]
	mov qword ptr [r15 + 224], r14               # 29224 e3
	mov r14, qword ptr [r15 + 96]                # 29231 a22
	{load} xor r14, r9                           # 29235
	rol r14, 61                                  # 29238
	#   uint64_t e5 = b5 ^ (~b6 & b7);   [b6=r10 b7=r13 b5=rax]
	mov qword ptr [r15 + 232], r11               # 29242 e2
	{load} mov r11, r10                          # 29249
	not r11                                      # 29252
	{load} and r11, r13                          # 29255
	{load} xor r11, rax                          # 29258
	#   uint64_t e6 = b6 ^ (~b7 & b8);   [b7=r13 b8=rcx b6=r10]
	mov qword ptr [r15 + 240], rsi               # 29261 e1
	{load} mov rsi, r13                          # 29268
	not rsi                                      # 29271
	{load} and rsi, rcx                          # 29274
	{load} xor rsi, r10                          # 29277
	#   uint64_t e7 = b7 ^ (~b8 & b9);   [b8=rcx b9=r14 b7=r13]
	mov qword ptr [r15 + 248], rsi               # 29280 e6
	{load} mov rsi, rcx                          # 29287
	not rsi                                      # 29290
	{load} and rsi, r14                          # 29293
	{load} xor r13, rsi                          # 29296
	#   uint64_t e8 = b8 ^ (~b9 & b5);   [b9=r14 b5=rax b8=rcx]
	{load} mov rsi, r14                          # 29299
	not rsi                                      # 29302
	{load} and rsi, rax                          # 29305
	{load} xor rcx, rsi                          # 29308
	#   uint64_t e9 = b9 ^ (~b5 & b6);   [b5=rax b6=r10 b9=r14]
	not rax                                      # 29311
	{load} and rax, r10                          # 29314
	{load} xor r14, rax                          # 29317
	#   uint64_t b10 = rotl64(a1 ^ d1, 1);   [d1=r8]
	mov rax, qword ptr [r15 + 200]               # 29320 a1
	{load} xor rax, r8                           # 29327
	rol rax, offset one                          # 29330
	#   uint64_t b11 = rotl64(a7 ^ d2, 6);   [d2=r9]
	mov rsi, qword ptr [r15 + 128]               # 29334 a7
	{load} xor rsi, r9                           # 29341
	rol rsi, 6                                   # 29344
	#   uint64_t b12 = rotl64(a13 ^ d3, 25);   [d3=r12]
	mov r10, qword ptr [r15 + 24]                # 29348 a13
	{load} xor r10, r12                          # 29352
	rol r10, 25                                  # 29355
	#   uint64_t b13 = rotl64(a19 ^ d4, 8);   [d4=rdi]
	mov qword ptr [r15 + 24], r14                # 29359 e9
	mov r14, qword ptr [r15 + 72]                # 29363 a19
	{load} xor r14, rdi                          # 29367
	rol r14, 8                                   # 29370
	#   uint64_t b14 = rotl64(a20 ^ d0, 18);   [d0=rdx]
	mov qword ptr [r15 + 200], rcx               # 29374 e8
	mov rcx, qword ptr [r15 + 168]               # 29381 a20
	{load} xor rcx, rdx                          # 29388
	rol rcx, 18                                  # 29391
	#   uint64_t e10 = b10 ^ (~b11 & b12);   [b11=rsi b12=r10 b10=rax]
	mov qword ptr [r15 + 256], r13               # 29395 e7
	{load} mov r13, rsi                          # 29402
	not r13                                      # 29405
	{load} and r13, r10                          # 29408
	{load} xor r13, rax                          # 29411
	#   uint64_t e11 = b11 ^ (~b12 & b13);   [b12=r10 b13=r14 b11=rsi]
	mov qword ptr [r15 + 264], r13               # 29414 e10
	{load} mov r13, r10                          # 29421
	not r13                                      # 29424
	{load} and r13, r14                          # 29427
	{load} xor r13, rsi                          # 29430
	#   uint64_t e12 = b12 ^ (~b13 & b14);   [b13=r14 b14=rcx b12=r10]
	mov qword ptr [r15 + 272], r13               # 29433 e11
	{load} mov r13, r14                          # 29440
	not r13                                      # 29443
	{load} and r13, rcx                          # 29446
	{load} xor r10, r13                          # 29449
	#   uint64_t e13 = b13 ^ (~b14 & b10);   [b14=rcx b10=rax b13=r14]
	{load} mov r13, rcx                          # 29452
	not r13                                      # 29455
	{load} and r13, rax                          # 29458
	{load} xor r14, r13                          # 29461
	#   uint64_t e14 = b14 ^ (~b10 & b11);   [b10=rax b11=rsi b14=rcx]
	not rax                                      # 29464
	{load} and rax, rsi                          # 29467
	{load} xor rcx, rax                          # 29470
	#   uint64_t b15 = rotl64(a4 ^ d4, 27);   [d4=rdi]
	mov rax, qword ptr [r15]                     # 29473 a4
	{load} xor rax, rdi                          # 29476
	rol rax, 27                                  # 29479
	#   uint64_t b16 = rotl64(a5 ^ d0, 36);   [d0=rdx]
	mov rsi, qword ptr [r15 + 112]               # 29483 a5
	{load} xor rsi, rdx                          # 29487
	rol rsi, 36                                  # 29490
	#   uint64_t b17 = rotl64(a11 ^ d1, 10);   [d1=r8]
	mov r13, qword ptr [r15 + 144]               # 29494 a11
	{load} xor r13, r8                           # 29501
	rol r13, 10                                  # 29504
	#   uint64_t b18 = rotl64(a17 ^ d2, 15);   [d2=r9]
	mov qword ptr [r15 + 280], rcx               # 29508 e14
	mov rcx, qword ptr [r15 + 56]                # 29515 a17
	{load} xor rcx, r9                           # 29519
	rol rcx, 15                                  # 29522
	#   uint64_t b19 = rotl64(a23 ^ d3, 56);   [d3=r12]
	mov qword ptr [r15 + 288], r14               # 29526 e13
	mov r14, qword ptr [r15 + 184]               # 29533 a23
	{load} xor r14, r12                          # 29540
	rol r14, 56                                  # 29543
	#   uint64_t e15 = b15 ^ (~b16 & b17);   [b16=rsi b17=r13 b15=rax]
	mov qword ptr [r15 + 296], r10               # 29547 e12
	{load} mov r10, rsi                          # 29554
	not r10                                      # 29557
	{load} and r10, r13                          # 29560
	{load} xor r10, rax                          # 29563
	#   uint64_t e16 = b16 ^ (~b17 & b18);   [b17=r13 b18=rcx b16=rsi]
	mov qword ptr [r15 + 304], r10               # 29566 e15
	{load} mov r10, r13                          # 29573
	not r10                                      # 29576
	{load} and r10, rcx                          # 29579
	{load} xor r10, rsi                          # 29582
	#   uint64_t e17 = b17 ^ (~b18 & b19);   [b18=rcx b19=r14 b17=r13]
	mov qword ptr [r15 + 312], r10               # 29585 e16
	{load} mov r10, rcx                          # 29592
	not r10                                      # 29595
	{load} and r10, r14                          # 29598
	{load} xor r13, r10                          # 29601
	#   uint64_t e18 = b18 ^ (~b19 & b15);   [b19=r14 b15=rax b18=rcx]
	{load} mov r10, r14                          # 29604
	not r10                                      # 29607
	{load} and r10, rax                          # 29610
	{load} xor rcx, r10                          # 29613
	#   uint64_t e19 = b19 ^ (~b15 & b16);   [b15=rax b16=rsi b19=r14]
	not rax                                      # 29616
	{load} and rax, rsi                          # 29619
	{load} xor r14, rax                          # 29622
	#   uint64_t b20 = rotl64(a2 ^ d2, 62);   [d2=r9]
	xor r9, qword ptr [r15 + 88]                 # 29625 a2
	rol r9, 62                                   # 29629
	#   uint64_t b21 = rotl64(a8 ^ d3, 55);   [d3=r12]
	xor r12, qword ptr [r15 + 48]                # 29633 a8
	rol r12, 55                                  # 29637
	#   uint64_t b22 = rotl64(a14 ^ d4, 39);   [d4=rdi]
	xor rdi, qword ptr [r15 + 32]                # 29641 a14
	rol rdi, 39                                  # 29645
	#   uint64_t b23 = rotl64(a15 ^ d0, 41);   [d0=rdx]
	xor rdx, qword ptr [r15 + 152]               # 29649 a15
	rol rdx, 41                                  # 29656
	#   uint64_t b24 = rotl64(a21 ^ d1, 2);   [d1=r8]
	xor r8, qword ptr [r15 + 176]                # 29660 a21
	rol r8, 2                                    # 29667
	#   uint64_t e20 = b20 ^ (~b21 & b22);   [b21=r12 b22=rdi b20=r9]
	{load} mov rax, r12                          # 29671
	not rax                                      # 29674
	{load} and rax, rdi                          # 29677
	{load} xor rax, r9                           # 29680
	#   uint64_t e21 = b21 ^ (~b22 & b23);   [b22=rdi b23=rdx b21=r12]
	{load} mov rsi, rdi                          # 29683
	not rsi                                      # 29686
	{load} and rsi, rdx                          # 29689
	{load} xor rsi, r12                          # 29692
	#   uint64_t e22 = b22 ^ (~b23 & b24);   [b23=rdx b24=r8 b22=rdi]
	{load} mov r10, rdx                          # 29695
	not r10                                      # 29698
	{load} and r10, r8                           # 29701
	{load} xor rdi, r10                          # 29704
	#   uint64_t e23 = b23 ^ (~b24 & b20);   [b24=r8 b20=r9 b23=rdx]
	{load} mov r10, r8                           # 29707
	not r10                                      # 29710
	{load} and r10, r9                           # 29713
	{load} xor rdx, r10                          # 29716
	#   uint64_t e24 = b24 ^ (~b20 & b21);   [b20=r9 b21=r12 b24=r8]
	not r9                                       # 29719
	{load} and r9, r12                           # 29722
	{load} xor r8, r9                            # 29725
	#   uint64_t cx0 = e0 ^ e5 ^ e10 ^ e15 ^ e20;   [e0=rbx e5=r11 e20=rax]
	{load} mov r9, rbx                           # 29728
	{load} xor r9, r11                           # 29731
	xor r9, qword ptr [r15 + 264]                # 29734 e10
	xor r9, qword ptr [r15 + 304]                # 29741 e15
	{load} xor r9, rax                           # 29748
	#   uint64_t cx1 = e1 ^ e6 ^ e11 ^ e16 ^ e21;   [e21=rsi]
	mov r10, qword ptr [r15 + 240]               # 29751 e1
	xor r10, qword ptr [r15 + 248]               # 29758 e6
	xor r10, qword ptr [r15 + 272]               # 29765 e11
	xor r10, qword ptr [r15 + 312]               # 29772 e16
	{load} xor r10, rsi                          # 29779
	#   uint64_t cx2 = e2 ^ e7 ^ e12 ^ e17 ^ e22;   [e17=r13 e22=rdi]
	mov r12, qword ptr [r15 + 232]               # 29782 e2
	xor r12, qword ptr [r15 + 256]               # 29789 e7
	xor r12, qword ptr [r15 + 296]               # 29796 e12
	{load} xor r12, r13                          # 29803
	{load} xor r12, rdi                          # 29806
	#   uint64_t cx3 = e3 ^ e8 ^ e13 ^ e18 ^ e23;   [e18=rcx e23=rdx]
	mov qword ptr [r15 + 320], rsi               # 29809 e21
	mov rsi, qword ptr [r15 + 224]               # 29816 e3
	xor rsi, qword ptr [r15 + 200]               # 29823 e8
	xor rsi, qword ptr [r15 + 288]               # 29830 e13
	{load} xor rsi, rcx                          # 29837
	{load} xor rsi, rdx                          # 29840
	#   uint64_t cx4 = e4 ^ e9 ^ e14 ^ e19 ^ e24;   [e19=r14 e24=r8]
	mov qword ptr [r15 + 328], rdx               # 29843 e23
	mov rdx, qword ptr [r15 + 216]               # 29850 e4
	xor rdx, qword ptr [r15 + 24]                # 29857 e9
	xor rdx, qword ptr [r15 + 280]               # 29861 e14
	{load} xor rdx, r14                          # 29868
	{load} xor rdx, r8                           # 29871
	#   uint64_t dx0 = cx4 ^ rotl64(cx1, 1);   [cx1=r10 cx4=rdx]
	mov qword ptr [r15 + 336], r13               # 29874 e17
	{load} mov r13, r10                          # 29881
	rol r13, offset one                          # 29884
	{load} xor r13, rdx                          # 29888
	#   uint64_t dx1 = cx0 ^ rotl64(cx2, 1);   [cx2=r12 cx0=r9]
	mov qword ptr [r15 + 344], r11               # 29891 e5
	{load} mov r11, r12                          # 29898
	rol r11, offset one                          # 29901
	{load} xor r11, r9                           # 29905
	#   uint64_t dx2 = cx1 ^ rotl64(cx3, 1);   [cx3=rsi cx1=r10]
	mov qword ptr [r15 + 352], rax               # 29908 e20
	{load} mov rax, rsi                          # 29915
	rol rax, offset one                          # 29918
	{load} xor r10, rax                          # 29922
	#   uint64_t dx3 = cx2 ^ rotl64(cx4, 1);   [cx4=rdx cx2=r12]
	rol rdx, offset one                          # 29925
	{load} xor r12, rdx                          # 29929
	#   uint64_t dx4 = cx3 ^ rotl64(cx0, 1);   [cx0=r9 cx3=rsi]
	rol r9, offset one                           # 29932
	{load} xor rsi, r9                           # 29936
	#   uint64_t bx0 = rotl64(e0 ^ dx0, 0);   [e0=rbx dx0=r13]
	{load} xor rbx, r13                          # 29939
	#   uint64_t bx1 = rotl64(e6 ^ dx1, 44);   [dx1=r11]
	mov rax, qword ptr [r15 + 248]               # 29942 e6
	{load} xor rax, r11                          # 29949
	rol rax, 44                                  # 29952
	#   uint64_t bx2 = rotl64(e12 ^ dx2, 43);   [dx2=r10]
	mov rdx, qword ptr [r15 + 296]               # 29956 e12
	{load} xor rdx, r10                          # 29963
	rol rdx, 43                                  # 29966
	#   uint64_t bx3 = rotl64(e18 ^ dx3, 21);   [e18=rcx dx3=r12]
	{load} xor rcx, r12                          # 29970
	rol rcx, 21                                  # 29973
	#   uint64_t bx4 = rotl64(e24 ^ dx4, 14);   [e24=r8 dx4=rsi]
	{load} xor r8, rsi                           # 29977
	rol r8, 14                                   # 29980
	#   a0 = bx0 ^ (~bx1 & bx2) ^ p_keccak_rc[2 * r + 1];   [bx1=rax bx2=rdx bx0=rbx]
	{load} mov r9, rax                           # 29984
	not r9                                       # 29987
	{load} and r9, rdx                           # 29990
	{load} xor r9, rbx                           # 29993
	mov qword ptr [r15 + 248], r14               # 29996 e19
	mov r14d, 2                                  # 30003
	mov qword ptr [r15 + 296], rdi               # 30009 e22
	movq xmm15, qword ptr [r15 + 208]            # 30016 r
	movq rdi, xmm15                              # 30025
	imul r14, rdi                                # 30030
	lea rdi, [rip + m_keccak_rc]                 # 30034
	mov r14, qword ptr [rdi + 8*r14 + 8]         # 30041 keccak_rc+8
	{load} xor r9, r14                           # 30046
	#   a1 = bx1 ^ (~bx2 & bx3);   [bx2=rdx bx3=rcx bx1=rax]
	{load} mov r14, rdx                          # 30049
	not r14                                      # 30052
	{load} and r14, rcx                          # 30055
	{load} xor r14, rax                          # 30058
	#   a2 = bx2 ^ (~bx3 & bx4);   [bx3=rcx bx4=r8 bx2=rdx]
	{load} mov rdi, rcx                          # 30061
	not rdi                                      # 30064
	{load} and rdi, r8                           # 30067
	{load} xor rdx, rdi                          # 30070
	#   a3 = bx3 ^ (~bx4 & bx0);   [bx4=r8 bx0=rbx bx3=rcx]
	{load} mov rdi, r8                           # 30073
	not rdi                                      # 30076
	{load} and rdi, rbx                          # 30079
	{load} xor rcx, rdi                          # 30082
	#   a4 = bx4 ^ (~bx0 & bx1);   [bx0=rbx bx1=rax bx4=r8]
	not rbx                                      # 30085
	{load} and rbx, rax                          # 30088
	{load} xor r8, rbx                           # 30091
	#   uint64_t bx5 = rotl64(e3 ^ dx3, 28);   [dx3=r12]
	mov rax, qword ptr [r15 + 224]               # 30094 e3
	{load} xor rax, r12                          # 30101
	rol rax, 28                                  # 30104
	#   uint64_t bx6 = rotl64(e9 ^ dx4, 20);   [dx4=rsi]
	mov rdi, qword ptr [r15 + 24]                # 30108 e9
	{load} xor rdi, rsi                          # 30112
	rol rdi, 20                                  # 30115
	#   uint64_t bx7 = rotl64(e10 ^ dx0, 3);   [dx0=r13]
	mov rbx, qword ptr [r15 + 264]               # 30119 e10
	{load} xor rbx, r13                          # 30126
	rol rbx, 3                                   # 30129
	#   uint64_t bx8 = rotl64(e16 ^ dx1, 45);   [dx1=r11]
	mov qword ptr [r15], r8                      # 30133 a4
	mov r8, qword ptr [r15 + 312]                # 30136 e16
	{load} xor r8, r11                           # 30143
	rol r8, 45                                   # 30146
	#   uint64_t bx9 = rotl64(e22 ^ dx2, 61);   [dx2=r10]
	mov qword ptr [r15 + 40], rcx                # 30150 a3
	mov rcx, qword ptr [r15 + 296]               # 30154 e22
	{load} xor rcx, r10                          # 30161
	rol rcx, 61                                  # 30164
	#   a5 = bx5 ^ (~bx6 & bx7);   [bx6=rdi bx7=rbx bx5=rax]
	mov qword ptr [r15 + 88], rdx                # 30168 a2
	{load} mov rdx, rdi                          # 30172
	not rdx                                      # 30175
	{load} and rdx, rbx                          # 30178
	{load} xor rdx, rax                          # 30181
	#   a6 = bx6 ^ (~bx7 & bx8);   [bx7=rbx bx8=r8 bx6=rdi]
	mov qword ptr [r15 + 24], r14                # 30184 a1
	{load} mov r14, rbx                          # 30188
	not r14                                      # 30191
	{load} and r14, r8                           # 30194
	{load} xor r14, rdi                          # 30197
	#   a7 = bx7 ^ (~bx8 & bx9);   [bx8=r8 bx9=rcx bx7=rbx]
	mov qword ptr [r15 + 120], r14               # 30200 a6
	{load} mov r14, r8                           # 30204
	not r14                                      # 30207
	{load} and r14, rcx                          # 30210
	{load} xor rbx, r14                          # 30213
	#   a8 = bx8 ^ (~bx9 & bx5);   [bx9=rcx bx5=rax bx8=r8]
	{load} mov r14, rcx                          # 30216
	not r14                                      # 30219
	{load} and r14, rax                          # 30222
	{load} xor r8, r14                           # 30225
	#   a9 = bx9 ^ (~bx5 & bx6);   [bx5=rax bx6=rdi bx9=rcx]
	not rax                                      # 30228
	{load} and rax, rdi                          # 30231
	{load} xor rcx, rax                          # 30234
	#   uint64_t bx10 = rotl64(e1 ^ dx1, 1);   [dx1=r11]
	mov rax, qword ptr [r15 + 240]               # 30237 e1
	{load} xor rax, r11                          # 30244
	rol rax, offset one                          # 30247
	#   uint64_t bx11 = rotl64(e7 ^ dx2, 6);   [dx2=r10]
	mov rdi, qword ptr [r15 + 256]               # 30251 e7
	{load} xor rdi, r10                          # 30258
	rol rdi, 6                                   # 30261
	#   uint64_t bx12 = rotl64(e13 ^ dx3, 25);   [dx3=r12]
	mov r14, qword ptr [r15 + 288]               # 30265 e13
	{load} xor r14, r12                          # 30272
	rol r14, 25                                  # 30275
	#   uint64_t bx13 = rotl64(e19 ^ dx4, 8);   [dx4=rsi]
	mov qword ptr [r15 + 16], rcx                # 30279 a9
	mov rcx, qword ptr [r15 + 248]               # 30283 e19
	{load} xor rcx, rsi                          # 30290
	rol rcx, 8                                   # 30293
	#   uint64_t bx14 = rotl64(e20 ^ dx0, 18);   [dx0=r13]
	mov qword ptr [r15 + 48], r8                 # 30297 a8
	mov r8, qword ptr [r15 + 352]                # 30301 e20
	{load} xor r8, r13                           # 30308
	rol r8, 18                                   # 30311
	#   a10 = bx10 ^ (~bx11 & bx12);   [bx11=rdi bx12=r14 bx10=rax]
	mov qword ptr [r15 + 128], rbx               # 30315 a7
	{load} mov rbx, rdi                          # 30322
	not rbx                                      # 30325
	{load} and rbx, r14                          # 30328
	{load} xor rbx, rax                          # 30331
	#   a11 = bx11 ^ (~bx12 & bx13);   [bx12=r14 bx13=rcx bx11=rdi]
	mov qword ptr [r15 + 136], rbx               # 30334 a10
	{load} mov rbx, r14                          # 30341
	not rbx                                      # 30344
	{load} and rbx, rcx                          # 30347
	{load} xor rbx, rdi                          # 30350
	#   a12 = bx12 ^ (~bx13 & bx14);   [bx13=rcx bx14=r8 bx12=r14]
	mov qword ptr [r15 + 144], rbx               # 30353 a11
	{load} mov rbx, rcx                          # 30360
	not rbx                                      # 30363
	{load} and rbx, r8                           # 30366
	{load} xor r14, rbx                          # 30369
	#   a13 = bx13 ^ (~bx14 & bx10);   [bx14=r8 bx10=rax bx13=rcx]
	{load} mov rbx, r8                           # 30372
	not rbx                                      # 30375
	{load} and rbx, rax                          # 30378
	{load} xor rcx, rbx                          # 30381
	#   a14 = bx14 ^ (~bx10 & bx11);   [bx10=rax bx11=rdi bx14=r8]
	not rax                                      # 30384
	{load} and rax, rdi                          # 30387
	{load} xor r8, rax                           # 30390
	#   uint64_t bx15 = rotl64(e4 ^ dx4, 27);   [dx4=rsi]
	mov rax, qword ptr [r15 + 216]               # 30393 e4
	{load} xor rax, rsi                          # 30400
	rol rax, 27                                  # 30403
	#   uint64_t bx16 = rotl64(e5 ^ dx0, 36);   [dx0=r13]
	mov rdi, qword ptr [r15 + 344]               # 30407 e5
	{load} xor rdi, r13                          # 30414
	rol rdi, 36                                  # 30417
	#   uint64_t bx17 = rotl64(e11 ^ dx1, 10);   [dx1=r11]
	mov rbx, qword ptr [r15 + 272]               # 30421 e11
	{load} xor rbx, r11                          # 30428
	rol rbx, 10                                  # 30431
	#   uint64_t bx18 = rotl64(e17 ^ dx2, 15);   [dx2=r10]
	mov qword ptr [r15 + 32], r8                 # 30435 a14
	mov r8, qword ptr [r15 + 336]                # 30439 e17
	{load} xor r8, r10                           # 30446
	rol r8, 15                                   # 30449
	#   uint64_t bx19 = rotl64(e23 ^ dx3, 56);   [dx3=r12]
	mov qword ptr [r15 + 216], rcx               # 30453 a13
	mov rcx, qword ptr [r15 + 328]               # 30460 e23
	{load} xor rcx, r12                          # 30467
	rol rcx, 56                                  # 30470
	#   a15 = bx15 ^ (~bx16 & bx17);   [bx16=rdi bx17=rbx bx15=rax]
	mov qword ptr [r15 + 80], r14                # 30474 a12
	{load} mov r14, rdi                          # 30478
	not r14                                      # 30481
	{load} and r14, rbx                          # 30484
	{load} xor r14, rax                          # 30487
	#   a16 = bx16 ^ (~bx17 & bx18);   [bx17=rbx bx18=r8 bx16=rdi]
	mov qword ptr [r15 + 152], r14               # 30490 a15
	{load} mov r14, rbx                          # 30497
	not r14                                      # 30500
	{load} and r14, r8                           # 30503
	{load} xor r14, rdi                          # 30506
	#   a17 = bx17 ^ (~bx18 & bx19);   [bx18=r8 bx19=rcx bx17=rbx]
	mov qword ptr [r15 + 160], r14               # 30509 a16
	{load} mov r14, r8                           # 30516
	not r14                                      # 30519
	{load} and r14, rcx                          # 30522
	{load} xor rbx, r14                          # 30525
	#   a18 = bx18 ^ (~bx19 & bx15);   [bx19=rcx bx15=rax bx18=r8]
	{load} mov r14, rcx                          # 30528
	not r14                                      # 30531
	{load} and r14, rax                          # 30534
	{load} xor r8, r14                           # 30537
	#   a19 = bx19 ^ (~bx15 & bx16);   [bx15=rax bx16=rdi bx19=rcx]
	not rax                                      # 30540
	{load} and rax, rdi                          # 30543
	{load} xor rcx, rax                          # 30546
	#   uint64_t bx20 = rotl64(e2 ^ dx2, 62);   [dx2=r10]
	xor r10, qword ptr [r15 + 232]               # 30549 e2
	rol r10, 62                                  # 30556
	#   uint64_t bx21 = rotl64(e8 ^ dx3, 55);   [dx3=r12]
	xor r12, qword ptr [r15 + 200]               # 30560 e8
	rol r12, 55                                  # 30567
	#   uint64_t bx22 = rotl64(e14 ^ dx4, 39);   [dx4=rsi]
	xor rsi, qword ptr [r15 + 280]               # 30571 e14
	rol rsi, 39                                  # 30578
	#   uint64_t bx23 = rotl64(e15 ^ dx0, 41);   [dx0=r13]
	xor r13, qword ptr [r15 + 304]               # 30582 e15
	rol r13, 41                                  # 30589
	#   uint64_t bx24 = rotl64(e21 ^ dx1, 2);   [dx1=r11]
	xor r11, qword ptr [r15 + 320]               # 30593 e21
	rol r11, 2                                   # 30600
	#   a20 = bx20 ^ (~bx21 & bx22);   [bx21=r12 bx22=rsi bx20=r10]
	{load} mov rax, r12                          # 30604
	not rax                                      # 30607
	{load} and rax, rsi                          # 30610
	{load} xor rax, r10                          # 30613
	#   a21 = bx21 ^ (~bx22 & bx23);   [bx22=rsi bx23=r13 bx21=r12]
	{load} mov rdi, rsi                          # 30616
	not rdi                                      # 30619
	{load} and rdi, r13                          # 30622
	{load} xor rdi, r12                          # 30625
	#   a22 = bx22 ^ (~bx23 & bx24);   [bx23=r13 bx24=r11 bx22=rsi]
	{load} mov r14, r13                          # 30628
	not r14                                      # 30631
	{load} and r14, r11                          # 30634
	{load} xor rsi, r14                          # 30637
	#   a23 = bx23 ^ (~bx24 & bx20);   [bx24=r11 bx20=r10 bx23=r13]
	{load} mov r14, r11                          # 30640
	not r14                                      # 30643
	{load} and r14, r10                          # 30646
	{load} xor r13, r14                          # 30649
	#   a24 = bx24 ^ (~bx20 & bx21);   [bx20=r10 bx21=r12 bx24=r11]
	not r10                                      # 30652
	{load} and r10, r12                          # 30655
	{load} xor r11, r10                          # 30658
	# }   [r=xmm15]
	movq xmm15, qword ptr [r15 + 208]            # 30661 r
	movq r10, xmm15                              # 30670
	add r10, 1                                   # 30675
	mov qword ptr [r15 + 104], r9                # 30679 a0
	mov qword ptr [r15 + 112], rdx               # 30683 a5
	mov qword ptr [r15 + 56], rbx                # 30687 a17
	mov qword ptr [r15 + 64], r8                 # 30691 a18
	mov qword ptr [r15 + 72], rcx                # 30695 a19
	mov qword ptr [r15 + 168], rax               # 30699 a20
	mov qword ptr [r15 + 176], rdi               # 30706 a21
	mov qword ptr [r15 + 96], rsi                # 30713 a22
	mov qword ptr [r15 + 184], r13               # 30717 a23
	mov qword ptr [r15 + 192], r11               # 30724 a24
	mov rcx, qword ptr [r15 + 24]                # 30731 a1
	mov r14, qword ptr [r15 + 216]               # 30735 a13
	{load} mov r13, r10                          # 30742
	cmp r10, 12                                  # 30745
	jb .L28826                                   # 30749
	# a[0] = a0;   [a0=r9]
	movq xmm15, qword ptr [r15 + 8]              # 30755 a
	movq r10, xmm15                              # 30761
	mov qword ptr [r10], r9                      # 30766 a
	# a[1] = a1;   [a=r10 a1=rcx]
	mov qword ptr [r10 + 8], rcx                 # 30769 a+8
	# a[2] = a2;   [a=r10]
	mov rcx, qword ptr [r15 + 88]                # 30773 a2
	mov qword ptr [r10 + 16], rcx                # 30777 a+16
	# a[3] = a3;   [a=r10]
	mov rcx, qword ptr [r15 + 40]                # 30781 a3
	mov qword ptr [r10 + 24], rcx                # 30785 a+24
	# a[4] = a4;   [a=r10]
	mov rcx, qword ptr [r15]                     # 30789 a4
	mov qword ptr [r10 + 32], rcx                # 30792 a+32
	# a[5] = a5;   [a=r10 a5=rdx]
	mov qword ptr [r10 + 40], rdx                # 30796 a+40
	# a[6] = a6;   [a=r10]
	mov rdx, qword ptr [r15 + 120]               # 30800 a6
	mov qword ptr [r10 + 48], rdx                # 30804 a+48
	# a[7] = a7;   [a=r10]
	mov rdx, qword ptr [r15 + 128]               # 30808 a7
	mov qword ptr [r10 + 56], rdx                # 30815 a+56
	# a[8] = a8;   [a=r10]
	mov rdx, qword ptr [r15 + 48]                # 30819 a8
	mov qword ptr [r10 + 64], rdx                # 30823 a+64
	# a[9] = a9;   [a=r10]
	mov rdx, qword ptr [r15 + 16]                # 30827 a9
	mov qword ptr [r10 + 72], rdx                # 30831 a+72
	# a[10] = a10;   [a=r10]
	mov rdx, qword ptr [r15 + 136]               # 30835 a10
	mov qword ptr [r10 + 80], rdx                # 30842 a+80
	# a[11] = a11;   [a=r10]
	mov rdx, qword ptr [r15 + 144]               # 30846 a11
	mov qword ptr [r10 + 88], rdx                # 30853 a+88
	# a[12] = a12;   [a=r10]
	mov rdx, qword ptr [r15 + 80]                # 30857 a12
	mov qword ptr [r10 + 96], rdx                # 30861 a+96
	# a[13] = a13;   [a=r10 a13=r14]
	mov qword ptr [r10 + 104], r14               # 30865 a+104
	# a[14] = a14;   [a=r10]
	mov rdx, qword ptr [r15 + 32]                # 30869 a14
	mov qword ptr [r10 + 112], rdx               # 30873 a+112
	# a[15] = a15;   [a=r10]
	mov rdx, qword ptr [r15 + 152]               # 30877 a15
	mov qword ptr [r10 + 120], rdx               # 30884 a+120
	# a[16] = a16;   [a=r10]
	mov rdx, qword ptr [r15 + 160]               # 30888 a16
	mov qword ptr [r10 + 128], rdx               # 30895 a+128
	# a[17] = a17;   [a=r10 a17=rbx]
	mov qword ptr [r10 + 136], rbx               # 30902 a+136
	# a[18] = a18;   [a=r10 a18=r8]
	mov qword ptr [r10 + 144], r8                # 30909 a+144
	# a[19] = a19;   [a=r10]
	mov rdx, qword ptr [r15 + 72]                # 30916 a19
	mov qword ptr [r10 + 152], rdx               # 30920 a+152
	# a[20] = a20;   [a=r10 a20=rax]
	mov qword ptr [r10 + 160], rax               # 30927 a+160
	# a[21] = a21;   [a=r10 a21=rdi]
	mov qword ptr [r10 + 168], rdi               # 30934 a+168
	# a[22] = a22;   [a=r10 a22=rsi]
	mov qword ptr [r10 + 176], rsi               # 30941 a+176
	# a[23] = a23;   [a=r10]
	mov rax, qword ptr [r15 + 184]               # 30948 a23
	mov qword ptr [r10 + 184], rax               # 30955 a+184
	# a[24] = a24;   [a=r10 a24=r11]
	mov qword ptr [r10 + 192], r11               # 30962 a+192
	{load} xor eax, eax                          # 30969
	ret                                          # 30971
	.fill 20, 1, 204

	.globl mldsa_keygen
mldsa_keygen:
	endbr64                                      # 30992
	push r15                                     # 30996
	push rbx                                     # 30998
	push r12                                     # 30999
	push r13                                     # 31001
	push r14                                     # 31003
	push rsi                                     # 31005
	{load} mov r15, rsi                          # 31006
	mov qword ptr [r15], rdi                     # 31009
	mov qword ptr [r15 + 8], rdx                 # 31012
	mov qword ptr [r15 + 16], rcx                # 31016
	mov qword ptr [r15 + 24], r8                 # 31020
	mov qword ptr [r15 + 32], r9                 # 31024
	mov rax, qword ptr [rsp + 56]                # 31028
	mov qword ptr [r15 + 40], rax                # 31033
	mov rax, qword ptr [rsp + 64]                # 31037
	mov qword ptr [r15 + 48], rax                # 31042
	mov rax, qword ptr [rsp + 72]                # 31046
	mov qword ptr [r15 + 56], rax                # 31051
	call m_keygen                                # 31055
	pop rsi                                      # 31060
	lea rdi, [rsi + 106496]                      # 31061
	lea rdi, [rdi + 464]                         # 31068
	pxor xmm0, xmm0                              # 31075
	{load} cmp rsi, rdi                          # 31079
	jae .L31097                                  # 31082
.L31084:
	movdqu xmmword ptr [rsi], xmm0               # 31084
	lea rsi, [rsi + 16]                          # 31088
	{load} cmp rsi, rdi                          # 31092
	jb .L31084                                   # 31095
.L31097:
	pop r14                                      # 31097
	pop r13                                      # 31099
	pop r12                                      # 31101
	pop rbx                                      # 31103
	pop r15                                      # 31104
	{load} xor eax, eax                          # 31106
	{load} xor ecx, ecx                          # 31108
	{load} xor edx, edx                          # 31110
	{load} xor esi, esi                          # 31112
	{load} xor edi, edi                          # 31114
	{load} xor r8d, r8d                          # 31116
	{load} xor r9d, r9d                          # 31119
	{load} xor r10d, r10d                        # 31122
	{load} xor r11d, r11d                        # 31125
	pxor xmm0, xmm0                              # 31128
	pxor xmm1, xmm1                              # 31132
	pxor xmm2, xmm2                              # 31136
	pxor xmm3, xmm3                              # 31140
	pxor xmm4, xmm4                              # 31144
	pxor xmm5, xmm5                              # 31148
	pxor xmm6, xmm6                              # 31152
	pxor xmm7, xmm7                              # 31156
	pxor xmm8, xmm8                              # 31160
	pxor xmm9, xmm9                              # 31165
	pxor xmm10, xmm10                            # 31170
	pxor xmm11, xmm11                            # 31175
	pxor xmm12, xmm12                            # 31180
	pxor xmm13, xmm13                            # 31185
	pxor xmm14, xmm14                            # 31190
	pxor xmm15, xmm15                            # 31195
	mov edi, 2094                                # 31200
.L31205:
	push rax                                     # 31205
	lea rdi, [rdi - 1]                           # 31206
	cmp rdi, 0                                   # 31210
	jne .L31205                                  # 31214
	lea rsp, [rsp + 16384]                       # 31216
	lea rsp, [rsp + 368]                         # 31224
	cmp rax, 0                                   # 31232
	ret                                          # 31236
	.fill 27, 1, 204

	.globl mldsa_sign
mldsa_sign:
	endbr64                                      # 31264
	push r15                                     # 31268
	push rbx                                     # 31270
	push r12                                     # 31271
	push r13                                     # 31273
	push r14                                     # 31275
	push rsi                                     # 31277
	{load} mov r15, rsi                          # 31278
	mov qword ptr [r15], rdi                     # 31281
	mov qword ptr [r15 + 8], rdx                 # 31284
	mov qword ptr [r15 + 16], rcx                # 31288
	mov qword ptr [r15 + 24], r8                 # 31292
	mov qword ptr [r15 + 32], r9                 # 31296
	mov rax, qword ptr [rsp + 56]                # 31300
	mov qword ptr [r15 + 40], rax                # 31305
	mov rax, qword ptr [rsp + 64]                # 31309
	mov qword ptr [r15 + 48], rax                # 31314
	mov rax, qword ptr [rsp + 72]                # 31318
	mov qword ptr [r15 + 56], rax                # 31323
	call m_sign                                  # 31327
	pop rsi                                      # 31332
	lea rdi, [rsi + 118784]                      # 31333
	lea rdi, [rdi + 3488]                        # 31340
	pxor xmm0, xmm0                              # 31347
	{load} cmp rsi, rdi                          # 31351
	jae .L31369                                  # 31354
.L31356:
	movdqu xmmword ptr [rsi], xmm0               # 31356
	lea rsi, [rsi + 16]                          # 31360
	{load} cmp rsi, rdi                          # 31364
	jb .L31356                                   # 31367
.L31369:
	pop r14                                      # 31369
	pop r13                                      # 31371
	pop r12                                      # 31373
	pop rbx                                      # 31375
	pop r15                                      # 31376
	{load} xor eax, eax                          # 31378
	{load} xor ecx, ecx                          # 31380
	{load} xor edx, edx                          # 31382
	{load} xor esi, esi                          # 31384
	{load} xor edi, edi                          # 31386
	{load} xor r8d, r8d                          # 31388
	{load} xor r9d, r9d                          # 31391
	{load} xor r10d, r10d                        # 31394
	{load} xor r11d, r11d                        # 31397
	pxor xmm0, xmm0                              # 31400
	pxor xmm1, xmm1                              # 31404
	pxor xmm2, xmm2                              # 31408
	pxor xmm3, xmm3                              # 31412
	pxor xmm4, xmm4                              # 31416
	pxor xmm5, xmm5                              # 31420
	pxor xmm6, xmm6                              # 31424
	pxor xmm7, xmm7                              # 31428
	pxor xmm8, xmm8                              # 31432
	pxor xmm9, xmm9                              # 31437
	pxor xmm10, xmm10                            # 31442
	pxor xmm11, xmm11                            # 31447
	pxor xmm12, xmm12                            # 31452
	pxor xmm13, xmm13                            # 31457
	pxor xmm14, xmm14                            # 31462
	pxor xmm15, xmm15                            # 31467
	mov edi, 2094                                # 31472
.L31477:
	push rax                                     # 31477
	lea rdi, [rdi - 1]                           # 31478
	cmp rdi, 0                                   # 31482
	jne .L31477                                  # 31486
	lea rsp, [rsp + 16384]                       # 31488
	lea rsp, [rsp + 368]                         # 31496
	cmp rax, 0                                   # 31504
	ret                                          # 31508
	.fill 27, 1, 204

	.globl mldsa_sign_mu
mldsa_sign_mu:
	endbr64                                      # 31536
	push r15                                     # 31540
	push rbx                                     # 31542
	push r12                                     # 31543
	push r13                                     # 31545
	push r14                                     # 31547
	push rsi                                     # 31549
	{load} mov r15, rsi                          # 31550
	mov qword ptr [r15], rdi                     # 31553
	mov qword ptr [r15 + 8], rdx                 # 31556
	mov qword ptr [r15 + 16], rcx                # 31560
	mov qword ptr [r15 + 24], r8                 # 31564
	mov qword ptr [r15 + 32], r9                 # 31568
	mov rax, qword ptr [rsp + 56]                # 31572
	mov qword ptr [r15 + 40], rax                # 31577
	mov rax, qword ptr [rsp + 64]                # 31581
	mov qword ptr [r15 + 48], rax                # 31586
	mov rax, qword ptr [rsp + 72]                # 31590
	mov qword ptr [r15 + 56], rax                # 31595
	call m_sign_mu                               # 31599
	pop rsi                                      # 31604
	lea rdi, [rsi + 118784]                      # 31605
	lea rdi, [rdi + 3488]                        # 31612
	pxor xmm0, xmm0                              # 31619
	{load} cmp rsi, rdi                          # 31623
	jae .L31641                                  # 31626
.L31628:
	movdqu xmmword ptr [rsi], xmm0               # 31628
	lea rsi, [rsi + 16]                          # 31632
	{load} cmp rsi, rdi                          # 31636
	jb .L31628                                   # 31639
.L31641:
	pop r14                                      # 31641
	pop r13                                      # 31643
	pop r12                                      # 31645
	pop rbx                                      # 31647
	pop r15                                      # 31648
	{load} xor eax, eax                          # 31650
	{load} xor ecx, ecx                          # 31652
	{load} xor edx, edx                          # 31654
	{load} xor esi, esi                          # 31656
	{load} xor edi, edi                          # 31658
	{load} xor r8d, r8d                          # 31660
	{load} xor r9d, r9d                          # 31663
	{load} xor r10d, r10d                        # 31666
	{load} xor r11d, r11d                        # 31669
	pxor xmm0, xmm0                              # 31672
	pxor xmm1, xmm1                              # 31676
	pxor xmm2, xmm2                              # 31680
	pxor xmm3, xmm3                              # 31684
	pxor xmm4, xmm4                              # 31688
	pxor xmm5, xmm5                              # 31692
	pxor xmm6, xmm6                              # 31696
	pxor xmm7, xmm7                              # 31700
	pxor xmm8, xmm8                              # 31704
	pxor xmm9, xmm9                              # 31709
	pxor xmm10, xmm10                            # 31714
	pxor xmm11, xmm11                            # 31719
	pxor xmm12, xmm12                            # 31724
	pxor xmm13, xmm13                            # 31729
	pxor xmm14, xmm14                            # 31734
	pxor xmm15, xmm15                            # 31739
	mov edi, 2094                                # 31744
.L31749:
	push rax                                     # 31749
	lea rdi, [rdi - 1]                           # 31750
	cmp rdi, 0                                   # 31754
	jne .L31749                                  # 31758
	lea rsp, [rsp + 16384]                       # 31760
	lea rsp, [rsp + 368]                         # 31768
	cmp rax, 0                                   # 31776
	ret                                          # 31780
	.fill 27, 1, 204

	.globl mldsa_quick
mldsa_quick:
	endbr64                                      # 31808
	push r15                                     # 31812
	push rbx                                     # 31814
	push r12                                     # 31815
	push r13                                     # 31817
	push r14                                     # 31819
	push rsi                                     # 31821
	{load} mov r15, rsi                          # 31822
	mov qword ptr [r15], rdi                     # 31825
	mov qword ptr [r15 + 8], rdx                 # 31828
	mov qword ptr [r15 + 16], rcx                # 31832
	mov qword ptr [r15 + 24], r8                 # 31836
	mov qword ptr [r15 + 32], r9                 # 31840
	mov rax, qword ptr [rsp + 56]                # 31844
	mov qword ptr [r15 + 40], rax                # 31849
	mov rax, qword ptr [rsp + 64]                # 31853
	mov qword ptr [r15 + 48], rax                # 31858
	mov rax, qword ptr [rsp + 72]                # 31862
	mov qword ptr [r15 + 56], rax                # 31867
	call m_quick                                 # 31871
	pop rsi                                      # 31876
	lea rdi, [rsi + 118784]                      # 31877
	lea rdi, [rdi + 3488]                        # 31884
	pxor xmm0, xmm0                              # 31891
	{load} cmp rsi, rdi                          # 31895
	jae .L31913                                  # 31898
.L31900:
	movdqu xmmword ptr [rsi], xmm0               # 31900
	lea rsi, [rsi + 16]                          # 31904
	{load} cmp rsi, rdi                          # 31908
	jb .L31900                                   # 31911
.L31913:
	pop r14                                      # 31913
	pop r13                                      # 31915
	pop r12                                      # 31917
	pop rbx                                      # 31919
	pop r15                                      # 31920
	{load} xor eax, eax                          # 31922
	{load} xor ecx, ecx                          # 31924
	{load} xor edx, edx                          # 31926
	{load} xor esi, esi                          # 31928
	{load} xor edi, edi                          # 31930
	{load} xor r8d, r8d                          # 31932
	{load} xor r9d, r9d                          # 31935
	{load} xor r10d, r10d                        # 31938
	{load} xor r11d, r11d                        # 31941
	pxor xmm0, xmm0                              # 31944
	pxor xmm1, xmm1                              # 31948
	pxor xmm2, xmm2                              # 31952
	pxor xmm3, xmm3                              # 31956
	pxor xmm4, xmm4                              # 31960
	pxor xmm5, xmm5                              # 31964
	pxor xmm6, xmm6                              # 31968
	pxor xmm7, xmm7                              # 31972
	pxor xmm8, xmm8                              # 31976
	pxor xmm9, xmm9                              # 31981
	pxor xmm10, xmm10                            # 31986
	pxor xmm11, xmm11                            # 31991
	pxor xmm12, xmm12                            # 31996
	pxor xmm13, xmm13                            # 32001
	pxor xmm14, xmm14                            # 32006
	pxor xmm15, xmm15                            # 32011
	mov edi, 2094                                # 32016
.L32021:
	push rax                                     # 32021
	lea rdi, [rdi - 1]                           # 32022
	cmp rdi, 0                                   # 32026
	jne .L32021                                  # 32030
	lea rsp, [rsp + 16384]                       # 32032
	lea rsp, [rsp + 368]                         # 32040
	cmp rax, 0                                   # 32048
	ret                                          # 32052
	.fill 27, 1, 204

	.globl mldsa_quick_mu
mldsa_quick_mu:
	endbr64                                      # 32080
	push r15                                     # 32084
	push rbx                                     # 32086
	push r12                                     # 32087
	push r13                                     # 32089
	push r14                                     # 32091
	push rsi                                     # 32093
	{load} mov r15, rsi                          # 32094
	mov qword ptr [r15], rdi                     # 32097
	mov qword ptr [r15 + 8], rdx                 # 32100
	mov qword ptr [r15 + 16], rcx                # 32104
	mov qword ptr [r15 + 24], r8                 # 32108
	mov qword ptr [r15 + 32], r9                 # 32112
	mov rax, qword ptr [rsp + 56]                # 32116
	mov qword ptr [r15 + 40], rax                # 32121
	mov rax, qword ptr [rsp + 64]                # 32125
	mov qword ptr [r15 + 48], rax                # 32130
	mov rax, qword ptr [rsp + 72]                # 32134
	mov qword ptr [r15 + 56], rax                # 32139
	call m_quick_mu                              # 32143
	pop rsi                                      # 32148
	lea rdi, [rsi + 118784]                      # 32149
	lea rdi, [rdi + 3488]                        # 32156
	pxor xmm0, xmm0                              # 32163
	{load} cmp rsi, rdi                          # 32167
	jae .L32185                                  # 32170
.L32172:
	movdqu xmmword ptr [rsi], xmm0               # 32172
	lea rsi, [rsi + 16]                          # 32176
	{load} cmp rsi, rdi                          # 32180
	jb .L32172                                   # 32183
.L32185:
	pop r14                                      # 32185
	pop r13                                      # 32187
	pop r12                                      # 32189
	pop rbx                                      # 32191
	pop r15                                      # 32192
	{load} xor eax, eax                          # 32194
	{load} xor ecx, ecx                          # 32196
	{load} xor edx, edx                          # 32198
	{load} xor esi, esi                          # 32200
	{load} xor edi, edi                          # 32202
	{load} xor r8d, r8d                          # 32204
	{load} xor r9d, r9d                          # 32207
	{load} xor r10d, r10d                        # 32210
	{load} xor r11d, r11d                        # 32213
	pxor xmm0, xmm0                              # 32216
	pxor xmm1, xmm1                              # 32220
	pxor xmm2, xmm2                              # 32224
	pxor xmm3, xmm3                              # 32228
	pxor xmm4, xmm4                              # 32232
	pxor xmm5, xmm5                              # 32236
	pxor xmm6, xmm6                              # 32240
	pxor xmm7, xmm7                              # 32244
	pxor xmm8, xmm8                              # 32248
	pxor xmm9, xmm9                              # 32253
	pxor xmm10, xmm10                            # 32258
	pxor xmm11, xmm11                            # 32263
	pxor xmm12, xmm12                            # 32268
	pxor xmm13, xmm13                            # 32273
	pxor xmm14, xmm14                            # 32278
	pxor xmm15, xmm15                            # 32283
	mov edi, 2094                                # 32288
.L32293:
	push rax                                     # 32293
	lea rdi, [rdi - 1]                           # 32294
	cmp rdi, 0                                   # 32298
	jne .L32293                                  # 32302
	lea rsp, [rsp + 16384]                       # 32304
	lea rsp, [rsp + 368]                         # 32312
	cmp rax, 0                                   # 32320
	ret                                          # 32324
	.fill 27, 1, 204

	.globl mldsa_verify
mldsa_verify:
	endbr64                                      # 32352
	push r15                                     # 32356
	push rbx                                     # 32358
	push r12                                     # 32359
	push r13                                     # 32361
	push r14                                     # 32363
	push rsi                                     # 32365
	{load} mov r15, rsi                          # 32366
	mov qword ptr [r15], rdi                     # 32369
	mov qword ptr [r15 + 8], rdx                 # 32372
	mov qword ptr [r15 + 16], rcx                # 32376
	mov qword ptr [r15 + 24], r8                 # 32380
	mov qword ptr [r15 + 32], r9                 # 32384
	mov rax, qword ptr [rsp + 56]                # 32388
	mov qword ptr [r15 + 40], rax                # 32393
	mov rax, qword ptr [rsp + 64]                # 32397
	mov qword ptr [r15 + 48], rax                # 32402
	mov rax, qword ptr [rsp + 72]                # 32406
	mov qword ptr [r15 + 56], rax                # 32411
	mov rax, qword ptr [rsp + 80]                # 32415
	mov qword ptr [r15 + 64], rax                # 32420
	call m_verify                                # 32424
	pop rsi                                      # 32429
	lea rdi, [rsi + 98304]                       # 32430
	lea rdi, [rdi + 2768]                        # 32437
	pxor xmm0, xmm0                              # 32444
	{load} cmp rsi, rdi                          # 32448
	jae .L32466                                  # 32451
.L32453:
	movdqu xmmword ptr [rsi], xmm0               # 32453
	lea rsi, [rsi + 16]                          # 32457
	{load} cmp rsi, rdi                          # 32461
	jb .L32453                                   # 32464
.L32466:
	pop r14                                      # 32466
	pop r13                                      # 32468
	pop r12                                      # 32470
	pop rbx                                      # 32472
	pop r15                                      # 32473
	{load} xor eax, eax                          # 32475
	{load} xor ecx, ecx                          # 32477
	{load} xor edx, edx                          # 32479
	{load} xor esi, esi                          # 32481
	{load} xor edi, edi                          # 32483
	{load} xor r8d, r8d                          # 32485
	{load} xor r9d, r9d                          # 32488
	{load} xor r10d, r10d                        # 32491
	{load} xor r11d, r11d                        # 32494
	pxor xmm0, xmm0                              # 32497
	pxor xmm1, xmm1                              # 32501
	pxor xmm2, xmm2                              # 32505
	pxor xmm3, xmm3                              # 32509
	pxor xmm4, xmm4                              # 32513
	pxor xmm5, xmm5                              # 32517
	pxor xmm6, xmm6                              # 32521
	pxor xmm7, xmm7                              # 32525
	pxor xmm8, xmm8                              # 32529
	pxor xmm9, xmm9                              # 32534
	pxor xmm10, xmm10                            # 32539
	pxor xmm11, xmm11                            # 32544
	pxor xmm12, xmm12                            # 32549
	pxor xmm13, xmm13                            # 32554
	pxor xmm14, xmm14                            # 32559
	pxor xmm15, xmm15                            # 32564
	mov edi, 2094                                # 32569
.L32574:
	push rax                                     # 32574
	lea rdi, [rdi - 1]                           # 32575
	cmp rdi, 0                                   # 32579
	jne .L32574                                  # 32583
	lea rsp, [rsp + 16384]                       # 32585
	lea rsp, [rsp + 368]                         # 32593
	cmp rax, 0                                   # 32601
	ret                                          # 32605
	.fill 18, 1, 204
	.set one, 1
