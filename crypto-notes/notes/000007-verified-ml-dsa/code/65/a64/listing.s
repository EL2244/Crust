// The binary image.bin as assembly, written by listing.py. Comments give the lines of the printed C where their code starts, and in
// brackets the registers or values that variables have there. "f:" marks a line of the inlined procedure f, and f.x a variable of its
// caller f. After each instruction stand its offset and what it addresses: x+n is byte n of x, &x the address of x, =n a constant,
// "scratch" 16 bytes without a name in the C, "zeros" the clearing of local arrays.
// x28 points to the frame of the procedure in the workspace. Its first word is io, the table of callbacks, and the parameters follow
// (work is the workspace itself and has no word). A call puts its arguments at the start of the next frame, and the result comes back
// in x0. The callback reveal takes an address p, a length len and the size word of an element; the others take two addresses and lengths.
// The entries come last: they save registers, call the body, and clear workspace, registers and stack.
	.arch armv8.5-a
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

// calls the callback reveal
// clears the other registers first
m_out1:
	str x30, [sp, #-16]!                         // 1216
	ldr x9, [x28]                                // 1220
	ldr x0, [x9]                                 // 1224
	ldr x9, [x9, #8]                             // 1228
	ldr x1, [x28, #8]                            // 1232
	ldr x2, [x28, #16]                           // 1236
	ldr x3, [x28, #24]                           // 1240
	mov x4, #0                                   // 1244
	mov x5, #0                                   // 1248
	mov x6, #0                                   // 1252
	mov x7, #0                                   // 1256
	mov x8, #0                                   // 1260
	mov x10, #0                                  // 1264
	mov x11, #0                                  // 1268
	mov x12, #0                                  // 1272
	mov x13, #0                                  // 1276
	mov x14, #0                                  // 1280
	mov x15, #0                                  // 1284
	mov x16, #0                                  // 1288
	mov x17, #0                                  // 1292
	eor v0.16b, v0.16b, v0.16b                   // 1296
	eor v1.16b, v1.16b, v1.16b                   // 1300
	eor v2.16b, v2.16b, v2.16b                   // 1304
	eor v3.16b, v3.16b, v3.16b                   // 1308
	eor v4.16b, v4.16b, v4.16b                   // 1312
	eor v5.16b, v5.16b, v5.16b                   // 1316
	eor v6.16b, v6.16b, v6.16b                   // 1320
	eor v7.16b, v7.16b, v7.16b                   // 1324
	eor v16.16b, v16.16b, v16.16b                // 1328
	eor v17.16b, v17.16b, v17.16b                // 1332
	eor v18.16b, v18.16b, v18.16b                // 1336
	eor v19.16b, v19.16b, v19.16b                // 1340
	eor v20.16b, v20.16b, v20.16b                // 1344
	eor v21.16b, v21.16b, v21.16b                // 1348
	eor v22.16b, v22.16b, v22.16b                // 1352
	eor v23.16b, v23.16b, v23.16b                // 1356
	eor v24.16b, v24.16b, v24.16b                // 1360
	eor v25.16b, v25.16b, v25.16b                // 1364
	eor v26.16b, v26.16b, v26.16b                // 1368
	eor v27.16b, v27.16b, v27.16b                // 1372
	eor v28.16b, v28.16b, v28.16b                // 1376
	eor v29.16b, v29.16b, v29.16b                // 1380
	eor v30.16b, v30.16b, v30.16b                // 1384
	eor v31.16b, v31.16b, v31.16b                // 1388
	mov x19, #0                                  // 1392
	mov x20, #0                                  // 1396
	mov x21, #0                                  // 1400
	mov x22, #0                                  // 1404
	mov x23, #0                                  // 1408
	mov x24, #0                                  // 1412
	mov x25, #0                                  // 1416
	mov x26, #0                                  // 1420
	mov x27, #0                                  // 1424
	cmp x28, #0                                  // 1428
	blr x9                                       // 1432
	ldr x30, [sp], #16                           // 1436
	ret                                          // 1440
	.fill 12, 1, 0

// calls the callback reply
// clears the other registers first
m_out2:
	str x30, [sp, #-16]!                         // 1456
	ldr x9, [x28]                                // 1460
	ldr x0, [x9]                                 // 1464
	ldr x9, [x9, #16]                            // 1468
	ldr x1, [x28, #8]                            // 1472
	ldr x2, [x28, #16]                           // 1476
	ldr x3, [x28, #24]                           // 1480
	ldr x4, [x28, #32]                           // 1484
	mov x5, #0                                   // 1488
	mov x6, #0                                   // 1492
	mov x7, #0                                   // 1496
	mov x8, #0                                   // 1500
	mov x10, #0                                  // 1504
	mov x11, #0                                  // 1508
	mov x12, #0                                  // 1512
	mov x13, #0                                  // 1516
	mov x14, #0                                  // 1520
	mov x15, #0                                  // 1524
	mov x16, #0                                  // 1528
	mov x17, #0                                  // 1532
	eor v0.16b, v0.16b, v0.16b                   // 1536
	eor v1.16b, v1.16b, v1.16b                   // 1540
	eor v2.16b, v2.16b, v2.16b                   // 1544
	eor v3.16b, v3.16b, v3.16b                   // 1548
	eor v4.16b, v4.16b, v4.16b                   // 1552
	eor v5.16b, v5.16b, v5.16b                   // 1556
	eor v6.16b, v6.16b, v6.16b                   // 1560
	eor v7.16b, v7.16b, v7.16b                   // 1564
	eor v16.16b, v16.16b, v16.16b                // 1568
	eor v17.16b, v17.16b, v17.16b                // 1572
	eor v18.16b, v18.16b, v18.16b                // 1576
	eor v19.16b, v19.16b, v19.16b                // 1580
	eor v20.16b, v20.16b, v20.16b                // 1584
	eor v21.16b, v21.16b, v21.16b                // 1588
	eor v22.16b, v22.16b, v22.16b                // 1592
	eor v23.16b, v23.16b, v23.16b                // 1596
	eor v24.16b, v24.16b, v24.16b                // 1600
	eor v25.16b, v25.16b, v25.16b                // 1604
	eor v26.16b, v26.16b, v26.16b                // 1608
	eor v27.16b, v27.16b, v27.16b                // 1612
	eor v28.16b, v28.16b, v28.16b                // 1616
	eor v29.16b, v29.16b, v29.16b                // 1620
	eor v30.16b, v30.16b, v30.16b                // 1624
	eor v31.16b, v31.16b, v31.16b                // 1628
	mov x19, #0                                  // 1632
	mov x20, #0                                  // 1636
	mov x21, #0                                  // 1640
	mov x22, #0                                  // 1644
	mov x23, #0                                  // 1648
	mov x24, #0                                  // 1652
	mov x25, #0                                  // 1656
	mov x26, #0                                  // 1660
	mov x27, #0                                  // 1664
	cmp x28, #0                                  // 1668
	blr x9                                       // 1672
	ldr x30, [sp], #16                           // 1676
	ret                                          // 1680
	.fill 12, 1, 0

// keygen(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32])
// frame of 62384 bytes at x28: arguments and saved values from 0, ix from 64, x from 80, b from 208, pk from 2128, sk from 4080, A from 8112, s from 38832, t from 50096, u from 56240
m_keygen:
	str x30, [sp, #-16]!                         // 1696
	eor v0.16b, v0.16b, v0.16b                   // 1700
	add x0, x28, #64                             // 1704 &ix
	add x1, x28, #15, lsl #12                    // 1708
	add x1, x1, #944                             // 1712 &next frame
.L1716:
	str q0, [x0]                                 // 1716 zeros
	add x0, x0, #16                              // 1720
	cmp x0, x1                                   // 1724
	b.lo .L1716                                  // 1728
	// ix[0] = 6;
	mov x0, #6                                   // 1732
	strb w0, [x28, #64]                          // 1736 ix
	// ix[1] = 5;
	mov x2, #5                                   // 1740
	strb w2, [x28, #65]                          // 1744 ix+1
	// p_shake256_2(coins, 32, ix, 2, x, 128);
	ldr x3, [x28]                                // 1748 io
	str x3, [x1]                                 // 1752 argument io
	ldr x4, [x28, #56]                           // 1756 coins
	str x4, [x1, #8]                             // 1760 argument m0
	mov x4, #32                                  // 1764
	str x4, [x1, #16]                            // 1768 argument m0_len
	add x5, x28, #64                             // 1772 &ix
	str x5, [x1, #24]                            // 1776 argument m1
	mov x6, #2                                   // 1780
	str x6, [x1, #32]                            // 1784 argument m1_len
	add x7, x28, #80                             // 1788 &x
	str x7, [x1, #40]                            // 1792 argument out
	mov x8, #128                                 // 1796
	str x8, [x1, #48]                            // 1800 argument out_len
	add x28, x28, #15, lsl #12                   // 1804
	add x28, x28, #944                           // 1808
	bl m_shake256_2                              // 1812
	sub x28, x28, #15, lsl #12                   // 1816
	sub x28, x28, #944                           // 1820
	// reveal(io, pk, x, 32);
	mov x27, #0                                  // 1824
	add x26, x28, #80                            // 1828 &x
	add x25, x28, #2128                          // 1832 &pk
.L1836:
	ldr b16, [x26, x27]                          // 1836 x
	mov x0, v16.d[0]                             // 1840
	strb w0, [x25, x27]                          // 1844 pk
	add x27, x27, #1                             // 1848
	cmp x27, #32                                 // 1852
	b.lo .L1836                                  // 1856
	add x0, x28, #15, lsl #12                    // 1860
	add x0, x0, #944                             // 1864 &next frame
	str x25, [x0, #8]                            // 1868 argument p
	ldr x1, [x28]                                // 1872 io
	str x1, [x0]                                 // 1876 argument io
	mov x2, #32                                  // 1880
	str x2, [x0, #16]                            // 1884 argument len
	mov x3, #1                                   // 1888
	str x3, [x0, #24]                            // 1892 argument word
	add x28, x28, #15, lsl #12                   // 1896
	add x28, x28, #944                           // 1900
	bl m_out1                                    // 1904
	sub x28, x28, #15, lsl #12                   // 1908
	sub x28, x28, #944                           // 1912
	// uint64_t ok = p_expand(A, pk);
	add x0, x28, #15, lsl #12                    // 1916
	add x0, x0, #944                             // 1920 &next frame
	ldr x1, [x28]                                // 1924 io
	str x1, [x0]                                 // 1928 argument io
	add x2, x28, #1, lsl #12                     // 1932
	add x2, x2, #4016                            // 1936 &A
	str x2, [x0, #8]                             // 1940 argument A
	add x3, x28, #2128                           // 1944 &pk
	str x3, [x0, #16]                            // 1948 argument rho
	add x28, x28, #15, lsl #12                   // 1952
	add x28, x28, #944                           // 1956
	bl m_expand                                  // 1960
	sub x28, x28, #15, lsl #12                   // 1964
	sub x28, x28, #944                           // 1968
	// ix[1] = 0;
	mov x1, #0                                   // 1972
	strb w1, [x28, #65]                          // 1976 ix+1
	// for (uint64_t r = 0; r < 11; r++) {
	str x0, [x28, #8]                            // 1980 ok
	ldr x27, [x28]                               // 1984 io
.L1988:
	//   ix[0] = (uint8_t)r;   [r=x1]
	strb w1, [x28, #64]                          // 1988 ix
	//   p_shake256_2(x + 32, 64, ix, 2, b, 512);   [io=x27]
	str x1, [x28, #16]                           // 1992 r
	add x0, x28, #15, lsl #12                    // 1996
	add x0, x0, #944                             // 2000 &next frame
	str x27, [x0]                                // 2004 argument io
	add x2, x28, #112                            // 2008 &x+32
	str x2, [x0, #8]                             // 2012 argument m0
	mov x3, #64                                  // 2016
	str x3, [x0, #16]                            // 2020 argument m0_len
	add x4, x28, #64                             // 2024 &ix
	str x4, [x0, #24]                            // 2028 argument m1
	mov x5, #2                                   // 2032
	str x5, [x0, #32]                            // 2036 argument m1_len
	add x6, x28, #208                            // 2040 &b
	str x6, [x0, #40]                            // 2044 argument out
	mov x7, #512                                 // 2048
	str x7, [x0, #48]                            // 2052 argument out_len
	add x28, x28, #15, lsl #12                   // 2056
	add x28, x28, #944                           // 2060
	bl m_shake256_2                              // 2064
	sub x28, x28, #15, lsl #12                   // 2068
	sub x28, x28, #944                           // 2072
	//   uint64_t a = p_bounded(io, s + 256 * r, b);
	mov x0, #256                                 // 2076
	ldr x2, [x28, #16]                           // 2080 r
	mul x3, x0, x2                               // 2084
	add x4, x28, #9, lsl #12                     // 2088
	add x4, x4, #1968                            // 2092 &s
	add x3, x4, x3, lsl #2                       // 2096 &s
	add x5, x28, #15, lsl #12                    // 2100
	add x5, x5, #944                             // 2104 &next frame
	str x3, [x5, #8]                             // 2108 argument a
	ldr x3, [x28]                                // 2112 io
	str x3, [x5]                                 // 2116 argument io
	add x6, x28, #208                            // 2120 &b
	str x6, [x5, #16]                            // 2124 argument s
	add x28, x28, #15, lsl #12                   // 2128
	add x28, x28, #944                           // 2132
	bl m_bounded                                 // 2136
	sub x28, x28, #15, lsl #12                   // 2140
	sub x28, x28, #944                           // 2144
	//   ok &= a;   [a=x0]
	ldr x2, [x28, #8]                            // 2148 ok
	and x0, x2, x0                               // 2152
	// }
	ldr x2, [x28, #16]                           // 2156 r
	add x1, x2, #1                               // 2160
	str x0, [x28, #8]                            // 2164 ok
	ldr x27, [x28]                               // 2168 io
	cmp x1, #11                                  // 2172
	b.lo .L1988                                  // 2176
	// if (ok == 0) {   [ok=x0]
	cmp x0, #0                                   // 2180
	b.ne .L2252                                  // 2184
	//   io->reply(io->ctx, pk, 0, pk, 0);   [io=x27]
	add x0, x28, #15, lsl #12                    // 2188
	add x0, x0, #944                             // 2192 &next frame
	str x27, [x0]                                // 2196 argument io
	add x1, x28, #2128                           // 2200 &pk
	str x1, [x0, #8]                             // 2204 argument p
	mov x2, #0                                   // 2208
	str x2, [x0, #16]                            // 2212 argument len
	str x1, [x0, #24]                            // 2216 argument q
	str x2, [x0, #32]                            // 2220 argument q_len
	add x28, x28, #15, lsl #12                   // 2224
	add x28, x28, #944                           // 2228
	bl m_out2                                    // 2232
	sub x28, x28, #15, lsl #12                   // 2236
	sub x28, x28, #944                           // 2240
	//   return;
	ldr x30, [sp], #16                           // 2244
	ret                                          // 2248
.L2252:
	// p_pack(4, sk + 128, 1408, s, 2816);   [io=x27]
	add x0, x28, #15, lsl #12                    // 2252
	add x0, x0, #944                             // 2256 &next frame
	str x27, [x0]                                // 2260 argument io
	mov x1, #4                                   // 2264
	str x1, [x0, #8]                             // 2268 argument c
	add x2, x28, #1, lsl #12                     // 2272
	add x2, x2, #112                             // 2276 &sk+128
	str x2, [x0, #16]                            // 2280 argument o
	mov x3, #1408                                // 2284
	str x3, [x0, #24]                            // 2288 argument o_len
	add x4, x28, #9, lsl #12                     // 2292
	add x4, x4, #1968                            // 2296 &s
	str x4, [x0, #32]                            // 2300 argument a
	mov x5, #2816                                // 2304
	str x5, [x0, #40]                            // 2308 argument a_len
	add x28, x28, #15, lsl #12                   // 2312
	add x28, x28, #944                           // 2316
	bl m_pack                                    // 2320
	sub x28, x28, #15, lsl #12                   // 2324
	sub x28, x28, #944                           // 2328
	// p_ffrom(4, s, 2816);
	add x0, x28, #15, lsl #12                    // 2332
	add x0, x0, #944                             // 2336 &next frame
	ldr x1, [x28]                                // 2340 io
	str x1, [x0]                                 // 2344 argument io
	mov x2, #4                                   // 2348
	str x2, [x0, #8]                             // 2352 argument x
	add x3, x28, #9, lsl #12                     // 2356
	add x3, x3, #1968                            // 2360 &s
	str x3, [x0, #16]                            // 2364 argument a
	mov x4, #2816                                // 2368
	str x4, [x0, #24]                            // 2372 argument a_len
	add x28, x28, #15, lsl #12                   // 2376
	add x28, x28, #944                           // 2380
	bl m_ffrom                                   // 2384
	sub x28, x28, #15, lsl #12                   // 2388
	sub x28, x28, #944                           // 2392
	// p_fabar(t, A, s);
	add x0, x28, #15, lsl #12                    // 2396
	add x0, x0, #944                             // 2400 &next frame
	ldr x1, [x28]                                // 2404 io
	str x1, [x0]                                 // 2408 argument io
	add x2, x28, #12, lsl #12                    // 2412
	add x2, x2, #944                             // 2416 &t
	str x2, [x0, #8]                             // 2420 argument w
	add x3, x28, #1, lsl #12                     // 2424
	add x3, x3, #4016                            // 2428 &A
	str x3, [x0, #16]                            // 2432 argument A
	add x4, x28, #9, lsl #12                     // 2436
	add x4, x4, #1968                            // 2440 &s
	str x4, [x0, #24]                            // 2444 argument y
	add x28, x28, #15, lsl #12                   // 2448
	add x28, x28, #944                           // 2452
	bl m_fabar                                   // 2456
	sub x28, x28, #15, lsl #12                   // 2460
	sub x28, x28, #944                           // 2464
	// p_split(u, t);
	add x0, x28, #15, lsl #12                    // 2468
	add x0, x0, #944                             // 2472 &next frame
	ldr x1, [x28]                                // 2476 io
	str x1, [x0]                                 // 2480 argument io
	add x2, x28, #13, lsl #12                    // 2484
	add x2, x2, #2992                            // 2488 &u
	str x2, [x0, #8]                             // 2492 argument u
	add x3, x28, #12, lsl #12                    // 2496
	add x3, x3, #944                             // 2500 &t
	str x3, [x0, #16]                            // 2504 argument t
	add x28, x28, #15, lsl #12                   // 2508
	add x28, x28, #944                           // 2512
	bl m_split                                   // 2516
	sub x28, x28, #15, lsl #12                   // 2520
	sub x28, x28, #944                           // 2524
	// p_pack(10, b, 1920, u, 1536);
	add x0, x28, #15, lsl #12                    // 2528
	add x0, x0, #944                             // 2532 &next frame
	ldr x1, [x28]                                // 2536 io
	str x1, [x0]                                 // 2540 argument io
	mov x2, #10                                  // 2544
	str x2, [x0, #8]                             // 2548 argument c
	add x3, x28, #208                            // 2552 &b
	str x3, [x0, #16]                            // 2556 argument o
	mov x4, #1920                                // 2560
	str x4, [x0, #24]                            // 2564 argument o_len
	add x5, x28, #13, lsl #12                    // 2568
	add x5, x5, #2992                            // 2572 &u
	str x5, [x0, #32]                            // 2576 argument a
	mov x6, #1536                                // 2580
	str x6, [x0, #40]                            // 2584 argument a_len
	add x28, x28, #15, lsl #12                   // 2588
	add x28, x28, #944                           // 2592
	bl m_pack                                    // 2596
	sub x28, x28, #15, lsl #12                   // 2600
	sub x28, x28, #944                           // 2604
	// reveal(io, pk + 32, b, 1920);
	mov x27, #0                                  // 2608
	add x26, x28, #208                           // 2612 &b
	add x25, x28, #2160                          // 2616 &pk+32
.L2620:
	ldr b16, [x26, x27]                          // 2620 b
	mov x0, v16.d[0]                             // 2624
	strb w0, [x25, x27]                          // 2628 pk+32
	add x27, x27, #1                             // 2632
	cmp x27, #1920                               // 2636
	b.lo .L2620                                  // 2640
	add x0, x28, #15, lsl #12                    // 2644
	add x0, x0, #944                             // 2648 &next frame
	str x25, [x0, #8]                            // 2652 argument p
	ldr x1, [x28]                                // 2656 io
	str x1, [x0]                                 // 2660 argument io
	mov x2, #1920                                // 2664
	str x2, [x0, #16]                            // 2668 argument len
	mov x3, #1                                   // 2672
	str x3, [x0, #24]                            // 2676 argument word
	add x28, x28, #15, lsl #12                   // 2680
	add x28, x28, #944                           // 2684
	bl m_out1                                    // 2688
	sub x28, x28, #15, lsl #12                   // 2692
	sub x28, x28, #944                           // 2696
	// p_pack(13, sk + 1536, 2496, t, 1536);
	add x0, x28, #15, lsl #12                    // 2700
	add x0, x0, #944                             // 2704 &next frame
	ldr x1, [x28]                                // 2708 io
	str x1, [x0]                                 // 2712 argument io
	mov x2, #13                                  // 2716
	str x2, [x0, #8]                             // 2720 argument c
	add x3, x28, #1, lsl #12                     // 2724
	add x3, x3, #1520                            // 2728 &sk+1536
	str x3, [x0, #16]                            // 2732 argument o
	mov x4, #2496                                // 2736
	str x4, [x0, #24]                            // 2740 argument o_len
	add x5, x28, #12, lsl #12                    // 2744
	add x5, x5, #944                             // 2748 &t
	str x5, [x0, #32]                            // 2752 argument a
	mov x6, #1536                                // 2756
	str x6, [x0, #40]                            // 2760 argument a_len
	add x28, x28, #15, lsl #12                   // 2764
	add x28, x28, #944                           // 2768
	bl m_pack                                    // 2772
	sub x28, x28, #15, lsl #12                   // 2776
	sub x28, x28, #944                           // 2780
	// p_bcopy(sk, 32, x, 32);
	add x0, x28, #15, lsl #12                    // 2784
	add x0, x0, #944                             // 2788 &next frame
	ldr x1, [x28]                                // 2792 io
	str x1, [x0]                                 // 2796 argument io
	add x2, x28, #4080                           // 2800 &sk
	str x2, [x0, #8]                             // 2804 argument a
	mov x3, #32                                  // 2808
	str x3, [x0, #16]                            // 2812 argument a_len
	add x4, x28, #80                             // 2816 &x
	str x4, [x0, #24]                            // 2820 argument b
	str x3, [x0, #32]                            // 2824 argument b_len
	add x28, x28, #15, lsl #12                   // 2828
	add x28, x28, #944                           // 2832
	bl m_bcopy                                   // 2836
	sub x28, x28, #15, lsl #12                   // 2840
	sub x28, x28, #944                           // 2844
	// p_bcopy(sk + 32, 32, x + 96, 32);
	add x0, x28, #15, lsl #12                    // 2848
	add x0, x0, #944                             // 2852 &next frame
	ldr x1, [x28]                                // 2856 io
	str x1, [x0]                                 // 2860 argument io
	add x2, x28, #1, lsl #12                     // 2864
	add x2, x2, #16                              // 2868 &sk+32
	str x2, [x0, #8]                             // 2872 argument a
	mov x3, #32                                  // 2876
	str x3, [x0, #16]                            // 2880 argument a_len
	add x4, x28, #176                            // 2884 &x+96
	str x4, [x0, #24]                            // 2888 argument b
	str x3, [x0, #32]                            // 2892 argument b_len
	add x28, x28, #15, lsl #12                   // 2896
	add x28, x28, #944                           // 2900
	bl m_bcopy                                   // 2904
	sub x28, x28, #15, lsl #12                   // 2908
	sub x28, x28, #944                           // 2912
	// p_shake256_1(pk, 1952, sk + 64, 64);
	add x0, x28, #15, lsl #12                    // 2916
	add x0, x0, #944                             // 2920 &next frame
	ldr x1, [x28]                                // 2924 io
	str x1, [x0]                                 // 2928 argument io
	add x2, x28, #2128                           // 2932 &pk
	str x2, [x0, #8]                             // 2936 argument m0
	mov x3, #1952                                // 2940
	str x3, [x0, #16]                            // 2944 argument m0_len
	add x4, x28, #1, lsl #12                     // 2948
	add x4, x4, #48                              // 2952 &sk+64
	str x4, [x0, #24]                            // 2956 argument out
	mov x5, #64                                  // 2960
	str x5, [x0, #32]                            // 2964 argument out_len
	add x28, x28, #15, lsl #12                   // 2968
	add x28, x28, #944                           // 2972
	bl m_shake256_1                              // 2976
	sub x28, x28, #15, lsl #12                   // 2980
	sub x28, x28, #944                           // 2984
	// io->reply(io->ctx, pk, 1952, sk, 4032);
	add x0, x28, #15, lsl #12                    // 2988
	add x0, x0, #944                             // 2992 &next frame
	ldr x1, [x28]                                // 2996 io
	str x1, [x0]                                 // 3000 argument io
	add x1, x28, #2128                           // 3004 &pk
	str x1, [x0, #8]                             // 3008 argument p
	mov x2, #1952                                // 3012
	str x2, [x0, #16]                            // 3016 argument len
	add x3, x28, #4080                           // 3020 &sk
	str x3, [x0, #24]                            // 3024 argument q
	mov x4, #4032                                // 3028
	str x4, [x0, #32]                            // 3032 argument q_len
	add x28, x28, #15, lsl #12                   // 3036
	add x28, x28, #944                           // 3040
	bl m_out2                                    // 3044
	sub x28, x28, #15, lsl #12                   // 3048
	sub x28, x28, #944                           // 3052
	mov x0, #0                                   // 3056
	ldr x30, [sp], #16                           // 3060
	ret                                          // 3064
	.fill 4, 1, 0

// sign(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32])
// frame of 3440 bytes at x28: arguments and saved values from 0, mu from 64, sig from 128
m_sign:
	str x30, [sp, #-16]!                         // 3072
	eor v0.16b, v0.16b, v0.16b                   // 3076
	add x0, x28, #64                             // 3080 &mu
	add x1, x28, #3440                           // 3084 &next frame
.L3088:
	str q0, [x0]                                 // 3088 zeros
	add x0, x0, #16                              // 3092
	cmp x0, x1                                   // 3096
	b.lo .L3088                                  // 3100
	// if (priv_len != 4032) {
	ldr x0, [x28, #48]                           // 3104 priv_len
	cmp x0, #4032                                // 3108
	b.eq .L3168                                  // 3112
	//   io->reply(io->ctx, sig, 0, sig, 0);
	ldr x0, [x28]                                // 3116 io
	str x0, [x28, #3440]                         // 3120 argument io
	add x0, x28, #128                            // 3124 &sig
	str x0, [x28, #3448]                         // 3128 argument p
	mov x2, #0                                   // 3132
	str x2, [x28, #3456]                         // 3136 argument len
	str x0, [x28, #3464]                         // 3140 argument q
	str x2, [x28, #3472]                         // 3144 argument q_len
	add x28, x28, #3440                          // 3148
	bl m_out2                                    // 3152
	sub x28, x28, #3440                          // 3156
	//   return;
	ldr x30, [sp], #16                           // 3160
	ret                                          // 3164
.L3168:
	// p_shake256_2(priv + 64, 64, msg, msg_len, mu, 64);
	ldr x0, [x28, #40]                           // 3168 priv
	add x2, x0, #64                              // 3172
	str x2, [x28, #3448]                         // 3176 argument m0
	ldr x2, [x28]                                // 3180 io
	str x2, [x28, #3440]                         // 3184 argument io
	mov x3, #64                                  // 3188
	str x3, [x28, #3456]                         // 3192 argument m0_len
	ldr x4, [x28, #24]                           // 3196 msg
	str x4, [x28, #3464]                         // 3200 argument m1
	ldr x4, [x28, #32]                           // 3204 msg_len
	str x4, [x28, #3472]                         // 3208 argument m1_len
	add x4, x28, #64                             // 3212 &mu
	str x4, [x28, #3480]                         // 3216 argument out
	str x3, [x28, #3488]                         // 3220 argument out_len
	add x28, x28, #3440                          // 3224
	bl m_shake256_2                              // 3228
	sub x28, x28, #3440                          // 3232
	// uint64_t ok = p_signing(io, 0, sig, priv, mu, coins);
	ldr x0, [x28]                                // 3236 io
	str x0, [x28, #3440]                         // 3240 argument io
	mov x1, #0                                   // 3244
	str x1, [x28, #3448]                         // 3248 argument quick
	add x2, x28, #128                            // 3252 &sig
	str x2, [x28, #3456]                         // 3256 argument sig
	ldr x3, [x28, #40]                           // 3260 priv
	str x3, [x28, #3464]                         // 3264 argument sk
	add x3, x28, #64                             // 3268 &mu
	str x3, [x28, #3472]                         // 3272 argument mu
	ldr x4, [x28, #56]                           // 3276 coins
	str x4, [x28, #3480]                         // 3280 argument rnd
	add x28, x28, #3440                          // 3284
	bl m_signing                                 // 3288
	sub x28, x28, #3440                          // 3292
	// io->reply(io->ctx, sig, 3309 * ok, sig, 0);   [ok=x0]
	mov x1, #3309                                // 3296
	mul x0, x1, x0                               // 3300
	str x0, [x28, #3456]                         // 3304 argument len
	ldr x0, [x28]                                // 3308 io
	str x0, [x28, #3440]                         // 3312 argument io
	add x0, x28, #128                            // 3316 &sig
	str x0, [x28, #3448]                         // 3320 argument p
	str x0, [x28, #3464]                         // 3324 argument q
	mov x2, #0                                   // 3328
	str x2, [x28, #3472]                         // 3332 argument q_len
	add x28, x28, #3440                          // 3336
	bl m_out2                                    // 3340
	sub x28, x28, #3440                          // 3344
	mov x0, #0                                   // 3348
	ldr x30, [sp], #16                           // 3352
	ret                                          // 3356
	.fill 16, 1, 0

// sign_mu(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32])
// frame of 3440 bytes at x28: arguments and saved values from 0, mu from 64, sig from 128
m_sign_mu:
	str x30, [sp, #-16]!                         // 3376
	eor v0.16b, v0.16b, v0.16b                   // 3380
	add x0, x28, #64                             // 3384 &mu
	add x1, x28, #3440                           // 3388 &next frame
.L3392:
	str q0, [x0]                                 // 3392 zeros
	add x0, x0, #16                              // 3396
	cmp x0, x1                                   // 3400
	b.lo .L3392                                  // 3404
	// if (priv_len != 4032 || msg_len != 64) {
	ldr x0, [x28, #48]                           // 3408 priv_len
	cmp x0, #4032                                // 3412
	cset w0, ne                                  // 3416
	ldr x2, [x28, #32]                           // 3420 msg_len
	cmp x2, #64                                  // 3424
	cset w3, ne                                  // 3428
	orr w0, w0, w3                               // 3432
	cmp x0, #0                                   // 3436
	b.eq .L3496                                  // 3440
	//   io->reply(io->ctx, sig, 0, sig, 0);
	ldr x0, [x28]                                // 3444 io
	str x0, [x28, #3440]                         // 3448 argument io
	add x0, x28, #128                            // 3452 &sig
	str x0, [x28, #3448]                         // 3456 argument p
	mov x2, #0                                   // 3460
	str x2, [x28, #3456]                         // 3464 argument len
	str x0, [x28, #3464]                         // 3468 argument q
	str x2, [x28, #3472]                         // 3472 argument q_len
	add x28, x28, #3440                          // 3476
	bl m_out2                                    // 3480
	sub x28, x28, #3440                          // 3484
	//   return;
	ldr x30, [sp], #16                           // 3488
	ret                                          // 3492
.L3496:
	// p_bcopy(mu, 64, msg, msg_len);   [msg_len=x2]
	str x2, [x28, #3472]                         // 3496 argument b_len
	ldr x0, [x28]                                // 3500 io
	str x0, [x28, #3440]                         // 3504 argument io
	add x2, x28, #64                             // 3508 &mu
	str x2, [x28, #3448]                         // 3512 argument a
	mov x3, #64                                  // 3516
	str x3, [x28, #3456]                         // 3520 argument a_len
	ldr x4, [x28, #24]                           // 3524 msg
	str x4, [x28, #3464]                         // 3528 argument b
	add x28, x28, #3440                          // 3532
	bl m_bcopy                                   // 3536
	sub x28, x28, #3440                          // 3540
	// uint64_t ok = p_signing(io, 0, sig, priv, mu, coins);
	ldr x0, [x28]                                // 3544 io
	str x0, [x28, #3440]                         // 3548 argument io
	mov x1, #0                                   // 3552
	str x1, [x28, #3448]                         // 3556 argument quick
	add x2, x28, #128                            // 3560 &sig
	str x2, [x28, #3456]                         // 3564 argument sig
	ldr x3, [x28, #40]                           // 3568 priv
	str x3, [x28, #3464]                         // 3572 argument sk
	add x3, x28, #64                             // 3576 &mu
	str x3, [x28, #3472]                         // 3580 argument mu
	ldr x4, [x28, #56]                           // 3584 coins
	str x4, [x28, #3480]                         // 3588 argument rnd
	add x28, x28, #3440                          // 3592
	bl m_signing                                 // 3596
	sub x28, x28, #3440                          // 3600
	// io->reply(io->ctx, sig, 3309 * ok, sig, 0);   [ok=x0]
	mov x1, #3309                                // 3604
	mul x0, x1, x0                               // 3608
	str x0, [x28, #3456]                         // 3612 argument len
	ldr x0, [x28]                                // 3616 io
	str x0, [x28, #3440]                         // 3620 argument io
	add x0, x28, #128                            // 3624 &sig
	str x0, [x28, #3448]                         // 3628 argument p
	str x0, [x28, #3464]                         // 3632 argument q
	mov x2, #0                                   // 3636
	str x2, [x28, #3472]                         // 3640 argument q_len
	add x28, x28, #3440                          // 3644
	bl m_out2                                    // 3648
	sub x28, x28, #3440                          // 3652
	mov x0, #0                                   // 3656
	ldr x30, [sp], #16                           // 3660
	ret                                          // 3664
	.fill 12, 1, 0

// quick(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32])
// frame of 3440 bytes at x28: arguments and saved values from 0, mu from 64, sig from 128
m_quick:
	str x30, [sp, #-16]!                         // 3680
	eor v0.16b, v0.16b, v0.16b                   // 3684
	add x0, x28, #64                             // 3688 &mu
	add x1, x28, #3440                           // 3692 &next frame
.L3696:
	str q0, [x0]                                 // 3696 zeros
	add x0, x0, #16                              // 3700
	cmp x0, x1                                   // 3704
	b.lo .L3696                                  // 3708
	// if (priv_len != 4032) {
	ldr x0, [x28, #48]                           // 3712 priv_len
	cmp x0, #4032                                // 3716
	b.eq .L3776                                  // 3720
	//   io->reply(io->ctx, sig, 0, sig, 0);
	ldr x0, [x28]                                // 3724 io
	str x0, [x28, #3440]                         // 3728 argument io
	add x0, x28, #128                            // 3732 &sig
	str x0, [x28, #3448]                         // 3736 argument p
	mov x2, #0                                   // 3740
	str x2, [x28, #3456]                         // 3744 argument len
	str x0, [x28, #3464]                         // 3748 argument q
	str x2, [x28, #3472]                         // 3752 argument q_len
	add x28, x28, #3440                          // 3756
	bl m_out2                                    // 3760
	sub x28, x28, #3440                          // 3764
	//   return;
	ldr x30, [sp], #16                           // 3768
	ret                                          // 3772
.L3776:
	// p_shake256_2(priv + 64, 64, msg, msg_len, mu, 64);
	ldr x0, [x28, #40]                           // 3776 priv
	add x2, x0, #64                              // 3780
	str x2, [x28, #3448]                         // 3784 argument m0
	ldr x2, [x28]                                // 3788 io
	str x2, [x28, #3440]                         // 3792 argument io
	mov x3, #64                                  // 3796
	str x3, [x28, #3456]                         // 3800 argument m0_len
	ldr x4, [x28, #24]                           // 3804 msg
	str x4, [x28, #3464]                         // 3808 argument m1
	ldr x4, [x28, #32]                           // 3812 msg_len
	str x4, [x28, #3472]                         // 3816 argument m1_len
	add x4, x28, #64                             // 3820 &mu
	str x4, [x28, #3480]                         // 3824 argument out
	str x3, [x28, #3488]                         // 3828 argument out_len
	add x28, x28, #3440                          // 3832
	bl m_shake256_2                              // 3836
	sub x28, x28, #3440                          // 3840
	// uint64_t ok = p_signing(io, 1, sig, priv, mu, coins);
	ldr x0, [x28]                                // 3844 io
	str x0, [x28, #3440]                         // 3848 argument io
	mov x1, #1                                   // 3852
	str x1, [x28, #3448]                         // 3856 argument quick
	add x2, x28, #128                            // 3860 &sig
	str x2, [x28, #3456]                         // 3864 argument sig
	ldr x3, [x28, #40]                           // 3868 priv
	str x3, [x28, #3464]                         // 3872 argument sk
	add x3, x28, #64                             // 3876 &mu
	str x3, [x28, #3472]                         // 3880 argument mu
	ldr x4, [x28, #56]                           // 3884 coins
	str x4, [x28, #3480]                         // 3888 argument rnd
	add x28, x28, #3440                          // 3892
	bl m_signing                                 // 3896
	sub x28, x28, #3440                          // 3900
	// io->reply(io->ctx, sig, 3309 * ok, sig, 0);   [ok=x0]
	mov x1, #3309                                // 3904
	mul x0, x1, x0                               // 3908
	str x0, [x28, #3456]                         // 3912 argument len
	ldr x0, [x28]                                // 3916 io
	str x0, [x28, #3440]                         // 3920 argument io
	add x0, x28, #128                            // 3924 &sig
	str x0, [x28, #3448]                         // 3928 argument p
	str x0, [x28, #3464]                         // 3932 argument q
	mov x2, #0                                   // 3936
	str x2, [x28, #3472]                         // 3940 argument q_len
	add x28, x28, #3440                          // 3944
	bl m_out2                                    // 3948
	sub x28, x28, #3440                          // 3952
	mov x0, #0                                   // 3956
	ldr x30, [sp], #16                           // 3960
	ret                                          // 3964
	.fill 16, 1, 0

// quick_mu(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32])
// frame of 3440 bytes at x28: arguments and saved values from 0, mu from 64, sig from 128
m_quick_mu:
	str x30, [sp, #-16]!                         // 3984
	eor v0.16b, v0.16b, v0.16b                   // 3988
	add x0, x28, #64                             // 3992 &mu
	add x1, x28, #3440                           // 3996 &next frame
.L4000:
	str q0, [x0]                                 // 4000 zeros
	add x0, x0, #16                              // 4004
	cmp x0, x1                                   // 4008
	b.lo .L4000                                  // 4012
	// if (priv_len != 4032 || msg_len != 64) {
	ldr x0, [x28, #48]                           // 4016 priv_len
	cmp x0, #4032                                // 4020
	cset w0, ne                                  // 4024
	ldr x2, [x28, #32]                           // 4028 msg_len
	cmp x2, #64                                  // 4032
	cset w3, ne                                  // 4036
	orr w0, w0, w3                               // 4040
	cmp x0, #0                                   // 4044
	b.eq .L4104                                  // 4048
	//   io->reply(io->ctx, sig, 0, sig, 0);
	ldr x0, [x28]                                // 4052 io
	str x0, [x28, #3440]                         // 4056 argument io
	add x0, x28, #128                            // 4060 &sig
	str x0, [x28, #3448]                         // 4064 argument p
	mov x2, #0                                   // 4068
	str x2, [x28, #3456]                         // 4072 argument len
	str x0, [x28, #3464]                         // 4076 argument q
	str x2, [x28, #3472]                         // 4080 argument q_len
	add x28, x28, #3440                          // 4084
	bl m_out2                                    // 4088
	sub x28, x28, #3440                          // 4092
	//   return;
	ldr x30, [sp], #16                           // 4096
	ret                                          // 4100
.L4104:
	// p_bcopy(mu, 64, msg, msg_len);   [msg_len=x2]
	str x2, [x28, #3472]                         // 4104 argument b_len
	ldr x0, [x28]                                // 4108 io
	str x0, [x28, #3440]                         // 4112 argument io
	add x2, x28, #64                             // 4116 &mu
	str x2, [x28, #3448]                         // 4120 argument a
	mov x3, #64                                  // 4124
	str x3, [x28, #3456]                         // 4128 argument a_len
	ldr x4, [x28, #24]                           // 4132 msg
	str x4, [x28, #3464]                         // 4136 argument b
	add x28, x28, #3440                          // 4140
	bl m_bcopy                                   // 4144
	sub x28, x28, #3440                          // 4148
	// uint64_t ok = p_signing(io, 1, sig, priv, mu, coins);
	ldr x0, [x28]                                // 4152 io
	str x0, [x28, #3440]                         // 4156 argument io
	mov x1, #1                                   // 4160
	str x1, [x28, #3448]                         // 4164 argument quick
	add x2, x28, #128                            // 4168 &sig
	str x2, [x28, #3456]                         // 4172 argument sig
	ldr x3, [x28, #40]                           // 4176 priv
	str x3, [x28, #3464]                         // 4180 argument sk
	add x3, x28, #64                             // 4184 &mu
	str x3, [x28, #3472]                         // 4188 argument mu
	ldr x4, [x28, #56]                           // 4192 coins
	str x4, [x28, #3480]                         // 4196 argument rnd
	add x28, x28, #3440                          // 4200
	bl m_signing                                 // 4204
	sub x28, x28, #3440                          // 4208
	// io->reply(io->ctx, sig, 3309 * ok, sig, 0);   [ok=x0]
	mov x1, #3309                                // 4212
	mul x0, x1, x0                               // 4216
	str x0, [x28, #3456]                         // 4220 argument len
	ldr x0, [x28]                                // 4224 io
	str x0, [x28, #3440]                         // 4228 argument io
	add x0, x28, #128                            // 4232 &sig
	str x0, [x28, #3448]                         // 4236 argument p
	str x0, [x28, #3464]                         // 4240 argument q
	mov x2, #0                                   // 4244
	str x2, [x28, #3472]                         // 4248 argument q_len
	add x28, x28, #3440                          // 4252
	bl m_out2                                    // 4256
	sub x28, x28, #3440                          // 4260
	mov x0, #0                                   // 4264
	ldr x30, [sp], #16                           // 4268
	ret                                          // 4272
	.fill 12, 1, 0

// verify(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len)
// frame of 56944 bytes at x28: arguments and saved values from 0, out from 80, pk from 96, sig from 2048, h from 5360, A from 6896, tr from 37616, mu from 37680, c from 37744, z from 38768, t from 43888, w from 50032, b from 56176
m_verify:
	str x30, [sp, #-16]!                         // 4288
	eor v0.16b, v0.16b, v0.16b                   // 4292
	add x0, x28, #80                             // 4296 &out
	add x1, x28, #13, lsl #12                    // 4300
	add x1, x1, #3696                            // 4304 &next frame
.L4308:
	str q0, [x0]                                 // 4308 zeros
	add x0, x0, #16                              // 4312
	cmp x0, x1                                   // 4316
	b.lo .L4308                                  // 4320
	// if (inp_len != 1952 || priv_len != 3309) {
	ldr x0, [x28, #16]                           // 4324 inp_len
	cmp x0, #1952                                // 4328
	cset w2, ne                                  // 4332
	ldr x3, [x28, #48]                           // 4336 priv_len
	cmp x3, #3309                                // 4340
	cset w3, ne                                  // 4344
	orr w2, w2, w3                               // 4348
	cmp x2, #0                                   // 4352
	b.eq .L4424                                  // 4356
	//   io->reply(io->ctx, out, 1, out, 0);
	ldr x0, [x28]                                // 4360 io
	str x0, [x1]                                 // 4364 argument io
	add x0, x28, #80                             // 4368 &out
	str x0, [x1, #8]                             // 4372 argument p
	mov x2, #1                                   // 4376
	str x2, [x1, #16]                            // 4380 argument len
	str x0, [x1, #24]                            // 4384 argument q
	mov x3, #0                                   // 4388
	str x3, [x1, #32]                            // 4392 argument q_len
	add x28, x28, #13, lsl #12                   // 4396
	add x28, x28, #3696                          // 4400
	bl m_out2                                    // 4404
	sub x28, x28, #13, lsl #12                   // 4408
	sub x28, x28, #3696                          // 4412
	//   return;
	ldr x30, [sp], #16                           // 4416
	ret                                          // 4420
.L4424:
	// p_bcopy(pk, 1952, inp, inp_len);   [inp_len=x0]
	str x0, [x1, #32]                            // 4424 argument b_len
	ldr x0, [x28]                                // 4428 io
	str x0, [x1]                                 // 4432 argument io
	add x2, x28, #96                             // 4436 &pk
	str x2, [x1, #8]                             // 4440 argument a
	mov x3, #1952                                // 4444
	str x3, [x1, #16]                            // 4448 argument a_len
	ldr x4, [x28, #8]                            // 4452 inp
	str x4, [x1, #24]                            // 4456 argument b
	add x28, x28, #13, lsl #12                   // 4460
	add x28, x28, #3696                          // 4464
	bl m_bcopy                                   // 4468
	sub x28, x28, #13, lsl #12                   // 4472
	sub x28, x28, #3696                          // 4476
	// reveal(io, sig, priv, priv_len);
	mov x27, #0                                  // 4480
	ldr x26, [x28, #40]                          // 4484 priv
	add x25, x28, #2048                          // 4488 &sig
.L4492:
	ldr b16, [x26, x27]                          // 4492
	mov x0, v16.d[0]                             // 4496
	strb w0, [x25, x27]                          // 4500 sig
	add x27, x27, #1                             // 4504
	cmp x27, #3309                               // 4508
	b.lo .L4492                                  // 4512
	add x0, x28, #13, lsl #12                    // 4516
	add x0, x0, #3696                            // 4520 &next frame
	str x25, [x0, #8]                            // 4524 argument p
	ldr x1, [x28]                                // 4528 io
	str x1, [x0]                                 // 4532 argument io
	mov x2, #3309                                // 4536
	str x2, [x0, #16]                            // 4540 argument len
	mov x3, #1                                   // 4544
	str x3, [x0, #24]                            // 4548 argument word
	add x28, x28, #13, lsl #12                   // 4552
	add x28, x28, #3696                          // 4556
	bl m_out1                                    // 4560
	sub x28, x28, #13, lsl #12                   // 4564
	sub x28, x28, #3696                          // 4568
	// p_unpack20(z, 1280, sig + 48, 3200);
	add x0, x28, #13, lsl #12                    // 4572
	add x0, x0, #3696                            // 4576 &next frame
	ldr x1, [x28]                                // 4580 io
	str x1, [x0]                                 // 4584 argument io
	add x2, x28, #9, lsl #12                     // 4588
	add x2, x2, #1904                            // 4592 &z
	str x2, [x0, #8]                             // 4596 argument a
	mov x3, #1280                                // 4600
	str x3, [x0, #16]                            // 4604 argument a_len
	add x4, x28, #2096                           // 4608 &sig+48
	str x4, [x0, #24]                            // 4612 argument o
	mov x5, #3200                                // 4616
	str x5, [x0, #32]                            // 4620 argument o_len
	add x28, x28, #13, lsl #12                   // 4624
	add x28, x28, #3696                          // 4628
	bl m_unpack20                                // 4632
	sub x28, x28, #13, lsl #12                   // 4636
	sub x28, x28, #3696                          // 4640
	// uint64_t ok = p_unhint(h, sig + 3248);
	add x0, x28, #13, lsl #12                    // 4644
	add x0, x0, #3696                            // 4648 &next frame
	ldr x1, [x28]                                // 4652 io
	str x1, [x0]                                 // 4656 argument io
	add x2, x28, #1, lsl #12                     // 4660
	add x2, x2, #1264                            // 4664 &h
	str x2, [x0, #8]                             // 4668 argument h
	add x3, x28, #1, lsl #12                     // 4672
	add x3, x3, #1200                            // 4676 &sig+3248
	str x3, [x0, #16]                            // 4680 argument y
	add x28, x28, #13, lsl #12                   // 4684
	add x28, x28, #3696                          // 4688
	bl m_unhint                                  // 4692
	sub x28, x28, #13, lsl #12                   // 4696
	sub x28, x28, #3696                          // 4700
	// uint64_t vin_r = p_vin(197, 1048380, z, 1280);
	str x0, [x28, #8]                            // 4704 ok
	add x1, x28, #13, lsl #12                    // 4708
	add x1, x1, #3696                            // 4712 &next frame
	ldr x2, [x28]                                // 4716 io
	str x2, [x1]                                 // 4720 argument io
	mov x3, #197                                 // 4724
	str x3, [x1, #8]                             // 4728 argument lo
	mov x4, #65340                               // 4732
	movk x4, #15, lsl #16                        // 4736
	str x4, [x1, #16]                            // 4740 argument hi
	add x5, x28, #9, lsl #12                     // 4744
	add x5, x5, #1904                            // 4748 &z
	str x5, [x1, #24]                            // 4752 argument a
	mov x6, #1280                                // 4756
	str x6, [x1, #32]                            // 4760 argument a_len
	add x28, x28, #13, lsl #12                   // 4764
	add x28, x28, #3696                          // 4768
	bl m_vin                                     // 4772
	sub x28, x28, #13, lsl #12                   // 4776
	sub x28, x28, #3696                          // 4780
	// if (ok == 0 || vin_r == 0) {   [vin_r=x0]
	ldr x1, [x28, #8]                            // 4784 ok
	cmp x1, #0                                   // 4788
	cset w1, eq                                  // 4792
	cmp x0, #0                                   // 4796
	cset w0, eq                                  // 4800
	orr w0, w1, w0                               // 4804
	cmp x0, #0                                   // 4808
	b.eq .L4888                                  // 4812
	//   io->reply(io->ctx, out, 1, out, 0);
	add x0, x28, #13, lsl #12                    // 4816
	add x0, x0, #3696                            // 4820 &next frame
	ldr x1, [x28]                                // 4824 io
	str x1, [x0]                                 // 4828 argument io
	add x1, x28, #80                             // 4832 &out
	str x1, [x0, #8]                             // 4836 argument p
	mov x2, #1                                   // 4840
	str x2, [x0, #16]                            // 4844 argument len
	str x1, [x0, #24]                            // 4848 argument q
	mov x3, #0                                   // 4852
	str x3, [x0, #32]                            // 4856 argument q_len
	add x28, x28, #13, lsl #12                   // 4860
	add x28, x28, #3696                          // 4864
	bl m_out2                                    // 4868
	sub x28, x28, #13, lsl #12                   // 4872
	sub x28, x28, #3696                          // 4876
	//   return;
	ldr x30, [sp], #16                           // 4880
	ret                                          // 4884
.L4888:
	// ok = p_expand(A, pk);
	add x0, x28, #13, lsl #12                    // 4888
	add x0, x0, #3696                            // 4892 &next frame
	ldr x1, [x28]                                // 4896 io
	str x1, [x0]                                 // 4900 argument io
	add x2, x28, #1, lsl #12                     // 4904
	add x2, x2, #2800                            // 4908 &A
	str x2, [x0, #8]                             // 4912 argument A
	add x3, x28, #96                             // 4916 &pk
	str x3, [x0, #16]                            // 4920 argument rho
	add x28, x28, #13, lsl #12                   // 4924
	add x28, x28, #3696                          // 4928
	bl m_expand                                  // 4932
	sub x28, x28, #13, lsl #12                   // 4936
	sub x28, x28, #3696                          // 4940
	// uint64_t full = p_open_ball(c, sig);
	str x0, [x28, #8]                            // 4944 ok
	add x1, x28, #13, lsl #12                    // 4948
	add x1, x1, #3696                            // 4952 &next frame
	ldr x2, [x28]                                // 4956 io
	str x2, [x1]                                 // 4960 argument io
	add x3, x28, #9, lsl #12                     // 4964
	add x3, x3, #880                             // 4968 &c
	str x3, [x1, #8]                             // 4972 argument c
	add x4, x28, #2048                           // 4976 &sig
	str x4, [x1, #16]                            // 4980 argument ct
	add x28, x28, #13, lsl #12                   // 4984
	add x28, x28, #3696                          // 4988
	bl m_open_ball                               // 4992
	sub x28, x28, #13, lsl #12                   // 4996
	sub x28, x28, #3696                          // 5000
	// if (ok == 0 || full == 0) {   [full=x0]
	ldr x1, [x28, #8]                            // 5004 ok
	cmp x1, #0                                   // 5008
	cset w1, eq                                  // 5012
	cmp x0, #0                                   // 5016
	cset w0, eq                                  // 5020
	orr w0, w1, w0                               // 5024
	cmp x0, #0                                   // 5028
	b.eq .L5108                                  // 5032
	//   io->reply(io->ctx, out, 1, out, 0);
	add x0, x28, #13, lsl #12                    // 5036
	add x0, x0, #3696                            // 5040 &next frame
	ldr x1, [x28]                                // 5044 io
	str x1, [x0]                                 // 5048 argument io
	add x1, x28, #80                             // 5052 &out
	str x1, [x0, #8]                             // 5056 argument p
	mov x2, #1                                   // 5060
	str x2, [x0, #16]                            // 5064 argument len
	str x1, [x0, #24]                            // 5068 argument q
	mov x3, #0                                   // 5072
	str x3, [x0, #32]                            // 5076 argument q_len
	add x28, x28, #13, lsl #12                   // 5080
	add x28, x28, #3696                          // 5084
	bl m_out2                                    // 5088
	sub x28, x28, #13, lsl #12                   // 5092
	sub x28, x28, #3696                          // 5096
	//   return;
	ldr x30, [sp], #16                           // 5100
	ret                                          // 5104
.L5108:
	// p_shake256_1(pk, 1952, tr, 64);
	add x0, x28, #13, lsl #12                    // 5108
	add x0, x0, #3696                            // 5112 &next frame
	ldr x1, [x28]                                // 5116 io
	str x1, [x0]                                 // 5120 argument io
	add x2, x28, #96                             // 5124 &pk
	str x2, [x0, #8]                             // 5128 argument m0
	mov x3, #1952                                // 5132
	str x3, [x0, #16]                            // 5136 argument m0_len
	add x4, x28, #9, lsl #12                     // 5140
	add x4, x4, #752                             // 5144 &tr
	str x4, [x0, #24]                            // 5148 argument out
	mov x5, #64                                  // 5152
	str x5, [x0, #32]                            // 5156 argument out_len
	add x28, x28, #13, lsl #12                   // 5160
	add x28, x28, #3696                          // 5164
	bl m_shake256_1                              // 5168
	sub x28, x28, #13, lsl #12                   // 5172
	sub x28, x28, #3696                          // 5176
	// p_shake256_2(tr, 64, msg, msg_len, mu, 64);
	add x0, x28, #13, lsl #12                    // 5180
	add x0, x0, #3696                            // 5184 &next frame
	ldr x1, [x28]                                // 5188 io
	str x1, [x0]                                 // 5192 argument io
	add x2, x28, #9, lsl #12                     // 5196
	add x2, x2, #752                             // 5200 &tr
	str x2, [x0, #8]                             // 5204 argument m0
	mov x3, #64                                  // 5208
	str x3, [x0, #16]                            // 5212 argument m0_len
	ldr x4, [x28, #24]                           // 5216 msg
	str x4, [x0, #24]                            // 5220 argument m1
	ldr x4, [x28, #32]                           // 5224 msg_len
	str x4, [x0, #32]                            // 5228 argument m1_len
	add x4, x28, #9, lsl #12                     // 5232
	add x4, x4, #816                             // 5236 &mu
	str x4, [x0, #40]                            // 5240 argument out
	str x3, [x0, #48]                            // 5244 argument out_len
	add x28, x28, #13, lsl #12                   // 5248
	add x28, x28, #3696                          // 5252
	bl m_shake256_2                              // 5256
	sub x28, x28, #13, lsl #12                   // 5260
	sub x28, x28, #3696                          // 5264
	// p_ffrom(524288, z, 1280);
	add x0, x28, #13, lsl #12                    // 5268
	add x0, x0, #3696                            // 5272 &next frame
	ldr x1, [x28]                                // 5276 io
	str x1, [x0]                                 // 5280 argument io
	mov x2, #524288                              // 5284
	str x2, [x0, #8]                             // 5288 argument x
	add x3, x28, #9, lsl #12                     // 5292
	add x3, x3, #1904                            // 5296 &z
	str x3, [x0, #16]                            // 5300 argument a
	mov x4, #1280                                // 5304
	str x4, [x0, #24]                            // 5308 argument a_len
	add x28, x28, #13, lsl #12                   // 5312
	add x28, x28, #3696                          // 5316
	bl m_ffrom                                   // 5320
	sub x28, x28, #13, lsl #12                   // 5324
	sub x28, x28, #3696                          // 5328
	// p_unpack10(t, 1536, pk + 32, 1920);
	add x0, x28, #13, lsl #12                    // 5332
	add x0, x0, #3696                            // 5336 &next frame
	ldr x1, [x28]                                // 5340 io
	str x1, [x0]                                 // 5344 argument io
	add x2, x28, #10, lsl #12                    // 5348
	add x2, x2, #2928                            // 5352 &t
	str x2, [x0, #8]                             // 5356 argument a
	mov x3, #1536                                // 5360
	str x3, [x0, #16]                            // 5364 argument a_len
	add x4, x28, #128                            // 5368 &pk+32
	str x4, [x0, #24]                            // 5372 argument o
	mov x5, #1920                                // 5376
	str x5, [x0, #32]                            // 5380 argument o_len
	add x28, x28, #13, lsl #12                   // 5384
	add x28, x28, #3696                          // 5388
	bl m_unpack10                                // 5392
	sub x28, x28, #13, lsl #12                   // 5396
	sub x28, x28, #3696                          // 5400
	// for (uint64_t n = 0; n < 1536; n++) {
	mov x27, #0                                  // 5404
	add x26, x28, #10, lsl #12                   // 5408
	add x26, x26, #2928                          // 5412 &t
	mov x25, #8192                               // 5416
.L5420:
	//   t[n] = 8192 * t[n];   [n=x27]
	ldr s16, [x26, x27, lsl #2]                  // 5420 t
	mov x0, v16.d[0]                             // 5424
	mul w0, w25, w0                              // 5428
	str w0, [x26, x27, lsl #2]                   // 5432 t
	// }   [n=x27]
	add x27, x27, #1                             // 5436
	cmp x27, #1536                               // 5440
	b.lo .L5420                                  // 5444
	// p_fback(w, A, z, c, t);
	add x0, x28, #13, lsl #12                    // 5448
	add x0, x0, #3696                            // 5452 &next frame
	str x26, [x0, #40]                           // 5456 argument t
	ldr x1, [x28]                                // 5460 io
	str x1, [x0]                                 // 5464 argument io
	add x2, x28, #12, lsl #12                    // 5468
	add x2, x2, #880                             // 5472 &w
	str x2, [x0, #8]                             // 5476 argument w
	add x3, x28, #1, lsl #12                     // 5480
	add x3, x3, #2800                            // 5484 &A
	str x3, [x0, #16]                            // 5488 argument A
	add x4, x28, #9, lsl #12                     // 5492
	add x4, x4, #1904                            // 5496 &z
	str x4, [x0, #24]                            // 5500 argument z
	add x5, x28, #9, lsl #12                     // 5504
	add x5, x5, #880                             // 5508 &c
	str x5, [x0, #32]                            // 5512 argument c
	add x28, x28, #13, lsl #12                   // 5516
	add x28, x28, #3696                          // 5520
	bl m_fback                                   // 5524
	sub x28, x28, #13, lsl #12                   // 5528
	sub x28, x28, #3696                          // 5532
	// for (uint64_t n = 0; n < 768; n++) {
	mov x27, #0                                  // 5536
	mov x26, #2                                  // 5540
	mov x25, #1025                               // 5544
	mov x24, #65024                              // 5548
	movk x24, #7, lsl #16                        // 5552
	mov x23, #16                                 // 5556
	add x22, x28, #1, lsl #12                    // 5560
	add x22, x22, #1264                          // 5564 &h
	add x21, x28, #12, lsl #12                   // 5568
	add x21, x21, #884                           // 5572 &w+4
	add x20, x28, #13, lsl #12                   // 5576
	add x20, x20, #2928                          // 5580 &b
	add x19, x28, #1, lsl #12                    // 5584
	add x19, x19, #1265                          // 5588 &h+1
	add x17, x28, #12, lsl #12                   // 5592
	add x17, x17, #880                           // 5596 &w
.L5600:
	//   uint32_t use_hint_r = p_use_hint(h[2 * n], w[2 * n]);   [n=x27]
	mul x0, x26, x27                             // 5600
	ldrb w0, [x22, x0]                           // 5604 h
	mul x1, x26, x27                             // 5608
	ldr w1, [x17, x1, lsl #2]                    // 5612 w
	//     use_hint: uint32_t u = p_top(r);   [r=x1]
	//       top: return (((a + 127) >> 7) * 1025 + 2097152) >> 22;   [a=x1]
	add w2, w1, #127                             // 5616
	lsr w2, w2, #7                               // 5620
	mul w2, w2, w25                              // 5624
	add w2, w2, #512, lsl #12                    // 5628
	lsr w2, w2, #22                              // 5632
	//     use_hint: if (h == 1) {   [h=x0]
	cmp x0, #1                                   // 5636
	b.ne .L5672                                  // 5640
	//       use_hint: if (u * 523776 < r) {   [u=x2 r=x1]
	mul w0, w2, w24                              // 5644
	cmp x0, x1                                   // 5648
	b.hs .L5664                                  // 5652
	//         use_hint: u += 1;   [u=x2]
	add w0, w2, #1                               // 5656
	b .L5668                                     // 5660
.L5664:
	//       use_hint: } else {
	//         use_hint: u += 15;   [u=x2]
	add w0, w2, #15                              // 5664
.L5668:
	mov x2, x0                                   // 5668
.L5672:
	//     use_hint: return u & 15;   [u=x2]
	and w0, w2, #0xf                             // 5672
	//   uint32_t use_hint_r_2 = p_use_hint(h[2 * n + 1], w[2 * n + 1]);   [n=x27]
	mul x1, x26, x27                             // 5676
	ldrb w1, [x19, x1]                           // 5680 h+1
	mul x2, x26, x27                             // 5684
	ldr w2, [x21, x2, lsl #2]                    // 5688 w+4
	//     use_hint: uint32_t u = p_top(r);   [r=x2]
	//       top: return (((a + 127) >> 7) * 1025 + 2097152) >> 22;   [a=x2]
	add w3, w2, #127                             // 5692
	lsr w3, w3, #7                               // 5696
	mul w3, w3, w25                              // 5700
	add w3, w3, #512, lsl #12                    // 5704
	lsr w3, w3, #22                              // 5708
	//     use_hint: if (h == 1) {   [h=x1]
	cmp x1, #1                                   // 5712
	b.ne .L5748                                  // 5716
	//       use_hint: if (u * 523776 < r) {   [u=x3 r=x2]
	mul w1, w3, w24                              // 5720
	cmp x1, x2                                   // 5724
	b.hs .L5740                                  // 5728
	//         use_hint: u += 1;   [u=x3]
	add w1, w3, #1                               // 5732
	b .L5744                                     // 5736
.L5740:
	//       use_hint: } else {
	//         use_hint: u += 15;   [u=x3]
	add w1, w3, #15                              // 5740
.L5744:
	mov x3, x1                                   // 5744
.L5748:
	//     use_hint: return u & 15;   [u=x3]
	and w1, w3, #0xf                             // 5748
	//   b[n] = (uint8_t)(use_hint_r + 16 * use_hint_r_2);   [use_hint_r_2=x1 use_hint_r=x0 n=x27]
	mul w1, w23, w1                              // 5752
	add w0, w0, w1                               // 5756
	strb w0, [x20, x27]                          // 5760 b
	// }   [n=x27]
	add x27, x27, #1                             // 5764
	cmp x27, #768                                // 5768
	b.lo .L5600                                  // 5772
	// p_shake256_2(mu, 64, b, 768, tr, 48);
	add x0, x28, #13, lsl #12                    // 5776
	add x0, x0, #3696                            // 5780 &next frame
	str x20, [x0, #24]                           // 5784 argument m1
	ldr x1, [x28]                                // 5788 io
	str x1, [x0]                                 // 5792 argument io
	add x2, x28, #9, lsl #12                     // 5796
	add x2, x2, #816                             // 5800 &mu
	str x2, [x0, #8]                             // 5804 argument m0
	mov x3, #64                                  // 5808
	str x3, [x0, #16]                            // 5812 argument m0_len
	mov x4, #768                                 // 5816
	str x4, [x0, #32]                            // 5820 argument m1_len
	add x5, x28, #9, lsl #12                     // 5824
	add x5, x5, #752                             // 5828 &tr
	str x5, [x0, #40]                            // 5832 argument out
	mov x6, #48                                  // 5836
	str x6, [x0, #48]                            // 5840 argument out_len
	add x28, x28, #13, lsl #12                   // 5844
	add x28, x28, #3696                          // 5848
	bl m_shake256_2                              // 5852
	sub x28, x28, #13, lsl #12                   // 5856
	sub x28, x28, #3696                          // 5860
	// uint64_t same_r = p_same(tr, 48, sig, 48);
	add x0, x28, #13, lsl #12                    // 5864
	add x0, x0, #3696                            // 5868 &next frame
	ldr x1, [x28]                                // 5872 io
	str x1, [x0]                                 // 5876 argument io
	add x2, x28, #9, lsl #12                     // 5880
	add x2, x2, #752                             // 5884 &tr
	str x2, [x0, #8]                             // 5888 argument a
	mov x3, #48                                  // 5892
	str x3, [x0, #16]                            // 5896 argument a_len
	add x4, x28, #2048                           // 5900 &sig
	str x4, [x0, #24]                            // 5904 argument b
	str x3, [x0, #32]                            // 5908 argument b_len
	add x28, x28, #13, lsl #12                   // 5912
	add x28, x28, #3696                          // 5916
	bl m_same                                    // 5920
	sub x28, x28, #13, lsl #12                   // 5924
	sub x28, x28, #3696                          // 5928
	// uint8_t same_r_2 = (uint8_t)same_r;   [same_r=x0]
	// out[0] = same_r_2;   [same_r_2=x0]
	strb w0, [x28, #80]                          // 5932 out
	// io->reply(io->ctx, out, 1, out, 0);
	add x0, x28, #13, lsl #12                    // 5936
	add x0, x0, #3696                            // 5940 &next frame
	ldr x1, [x28]                                // 5944 io
	str x1, [x0]                                 // 5948 argument io
	add x1, x28, #80                             // 5952 &out
	str x1, [x0, #8]                             // 5956 argument p
	mov x2, #1                                   // 5960
	str x2, [x0, #16]                            // 5964 argument len
	str x1, [x0, #24]                            // 5968 argument q
	mov x3, #0                                   // 5972
	str x3, [x0, #32]                            // 5976 argument q_len
	add x28, x28, #13, lsl #12                   // 5980
	add x28, x28, #3696                          // 5984
	bl m_out2                                    // 5988
	sub x28, x28, #13, lsl #12                   // 5992
	sub x28, x28, #3696                          // 5996
	mov x0, #0                                   // 6000
	ldr x30, [sp], #16                           // 6004
	ret                                          // 6008
	.fill 4, 1, 0

// same(const uint8_t *a, uint64_t a_len, const uint8_t *b, uint64_t b_len)
// frame of 48 bytes at x28: arguments and saved values from 0
m_same:
	str x30, [sp, #-16]!                         // 6016
	// uint8_t d = 0;
	// for (uint64_t i = 0; i < a_len; i++) {
	mov x0, #0                                   // 6020
	ldr x1, [x28, #16]                           // 6024 a_len
	cmp x1, #0                                   // 6028
	b.ls .L6084                                  // 6032
	mov x27, x0                                  // 6036
	ldr x26, [x28, #8]                           // 6040 a
	ldr x25, [x28, #24]                          // 6044 b
.L6048:
	//   d |= (uint8_t)(a[i] ^ b[i]);   [a=x26 i=x27 b=x25 d=x0]
	ldr b16, [x26, x27]                          // 6048 a
	mov x2, v16.d[0]                             // 6052
	ldr b16, [x25, x27]                          // 6056 b
	mov x3, v16.d[0]                             // 6060
	eor w2, w2, w3                               // 6064
	orr w0, w0, w2                               // 6068
	// }   [i=x27]
	add x27, x27, #1                             // 6072
	cmp x27, x1                                  // 6076
	b.lo .L6048                                  // 6080
.L6084:
	// return (uint8_t)ct_eq32(d, 0);   [d=x0]
	cmp x0, #0                                   // 6084
	cset w0, eq                                  // 6088
	ldr x30, [sp], #16                           // 6092
	ret                                          // 6096
	.fill 12, 1, 0

// fback(uint32_t w[restrict 1536], const uint32_t A[7680], const uint32_t z[1280], const uint32_t c[256], const uint32_t t[1536])
// frame of 6192 bytes at x28: arguments and saved values from 0, y from 48, u from 5168
m_fback:
	str x30, [sp, #-16]!                         // 6112
	eor v0.16b, v0.16b, v0.16b                   // 6116
	add x0, x28, #48                             // 6120 &y
	add x1, x28, #1, lsl #12                     // 6124
	add x1, x1, #2096                            // 6128 &next frame
.L6132:
	str q0, [x0]                                 // 6132 zeros
	add x0, x0, #16                              // 6136
	cmp x0, x1                                   // 6140
	b.lo .L6132                                  // 6144
	// p_vcopy(y, 1280, z, 1280);
	ldr x0, [x28]                                // 6148 io
	str x0, [x28, #6192]                         // 6152 argument io
	add x2, x28, #48                             // 6156 &y
	str x2, [x28, #6200]                         // 6160 argument a
	mov x3, #1280                                // 6164
	str x3, [x28, #6208]                         // 6168 argument a_len
	ldr x4, [x28, #24]                           // 6172 z
	str x4, [x28, #6216]                         // 6176 argument b
	str x3, [x28, #6224]                         // 6180 argument b_len
	add x28, x28, #1, lsl #12                    // 6184
	add x28, x28, #2096                          // 6188
	bl m_vcopy                                   // 6192
	sub x28, x28, #1, lsl #12                    // 6196
	sub x28, x28, #2096                          // 6200
	// for (uint64_t i = 0; i < 5; i++) {
	mov x27, #0                                  // 6204
	ldr x26, [x28]                               // 6208 io
.L6212:
	//   p_forth(y + 256 * i);   [i=x27 io=x26]
	mov x0, #256                                 // 6212
	mul x1, x0, x27                              // 6216
	add x2, x28, #48                             // 6220 &y
	add x1, x2, x1, lsl #2                       // 6224 &y
	str x27, [x28, #24]                          // 6228 i
	str x26, [x28, #6192]                        // 6232 argument io
	str x1, [x28, #6200]                         // 6236 argument a
	add x28, x28, #1, lsl #12                    // 6240
	add x28, x28, #2096                          // 6244
	bl m_forth                                   // 6248
	sub x28, x28, #1, lsl #12                    // 6252
	sub x28, x28, #2096                          // 6256
	// }
	ldr x0, [x28, #24]                           // 6260 i
	add x27, x0, #1                              // 6264
	ldr x26, [x28]                               // 6268 io
	cmp x27, #5                                  // 6272
	b.lo .L6212                                  // 6276
	// for (uint64_t r = 0; r < 6; r++) {
	mov x27, #0                                  // 6280
	ldr x25, [x28, #40]                          // 6284 t
.L6288:
	//   p_vcopy(u, 256, t + 256 * r, 256);   [r=x27 t=x25 io=x26]
	mov x0, #256                                 // 6288
	mul x1, x0, x27                              // 6292
	add x1, x25, x1, lsl #2                      // 6296
	str x27, [x28, #24]                          // 6300 r
	str x26, [x28, #6192]                        // 6304 argument io
	str x0, [x28, #6208]                         // 6308 argument a_len
	str x1, [x28, #6216]                         // 6312 argument b
	str x0, [x28, #6224]                         // 6316 argument b_len
	add x1, x28, #1, lsl #12                     // 6320
	add x1, x1, #1072                            // 6324 &u
	str x1, [x28, #6200]                         // 6328 argument a
	add x28, x28, #1, lsl #12                    // 6332
	add x28, x28, #2096                          // 6336
	bl m_vcopy                                   // 6340
	sub x28, x28, #1, lsl #12                    // 6344
	sub x28, x28, #2096                          // 6348
	//   p_forth(u);
	ldr x0, [x28]                                // 6352 io
	str x0, [x28, #6192]                         // 6356 argument io
	add x1, x28, #1, lsl #12                     // 6360
	add x1, x1, #1072                            // 6364 &u
	str x1, [x28, #6200]                         // 6368 argument a
	add x28, x28, #1, lsl #12                    // 6372
	add x28, x28, #2096                          // 6376
	bl m_forth                                   // 6380
	sub x28, x28, #1, lsl #12                    // 6384
	sub x28, x28, #2096                          // 6388
	//   p_frow(w + 256 * r, A + 1280 * r, y);
	mov x0, #256                                 // 6392
	ldr x1, [x28, #24]                           // 6396 r
	mul x2, x0, x1                               // 6400
	ldr x3, [x28, #8]                            // 6404 w
	add x2, x3, x2, lsl #2                       // 6408
	mov x4, #1280                                // 6412
	mul x5, x4, x1                               // 6416
	ldr x6, [x28, #16]                           // 6420 A
	add x5, x6, x5, lsl #2                       // 6424
	str x2, [x28, #6200]                         // 6428 argument w
	str x5, [x28, #6208]                         // 6432 argument A
	ldr x2, [x28]                                // 6436 io
	str x2, [x28, #6192]                         // 6440 argument io
	add x5, x28, #48                             // 6444 &y
	str x5, [x28, #6216]                         // 6448 argument y
	add x28, x28, #1, lsl #12                    // 6452
	add x28, x28, #2096                          // 6456
	bl m_frow                                    // 6460
	sub x28, x28, #1, lsl #12                    // 6464
	sub x28, x28, #2096                          // 6468
	//   for (uint64_t j = 0; j < 256; j++) {
	mov x26, #0                                  // 6472
	ldr x27, [x28, #24]                          // 6476 r
	ldr x25, [x28, #8]                           // 6480 w
	ldr x24, [x28, #32]                          // 6484 c
	mov x23, #256                                // 6488
	mov x22, #57345                              // 6492
	movk x22, #127, lsl #16                      // 6496
	mov x21, #57343                              // 6500
	movk x21, #64639, lsl #16                    // 6504
	add x20, x28, #1, lsl #12                    // 6508
	add x20, x20, #1072                          // 6512 &u
	mov x19, #65024                              // 6516
	movk x19, #63, lsl #16                       // 6520
	mov x17, #49154                              // 6524
	movk x17, #255, lsl #16                      // 6528
.L6532:
	//     uint32_t mont_r = p_mont((uint64_t)c[j] * u[j]);   [c=x24 j=x26]
	ldr s16, [x24, x26, lsl #2]                  // 6532 c
	mov x0, v16.d[0]                             // 6536
	ldr s16, [x20, x26, lsl #2]                  // 6540 u
	mov x1, v16.d[0]                             // 6544
	mul x0, x0, x1                               // 6548
	//       mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x0]
	mov w1, w0                                   // 6552
	mul w1, w1, w21                              // 6556
	//       mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x1 p=x0]
	mul x1, x1, x22                              // 6560
	add x0, x0, x1                               // 6564
	lsr x0, x0, #32                              // 6568
	//     uint32_t x = w[256 * r + j] + 16760834 - mont_r;   [r=x27 j=x26 w=x25 mont_r=x0]
	mul x1, x23, x27                             // 6572
	add x1, x1, x26                              // 6576
	ldr s16, [x25, x1, lsl #2]                   // 6580 w
	mov x1, v16.d[0]                             // 6584
	add w1, w1, w17                              // 6588
	sub w0, w1, w0                               // 6592
	//     uint32_t mont_r_2 = p_mont((uint64_t)4193792 * x);   [x=x0]
	mul x0, x19, x0                              // 6596
	//       mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x0]
	mov w1, w0                                   // 6600
	mul w1, w1, w21                              // 6604
	//       mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x1 p=x0]
	mul x1, x1, x22                              // 6608
	add x0, x0, x1                               // 6612
	lsr x0, x0, #32                              // 6616
	//     w[256 * r + j] = mont_r_2;   [r=x27 j=x26 w=x25 mont_r_2=x0]
	mul x1, x23, x27                             // 6620
	add x1, x1, x26                              // 6624
	str w0, [x25, x1, lsl #2]                    // 6628 w
	//   }   [j=x26]
	add x26, x26, #1                             // 6632
	cmp x26, #256                                // 6636
	b.lo .L6532                                  // 6640
	//   p_backward(w + 256 * r);   [r=x27 w=x25]
	mul x0, x23, x27                             // 6644
	add x0, x25, x0, lsl #2                      // 6648
	str x0, [x28, #6200]                         // 6652 argument a
	ldr x0, [x28]                                // 6656 io
	str x0, [x28, #6192]                         // 6660 argument io
	add x28, x28, #1, lsl #12                    // 6664
	add x28, x28, #2096                          // 6668
	bl m_backward                                // 6672
	sub x28, x28, #1, lsl #12                    // 6676
	sub x28, x28, #2096                          // 6680
	// }
	ldr x0, [x28, #24]                           // 6684 r
	add x27, x0, #1                              // 6688
	ldr x26, [x28]                               // 6692 io
	ldr x25, [x28, #40]                          // 6696 t
	cmp x27, #6                                  // 6700
	b.lo .L6288                                  // 6704
	mov x0, #0                                   // 6708
	ldr x30, [sp], #16                           // 6712
	ret                                          // 6716
	.fill 16, 1, 0

// unpack10(uint32_t *restrict a, uint64_t a_len, const uint8_t *o, uint64_t o_len)
// frame of 48 bytes at x28: arguments and saved values from 0
m_unpack10:
	str x30, [sp, #-16]!                         // 6736
	// for (uint64_t i = 0, i_end = a_len >> 2; i < i_end; i++) {
	ldr x0, [x28, #16]                           // 6740 a_len
	lsr x0, x0, #2                               // 6744
	cmp x0, #0                                   // 6748
	b.ls .L6892                                  // 6752
	mov x27, #0                                  // 6756
	ldr x26, [x28, #8]                           // 6760 a
	ldr x25, [x28, #24]                          // 6764 o
	mov x24, #4                                  // 6768
	mov x23, #5                                  // 6772
.L6776:
	//   uint32_t x = p_load32(o + 5 * i);   [i=x27 o=x25]
	mul x1, x23, x27                             // 6776
	add x1, x25, x1                              // 6780
	//     load32: return s[0] + ((uint32_t)s[1] << 8) + ((uint32_t)s[2] << 16) + ((uint32_t)s[3] << 24);
	ldr s16, [x1]                                // 6784
	mov x1, v16.d[0]                             // 6788
	//   a[4 * i] = x & 0x3ff;   [i=x27 x=x1 a=x26]
	mul x2, x24, x27                             // 6792
	and w3, w1, #0x3ff                           // 6796
	str w3, [x26, x2, lsl #2]                    // 6800 a
	//   a[4 * i + 1] = (x >> 10) & 0x3ff;   [i=x27 x=x1 a=x26]
	mul x2, x24, x27                             // 6804
	lsr w3, w1, #10                              // 6808
	and w3, w3, #0x3ff                           // 6812
	add x4, x26, #4                              // 6816
	str w3, [x4, x2, lsl #2]                     // 6820
	//   a[4 * i + 2] = (x >> 20) & 0x3ff;   [i=x27 x=x1 a=x26]
	mul x2, x24, x27                             // 6824
	lsr w1, w1, #20                              // 6828
	and w1, w1, #0x3ff                           // 6832
	add x3, x26, #8                              // 6836
	str w1, [x3, x2, lsl #2]                     // 6840
	//   uint32_t load32_r = p_load32(o + (5 * i + 1));   [i=x27 o=x25]
	mul x1, x23, x27                             // 6844
	add x2, x25, #1                              // 6848
	add x1, x2, x1                               // 6852
	//     load32: return s[0] + ((uint32_t)s[1] << 8) + ((uint32_t)s[2] << 16) + ((uint32_t)s[3] << 24);
	ldr s16, [x1]                                // 6856
	mov x1, v16.d[0]                             // 6860
	//   a[4 * i + 3] = load32_r >> 22;   [i=x27 load32_r=x1 a=x26]
	mul x2, x24, x27                             // 6864
	lsr w1, w1, #22                              // 6868
	add x3, x26, #12                             // 6872
	str w1, [x3, x2, lsl #2]                     // 6876
	// }   [i=x27 i_end=x0]
	add x27, x27, #1                             // 6880
	cmp x27, x0                                  // 6884
	b.lo .L6776                                  // 6888
.L6892:
	mov x0, #0                                   // 6892
	ldr x30, [sp], #16                           // 6896
	ret                                          // 6900
	.fill 8, 1, 0

// vin(uint32_t lo, uint32_t hi, const uint32_t *a, uint64_t a_len)
// frame of 48 bytes at x28: arguments and saved values from 0
m_vin:
	str x30, [sp, #-16]!                         // 6912
	// uint64_t ok = 1;
	// for (uint64_t i = 0; i < a_len; i++) {
	mov x0, #1                                   // 6916
	ldr x1, [x28, #32]                           // 6920 a_len
	cmp x1, #0                                   // 6924
	b.ls .L7012                                  // 6928
	str x0, [x28]                                // 6932 =1
	mov x27, #0                                  // 6936
	ldr x26, [x28, #8]                           // 6940 lo
	ldr x25, [x28, #16]                          // 6944 hi
	ldr x24, [x28, #24]                          // 6948 a
.L6952:
	//   if (a[i] < lo || hi <= a[i]) {   [a=x24 i=x27 lo=x26 hi=x25]
	ldr w0, [x24, x27, lsl #2]                   // 6952 a
	cmp x0, x26                                  // 6956
	cset w0, lo                                  // 6960
	ldr w2, [x24, x27, lsl #2]                   // 6964 a
	cmp x25, x2                                  // 6968
	cset w2, ls                                  // 6972
	orr w0, w0, w2                               // 6976
	cmp x0, #0                                   // 6980
	b.eq .L6996                                  // 6984
	//     ok = 0;
	mov x0, #0                                   // 6988
	str x0, [x28]                                // 6992 =0
.L6996:
	// }   [i=x27]
	add x27, x27, #1                             // 6996
	cmp x27, x1                                  // 7000
	b.lo .L6952                                  // 7004
	ldr x0, [x28]                                // 7008 ok
.L7012:
	// return ok;
	ldr x30, [sp], #16                           // 7012
	ret                                          // 7016
	.fill 4, 1, 0

// unhint(uint8_t h[restrict 1536], const uint8_t y[61])
// frame of 32 bytes at x28: arguments and saved values from 0
m_unhint:
	str x30, [sp, #-16]!                         // 7024
	// p_bzero(h, 1536);
	ldr x0, [x28]                                // 7028 io
	str x0, [x28, #32]                           // 7032 argument io
	ldr x0, [x28, #8]                            // 7036 h
	str x0, [x28, #40]                           // 7040 argument a
	mov x1, #1536                                // 7044
	str x1, [x28, #48]                           // 7048 argument a_len
	add x28, x28, #32                            // 7052
	bl m_bzero                                   // 7056
	sub x28, x28, #32                            // 7060
	// uint64_t ok = 1;
	// uint64_t a = 0;
	// for (uint64_t i = 0; i < 6; i++) {
	mov x27, #1                                  // 7064
	mov x26, #0                                  // 7068
	mov x25, x26                                 // 7072
	ldr x24, [x28, #8]                           // 7076 h
	ldr x23, [x28, #16]                          // 7080 y
	mov x22, #256                                // 7084
	mov x21, x27                                 // 7088
.L7092:
	//   uint64_t e = y[55 + i];   [y=x23 i=x25]
	add x0, x23, #55                             // 7092
	ldrb w0, [x0, x25]                           // 7096
	//   if (e < a || 55 < e) {   [e=x0 a=x26]
	cmp x0, x26                                  // 7100
	cset w1, lo                                  // 7104
	cmp x0, #55                                  // 7108
	cset w2, hi                                  // 7112
	orr w1, w1, w2                               // 7116
	cmp x1, #0                                   // 7120
	b.eq .L7132                                  // 7124
	//     ok = 0;
	mov x27, #0                                  // 7128
.L7132:
	//   if (ok == 1) {   [ok=x27]
	cmp x27, #1                                  // 7132
	b.ne .L7216                                  // 7136
	//     for (uint64_t j = a, j_end = e; j < j_end; j++) {   [e=x0 a=x26]
	cmp x26, x0                                  // 7140
	b.hs .L7212                                  // 7144
	mov x20, x26                                 // 7148
.L7152:
	//       if (a < j) {   [a=x20 j=x26]
	cmp x20, x26                                 // 7152
	b.hs .L7184                                  // 7156
	//         if (y[j] <= y[j - 1]) {   [y=x23 j=x26]
	ldrb w1, [x23, x26]                          // 7160 y
	sub x2, x26, #1                              // 7164
	ldrb w2, [x23, x2]                           // 7168 y
	cmp x1, x2                                   // 7172
	b.hi .L7184                                  // 7176
	//           ok = 0;
	mov x27, #0                                  // 7180
.L7184:
	//       h[256 * i + y[j]] = 1;   [i=x25 y=x23 j=x26 h=x24]
	mul x1, x22, x25                             // 7184
	ldrb w2, [x23, x26]                          // 7188 y
	add x1, x1, x2                               // 7192
	strb w21, [x24, x1]                          // 7196 h
	//     }   [j=x26 j_end=x0]
	add x26, x26, #1                             // 7200
	cmp x26, x0                                  // 7204
	b.lo .L7152                                  // 7208
.L7212:
	//     a = e;   [e=x0]
	mov x26, x0                                  // 7212
.L7216:
	// }   [i=x25]
	add x25, x25, #1                             // 7216
	cmp x25, #6                                  // 7220
	b.lo .L7092                                  // 7224
	// for (uint64_t j = a; j < 55; j++) {   [a=x26]
	cmp x26, #55                                 // 7228
	b.hs .L7264                                  // 7232
.L7236:
	//   if (y[j] != 0) {   [y=x23 j=x26]
	ldrb w0, [x23, x26]                          // 7236 y
	cmp x0, #0                                   // 7240
	b.eq .L7252                                  // 7244
	//     ok = 0;
	mov x27, #0                                  // 7248
.L7252:
	// }   [j=x26]
	add x26, x26, #1                             // 7252
	cmp x26, #55                                 // 7256
	b.lo .L7236                                  // 7260
.L7264:
	// return ok;
	mov x0, x27                                  // 7264
	ldr x30, [sp], #16                           // 7268
	ret                                          // 7272
	.fill 4, 1, 0

// signing(const mldsa_io *io, uint64_t quick, uint8_t sig[3309], const uint8_t sk[4032], const uint8_t mu[64], const uint8_t rnd[32])
// frame of 43152 bytes at x28: arguments and saved values from 0, rho from 48, seed from 80, A from 144, s from 30864, t from 37008
m_signing:
	str x30, [sp, #-16]!                         // 7280
	eor v0.16b, v0.16b, v0.16b                   // 7284
	add x0, x28, #48                             // 7288 &rho
	add x1, x28, #10, lsl #12                    // 7292
	add x1, x1, #2192                            // 7296 &next frame
.L7300:
	str q0, [x0]                                 // 7300 zeros
	add x0, x0, #16                              // 7304
	cmp x0, x1                                   // 7308
	b.lo .L7300                                  // 7312
	// reveal(io, rho, sk, 32);
	mov x27, #0                                  // 7316
	ldr x26, [x28, #24]                          // 7320 sk
	add x25, x28, #48                            // 7324 &rho
.L7328:
	ldr b16, [x26, x27]                          // 7328 sk
	mov x0, v16.d[0]                             // 7332
	strb w0, [x25, x27]                          // 7336 rho
	add x27, x27, #1                             // 7340
	cmp x27, #32                                 // 7344
	b.lo .L7328                                  // 7348
	add x0, x28, #10, lsl #12                    // 7352
	add x0, x0, #2192                            // 7356 &next frame
	str x25, [x0, #8]                            // 7360 argument p
	ldr x1, [x28]                                // 7364 io
	str x1, [x0]                                 // 7368 argument io
	mov x2, #32                                  // 7372
	str x2, [x0, #16]                            // 7376 argument len
	mov x3, #1                                   // 7380
	str x3, [x0, #24]                            // 7384 argument word
	add x28, x28, #10, lsl #12                   // 7388
	add x28, x28, #2192                          // 7392
	bl m_out1                                    // 7396
	sub x28, x28, #10, lsl #12                   // 7400
	sub x28, x28, #2192                          // 7404
	// uint64_t v = 2;
	// uint64_t ok = p_expand(A, rho);
	add x0, x28, #10, lsl #12                    // 7408
	add x0, x0, #2192                            // 7412 &next frame
	ldr x1, [x28]                                // 7416 io
	str x1, [x0]                                 // 7420 argument io
	add x2, x28, #144                            // 7424 &A
	str x2, [x0, #8]                             // 7428 argument A
	add x3, x28, #48                             // 7432 &rho
	str x3, [x0, #16]                            // 7436 argument rho
	add x28, x28, #10, lsl #12                   // 7440
	add x28, x28, #2192                          // 7444
	bl m_expand                                  // 7448
	sub x28, x28, #10, lsl #12                   // 7452
	sub x28, x28, #2192                          // 7456
	// if (ok == 1) {   [ok=x0]
	mov x1, #2                                   // 7460
	cmp x0, #1                                   // 7464
	b.ne .L8100                                  // 7468
	//   p_shake256_3(sk + 32, 32, rnd, 32, mu, 64, seed, 64);
	ldr x0, [x28, #24]                           // 7472 sk
	add x2, x0, #32                              // 7476
	add x3, x28, #10, lsl #12                    // 7480
	add x3, x3, #2192                            // 7484 &next frame
	str x2, [x3, #8]                             // 7488 argument m0
	ldr x2, [x28]                                // 7492 io
	str x2, [x3]                                 // 7496 argument io
	mov x4, #32                                  // 7500
	str x4, [x3, #16]                            // 7504 argument m0_len
	ldr x5, [x28, #40]                           // 7508 rnd
	str x5, [x3, #24]                            // 7512 argument m1
	str x4, [x3, #32]                            // 7516 argument m1_len
	ldr x5, [x28, #32]                           // 7520 mu
	str x5, [x3, #40]                            // 7524 argument m2
	mov x6, #64                                  // 7528
	str x6, [x3, #48]                            // 7532 argument m2_len
	add x7, x28, #80                             // 7536 &seed
	str x7, [x3, #56]                            // 7540 argument out
	str x6, [x3, #64]                            // 7544 argument out_len
	add x28, x28, #10, lsl #12                   // 7548
	add x28, x28, #2192                          // 7552
	bl m_shake256_3                              // 7556
	sub x28, x28, #10, lsl #12                   // 7560
	sub x28, x28, #2192                          // 7564
	//   p_secrets(s, sk + 128);
	ldr x0, [x28, #24]                           // 7568 sk
	add x1, x0, #128                             // 7572
	add x2, x28, #10, lsl #12                    // 7576
	add x2, x2, #2192                            // 7580 &next frame
	str x1, [x2, #16]                            // 7584 argument x
	ldr x1, [x28]                                // 7588 io
	str x1, [x2]                                 // 7592 argument io
	add x3, x28, #7, lsl #12                     // 7596
	add x3, x3, #2192                            // 7600 &s
	str x3, [x2, #8]                             // 7604 argument s
	add x28, x28, #10, lsl #12                   // 7608
	add x28, x28, #2192                          // 7612
	bl m_secrets                                 // 7616
	sub x28, x28, #10, lsl #12                   // 7620
	sub x28, x28, #2192                          // 7624
	//   p_unpack13(t, 1536, sk + 1536, 2496);
	ldr x0, [x28, #24]                           // 7628 sk
	add x0, x0, #1536                            // 7632
	add x1, x28, #10, lsl #12                    // 7636
	add x1, x1, #2192                            // 7640 &next frame
	str x0, [x1, #24]                            // 7644 argument o
	ldr x0, [x28]                                // 7648 io
	str x0, [x1]                                 // 7652 argument io
	add x2, x28, #9, lsl #12                     // 7656
	add x2, x2, #144                             // 7660 &t
	str x2, [x1, #8]                             // 7664 argument a
	mov x3, #1536                                // 7668
	str x3, [x1, #16]                            // 7672 argument a_len
	mov x4, #2496                                // 7676
	str x4, [x1, #32]                            // 7680 argument o_len
	add x28, x28, #10, lsl #12                   // 7684
	add x28, x28, #2192                          // 7688
	bl m_unpack13                                // 7692
	sub x28, x28, #10, lsl #12                   // 7696
	sub x28, x28, #2192                          // 7700
	//   p_ffrom(4096, t, 1536);
	add x0, x28, #10, lsl #12                    // 7704
	add x0, x0, #2192                            // 7708 &next frame
	ldr x1, [x28]                                // 7712 io
	str x1, [x0]                                 // 7716 argument io
	mov x2, #4096                                // 7720
	str x2, [x0, #8]                             // 7724 argument x
	add x3, x28, #9, lsl #12                     // 7728
	add x3, x3, #144                             // 7732 &t
	str x3, [x0, #16]                            // 7736 argument a
	mov x4, #1536                                // 7740
	str x4, [x0, #24]                            // 7744 argument a_len
	add x28, x28, #10, lsl #12                   // 7748
	add x28, x28, #2192                          // 7752
	bl m_ffrom                                   // 7756
	sub x28, x28, #10, lsl #12                   // 7760
	sub x28, x28, #2192                          // 7764
	//   p_fntts(t, 1536);
	add x0, x28, #10, lsl #12                    // 7768
	add x0, x0, #2192                            // 7772 &next frame
	ldr x1, [x28]                                // 7776 io
	str x1, [x0]                                 // 7780 argument io
	add x2, x28, #9, lsl #12                     // 7784
	add x2, x2, #144                             // 7788 &t
	str x2, [x0, #8]                             // 7792 argument a
	mov x3, #1536                                // 7796
	str x3, [x0, #16]                            // 7800 argument a_len
	add x28, x28, #10, lsl #12                   // 7804
	add x28, x28, #2192                          // 7808
	bl m_fntts                                   // 7812
	sub x28, x28, #10, lsl #12                   // 7816
	sub x28, x28, #2192                          // 7820
	//   v = 0;
	//   for (uint64_t i = 0; i < 1024; i++) {
	mov x27, #0                                  // 7824
	mov x26, x27                                 // 7828
	ldr x25, [x28]                               // 7832 io
	ldr x24, [x28, #8]                           // 7836 quick
	ldr x23, [x28, #16]                          // 7840 sig
	ldr x22, [x28, #32]                          // 7844 mu
.L7848:
	//     if (v == 0) {   [v=x27]
	cmp x27, #0                                  // 7848
	b.ne .L8084                                  // 7852
	//       if (quick == 1) {   [quick=x24]
	cmp x24, #1                                  // 7856
	b.ne .L7964                                  // 7860
	//         v = p_quick_pass(io, 5 * i, sig, A, s, t, mu, seed);   [i=x26 sig=x23 mu=x22 io=x25]
	mov x0, #5                                   // 7864
	mul x1, x0, x26                              // 7868
	str x26, [x28, #24]                          // 7872 i
	add x2, x28, #10, lsl #12                    // 7876
	add x2, x2, #2192                            // 7880 &next frame
	str x25, [x2]                                // 7884 argument io
	str x1, [x2, #8]                             // 7888 argument k
	str x23, [x2, #16]                           // 7892 argument sig
	str x22, [x2, #48]                           // 7896 argument mu
	add x1, x28, #144                            // 7900 &A
	str x1, [x2, #24]                            // 7904 argument A
	add x3, x28, #7, lsl #12                     // 7908
	add x3, x3, #2192                            // 7912 &s
	str x3, [x2, #32]                            // 7916 argument s
	add x4, x28, #9, lsl #12                     // 7920
	add x4, x4, #144                             // 7924 &t
	str x4, [x2, #40]                            // 7928 argument t
	add x5, x28, #80                             // 7932 &seed
	str x5, [x2, #56]                            // 7936 argument rho
	add x28, x28, #10, lsl #12                   // 7940
	add x28, x28, #2192                          // 7944
	bl m_quick_pass                              // 7948
	sub x28, x28, #10, lsl #12                   // 7952
	sub x28, x28, #2192                          // 7956
	b .L8060                                     // 7960
.L7964:
	//       } else {
	//         v = p_quiet_pass(io, 5 * i, sig, A, s, t, mu, seed);   [i=x26 sig=x23 mu=x22 io=x25]
	mov x0, #5                                   // 7964
	mul x1, x0, x26                              // 7968
	str x26, [x28, #24]                          // 7972 i
	add x2, x28, #10, lsl #12                    // 7976
	add x2, x2, #2192                            // 7980 &next frame
	str x25, [x2]                                // 7984 argument io
	str x1, [x2, #8]                             // 7988 argument k
	str x23, [x2, #16]                           // 7992 argument sig
	str x22, [x2, #48]                           // 7996 argument mu
	add x1, x28, #144                            // 8000 &A
	str x1, [x2, #24]                            // 8004 argument A
	add x3, x28, #7, lsl #12                     // 8008
	add x3, x3, #2192                            // 8012 &s
	str x3, [x2, #32]                            // 8016 argument s
	add x4, x28, #9, lsl #12                     // 8020
	add x4, x4, #144                             // 8024 &t
	str x4, [x2, #40]                            // 8028 argument t
	add x5, x28, #80                             // 8032 &seed
	str x5, [x2, #56]                            // 8036 argument rho
	add x28, x28, #10, lsl #12                   // 8040
	add x28, x28, #2192                          // 8044
	bl m_quiet_pass                              // 8048
	sub x28, x28, #10, lsl #12                   // 8052
	sub x28, x28, #2192                          // 8056
.L8060:
	ldr x25, [x28]                               // 8060 io
	ldr x24, [x28, #8]                           // 8064 quick
	mov x27, x0                                  // 8068
	ldr x23, [x28, #16]                          // 8072 sig
	ldr x22, [x28, #32]                          // 8076 mu
	ldr x26, [x28, #24]                          // 8080 i
.L8084:
	//   }   [i=x26]
	add x26, x26, #1                             // 8084
	cmp x26, #1024                               // 8088
	b.lo .L7848                                  // 8092
	mov x1, x27                                  // 8096
.L8100:
	// return v & 1;   [v=x1]
	and x0, x1, #0x1                             // 8100
	ldr x30, [sp], #16                           // 8104
	ret                                          // 8108
	.fill 16, 1, 0

// quiet_pass(const mldsa_io *io, uint64_t k, uint8_t sig[3309], const uint32_t A[7680], const uint32_t s[1536], const uint32_t t[1536], const uint8_t mu[64], const uint8_t rho[64])
// frame of 20096 bytes at x28: arguments and saved values from 0, scratch from 64, ct from 80, c from 128, z from 1152, w from 6272, h from 12416, p from 13952
m_quiet_pass:
	str x30, [sp, #-16]!                         // 8128
	eor v0.16b, v0.16b, v0.16b                   // 8132
	add x0, x28, #64                             // 8136 &scratch
	add x1, x28, #4, lsl #12                     // 8140
	add x1, x1, #3712                            // 8144 &next frame
.L8148:
	str q0, [x0]                                 // 8148 zeros
	add x0, x0, #16                              // 8152
	cmp x0, x1                                   // 8156
	b.lo .L8148                                  // 8160
	// p_commit_to(k, ct, z, w, A, mu, rho);
	ldr x0, [x28]                                // 8164 io
	str x0, [x28, #20096]                        // 8168 argument io
	ldr x2, [x28, #8]                            // 8172 k
	str x2, [x28, #20104]                        // 8176 argument k
	add x2, x28, #80                             // 8180 &ct
	str x2, [x28, #20112]                        // 8184 argument ct
	add x3, x28, #1152                           // 8188 &z
	str x3, [x28, #20120]                        // 8192 argument y
	add x4, x28, #1, lsl #12                     // 8196
	add x4, x4, #2176                            // 8200 &w
	str x4, [x28, #20128]                        // 8204 argument w
	ldr x5, [x28, #24]                           // 8208 A
	str x5, [x28, #20136]                        // 8212 argument A
	ldr x5, [x28, #48]                           // 8216 mu
	str x5, [x28, #20144]                        // 8220 argument mu
	ldr x5, [x28, #56]                           // 8224 rho
	str x5, [x28, #20152]                        // 8228 argument rho
	add x28, x28, #4, lsl #12                    // 8232
	add x28, x28, #3712                          // 8236
	bl m_commit_to                               // 8240
	sub x28, x28, #4, lsl #12                    // 8244
	sub x28, x28, #3712                          // 8248
	// uint32_t full = p_hidden_ball(c, ct);
	ldr x0, [x28]                                // 8252 io
	str x0, [x28, #20096]                        // 8256 argument io
	add x1, x28, #128                            // 8260 &c
	str x1, [x28, #20104]                        // 8264 argument c
	add x2, x28, #80                             // 8268 &ct
	str x2, [x28, #20112]                        // 8272 argument ct
	add x28, x28, #4, lsl #12                    // 8276
	add x28, x28, #3712                          // 8280
	bl m_hidden_ball                             // 8284
	sub x28, x28, #4, lsl #12                    // 8288
	sub x28, x28, #3712                          // 8292
	// uint32_t f = p_lows_joint(w, p, s, c);
	str x0, [x28, #8]                            // 8296 full
	ldr x1, [x28]                                // 8300 io
	str x1, [x28, #20096]                        // 8304 argument io
	add x2, x28, #1, lsl #12                     // 8308
	add x2, x2, #2176                            // 8312 &w
	str x2, [x28, #20104]                        // 8316 argument w
	add x3, x28, #3, lsl #12                     // 8320
	add x3, x3, #1664                            // 8324 &p
	str x3, [x28, #20112]                        // 8328 argument v
	ldr x4, [x28, #32]                           // 8332 s
	str x4, [x28, #20120]                        // 8336 argument s
	add x4, x28, #128                            // 8340 &c
	str x4, [x28, #20128]                        // 8344 argument c
	add x28, x28, #4, lsl #12                    // 8348
	add x28, x28, #3712                          // 8352
	bl m_lows_joint                              // 8356
	sub x28, x28, #4, lsl #12                    // 8360
	sub x28, x28, #3712                          // 8364
	// uint32_t g = p_answer_joint(z, p);
	str x0, [x28, #24]                           // 8368 f
	ldr x1, [x28]                                // 8372 io
	str x1, [x28, #20096]                        // 8376 argument io
	add x2, x28, #1152                           // 8380 &z
	str x2, [x28, #20104]                        // 8384 argument z
	add x3, x28, #3, lsl #12                     // 8388
	add x3, x3, #1664                            // 8392 &p
	str x3, [x28, #20112]                        // 8396 argument v
	add x28, x28, #4, lsl #12                    // 8400
	add x28, x28, #3712                          // 8404
	bl m_answer_joint                            // 8408
	sub x28, x28, #4, lsl #12                    // 8412
	sub x28, x28, #3712                          // 8416
	// uint32_t e = p_hinted(h, w, t, c);
	str x0, [x28, #32]                           // 8420 g
	ldr x1, [x28]                                // 8424 io
	str x1, [x28, #20096]                        // 8428 argument io
	add x2, x28, #3, lsl #12                     // 8432
	add x2, x2, #128                             // 8436 &h
	str x2, [x28, #20104]                        // 8440 argument h
	add x3, x28, #1, lsl #12                     // 8444
	add x3, x3, #2176                            // 8448 &w
	str x3, [x28, #20112]                        // 8452 argument r
	ldr x4, [x28, #40]                           // 8456 t
	str x4, [x28, #20120]                        // 8460 argument t
	add x4, x28, #128                            // 8464 &c
	str x4, [x28, #20128]                        // 8468 argument c
	add x28, x28, #4, lsl #12                    // 8472
	add x28, x28, #3712                          // 8476
	bl m_hinted                                  // 8480
	sub x28, x28, #4, lsl #12                    // 8484
	sub x28, x28, #3712                          // 8488
	// uint32_t u = (full & (1 - (f | g | e))) + 2 * (1 - full);   [e=x0]
	ldr x1, [x28, #24]                           // 8492 f
	ldr x2, [x28, #32]                           // 8496 g
	orr w1, w1, w2                               // 8500
	orr w0, w1, w0                               // 8504
	mov x1, #1                                   // 8508
	sub w0, w1, w0                               // 8512
	ldr x2, [x28, #8]                            // 8516 full
	and w0, w2, w0                               // 8520
	sub w2, w1, w2                               // 8524
	mov x3, #2                                   // 8528
	mul w2, w3, w2                               // 8532
	add w0, w0, w2                               // 8536
	// uint64_t v = (uint64_t)reveal64(io, u);   [u=x0]
	str x0, [x28, #64]                           // 8540 scratch
	ldr x0, [x28]                                // 8544 io
	str x0, [x28, #20096]                        // 8548 argument io
	add x2, x28, #64                             // 8552 &scratch
	str x2, [x28, #20104]                        // 8556 argument p
	mov x4, #8                                   // 8560
	str x4, [x28, #20112]                        // 8564 argument len
	str x4, [x28, #20120]                        // 8568 argument word
	add x28, x28, #4, lsl #12                    // 8572
	add x28, x28, #3712                          // 8576
	bl m_out1                                    // 8580
	sub x28, x28, #4, lsl #12                    // 8584
	sub x28, x28, #3712                          // 8588
	ldr x0, [x28, #64]                           // 8592 scratch
	// if (v == 1) {   [v=x0]
	cmp x0, #1                                   // 8596
	b.ne .L8752                                  // 8600
	//   reveal(io, sig, ct, 48);
	mov x27, #0                                  // 8604
	ldr x26, [x28, #16]                          // 8608 sig
	add x25, x28, #80                            // 8612 &ct
.L8616:
	ldr b16, [x25, x27]                          // 8616 ct
	mov x1, v16.d[0]                             // 8620
	strb w1, [x26, x27]                          // 8624 sig
	add x27, x27, #1                             // 8628
	cmp x27, #48                                 // 8632
	b.lo .L8616                                  // 8636
	str x0, [x28, #8]                            // 8640 v
	str x26, [x28, #20104]                       // 8644 argument p
	ldr x1, [x28]                                // 8648 io
	str x1, [x28, #20096]                        // 8652 argument io
	mov x2, #48                                  // 8656
	str x2, [x28, #20112]                        // 8660 argument len
	mov x3, #1                                   // 8664
	str x3, [x28, #20120]                        // 8668 argument word
	add x28, x28, #4, lsl #12                    // 8672
	add x28, x28, #3712                          // 8676
	bl m_out1                                    // 8680
	sub x28, x28, #4, lsl #12                    // 8684
	sub x28, x28, #3712                          // 8688
	//   p_finish(io, sig, z, h);
	ldr x0, [x28]                                // 8692 io
	str x0, [x28, #20096]                        // 8696 argument io
	ldr x0, [x28, #16]                           // 8700 sig
	str x0, [x28, #20104]                        // 8704 argument sig
	add x0, x28, #1152                           // 8708 &z
	str x0, [x28, #20112]                        // 8712 argument z
	add x1, x28, #3, lsl #12                     // 8716
	add x1, x1, #128                             // 8720 &h
	str x1, [x28, #20120]                        // 8724 argument h
	add x28, x28, #4, lsl #12                    // 8728
	add x28, x28, #3712                          // 8732
	bl m_finish                                  // 8736
	sub x28, x28, #4, lsl #12                    // 8740
	sub x28, x28, #3712                          // 8744
	ldr x0, [x28, #8]                            // 8748 v
.L8752:
	// return v;
	ldr x30, [sp], #16                           // 8752
	ret                                          // 8756
	.fill 8, 1, 0

// hidden_ball(uint32_t c[restrict 256], const uint8_t ct[48])
// frame of 1456 bytes at x28: arguments and saved values from 0, s from 48, pos from 304, d from 432, r from 944
m_hidden_ball:
	str x30, [sp, #-16]!                         // 8768
	eor v0.16b, v0.16b, v0.16b                   // 8772
	add x0, x28, #48                             // 8776 &s
	add x1, x28, #1456                           // 8780 &next frame
.L8784:
	str q0, [x0]                                 // 8784 zeros
	add x0, x0, #16                              // 8788
	cmp x0, x1                                   // 8792
	b.lo .L8784                                  // 8796
	// p_shake256_1(ct, 48, s, 256);
	ldr x0, [x28]                                // 8800 io
	str x0, [x28, #1456]                         // 8804 argument io
	ldr x2, [x28, #16]                           // 8808 ct
	str x2, [x28, #1464]                         // 8812 argument m0
	mov x2, #48                                  // 8816
	str x2, [x28, #1472]                         // 8820 argument m0_len
	add x3, x28, #48                             // 8824 &s
	str x3, [x28, #1480]                         // 8828 argument out
	mov x4, #256                                 // 8832
	str x4, [x28, #1488]                         // 8836 argument out_len
	add x28, x28, #1456                          // 8840
	bl m_shake256_1                              // 8844
	sub x28, x28, #1456                          // 8848
	// for (uint64_t k = 0; k < 256; k++) {
	mov x27, #0                                  // 8852
	add x26, x28, #944                           // 8856 &r
.L8860:
	//   r[k] = (uint16_t)k;   [k=x27]
	strh w27, [x26, x27, lsl #1]                 // 8860 r
	// }   [k=x27]
	add x27, x27, #1                             // 8864
	cmp x27, #256                                // 8868
	b.lo .L8860                                  // 8872
	// p_fplaces(pos, s, r);
	str x26, [x28, #1480]                        // 8876 argument r
	ldr x0, [x28]                                // 8880 io
	str x0, [x28, #1456]                         // 8884 argument io
	add x1, x28, #304                            // 8888 &pos
	str x1, [x28, #1464]                         // 8892 argument pos
	add x2, x28, #48                             // 8896 &s
	str x2, [x28, #1472]                         // 8900 argument s
	add x28, x28, #1456                          // 8904
	bl m_fplaces                                 // 8908
	sub x28, x28, #1456                          // 8912
	// uint64_t signs = p_load64(s);
	//   load64: uint32_t load32_r = p_load32(s);
	//   load64: uint32_t load32_r_2 = p_load32(s + 4);
	//   load64: return load32_r + ((uint64_t)load32_r_2 << 32);
	ldr x0, [x28, #48]                           // 8916 s
	// for (uint64_t i = 0; i < 49; i++) {
	str x0, [x28, #16]                           // 8920 signs
	mov x27, #0                                  // 8924
	ldr x26, [x28]                               // 8928 io
.L8932:
	//   uint16_t j = pos[i];   [i=x27]
	add x0, x28, #304                            // 8932 &pos
	ldr h16, [x0, x27, lsl #1]                   // 8936 pos
	mov x1, v16.d[0]                             // 8940
	//   uint16_t pick16_r = p_pick16(j, d, r);   [io=x26 j=x1]
	str x1, [x28, #24]                           // 8944 j
	str x27, [x28, #32]                          // 8948 i
	str x26, [x28, #1456]                        // 8952 argument io
	str x1, [x28, #1464]                         // 8956 argument j
	add x2, x28, #432                            // 8960 &d
	str x2, [x28, #1472]                         // 8964 argument d
	add x3, x28, #944                            // 8968 &r
	str x3, [x28, #1480]                         // 8972 argument r
	add x28, x28, #1456                          // 8976
	bl m_pick16                                  // 8980
	sub x28, x28, #1456                          // 8984
	//   d[207 + i] = pick16_r;   [pick16_r=x0]
	add x1, x28, #846                            // 8988 &d+414
	ldr x2, [x28, #32]                           // 8992 i
	strh w0, [x1, x2, lsl #1]                    // 8996 d+414
	//   p_put16(j, (uint16_t)(1 + ((signs >> i) & 1)), d, r);   [i=x2]
	ldr x0, [x28, #16]                           // 9000 signs
	lsr x3, x0, x2                               // 9004
	and x3, x3, #0x1                             // 9008
	add x3, x3, #1                               // 9012
	str x3, [x28, #1472]                         // 9016 argument v
	ldr x3, [x28]                                // 9020 io
	str x3, [x28, #1456]                         // 9024 argument io
	ldr x4, [x28, #24]                           // 9028 j
	str x4, [x28, #1464]                         // 9032 argument j
	add x4, x28, #432                            // 9036 &d
	str x4, [x28, #1480]                         // 9040 argument d
	add x5, x28, #944                            // 9044 &r
	str x5, [x28, #1488]                         // 9048 argument r
	add x28, x28, #1456                          // 9052
	bl m_put16                                   // 9056
	sub x28, x28, #1456                          // 9060
	// }
	ldr x0, [x28, #32]                           // 9064 i
	add x27, x0, #1                              // 9068
	ldr x26, [x28]                               // 9072 io
	cmp x27, #49                                 // 9076
	b.lo .L8932                                  // 9080
	// for (uint64_t k = 0; k < 256; k++) {
	mov x27, #0                                  // 9084
	ldr x25, [x28, #8]                           // 9088 c
	add x24, x28, #432                           // 9092 &d
	mov x23, #57344                              // 9096
	movk x23, #127, lsl #16                      // 9100
.L9104:
	//   c[k] = (d[k] & 1) + (uint32_t)8380416 * (d[k] >> 1);   [k=x27 c=x25]
	ldr h16, [x24, x27, lsl #1]                  // 9104 d
	mov x0, v16.d[0]                             // 9108
	and w0, w0, #0x1                             // 9112
	ldr h16, [x24, x27, lsl #1]                  // 9116 d
	mov x1, v16.d[0]                             // 9120
	lsr w1, w1, #1                               // 9124
	mul w1, w23, w1                              // 9128
	add w0, w0, w1                               // 9132
	str w0, [x25, x27, lsl #2]                   // 9136 c
	// }   [k=x27]
	add x27, x27, #1                             // 9140
	cmp x27, #256                                // 9144
	b.lo .L9104                                  // 9148
	// p_fntt(c);   [c=x25 io=x26]
	str x26, [x28, #1456]                        // 9152 argument io
	str x25, [x28, #1464]                        // 9156 argument a
	add x28, x28, #1456                          // 9160
	bl m_fntt                                    // 9164
	sub x28, x28, #1456                          // 9168
	// return (uint32_t)1 - (pos[48] >> 8);
	ldr h16, [x28, #400]                         // 9172 pos+96
	mov x0, v16.d[0]                             // 9176
	lsr w0, w0, #8                               // 9180
	mov x1, #1                                   // 9184
	sub w0, w1, w0                               // 9188
	ldr x30, [sp], #16                           // 9192
	ret                                          // 9196
	.fill 16, 1, 0

// put16(uint16_t j, uint16_t v, uint16_t d[restrict 256], const uint16_t r[256])
// frame of 48 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_put16:
	str x30, [sp, #-16]!                         // 9216
	// for (uint64_t k = 0; k < 256; k++) {
	//   d[k] ^= (uint16_t)((d[k] ^ v) & ((uint16_t)((r[k] ^ j) - 1) >> 9));
	// }
	ldr x0, [x28, #16]                           // 9220 v
	mov x1, #1                                   // 9224
	movk x1, #1, lsl #16                         // 9228
	mul w0, w0, w1                               // 9232
	dup v0.4s, w0                                // 9236
	ldr x0, [x28, #8]                            // 9240 j
	mul w0, w0, w1                               // 9244
	dup v1.4s, w0                                // 9248
	dup v2.4s, w1                                // 9252
	mov x27, #0                                  // 9256
	ldr x26, [x28, #24]                          // 9260 d
	ldr x25, [x28, #32]                          // 9264 r
.L9268:
	add x0, x26, x27, lsl #1                     // 9268
	ldr q3, [x0]                                 // 9272
	add x0, x26, x27, lsl #1                     // 9276
	ldr q4, [x0]                                 // 9280
	eor v4.16b, v4.16b, v0.16b                   // 9284
	add x0, x25, x27, lsl #1                     // 9288
	ldr q5, [x0]                                 // 9292
	eor v5.16b, v5.16b, v1.16b                   // 9296
	sub v5.8h, v5.8h, v2.8h                      // 9300
	ushr v5.8h, v5.8h, #9                        // 9304
	and v4.16b, v4.16b, v5.16b                   // 9308
	eor v3.16b, v3.16b, v4.16b                   // 9312
	add x0, x26, x27, lsl #1                     // 9316
	str q3, [x0]                                 // 9320
	add x27, x27, #8                             // 9324
	cmp x27, #256                                // 9328
	b.lo .L9268                                  // 9332
	mov x0, #0                                   // 9336
	ldr x30, [sp], #16                           // 9340
	ret                                          // 9344
	.fill 12, 1, 0

// pick16(uint16_t j, const uint16_t d[256], const uint16_t r[256])
// frame of 48 bytes at x28: arguments and saved values from 0, scratch from 32; loops work on 128 bits at a time
m_pick16:
	str x30, [sp, #-16]!                         // 9360
	// uint16_t old = 0;
	// for (uint64_t k = 0; k < 256; k++) {
	//   old += (uint16_t)(d[k] & ((uint16_t)((r[k] ^ j) - 1) >> 9));
	// }
	// return old;
	eor v0.16b, v0.16b, v0.16b                   // 9364
	add x0, x28, #32                             // 9368 &scratch
	add x1, x28, #48                             // 9372 &next frame
.L9376:
	str q0, [x0]                                 // 9376 zeros
	add x0, x0, #16                              // 9380
	cmp x0, x1                                   // 9384
	b.lo .L9376                                  // 9388
	ldr x0, [x28, #8]                            // 9392 j
	mov x2, #1                                   // 9396
	movk x2, #1, lsl #16                         // 9400
	mul w0, w0, w2                               // 9404
	dup v1.4s, w0                                // 9408
	dup v2.4s, w2                                // 9412
	mov x27, #0                                  // 9416
	ldr x26, [x28, #16]                          // 9420 d
	ldr x25, [x28, #24]                          // 9424 r
.L9428:
	add x0, x26, x27, lsl #1                     // 9428
	ldr q3, [x0]                                 // 9432
	add x0, x25, x27, lsl #1                     // 9436
	ldr q4, [x0]                                 // 9440
	eor v4.16b, v4.16b, v1.16b                   // 9444
	sub v4.8h, v4.8h, v2.8h                      // 9448
	ushr v4.8h, v4.8h, #9                        // 9452
	and v3.16b, v3.16b, v4.16b                   // 9456
	add v0.8h, v0.8h, v3.8h                      // 9460
	add x27, x27, #8                             // 9464
	cmp x27, #256                                // 9468
	b.lo .L9428                                  // 9472
	str q0, [x28, #32]                           // 9476 scratch
	ldr h16, [x28, #32]                          // 9480 scratch
	mov x0, v16.d[0]                             // 9484
	add x0, x0, #0                               // 9488
	ldr h16, [x28, #34]                          // 9492 scratch+2
	mov x1, v16.d[0]                             // 9496
	add x0, x0, x1                               // 9500
	ldr h16, [x28, #36]                          // 9504 scratch+4
	mov x1, v16.d[0]                             // 9508
	add x0, x0, x1                               // 9512
	ldr h16, [x28, #38]                          // 9516 scratch+6
	mov x1, v16.d[0]                             // 9520
	add x0, x0, x1                               // 9524
	ldr h16, [x28, #40]                          // 9528 scratch+8
	mov x1, v16.d[0]                             // 9532
	add x0, x0, x1                               // 9536
	ldr h16, [x28, #42]                          // 9540 scratch+10
	mov x1, v16.d[0]                             // 9544
	add x0, x0, x1                               // 9548
	ldr h16, [x28, #44]                          // 9552 scratch+12
	mov x1, v16.d[0]                             // 9556
	add x0, x0, x1                               // 9560
	ldr h16, [x28, #46]                          // 9564 scratch+14
	mov x1, v16.d[0]                             // 9568
	add x0, x0, x1                               // 9572
	uxth w0, w0                                  // 9576
	ldr x30, [sp], #16                           // 9580
	ret                                          // 9584
	.fill 12, 1, 0

// fplaces(uint16_t pos[restrict 64], const uint8_t s[256], const uint16_t r[256])
// frame of 64 bytes at x28: arguments and saved values from 0
m_fplaces:
	str x30, [sp, #-16]!                         // 9600
	// for (uint64_t k = 0; k < 64; k++) {
	mov x27, #0                                  // 9604
	ldr x26, [x28, #8]                           // 9608 pos
	mov x25, #256                                // 9612
.L9616:
	//   pos[k] = 256;   [pos=x26 k=x27]
	strh w25, [x26, x27, lsl #1]                 // 9616 pos
	// }   [k=x27]
	add x27, x27, #1                             // 9620
	cmp x27, #64                                 // 9624
	b.lo .L9616                                  // 9628
	// uint16_t n = 0;
	// for (uint64_t t = 8; t < 256; t++) {
	mov x27, #0                                  // 9632
	mov x25, #8                                  // 9636
	ldr x24, [x28]                               // 9640 io
	ldr x23, [x28, #16]                          // 9644 s
	ldr x22, [x28, #24]                          // 9648 r
.L9652:
	//   uint16_t j = s[t];   [s=x23 t=x25]
	ldr b16, [x23, x25]                          // 9652 s
	mov x0, v16.d[0]                             // 9656
	//   uint16_t take = (uint16_t)(ct_lt32(n, 49) & ct_le32(j, (uint16_t)(n + 207)));   [n=x27 j=x0]
	cmp x27, #49                                 // 9660
	cset w1, lo                                  // 9664
	add w2, w27, #207                            // 9668
	cmp x0, x2                                   // 9672
	cset w2, ls                                  // 9676
	and w1, w1, w2                               // 9680
	//   p_take16((uint16_t)(n + (uint16_t)((uint32_t)64 * (uint16_t)(1 - take))), (uint16_t)(256 - j), pos, r);   [take=x1 n=x27 j=x0 pos=x26 r=x22 io=x24]
	mov x2, #1                                   // 9684
	sub w3, w2, w1                               // 9688
	mov x4, #64                                  // 9692
	mul w3, w4, w3                               // 9696
	add w3, w27, w3                              // 9700
	mov x5, #256                                 // 9704
	sub w0, w5, w0                               // 9708
	str x1, [x28, #32]                           // 9712 take
	str x25, [x28, #40]                          // 9716 t
	str x27, [x28, #48]                          // 9720 n
	str x24, [x28, #64]                          // 9724 argument io
	str x3, [x28, #72]                           // 9728 argument j
	str x0, [x28, #80]                           // 9732 argument d
	str x26, [x28, #88]                          // 9736 argument p
	str x22, [x28, #96]                          // 9740 argument r
	add x28, x28, #64                            // 9744
	bl m_take16                                  // 9748
	sub x28, x28, #64                            // 9752
	//   n += take;
	ldr x0, [x28, #48]                           // 9756 n
	ldr x1, [x28, #32]                           // 9760 take
	add w27, w0, w1                              // 9764
	// }
	ldr x0, [x28, #40]                           // 9768 t
	add x25, x0, #1                              // 9772
	ldr x24, [x28]                               // 9776 io
	ldr x26, [x28, #8]                           // 9780 pos
	ldr x23, [x28, #16]                          // 9784 s
	ldr x22, [x28, #24]                          // 9788 r
	cmp x25, #256                                // 9792
	b.lo .L9652                                  // 9796
	mov x0, #0                                   // 9800
	ldr x30, [sp], #16                           // 9804
	ret                                          // 9808
	.fill 12, 1, 0

// take16(uint16_t j, uint16_t d, uint16_t p[restrict 64], const uint16_t r[64])
// frame of 48 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_take16:
	str x30, [sp, #-16]!                         // 9824
	// for (uint64_t k = 0; k < 64; k++) {
	//   p[k] -= (uint16_t)(d & ((uint16_t)((r[k] ^ j) - 1) >> 7));
	// }
	ldr x0, [x28, #16]                           // 9828 d
	mov x1, #1                                   // 9832
	movk x1, #1, lsl #16                         // 9836
	mul w0, w0, w1                               // 9840
	dup v0.4s, w0                                // 9844
	ldr x0, [x28, #8]                            // 9848 j
	mul w0, w0, w1                               // 9852
	dup v1.4s, w0                                // 9856
	dup v2.4s, w1                                // 9860
	mov x27, #0                                  // 9864
	ldr x26, [x28, #24]                          // 9868 p
	ldr x25, [x28, #32]                          // 9872 r
.L9876:
	add x0, x26, x27, lsl #1                     // 9876
	ldr q3, [x0]                                 // 9880
	add x0, x25, x27, lsl #1                     // 9884
	ldr q4, [x0]                                 // 9888
	eor v4.16b, v4.16b, v1.16b                   // 9892
	sub v4.8h, v4.8h, v2.8h                      // 9896
	ushr v4.8h, v4.8h, #7                        // 9900
	and v4.16b, v0.16b, v4.16b                   // 9904
	sub v3.8h, v3.8h, v4.8h                      // 9908
	add x0, x26, x27, lsl #1                     // 9912
	str q3, [x0]                                 // 9916
	add x27, x27, #8                             // 9920
	cmp x27, #64                                 // 9924
	b.lo .L9876                                  // 9928
	mov x0, #0                                   // 9932
	ldr x30, [sp], #16                           // 9936
	ret                                          // 9940
	.fill 8, 1, 0

// quick_pass(const mldsa_io *io, uint64_t k, uint8_t sig[3309], const uint32_t A[7680], const uint32_t s[1536], const uint32_t t[1536], const uint8_t mu[64], const uint8_t rho[64])
// frame of 20096 bytes at x28: arguments and saved values from 0, scratch from 64, ct from 80, c from 128, z from 1152, w from 6272, h from 12416, p from 13952
m_quick_pass:
	str x30, [sp, #-16]!                         // 9952
	eor v0.16b, v0.16b, v0.16b                   // 9956
	add x0, x28, #64                             // 9960 &scratch
	add x1, x28, #4, lsl #12                     // 9964
	add x1, x1, #3712                            // 9968 &next frame
.L9972:
	str q0, [x0]                                 // 9972 zeros
	add x0, x0, #16                              // 9976
	cmp x0, x1                                   // 9980
	b.lo .L9972                                  // 9984
	// p_commit_to(k, ct, z, w, A, mu, rho);
	ldr x0, [x28]                                // 9988 io
	str x0, [x28, #20096]                        // 9992 argument io
	ldr x2, [x28, #8]                            // 9996 k
	str x2, [x28, #20104]                        // 10000 argument k
	add x2, x28, #80                             // 10004 &ct
	str x2, [x28, #20112]                        // 10008 argument ct
	add x3, x28, #1152                           // 10012 &z
	str x3, [x28, #20120]                        // 10016 argument y
	add x4, x28, #1, lsl #12                     // 10020
	add x4, x4, #2176                            // 10024 &w
	str x4, [x28, #20128]                        // 10028 argument w
	ldr x5, [x28, #24]                           // 10032 A
	str x5, [x28, #20136]                        // 10036 argument A
	ldr x5, [x28, #48]                           // 10040 mu
	str x5, [x28, #20144]                        // 10044 argument mu
	ldr x5, [x28, #56]                           // 10048 rho
	str x5, [x28, #20152]                        // 10052 argument rho
	add x28, x28, #4, lsl #12                    // 10056
	add x28, x28, #3712                          // 10060
	bl m_commit_to                               // 10064
	sub x28, x28, #4, lsl #12                    // 10068
	sub x28, x28, #3712                          // 10072
	// reveal(io, sig, ct, 48);
	mov x27, #0                                  // 10076
	ldr x26, [x28, #16]                          // 10080 sig
	add x25, x28, #80                            // 10084 &ct
.L10088:
	ldr b16, [x25, x27]                          // 10088 ct
	mov x0, v16.d[0]                             // 10092
	strb w0, [x26, x27]                          // 10096 sig
	add x27, x27, #1                             // 10100
	cmp x27, #48                                 // 10104
	b.lo .L10088                                 // 10108
	str x26, [x28, #20104]                       // 10112 argument p
	ldr x0, [x28]                                // 10116 io
	str x0, [x28, #20096]                        // 10120 argument io
	mov x1, #48                                  // 10124
	str x1, [x28, #20112]                        // 10128 argument len
	mov x2, #1                                   // 10132
	str x2, [x28, #20120]                        // 10136 argument word
	add x28, x28, #4, lsl #12                    // 10140
	add x28, x28, #3712                          // 10144
	bl m_out1                                    // 10148
	sub x28, x28, #4, lsl #12                    // 10152
	sub x28, x28, #3712                          // 10156
	// uint64_t v = 2;
	// uint64_t full = p_open_ball(c, sig);
	ldr x0, [x28]                                // 10160 io
	str x0, [x28, #20096]                        // 10164 argument io
	add x1, x28, #128                            // 10168 &c
	str x1, [x28, #20104]                        // 10172 argument c
	ldr x2, [x28, #16]                           // 10176 sig
	str x2, [x28, #20112]                        // 10180 argument ct
	add x28, x28, #4, lsl #12                    // 10184
	add x28, x28, #3712                          // 10188
	bl m_open_ball                               // 10192
	sub x28, x28, #4, lsl #12                    // 10196
	sub x28, x28, #3712                          // 10200
	// if (full == 1) {   [full=x0]
	mov x1, #2                                   // 10204
	cmp x0, #1                                   // 10208
	b.ne .L10684                                 // 10212
	//   uint32_t f = p_lows_joint(w, p, s, c);
	ldr x0, [x28]                                // 10216 io
	str x0, [x28, #20096]                        // 10220 argument io
	add x2, x28, #1, lsl #12                     // 10224
	add x2, x2, #2176                            // 10228 &w
	str x2, [x28, #20104]                        // 10232 argument w
	add x3, x28, #3, lsl #12                     // 10236
	add x3, x3, #1664                            // 10240 &p
	str x3, [x28, #20112]                        // 10244 argument v
	ldr x4, [x28, #32]                           // 10248 s
	str x4, [x28, #20120]                        // 10252 argument s
	add x4, x28, #128                            // 10256 &c
	str x4, [x28, #20128]                        // 10260 argument c
	add x28, x28, #4, lsl #12                    // 10264
	add x28, x28, #3712                          // 10268
	bl m_lows_joint                              // 10272
	sub x28, x28, #4, lsl #12                    // 10276
	sub x28, x28, #3712                          // 10280
	//   v = (uint64_t)reveal64(io, (uint64_t)1 - f);   [f=x0]
	mov x1, #1                                   // 10284
	sub x0, x1, x0                               // 10288
	str x0, [x28, #64]                           // 10292 scratch
	ldr x0, [x28]                                // 10296 io
	str x0, [x28, #20096]                        // 10300 argument io
	add x2, x28, #64                             // 10304 &scratch
	str x2, [x28, #20104]                        // 10308 argument p
	mov x3, #8                                   // 10312
	str x3, [x28, #20112]                        // 10316 argument len
	str x3, [x28, #20120]                        // 10320 argument word
	add x28, x28, #4, lsl #12                    // 10324
	add x28, x28, #3712                          // 10328
	bl m_out1                                    // 10332
	sub x28, x28, #4, lsl #12                    // 10336
	sub x28, x28, #3712                          // 10340
	ldr x0, [x28, #64]                           // 10344 scratch
	//   if (v == 1) {   [v=x0]
	cmp x0, #1                                   // 10348
	b.ne .L10680                                 // 10352
	//     f = p_answer_joint(z, p);
	ldr x0, [x28]                                // 10356 io
	str x0, [x28, #20096]                        // 10360 argument io
	add x1, x28, #1152                           // 10364 &z
	str x1, [x28, #20104]                        // 10368 argument z
	add x2, x28, #3, lsl #12                     // 10372
	add x2, x2, #1664                            // 10376 &p
	str x2, [x28, #20112]                        // 10380 argument v
	add x28, x28, #4, lsl #12                    // 10384
	add x28, x28, #3712                          // 10388
	bl m_answer_joint                            // 10392
	sub x28, x28, #4, lsl #12                    // 10396
	sub x28, x28, #3712                          // 10400
	//     v = (uint64_t)reveal64(io, (uint64_t)1 - f);   [f=x0]
	mov x1, #1                                   // 10404
	sub x0, x1, x0                               // 10408
	str x0, [x28, #64]                           // 10412 scratch
	ldr x0, [x28]                                // 10416 io
	str x0, [x28, #20096]                        // 10420 argument io
	add x2, x28, #64                             // 10424 &scratch
	str x2, [x28, #20104]                        // 10428 argument p
	mov x3, #8                                   // 10432
	str x3, [x28, #20112]                        // 10436 argument len
	str x3, [x28, #20120]                        // 10440 argument word
	add x28, x28, #4, lsl #12                    // 10444
	add x28, x28, #3712                          // 10448
	bl m_out1                                    // 10452
	sub x28, x28, #4, lsl #12                    // 10456
	sub x28, x28, #3712                          // 10460
	ldr x0, [x28, #64]                           // 10464 scratch
	//     if (v == 1) {   [v=x0]
	cmp x0, #1                                   // 10468
	b.ne .L10680                                 // 10472
	//       f = p_hinted(h, w, t, c);
	ldr x0, [x28]                                // 10476 io
	str x0, [x28, #20096]                        // 10480 argument io
	add x1, x28, #3, lsl #12                     // 10484
	add x1, x1, #128                             // 10488 &h
	str x1, [x28, #20104]                        // 10492 argument h
	add x2, x28, #1, lsl #12                     // 10496
	add x2, x2, #2176                            // 10500 &w
	str x2, [x28, #20112]                        // 10504 argument r
	ldr x3, [x28, #40]                           // 10508 t
	str x3, [x28, #20120]                        // 10512 argument t
	add x3, x28, #128                            // 10516 &c
	str x3, [x28, #20128]                        // 10520 argument c
	add x28, x28, #4, lsl #12                    // 10524
	add x28, x28, #3712                          // 10528
	bl m_hinted                                  // 10532
	sub x28, x28, #4, lsl #12                    // 10536
	sub x28, x28, #3712                          // 10540
	//       v = (uint64_t)reveal64(io, (uint64_t)1 - f);   [f=x0]
	mov x1, #1                                   // 10544
	sub x0, x1, x0                               // 10548
	str x0, [x28, #64]                           // 10552 scratch
	ldr x0, [x28]                                // 10556 io
	str x0, [x28, #20096]                        // 10560 argument io
	add x2, x28, #64                             // 10564 &scratch
	str x2, [x28, #20104]                        // 10568 argument p
	mov x3, #8                                   // 10572
	str x3, [x28, #20112]                        // 10576 argument len
	str x3, [x28, #20120]                        // 10580 argument word
	add x28, x28, #4, lsl #12                    // 10584
	add x28, x28, #3712                          // 10588
	bl m_out1                                    // 10592
	sub x28, x28, #4, lsl #12                    // 10596
	sub x28, x28, #3712                          // 10600
	ldr x0, [x28, #64]                           // 10604 scratch
	//       if (v == 1) {   [v=x0]
	cmp x0, #1                                   // 10608
	b.ne .L10680                                 // 10612
	//         p_finish(io, sig, z, h);
	str x0, [x28, #8]                            // 10616 v
	ldr x1, [x28]                                // 10620 io
	str x1, [x28, #20096]                        // 10624 argument io
	ldr x1, [x28, #16]                           // 10628 sig
	str x1, [x28, #20104]                        // 10632 argument sig
	add x1, x28, #1152                           // 10636 &z
	str x1, [x28, #20112]                        // 10640 argument z
	add x2, x28, #3, lsl #12                     // 10644
	add x2, x2, #128                             // 10648 &h
	str x2, [x28, #20120]                        // 10652 argument h
	add x28, x28, #4, lsl #12                    // 10656
	add x28, x28, #3712                          // 10660
	bl m_finish                                  // 10664
	sub x28, x28, #4, lsl #12                    // 10668
	sub x28, x28, #3712                          // 10672
	ldr x0, [x28, #8]                            // 10676 v
.L10680:
	mov x1, x0                                   // 10680
.L10684:
	// return v;
	mov x0, x1                                   // 10684
	ldr x30, [sp], #16                           // 10688
	ret                                          // 10692
	.fill 8, 1, 0

// finish(const mldsa_io *io, uint8_t sig[3309], const uint32_t z[1280], const uint8_t h[1536])
// frame of 4768 bytes at x28: arguments and saved values from 0, b from 32, g from 3232
m_finish:
	str x30, [sp, #-16]!                         // 10704
	eor v0.16b, v0.16b, v0.16b                   // 10708
	add x0, x28, #32                             // 10712 &b
	add x1, x28, #1, lsl #12                     // 10716
	add x1, x1, #672                             // 10720 &next frame
.L10724:
	str q0, [x0]                                 // 10724 zeros
	add x0, x0, #16                              // 10728
	cmp x0, x1                                   // 10732
	b.lo .L10724                                 // 10736
	// p_pack(20, b, 3200, z, 1280);
	ldr x0, [x28]                                // 10740 io
	str x0, [x28, #4768]                         // 10744 argument io
	mov x2, #20                                  // 10748
	str x2, [x28, #4776]                         // 10752 argument c
	add x3, x28, #32                             // 10756 &b
	str x3, [x28, #4784]                         // 10760 argument o
	mov x4, #3200                                // 10764
	str x4, [x28, #4792]                         // 10768 argument o_len
	ldr x5, [x28, #16]                           // 10772 z
	str x5, [x28, #4800]                         // 10776 argument a
	mov x5, #1280                                // 10780
	str x5, [x28, #4808]                         // 10784 argument a_len
	add x28, x28, #1, lsl #12                    // 10788
	add x28, x28, #672                           // 10792
	bl m_pack                                    // 10796
	sub x28, x28, #1, lsl #12                    // 10800
	sub x28, x28, #672                           // 10804
	// reveal(io, sig + 48, b, 3200);
	ldr x0, [x28, #8]                            // 10808 sig
	add x1, x0, #48                              // 10812
	mov x27, #0                                  // 10816
	add x26, x28, #32                            // 10820 &b
.L10824:
	ldr b16, [x26, x27]                          // 10824 b
	mov x2, v16.d[0]                             // 10828
	strb w2, [x1, x27]                           // 10832
	add x27, x27, #1                             // 10836
	cmp x27, #3200                               // 10840
	b.lo .L10824                                 // 10844
	str x1, [x28, #4776]                         // 10848 argument p
	ldr x1, [x28]                                // 10852 io
	str x1, [x28, #4768]                         // 10856 argument io
	mov x2, #3200                                // 10860
	str x2, [x28, #4784]                         // 10864 argument len
	mov x3, #1                                   // 10868
	str x3, [x28, #4792]                         // 10872 argument word
	add x28, x28, #1, lsl #12                    // 10876
	add x28, x28, #672                           // 10880
	bl m_out1                                    // 10884
	sub x28, x28, #1, lsl #12                    // 10888
	sub x28, x28, #672                           // 10892
	// reveal(io, g, h, 1536);
	mov x27, #0                                  // 10896
	ldr x26, [x28, #24]                          // 10900 h
	add x25, x28, #3232                          // 10904 &g
.L10908:
	ldr b16, [x26, x27]                          // 10908
	mov x0, v16.d[0]                             // 10912
	strb w0, [x25, x27]                          // 10916 g
	add x27, x27, #1                             // 10920
	cmp x27, #1536                               // 10924
	b.lo .L10908                                 // 10928
	str x25, [x28, #4776]                        // 10932 argument p
	ldr x0, [x28]                                // 10936 io
	str x0, [x28, #4768]                         // 10940 argument io
	mov x1, #1536                                // 10944
	str x1, [x28, #4784]                         // 10948 argument len
	mov x2, #1                                   // 10952
	str x2, [x28, #4792]                         // 10956 argument word
	add x28, x28, #1, lsl #12                    // 10960
	add x28, x28, #672                           // 10964
	bl m_out1                                    // 10968
	sub x28, x28, #1, lsl #12                    // 10972
	sub x28, x28, #672                           // 10976
	// p_bzero(sig + 3248, 61);
	ldr x0, [x28, #8]                            // 10980 sig
	add x1, x0, #3248                            // 10984
	str x1, [x28, #4776]                         // 10988 argument a
	ldr x1, [x28]                                // 10992 io
	str x1, [x28, #4768]                         // 10996 argument io
	mov x1, #61                                  // 11000
	str x1, [x28, #4784]                         // 11004 argument a_len
	add x28, x28, #1, lsl #12                    // 11008
	add x28, x28, #672                           // 11012
	bl m_bzero                                   // 11016
	sub x28, x28, #1, lsl #12                    // 11020
	sub x28, x28, #672                           // 11024
	// uint64_t n = 0;
	// for (uint64_t i = 0; i < 6; i++) {
	mov x27, #0                                  // 11028
	mov x26, x27                                 // 11032
	ldr x25, [x28, #8]                           // 11036 sig
	mov x24, #256                                // 11040
	mov x23, x26                                 // 11044
	add x22, x28, #3232                          // 11048 &g
.L11052:
	//   for (uint64_t j = 0; j < 256; j++) {
	//     if (g[256 * i + j] == 1) {   [i=x26 j=x23]
	mul x0, x24, x26                             // 11052
	add x0, x0, x23                              // 11056
	ldrb w0, [x22, x0]                           // 11060 g
	cmp x0, #1                                   // 11064
	b.ne .L11084                                 // 11068
	//       sig[3248 + n] = (uint8_t)j;   [sig=x25 n=x27 j=x23]
	add x0, x25, #3248                           // 11072
	strb w23, [x0, x27]                          // 11076
	//       n += 1;   [n=x27]
	add x27, x27, #1                             // 11080
.L11084:
	//   }   [j=x23]
	add x23, x23, #1                             // 11084
	cmp x23, #256                                // 11088
	b.lo .L11052                                 // 11092
	//   sig[3303 + i] = (uint8_t)n;   [sig=x25 i=x26 n=x27]
	add x0, x25, #3303                           // 11096
	strb w27, [x0, x26]                          // 11100
	// }   [i=x26]
	add x26, x26, #1                             // 11104
	mov x23, #0                                  // 11108
	cmp x26, #6                                  // 11112
	b.lo .L11052                                 // 11116
	mov x0, x23                                  // 11120
	ldr x30, [sp], #16                           // 11124
	ret                                          // 11128
	.fill 4, 1, 0

// bzero(uint8_t *restrict a, uint64_t a_len)
// frame of 32 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_bzero:
	str x30, [sp, #-16]!                         // 11136
	// for (uint64_t i = 0; i < a_len; i++) {
	//   a[i] = 0;
	// }
	ldr x0, [x28, #16]                           // 11140 a_len
	and x1, x0, #0xf                             // 11144
	sub x1, x0, x1                               // 11148
	cmp x1, #0                                   // 11152
	b.ls .L11192                                 // 11156
	mov x27, #0                                  // 11160
	ldr x26, [x28, #8]                           // 11164 a
.L11168:
	add x2, x26, x27                             // 11168
	eor v0.16b, v0.16b, v0.16b                   // 11172
	str q0, [x2]                                 // 11176
	add x27, x27, #16                            // 11180
	cmp x27, x1                                  // 11184
	b.lo .L11168                                 // 11188
.L11192:
	cmp x1, x0                                   // 11192
	b.hs .L11228                                 // 11196
	ldr x27, [x28, #8]                           // 11200 a
	mov x26, #0                                  // 11204
.L11208:
	add x2, x27, x1                              // 11208
	strb w26, [x2]                               // 11212
	add x1, x1, #1                               // 11216
	cmp x1, x0                                   // 11220
	b.lo .L11208                                 // 11224
.L11228:
	mov x0, #0                                   // 11228
	ldr x30, [sp], #16                           // 11232
	ret                                          // 11236
	.fill 8, 1, 0

// hinted(uint8_t h[restrict 1536], const uint32_t r[1536], const uint32_t t[1536], const uint32_t c[256])
// frame of 12336 bytes at x28: arguments and saved values from 0, v from 48, u from 6192
m_hinted:
	str x30, [sp, #-16]!                         // 11248
	eor v0.16b, v0.16b, v0.16b                   // 11252
	add x0, x28, #48                             // 11256 &v
	add x1, x28, #3, lsl #12                     // 11260
	add x1, x1, #48                              // 11264 &next frame
.L11268:
	str q0, [x0]                                 // 11268 zeros
	add x0, x0, #16                              // 11272
	cmp x0, x1                                   // 11276
	b.lo .L11268                                 // 11280
	// p_fcmul(v, 1536, t, 1536, c);
	ldr x0, [x28]                                // 11284 io
	str x0, [x28, #12336]                        // 11288 argument io
	add x2, x28, #48                             // 11292 &v
	str x2, [x28, #12344]                        // 11296 argument v
	mov x3, #1536                                // 11300
	str x3, [x28, #12352]                        // 11304 argument v_len
	ldr x4, [x28, #24]                           // 11308 t
	str x4, [x28, #12360]                        // 11312 argument s
	str x3, [x28, #12368]                        // 11316 argument s_len
	ldr x4, [x28, #32]                           // 11320 c
	str x4, [x28, #12376]                        // 11324 argument c
	add x28, x28, #3, lsl #12                    // 11328
	add x28, x28, #48                            // 11332
	bl m_fcmul                                   // 11336
	sub x28, x28, #3, lsl #12                    // 11340
	sub x28, x28, #48                            // 11344
	// uint32_t f = p_far(v);
	ldr x0, [x28]                                // 11348 io
	str x0, [x28, #12336]                        // 11352 argument io
	add x1, x28, #48                             // 11356 &v
	str x1, [x28, #12344]                        // 11360 argument v
	add x28, x28, #3, lsl #12                    // 11364
	add x28, x28, #48                            // 11368
	bl m_far                                     // 11372
	sub x28, x28, #3, lsl #12                    // 11376
	sub x28, x28, #48                            // 11380
	// p_fadd(v, 1536, r, 1536);
	str x0, [x28, #24]                           // 11384 f
	ldr x1, [x28]                                // 11388 io
	str x1, [x28, #12336]                        // 11392 argument io
	add x2, x28, #48                             // 11396 &v
	str x2, [x28, #12344]                        // 11400 argument a
	mov x3, #1536                                // 11404
	str x3, [x28, #12352]                        // 11408 argument a_len
	ldr x4, [x28, #16]                           // 11412 r
	str x4, [x28, #12360]                        // 11416 argument b
	str x3, [x28, #12368]                        // 11420 argument b_len
	add x28, x28, #3, lsl #12                    // 11424
	add x28, x28, #48                            // 11428
	bl m_fadd                                    // 11432
	sub x28, x28, #3, lsl #12                    // 11436
	sub x28, x28, #48                            // 11440
	// p_tops(u, v);
	ldr x0, [x28]                                // 11444 io
	str x0, [x28, #12336]                        // 11448 argument io
	add x1, x28, #1, lsl #12                     // 11452
	add x1, x1, #2096                            // 11456 &u
	str x1, [x28, #12344]                        // 11460 argument a
	add x2, x28, #48                             // 11464 &v
	str x2, [x28, #12352]                        // 11468 argument b
	add x28, x28, #3, lsl #12                    // 11472
	add x28, x28, #48                            // 11476
	bl m_tops                                    // 11480
	sub x28, x28, #3, lsl #12                    // 11484
	sub x28, x28, #48                            // 11488
	// p_tops(v, r);
	ldr x0, [x28]                                // 11492 io
	str x0, [x28, #12336]                        // 11496 argument io
	add x1, x28, #48                             // 11500 &v
	str x1, [x28, #12344]                        // 11504 argument a
	ldr x2, [x28, #16]                           // 11508 r
	str x2, [x28, #12352]                        // 11512 argument b
	add x28, x28, #3, lsl #12                    // 11516
	add x28, x28, #48                            // 11520
	bl m_tops                                    // 11524
	sub x28, x28, #3, lsl #12                    // 11528
	sub x28, x28, #48                            // 11532
	// p_differ(u, v);
	ldr x0, [x28]                                // 11536 io
	str x0, [x28, #12336]                        // 11540 argument io
	add x1, x28, #1, lsl #12                     // 11544
	add x1, x1, #2096                            // 11548 &u
	str x1, [x28, #12344]                        // 11552 argument a
	add x2, x28, #48                             // 11556 &v
	str x2, [x28, #12352]                        // 11560 argument b
	add x28, x28, #3, lsl #12                    // 11564
	add x28, x28, #48                            // 11568
	bl m_differ                                  // 11572
	sub x28, x28, #3, lsl #12                    // 11576
	sub x28, x28, #48                            // 11580
	// for (uint64_t n = 0; n < 1536; n++) {
	mov x27, #0                                  // 11584
	ldr x26, [x28, #8]                           // 11588 h
	add x25, x28, #1, lsl #12                    // 11592
	add x25, x25, #2096                          // 11596 &u
.L11600:
	//   h[n] = (uint8_t)u[n];   [n=x27 h=x26]
	ldr s16, [x25, x27, lsl #2]                  // 11600 u
	mov x0, v16.d[0]                             // 11604
	strb w0, [x26, x27]                          // 11608 h
	// }   [n=x27]
	add x27, x27, #1                             // 11612
	cmp x27, #1536                               // 11616
	b.lo .L11600                                 // 11620
	// uint32_t total_r = p_total(u);
	str x25, [x28, #12344]                       // 11624 argument a
	ldr x0, [x28]                                // 11628 io
	str x0, [x28, #12336]                        // 11632 argument io
	add x28, x28, #3, lsl #12                    // 11636
	add x28, x28, #48                            // 11640
	bl m_total                                   // 11644
	sub x28, x28, #3, lsl #12                    // 11648
	sub x28, x28, #48                            // 11652
	// return ((0 - f) | (55 - total_r)) >> 31;   [total_r=x0]
	mov x1, #0                                   // 11656
	ldr x2, [x28, #24]                           // 11660 f
	sub w2, w1, w2                               // 11664
	mov x3, #55                                  // 11668
	sub w0, w3, w0                               // 11672
	orr w0, w2, w0                               // 11676
	lsr w0, w0, #31                              // 11680
	ldr x30, [sp], #16                           // 11684
	ret                                          // 11688
	.fill 4, 1, 0

// total(const uint32_t a[1536])
// frame of 32 bytes at x28: arguments and saved values from 0, scratch from 16; loops work on 128 bits at a time
m_total:
	str x30, [sp, #-16]!                         // 11696
	// uint32_t f = 0;
	// for (uint64_t n = 0; n < 1536; n++) {
	//   f += a[n];
	// }
	// return f;
	eor v0.16b, v0.16b, v0.16b                   // 11700
	add x0, x28, #16                             // 11704 &scratch
	add x1, x28, #32                             // 11708 &next frame
.L11712:
	str q0, [x0]                                 // 11712 zeros
	add x0, x0, #16                              // 11716
	cmp x0, x1                                   // 11720
	b.lo .L11712                                 // 11724
	mov x27, #0                                  // 11728
	ldr x26, [x28, #8]                           // 11732 a
.L11736:
	add x0, x26, x27, lsl #2                     // 11736
	ldr q1, [x0]                                 // 11740
	add v0.4s, v0.4s, v1.4s                      // 11744
	add x27, x27, #4                             // 11748
	cmp x27, #1536                               // 11752
	b.lo .L11736                                 // 11756
	str q0, [x28, #16]                           // 11760 scratch
	ldr s16, [x28, #16]                          // 11764 scratch
	mov x0, v16.d[0]                             // 11768
	add x0, x0, #0                               // 11772
	ldr s16, [x28, #20]                          // 11776 scratch+4
	mov x1, v16.d[0]                             // 11780
	add x0, x0, x1                               // 11784
	ldr s16, [x28, #24]                          // 11788 scratch+8
	mov x1, v16.d[0]                             // 11792
	add x0, x0, x1                               // 11796
	ldr s16, [x28, #28]                          // 11800 scratch+12
	mov x1, v16.d[0]                             // 11804
	add x0, x0, x1                               // 11808
	mov w0, w0                                   // 11812
	ldr x30, [sp], #16                           // 11816
	ret                                          // 11820
	.fill 16, 1, 0

// differ(uint32_t a[restrict 1536], const uint32_t b[1536])
// frame of 32 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_differ:
	str x30, [sp, #-16]!                         // 11840
	// for (uint64_t n = 0; n < 1536; n++) {
	//   a[n] = (((a[n] ^ b[n]) & 15) + 15) >> 4;
	// }
	mov x0, #15                                  // 11844
	dup v0.4s, w0                                // 11848
	mov x27, #0                                  // 11852
	ldr x26, [x28, #8]                           // 11856 a
	ldr x25, [x28, #16]                          // 11860 b
.L11864:
	add x0, x26, x27, lsl #2                     // 11864
	ldr q1, [x0]                                 // 11868
	add x0, x25, x27, lsl #2                     // 11872
	ldr q2, [x0]                                 // 11876
	eor v1.16b, v1.16b, v2.16b                   // 11880
	and v1.16b, v1.16b, v0.16b                   // 11884
	add v1.4s, v1.4s, v0.4s                      // 11888
	ushr v1.4s, v1.4s, #4                        // 11892
	add x0, x26, x27, lsl #2                     // 11896
	str q1, [x0]                                 // 11900
	add x27, x27, #4                             // 11904
	cmp x27, #1536                               // 11908
	b.lo .L11864                                 // 11912
	mov x0, #0                                   // 11916
	ldr x30, [sp], #16                           // 11920
	ret                                          // 11924
	.fill 8, 1, 0

// tops(uint32_t a[restrict 1536], const uint32_t b[1536])
// frame of 32 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_tops:
	str x30, [sp, #-16]!                         // 11936
	// for (uint64_t n = 0; n < 1536; n++) {
	//   a[n] = ((((b[n] + 127) >> 7) << 10) + ((b[n] + 127) >> 7) + 2097152) >> 22;
	// }
	mov x0, #127                                 // 11940
	dup v0.4s, w0                                // 11944
	mov x1, #2097152                             // 11948
	dup v1.4s, w1                                // 11952
	mov x27, #0                                  // 11956
	ldr x26, [x28, #8]                           // 11960 a
	ldr x25, [x28, #16]                          // 11964 b
.L11968:
	add x0, x25, x27, lsl #2                     // 11968
	ldr q2, [x0]                                 // 11972
	add v2.4s, v2.4s, v0.4s                      // 11976
	ushr v2.4s, v2.4s, #7                        // 11980
	shl v2.4s, v2.4s, #10                        // 11984
	add x0, x25, x27, lsl #2                     // 11988
	ldr q3, [x0]                                 // 11992
	add v3.4s, v3.4s, v0.4s                      // 11996
	ushr v3.4s, v3.4s, #7                        // 12000
	add v2.4s, v2.4s, v3.4s                      // 12004
	add v2.4s, v2.4s, v1.4s                      // 12008
	ushr v2.4s, v2.4s, #22                       // 12012
	add x0, x26, x27, lsl #2                     // 12016
	str q2, [x0]                                 // 12020
	add x27, x27, #4                             // 12024
	cmp x27, #1536                               // 12028
	b.lo .L11968                                 // 12032
	mov x0, #0                                   // 12036
	ldr x30, [sp], #16                           // 12040
	ret                                          // 12044
	.fill 16, 1, 0

// far(const uint32_t v[1536])
// frame of 32 bytes at x28: arguments and saved values from 0, scratch from 16; loops work on 128 bits at a time
m_far:
	str x30, [sp, #-16]!                         // 12064
	// uint32_t f = 0;
	// for (uint64_t n = 0; n < 1536; n++) {
	//   f += ((261887 - v[n]) & (v[n] - 8118530)) >> 30;
	// }
	// return f;
	eor v0.16b, v0.16b, v0.16b                   // 12068
	add x0, x28, #16                             // 12072 &scratch
	add x1, x28, #32                             // 12076 &next frame
.L12080:
	str q0, [x0]                                 // 12080 zeros
	add x0, x0, #16                              // 12084
	cmp x0, x1                                   // 12088
	b.lo .L12080                                 // 12092
	mov x0, #65279                               // 12096
	movk x0, #3, lsl #16                         // 12100
	dup v1.4s, w0                                // 12104
	mov x2, #57602                               // 12108
	movk x2, #123, lsl #16                       // 12112
	dup v2.4s, w2                                // 12116
	mov x27, #0                                  // 12120
	ldr x26, [x28, #8]                           // 12124 v
.L12128:
	add x0, x26, x27, lsl #2                     // 12128
	ldr q3, [x0]                                 // 12132
	sub v3.4s, v1.4s, v3.4s                      // 12136
	add x0, x26, x27, lsl #2                     // 12140
	ldr q4, [x0]                                 // 12144
	sub v4.4s, v4.4s, v2.4s                      // 12148
	and v3.16b, v3.16b, v4.16b                   // 12152
	ushr v3.4s, v3.4s, #30                       // 12156
	add v0.4s, v0.4s, v3.4s                      // 12160
	add x27, x27, #4                             // 12164
	cmp x27, #1536                               // 12168
	b.lo .L12128                                 // 12172
	str q0, [x28, #16]                           // 12176 scratch
	ldr s16, [x28, #16]                          // 12180 scratch
	mov x0, v16.d[0]                             // 12184
	add x0, x0, #0                               // 12188
	ldr s16, [x28, #20]                          // 12192 scratch+4
	mov x1, v16.d[0]                             // 12196
	add x0, x0, x1                               // 12200
	ldr s16, [x28, #24]                          // 12204 scratch+8
	mov x1, v16.d[0]                             // 12208
	add x0, x0, x1                               // 12212
	ldr s16, [x28, #28]                          // 12216 scratch+12
	mov x1, v16.d[0]                             // 12220
	add x0, x0, x1                               // 12224
	mov w0, w0                                   // 12228
	ldr x30, [sp], #16                           // 12232
	ret                                          // 12236
	.fill 16, 1, 0

// answer_joint(uint32_t z[restrict 1280], const uint32_t v[1280])
// frame of 32 bytes at x28: arguments and saved values from 0
m_answer_joint:
	str x30, [sp, #-16]!                         // 12256
	// p_low11(z, v);
	ldr x0, [x28]                                // 12260 io
	str x0, [x28, #32]                           // 12264 argument io
	ldr x1, [x28, #8]                            // 12268 z
	str x1, [x28, #40]                           // 12272 argument z
	ldr x2, [x28, #16]                           // 12276 v
	str x2, [x28, #48]                           // 12280 argument v
	add x28, x28, #32                            // 12284
	bl m_low11                                   // 12288
	sub x28, x28, #32                            // 12292
	// p_lower(z, 1280);
	ldr x0, [x28]                                // 12296 io
	str x0, [x28, #32]                           // 12300 argument io
	ldr x1, [x28, #8]                            // 12304 z
	str x1, [x28, #40]                           // 12308 argument a
	mov x2, #1280                                // 12312
	str x2, [x28, #48]                           // 12316 argument a_len
	add x28, x28, #32                            // 12320
	bl m_lower                                   // 12324
	sub x28, x28, #32                            // 12328
	// uint32_t out5_r = p_out5(197, 1048379, z);
	ldr x0, [x28]                                // 12332 io
	str x0, [x28, #32]                           // 12336 argument io
	mov x0, #197                                 // 12340
	str x0, [x28, #40]                           // 12344 argument lo
	mov x1, #65339                               // 12348
	movk x1, #15, lsl #16                        // 12352
	str x1, [x28, #48]                           // 12356 argument hi
	ldr x2, [x28, #8]                            // 12360 z
	str x2, [x28, #56]                           // 12364 argument z
	add x28, x28, #32                            // 12368
	bl m_out5                                    // 12372
	sub x28, x28, #32                            // 12376
	// return (0 - out5_r) >> 31;   [out5_r=x0]
	mov x1, #0                                   // 12380
	sub w0, w1, w0                               // 12384
	lsr w0, w0, #31                              // 12388
	ldr x30, [sp], #16                           // 12392
	ret                                          // 12396
	.fill 16, 1, 0

// out5(uint32_t lo, uint32_t hi, const uint32_t z[1280])
// frame of 48 bytes at x28: arguments and saved values from 0, scratch from 32; loops work on 128 bits at a time
m_out5:
	str x30, [sp, #-16]!                         // 12416
	// uint32_t f = 0;
	// for (uint64_t n = 0; n < 1280; n++) {
	//   f += ((z[n] - lo) | (hi - z[n])) >> 30;
	// }
	// return f;
	eor v0.16b, v0.16b, v0.16b                   // 12420
	add x0, x28, #32                             // 12424 &scratch
	add x1, x28, #48                             // 12428 &next frame
.L12432:
	str q0, [x0]                                 // 12432 zeros
	add x0, x0, #16                              // 12436
	cmp x0, x1                                   // 12440
	b.lo .L12432                                 // 12444
	ldr x0, [x28, #8]                            // 12448 lo
	dup v1.4s, w0                                // 12452
	ldr x0, [x28, #16]                           // 12456 hi
	dup v2.4s, w0                                // 12460
	mov x27, #0                                  // 12464
	ldr x26, [x28, #24]                          // 12468 z
.L12472:
	add x0, x26, x27, lsl #2                     // 12472
	ldr q3, [x0]                                 // 12476
	sub v3.4s, v3.4s, v1.4s                      // 12480
	add x0, x26, x27, lsl #2                     // 12484
	ldr q4, [x0]                                 // 12488
	sub v4.4s, v2.4s, v4.4s                      // 12492
	orr v3.16b, v3.16b, v4.16b                   // 12496
	ushr v3.4s, v3.4s, #30                       // 12500
	add v0.4s, v0.4s, v3.4s                      // 12504
	add x27, x27, #4                             // 12508
	cmp x27, #1280                               // 12512
	b.lo .L12472                                 // 12516
	str q0, [x28, #32]                           // 12520 scratch
	ldr s16, [x28, #32]                          // 12524 scratch
	mov x0, v16.d[0]                             // 12528
	add x0, x0, #0                               // 12532
	ldr s16, [x28, #36]                          // 12536 scratch+4
	mov x1, v16.d[0]                             // 12540
	add x0, x0, x1                               // 12544
	ldr s16, [x28, #40]                          // 12548 scratch+8
	mov x1, v16.d[0]                             // 12552
	add x0, x0, x1                               // 12556
	ldr s16, [x28, #44]                          // 12560 scratch+12
	mov x1, v16.d[0]                             // 12564
	add x0, x0, x1                               // 12568
	mov w0, w0                                   // 12572
	ldr x30, [sp], #16                           // 12576
	ret                                          // 12580
	.fill 8, 1, 0

// low11(uint32_t z[restrict 1280], const uint32_t v[1280])
// frame of 32 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_low11:
	str x30, [sp, #-16]!                         // 12592
	// for (uint64_t i = 0; i < 1280; i++) {
	//   z[i] = 8905729 - z[i] - (v[i] & 0x7ff);
	// }
	mov x0, #58369                               // 12596
	movk x0, #135, lsl #16                       // 12600
	dup v0.4s, w0                                // 12604
	mov x1, #2047                                // 12608
	dup v1.4s, w1                                // 12612
	mov x27, #0                                  // 12616
	ldr x26, [x28, #8]                           // 12620 z
	ldr x25, [x28, #16]                          // 12624 v
.L12628:
	add x0, x26, x27, lsl #2                     // 12628
	ldr q2, [x0]                                 // 12632
	sub v2.4s, v0.4s, v2.4s                      // 12636
	add x0, x25, x27, lsl #2                     // 12640
	ldr q3, [x0]                                 // 12644
	and v3.16b, v3.16b, v1.16b                   // 12648
	sub v2.4s, v2.4s, v3.4s                      // 12652
	add x0, x26, x27, lsl #2                     // 12656
	str q2, [x0]                                 // 12660
	add x27, x27, #4                             // 12664
	cmp x27, #1280                               // 12668
	b.lo .L12628                                 // 12672
	mov x0, #0                                   // 12676
	ldr x30, [sp], #16                           // 12680
	ret                                          // 12684
	.fill 16, 1, 0

// lows_joint(uint32_t w[restrict 1536], uint32_t v[restrict 1536], const uint32_t s[1536], const uint32_t c[256])
// frame of 48 bytes at x28: arguments and saved values from 0
m_lows_joint:
	str x30, [sp, #-16]!                         // 12704
	// p_fcmul(v, 1536, s, 1536, c);
	ldr x0, [x28]                                // 12708 io
	str x0, [x28, #48]                           // 12712 argument io
	ldr x1, [x28, #16]                           // 12716 v
	str x1, [x28, #56]                           // 12720 argument v
	mov x2, #1536                                // 12724
	str x2, [x28, #64]                           // 12728 argument v_len
	ldr x3, [x28, #24]                           // 12732 s
	str x3, [x28, #72]                           // 12736 argument s
	str x2, [x28, #80]                           // 12740 argument s_len
	ldr x3, [x28, #32]                           // 12744 c
	str x3, [x28, #88]                           // 12748 argument c
	add x28, x28, #48                            // 12752
	bl m_fcmul                                   // 12756
	sub x28, x28, #48                            // 12760
	// p_lift11(v);
	ldr x0, [x28]                                // 12764 io
	str x0, [x28, #48]                           // 12768 argument io
	ldr x1, [x28, #16]                           // 12772 v
	str x1, [x28, #56]                           // 12776 argument a
	add x28, x28, #48                            // 12780
	bl m_lift11                                  // 12784
	sub x28, x28, #48                            // 12788
	// p_lower(v, 1280);
	ldr x0, [x28]                                // 12792 io
	str x0, [x28, #48]                           // 12796 argument io
	ldr x1, [x28, #16]                           // 12800 v
	str x1, [x28, #56]                           // 12804 argument a
	mov x2, #1280                                // 12808
	str x2, [x28, #64]                           // 12812 argument a_len
	add x28, x28, #48                            // 12816
	bl m_lower                                   // 12820
	sub x28, x28, #48                            // 12824
	// p_high11(w, v);
	ldr x0, [x28]                                // 12828 io
	str x0, [x28, #48]                           // 12832 argument io
	ldr x1, [x28, #8]                            // 12836 w
	str x1, [x28, #56]                           // 12840 argument w
	ldr x2, [x28, #16]                           // 12844 v
	str x2, [x28, #64]                           // 12848 argument v
	add x28, x28, #48                            // 12852
	bl m_high11                                  // 12856
	sub x28, x28, #48                            // 12860
	// p_fold(w, 1280);
	ldr x0, [x28]                                // 12864 io
	str x0, [x28, #48]                           // 12868 argument io
	ldr x1, [x28, #8]                            // 12872 w
	str x1, [x28, #56]                           // 12876 argument a
	mov x2, #1280                                // 12880
	str x2, [x28, #64]                           // 12884 argument a_len
	add x28, x28, #48                            // 12888
	bl m_fold                                    // 12892
	sub x28, x28, #48                            // 12896
	// p_minus(w + 1280, 256, v + 1280, 256);
	ldr x0, [x28, #8]                            // 12900 w
	mov x1, #5120                                // 12904
	add x2, x0, x1                               // 12908
	ldr x3, [x28, #16]                           // 12912 v
	add x3, x3, x1                               // 12916
	str x2, [x28, #56]                           // 12920 argument a
	str x3, [x28, #72]                           // 12924 argument b
	ldr x2, [x28]                                // 12928 io
	str x2, [x28, #48]                           // 12932 argument io
	mov x3, #256                                 // 12936
	str x3, [x28, #64]                           // 12940 argument a_len
	str x3, [x28, #80]                           // 12944 argument b_len
	add x28, x28, #48                            // 12948
	bl m_minus                                   // 12952
	sub x28, x28, #48                            // 12956
	// p_lower(w, 1536);
	ldr x0, [x28]                                // 12960 io
	str x0, [x28, #48]                           // 12964 argument io
	ldr x1, [x28, #8]                            // 12968 w
	str x1, [x28, #56]                           // 12972 argument a
	mov x2, #1536                                // 12976
	str x2, [x28, #64]                           // 12980 argument a_len
	add x28, x28, #48                            // 12984
	bl m_lower                                   // 12988
	sub x28, x28, #48                            // 12992
	// uint32_t lowfails_r = p_lowfails(w);
	ldr x0, [x28]                                // 12996 io
	str x0, [x28, #48]                           // 13000 argument io
	ldr x0, [x28, #8]                            // 13004 w
	str x0, [x28, #56]                           // 13008 argument w
	add x28, x28, #48                            // 13012
	bl m_lowfails                                // 13016
	sub x28, x28, #48                            // 13020
	// return (0 - lowfails_r) >> 31;   [lowfails_r=x0]
	mov x1, #0                                   // 13024
	sub w0, w1, w0                               // 13028
	lsr w0, w0, #31                              // 13032
	ldr x30, [sp], #16                           // 13036
	ret                                          // 13040
	.fill 12, 1, 0

// lowfails(const uint32_t w[1536])
// frame of 32 bytes at x28: arguments and saved values from 0, scratch from 16; loops work on 128 bits at a time
m_lowfails:
	str x30, [sp, #-16]!                         // 13056
	// uint32_t f = 0;
	// for (uint64_t n = 0; n < 1536; n++) {
	//   uint32_t u = p_ftop(w[n]);
	//   uint32_t x = w[n] + 261691 + (u << 9) - ((u << 19) + (u >> 4));
	//   f += (x | (523382 - x)) >> 30;
	// }
	// return f;
	eor v0.16b, v0.16b, v0.16b                   // 13060
	add x0, x28, #16                             // 13064 &scratch
	add x1, x28, #32                             // 13068 &next frame
.L13072:
	str q0, [x0]                                 // 13072 zeros
	add x0, x0, #16                              // 13076
	cmp x0, x1                                   // 13080
	b.lo .L13072                                 // 13084
	mov x0, #127                                 // 13088
	dup v1.4s, w0                                // 13092
	mov x2, #2097152                             // 13096
	dup v2.4s, w2                                // 13100
	mov x3, #65083                               // 13104
	movk x3, #3, lsl #16                         // 13108
	dup v3.4s, w3                                // 13112
	mov x4, #64630                               // 13116
	movk x4, #7, lsl #16                         // 13120
	dup v4.4s, w4                                // 13124
	mov x27, #0                                  // 13128
	ldr x26, [x28, #8]                           // 13132 w
.L13136:
	add x0, x26, x27, lsl #2                     // 13136
	ldr q5, [x0]                                 // 13140
	add v5.4s, v5.4s, v1.4s                      // 13144
	ushr v5.4s, v5.4s, #7                        // 13148
	shl v6.4s, v5.4s, #10                        // 13152
	add v5.4s, v6.4s, v5.4s                      // 13156
	add v5.4s, v5.4s, v2.4s                      // 13160
	ushr v5.4s, v5.4s, #22                       // 13164
	add x0, x26, x27, lsl #2                     // 13168
	ldr q6, [x0]                                 // 13172
	add v6.4s, v6.4s, v3.4s                      // 13176
	shl v7.4s, v5.4s, #9                         // 13180
	add v6.4s, v6.4s, v7.4s                      // 13184
	shl v7.4s, v5.4s, #19                        // 13188
	ushr v5.4s, v5.4s, #4                        // 13192
	add v5.4s, v7.4s, v5.4s                      // 13196
	sub v5.4s, v6.4s, v5.4s                      // 13200
	sub v6.4s, v4.4s, v5.4s                      // 13204
	orr v5.16b, v5.16b, v6.16b                   // 13208
	ushr v5.4s, v5.4s, #30                       // 13212
	add v0.4s, v0.4s, v5.4s                      // 13216
	add x27, x27, #4                             // 13220
	cmp x27, #1536                               // 13224
	b.lo .L13136                                 // 13228
	str q0, [x28, #16]                           // 13232 scratch
	ldr s16, [x28, #16]                          // 13236 scratch
	mov x0, v16.d[0]                             // 13240
	add x0, x0, #0                               // 13244
	ldr s16, [x28, #20]                          // 13248 scratch+4
	mov x1, v16.d[0]                             // 13252
	add x0, x0, x1                               // 13256
	ldr s16, [x28, #24]                          // 13260 scratch+8
	mov x1, v16.d[0]                             // 13264
	add x0, x0, x1                               // 13268
	ldr s16, [x28, #28]                          // 13272 scratch+12
	mov x1, v16.d[0]                             // 13276
	add x0, x0, x1                               // 13280
	mov w0, w0                                   // 13284
	ldr x30, [sp], #16                           // 13288
	ret                                          // 13292
	.fill 16, 1, 0

// minus(uint32_t *restrict a, uint64_t a_len, const uint32_t *b, uint64_t b_len)
// frame of 48 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_minus:
	str x30, [sp, #-16]!                         // 13312
	// for (uint64_t i = 0; i < a_len; i++) {
	//   a[i] = a[i] + 8380417 - b[i];
	// }
	mov x0, #57345                               // 13316
	movk x0, #127, lsl #16                       // 13320
	dup v0.4s, w0                                // 13324
	ldr x1, [x28, #16]                           // 13328 a_len
	and x2, x1, #0x3                             // 13332
	sub x2, x1, x2                               // 13336
	cmp x2, #0                                   // 13340
	b.ls .L13404                                 // 13344
	mov x27, #0                                  // 13348
	ldr x26, [x28, #8]                           // 13352 a
	ldr x25, [x28, #24]                          // 13356 b
.L13360:
	add x0, x26, x27, lsl #2                     // 13360
	ldr q1, [x0]                                 // 13364
	add v1.4s, v1.4s, v0.4s                      // 13368
	add x0, x25, x27, lsl #2                     // 13372
	ldr q2, [x0]                                 // 13376
	sub v1.4s, v1.4s, v2.4s                      // 13380
	add x0, x26, x27, lsl #2                     // 13384
	str q1, [x0]                                 // 13388
	add x27, x27, #4                             // 13392
	cmp x27, x2                                  // 13396
	b.lo .L13360                                 // 13400
.L13404:
	cmp x2, x1                                   // 13404
	b.hs .L13472                                 // 13408
	ldr x27, [x28, #8]                           // 13412 a
	ldr x26, [x28, #24]                          // 13416 b
	mov x25, #57345                              // 13420
	movk x25, #127, lsl #16                      // 13424
.L13428:
	ldr s16, [x27, x2, lsl #2]                   // 13428 a
	mov x0, v16.d[0]                             // 13432
	add w0, w0, w25                              // 13436
	ldr s16, [x26, x2, lsl #2]                   // 13440 b
	mov x3, v16.d[0]                             // 13444
	sub w0, w0, w3                               // 13448
	add x3, x27, x2, lsl #2                      // 13452
	str w0, [x3]                                 // 13456
	add x2, x2, #1                               // 13460
	cmp x2, x1                                   // 13464
	b.lo .L13428                                 // 13468
.L13472:
	mov x0, #0                                   // 13472
	ldr x30, [sp], #16                           // 13476
	ret                                          // 13480
	.fill 4, 1, 0

// high11(uint32_t w[restrict 1280], const uint32_t v[1280])
// frame of 32 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_high11:
	str x30, [sp, #-16]!                         // 13488
	// for (uint64_t i = 0; i < 1280; i++) {
	//   w[i] = w[i] + 8381441 - (v[i] >> 11);
	// }
	mov x0, #58369                               // 13492
	movk x0, #127, lsl #16                       // 13496
	dup v0.4s, w0                                // 13500
	mov x27, #0                                  // 13504
	ldr x26, [x28, #8]                           // 13508 w
	ldr x25, [x28, #16]                          // 13512 v
.L13516:
	add x0, x26, x27, lsl #2                     // 13516
	ldr q1, [x0]                                 // 13520
	add v1.4s, v1.4s, v0.4s                      // 13524
	add x0, x25, x27, lsl #2                     // 13528
	ldr q2, [x0]                                 // 13532
	ushr v2.4s, v2.4s, #11                       // 13536
	sub v1.4s, v1.4s, v2.4s                      // 13540
	add x0, x26, x27, lsl #2                     // 13544
	str q1, [x0]                                 // 13548
	add x27, x27, #4                             // 13552
	cmp x27, #1280                               // 13556
	b.lo .L13516                                 // 13560
	mov x0, #0                                   // 13564
	ldr x30, [sp], #16                           // 13568
	ret                                          // 13572
	.fill 8, 1, 0

// lift11(uint32_t a[restrict 1280])
// frame of 16 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_lift11:
	str x30, [sp, #-16]!                         // 13584
	// for (uint64_t i = 0; i < 1280; i++) {
	//   a[i] += 2098176;
	// }
	mov x0, #1024                                // 13588
	movk x0, #32, lsl #16                        // 13592
	dup v0.4s, w0                                // 13596
	mov x27, #0                                  // 13600
	ldr x26, [x28, #8]                           // 13604 a
.L13608:
	add x0, x26, x27, lsl #2                     // 13608
	ldr q1, [x0]                                 // 13612
	add v1.4s, v1.4s, v0.4s                      // 13616
	add x0, x26, x27, lsl #2                     // 13620
	str q1, [x0]                                 // 13624
	add x27, x27, #4                             // 13628
	cmp x27, #1280                               // 13632
	b.lo .L13608                                 // 13636
	mov x0, #0                                   // 13640
	ldr x30, [sp], #16                           // 13644
	ret                                          // 13648
	.fill 12, 1, 0

// fcmul(uint32_t *restrict v, uint64_t v_len, const uint32_t *s, uint64_t s_len, const uint32_t c[256])
// frame of 48 bytes at x28: arguments and saved values from 0
m_fcmul:
	str x30, [sp, #-16]!                         // 13664
	// for (uint64_t i = 0, i_end = v_len >> 8; i < i_end; i++) {
	ldr x0, [x28, #16]                           // 13668 v_len
	lsr x0, x0, #8                               // 13672
	cmp x0, #0                                   // 13676
	b.ls .L13868                                 // 13680
	str x0, [x28, #16]                           // 13684 i_end
	mov x27, #0                                  // 13688
	ldr x26, [x28, #8]                           // 13692 v
	ldr x25, [x28, #24]                          // 13696 s
	ldr x24, [x28, #40]                          // 13700 c
.L13704:
	//   for (uint64_t j = 0; j < 256; j++) {
	mov x23, #0                                  // 13704
	mov x22, #256                                // 13708
	mov x21, #57343                              // 13712
	movk x21, #64639, lsl #16                    // 13716
	mov x20, #57345                              // 13720
	movk x20, #127, lsl #16                      // 13724
.L13728:
	//     uint32_t mont_r = p_mont((uint64_t)c[j] * s[256 * i + j]);   [c=x24 j=x23 i=x27 s=x25]
	ldr s16, [x24, x23, lsl #2]                  // 13728 c
	mov x0, v16.d[0]                             // 13732
	mul x1, x22, x27                             // 13736
	add x1, x1, x23                              // 13740
	ldr s16, [x25, x1, lsl #2]                   // 13744 s
	mov x1, v16.d[0]                             // 13748
	mul x0, x0, x1                               // 13752
	//       mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x0]
	mov w1, w0                                   // 13756
	mul w1, w1, w21                              // 13760
	//       mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x1 p=x0]
	mul x1, x1, x20                              // 13764
	add x0, x0, x1                               // 13768
	lsr x0, x0, #32                              // 13772
	//     v[256 * i + j] = mont_r;   [i=x27 j=x23 v=x26 mont_r=x0]
	mul x1, x22, x27                             // 13776
	add x1, x1, x23                              // 13780
	str w0, [x26, x1, lsl #2]                    // 13784 v
	//   }   [j=x23]
	add x23, x23, #1                             // 13788
	cmp x23, #256                                // 13792
	b.lo .L13728                                 // 13796
	//   p_backward(v + 256 * i);   [i=x27 v=x26]
	mul x0, x22, x27                             // 13800
	add x0, x26, x0, lsl #2                      // 13804
	str x27, [x28, #32]                          // 13808 i
	str x0, [x28, #56]                           // 13812 argument a
	ldr x0, [x28]                                // 13816 io
	str x0, [x28, #48]                           // 13820 argument io
	add x28, x28, #48                            // 13824
	bl m_backward                                // 13828
	sub x28, x28, #48                            // 13832
	// }
	ldr x0, [x28, #32]                           // 13836 i
	add x27, x0, #1                              // 13840
	ldr x26, [x28, #8]                           // 13844 v
	ldr x25, [x28, #24]                          // 13848 s
	ldr x24, [x28, #40]                          // 13852 c
	ldr x0, [x28, #16]                           // 13856 i_end
	cmp x27, x0                                  // 13860
	b.lo .L13704                                 // 13864
.L13868:
	mov x0, #0                                   // 13868
	ldr x30, [sp], #16                           // 13872
	ret                                          // 13876
	.fill 8, 1, 0

// open_ball(uint32_t c[restrict 256], const uint8_t ct[48])
// frame of 288 bytes at x28: arguments and saved values from 0, s from 32
m_open_ball:
	str x30, [sp, #-16]!                         // 13888
	eor v0.16b, v0.16b, v0.16b                   // 13892
	add x0, x28, #32                             // 13896 &s
	add x1, x28, #288                            // 13900 &next frame
.L13904:
	str q0, [x0]                                 // 13904 zeros
	add x0, x0, #16                              // 13908
	cmp x0, x1                                   // 13912
	b.lo .L13904                                 // 13916
	// p_shake256_1(ct, 48, s, 256);
	ldr x0, [x28]                                // 13920 io
	str x0, [x28, #288]                          // 13924 argument io
	ldr x2, [x28, #16]                           // 13928 ct
	str x2, [x28, #296]                          // 13932 argument m0
	mov x2, #48                                  // 13936
	str x2, [x28, #304]                          // 13940 argument m0_len
	add x3, x28, #32                             // 13944 &s
	str x3, [x28, #312]                          // 13948 argument out
	mov x4, #256                                 // 13952
	str x4, [x28, #320]                          // 13956 argument out_len
	add x28, x28, #288                           // 13960
	bl m_shake256_1                              // 13964
	sub x28, x28, #288                           // 13968
	// p_vzero(c, 256);
	ldr x0, [x28]                                // 13972 io
	str x0, [x28, #288]                          // 13976 argument io
	ldr x1, [x28, #8]                            // 13980 c
	str x1, [x28, #296]                          // 13984 argument a
	mov x2, #256                                 // 13988
	str x2, [x28, #304]                          // 13992 argument a_len
	add x28, x28, #288                           // 13996
	bl m_vzero                                   // 14000
	sub x28, x28, #288                           // 14004
	// uint64_t signs = p_load64(s);
	//   load64: uint32_t load32_r = p_load32(s);
	//   load64: uint32_t load32_r_2 = p_load32(s + 4);
	//   load64: return load32_r + ((uint64_t)load32_r_2 << 32);
	ldr x0, [x28, #32]                           // 14008 s
	// uint64_t i = 207;
	// for (uint64_t t = 8; t < 256; t++) {
	mov x27, #207                                // 14012
	mov x26, #8                                  // 14016
	ldr x25, [x28, #8]                           // 14020 c
	add x24, x28, #32                            // 14024 &s
	mov x23, #57343                              // 14028
	movk x23, #127, lsl #16                      // 14032
.L14036:
	//   uint64_t j = s[t];   [t=x26]
	ldrb w1, [x24, x26]                          // 14036 s
	//   if (i < 256 && j <= i) {   [i=x27 j=x1]
	cmp x27, #256                                // 14040
	cset w2, lo                                  // 14044
	cmp x1, x27                                  // 14048
	cset w3, ls                                  // 14052
	and w2, w2, w3                               // 14056
	cmp x2, #0                                   // 14060
	b.eq .L14108                                 // 14064
	//     c[i] = c[j];   [c=x25 j=x1 i=x27]
	ldr s16, [x25, x1, lsl #2]                   // 14068 c
	mov x2, v16.d[0]                             // 14072
	str w2, [x25, x27, lsl #2]                   // 14076 c
	//     c[j] = (uint32_t)(1 + 8380415 * ((signs >> (i - 207)) & 1));   [i=x27 signs=x0 c=x25 j=x1]
	sub x2, x27, #207                            // 14080
	lsr x2, x0, x2                               // 14084
	and x2, x2, #0x1                             // 14088
	mul x2, x23, x2                              // 14092
	add x2, x2, #1                               // 14096
	str w2, [x25, x1, lsl #2]                    // 14100 c
	//     i += 1;   [i=x27]
	add x27, x27, #1                             // 14104
.L14108:
	// }   [t=x26]
	add x26, x26, #1                             // 14108
	cmp x26, #256                                // 14112
	b.lo .L14036                                 // 14116
	// p_fntt(c);   [c=x25]
	str x27, [x28, #16]                          // 14120 i
	str x25, [x28, #296]                         // 14124 argument a
	ldr x0, [x28]                                // 14128 io
	str x0, [x28, #288]                          // 14132 argument io
	add x28, x28, #288                           // 14136
	bl m_fntt                                    // 14140
	sub x28, x28, #288                           // 14144
	// return i >> 8;
	ldr x0, [x28, #16]                           // 14148 i
	lsr x0, x0, #8                               // 14152
	ldr x30, [sp], #16                           // 14156
	ret                                          // 14160
	.fill 12, 1, 0

// vzero(uint32_t *restrict a, uint64_t a_len)
// frame of 32 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_vzero:
	str x30, [sp, #-16]!                         // 14176
	// for (uint64_t i = 0; i < a_len; i++) {
	//   a[i] = 0;
	// }
	ldr x0, [x28, #16]                           // 14180 a_len
	and x1, x0, #0x3                             // 14184
	sub x1, x0, x1                               // 14188
	cmp x1, #0                                   // 14192
	b.ls .L14232                                 // 14196
	mov x27, #0                                  // 14200
	ldr x26, [x28, #8]                           // 14204 a
.L14208:
	add x2, x26, x27, lsl #2                     // 14208
	eor v0.16b, v0.16b, v0.16b                   // 14212
	str q0, [x2]                                 // 14216
	add x27, x27, #4                             // 14220
	cmp x27, x1                                  // 14224
	b.lo .L14208                                 // 14228
.L14232:
	cmp x1, x0                                   // 14232
	b.hs .L14268                                 // 14236
	ldr x27, [x28, #8]                           // 14240 a
	mov x26, #0                                  // 14244
.L14248:
	add x2, x27, x1, lsl #2                      // 14248
	str w26, [x2]                                // 14252
	add x1, x1, #1                               // 14256
	cmp x1, x0                                   // 14260
	b.lo .L14248                                 // 14264
.L14268:
	mov x0, #0                                   // 14268
	ldr x30, [sp], #16                           // 14272
	ret                                          // 14276
	.fill 8, 1, 0

// commit_to(uint64_t k, uint8_t ct[restrict 48], uint32_t y[restrict 1280], uint32_t w[restrict 1536], const uint32_t A[7680], const uint8_t mu[64], const uint8_t rho[64])
// frame of 832 bytes at x28: arguments and saved values from 0, b from 64
m_commit_to:
	str x30, [sp, #-16]!                         // 14288
	eor v0.16b, v0.16b, v0.16b                   // 14292
	add x0, x28, #64                             // 14296 &b
	add x1, x28, #832                            // 14300 &next frame
.L14304:
	str q0, [x0]                                 // 14304 zeros
	add x0, x0, #16                              // 14308
	cmp x0, x1                                   // 14312
	b.lo .L14304                                 // 14316
	// p_mask(k, y, rho);
	ldr x0, [x28]                                // 14320 io
	str x0, [x28, #832]                          // 14324 argument io
	ldr x2, [x28, #8]                            // 14328 k
	str x2, [x28, #840]                          // 14332 argument k
	ldr x2, [x28, #24]                           // 14336 y
	str x2, [x28, #848]                          // 14340 argument y
	ldr x3, [x28, #56]                           // 14344 rho
	str x3, [x28, #856]                          // 14348 argument rho
	add x28, x28, #832                           // 14352
	bl m_mask                                    // 14356
	sub x28, x28, #832                           // 14360
	// p_famul(w, A, y);
	ldr x0, [x28]                                // 14364 io
	str x0, [x28, #832]                          // 14368 argument io
	ldr x1, [x28, #32]                           // 14372 w
	str x1, [x28, #840]                          // 14376 argument w
	ldr x2, [x28, #40]                           // 14380 A
	str x2, [x28, #848]                          // 14384 argument A
	ldr x2, [x28, #24]                           // 14388 y
	str x2, [x28, #856]                          // 14392 argument y
	add x28, x28, #832                           // 14396
	bl m_famul                                   // 14400
	sub x28, x28, #832                           // 14404
	// for (uint64_t n = 0; n < 768; n++) {
	mov x27, #0                                  // 14408
	ldr x26, [x28, #32]                          // 14412 w
	mov x25, #2                                  // 14416
	mov x24, #1025                               // 14420
	add x23, x28, #64                            // 14424 &b
	mov x22, #16                                 // 14428
.L14432:
	//   uint32_t top_r = p_top(w[2 * n]);   [n=x27 w=x26]
	mul x0, x25, x27                             // 14432
	ldr s16, [x26, x0, lsl #2]                   // 14436 w
	mov x0, v16.d[0]                             // 14440
	//     top: return (((a + 127) >> 7) * 1025 + 2097152) >> 22;   [a=x0]
	add w0, w0, #127                             // 14444
	lsr w0, w0, #7                               // 14448
	mul w0, w0, w24                              // 14452
	add w0, w0, #512, lsl #12                    // 14456
	lsr w0, w0, #22                              // 14460
	//   uint32_t top_r_2 = p_top(w[2 * n + 1]);   [n=x27 w=x26]
	mul x1, x25, x27                             // 14464
	add x2, x26, #4                              // 14468
	ldr s16, [x2, x1, lsl #2]                    // 14472
	mov x1, v16.d[0]                             // 14476
	//     top: return (((a + 127) >> 7) * 1025 + 2097152) >> 22;   [a=x1]
	add w1, w1, #127                             // 14480
	lsr w1, w1, #7                               // 14484
	mul w1, w1, w24                              // 14488
	add w1, w1, #512, lsl #12                    // 14492
	lsr w1, w1, #22                              // 14496
	//   b[n] = (uint8_t)((top_r & 15) + 16 * (top_r_2 & 15));   [top_r=x0 top_r_2=x1 n=x27]
	and w0, w0, #0xf                             // 14500
	and w1, w1, #0xf                             // 14504
	mul w1, w22, w1                              // 14508
	add w0, w0, w1                               // 14512
	strb w0, [x23, x27]                          // 14516 b
	// }   [n=x27]
	add x27, x27, #1                             // 14520
	cmp x27, #768                                // 14524
	b.lo .L14432                                 // 14528
	// p_shake256_2(mu, 64, b, 768, ct, 48);
	str x23, [x28, #856]                         // 14532 argument m1
	ldr x0, [x28]                                // 14536 io
	str x0, [x28, #832]                          // 14540 argument io
	ldr x0, [x28, #48]                           // 14544 mu
	str x0, [x28, #840]                          // 14548 argument m0
	mov x0, #64                                  // 14552
	str x0, [x28, #848]                          // 14556 argument m0_len
	mov x1, #768                                 // 14560
	str x1, [x28, #864]                          // 14564 argument m1_len
	ldr x2, [x28, #16]                           // 14568 ct
	str x2, [x28, #872]                          // 14572 argument out
	mov x2, #48                                  // 14576
	str x2, [x28, #880]                          // 14580 argument out_len
	add x28, x28, #832                           // 14584
	bl m_shake256_2                              // 14588
	sub x28, x28, #832                           // 14592
	mov x0, #0                                   // 14596
	ldr x30, [sp], #16                           // 14600
	ret                                          // 14604
	.fill 16, 1, 0

// mask(uint64_t k, uint32_t y[restrict 1280], const uint8_t rho[64])
// frame of 704 bytes at x28: arguments and saved values from 0, b from 48, ix from 688
m_mask:
	str x30, [sp, #-16]!                         // 14624
	eor v0.16b, v0.16b, v0.16b                   // 14628
	add x0, x28, #48                             // 14632 &b
	add x1, x28, #704                            // 14636 &next frame
.L14640:
	str q0, [x0]                                 // 14640 zeros
	add x0, x0, #16                              // 14644
	cmp x0, x1                                   // 14648
	b.lo .L14640                                 // 14652
	// for (uint64_t r = 0; r < 5; r++) {
	mov x27, #0                                  // 14656
	ldr x26, [x28]                               // 14660 io
	ldr x25, [x28, #8]                           // 14664 k
	ldr x24, [x28, #24]                          // 14668 rho
.L14672:
	//   ix[0] = (uint8_t)(k + r);   [k=x25 r=x27]
	add x0, x25, x27                             // 14672
	uxtb w0, w0                                  // 14676
	strb w0, [x28, #688]                         // 14680 ix
	//   ix[1] = (uint8_t)((k + r) >> 8);   [k=x25 r=x27]
	add x0, x25, x27                             // 14684
	lsr x0, x0, #8                               // 14688
	uxtb w0, w0                                  // 14692
	strb w0, [x28, #689]                         // 14696 ix+1
	//   p_shake256_2(rho, 64, ix, 2, b, 640);   [rho=x24 io=x26]
	str x27, [x28, #32]                          // 14700 r
	str x26, [x28, #704]                         // 14704 argument io
	str x24, [x28, #712]                         // 14708 argument m0
	mov x0, #64                                  // 14712
	str x0, [x28, #720]                          // 14716 argument m0_len
	add x1, x28, #688                            // 14720 &ix
	str x1, [x28, #728]                          // 14724 argument m1
	mov x2, #2                                   // 14728
	str x2, [x28, #736]                          // 14732 argument m1_len
	add x3, x28, #48                             // 14736 &b
	str x3, [x28, #744]                          // 14740 argument out
	mov x4, #640                                 // 14744
	str x4, [x28, #752]                          // 14748 argument out_len
	add x28, x28, #704                           // 14752
	bl m_shake256_2                              // 14756
	sub x28, x28, #704                           // 14760
	//   p_unpack20(y + 256 * r, 256, b, 640);
	mov x0, #256                                 // 14764
	ldr x1, [x28, #32]                           // 14768 r
	mul x2, x0, x1                               // 14772
	ldr x3, [x28, #16]                           // 14776 y
	add x2, x3, x2, lsl #2                       // 14780
	str x2, [x28, #712]                          // 14784 argument a
	str x0, [x28, #720]                          // 14788 argument a_len
	ldr x2, [x28]                                // 14792 io
	str x2, [x28, #704]                          // 14796 argument io
	add x4, x28, #48                             // 14800 &b
	str x4, [x28, #728]                          // 14804 argument o
	mov x5, #640                                 // 14808
	str x5, [x28, #736]                          // 14812 argument o_len
	add x28, x28, #704                           // 14816
	bl m_unpack20                                // 14820
	sub x28, x28, #704                           // 14824
	// }
	ldr x0, [x28, #32]                           // 14828 r
	add x27, x0, #1                              // 14832
	ldr x26, [x28]                               // 14836 io
	ldr x25, [x28, #8]                           // 14840 k
	ldr x24, [x28, #24]                          // 14844 rho
	cmp x27, #5                                  // 14848
	b.lo .L14672                                 // 14852
	// p_ffrom(524288, y, 1280);   [io=x26]
	str x26, [x28, #704]                         // 14856 argument io
	mov x0, #524288                              // 14860
	str x0, [x28, #712]                          // 14864 argument x
	ldr x1, [x28, #16]                           // 14868 y
	str x1, [x28, #720]                          // 14872 argument a
	mov x1, #1280                                // 14876
	str x1, [x28, #728]                          // 14880 argument a_len
	add x28, x28, #704                           // 14884
	bl m_ffrom                                   // 14888
	sub x28, x28, #704                           // 14892
	mov x0, #0                                   // 14896
	ldr x30, [sp], #16                           // 14900
	ret                                          // 14904
	.fill 4, 1, 0

// unpack20(uint32_t *restrict a, uint64_t a_len, const uint8_t *o, uint64_t o_len)
// frame of 48 bytes at x28: arguments and saved values from 0
m_unpack20:
	str x30, [sp, #-16]!                         // 14912
	// for (uint64_t i = 0, i_end = a_len >> 1; i < i_end; i++) {
	ldr x0, [x28, #16]                           // 14916 a_len
	lsr x0, x0, #1                               // 14920
	cmp x0, #0                                   // 14924
	b.ls .L15028                                 // 14928
	mov x27, #0                                  // 14932
	ldr x26, [x28, #8]                           // 14936 a
	ldr x25, [x28, #24]                          // 14940 o
	mov x24, #5                                  // 14944
	mov x23, #2                                  // 14948
.L14952:
	//   uint32_t load32_r = p_load32(o + 5 * i);   [i=x27 o=x25]
	mul x1, x24, x27                             // 14952
	add x1, x25, x1                              // 14956
	//     load32: return s[0] + ((uint32_t)s[1] << 8) + ((uint32_t)s[2] << 16) + ((uint32_t)s[3] << 24);
	ldr s16, [x1]                                // 14960
	mov x1, v16.d[0]                             // 14964
	//   a[2 * i] = load32_r & 0xfffff;   [i=x27 load32_r=x1 a=x26]
	mul x2, x23, x27                             // 14968
	and w1, w1, #0xfffff                         // 14972
	str w1, [x26, x2, lsl #2]                    // 14976 a
	//   uint32_t load32_r_2 = p_load32(o + (5 * i + 1));   [i=x27 o=x25]
	mul x1, x24, x27                             // 14980
	add x2, x25, #1                              // 14984
	add x1, x2, x1                               // 14988
	//     load32: return s[0] + ((uint32_t)s[1] << 8) + ((uint32_t)s[2] << 16) + ((uint32_t)s[3] << 24);
	ldr s16, [x1]                                // 14992
	mov x1, v16.d[0]                             // 14996
	//   a[2 * i + 1] = load32_r_2 >> 12;   [i=x27 load32_r_2=x1 a=x26]
	mul x2, x23, x27                             // 15000
	lsr w1, w1, #12                              // 15004
	add x3, x26, #4                              // 15008
	str w1, [x3, x2, lsl #2]                     // 15012
	// }   [i=x27 i_end=x0]
	add x27, x27, #1                             // 15016
	cmp x27, x0                                  // 15020
	b.lo .L14952                                 // 15024
.L15028:
	mov x0, #0                                   // 15028
	ldr x30, [sp], #16                           // 15032
	ret                                          // 15036
	.fill 16, 1, 0

// unpack13(uint32_t *restrict a, uint64_t a_len, const uint8_t *o, uint64_t o_len)
// frame of 48 bytes at x28: arguments and saved values from 0
m_unpack13:
	str x30, [sp, #-16]!                         // 15056
	// for (uint64_t i = 0, i_end = a_len >> 3; i < i_end; i++) {
	ldr x0, [x28, #16]                           // 15060 a_len
	lsr x0, x0, #3                               // 15064
	cmp x0, #0                                   // 15068
	b.ls .L15284                                 // 15072
	mov x27, #0                                  // 15076
	ldr x26, [x28, #8]                           // 15080 a
	ldr x25, [x28, #24]                          // 15084 o
	mov x24, #8                                  // 15088
	mov x23, #13                                 // 15092
.L15096:
	//   uint64_t x = p_load64(o + 13 * i);   [i=x27 o=x25]
	mul x1, x23, x27                             // 15096
	add x1, x25, x1                              // 15100
	//     load64: uint32_t load32_r = p_load32(s);
	//     load64: uint32_t load32_r_2 = p_load32(s + 4);
	//     load64: return load32_r + ((uint64_t)load32_r_2 << 32);
	ldr x1, [x1]                                 // 15104
	//   uint64_t y = p_load64(o + (13 * i + 5));   [i=x27 o=x25]
	mul x2, x23, x27                             // 15108
	add x3, x25, #5                              // 15112
	add x2, x3, x2                               // 15116
	//     load64: uint32_t load32_r = p_load32(s);
	//     load64: uint32_t load32_r_2 = p_load32(s + 4);
	//     load64: return load32_r + ((uint64_t)load32_r_2 << 32);
	ldr x2, [x2]                                 // 15120
	//   a[8 * i] = (uint32_t)(x & 0x1fff);   [i=x27 x=x1 a=x26]
	mul x3, x24, x27                             // 15124
	and x4, x1, #0x1fff                          // 15128
	str w4, [x26, x3, lsl #2]                    // 15132 a
	//   a[8 * i + 1] = (uint32_t)((x >> 13) & 0x1fff);   [i=x27 x=x1 a=x26]
	mul x3, x24, x27                             // 15136
	lsr x4, x1, #13                              // 15140
	and x4, x4, #0x1fff                          // 15144
	add x5, x26, #4                              // 15148
	str w4, [x5, x3, lsl #2]                     // 15152
	//   a[8 * i + 2] = (uint32_t)((x >> 26) & 0x1fff);   [i=x27 x=x1 a=x26]
	mul x3, x24, x27                             // 15156
	lsr x4, x1, #26                              // 15160
	and x4, x4, #0x1fff                          // 15164
	add x5, x26, #8                              // 15168
	str w4, [x5, x3, lsl #2]                     // 15172
	//   a[8 * i + 3] = (uint32_t)((x >> 39) & 0x1fff);   [i=x27 x=x1 a=x26]
	mul x3, x24, x27                             // 15176
	lsr x1, x1, #39                              // 15180
	and x1, x1, #0x1fff                          // 15184
	add x4, x26, #12                             // 15188
	str w1, [x4, x3, lsl #2]                     // 15192
	//   a[8 * i + 4] = (uint32_t)((y >> 12) & 0x1fff);   [i=x27 y=x2 a=x26]
	mul x1, x24, x27                             // 15196
	lsr x3, x2, #12                              // 15200
	and x3, x3, #0x1fff                          // 15204
	add x4, x26, #16                             // 15208
	str w3, [x4, x1, lsl #2]                     // 15212
	//   a[8 * i + 5] = (uint32_t)((y >> 25) & 0x1fff);   [i=x27 y=x2 a=x26]
	mul x1, x24, x27                             // 15216
	lsr x3, x2, #25                              // 15220
	and x3, x3, #0x1fff                          // 15224
	add x4, x26, #20                             // 15228
	str w3, [x4, x1, lsl #2]                     // 15232
	//   a[8 * i + 6] = (uint32_t)((y >> 38) & 0x1fff);   [i=x27 y=x2 a=x26]
	mul x1, x24, x27                             // 15236
	lsr x3, x2, #38                              // 15240
	and x3, x3, #0x1fff                          // 15244
	add x4, x26, #24                             // 15248
	str w3, [x4, x1, lsl #2]                     // 15252
	//   a[8 * i + 7] = (uint32_t)(y >> 51);   [i=x27 y=x2 a=x26]
	mul x1, x24, x27                             // 15256
	lsr x2, x2, #51                              // 15260
	add x3, x26, #28                             // 15264
	str w2, [x3, x1, lsl #2]                     // 15268
	// }   [i=x27 i_end=x0]
	add x27, x27, #1                             // 15272
	cmp x27, x0                                  // 15276
	b.lo .L15096                                 // 15280
.L15284:
	mov x0, #0                                   // 15284
	ldr x30, [sp], #16                           // 15288
	ret                                          // 15292
	.fill 16, 1, 0

// secrets(uint32_t s[restrict 1536], const uint8_t x[1408])
// frame of 5152 bytes at x28: arguments and saved values from 0, t from 32
m_secrets:
	str x30, [sp, #-16]!                         // 15312
	eor v0.16b, v0.16b, v0.16b                   // 15316
	add x0, x28, #32                             // 15320 &t
	add x1, x28, #1, lsl #12                     // 15324
	add x1, x1, #1056                            // 15328 &next frame
.L15332:
	str q0, [x0]                                 // 15332 zeros
	add x0, x0, #16                              // 15336
	cmp x0, x1                                   // 15340
	b.lo .L15332                                 // 15344
	// p_unpack4(t, 1280, x, 640);
	ldr x0, [x28]                                // 15348 io
	str x0, [x28, #5152]                         // 15352 argument io
	add x2, x28, #32                             // 15356 &t
	str x2, [x28, #5160]                         // 15360 argument a
	mov x3, #1280                                // 15364
	str x3, [x28, #5168]                         // 15368 argument a_len
	ldr x4, [x28, #16]                           // 15372 x
	str x4, [x28, #5176]                         // 15376 argument o
	mov x5, #640                                 // 15380
	str x5, [x28, #5184]                         // 15384 argument o_len
	add x28, x28, #1, lsl #12                    // 15388
	add x28, x28, #1056                          // 15392
	bl m_unpack4                                 // 15396
	sub x28, x28, #1, lsl #12                    // 15400
	sub x28, x28, #1056                          // 15404
	// p_unpack4(s, 1536, x + 640, 768);
	ldr x0, [x28, #16]                           // 15408 x
	add x0, x0, #640                             // 15412
	str x0, [x28, #5176]                         // 15416 argument o
	ldr x0, [x28]                                // 15420 io
	str x0, [x28, #5152]                         // 15424 argument io
	ldr x1, [x28, #8]                            // 15428 s
	str x1, [x28, #5160]                         // 15432 argument a
	mov x2, #1536                                // 15436
	str x2, [x28, #5168]                         // 15440 argument a_len
	mov x3, #768                                 // 15444
	str x3, [x28, #5184]                         // 15448 argument o_len
	add x28, x28, #1, lsl #12                    // 15452
	add x28, x28, #1056                          // 15456
	bl m_unpack4                                 // 15460
	sub x28, x28, #1, lsl #12                    // 15464
	sub x28, x28, #1056                          // 15468
	// p_joint(s, t);
	ldr x0, [x28]                                // 15472 io
	str x0, [x28, #5152]                         // 15476 argument io
	ldr x1, [x28, #8]                            // 15480 s
	str x1, [x28, #5160]                         // 15484 argument a
	add x2, x28, #32                             // 15488 &t
	str x2, [x28, #5168]                         // 15492 argument b
	add x28, x28, #1, lsl #12                    // 15496
	add x28, x28, #1056                          // 15500
	bl m_joint                                   // 15504
	sub x28, x28, #1, lsl #12                    // 15508
	sub x28, x28, #1056                          // 15512
	// p_turn(4, s + 1280, 256);
	ldr x0, [x28, #8]                            // 15516 s
	mov x1, #5120                                // 15520
	add x2, x0, x1                               // 15524
	str x2, [x28, #5168]                         // 15528 argument a
	ldr x2, [x28]                                // 15532 io
	str x2, [x28, #5152]                         // 15536 argument io
	mov x3, #4                                   // 15540
	str x3, [x28, #5160]                         // 15544 argument x
	mov x4, #256                                 // 15548
	str x4, [x28, #5176]                         // 15552 argument a_len
	add x28, x28, #1, lsl #12                    // 15556
	add x28, x28, #1056                          // 15560
	bl m_turn                                    // 15564
	sub x28, x28, #1, lsl #12                    // 15568
	sub x28, x28, #1056                          // 15572
	// p_lower(s, 1536);
	ldr x0, [x28]                                // 15576 io
	str x0, [x28, #5152]                         // 15580 argument io
	ldr x1, [x28, #8]                            // 15584 s
	str x1, [x28, #5160]                         // 15588 argument a
	mov x2, #1536                                // 15592
	str x2, [x28, #5168]                         // 15596 argument a_len
	add x28, x28, #1, lsl #12                    // 15600
	add x28, x28, #1056                          // 15604
	bl m_lower                                   // 15608
	sub x28, x28, #1, lsl #12                    // 15612
	sub x28, x28, #1056                          // 15616
	// p_fntts(s, 1536);
	ldr x0, [x28]                                // 15620 io
	str x0, [x28, #5152]                         // 15624 argument io
	ldr x0, [x28, #8]                            // 15628 s
	str x0, [x28, #5160]                         // 15632 argument a
	mov x0, #1536                                // 15636
	str x0, [x28, #5168]                         // 15640 argument a_len
	add x28, x28, #1, lsl #12                    // 15644
	add x28, x28, #1056                          // 15648
	bl m_fntts                                   // 15652
	sub x28, x28, #1, lsl #12                    // 15656
	sub x28, x28, #1056                          // 15660
	mov x0, #0                                   // 15664
	ldr x30, [sp], #16                           // 15668
	ret                                          // 15672
	.fill 4, 1, 0

// fntts(uint32_t *restrict a, uint64_t a_len)
// frame of 32 bytes at x28: arguments and saved values from 0
m_fntts:
	str x30, [sp, #-16]!                         // 15680
	// for (uint64_t i = 0, i_end = a_len >> 8; i < i_end; i++) {
	ldr x0, [x28, #16]                           // 15684 a_len
	lsr x0, x0, #8                               // 15688
	cmp x0, #0                                   // 15692
	b.ls .L15780                                 // 15696
	str x0, [x28, #16]                           // 15700 i_end
	mov x27, #0                                  // 15704
	ldr x26, [x28]                               // 15708 io
	ldr x25, [x28, #8]                           // 15712 a
.L15716:
	//   p_fntt(a + 256 * i);   [i=x27 a=x25 io=x26]
	mov x0, #256                                 // 15716
	mul x1, x0, x27                              // 15720
	add x1, x25, x1, lsl #2                      // 15724
	str x27, [x28, #24]                          // 15728 i
	str x26, [x28, #32]                          // 15732 argument io
	str x1, [x28, #40]                           // 15736 argument a
	add x28, x28, #32                            // 15740
	bl m_fntt                                    // 15744
	sub x28, x28, #32                            // 15748
	// }
	ldr x0, [x28, #24]                           // 15752 i
	add x27, x0, #1                              // 15756
	ldr x26, [x28]                               // 15760 io
	ldr x25, [x28, #8]                           // 15764 a
	ldr x0, [x28, #16]                           // 15768 i_end
	cmp x27, x0                                  // 15772
	b.lo .L15716                                 // 15776
.L15780:
	mov x0, #0                                   // 15780
	ldr x30, [sp], #16                           // 15784
	ret                                          // 15788
	.fill 16, 1, 0

// fntt(uint32_t a[restrict 256])
// frame of 16 bytes at x28: arguments and saved values from 0
m_fntt:
	str x30, [sp, #-16]!                         // 15808
	// p_forth(a);
	ldr x0, [x28]                                // 15812 io
	str x0, [x28, #16]                           // 15816 argument io
	ldr x1, [x28, #8]                            // 15820 a
	str x1, [x28, #24]                           // 15824 argument a
	add x28, x28, #16                            // 15828
	bl m_forth                                   // 15832
	sub x28, x28, #16                            // 15836
	// p_fold(a, 256);
	ldr x0, [x28]                                // 15840 io
	str x0, [x28, #16]                           // 15844 argument io
	ldr x1, [x28, #8]                            // 15848 a
	str x1, [x28, #24]                           // 15852 argument a
	mov x2, #256                                 // 15856
	str x2, [x28, #32]                           // 15860 argument a_len
	add x28, x28, #16                            // 15864
	bl m_fold                                    // 15868
	sub x28, x28, #16                            // 15872
	// p_lower(a, 256);
	ldr x0, [x28]                                // 15876 io
	str x0, [x28, #16]                           // 15880 argument io
	ldr x0, [x28, #8]                            // 15884 a
	str x0, [x28, #24]                           // 15888 argument a
	mov x0, #256                                 // 15892
	str x0, [x28, #32]                           // 15896 argument a_len
	add x28, x28, #16                            // 15900
	bl m_lower                                   // 15904
	sub x28, x28, #16                            // 15908
	mov x0, #0                                   // 15912
	ldr x30, [sp], #16                           // 15916
	ret                                          // 15920
	.fill 12, 1, 0

// joint(uint32_t a[restrict 1280], const uint32_t b[1280])
// frame of 32 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_joint:
	str x30, [sp, #-16]!                         // 15936
	// for (uint64_t i = 0; i < 1280; i++) {
	//   a[i] = 8388613 - b[i] - (a[i] << 11);
	// }
	mov x0, #5                                   // 15940
	movk x0, #128, lsl #16                       // 15944
	dup v0.4s, w0                                // 15948
	mov x27, #0                                  // 15952
	ldr x26, [x28, #8]                           // 15956 a
	ldr x25, [x28, #16]                          // 15960 b
.L15964:
	add x0, x25, x27, lsl #2                     // 15964
	ldr q1, [x0]                                 // 15968
	sub v1.4s, v0.4s, v1.4s                      // 15972
	add x0, x26, x27, lsl #2                     // 15976
	ldr q2, [x0]                                 // 15980
	shl v2.4s, v2.4s, #11                        // 15984
	sub v1.4s, v1.4s, v2.4s                      // 15988
	add x0, x26, x27, lsl #2                     // 15992
	str q1, [x0]                                 // 15996
	add x27, x27, #4                             // 16000
	cmp x27, #1280                               // 16004
	b.lo .L15964                                 // 16008
	mov x0, #0                                   // 16012
	ldr x30, [sp], #16                           // 16016
	ret                                          // 16020
	.fill 8, 1, 0

// unpack4(uint32_t *restrict a, uint64_t a_len, const uint8_t *o, uint64_t o_len)
// frame of 48 bytes at x28: arguments and saved values from 0
m_unpack4:
	str x30, [sp, #-16]!                         // 16032
	// for (uint64_t i = 0; i < o_len; i++) {
	ldr x0, [x28, #32]                           // 16036 o_len
	cmp x0, #0                                   // 16040
	b.ls .L16120                                 // 16044
	mov x27, #0                                  // 16048
	ldr x26, [x28, #8]                           // 16052 a
	ldr x25, [x28, #24]                          // 16056 o
	mov x24, #2                                  // 16060
.L16064:
	//   a[2 * i] = o[i] & 15;   [i=x27 o=x25 a=x26]
	mul x1, x24, x27                             // 16064
	ldr b16, [x25, x27]                          // 16068 o
	mov x2, v16.d[0]                             // 16072
	and w2, w2, #0xf                             // 16076
	str w2, [x26, x1, lsl #2]                    // 16080 a
	//   a[2 * i + 1] = o[i] >> 4;   [i=x27 o=x25 a=x26]
	mul x1, x24, x27                             // 16084
	ldr b16, [x25, x27]                          // 16088 o
	mov x2, v16.d[0]                             // 16092
	lsr w2, w2, #4                               // 16096
	add x3, x26, #4                              // 16100
	str w2, [x3, x1, lsl #2]                     // 16104
	// }   [i=x27]
	add x27, x27, #1                             // 16108
	cmp x27, x0                                  // 16112
	b.lo .L16064                                 // 16116
.L16120:
	mov x0, #0                                   // 16120
	ldr x30, [sp], #16                           // 16124
	ret                                          // 16128
	.fill 12, 1, 0

// bcopy(uint8_t *restrict a, uint64_t a_len, const uint8_t *b, uint64_t b_len)
// frame of 48 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_bcopy:
	str x30, [sp, #-16]!                         // 16144
	// for (uint64_t i = 0; i < a_len; i++) {
	//   a[i] = b[i];
	// }
	ldr x0, [x28, #16]                           // 16148 a_len
	and x1, x0, #0xf                             // 16152
	sub x1, x0, x1                               // 16156
	cmp x1, #0                                   // 16160
	b.ls .L16208                                 // 16164
	mov x27, #0                                  // 16168
	ldr x26, [x28, #8]                           // 16172 a
	ldr x25, [x28, #24]                          // 16176 b
.L16180:
	add x2, x25, x27                             // 16180
	ldr q0, [x2]                                 // 16184
	add x2, x26, x27                             // 16188
	str q0, [x2]                                 // 16192
	add x27, x27, #16                            // 16196
	cmp x27, x1                                  // 16200
	b.lo .L16180                                 // 16204
.L16208:
	cmp x1, x0                                   // 16208
	b.hs .L16252                                 // 16212
	ldr x27, [x28, #8]                           // 16216 a
	ldr x26, [x28, #24]                          // 16220 b
.L16224:
	ldr b16, [x26, x1]                           // 16224 b
	mov x2, v16.d[0]                             // 16228
	add x3, x27, x1                              // 16232
	strb w2, [x3]                                // 16236
	add x1, x1, #1                               // 16240
	cmp x1, x0                                   // 16244
	b.lo .L16224                                 // 16248
.L16252:
	mov x0, #0                                   // 16252
	ldr x30, [sp], #16                           // 16256
	ret                                          // 16260
	.fill 8, 1, 0

// split(uint32_t u[restrict 1536], uint32_t t[restrict 1536])
// frame of 32 bytes at x28: arguments and saved values from 0
m_split:
	str x30, [sp, #-16]!                         // 16272
	// for (uint64_t n = 0; n < 1536; n++) {
	mov x27, #0                                  // 16276
	ldr x26, [x28, #8]                           // 16280 u
	ldr x25, [x28, #16]                          // 16284 t
.L16288:
	//   uint32_t a = (t[n] + 0xfff) >> 13;   [t=x25 n=x27]
	ldr s16, [x25, x27, lsl #2]                  // 16288 t
	mov x0, v16.d[0]                             // 16292
	add w0, w0, #4095                            // 16296
	lsr w0, w0, #13                              // 16300
	//   u[n] = a;   [u=x26 n=x27 a=x0]
	str w0, [x26, x27, lsl #2]                   // 16304 u
	//   t[n] = 4096 + (a << 13) - t[n];   [a=x0 t=x25 n=x27]
	lsl w0, w0, #13                              // 16308
	add w0, w0, #1, lsl #12                      // 16312
	ldr s16, [x25, x27, lsl #2]                  // 16316 t
	mov x1, v16.d[0]                             // 16320
	sub w0, w0, w1                               // 16324
	str w0, [x25, x27, lsl #2]                   // 16328 t
	// }   [n=x27]
	add x27, x27, #1                             // 16332
	cmp x27, #1536                               // 16336
	b.lo .L16288                                 // 16340
	mov x0, #0                                   // 16344
	ldr x30, [sp], #16                           // 16348
	ret                                          // 16352
	.fill 12, 1, 0

// fabar(uint32_t w[restrict 1536], const uint32_t A[7680], const uint32_t y[2816])
// frame of 32 bytes at x28: arguments and saved values from 0
m_fabar:
	str x30, [sp, #-16]!                         // 16368
	// p_famul(w, A, y);
	ldr x0, [x28]                                // 16372 io
	str x0, [x28, #32]                           // 16376 argument io
	ldr x1, [x28, #8]                            // 16380 w
	str x1, [x28, #40]                           // 16384 argument w
	ldr x2, [x28, #16]                           // 16388 A
	str x2, [x28, #48]                           // 16392 argument A
	ldr x2, [x28, #24]                           // 16396 y
	str x2, [x28, #56]                           // 16400 argument y
	add x28, x28, #32                            // 16404
	bl m_famul                                   // 16408
	sub x28, x28, #32                            // 16412
	// p_fadd(w, 1536, y + 1280, 1536);
	ldr x0, [x28, #24]                           // 16416 y
	mov x1, #5120                                // 16420
	add x0, x0, x1                               // 16424
	str x0, [x28, #56]                           // 16428 argument b
	ldr x0, [x28]                                // 16432 io
	str x0, [x28, #32]                           // 16436 argument io
	ldr x0, [x28, #8]                            // 16440 w
	str x0, [x28, #40]                           // 16444 argument a
	mov x0, #1536                                // 16448
	str x0, [x28, #48]                           // 16452 argument a_len
	str x0, [x28, #64]                           // 16456 argument b_len
	add x28, x28, #32                            // 16460
	bl m_fadd                                    // 16464
	sub x28, x28, #32                            // 16468
	mov x0, #0                                   // 16472
	ldr x30, [sp], #16                           // 16476
	ret                                          // 16480
	.fill 12, 1, 0

// fadd(uint32_t *restrict a, uint64_t a_len, const uint32_t *b, uint64_t b_len)
// frame of 48 bytes at x28: arguments and saved values from 0
m_fadd:
	str x30, [sp, #-16]!                         // 16496
	// p_plus(a, a_len, b, b_len);
	ldr x0, [x28]                                // 16500 io
	str x0, [x28, #48]                           // 16504 argument io
	ldr x1, [x28, #8]                            // 16508 a
	str x1, [x28, #56]                           // 16512 argument a
	ldr x2, [x28, #16]                           // 16516 a_len
	str x2, [x28, #64]                           // 16520 argument a_len
	ldr x3, [x28, #24]                           // 16524 b
	str x3, [x28, #72]                           // 16528 argument b
	ldr x3, [x28, #32]                           // 16532 b_len
	str x3, [x28, #80]                           // 16536 argument b_len
	add x28, x28, #48                            // 16540
	bl m_plus                                    // 16544
	sub x28, x28, #48                            // 16548
	// p_lower(a, a_len);
	ldr x0, [x28]                                // 16552 io
	str x0, [x28, #48]                           // 16556 argument io
	ldr x0, [x28, #8]                            // 16560 a
	str x0, [x28, #56]                           // 16564 argument a
	ldr x0, [x28, #16]                           // 16568 a_len
	str x0, [x28, #64]                           // 16572 argument a_len
	add x28, x28, #48                            // 16576
	bl m_lower                                   // 16580
	sub x28, x28, #48                            // 16584
	mov x0, #0                                   // 16588
	ldr x30, [sp], #16                           // 16592
	ret                                          // 16596
	.fill 8, 1, 0

// plus(uint32_t *restrict a, uint64_t a_len, const uint32_t *b, uint64_t b_len)
// frame of 48 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_plus:
	str x30, [sp, #-16]!                         // 16608
	// for (uint64_t i = 0; i < a_len; i++) {
	//   a[i] += b[i];
	// }
	ldr x0, [x28, #16]                           // 16612 a_len
	and x1, x0, #0x3                             // 16616
	sub x1, x0, x1                               // 16620
	cmp x1, #0                                   // 16624
	b.ls .L16684                                 // 16628
	mov x27, #0                                  // 16632
	ldr x26, [x28, #8]                           // 16636 a
	ldr x25, [x28, #24]                          // 16640 b
.L16644:
	add x2, x26, x27, lsl #2                     // 16644
	ldr q0, [x2]                                 // 16648
	add x2, x25, x27, lsl #2                     // 16652
	ldr q1, [x2]                                 // 16656
	add v0.4s, v0.4s, v1.4s                      // 16660
	add x2, x26, x27, lsl #2                     // 16664
	str q0, [x2]                                 // 16668
	add x27, x27, #4                             // 16672
	cmp x27, x1                                  // 16676
	b.lo .L16644                                 // 16680
.L16684:
	cmp x1, x0                                   // 16684
	b.hs .L16740                                 // 16688
	ldr x27, [x28, #8]                           // 16692 a
	ldr x26, [x28, #24]                          // 16696 b
.L16700:
	ldr s16, [x27, x1, lsl #2]                   // 16700 a
	mov x2, v16.d[0]                             // 16704
	ldr s16, [x26, x1, lsl #2]                   // 16708 b
	mov x3, v16.d[0]                             // 16712
	add w2, w2, w3                               // 16716
	add x3, x27, x1, lsl #2                      // 16720
	str w2, [x3]                                 // 16724
	add x1, x1, #1                               // 16728
	cmp x1, x0                                   // 16732
	b.lo .L16700                                 // 16736
.L16740:
	mov x0, #0                                   // 16740
	ldr x30, [sp], #16                           // 16744
	ret                                          // 16748
	.fill 16, 1, 0

// famul(uint32_t w[restrict 1536], const uint32_t A[7680], const uint32_t y[1280])
// frame of 5152 bytes at x28: arguments and saved values from 0, t from 32
m_famul:
	str x30, [sp, #-16]!                         // 16768
	eor v0.16b, v0.16b, v0.16b                   // 16772
	add x0, x28, #32                             // 16776 &t
	add x1, x28, #1, lsl #12                     // 16780
	add x1, x1, #1056                            // 16784 &next frame
.L16788:
	str q0, [x0]                                 // 16788 zeros
	add x0, x0, #16                              // 16792
	cmp x0, x1                                   // 16796
	b.lo .L16788                                 // 16800
	// p_vcopy(t, 1280, y, 1280);
	ldr x0, [x28]                                // 16804 io
	str x0, [x28, #5152]                         // 16808 argument io
	add x2, x28, #32                             // 16812 &t
	str x2, [x28, #5160]                         // 16816 argument a
	mov x3, #1280                                // 16820
	str x3, [x28, #5168]                         // 16824 argument a_len
	ldr x4, [x28, #24]                           // 16828 y
	str x4, [x28, #5176]                         // 16832 argument b
	str x3, [x28, #5184]                         // 16836 argument b_len
	add x28, x28, #1, lsl #12                    // 16840
	add x28, x28, #1056                          // 16844
	bl m_vcopy                                   // 16848
	sub x28, x28, #1, lsl #12                    // 16852
	sub x28, x28, #1056                          // 16856
	// for (uint64_t i = 0; i < 5; i++) {
	mov x27, #0                                  // 16860
	ldr x26, [x28]                               // 16864 io
.L16868:
	//   p_forth(t + 256 * i);   [i=x27 io=x26]
	mov x0, #256                                 // 16868
	mul x1, x0, x27                              // 16872
	add x2, x28, #32                             // 16876 &t
	add x1, x2, x1, lsl #2                       // 16880 &t
	str x27, [x28, #24]                          // 16884 i
	str x26, [x28, #5152]                        // 16888 argument io
	str x1, [x28, #5160]                         // 16892 argument a
	add x28, x28, #1, lsl #12                    // 16896
	add x28, x28, #1056                          // 16900
	bl m_forth                                   // 16904
	sub x28, x28, #1, lsl #12                    // 16908
	sub x28, x28, #1056                          // 16912
	// }
	ldr x0, [x28, #24]                           // 16916 i
	add x27, x0, #1                              // 16920
	ldr x26, [x28]                               // 16924 io
	cmp x27, #5                                  // 16928
	b.lo .L16868                                 // 16932
	// for (uint64_t r = 0; r < 6; r++) {
	mov x27, #0                                  // 16936
	ldr x25, [x28, #8]                           // 16940 w
	ldr x24, [x28, #16]                          // 16944 A
.L16948:
	//   p_frow(w + 256 * r, A + 1280 * r, t);   [r=x27 w=x25 A=x24 io=x26]
	mov x0, #256                                 // 16948
	mul x1, x0, x27                              // 16952
	add x1, x25, x1, lsl #2                      // 16956
	mov x2, #1280                                // 16960
	mul x3, x2, x27                              // 16964
	add x3, x24, x3, lsl #2                      // 16968
	str x27, [x28, #24]                          // 16972 r
	str x26, [x28, #5152]                        // 16976 argument io
	str x1, [x28, #5160]                         // 16980 argument w
	str x3, [x28, #5168]                         // 16984 argument A
	add x1, x28, #32                             // 16988 &t
	str x1, [x28, #5176]                         // 16992 argument y
	add x28, x28, #1, lsl #12                    // 16996
	add x28, x28, #1056                          // 17000
	bl m_frow                                    // 17004
	sub x28, x28, #1, lsl #12                    // 17008
	sub x28, x28, #1056                          // 17012
	//   p_backward(w + 256 * r);
	mov x0, #256                                 // 17016
	ldr x1, [x28, #24]                           // 17020 r
	mul x2, x0, x1                               // 17024
	ldr x3, [x28, #8]                            // 17028 w
	add x2, x3, x2, lsl #2                       // 17032
	str x2, [x28, #5160]                         // 17036 argument a
	ldr x2, [x28]                                // 17040 io
	str x2, [x28, #5152]                         // 17044 argument io
	add x28, x28, #1, lsl #12                    // 17048
	add x28, x28, #1056                          // 17052
	bl m_backward                                // 17056
	sub x28, x28, #1, lsl #12                    // 17060
	sub x28, x28, #1056                          // 17064
	// }
	ldr x0, [x28, #24]                           // 17068 r
	add x27, x0, #1                              // 17072
	ldr x26, [x28]                               // 17076 io
	ldr x25, [x28, #8]                           // 17080 w
	ldr x24, [x28, #16]                          // 17084 A
	cmp x27, #6                                  // 17088
	b.lo .L16948                                 // 17092
	mov x0, #0                                   // 17096
	ldr x30, [sp], #16                           // 17100
	ret                                          // 17104
	.fill 12, 1, 0

// backward(uint32_t a[restrict 256])
// frame of 48 bytes at x28: arguments and saved values from 0
m_backward:
	str x30, [sp, #-16]!                         // 17120
	// for (uint64_t l = 0; l < 3; l++) {
	mov x27, #0                                  // 17124
	ldr x26, [x28, #8]                           // 17128 a
	mov x25, #2                                  // 17132
	mov x24, #57343                              // 17136
	movk x24, #64639, lsl #16                    // 17140
	mov x23, #57345                              // 17144
	movk x23, #127, lsl #16                      // 17148
	mov x22, #128                                // 17152
	movk x22, #16368, lsl #16                    // 17156
	mov x21, #3                                  // 17160
	adr x20, m_twiddles                          // 17164
.L17168:
	//   uint64_t h = (uint64_t)1 << (2 * l);   [l=x27]
	mul x0, x25, x27                             // 17168
	mov x1, #1                                   // 17172
	lsl x0, x1, x0                               // 17176
	//   uint64_t top = ((uint64_t)128 >> (2 * l)) - 1;   [l=x27]
	mul x2, x25, x27                             // 17180
	mov x3, #128                                 // 17184
	lsr x2, x3, x2                               // 17188
	sub x2, x2, #1                               // 17192
	//   for (uint64_t b = 0, b_end = (uint64_t)64 >> (2 * l); b < b_end; b++) {   [l=x27]
	mul x4, x25, x27                             // 17196
	mov x5, #64                                  // 17200
	lsr x4, x5, x4                               // 17204
	cmp x4, #0                                   // 17208
	b.ls .L17592                                 // 17212
	str x27, [x28, #16]                          // 17216 l
	str x4, [x28, #24]                           // 17220 b_end
	str x0, [x28, #32]                           // 17224 h
	str x2, [x28, #40]                           // 17228 top
	mov x19, #0                                  // 17232
	adr x17, m_twiddles+4                        // 17236
	mov x16, #256                                // 17240
	movk x16, #32736, lsl #16                    // 17244
.L17248:
	//     uint32_t z = p_twiddles[top - b];   [top=x2 b=x19]
	sub x1, x2, x19                              // 17248
	ldr w1, [x20, x1, lsl #2]                    // 17252 twiddles
	//     uint32_t y = p_twiddles[2 * (top - b) + 1];   [top=x2 b=x19]
	sub x3, x2, x19                              // 17256
	mul x3, x25, x3                              // 17260
	ldr w3, [x17, x3, lsl #2]                    // 17264 twiddles+4
	//     uint32_t x = p_twiddles[2 * (top - b)];   [top=x2 b=x19]
	sub x4, x2, x19                              // 17268
	mul x4, x25, x4                              // 17272
	ldr w4, [x20, x4, lsl #2]                    // 17276 twiddles
	//     uint64_t s = 4 * h * b;   [h=x0 b=x19]
	mov x5, #4                                   // 17280
	mul x6, x5, x0                               // 17284
	mul x6, x6, x19                              // 17288
	//     for (uint64_t j = s, j_end = s + h; j < j_end; j++) {   [s=x6 h=x0]
	add x7, x6, x0                               // 17292
	cmp x6, x7                                   // 17296
	b.hs .L17564                                 // 17300
	mov x27, #49154                              // 17304
	movk x27, #255, lsl #16                      // 17308
.L17312:
	//       uint32_t r = a[j];   [a=x26 j=x6]
	ldr s16, [x26, x6, lsl #2]                   // 17312 a
	mov x5, v16.d[0]                             // 17316
	//       uint32_t t = a[j + h];   [j=x6 h=x0 a=x26]
	add x8, x6, x0                               // 17320
	ldr s16, [x26, x8, lsl #2]                   // 17324 a
	mov x8, v16.d[0]                             // 17328
	//       uint32_t u = a[j + 2 * h];   [h=x0 j=x6 a=x26]
	mul x9, x25, x0                              // 17332
	add x9, x6, x9                               // 17336
	ldr s16, [x26, x9, lsl #2]                   // 17340 a
	mov x9, v16.d[0]                             // 17344
	//       uint32_t v = a[j + 3 * h];   [h=x0 j=x6 a=x26]
	mul x10, x21, x0                             // 17348
	add x10, x6, x10                             // 17352
	ldr s16, [x26, x10, lsl #2]                  // 17356 a
	mov x10, v16.d[0]                            // 17360
	//       uint32_t e = t + 0x3ff00080 - r;   [t=x8 r=x5]
	add w11, w8, w22                             // 17364
	sub w11, w11, w5                             // 17368
	//       e = p_mont((uint64_t)y * e);   [y=x3 e=x11]
	mul x11, x3, x11                             // 17372
	//         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x11]
	mov w12, w11                                 // 17376
	mul w12, w12, w24                            // 17380
	//         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x12 p=x11]
	mul x12, x12, x23                            // 17384
	add x11, x11, x12                            // 17388
	lsr x11, x11, #32                            // 17392
	//       uint32_t f = v + 0x3ff00080 - u;   [v=x10 u=x9]
	add w12, w10, w22                            // 17396
	sub w12, w12, w9                             // 17400
	//       f = p_mont((uint64_t)x * f);   [x=x4 f=x12]
	mul x12, x4, x12                             // 17404
	//         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x12]
	mov w13, w12                                 // 17408
	mul w13, w13, w24                            // 17412
	//         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x13 p=x12]
	mul x13, x13, x23                            // 17416
	add x12, x12, x13                            // 17420
	lsr x12, x12, #32                            // 17424
	//       a[j] = r + t + u + v;   [r=x5 t=x8 u=x9 v=x10 a=x26 j=x6]
	add w13, w5, w8                              // 17428
	add w13, w13, w9                             // 17432
	add w13, w13, w10                            // 17436
	str w13, [x26, x6, lsl #2]                   // 17440 a
	//       a[j + h] = e + f;   [j=x6 h=x0 e=x11 f=x12 a=x26]
	add x13, x6, x0                              // 17444
	add w14, w11, w12                            // 17448
	str w14, [x26, x13, lsl #2]                  // 17452 a
	//       u = u + v + 0x7fe00100 - r - t;   [u=x9 v=x10 r=x5 t=x8]
	add w9, w9, w10                              // 17456
	add w9, w9, w16                              // 17460
	sub w5, w9, w5                               // 17464
	sub w5, w5, w8                               // 17468
	//       uint32_t mont_r = p_mont((uint64_t)z * u);   [z=x1 u=x5]
	mul x5, x1, x5                               // 17472
	//         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x5]
	mov w8, w5                                   // 17476
	mul w8, w8, w24                              // 17480
	//         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x8 p=x5]
	mul x8, x8, x23                              // 17484
	add x5, x5, x8                               // 17488
	lsr x5, x5, #32                              // 17492
	//       a[j + 2 * h] = mont_r;   [h=x0 j=x6 a=x26 mont_r=x5]
	mul x8, x25, x0                              // 17496
	add x8, x6, x8                               // 17500
	str w5, [x26, x8, lsl #2]                    // 17504 a
	//       f = f + 16760834 - e;   [f=x12 e=x11]
	add w5, w12, w27                             // 17508
	sub w5, w5, w11                              // 17512
	//       uint32_t mont_r_2 = p_mont((uint64_t)z * f);   [z=x1 f=x5]
	mul x5, x1, x5                               // 17516
	//         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x5]
	mov w8, w5                                   // 17520
	mul w8, w8, w24                              // 17524
	//         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x8 p=x5]
	mul x8, x8, x23                              // 17528
	add x5, x5, x8                               // 17532
	lsr x5, x5, #32                              // 17536
	//       a[j + 3 * h] = mont_r_2;   [h=x0 j=x6 a=x26 mont_r_2=x5]
	mul x8, x21, x0                              // 17540
	add x8, x6, x8                               // 17544
	str w5, [x26, x8, lsl #2]                    // 17548 a
	//     }   [j=x6 j_end=x7]
	add x6, x6, #1                               // 17552
	cmp x6, x7                                   // 17556
	b.lo .L17312                                 // 17560
.L17564:
	//   }   [b=x19]
	add x19, x19, #1                             // 17564
	adr x20, m_twiddles                          // 17568
	adr x17, m_twiddles+4                        // 17572
	ldr x1, [x28, #24]                           // 17576 b_end
	cmp x19, x1                                  // 17580
	b.lo .L17248                                 // 17584
	ldr x27, [x28, #16]                          // 17588 l
.L17592:
	// }   [l=x27]
	add x27, x27, #1                             // 17592
	cmp x27, #3                                  // 17596
	b.lo .L17168                                 // 17600
	// for (uint64_t j = 0; j < 64; j++) {
	mov x27, #0                                  // 17604
	mov x25, #47601                              // 17608
	movk x25, #81, lsl #16                       // 17612
	mov x21, #49154                              // 17616
	movk x21, #255, lsl #16                      // 17620
	mov x20, #13792                              // 17624
	movk x20, #67, lsl #16                       // 17628
	mov x19, #256                                // 17632
	movk x19, #32736, lsl #16                    // 17636
	mov x17, #41978                              // 17640
	mov x16, #45544                              // 17644
	movk x16, #18, lsl #16                       // 17648
	mov x15, #25847                              // 17652
.L17656:
	//   uint32_t r_2 = a[j];   [a=x26 j=x27]
	ldr s16, [x26, x27, lsl #2]                  // 17656 a
	mov x0, v16.d[0]                             // 17660
	//   uint32_t t_2 = a[j + 64];   [a=x26 j=x27]
	add x1, x26, #256                            // 17664
	ldr s16, [x1, x27, lsl #2]                   // 17668
	mov x1, v16.d[0]                             // 17672
	//   uint32_t u_2 = a[j + 128];   [a=x26 j=x27]
	add x2, x26, #512                            // 17676
	ldr s16, [x2, x27, lsl #2]                   // 17680
	mov x2, v16.d[0]                             // 17684
	//   uint32_t v_2 = a[j + 192];   [a=x26 j=x27]
	add x3, x26, #768                            // 17688
	ldr s16, [x3, x27, lsl #2]                   // 17692
	mov x3, v16.d[0]                             // 17696
	//   uint32_t e_2 = t_2 + 0x3ff00080 - r_2;   [t_2=x1 r_2=x0]
	add w4, w1, w22                              // 17700
	sub w4, w4, w0                               // 17704
	//   e_2 = p_mont((uint64_t)5356017 * e_2);   [e_2=x4]
	mul x4, x25, x4                              // 17708
	//     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x4]
	mov w5, w4                                   // 17712
	mul w5, w5, w24                              // 17716
	//     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x5 p=x4]
	mul x5, x5, x23                              // 17720
	add x4, x4, x5                               // 17724
	lsr x4, x4, #32                              // 17728
	//   uint32_t f_2 = v_2 + 0x3ff00080 - u_2;   [v_2=x3 u_2=x2]
	add w5, w3, w22                              // 17732
	sub w5, w5, w2                               // 17736
	//   f_2 = p_mont((uint64_t)1225192 * f_2);   [f_2=x5]
	mul x5, x16, x5                              // 17740
	//     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x5]
	mov w6, w5                                   // 17744
	mul w6, w6, w24                              // 17748
	//     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x6 p=x5]
	mul x6, x6, x23                              // 17752
	add x5, x5, x6                               // 17756
	lsr x5, x5, #32                              // 17760
	//   uint32_t g = r_2 + t_2 + u_2 + v_2;   [r_2=x0 t_2=x1 u_2=x2 v_2=x3]
	add w6, w0, w1                               // 17764
	add w6, w6, w2                               // 17768
	add w6, w6, w3                               // 17772
	//   uint32_t mont_r_3 = p_mont((uint64_t)41978 * g);   [g=x6]
	mul x6, x17, x6                              // 17776
	//     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x6]
	mov w7, w6                                   // 17780
	mul w7, w7, w24                              // 17784
	//     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x7 p=x6]
	mul x7, x7, x23                              // 17788
	add x6, x6, x7                               // 17792
	lsr x6, x6, #32                              // 17796
	//   a[j] = mont_r_3;   [a=x26 j=x27 mont_r_3=x6]
	str w6, [x26, x27, lsl #2]                   // 17800 a
	//   a[j + 64] = e_2 + f_2;   [e_2=x4 f_2=x5 a=x26 j=x27]
	add w6, w4, w5                               // 17804
	add x7, x26, #256                            // 17808
	str w6, [x7, x27, lsl #2]                    // 17812
	//   u_2 = u_2 + v_2 + 0x7fe00100 - r_2 - t_2;   [u_2=x2 v_2=x3 r_2=x0 t_2=x1]
	add w2, w2, w3                               // 17816
	add w2, w2, w19                              // 17820
	sub w0, w2, w0                               // 17824
	sub w0, w0, w1                               // 17828
	//   uint32_t mont_r_4 = p_mont((uint64_t)4404704 * u_2);   [u_2=x0]
	mul x0, x20, x0                              // 17832
	//     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x0]
	mov w1, w0                                   // 17836
	mul w1, w1, w24                              // 17840
	//     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x1 p=x0]
	mul x1, x1, x23                              // 17844
	add x0, x0, x1                               // 17848
	lsr x0, x0, #32                              // 17852
	//   a[j + 128] = mont_r_4;   [a=x26 j=x27 mont_r_4=x0]
	add x1, x26, #512                            // 17856
	str w0, [x1, x27, lsl #2]                    // 17860
	//   f_2 = f_2 + 16760834 - e_2;   [f_2=x5 e_2=x4]
	add w0, w5, w21                              // 17864
	sub w0, w0, w4                               // 17868
	//   uint32_t mont_r_5 = p_mont((uint64_t)25847 * f_2);   [f_2=x0]
	mul x0, x15, x0                              // 17872
	//     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x0]
	mov w1, w0                                   // 17876
	mul w1, w1, w24                              // 17880
	//     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x1 p=x0]
	mul x1, x1, x23                              // 17884
	add x0, x0, x1                               // 17888
	lsr x0, x0, #32                              // 17892
	//   a[j + 192] = mont_r_5;   [a=x26 j=x27 mont_r_5=x0]
	add x1, x26, #768                            // 17896
	str w0, [x1, x27, lsl #2]                    // 17900
	// }   [j=x27]
	add x27, x27, #1                             // 17904
	cmp x27, #64                                 // 17908
	b.lo .L17656                                 // 17912
	// p_fold(a, 256);   [a=x26]
	str x26, [x28, #56]                          // 17916 argument a
	ldr x0, [x28]                                // 17920 io
	str x0, [x28, #48]                           // 17924 argument io
	mov x1, #256                                 // 17928
	str x1, [x28, #64]                           // 17932 argument a_len
	add x28, x28, #48                            // 17936
	bl m_fold                                    // 17940
	sub x28, x28, #48                            // 17944
	// p_lower(a, 256);
	ldr x0, [x28]                                // 17948 io
	str x0, [x28, #48]                           // 17952 argument io
	ldr x0, [x28, #8]                            // 17956 a
	str x0, [x28, #56]                           // 17960 argument a
	mov x0, #256                                 // 17964
	str x0, [x28, #64]                           // 17968 argument a_len
	add x28, x28, #48                            // 17972
	bl m_lower                                   // 17976
	sub x28, x28, #48                            // 17980
	mov x0, #0                                   // 17984
	ldr x30, [sp], #16                           // 17988
	ret                                          // 17992
	.fill 4, 1, 0

// fold(uint32_t *restrict a, uint64_t a_len)
// frame of 32 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_fold:
	str x30, [sp, #-16]!                         // 18000
	// for (uint64_t i = 0; i < a_len; i++) {
	//   a[i] = (a[i] & 0x7fffff) + ((a[i] >> 23) << 13) - (a[i] >> 23);
	// }
	mov x0, #65535                               // 18004
	movk x0, #127, lsl #16                       // 18008
	dup v0.4s, w0                                // 18012
	ldr x1, [x28, #16]                           // 18016 a_len
	and x2, x1, #0x3                             // 18020
	sub x2, x1, x2                               // 18024
	cmp x2, #0                                   // 18028
	b.ls .L18112                                 // 18032
	mov x27, #0                                  // 18036
	ldr x26, [x28, #8]                           // 18040 a
.L18044:
	add x0, x26, x27, lsl #2                     // 18044
	ldr q1, [x0]                                 // 18048
	and v1.16b, v1.16b, v0.16b                   // 18052
	add x0, x26, x27, lsl #2                     // 18056
	ldr q2, [x0]                                 // 18060
	ushr v2.4s, v2.4s, #23                       // 18064
	shl v2.4s, v2.4s, #13                        // 18068
	add v1.4s, v1.4s, v2.4s                      // 18072
	add x0, x26, x27, lsl #2                     // 18076
	ldr q2, [x0]                                 // 18080
	ushr v2.4s, v2.4s, #23                       // 18084
	sub v1.4s, v1.4s, v2.4s                      // 18088
	add x0, x26, x27, lsl #2                     // 18092
	str q1, [x0]                                 // 18096
	add x27, x27, #4                             // 18100
	cmp x27, x2                                  // 18104
	b.lo .L18044                                 // 18108
.L18112:
	cmp x2, x1                                   // 18112
	b.hs .L18192                                 // 18116
	ldr x27, [x28, #8]                           // 18120 a
.L18124:
	ldr s16, [x27, x2, lsl #2]                   // 18124 a
	mov x0, v16.d[0]                             // 18128
	and w0, w0, #0x7fffff                        // 18132
	ldr s16, [x27, x2, lsl #2]                   // 18136 a
	mov x3, v16.d[0]                             // 18140
	lsr w3, w3, #23                              // 18144
	lsl w3, w3, #13                              // 18148
	add w0, w0, w3                               // 18152
	ldr s16, [x27, x2, lsl #2]                   // 18156 a
	mov x3, v16.d[0]                             // 18160
	lsr w3, w3, #23                              // 18164
	sub w0, w0, w3                               // 18168
	add x3, x27, x2, lsl #2                      // 18172
	str w0, [x3]                                 // 18176
	add x2, x2, #1                               // 18180
	cmp x2, x1                                   // 18184
	b.lo .L18124                                 // 18188
.L18192:
	mov x0, #0                                   // 18192
	ldr x30, [sp], #16                           // 18196
	ret                                          // 18200
	.fill 4, 1, 0

// frow(uint32_t w[restrict 256], const uint32_t A[1280], const uint32_t y[1280])
// frame of 32 bytes at x28: arguments and saved values from 0
m_frow:
	str x30, [sp, #-16]!                         // 18208
	// for (uint64_t j = 0; j < 256; j++) {
	mov x27, #0                                  // 18212
	ldr x26, [x28, #8]                           // 18216 w
	ldr x25, [x28, #16]                          // 18220 A
	ldr x24, [x28, #24]                          // 18224 y
	mov x23, #57343                              // 18228
	movk x23, #64639, lsl #16                    // 18232
	mov x22, #57345                              // 18236
	movk x22, #127, lsl #16                      // 18240
.L18244:
	//   uint32_t mont_r = p_mont((uint64_t)A[j] * y[j] + (uint64_t)A[256 + j] * y[256 + j] + (uint64_t)A[512 + j] * y[512 + j] + (uint64_t)A[768 + j] * y[768 + j] + (uint64_t)A[1024 + j] * y[1024 + j]);   [A=x25 j=x27 y=x24]
	ldr s16, [x25, x27, lsl #2]                  // 18244 A
	mov x0, v16.d[0]                             // 18248
	ldr s16, [x24, x27, lsl #2]                  // 18252 y
	mov x1, v16.d[0]                             // 18256
	mul x0, x0, x1                               // 18260
	add x1, x25, #1024                           // 18264
	ldr s16, [x1, x27, lsl #2]                   // 18268
	mov x1, v16.d[0]                             // 18272
	add x2, x24, #1024                           // 18276
	ldr s16, [x2, x27, lsl #2]                   // 18280
	mov x2, v16.d[0]                             // 18284
	mul x1, x1, x2                               // 18288
	add x0, x0, x1                               // 18292
	add x1, x25, #2048                           // 18296
	ldr s16, [x1, x27, lsl #2]                   // 18300
	mov x1, v16.d[0]                             // 18304
	add x2, x24, #2048                           // 18308
	ldr s16, [x2, x27, lsl #2]                   // 18312
	mov x2, v16.d[0]                             // 18316
	mul x1, x1, x2                               // 18320
	add x0, x0, x1                               // 18324
	add x1, x25, #3072                           // 18328
	ldr s16, [x1, x27, lsl #2]                   // 18332
	mov x1, v16.d[0]                             // 18336
	add x2, x24, #3072                           // 18340
	ldr s16, [x2, x27, lsl #2]                   // 18344
	mov x2, v16.d[0]                             // 18348
	mul x1, x1, x2                               // 18352
	add x0, x0, x1                               // 18356
	add x1, x25, #1, lsl #12                     // 18360
	ldr s16, [x1, x27, lsl #2]                   // 18364
	mov x1, v16.d[0]                             // 18368
	add x2, x24, #1, lsl #12                     // 18372
	ldr s16, [x2, x27, lsl #2]                   // 18376
	mov x2, v16.d[0]                             // 18380
	mul x1, x1, x2                               // 18384
	add x0, x0, x1                               // 18388
	//     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x0]
	mov w1, w0                                   // 18392
	mul w1, w1, w23                              // 18396
	//     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x1 p=x0]
	mul x1, x1, x22                              // 18400
	add x0, x0, x1                               // 18404
	lsr x0, x0, #32                              // 18408
	//   w[j] = mont_r;   [w=x26 j=x27 mont_r=x0]
	str w0, [x26, x27, lsl #2]                   // 18412 w
	// }   [j=x27]
	add x27, x27, #1                             // 18416
	cmp x27, #256                                // 18420
	b.lo .L18244                                 // 18424
	mov x0, #0                                   // 18428
	ldr x30, [sp], #16                           // 18432
	ret                                          // 18436
	.fill 8, 1, 0

// forth(uint32_t a[restrict 256])
// frame of 32 bytes at x28: arguments and saved values from 0
m_forth:
	str x30, [sp, #-16]!                         // 18448
	// for (uint64_t l = 0; l < 4; l++) {
	mov x27, #0                                  // 18452
	ldr x26, [x28, #8]                           // 18456 a
	mov x25, #2                                  // 18460
	mov x24, #57345                              // 18464
	movk x24, #127, lsl #16                      // 18468
	mov x23, #57343                              // 18472
	movk x23, #64639, lsl #16                    // 18476
	mov x22, #49154                              // 18480
	movk x22, #255, lsl #16                      // 18484
	mov x21, #3                                  // 18488
	adr x20, m_twiddles                          // 18492
	mov x19, #64                                 // 18496
	mov x17, x27                                 // 18500
.L18504:
	//   uint64_t h = (uint64_t)64 >> (2 * l);   [l=x27]
	mul x0, x25, x27                             // 18504
	lsr x0, x19, x0                              // 18508
	//   uint64_t nb = (uint64_t)1 << (2 * l);   [l=x27]
	mul x1, x25, x27                             // 18512
	mov x2, #1                                   // 18516
	lsl x1, x2, x1                               // 18520
	//   for (uint64_t b = 0, b_end = nb; b < b_end; b++) {   [nb=x1]
	cmp x1, #0                                   // 18524
	b.ls .L18892                                 // 18528
	str x27, [x28]                               // 18532 l
	str x0, [x28, #16]                           // 18536 h
	str x1, [x28, #24]                           // 18540 nb
	mov x19, #32772                              // 18544
	movk x19, #511, lsl #16                      // 18548
	mov x16, #4                                  // 18552
	adr x15, m_twiddles+4                        // 18556
.L18560:
	//     uint32_t z = p_twiddles[nb + b];   [nb=x1 b=x17]
	add x2, x1, x17                              // 18560
	ldr w2, [x20, x2, lsl #2]                    // 18564 twiddles
	//     uint32_t y = p_twiddles[2 * (nb + b)];   [nb=x1 b=x17]
	add x3, x1, x17                              // 18568
	mul x3, x25, x3                              // 18572
	ldr w3, [x20, x3, lsl #2]                    // 18576 twiddles
	//     uint32_t x = p_twiddles[2 * (nb + b) + 1];   [nb=x1 b=x17]
	add x4, x1, x17                              // 18580
	mul x4, x25, x4                              // 18584
	ldr w4, [x15, x4, lsl #2]                    // 18588 twiddles+4
	//     uint64_t s = 4 * h * b;   [h=x0 b=x17]
	mul x5, x16, x0                              // 18592
	mul x5, x5, x17                              // 18596
	//     for (uint64_t j = s, j_end = s + h; j < j_end; j++) {   [s=x5 h=x0]
	add x6, x5, x0                               // 18600
	cmp x5, x6                                   // 18604
	b.hs .L18864                                 // 18608
.L18612:
	//       uint32_t r = p_mont((uint64_t)z * a[j + 2 * h]);   [h=x0 j=x5 a=x26 z=x2]
	mul x7, x25, x0                              // 18612
	add x7, x5, x7                               // 18616
	ldr s16, [x26, x7, lsl #2]                   // 18620 a
	mov x7, v16.d[0]                             // 18624
	mul x7, x2, x7                               // 18628
	//         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x7]
	mov w8, w7                                   // 18632
	mul w8, w8, w23                              // 18636
	//         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x8 p=x7]
	mul x8, x8, x24                              // 18640
	add x7, x7, x8                               // 18644
	lsr x7, x7, #32                              // 18648
	//       uint32_t t = p_mont((uint64_t)z * a[j + 3 * h]);   [h=x0 j=x5 a=x26 z=x2]
	mul x8, x21, x0                              // 18652
	add x8, x5, x8                               // 18656
	ldr s16, [x26, x8, lsl #2]                   // 18660 a
	mov x8, v16.d[0]                             // 18664
	mul x8, x2, x8                               // 18668
	//         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x8]
	mov w9, w8                                   // 18672
	mul w9, w9, w23                              // 18676
	//         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x9 p=x8]
	mul x9, x9, x24                              // 18680
	add x8, x8, x9                               // 18684
	lsr x8, x8, #32                              // 18688
	//       uint32_t u = a[j];   [a=x26 j=x5]
	ldr s16, [x26, x5, lsl #2]                   // 18692 a
	mov x9, v16.d[0]                             // 18696
	//       uint32_t v = a[j + h];   [j=x5 h=x0 a=x26]
	add x10, x5, x0                              // 18700
	ldr s16, [x26, x10, lsl #2]                  // 18704 a
	mov x10, v16.d[0]                            // 18708
	//       uint32_t e = v + t;   [v=x10 t=x8]
	add w11, w10, w8                             // 18712
	//       e = p_mont((uint64_t)y * e);   [y=x3 e=x11]
	mul x11, x3, x11                             // 18716
	//         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x11]
	mov w12, w11                                 // 18720
	mul w12, w12, w23                            // 18724
	//         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x12 p=x11]
	mul x12, x12, x24                            // 18728
	add x11, x11, x12                            // 18732
	lsr x11, x11, #32                            // 18736
	//       uint32_t f = v + 16760834 - t;   [v=x10 t=x8]
	add w10, w10, w22                            // 18740
	sub w8, w10, w8                              // 18744
	//       f = p_mont((uint64_t)x * f);   [x=x4 f=x8]
	mul x8, x4, x8                               // 18748
	//         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x8]
	mov w10, w8                                  // 18752
	mul w10, w10, w23                            // 18756
	//         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x10 p=x8]
	mul x10, x10, x24                            // 18760
	add x8, x8, x10                              // 18764
	lsr x8, x8, #32                              // 18768
	//       a[j] = u + r + e;   [u=x9 r=x7 e=x11 a=x26 j=x5]
	add w10, w9, w7                              // 18772
	add w10, w10, w11                            // 18776
	str w10, [x26, x5, lsl #2]                   // 18780 a
	//       a[j + h] = u + r + 16760834 - e;   [j=x5 h=x0 u=x9 r=x7 e=x11 a=x26]
	add x10, x5, x0                              // 18784
	add w12, w9, w7                              // 18788
	add w12, w12, w22                            // 18792
	sub w11, w12, w11                            // 18796
	str w11, [x26, x10, lsl #2]                  // 18800 a
	//       a[j + 2 * h] = u + 16760834 - r + f;   [h=x0 j=x5 u=x9 r=x7 f=x8 a=x26]
	mul x10, x25, x0                             // 18804
	add x10, x5, x10                             // 18808
	add w11, w9, w22                             // 18812
	sub w11, w11, w7                             // 18816
	add w11, w11, w8                             // 18820
	str w11, [x26, x10, lsl #2]                  // 18824 a
	//       a[j + 3 * h] = u + 0x1ff8004 - r - f;   [h=x0 j=x5 u=x9 r=x7 f=x8 a=x26]
	mul x10, x21, x0                             // 18828
	add x10, x5, x10                             // 18832
	add w9, w9, w19                              // 18836
	sub w7, w9, w7                               // 18840
	sub w7, w7, w8                               // 18844
	str w7, [x26, x10, lsl #2]                   // 18848 a
	//     }   [j=x5 j_end=x6]
	add x5, x5, #1                               // 18852
	cmp x5, x6                                   // 18856
	b.lo .L18612                                 // 18860
.L18864:
	//   }   [b=x17 b_end=x1]
	add x17, x17, #1                             // 18864
	adr x20, m_twiddles                          // 18868
	mov x16, #4                                  // 18872
	adr x15, m_twiddles+4                        // 18876
	cmp x17, x1                                  // 18880
	b.lo .L18560                                 // 18884
	ldr x27, [x28]                               // 18888 l
.L18892:
	// }   [l=x27]
	add x27, x27, #1                             // 18892
	mov x19, #64                                 // 18896
	mov x17, #0                                  // 18900
	cmp x27, #4                                  // 18904
	b.lo .L18504                                 // 18908
	mov x0, x17                                  // 18912
	ldr x30, [sp], #16                           // 18916
	ret                                          // 18920
	.fill 4, 1, 0

// ffrom(uint32_t x, uint32_t *restrict a, uint64_t a_len)
// frame of 32 bytes at x28: arguments and saved values from 0
m_ffrom:
	str x30, [sp, #-16]!                         // 18928
	// p_turn(x, a, a_len);
	ldr x0, [x28]                                // 18932 io
	str x0, [x28, #32]                           // 18936 argument io
	ldr x1, [x28, #8]                            // 18940 x
	str x1, [x28, #40]                           // 18944 argument x
	ldr x1, [x28, #16]                           // 18948 a
	str x1, [x28, #48]                           // 18952 argument a
	ldr x2, [x28, #24]                           // 18956 a_len
	str x2, [x28, #56]                           // 18960 argument a_len
	add x28, x28, #32                            // 18964
	bl m_turn                                    // 18968
	sub x28, x28, #32                            // 18972
	// p_lower(a, a_len);
	ldr x0, [x28]                                // 18976 io
	str x0, [x28, #32]                           // 18980 argument io
	ldr x0, [x28, #16]                           // 18984 a
	str x0, [x28, #40]                           // 18988 argument a
	ldr x0, [x28, #24]                           // 18992 a_len
	str x0, [x28, #48]                           // 18996 argument a_len
	add x28, x28, #32                            // 19000
	bl m_lower                                   // 19004
	sub x28, x28, #32                            // 19008
	mov x0, #0                                   // 19012
	ldr x30, [sp], #16                           // 19016
	ret                                          // 19020
	.fill 16, 1, 0

// lower(uint32_t *restrict a, uint64_t a_len)
// frame of 32 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_lower:
	str x30, [sp, #-16]!                         // 19040
	// for (uint64_t i = 0; i < a_len; i++) {
	//   a[i] = a[i] - 8380417 + (8380417 & (0 - ((a[i] - 8380417) >> 30)));
	// }
	mov x0, #57345                               // 19044
	movk x0, #127, lsl #16                       // 19048
	dup v0.4s, w0                                // 19052
	ldr x1, [x28, #16]                           // 19056 a_len
	and x2, x1, #0x3                             // 19060
	sub x2, x1, x2                               // 19064
	cmp x2, #0                                   // 19068
	b.ls .L19148                                 // 19072
	mov x27, #0                                  // 19076
	ldr x26, [x28, #8]                           // 19080 a
.L19084:
	add x0, x26, x27, lsl #2                     // 19084
	ldr q1, [x0]                                 // 19088
	sub v1.4s, v1.4s, v0.4s                      // 19092
	add x0, x26, x27, lsl #2                     // 19096
	ldr q2, [x0]                                 // 19100
	sub v2.4s, v2.4s, v0.4s                      // 19104
	ushr v2.4s, v2.4s, #30                       // 19108
	eor v3.16b, v3.16b, v3.16b                   // 19112
	sub v2.4s, v3.4s, v2.4s                      // 19116
	and v2.16b, v0.16b, v2.16b                   // 19120
	add v1.4s, v1.4s, v2.4s                      // 19124
	add x0, x26, x27, lsl #2                     // 19128
	str q1, [x0]                                 // 19132
	add x27, x27, #4                             // 19136
	cmp x27, x2                                  // 19140
	b.lo .L19084                                 // 19144
.L19148:
	cmp x2, x1                                   // 19148
	b.hs .L19232                                 // 19152
	ldr x27, [x28, #8]                           // 19156 a
	mov x26, #57345                              // 19160
	movk x26, #127, lsl #16                      // 19164
	mov x25, #0                                  // 19168
.L19172:
	ldr s16, [x27, x2, lsl #2]                   // 19172 a
	mov x0, v16.d[0]                             // 19176
	sub w0, w0, w26                              // 19180
	ldr s16, [x27, x2, lsl #2]                   // 19184 a
	mov x3, v16.d[0]                             // 19188
	sub w3, w3, w26                              // 19192
	lsr w3, w3, #30                              // 19196
	sub w3, w25, w3                              // 19200
	and w3, w26, w3                              // 19204
	add w0, w0, w3                               // 19208
	add x3, x27, x2, lsl #2                      // 19212
	str w0, [x3]                                 // 19216
	add x2, x2, #1                               // 19220
	cmp x2, x1                                   // 19224
	b.lo .L19172                                 // 19228
.L19232:
	mov x0, #0                                   // 19232
	ldr x30, [sp], #16                           // 19236
	ret                                          // 19240
	.fill 4, 1, 0

// turn(uint32_t x, uint32_t *restrict a, uint64_t a_len)
// frame of 32 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_turn:
	str x30, [sp, #-16]!                         // 19248
	// for (uint64_t i = 0; i < a_len; i++) {
	//   a[i] = x + 8380417 - a[i];
	// }
	ldr x0, [x28, #8]                            // 19252 x
	dup v0.4s, w0                                // 19256
	mov x1, #57345                               // 19260
	movk x1, #127, lsl #16                       // 19264
	dup v1.4s, w1                                // 19268
	ldr x2, [x28, #24]                           // 19272 a_len
	and x3, x2, #0x3                             // 19276
	sub x3, x2, x3                               // 19280
	cmp x3, #0                                   // 19284
	b.ls .L19336                                 // 19288
	mov x27, #0                                  // 19292
	ldr x26, [x28, #16]                          // 19296 a
.L19300:
	add v2.4s, v0.4s, v1.4s                      // 19300
	add x1, x26, x27, lsl #2                     // 19304
	ldr q3, [x1]                                 // 19308
	sub v2.4s, v2.4s, v3.4s                      // 19312
	add x1, x26, x27, lsl #2                     // 19316
	str q2, [x1]                                 // 19320
	add x27, x27, #4                             // 19324
	cmp x27, x3                                  // 19328
	b.lo .L19300                                 // 19332
.L19336:
	cmp x3, x2                                   // 19336
	b.hs .L19392                                 // 19340
	ldr x27, [x28, #16]                          // 19344 a
	mov x26, #57345                              // 19348
	movk x26, #127, lsl #16                      // 19352
.L19356:
	add w1, w0, w26                              // 19356
	ldr s16, [x27, x3, lsl #2]                   // 19360 a
	mov x4, v16.d[0]                             // 19364
	sub w1, w1, w4                               // 19368
	add x4, x27, x3, lsl #2                      // 19372
	str w1, [x4]                                 // 19376
	add x3, x3, #1                               // 19380
	cmp x3, x2                                   // 19384
	b.lo .L19356                                 // 19388
.L19392:
	mov x0, #0                                   // 19392
	ldr x30, [sp], #16                           // 19396
	ret                                          // 19400
	.fill 4, 1, 0

// pack(uint64_t c, uint8_t *restrict o, uint64_t o_len, const uint32_t *a, uint64_t a_len)
// frame of 48 bytes at x28: arguments and saved values from 0
m_pack:
	str x30, [sp, #-16]!                         // 19408
	// uint64_t acc = 0;
	// for (uint64_t i = 0; i < a_len; i++) {
	ldr x0, [x28, #40]                           // 19412 a_len
	cmp x0, #0                                   // 19416
	b.ls .L19532                                 // 19420
	mov x27, #0                                  // 19424
	mov x26, x27                                 // 19428
	ldr x25, [x28, #8]                           // 19432 c
	ldr x24, [x28, #16]                          // 19436 o
	ldr x23, [x28, #32]                          // 19440 a
.L19444:
	//   acc += (uint64_t)a[i] << ((i * c) & 7);   [a=x23 i=x26 c=x25 acc=x27]
	ldr s16, [x23, x26, lsl #2]                  // 19444 a
	mov x1, v16.d[0]                             // 19448
	mul x2, x26, x25                             // 19452
	and x2, x2, #0x7                             // 19456
	lsl x1, x1, x2                               // 19460
	add x27, x27, x1                             // 19464
	//   for (uint64_t p = (i * c) >> 3, p_end = ((i + 1) * c) >> 3; p < p_end; p++) {   [i=x26 c=x25]
	mul x1, x26, x25                             // 19468
	lsr x1, x1, #3                               // 19472
	add x2, x26, #1                              // 19476
	mul x2, x2, x25                              // 19480
	lsr x2, x2, #3                               // 19484
	cmp x1, x2                                   // 19488
	b.hs .L19520                                 // 19492
.L19496:
	//     o[p] = (uint8_t)acc;   [acc=x27 o=x24 p=x1]
	uxtb w3, w27                                 // 19496
	strb w3, [x24, x1]                           // 19500 o
	//     acc = acc >> 8;   [acc=x27]
	lsr x27, x27, #8                             // 19504
	//   }   [p=x1 p_end=x2]
	add x1, x1, #1                               // 19508
	cmp x1, x2                                   // 19512
	b.lo .L19496                                 // 19516
.L19520:
	// }   [i=x26]
	add x26, x26, #1                             // 19520
	cmp x26, x0                                  // 19524
	b.lo .L19444                                 // 19528
.L19532:
	mov x0, #0                                   // 19532
	ldr x30, [sp], #16                           // 19536
	ret                                          // 19540
	.fill 8, 1, 0

// bounded(const mldsa_io *io, uint32_t a[256], const uint8_t s[512])
// frame of 2096 bytes at x28: arguments and saved values from 0, p from 32, m from 544, b from 1056
m_bounded:
	str x30, [sp, #-16]!                         // 19552
	eor v0.16b, v0.16b, v0.16b                   // 19556
	add x0, x28, #32                             // 19560 &p
	add x1, x28, #2096                           // 19564 &next frame
.L19568:
	str q0, [x0]                                 // 19568 zeros
	add x0, x0, #16                              // 19572
	cmp x0, x1                                   // 19576
	b.lo .L19568                                 // 19580
	// for (uint64_t t = 0; t < 512; t++) {
	mov x27, #0                                  // 19584
	ldr x26, [x28, #16]                          // 19588 s
	mov x25, #2                                  // 19592
	add x24, x28, #32                            // 19596 &p
.L19600:
	//   p[t] = (uint8_t)(((uint8_t)((s[t] & 15) - 9) >> 7) + (uint8_t)((uint32_t)2 * ((uint8_t)((s[t] >> 4) - 9) >> 7)));   [s=x26 t=x27]
	ldr b16, [x26, x27]                          // 19600 s
	mov x0, v16.d[0]                             // 19604
	and w0, w0, #0xf                             // 19608
	sub w0, w0, #9                               // 19612
	uxtb w0, w0                                  // 19616
	lsr w0, w0, #7                               // 19620
	ldr b16, [x26, x27]                          // 19624 s
	mov x1, v16.d[0]                             // 19628
	lsr w1, w1, #4                               // 19632
	sub w1, w1, #9                               // 19636
	uxtb w1, w1                                  // 19640
	lsr w1, w1, #7                               // 19644
	mul w1, w25, w1                              // 19648
	add w0, w0, w1                               // 19652
	strb w0, [x24, x27]                          // 19656 p
	// }   [t=x27]
	add x27, x27, #1                             // 19660
	cmp x27, #512                                // 19664
	b.lo .L19600                                 // 19668
	// reveal(io, m, p, 512);
	mov x27, #0                                  // 19672
	add x25, x28, #544                           // 19676 &m
.L19680:
	ldr b16, [x24, x27]                          // 19680 p
	mov x0, v16.d[0]                             // 19684
	strb w0, [x25, x27]                          // 19688 m
	add x27, x27, #1                             // 19692
	cmp x27, #512                                // 19696
	b.lo .L19680                                 // 19700
	str x25, [x28, #2104]                        // 19704 argument p
	ldr x0, [x28]                                // 19708 io
	str x0, [x28, #2096]                         // 19712 argument io
	mov x1, #512                                 // 19716
	str x1, [x28, #2112]                         // 19720 argument len
	mov x2, #1                                   // 19724
	str x2, [x28, #2120]                         // 19728 argument word
	add x28, x28, #2096                          // 19732
	bl m_out1                                    // 19736
	sub x28, x28, #2096                          // 19740
	// uint64_t n = 0;
	// for (uint64_t t = 0; t < 512; t++) {
	mov x27, #0                                  // 19744
	mov x26, x27                                 // 19748
	ldr x25, [x28, #16]                          // 19752 s
	add x24, x28, #1056                          // 19756 &b
	add x23, x28, #544                           // 19760 &m
.L19764:
	//   if (n < 256) {   [n=x27]
	cmp x27, #256                                // 19764
	b.hs .L19828                                 // 19768
	//     b[n] = s[t] & 15;   [s=x25 t=x26 n=x27]
	ldr b16, [x25, x26]                          // 19772 s
	mov x0, v16.d[0]                             // 19776
	and w0, w0, #0xf                             // 19780
	str w0, [x24, x27, lsl #2]                   // 19784 b
	//     n += m[t] & 1;   [t=x26 n=x27]
	ldrb w0, [x23, x26]                          // 19788 m
	and x0, x0, #0x1                             // 19792
	add x27, x27, x0                             // 19796
	//     b[n] = s[t] >> 4;   [s=x25 t=x26 n=x27]
	ldr b16, [x25, x26]                          // 19800 s
	mov x0, v16.d[0]                             // 19804
	lsr w0, w0, #4                               // 19808
	str w0, [x24, x27, lsl #2]                   // 19812 b
	//     n += (uint64_t)m[t] >> 1;   [t=x26 n=x27]
	ldrb w0, [x23, x26]                          // 19816 m
	lsr x0, x0, #1                               // 19820
	add x27, x27, x0                             // 19824
.L19828:
	// }   [t=x26]
	add x26, x26, #1                             // 19828
	cmp x26, #512                                // 19832
	b.lo .L19764                                 // 19836
	// p_vcopy(a, 256, b, 256);
	str x27, [x28, #16]                          // 19840 n
	str x24, [x28, #2120]                        // 19844 argument b
	ldr x0, [x28]                                // 19848 io
	str x0, [x28, #2096]                         // 19852 argument io
	ldr x0, [x28, #8]                            // 19856 a
	str x0, [x28, #2104]                         // 19860 argument a
	mov x0, #256                                 // 19864
	str x0, [x28, #2112]                         // 19868 argument a_len
	str x0, [x28, #2128]                         // 19872 argument b_len
	add x28, x28, #2096                          // 19876
	bl m_vcopy                                   // 19880
	sub x28, x28, #2096                          // 19884
	// return n >> 8;
	ldr x0, [x28, #16]                           // 19888 n
	lsr x0, x0, #8                               // 19892
	ldr x30, [sp], #16                           // 19896
	ret                                          // 19900
	.fill 16, 1, 0

// vcopy(uint32_t *restrict a, uint64_t a_len, const uint32_t *b, uint64_t b_len)
// frame of 48 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_vcopy:
	str x30, [sp, #-16]!                         // 19920
	// for (uint64_t i = 0; i < a_len; i++) {
	//   a[i] = b[i];
	// }
	ldr x0, [x28, #16]                           // 19924 a_len
	and x1, x0, #0x3                             // 19928
	sub x1, x0, x1                               // 19932
	cmp x1, #0                                   // 19936
	b.ls .L19984                                 // 19940
	mov x27, #0                                  // 19944
	ldr x26, [x28, #8]                           // 19948 a
	ldr x25, [x28, #24]                          // 19952 b
.L19956:
	add x2, x25, x27, lsl #2                     // 19956
	ldr q0, [x2]                                 // 19960
	add x2, x26, x27, lsl #2                     // 19964
	str q0, [x2]                                 // 19968
	add x27, x27, #4                             // 19972
	cmp x27, x1                                  // 19976
	b.lo .L19956                                 // 19980
.L19984:
	cmp x1, x0                                   // 19984
	b.hs .L20028                                 // 19988
	ldr x27, [x28, #8]                           // 19992 a
	ldr x26, [x28, #24]                          // 19996 b
.L20000:
	ldr s16, [x26, x1, lsl #2]                   // 20000 b
	mov x2, v16.d[0]                             // 20004
	add x3, x27, x1, lsl #2                      // 20008
	str w2, [x3]                                 // 20012
	add x1, x1, #1                               // 20016
	cmp x1, x0                                   // 20020
	b.lo .L20000                                 // 20024
.L20028:
	mov x0, #0                                   // 20028
	ldr x30, [sp], #16                           // 20032
	ret                                          // 20036
	.fill 8, 1, 0

// expand(uint32_t A[restrict 7680], const uint8_t rho[32])
// frame of 1072 bytes at x28: arguments and saved values from 0, s from 48, ix from 1056
m_expand:
	str x30, [sp, #-16]!                         // 20048
	eor v0.16b, v0.16b, v0.16b                   // 20052
	add x0, x28, #48                             // 20056 &s
	add x1, x28, #1072                           // 20060 &next frame
.L20064:
	str q0, [x0]                                 // 20064 zeros
	add x0, x0, #16                              // 20068
	cmp x0, x1                                   // 20072
	b.lo .L20064                                 // 20076
	// uint64_t ok = 1;
	// for (uint64_t r = 0; r < 6; r++) {
	mov x0, #1                                   // 20080
	str x0, [x28, #24]                           // 20084 =1
	mov x27, #0                                  // 20088
	ldr x26, [x28]                               // 20092 io
	ldr x25, [x28, #16]                          // 20096 rho
.L20100:
	//   for (uint64_t c = 0; c < 5; c++) {
	str x27, [x28, #32]                          // 20100 r
	mov x24, #0                                  // 20104
.L20108:
	//     ix[0] = (uint8_t)c;   [c=x24]
	strb w24, [x28, #1056]                       // 20108 ix
	//     ix[1] = (uint8_t)r;   [r=x27]
	strb w27, [x28, #1057]                       // 20112 ix+1
	//     p_shake128_2(rho, 32, ix, 2, s, 840);   [rho=x25 io=x26]
	str x24, [x28, #40]                          // 20116 c
	str x26, [x28, #1072]                        // 20120 argument io
	str x25, [x28, #1080]                        // 20124 argument m0
	mov x0, #32                                  // 20128
	str x0, [x28, #1088]                         // 20132 argument m0_len
	add x1, x28, #1056                           // 20136 &ix
	str x1, [x28, #1096]                         // 20140 argument m1
	mov x2, #2                                   // 20144
	str x2, [x28, #1104]                         // 20148 argument m1_len
	add x3, x28, #48                             // 20152 &s
	str x3, [x28, #1112]                         // 20156 argument out
	mov x4, #840                                 // 20160
	str x4, [x28, #1120]                         // 20164 argument out_len
	add x28, x28, #1072                          // 20168
	bl m_shake128_2                              // 20172
	sub x28, x28, #1072                          // 20176
	//     uint64_t a = p_uniform(280, A + 256 * (5 * r + c), s);
	mov x0, #5                                   // 20180
	ldr x1, [x28, #32]                           // 20184 r
	mul x2, x0, x1                               // 20188
	ldr x3, [x28, #40]                           // 20192 c
	add x2, x2, x3                               // 20196
	mov x4, #256                                 // 20200
	mul x2, x4, x2                               // 20204
	ldr x5, [x28, #8]                            // 20208 A
	add x2, x5, x2, lsl #2                       // 20212
	str x2, [x28, #1088]                         // 20216 argument a
	ldr x2, [x28]                                // 20220 io
	str x2, [x28, #1072]                         // 20224 argument io
	mov x6, #280                                 // 20228
	str x6, [x28, #1080]                         // 20232 argument k
	add x7, x28, #48                             // 20236 &s
	str x7, [x28, #1096]                         // 20240 argument s
	add x28, x28, #1072                          // 20244
	bl m_uniform                                 // 20248
	sub x28, x28, #1072                          // 20252
	//     if (a == 0) {   [a=x0]
	cmp x0, #0                                   // 20256
	b.ne .L20408                                 // 20260
	//       p_shake128_2(rho, 32, ix, 2, s, 1008);
	ldr x0, [x28]                                // 20264 io
	str x0, [x28, #1072]                         // 20268 argument io
	ldr x1, [x28, #16]                           // 20272 rho
	str x1, [x28, #1080]                         // 20276 argument m0
	mov x2, #32                                  // 20280
	str x2, [x28, #1088]                         // 20284 argument m0_len
	add x3, x28, #1056                           // 20288 &ix
	str x3, [x28, #1096]                         // 20292 argument m1
	mov x4, #2                                   // 20296
	str x4, [x28, #1104]                         // 20300 argument m1_len
	add x5, x28, #48                             // 20304 &s
	str x5, [x28, #1112]                         // 20308 argument out
	mov x6, #1008                                // 20312
	str x6, [x28, #1120]                         // 20316 argument out_len
	add x28, x28, #1072                          // 20320
	bl m_shake128_2                              // 20324
	sub x28, x28, #1072                          // 20328
	//       a = p_uniform(336, A + 256 * (5 * r + c), s);
	mov x0, #5                                   // 20332
	ldr x1, [x28, #32]                           // 20336 r
	mul x2, x0, x1                               // 20340
	ldr x3, [x28, #40]                           // 20344 c
	add x2, x2, x3                               // 20348
	mov x4, #256                                 // 20352
	mul x2, x4, x2                               // 20356
	ldr x5, [x28, #8]                            // 20360 A
	add x2, x5, x2, lsl #2                       // 20364
	str x2, [x28, #1088]                         // 20368 argument a
	ldr x2, [x28]                                // 20372 io
	str x2, [x28, #1072]                         // 20376 argument io
	mov x6, #336                                 // 20380
	str x6, [x28, #1080]                         // 20384 argument k
	add x7, x28, #48                             // 20388 &s
	str x7, [x28, #1096]                         // 20392 argument s
	add x28, x28, #1072                          // 20396
	bl m_uniform                                 // 20400
	sub x28, x28, #1072                          // 20404
.L20408:
	//     ok &= a;   [a=x0]
	ldr x1, [x28, #24]                           // 20408 ok
	and x0, x1, x0                               // 20412
	//   }
	ldr x1, [x28, #40]                           // 20416 c
	add x24, x1, #1                              // 20420
	str x0, [x28, #24]                           // 20424 ok
	ldr x26, [x28]                               // 20428 io
	ldr x27, [x28, #32]                          // 20432 r
	ldr x25, [x28, #16]                          // 20436 rho
	cmp x24, #5                                  // 20440
	b.lo .L20108                                 // 20444
	// }   [r=x27]
	add x27, x27, #1                             // 20448
	cmp x27, #6                                  // 20452
	b.lo .L20100                                 // 20456
	// return ok;
	ldr x30, [sp], #16                           // 20460
	ret                                          // 20464
	.fill 12, 1, 0

// uniform(uint64_t k, uint32_t a[restrict 256], const uint8_t s[1008])
// frame of 32 bytes at x28: arguments and saved values from 0
m_uniform:
	str x30, [sp, #-16]!                         // 20480
	// uint64_t n = 0;
	// for (uint64_t t = 0, t_end = k; t < t_end; t++) {
	mov x0, #0                                   // 20484
	ldr x1, [x28, #8]                            // 20488 k
	cmp x1, #0                                   // 20492
	b.ls .L20600                                 // 20496
	mov x27, x0                                  // 20500
	ldr x26, [x28, #16]                          // 20504 a
	ldr x25, [x28, #24]                          // 20508 s
	mov x24, #3                                  // 20512
	mov x23, #57345                              // 20516
	movk x23, #127, lsl #16                      // 20520
.L20524:
	//   uint32_t load24_r = p_load24(s + 3 * t);   [t=x27 s=x25]
	mul x2, x24, x27                             // 20524
	add x2, x25, x2                              // 20528
	//     load24: return s[0] + ((uint32_t)s[1] << 8) + ((uint32_t)s[2] << 16);
	ldrh w3, [x2]                                // 20532
	ldrb w2, [x2, #2]                            // 20536
	lsl x2, x2, #16                              // 20540
	add x2, x3, x2                               // 20544
	//   uint32_t z = load24_r & 0x7fffff;   [load24_r=x2]
	and w2, w2, #0x7fffff                        // 20548
	//   if (z < 8380417 && n < 256) {   [z=x2 n=x0]
	cmp x2, x23                                  // 20552
	cset w3, lo                                  // 20556
	cmp x0, #256                                 // 20560
	cset w4, lo                                  // 20564
	and w3, w3, w4                               // 20568
	cmp x3, #0                                   // 20572
	b.eq .L20588                                 // 20576
	//     a[n] = z;   [a=x26 n=x0 z=x2]
	str w2, [x26, x0, lsl #2]                    // 20580 a
	//     n += 1;   [n=x0]
	add x0, x0, #1                               // 20584
.L20588:
	// }   [t=x27 t_end=x1]
	add x27, x27, #1                             // 20588
	cmp x27, x1                                  // 20592
	b.lo .L20524                                 // 20596
.L20600:
	// return n >> 8;   [n=x0]
	lsr x0, x0, #8                               // 20600
	ldr x30, [sp], #16                           // 20604
	ret                                          // 20608
	.fill 12, 1, 0

// shake128_2(const uint8_t *m0, uint64_t m0_len, const uint8_t *m1, uint64_t m1_len, uint8_t *restrict out, uint64_t out_len)
// frame of 272 bytes at x28: arguments and saved values from 0, state from 64
m_shake128_2:
	str x30, [sp, #-16]!                         // 20624
	eor v0.16b, v0.16b, v0.16b                   // 20628
	add x0, x28, #64                             // 20632 &state
	add x1, x28, #272                            // 20636 &next frame
.L20640:
	str q0, [x0]                                 // 20640 zeros
	add x0, x0, #16                              // 20644
	cmp x0, x1                                   // 20648
	b.lo .L20640                                 // 20652
	// uint64_t pos = 0;
	// pos = p_sponge_absorb(pos, 168, state, m0, m0_len);   [pos=0]
	ldr x0, [x28]                                // 20656 io
	str x0, [x28, #272]                          // 20660 argument io
	mov x2, #0                                   // 20664
	str x2, [x28, #280]                          // 20668 argument p
	mov x3, #168                                 // 20672
	str x3, [x28, #288]                          // 20676 argument rate
	add x4, x28, #64                             // 20680 &state
	str x4, [x28, #296]                          // 20684 argument a
	ldr x5, [x28, #8]                            // 20688 m0
	str x5, [x28, #304]                          // 20692 argument m
	ldr x5, [x28, #16]                           // 20696 m0_len
	str x5, [x28, #312]                          // 20700 argument m_len
	add x28, x28, #272                           // 20704
	bl m_sponge_absorb                           // 20708
	sub x28, x28, #272                           // 20712
	// pos = p_sponge_absorb(pos, 168, state, m1, m1_len);   [pos=x0]
	str x0, [x28, #280]                          // 20716 argument p
	ldr x0, [x28]                                // 20720 io
	str x0, [x28, #272]                          // 20724 argument io
	mov x1, #168                                 // 20728
	str x1, [x28, #288]                          // 20732 argument rate
	add x2, x28, #64                             // 20736 &state
	str x2, [x28, #296]                          // 20740 argument a
	ldr x3, [x28, #24]                           // 20744 m1
	str x3, [x28, #304]                          // 20748 argument m
	ldr x3, [x28, #32]                           // 20752 m1_len
	str x3, [x28, #312]                          // 20756 argument m_len
	add x28, x28, #272                           // 20760
	bl m_sponge_absorb                           // 20764
	sub x28, x28, #272                           // 20768
	// p_sponge_squeeze(pos, 168, 31, state, out, out_len);   [pos=x0]
	str x0, [x28, #280]                          // 20772 argument p
	ldr x0, [x28]                                // 20776 io
	str x0, [x28, #272]                          // 20780 argument io
	mov x0, #168                                 // 20784
	str x0, [x28, #288]                          // 20788 argument rate
	mov x1, #31                                  // 20792
	str x1, [x28, #296]                          // 20796 argument d
	add x2, x28, #64                             // 20800 &state
	str x2, [x28, #304]                          // 20804 argument a
	ldr x3, [x28, #40]                           // 20808 out
	str x3, [x28, #312]                          // 20812 argument out
	ldr x3, [x28, #48]                           // 20816 out_len
	str x3, [x28, #320]                          // 20820 argument out_len
	add x28, x28, #272                           // 20824
	bl m_sponge_squeeze                          // 20828
	sub x28, x28, #272                           // 20832
	mov x0, #0                                   // 20836
	ldr x30, [sp], #16                           // 20840
	ret                                          // 20844
	.fill 16, 1, 0

// shake256_2(const uint8_t *m0, uint64_t m0_len, const uint8_t *m1, uint64_t m1_len, uint8_t *restrict out, uint64_t out_len)
// frame of 272 bytes at x28: arguments and saved values from 0, state from 64
m_shake256_2:
	str x30, [sp, #-16]!                         // 20864
	eor v0.16b, v0.16b, v0.16b                   // 20868
	add x0, x28, #64                             // 20872 &state
	add x1, x28, #272                            // 20876 &next frame
.L20880:
	str q0, [x0]                                 // 20880 zeros
	add x0, x0, #16                              // 20884
	cmp x0, x1                                   // 20888
	b.lo .L20880                                 // 20892
	// uint64_t pos = 0;
	// pos = p_sponge_absorb(pos, 136, state, m0, m0_len);   [pos=0]
	ldr x0, [x28]                                // 20896 io
	str x0, [x28, #272]                          // 20900 argument io
	mov x2, #0                                   // 20904
	str x2, [x28, #280]                          // 20908 argument p
	mov x3, #136                                 // 20912
	str x3, [x28, #288]                          // 20916 argument rate
	add x4, x28, #64                             // 20920 &state
	str x4, [x28, #296]                          // 20924 argument a
	ldr x5, [x28, #8]                            // 20928 m0
	str x5, [x28, #304]                          // 20932 argument m
	ldr x5, [x28, #16]                           // 20936 m0_len
	str x5, [x28, #312]                          // 20940 argument m_len
	add x28, x28, #272                           // 20944
	bl m_sponge_absorb                           // 20948
	sub x28, x28, #272                           // 20952
	// pos = p_sponge_absorb(pos, 136, state, m1, m1_len);   [pos=x0]
	str x0, [x28, #280]                          // 20956 argument p
	ldr x0, [x28]                                // 20960 io
	str x0, [x28, #272]                          // 20964 argument io
	mov x1, #136                                 // 20968
	str x1, [x28, #288]                          // 20972 argument rate
	add x2, x28, #64                             // 20976 &state
	str x2, [x28, #296]                          // 20980 argument a
	ldr x3, [x28, #24]                           // 20984 m1
	str x3, [x28, #304]                          // 20988 argument m
	ldr x3, [x28, #32]                           // 20992 m1_len
	str x3, [x28, #312]                          // 20996 argument m_len
	add x28, x28, #272                           // 21000
	bl m_sponge_absorb                           // 21004
	sub x28, x28, #272                           // 21008
	// p_sponge_squeeze(pos, 136, 31, state, out, out_len);   [pos=x0]
	str x0, [x28, #280]                          // 21012 argument p
	ldr x0, [x28]                                // 21016 io
	str x0, [x28, #272]                          // 21020 argument io
	mov x0, #136                                 // 21024
	str x0, [x28, #288]                          // 21028 argument rate
	mov x1, #31                                  // 21032
	str x1, [x28, #296]                          // 21036 argument d
	add x2, x28, #64                             // 21040 &state
	str x2, [x28, #304]                          // 21044 argument a
	ldr x3, [x28, #40]                           // 21048 out
	str x3, [x28, #312]                          // 21052 argument out
	ldr x3, [x28, #48]                           // 21056 out_len
	str x3, [x28, #320]                          // 21060 argument out_len
	add x28, x28, #272                           // 21064
	bl m_sponge_squeeze                          // 21068
	sub x28, x28, #272                           // 21072
	mov x0, #0                                   // 21076
	ldr x30, [sp], #16                           // 21080
	ret                                          // 21084
	.fill 16, 1, 0

// shake256_1(const uint8_t *m0, uint64_t m0_len, uint8_t *restrict out, uint64_t out_len)
// frame of 256 bytes at x28: arguments and saved values from 0, state from 48
m_shake256_1:
	str x30, [sp, #-16]!                         // 21104
	eor v0.16b, v0.16b, v0.16b                   // 21108
	add x0, x28, #48                             // 21112 &state
	add x1, x28, #256                            // 21116 &next frame
.L21120:
	str q0, [x0]                                 // 21120 zeros
	add x0, x0, #16                              // 21124
	cmp x0, x1                                   // 21128
	b.lo .L21120                                 // 21132
	// uint64_t pos = 0;
	// pos = p_sponge_absorb(pos, 136, state, m0, m0_len);   [pos=0]
	ldr x0, [x28]                                // 21136 io
	str x0, [x28, #256]                          // 21140 argument io
	mov x2, #0                                   // 21144
	str x2, [x28, #264]                          // 21148 argument p
	mov x3, #136                                 // 21152
	str x3, [x28, #272]                          // 21156 argument rate
	add x4, x28, #48                             // 21160 &state
	str x4, [x28, #280]                          // 21164 argument a
	ldr x5, [x28, #8]                            // 21168 m0
	str x5, [x28, #288]                          // 21172 argument m
	ldr x5, [x28, #16]                           // 21176 m0_len
	str x5, [x28, #296]                          // 21180 argument m_len
	add x28, x28, #256                           // 21184
	bl m_sponge_absorb                           // 21188
	sub x28, x28, #256                           // 21192
	// p_sponge_squeeze(pos, 136, 31, state, out, out_len);   [pos=x0]
	str x0, [x28, #264]                          // 21196 argument p
	ldr x0, [x28]                                // 21200 io
	str x0, [x28, #256]                          // 21204 argument io
	mov x0, #136                                 // 21208
	str x0, [x28, #272]                          // 21212 argument rate
	mov x1, #31                                  // 21216
	str x1, [x28, #280]                          // 21220 argument d
	add x2, x28, #48                             // 21224 &state
	str x2, [x28, #288]                          // 21228 argument a
	ldr x3, [x28, #24]                           // 21232 out
	str x3, [x28, #296]                          // 21236 argument out
	ldr x3, [x28, #32]                           // 21240 out_len
	str x3, [x28, #304]                          // 21244 argument out_len
	add x28, x28, #256                           // 21248
	bl m_sponge_squeeze                          // 21252
	sub x28, x28, #256                           // 21256
	mov x0, #0                                   // 21260
	ldr x30, [sp], #16                           // 21264
	ret                                          // 21268
	.fill 8, 1, 0

// shake256_3(const uint8_t *m0, uint64_t m0_len, const uint8_t *m1, uint64_t m1_len, const uint8_t *m2, uint64_t m2_len, uint8_t *restrict out, uint64_t out_len)
// frame of 288 bytes at x28: arguments and saved values from 0, state from 80
m_shake256_3:
	str x30, [sp, #-16]!                         // 21280
	eor v0.16b, v0.16b, v0.16b                   // 21284
	add x0, x28, #80                             // 21288 &state
	add x1, x28, #288                            // 21292 &next frame
.L21296:
	str q0, [x0]                                 // 21296 zeros
	add x0, x0, #16                              // 21300
	cmp x0, x1                                   // 21304
	b.lo .L21296                                 // 21308
	// uint64_t pos = 0;
	// pos = p_sponge_absorb(pos, 136, state, m0, m0_len);   [pos=0]
	ldr x0, [x28]                                // 21312 io
	str x0, [x28, #288]                          // 21316 argument io
	mov x2, #0                                   // 21320
	str x2, [x28, #296]                          // 21324 argument p
	mov x3, #136                                 // 21328
	str x3, [x28, #304]                          // 21332 argument rate
	add x4, x28, #80                             // 21336 &state
	str x4, [x28, #312]                          // 21340 argument a
	ldr x5, [x28, #8]                            // 21344 m0
	str x5, [x28, #320]                          // 21348 argument m
	ldr x5, [x28, #16]                           // 21352 m0_len
	str x5, [x28, #328]                          // 21356 argument m_len
	add x28, x28, #288                           // 21360
	bl m_sponge_absorb                           // 21364
	sub x28, x28, #288                           // 21368
	// pos = p_sponge_absorb(pos, 136, state, m1, m1_len);   [pos=x0]
	str x0, [x28, #296]                          // 21372 argument p
	ldr x0, [x28]                                // 21376 io
	str x0, [x28, #288]                          // 21380 argument io
	mov x1, #136                                 // 21384
	str x1, [x28, #304]                          // 21388 argument rate
	add x2, x28, #80                             // 21392 &state
	str x2, [x28, #312]                          // 21396 argument a
	ldr x3, [x28, #24]                           // 21400 m1
	str x3, [x28, #320]                          // 21404 argument m
	ldr x3, [x28, #32]                           // 21408 m1_len
	str x3, [x28, #328]                          // 21412 argument m_len
	add x28, x28, #288                           // 21416
	bl m_sponge_absorb                           // 21420
	sub x28, x28, #288                           // 21424
	// pos = p_sponge_absorb(pos, 136, state, m2, m2_len);   [pos=x0]
	str x0, [x28, #296]                          // 21428 argument p
	ldr x0, [x28]                                // 21432 io
	str x0, [x28, #288]                          // 21436 argument io
	mov x1, #136                                 // 21440
	str x1, [x28, #304]                          // 21444 argument rate
	add x2, x28, #80                             // 21448 &state
	str x2, [x28, #312]                          // 21452 argument a
	ldr x3, [x28, #40]                           // 21456 m2
	str x3, [x28, #320]                          // 21460 argument m
	ldr x3, [x28, #48]                           // 21464 m2_len
	str x3, [x28, #328]                          // 21468 argument m_len
	add x28, x28, #288                           // 21472
	bl m_sponge_absorb                           // 21476
	sub x28, x28, #288                           // 21480
	// p_sponge_squeeze(pos, 136, 31, state, out, out_len);   [pos=x0]
	str x0, [x28, #296]                          // 21484 argument p
	ldr x0, [x28]                                // 21488 io
	str x0, [x28, #288]                          // 21492 argument io
	mov x0, #136                                 // 21496
	str x0, [x28, #304]                          // 21500 argument rate
	mov x1, #31                                  // 21504
	str x1, [x28, #312]                          // 21508 argument d
	add x2, x28, #80                             // 21512 &state
	str x2, [x28, #320]                          // 21516 argument a
	ldr x3, [x28, #56]                           // 21520 out
	str x3, [x28, #328]                          // 21524 argument out
	ldr x3, [x28, #64]                           // 21528 out_len
	str x3, [x28, #336]                          // 21532 argument out_len
	add x28, x28, #288                           // 21536
	bl m_sponge_squeeze                          // 21540
	sub x28, x28, #288                           // 21544
	mov x0, #0                                   // 21548
	ldr x30, [sp], #16                           // 21552
	ret                                          // 21556
	.fill 8, 1, 0

// sponge_squeeze(uint64_t p, uint64_t rate, uint64_t d, uint64_t a[restrict 25], uint8_t *restrict out, uint64_t out_len)
// frame of 64 bytes at x28: arguments and saved values from 0
m_sponge_squeeze:
	str x30, [sp, #-16]!                         // 21568
	// p_sponge_xor(p, d, a);
	//   sponge_xor: a[p >> 3] ^= (uint64_t)(uint8_t)b << (8 * (p & 7));
	ldr x0, [x28, #8]                            // 21572 p
	lsr x1, x0, #3                               // 21576
	lsr x2, x0, #3                               // 21580
	ldr x3, [x28, #32]                           // 21584 sponge_squeeze.a
	ldr x2, [x3, x2, lsl #3]                     // 21588 sponge_squeeze.a
	ldr x4, [x28, #24]                           // 21592 b
	uxtb w4, w4                                  // 21596
	and x0, x0, #0x7                             // 21600
	mov x5, #8                                   // 21604
	mul x0, x5, x0                               // 21608
	lsl x0, x4, x0                               // 21612
	eor x0, x2, x0                               // 21616
	str x0, [x3, x1, lsl #3]                     // 21620 sponge_squeeze.a
	// p_sponge_xor(rate - 1, 128, a);
	ldr x0, [x28, #16]                           // 21624 rate
	sub x1, x0, #1                               // 21628
	//   sponge_xor: a[p >> 3] ^= (uint64_t)(uint8_t)b << (8 * (p & 7));   [p=x1 sponge_squeeze.a=x3 b=128]
	lsr x2, x1, #3                               // 21632
	lsr x4, x1, #3                               // 21636
	ldr x4, [x3, x4, lsl #3]                     // 21640 sponge_squeeze.a
	and x1, x1, #0x7                             // 21644
	mul x1, x5, x1                               // 21648
	mov x6, #128                                 // 21652
	lsl x1, x6, x1                               // 21656
	eor x1, x4, x1                               // 21660
	str x1, [x3, x2, lsl #3]                     // 21664 sponge_squeeze.a
	// uint64_t blocks = out_len / rate;   [rate=x0]
	ldr x1, [x28, #48]                           // 21668 out_len
	udiv x2, x1, x0                              // 21672
	// for (uint64_t i = 0, i_end = blocks; i < i_end; i++) {   [blocks=x2]
	cmp x2, #0                                   // 21676
	b.ls .L21820                                 // 21680
	str x2, [x28, #24]                           // 21684 blocks
	mov x4, #0                                   // 21688
	str x4, [x28, #8]                            // 21692 =0
	ldr x27, [x28]                               // 21696 io
.L21700:
	//   p_keccak_f(a);   [a=x3 io=x27]
	str x27, [x28, #64]                          // 21700 argument io
	str x3, [x28, #72]                           // 21704 argument a
	add x28, x28, #64                            // 21708
	bl m_keccak_f                                // 21712
	sub x28, x28, #64                            // 21716
	//   p_sponge_read(out + rate * i, rate, a);
	ldr x0, [x28, #16]                           // 21720 rate
	ldr x1, [x28, #8]                            // 21724 i
	mul x2, x0, x1                               // 21728
	ldr x3, [x28, #40]                           // 21732 out
	add x2, x3, x2                               // 21736
	str x2, [x28, #72]                           // 21740 argument out
	str x0, [x28, #80]                           // 21744 argument out_len
	ldr x2, [x28]                                // 21748 io
	str x2, [x28, #64]                           // 21752 argument io
	ldr x4, [x28, #32]                           // 21756 a
	str x4, [x28, #88]                           // 21760 argument a
	add x28, x28, #64                            // 21764
	bl m_sponge_read                             // 21768
	sub x28, x28, #64                            // 21772
	// }
	ldr x0, [x28, #8]                            // 21776 i
	add x0, x0, #1                               // 21780
	str x0, [x28, #8]                            // 21784 i
	ldr x27, [x28]                               // 21788 io
	ldr x3, [x28, #32]                           // 21792 a
	ldr x1, [x28, #24]                           // 21796 blocks
	cmp x0, x1                                   // 21800
	b.lo .L21700                                 // 21804
	ldr x0, [x28, #16]                           // 21808 rate
	mov x2, x1                                   // 21812
	ldr x1, [x28, #48]                           // 21816 out_len
.L21820:
	// uint64_t rest = out_len % rate;   [out_len=x1 rate=x0]
	udiv x4, x1, x0                              // 21820
	mul x4, x4, x0                               // 21824
	sub x1, x1, x4                               // 21828
	// if (rest != 0) {   [rest=x1]
	cmp x1, #0                                   // 21832
	b.eq .L21932                                 // 21836
	//   p_keccak_f(a);   [a=x3]
	str x1, [x28, #8]                            // 21840 rest
	str x2, [x28, #24]                           // 21844 blocks
	str x3, [x28, #72]                           // 21848 argument a
	ldr x4, [x28]                                // 21852 io
	str x4, [x28, #64]                           // 21856 argument io
	add x28, x28, #64                            // 21860
	bl m_keccak_f                                // 21864
	sub x28, x28, #64                            // 21868
	//   p_sponge_read(out + rate * blocks, rest, a);
	ldr x0, [x28, #16]                           // 21872 rate
	ldr x1, [x28, #24]                           // 21876 blocks
	mul x0, x0, x1                               // 21880
	ldr x1, [x28, #40]                           // 21884 out
	add x0, x1, x0                               // 21888
	str x0, [x28, #72]                           // 21892 argument out
	ldr x0, [x28]                                // 21896 io
	str x0, [x28, #64]                           // 21900 argument io
	ldr x0, [x28, #8]                            // 21904 rest
	str x0, [x28, #80]                           // 21908 argument out_len
	ldr x0, [x28, #32]                           // 21912 a
	str x0, [x28, #88]                           // 21916 argument a
	add x28, x28, #64                            // 21920
	bl m_sponge_read                             // 21924
	sub x28, x28, #64                            // 21928
.L21932:
	mov x0, #0                                   // 21932
	ldr x30, [sp], #16                           // 21936
	ret                                          // 21940
	.fill 8, 1, 0

// sponge_read(uint8_t *restrict out, uint64_t out_len, const uint64_t a[25])
// frame of 32 bytes at x28: arguments and saved values from 0
m_sponge_read:
	str x30, [sp, #-16]!                         // 21952
	// for (uint64_t i = 0, i_end = out_len >> 3; i < i_end; i++) {
	ldr x0, [x28, #16]                           // 21956 out_len
	lsr x1, x0, #3                               // 21960
	cmp x1, #0                                   // 21964
	b.ls .L22104                                 // 21968
	mov x27, #0                                  // 21972
	ldr x26, [x28, #8]                           // 21976 out
	ldr x25, [x28, #24]                          // 21980 a
	mov x24, #8                                  // 21984
.L21988:
	//   p_store_lane(a[i], out + 8 * i);   [a=x25 i=x27 out=x26]
	ldr x2, [x25, x27, lsl #3]                   // 21988 a
	mul x3, x24, x27                             // 21992
	add x3, x26, x3                              // 21996
	//     store_lane: out[0] = (uint8_t)v;   [v=x2]
	uxtb w4, w2                                  // 22000
	strb w4, [x3]                                // 22004
	//     store_lane: out[1] = (uint8_t)(v >> 8);   [v=x2]
	lsr x4, x2, #8                               // 22008
	uxtb w4, w4                                  // 22012
	strb w4, [x3, #1]                            // 22016
	//     store_lane: out[2] = (uint8_t)(v >> 16);   [v=x2]
	lsr x4, x2, #16                              // 22020
	uxtb w4, w4                                  // 22024
	strb w4, [x3, #2]                            // 22028
	//     store_lane: out[3] = (uint8_t)(v >> 24);   [v=x2]
	lsr x4, x2, #24                              // 22032
	uxtb w4, w4                                  // 22036
	strb w4, [x3, #3]                            // 22040
	//     store_lane: out[4] = (uint8_t)(v >> 32);   [v=x2]
	lsr x4, x2, #32                              // 22044
	uxtb w4, w4                                  // 22048
	strb w4, [x3, #4]                            // 22052
	//     store_lane: out[5] = (uint8_t)(v >> 40);   [v=x2]
	lsr x4, x2, #40                              // 22056
	uxtb w4, w4                                  // 22060
	strb w4, [x3, #5]                            // 22064
	//     store_lane: out[6] = (uint8_t)(v >> 48);   [v=x2]
	lsr x4, x2, #48                              // 22068
	uxtb w4, w4                                  // 22072
	strb w4, [x3, #6]                            // 22076
	//     store_lane: out[7] = (uint8_t)(v >> 56);   [v=x2]
	lsr x2, x2, #56                              // 22080
	uxtb w2, w2                                  // 22084
	strb w2, [x3, #7]                            // 22088
	// }   [i=x27 i_end=x1]
	add x27, x27, #1                             // 22092
	cmp x27, x1                                  // 22096
	b.lo .L21988                                 // 22100
.L22104:
	// for (uint64_t j = out_len - (out_len & 7); j < out_len; j++) {   [out_len=x0]
	and x1, x0, #0x7                             // 22104
	sub x1, x0, x1                               // 22108
	cmp x1, x0                                   // 22112
	b.hs .L22172                                 // 22116
	ldr x27, [x28, #8]                           // 22120 out
	ldr x26, [x28, #24]                          // 22124 a
	mov x25, #8                                  // 22128
.L22132:
	//   out[j] = (uint8_t)(a[j >> 3] >> (8 * (j & 7)));   [j=x1 a=x26 out=x27]
	lsr x2, x1, #3                               // 22132
	ldr x2, [x26, x2, lsl #3]                    // 22136 a
	and x3, x1, #0x7                             // 22140
	mul x3, x25, x3                              // 22144
	lsr x2, x2, x3                               // 22148
	uxtb w2, w2                                  // 22152
	strb w2, [x27, x1]                           // 22156 out
	// }   [j=x1]
	add x1, x1, #1                               // 22160
	cmp x1, x0                                   // 22164
	b.lo .L22132                                 // 22168
.L22172:
	mov x0, #0                                   // 22172
	ldr x30, [sp], #16                           // 22176
	ret                                          // 22180
	.fill 8, 1, 0

// sponge_absorb(uint64_t p, uint64_t rate, uint64_t a[restrict 25], const uint8_t *m, uint64_t m_len)
// frame of 48 bytes at x28: arguments and saved values from 0
m_sponge_absorb:
	str x30, [sp, #-16]!                         // 22192
	// uint64_t pos = p;
	// for (uint64_t i = 0; i < m_len; i++) {
	ldr x0, [x28, #40]                           // 22196 m_len
	cmp x0, #0                                   // 22200
	b.ls .L22360                                 // 22204
	ldr x27, [x28, #8]                           // 22208 p
	mov x26, #0                                  // 22212
	ldr x25, [x28]                               // 22216 io
	ldr x24, [x28, #16]                          // 22220 rate
	ldr x23, [x28, #24]                          // 22224 a
	ldr x22, [x28, #32]                          // 22228 m
.L22232:
	//   p_sponge_xor(pos, m[i], a);   [m=x22 i=x26 pos=x27]
	ldr b16, [x22, x26]                          // 22232 m
	mov x1, v16.d[0]                             // 22236
	//     sponge_xor: a[p >> 3] ^= (uint64_t)(uint8_t)b << (8 * (p & 7));   [p=x27 sponge_absorb.a=x23 b=x1]
	lsr x2, x27, #3                              // 22240
	lsr x3, x27, #3                              // 22244
	ldr x3, [x23, x3, lsl #3]                    // 22248 sponge_absorb.a
	uxtb w1, w1                                  // 22252
	and x4, x27, #0x7                            // 22256
	mov x5, #8                                   // 22260
	mul x4, x5, x4                               // 22264
	lsl x1, x1, x4                               // 22268
	eor x1, x3, x1                               // 22272
	str x1, [x23, x2, lsl #3]                    // 22276 sponge_absorb.a
	//   pos += 1;   [pos=x27]
	add x27, x27, #1                             // 22280
	//   if (pos == rate) {   [pos=x27 rate=x24]
	cmp x27, x24                                 // 22284
	b.ne .L22344                                 // 22288
	//     p_keccak_f(a);   [a=x23 io=x25]
	str x26, [x28, #8]                           // 22292 i
	str x25, [x28, #48]                          // 22296 argument io
	str x23, [x28, #56]                          // 22300 argument a
	add x28, x28, #48                            // 22304
	bl m_keccak_f                                // 22308
	sub x28, x28, #48                            // 22312
	//     pos = 0;
	ldr x25, [x28]                               // 22316 io
	ldr x24, [x28, #16]                          // 22320 rate
	mov x27, #0                                  // 22324
	ldr x23, [x28, #24]                          // 22328 a
	ldr x22, [x28, #32]                          // 22332 m
	ldr x26, [x28, #8]                           // 22336 i
	ldr x0, [x28, #40]                           // 22340
.L22344:
	// }   [i=x26]
	add x26, x26, #1                             // 22344
	cmp x26, x0                                  // 22348
	b.lo .L22232                                 // 22352
	str x27, [x28, #8]                           // 22356 pos
.L22360:
	// return pos;
	ldr x0, [x28, #8]                            // 22360 pos
	ldr x30, [sp], #16                           // 22364
	ret                                          // 22368
	.fill 12, 1, 0

// keccak_f(uint64_t a[restrict 25])
// frame of 256 bytes at x28: arguments and saved values from 0
m_keccak_f:
	str x30, [sp, #-16]!                         // 22384
	// uint64_t a0 = a[0];
	ldr x0, [x28, #8]                            // 22388 a
	ldr x1, [x0]                                 // 22392 a
	// uint64_t a1 = a[1];   [a=x0]
	ldr x2, [x0, #8]                             // 22396 a+8
	// uint64_t a2 = a[2];   [a=x0]
	ldr x3, [x0, #16]                            // 22400 a+16
	// uint64_t a3 = a[3];   [a=x0]
	ldr x4, [x0, #24]                            // 22404 a+24
	// uint64_t a4 = a[4];   [a=x0]
	ldr x5, [x0, #32]                            // 22408 a+32
	// uint64_t a5 = a[5];   [a=x0]
	ldr x6, [x0, #40]                            // 22412 a+40
	// uint64_t a6 = a[6];   [a=x0]
	ldr x7, [x0, #48]                            // 22416 a+48
	// uint64_t a7 = a[7];   [a=x0]
	ldr x8, [x0, #56]                            // 22420 a+56
	// uint64_t a8 = a[8];   [a=x0]
	ldr x9, [x0, #64]                            // 22424 a+64
	// uint64_t a9 = a[9];   [a=x0]
	ldr x10, [x0, #72]                           // 22428 a+72
	// uint64_t a10 = a[10];   [a=x0]
	ldr x11, [x0, #80]                           // 22432 a+80
	// uint64_t a11 = a[11];   [a=x0]
	ldr x12, [x0, #88]                           // 22436 a+88
	// uint64_t a12 = a[12];   [a=x0]
	ldr x13, [x0, #96]                           // 22440 a+96
	// uint64_t a13 = a[13];   [a=x0]
	ldr x14, [x0, #104]                          // 22444 a+104
	// uint64_t a14 = a[14];   [a=x0]
	ldr x15, [x0, #112]                          // 22448 a+112
	// uint64_t a15 = a[15];   [a=x0]
	ldr x16, [x0, #120]                          // 22452 a+120
	// uint64_t a16 = a[16];   [a=x0]
	ldr x17, [x0, #128]                          // 22456 a+128
	// uint64_t a17 = a[17];   [a=x0]
	ldr x19, [x0, #136]                          // 22460 a+136
	// uint64_t a18 = a[18];   [a=x0]
	ldr x20, [x0, #144]                          // 22464 a+144
	// uint64_t a19 = a[19];   [a=x0]
	ldr x21, [x0, #152]                          // 22468 a+152
	// uint64_t a20 = a[20];   [a=x0]
	ldr x22, [x0, #160]                          // 22472 a+160
	// uint64_t a21 = a[21];   [a=x0]
	ldr x23, [x0, #168]                          // 22476 a+168
	// uint64_t a22 = a[22];   [a=x0]
	ldr x24, [x0, #176]                          // 22480 a+176
	// uint64_t a23 = a[23];   [a=x0]
	ldr x25, [x0, #184]                          // 22484 a+184
	// uint64_t a24 = a[24];   [a=x0]
	ldr x26, [x0, #192]                          // 22488 a+192
	// for (uint64_t r = 0; r < 12; r++) {
	str x1, [x28]                                // 22492 a0
	str x3, [x28, #16]                           // 22496 a2
	str x4, [x28, #24]                           // 22500 a3
	str x5, [x28, #32]                           // 22504 a4
	str x6, [x28, #40]                           // 22508 a5
	str x7, [x28, #48]                           // 22512 a6
	str x8, [x28, #56]                           // 22516 a7
	str x9, [x28, #64]                           // 22520 a8
	str x10, [x28, #72]                          // 22524 a9
	str x11, [x28, #80]                          // 22528 a10
	str x12, [x28, #88]                          // 22532 a11
	str x13, [x28, #96]                          // 22536 a12
	str x14, [x28, #104]                         // 22540 a13
	str x16, [x28, #112]                         // 22544 a15
	str x17, [x28, #120]                         // 22548 a16
	str x19, [x28, #128]                         // 22552 a17
	str x20, [x28, #136]                         // 22556 a18
	str x21, [x28, #144]                         // 22560 a19
	str x22, [x28, #152]                         // 22564 a20
	str x23, [x28, #160]                         // 22568 a21
	str x24, [x28, #168]                         // 22572 a22
	str x25, [x28, #176]                         // 22576 a23
	str x26, [x28, #184]                         // 22580 a24
	mov x27, #0                                  // 22584
.L22588:
	//   uint64_t c0 = a0 ^ a5 ^ a10 ^ a15 ^ a20;
	ldr x0, [x28]                                // 22588 a0
	ldr x1, [x28, #40]                           // 22592 a5
	eor x3, x0, x1                               // 22596
	ldr x4, [x28, #80]                           // 22600 a10
	eor x3, x3, x4                               // 22604
	ldr x5, [x28, #112]                          // 22608 a15
	eor x3, x3, x5                               // 22612
	ldr x6, [x28, #152]                          // 22616 a20
	eor x3, x3, x6                               // 22620
	//   uint64_t c1 = a1 ^ a6 ^ a11 ^ a16 ^ a21;   [a1=x2]
	ldr x7, [x28, #48]                           // 22624 a6
	eor x8, x2, x7                               // 22628
	ldr x9, [x28, #88]                           // 22632 a11
	eor x8, x8, x9                               // 22636
	ldr x10, [x28, #120]                         // 22640 a16
	eor x8, x8, x10                              // 22644
	ldr x11, [x28, #160]                         // 22648 a21
	eor x8, x8, x11                              // 22652
	//   uint64_t c2 = a2 ^ a7 ^ a12 ^ a17 ^ a22;
	ldr x12, [x28, #16]                          // 22656 a2
	ldr x13, [x28, #56]                          // 22660 a7
	eor x14, x12, x13                            // 22664
	ldr x16, [x28, #96]                          // 22668 a12
	eor x14, x14, x16                            // 22672
	ldr x17, [x28, #128]                         // 22676 a17
	eor x14, x14, x17                            // 22680
	ldr x19, [x28, #168]                         // 22684 a22
	eor x14, x14, x19                            // 22688
	//   uint64_t c3 = a3 ^ a8 ^ a13 ^ a18 ^ a23;
	ldr x20, [x28, #24]                          // 22692 a3
	ldr x21, [x28, #64]                          // 22696 a8
	eor x22, x20, x21                            // 22700
	ldr x23, [x28, #104]                         // 22704 a13
	eor x22, x22, x23                            // 22708
	ldr x24, [x28, #136]                         // 22712 a18
	eor x22, x22, x24                            // 22716
	ldr x25, [x28, #176]                         // 22720 a23
	eor x22, x22, x25                            // 22724
	//   uint64_t c4 = a4 ^ a9 ^ a14 ^ a19 ^ a24;   [a14=x15]
	ldr x26, [x28, #32]                          // 22728 a4
	ldr x11, [x28, #72]                          // 22732 a9
	eor x5, x26, x11                             // 22736
	eor x5, x5, x15                              // 22740
	ldr x21, [x28, #144]                         // 22744 a19
	eor x5, x5, x21                              // 22748
	ldr x12, [x28, #184]                         // 22752 a24
	eor x5, x5, x12                              // 22756
	//   uint64_t d0 = c4 ^ rotl64(c1, 1);   [c1=x8 c4=x5]
	str x15, [x28, #192]                         // 22760 a14
	ror x15, x8, #63                             // 22764
	eor x15, x5, x15                             // 22768
	//   uint64_t d1 = c0 ^ rotl64(c2, 1);   [c2=x14 c0=x3]
	ror x25, x14, #63                            // 22772
	eor x25, x3, x25                             // 22776
	//   uint64_t d2 = c1 ^ rotl64(c3, 1);   [c3=x22 c1=x8]
	ror x17, x22, #63                            // 22780
	eor x8, x8, x17                              // 22784
	//   uint64_t d3 = c2 ^ rotl64(c4, 1);   [c4=x5 c2=x14]
	ror x5, x5, #63                              // 22788
	eor x5, x14, x5                              // 22792
	//   uint64_t d4 = c3 ^ rotl64(c0, 1);   [c0=x3 c3=x22]
	ror x3, x3, #63                              // 22796
	eor x3, x22, x3                              // 22800
	//   uint64_t b0 = rotl64(a0 ^ d0, 0);   [a0=x0 d0=x15]
	eor x0, x0, x15                              // 22804
	//   uint64_t b1 = rotl64(a6 ^ d1, 44);   [a6=x7 d1=x25]
	eor x7, x7, x25                              // 22808
	ror x7, x7, #20                              // 22812
	//   uint64_t b2 = rotl64(a12 ^ d2, 43);   [a12=x16 d2=x8]
	eor x14, x16, x8                             // 22816
	ror x14, x14, #21                            // 22820
	//   uint64_t b3 = rotl64(a18 ^ d3, 21);   [a18=x24 d3=x5]
	eor x16, x24, x5                             // 22824
	ror x16, x16, #43                            // 22828
	//   uint64_t b4 = rotl64(a24 ^ d4, 14);   [a24=x12 d4=x3]
	eor x12, x12, x3                             // 22832
	ror x12, x12, #50                            // 22836
	//   uint64_t e0 = b0 ^ (~b1 & b2) ^ p_keccak_rc[2 * r];   [b1=x7 b2=x14 b0=x0 r=x27]
	mvn x17, x7                                  // 22840
	and x17, x17, x14                            // 22844
	eor x17, x0, x17                             // 22848
	mov x22, #2                                  // 22852
	mul x24, x22, x27                            // 22856
	adr x22, m_keccak_rc                         // 22860
	ldr x24, [x22, x24, lsl #3]                  // 22864 keccak_rc
	eor x17, x17, x24                            // 22868
	//   uint64_t e1 = b1 ^ (~b2 & b3);   [b2=x14 b3=x16 b1=x7]
	mvn x24, x14                                 // 22872
	and x24, x24, x16                            // 22876
	eor x24, x7, x24                             // 22880
	//   uint64_t e2 = b2 ^ (~b3 & b4);   [b3=x16 b4=x12 b2=x14]
	mvn x22, x16                                 // 22884
	and x22, x22, x12                            // 22888
	eor x14, x14, x22                            // 22892
	//   uint64_t e3 = b3 ^ (~b4 & b0);   [b4=x12 b0=x0 b3=x16]
	mvn x22, x12                                 // 22896
	and x22, x22, x0                             // 22900
	eor x16, x16, x22                            // 22904
	//   uint64_t e4 = b4 ^ (~b0 & b1);   [b0=x0 b1=x7 b4=x12]
	mvn x0, x0                                   // 22908
	and x0, x0, x7                               // 22912
	eor x0, x12, x0                              // 22916
	//   uint64_t b5 = rotl64(a3 ^ d3, 28);   [a3=x20 d3=x5]
	eor x7, x20, x5                              // 22920
	ror x7, x7, #36                              // 22924
	//   uint64_t b6 = rotl64(a9 ^ d4, 20);   [a9=x11 d4=x3]
	eor x11, x11, x3                             // 22928
	ror x11, x11, #44                            // 22932
	//   uint64_t b7 = rotl64(a10 ^ d0, 3);   [a10=x4 d0=x15]
	eor x4, x4, x15                              // 22936
	ror x4, x4, #61                              // 22940
	//   uint64_t b8 = rotl64(a16 ^ d1, 45);   [a16=x10 d1=x25]
	eor x10, x10, x25                            // 22944
	ror x10, x10, #19                            // 22948
	//   uint64_t b9 = rotl64(a22 ^ d2, 61);   [a22=x19 d2=x8]
	eor x12, x19, x8                             // 22952
	ror x12, x12, #3                             // 22956
	//   uint64_t e5 = b5 ^ (~b6 & b7);   [b6=x11 b7=x4 b5=x7]
	mvn x19, x11                                 // 22960
	and x19, x19, x4                             // 22964
	eor x19, x7, x19                             // 22968
	//   uint64_t e6 = b6 ^ (~b7 & b8);   [b7=x4 b8=x10 b6=x11]
	mvn x20, x4                                  // 22972
	and x20, x20, x10                            // 22976
	eor x20, x11, x20                            // 22980
	//   uint64_t e7 = b7 ^ (~b8 & b9);   [b8=x10 b9=x12 b7=x4]
	mvn x22, x10                                 // 22984
	and x22, x22, x12                            // 22988
	eor x4, x4, x22                              // 22992
	//   uint64_t e8 = b8 ^ (~b9 & b5);   [b9=x12 b5=x7 b8=x10]
	mvn x22, x12                                 // 22996
	and x22, x22, x7                             // 23000
	eor x10, x10, x22                            // 23004
	//   uint64_t e9 = b9 ^ (~b5 & b6);   [b5=x7 b6=x11 b9=x12]
	mvn x7, x7                                   // 23008
	and x7, x7, x11                              // 23012
	eor x7, x12, x7                              // 23016
	//   uint64_t b10 = rotl64(a1 ^ d1, 1);   [a1=x2 d1=x25]
	eor x11, x2, x25                             // 23020
	ror x11, x11, #63                            // 23024
	//   uint64_t b11 = rotl64(a7 ^ d2, 6);   [a7=x13 d2=x8]
	eor x12, x13, x8                             // 23028
	ror x12, x12, #58                            // 23032
	//   uint64_t b12 = rotl64(a13 ^ d3, 25);   [a13=x23 d3=x5]
	eor x13, x23, x5                             // 23036
	ror x13, x13, #39                            // 23040
	//   uint64_t b13 = rotl64(a19 ^ d4, 8);   [a19=x21 d4=x3]
	eor x21, x21, x3                             // 23044
	ror x21, x21, #56                            // 23048
	//   uint64_t b14 = rotl64(a20 ^ d0, 18);   [a20=x6 d0=x15]
	eor x6, x6, x15                              // 23052
	ror x6, x6, #46                              // 23056
	//   uint64_t e10 = b10 ^ (~b11 & b12);   [b11=x12 b12=x13 b10=x11]
	mvn x22, x12                                 // 23060
	and x22, x22, x13                            // 23064
	eor x22, x11, x22                            // 23068
	//   uint64_t e11 = b11 ^ (~b12 & b13);   [b12=x13 b13=x21 b11=x12]
	mvn x23, x13                                 // 23072
	and x23, x23, x21                            // 23076
	eor x23, x12, x23                            // 23080
	//   uint64_t e12 = b12 ^ (~b13 & b14);   [b13=x21 b14=x6 b12=x13]
	mvn x2, x21                                  // 23084
	and x2, x2, x6                               // 23088
	eor x13, x13, x2                             // 23092
	//   uint64_t e13 = b13 ^ (~b14 & b10);   [b14=x6 b10=x11 b13=x21]
	mvn x2, x6                                   // 23096
	and x2, x2, x11                              // 23100
	eor x21, x21, x2                             // 23104
	//   uint64_t e14 = b14 ^ (~b10 & b11);   [b10=x11 b11=x12 b14=x6]
	mvn x11, x11                                 // 23108
	and x11, x11, x12                            // 23112
	eor x6, x6, x11                              // 23116
	//   uint64_t b15 = rotl64(a4 ^ d4, 27);   [a4=x26 d4=x3]
	eor x11, x26, x3                             // 23120
	ror x11, x11, #37                            // 23124
	//   uint64_t b16 = rotl64(a5 ^ d0, 36);   [a5=x1 d0=x15]
	eor x1, x1, x15                              // 23128
	ror x1, x1, #28                              // 23132
	//   uint64_t b17 = rotl64(a11 ^ d1, 10);   [a11=x9 d1=x25]
	eor x9, x9, x25                              // 23136
	ror x9, x9, #54                              // 23140
	//   uint64_t b18 = rotl64(a17 ^ d2, 15);   [d2=x8]
	ldr x12, [x28, #128]                         // 23144 a17
	eor x12, x12, x8                             // 23148
	ror x12, x12, #49                            // 23152
	//   uint64_t b19 = rotl64(a23 ^ d3, 56);   [d3=x5]
	ldr x26, [x28, #176]                         // 23156 a23
	eor x26, x26, x5                             // 23160
	ror x26, x26, #8                             // 23164
	//   uint64_t e15 = b15 ^ (~b16 & b17);   [b16=x1 b17=x9 b15=x11]
	mvn x2, x1                                   // 23168
	and x2, x2, x9                               // 23172
	eor x2, x11, x2                              // 23176
	//   uint64_t e16 = b16 ^ (~b17 & b18);   [b17=x9 b18=x12 b16=x1]
	str x27, [x28, #200]                         // 23180 r
	mvn x27, x9                                  // 23184
	and x27, x27, x12                            // 23188
	eor x27, x1, x27                             // 23192
	//   uint64_t e17 = b17 ^ (~b18 & b19);   [b18=x12 b19=x26 b17=x9]
	str x6, [x28, #208]                          // 23196 e14
	mvn x6, x12                                  // 23200
	and x6, x6, x26                              // 23204
	eor x6, x9, x6                               // 23208
	//   uint64_t e18 = b18 ^ (~b19 & b15);   [b19=x26 b15=x11 b18=x12]
	mvn x9, x26                                  // 23212
	and x9, x9, x11                              // 23216
	eor x9, x12, x9                              // 23220
	//   uint64_t e19 = b19 ^ (~b15 & b16);   [b15=x11 b16=x1 b19=x26]
	mvn x11, x11                                 // 23224
	and x1, x11, x1                              // 23228
	eor x1, x26, x1                              // 23232
	//   uint64_t b20 = rotl64(a2 ^ d2, 62);   [d2=x8]
	ldr x11, [x28, #16]                          // 23236 a2
	eor x8, x11, x8                              // 23240
	ror x8, x8, #2                               // 23244
	//   uint64_t b21 = rotl64(a8 ^ d3, 55);   [d3=x5]
	ldr x11, [x28, #64]                          // 23248 a8
	eor x5, x11, x5                              // 23252
	ror x5, x5, #9                               // 23256
	//   uint64_t b22 = rotl64(a14 ^ d4, 39);   [d4=x3]
	ldr x11, [x28, #192]                         // 23260 a14
	eor x3, x11, x3                              // 23264
	ror x3, x3, #25                              // 23268
	//   uint64_t b23 = rotl64(a15 ^ d0, 41);   [d0=x15]
	ldr x11, [x28, #112]                         // 23272 a15
	eor x11, x11, x15                            // 23276
	ror x11, x11, #23                            // 23280
	//   uint64_t b24 = rotl64(a21 ^ d1, 2);   [d1=x25]
	ldr x12, [x28, #160]                         // 23284 a21
	eor x12, x12, x25                            // 23288
	ror x12, x12, #62                            // 23292
	//   uint64_t e20 = b20 ^ (~b21 & b22);   [b21=x5 b22=x3 b20=x8]
	mvn x25, x5                                  // 23296
	and x25, x25, x3                             // 23300
	eor x25, x8, x25                             // 23304
	//   uint64_t e21 = b21 ^ (~b22 & b23);   [b22=x3 b23=x11 b21=x5]
	mvn x26, x3                                  // 23308
	and x26, x26, x11                            // 23312
	eor x26, x5, x26                             // 23316
	//   uint64_t e22 = b22 ^ (~b23 & b24);   [b23=x11 b24=x12 b22=x3]
	mvn x15, x11                                 // 23320
	and x15, x15, x12                            // 23324
	eor x3, x3, x15                              // 23328
	//   uint64_t e23 = b23 ^ (~b24 & b20);   [b24=x12 b20=x8 b23=x11]
	mvn x15, x12                                 // 23332
	and x15, x15, x8                             // 23336
	eor x11, x11, x15                            // 23340
	//   uint64_t e24 = b24 ^ (~b20 & b21);   [b20=x8 b21=x5 b24=x12]
	mvn x8, x8                                   // 23344
	and x5, x8, x5                               // 23348
	eor x5, x12, x5                              // 23352
	//   uint64_t cx0 = e0 ^ e5 ^ e10 ^ e15 ^ e20;   [e0=x17 e5=x19 e10=x22 e15=x2 e20=x25]
	eor x8, x17, x19                             // 23356
	eor x8, x8, x22                              // 23360
	eor x8, x8, x2                               // 23364
	eor x8, x8, x25                              // 23368
	//   uint64_t cx1 = e1 ^ e6 ^ e11 ^ e16 ^ e21;   [e1=x24 e6=x20 e11=x23 e16=x27 e21=x26]
	eor x12, x24, x20                            // 23372
	eor x12, x12, x23                            // 23376
	eor x12, x12, x27                            // 23380
	eor x12, x12, x26                            // 23384
	//   uint64_t cx2 = e2 ^ e7 ^ e12 ^ e17 ^ e22;   [e2=x14 e7=x4 e12=x13 e17=x6 e22=x3]
	eor x15, x14, x4                             // 23388
	eor x15, x15, x13                            // 23392
	eor x15, x15, x6                             // 23396
	eor x15, x15, x3                             // 23400
	//   uint64_t cx3 = e3 ^ e8 ^ e13 ^ e18 ^ e23;   [e3=x16 e8=x10 e13=x21 e18=x9 e23=x11]
	str x26, [x28, #192]                         // 23404 e21
	eor x26, x16, x10                            // 23408
	eor x26, x26, x21                            // 23412
	eor x26, x26, x9                             // 23416
	eor x26, x26, x11                            // 23420
	//   uint64_t cx4 = e4 ^ e9 ^ e14 ^ e19 ^ e24;   [e4=x0 e9=x7 e19=x1 e24=x5]
	str x2, [x28, #216]                          // 23424 e15
	eor x2, x0, x7                               // 23428
	str x10, [x28, #224]                         // 23432 e8
	ldr x10, [x28, #208]                         // 23436 e14
	eor x2, x2, x10                              // 23440
	eor x2, x2, x1                               // 23444
	eor x2, x2, x5                               // 23448
	//   uint64_t dx0 = cx4 ^ rotl64(cx1, 1);   [cx1=x12 cx4=x2]
	ror x10, x12, #63                            // 23452
	eor x10, x2, x10                             // 23456
	//   uint64_t dx1 = cx0 ^ rotl64(cx2, 1);   [cx2=x15 cx0=x8]
	str x14, [x28, #232]                         // 23460 e2
	ror x14, x15, #63                            // 23464
	eor x14, x8, x14                             // 23468
	//   uint64_t dx2 = cx1 ^ rotl64(cx3, 1);   [cx3=x26 cx1=x12]
	str x11, [x28, #240]                         // 23472 e23
	ror x11, x26, #63                            // 23476
	eor x11, x12, x11                            // 23480
	//   uint64_t dx3 = cx2 ^ rotl64(cx4, 1);   [cx4=x2 cx2=x15]
	ror x12, x2, #63                             // 23484
	eor x12, x15, x12                            // 23488
	//   uint64_t dx4 = cx3 ^ rotl64(cx0, 1);   [cx0=x8 cx3=x26]
	ror x8, x8, #63                              // 23492
	eor x8, x26, x8                              // 23496
	//   uint64_t bx0 = rotl64(e0 ^ dx0, 0);   [e0=x17 dx0=x10]
	eor x17, x17, x10                            // 23500
	//   uint64_t bx1 = rotl64(e6 ^ dx1, 44);   [e6=x20 dx1=x14]
	eor x20, x20, x14                            // 23504
	ror x20, x20, #20                            // 23508
	//   uint64_t bx2 = rotl64(e12 ^ dx2, 43);   [e12=x13 dx2=x11]
	eor x13, x13, x11                            // 23512
	ror x13, x13, #21                            // 23516
	//   uint64_t bx3 = rotl64(e18 ^ dx3, 21);   [e18=x9 dx3=x12]
	eor x9, x9, x12                              // 23520
	ror x9, x9, #43                              // 23524
	//   uint64_t bx4 = rotl64(e24 ^ dx4, 14);   [e24=x5 dx4=x8]
	eor x5, x5, x8                               // 23528
	ror x5, x5, #50                              // 23532
	//   a0 = bx0 ^ (~bx1 & bx2) ^ p_keccak_rc[2 * r + 1];   [bx1=x20 bx2=x13 bx0=x17]
	mvn x26, x20                                 // 23536
	and x26, x26, x13                            // 23540
	eor x26, x17, x26                            // 23544
	mov x2, #2                                   // 23548
	ldr x15, [x28, #200]                         // 23552 r
	mul x2, x2, x15                              // 23556
	adr x15, m_keccak_rc+8                       // 23560
	ldr x2, [x15, x2, lsl #3]                    // 23564 keccak_rc+8
	eor x26, x26, x2                             // 23568
	//   a1 = bx1 ^ (~bx2 & bx3);   [bx2=x13 bx3=x9 bx1=x20]
	mvn x2, x13                                  // 23572
	and x2, x2, x9                               // 23576
	eor x2, x20, x2                              // 23580
	//   a2 = bx2 ^ (~bx3 & bx4);   [bx3=x9 bx4=x5 bx2=x13]
	mvn x15, x9                                  // 23584
	and x15, x15, x5                             // 23588
	eor x13, x13, x15                            // 23592
	//   a3 = bx3 ^ (~bx4 & bx0);   [bx4=x5 bx0=x17 bx3=x9]
	mvn x15, x5                                  // 23596
	and x15, x15, x17                            // 23600
	eor x9, x9, x15                              // 23604
	//   a4 = bx4 ^ (~bx0 & bx1);   [bx0=x17 bx1=x20 bx4=x5]
	mvn x17, x17                                 // 23608
	and x17, x17, x20                            // 23612
	eor x5, x5, x17                              // 23616
	//   uint64_t bx5 = rotl64(e3 ^ dx3, 28);   [e3=x16 dx3=x12]
	eor x16, x16, x12                            // 23620
	ror x16, x16, #36                            // 23624
	//   uint64_t bx6 = rotl64(e9 ^ dx4, 20);   [e9=x7 dx4=x8]
	eor x7, x7, x8                               // 23628
	ror x7, x7, #44                              // 23632
	//   uint64_t bx7 = rotl64(e10 ^ dx0, 3);   [e10=x22 dx0=x10]
	eor x17, x22, x10                            // 23636
	ror x17, x17, #61                            // 23640
	//   uint64_t bx8 = rotl64(e16 ^ dx1, 45);   [e16=x27 dx1=x14]
	eor x20, x27, x14                            // 23644
	ror x20, x20, #19                            // 23648
	//   uint64_t bx9 = rotl64(e22 ^ dx2, 61);   [e22=x3 dx2=x11]
	eor x3, x3, x11                              // 23652
	ror x3, x3, #3                               // 23656
	//   a5 = bx5 ^ (~bx6 & bx7);   [bx6=x7 bx7=x17 bx5=x16]
	mvn x22, x7                                  // 23660
	and x22, x22, x17                            // 23664
	eor x22, x16, x22                            // 23668
	//   a6 = bx6 ^ (~bx7 & bx8);   [bx7=x17 bx8=x20 bx6=x7]
	mvn x15, x17                                 // 23672
	and x15, x15, x20                            // 23676
	eor x15, x7, x15                             // 23680
	//   a7 = bx7 ^ (~bx8 & bx9);   [bx8=x20 bx9=x3 bx7=x17]
	mvn x27, x20                                 // 23684
	and x27, x27, x3                             // 23688
	eor x17, x17, x27                            // 23692
	//   a8 = bx8 ^ (~bx9 & bx5);   [bx9=x3 bx5=x16 bx8=x20]
	mvn x27, x3                                  // 23696
	and x27, x27, x16                            // 23700
	eor x20, x20, x27                            // 23704
	//   a9 = bx9 ^ (~bx5 & bx6);   [bx5=x16 bx6=x7 bx9=x3]
	mvn x16, x16                                 // 23708
	and x7, x16, x7                              // 23712
	eor x3, x3, x7                               // 23716
	//   uint64_t bx10 = rotl64(e1 ^ dx1, 1);   [e1=x24 dx1=x14]
	eor x7, x24, x14                             // 23720
	ror x7, x7, #63                              // 23724
	//   uint64_t bx11 = rotl64(e7 ^ dx2, 6);   [e7=x4 dx2=x11]
	eor x4, x4, x11                              // 23728
	ror x4, x4, #58                              // 23732
	//   uint64_t bx12 = rotl64(e13 ^ dx3, 25);   [e13=x21 dx3=x12]
	eor x16, x21, x12                            // 23736
	ror x16, x16, #39                            // 23740
	//   uint64_t bx13 = rotl64(e19 ^ dx4, 8);   [e19=x1 dx4=x8]
	eor x1, x1, x8                               // 23744
	ror x1, x1, #56                              // 23748
	//   uint64_t bx14 = rotl64(e20 ^ dx0, 18);   [e20=x25 dx0=x10]
	eor x21, x25, x10                            // 23752
	ror x21, x21, #46                            // 23756
	//   a10 = bx10 ^ (~bx11 & bx12);   [bx11=x4 bx12=x16 bx10=x7]
	mvn x24, x4                                  // 23760
	and x24, x24, x16                            // 23764
	eor x24, x7, x24                             // 23768
	//   a11 = bx11 ^ (~bx12 & bx13);   [bx12=x16 bx13=x1 bx11=x4]
	mvn x25, x16                                 // 23772
	and x25, x25, x1                             // 23776
	eor x25, x4, x25                             // 23780
	//   a12 = bx12 ^ (~bx13 & bx14);   [bx13=x1 bx14=x21 bx12=x16]
	mvn x27, x1                                  // 23784
	and x27, x27, x21                            // 23788
	eor x16, x16, x27                            // 23792
	//   a13 = bx13 ^ (~bx14 & bx10);   [bx14=x21 bx10=x7 bx13=x1]
	mvn x27, x21                                 // 23796
	and x27, x27, x7                             // 23800
	eor x1, x1, x27                              // 23804
	//   a14 = bx14 ^ (~bx10 & bx11);   [bx10=x7 bx11=x4 bx14=x21]
	mvn x7, x7                                   // 23808
	and x4, x7, x4                               // 23812
	eor x4, x21, x4                              // 23816
	//   uint64_t bx15 = rotl64(e4 ^ dx4, 27);   [e4=x0 dx4=x8]
	eor x0, x0, x8                               // 23820
	ror x0, x0, #37                              // 23824
	//   uint64_t bx16 = rotl64(e5 ^ dx0, 36);   [e5=x19 dx0=x10]
	eor x7, x19, x10                             // 23828
	ror x7, x7, #28                              // 23832
	//   uint64_t bx17 = rotl64(e11 ^ dx1, 10);   [e11=x23 dx1=x14]
	eor x19, x23, x14                            // 23836
	ror x19, x19, #54                            // 23840
	//   uint64_t bx18 = rotl64(e17 ^ dx2, 15);   [e17=x6 dx2=x11]
	eor x6, x6, x11                              // 23844
	ror x6, x6, #49                              // 23848
	//   uint64_t bx19 = rotl64(e23 ^ dx3, 56);   [dx3=x12]
	ldr x21, [x28, #240]                         // 23852 e23
	eor x21, x21, x12                            // 23856
	ror x21, x21, #8                             // 23860
	//   a15 = bx15 ^ (~bx16 & bx17);   [bx16=x7 bx17=x19 bx15=x0]
	mvn x23, x7                                  // 23864
	and x23, x23, x19                            // 23868
	eor x23, x0, x23                             // 23872
	//   a16 = bx16 ^ (~bx17 & bx18);   [bx17=x19 bx18=x6 bx16=x7]
	mvn x27, x19                                 // 23876
	and x27, x27, x6                             // 23880
	eor x27, x7, x27                             // 23884
	//   a17 = bx17 ^ (~bx18 & bx19);   [bx18=x6 bx19=x21 bx17=x19]
	str x4, [x28, #240]                          // 23888 a14
	mvn x4, x6                                   // 23892
	and x4, x4, x21                              // 23896
	eor x4, x19, x4                              // 23900
	//   a18 = bx18 ^ (~bx19 & bx15);   [bx19=x21 bx15=x0 bx18=x6]
	mvn x19, x21                                 // 23904
	and x19, x19, x0                             // 23908
	eor x6, x6, x19                              // 23912
	//   a19 = bx19 ^ (~bx15 & bx16);   [bx15=x0 bx16=x7 bx19=x21]
	mvn x0, x0                                   // 23916
	and x0, x0, x7                               // 23920
	eor x0, x21, x0                              // 23924
	//   uint64_t bx20 = rotl64(e2 ^ dx2, 62);   [dx2=x11]
	ldr x7, [x28, #232]                          // 23928 e2
	eor x7, x7, x11                              // 23932
	ror x7, x7, #2                               // 23936
	//   uint64_t bx21 = rotl64(e8 ^ dx3, 55);   [dx3=x12]
	ldr x11, [x28, #224]                         // 23940 e8
	eor x11, x11, x12                            // 23944
	ror x11, x11, #9                             // 23948
	//   uint64_t bx22 = rotl64(e14 ^ dx4, 39);   [dx4=x8]
	ldr x12, [x28, #208]                         // 23952 e14
	eor x8, x12, x8                              // 23956
	ror x8, x8, #25                              // 23960
	//   uint64_t bx23 = rotl64(e15 ^ dx0, 41);   [dx0=x10]
	ldr x12, [x28, #216]                         // 23964 e15
	eor x10, x12, x10                            // 23968
	ror x10, x10, #23                            // 23972
	//   uint64_t bx24 = rotl64(e21 ^ dx1, 2);   [dx1=x14]
	ldr x12, [x28, #192]                         // 23976 e21
	eor x12, x12, x14                            // 23980
	ror x12, x12, #62                            // 23984
	//   a20 = bx20 ^ (~bx21 & bx22);   [bx21=x11 bx22=x8 bx20=x7]
	mvn x14, x11                                 // 23988
	and x14, x14, x8                             // 23992
	eor x14, x7, x14                             // 23996
	//   a21 = bx21 ^ (~bx22 & bx23);   [bx22=x8 bx23=x10 bx21=x11]
	mvn x19, x8                                  // 24000
	and x19, x19, x10                            // 24004
	eor x19, x11, x19                            // 24008
	//   a22 = bx22 ^ (~bx23 & bx24);   [bx23=x10 bx24=x12 bx22=x8]
	mvn x21, x10                                 // 24012
	and x21, x21, x12                            // 24016
	eor x8, x8, x21                              // 24020
	//   a23 = bx23 ^ (~bx24 & bx20);   [bx24=x12 bx20=x7 bx23=x10]
	mvn x21, x12                                 // 24024
	and x21, x21, x7                             // 24028
	eor x10, x10, x21                            // 24032
	//   a24 = bx24 ^ (~bx20 & bx21);   [bx20=x7 bx21=x11 bx24=x12]
	mvn x7, x7                                   // 24036
	and x7, x7, x11                              // 24040
	eor x7, x12, x7                              // 24044
	// }
	ldr x11, [x28, #200]                         // 24048 r
	add x11, x11, #1                             // 24052
	str x26, [x28]                               // 24056 a0
	str x13, [x28, #16]                          // 24060 a2
	str x9, [x28, #24]                           // 24064 a3
	str x5, [x28, #32]                           // 24068 a4
	str x22, [x28, #40]                          // 24072 a5
	str x15, [x28, #48]                          // 24076 a6
	str x17, [x28, #56]                          // 24080 a7
	str x20, [x28, #64]                          // 24084 a8
	str x3, [x28, #72]                           // 24088 a9
	str x24, [x28, #80]                          // 24092 a10
	str x25, [x28, #88]                          // 24096 a11
	str x16, [x28, #96]                          // 24100 a12
	str x1, [x28, #104]                          // 24104 a13
	str x23, [x28, #112]                         // 24108 a15
	str x27, [x28, #120]                         // 24112 a16
	str x4, [x28, #128]                          // 24116 a17
	str x6, [x28, #136]                          // 24120 a18
	str x0, [x28, #144]                          // 24124 a19
	str x14, [x28, #152]                         // 24128 a20
	str x19, [x28, #160]                         // 24132 a21
	str x8, [x28, #168]                          // 24136 a22
	str x10, [x28, #176]                         // 24140 a23
	str x7, [x28, #184]                          // 24144 a24
	ldr x15, [x28, #240]                         // 24148 a14
	mov x27, x11                                 // 24152
	cmp x11, #12                                 // 24156
	b.lo .L22588                                 // 24160
	// a[0] = a0;   [a0=x26]
	ldr x11, [x28, #8]                           // 24164 a
	str x26, [x11]                               // 24168 a
	// a[1] = a1;   [a=x11 a1=x2]
	str x2, [x11, #8]                            // 24172 a+8
	// a[2] = a2;   [a=x11 a2=x13]
	str x13, [x11, #16]                          // 24176 a+16
	// a[3] = a3;   [a=x11 a3=x9]
	str x9, [x11, #24]                           // 24180 a+24
	// a[4] = a4;   [a=x11 a4=x5]
	str x5, [x11, #32]                           // 24184 a+32
	// a[5] = a5;   [a=x11 a5=x22]
	str x22, [x11, #40]                          // 24188 a+40
	// a[6] = a6;   [a=x11]
	ldr x2, [x28, #48]                           // 24192 a6
	str x2, [x11, #48]                           // 24196 a+48
	// a[7] = a7;   [a=x11 a7=x17]
	str x17, [x11, #56]                          // 24200 a+56
	// a[8] = a8;   [a=x11 a8=x20]
	str x20, [x11, #64]                          // 24204 a+64
	// a[9] = a9;   [a=x11 a9=x3]
	str x3, [x11, #72]                           // 24208 a+72
	// a[10] = a10;   [a=x11 a10=x24]
	str x24, [x11, #80]                          // 24212 a+80
	// a[11] = a11;   [a=x11 a11=x25]
	str x25, [x11, #88]                          // 24216 a+88
	// a[12] = a12;   [a=x11 a12=x16]
	str x16, [x11, #96]                          // 24220 a+96
	// a[13] = a13;   [a=x11 a13=x1]
	str x1, [x11, #104]                          // 24224 a+104
	// a[14] = a14;   [a=x11 a14=x15]
	str x15, [x11, #112]                         // 24228 a+112
	// a[15] = a15;   [a=x11 a15=x23]
	str x23, [x11, #120]                         // 24232 a+120
	// a[16] = a16;   [a=x11]
	ldr x1, [x28, #120]                          // 24236 a16
	str x1, [x11, #128]                          // 24240 a+128
	// a[17] = a17;   [a=x11 a17=x4]
	str x4, [x11, #136]                          // 24244 a+136
	// a[18] = a18;   [a=x11 a18=x6]
	str x6, [x11, #144]                          // 24248 a+144
	// a[19] = a19;   [a=x11 a19=x0]
	str x0, [x11, #152]                          // 24252 a+152
	// a[20] = a20;   [a=x11 a20=x14]
	str x14, [x11, #160]                         // 24256 a+160
	// a[21] = a21;   [a=x11 a21=x19]
	str x19, [x11, #168]                         // 24260 a+168
	// a[22] = a22;   [a=x11 a22=x8]
	str x8, [x11, #176]                          // 24264 a+176
	// a[23] = a23;   [a=x11 a23=x10]
	str x10, [x11, #184]                         // 24268 a+184
	// a[24] = a24;   [a=x11 a24=x7]
	str x7, [x11, #192]                          // 24272 a+192
	mov x0, #0                                   // 24276
	ldr x30, [sp], #16                           // 24280
	ret                                          // 24284
	.fill 16, 1, 0

	.globl mldsa_keygen
mldsa_keygen:
	bti c                                        // 24304
	str x28, [sp, #-16]!                         // 24308
	str x19, [sp, #-16]!                         // 24312
	str x20, [sp, #-16]!                         // 24316
	str x21, [sp, #-16]!                         // 24320
	str x22, [sp, #-16]!                         // 24324
	str x23, [sp, #-16]!                         // 24328
	str x24, [sp, #-16]!                         // 24332
	str x25, [sp, #-16]!                         // 24336
	str x26, [sp, #-16]!                         // 24340
	str x27, [sp, #-16]!                         // 24344
	str x30, [sp, #-16]!                         // 24348
	str x1, [sp, #-16]!                          // 24352
	mov x28, x1                                  // 24356
	str x0, [x28]                                // 24360
	str x2, [x28, #8]                            // 24364
	str x3, [x28, #16]                           // 24368
	str x4, [x28, #24]                           // 24372
	str x5, [x28, #32]                           // 24376
	str x6, [x28, #40]                           // 24380
	str x7, [x28, #48]                           // 24384
	ldr x0, [sp, #192]                           // 24388
	str x0, [x28, #56]                           // 24392
	bl m_keygen                                  // 24396
	ldr x6, [sp], #16                            // 24400
	add x7, x6, #16, lsl #12                     // 24404
	add x7, x7, #2368                            // 24408
	eor v0.16b, v0.16b, v0.16b                   // 24412
	cmp x6, x7                                   // 24416
	b.hs .L24440                                 // 24420
.L24424:
	str q0, [x6]                                 // 24424
	add x6, x6, #16                              // 24428
	cmp x6, x7                                   // 24432
	b.lo .L24424                                 // 24436
.L24440:
	ldr x30, [sp], #16                           // 24440
	ldr x27, [sp], #16                           // 24444
	ldr x26, [sp], #16                           // 24448
	ldr x25, [sp], #16                           // 24452
	ldr x24, [sp], #16                           // 24456
	ldr x23, [sp], #16                           // 24460
	ldr x22, [sp], #16                           // 24464
	ldr x21, [sp], #16                           // 24468
	ldr x20, [sp], #16                           // 24472
	ldr x19, [sp], #16                           // 24476
	ldr x28, [sp], #16                           // 24480
	mov x0, #0                                   // 24484
	mov x1, #0                                   // 24488
	mov x2, #0                                   // 24492
	mov x3, #0                                   // 24496
	mov x4, #0                                   // 24500
	mov x5, #0                                   // 24504
	mov x6, #0                                   // 24508
	mov x7, #0                                   // 24512
	mov x8, #0                                   // 24516
	mov x9, #0                                   // 24520
	mov x10, #0                                  // 24524
	mov x11, #0                                  // 24528
	mov x12, #0                                  // 24532
	mov x13, #0                                  // 24536
	mov x14, #0                                  // 24540
	mov x15, #0                                  // 24544
	mov x16, #0                                  // 24548
	mov x17, #0                                  // 24552
	eor v0.16b, v0.16b, v0.16b                   // 24556
	eor v1.16b, v1.16b, v1.16b                   // 24560
	eor v2.16b, v2.16b, v2.16b                   // 24564
	eor v3.16b, v3.16b, v3.16b                   // 24568
	eor v4.16b, v4.16b, v4.16b                   // 24572
	eor v5.16b, v5.16b, v5.16b                   // 24576
	eor v6.16b, v6.16b, v6.16b                   // 24580
	eor v7.16b, v7.16b, v7.16b                   // 24584
	eor v16.16b, v16.16b, v16.16b                // 24588
	eor v17.16b, v17.16b, v17.16b                // 24592
	eor v18.16b, v18.16b, v18.16b                // 24596
	eor v19.16b, v19.16b, v19.16b                // 24600
	eor v20.16b, v20.16b, v20.16b                // 24604
	eor v21.16b, v21.16b, v21.16b                // 24608
	eor v22.16b, v22.16b, v22.16b                // 24612
	eor v23.16b, v23.16b, v23.16b                // 24616
	eor v24.16b, v24.16b, v24.16b                // 24620
	eor v25.16b, v25.16b, v25.16b                // 24624
	eor v26.16b, v26.16b, v26.16b                // 24628
	eor v27.16b, v27.16b, v27.16b                // 24632
	eor v28.16b, v28.16b, v28.16b                // 24636
	eor v29.16b, v29.16b, v29.16b                // 24640
	eor v30.16b, v30.16b, v30.16b                // 24644
	eor v31.16b, v31.16b, v31.16b                // 24648
	mov w7, #1060                                // 24652
.L24656:
	str q0, [sp, #-16]!                          // 24656
	sub x7, x7, #1                               // 24660
	cmp x7, #0                                   // 24664
	b.ne .L24656                                 // 24668
	add sp, sp, #4, lsl #12                      // 24672
	add sp, sp, #576                             // 24676
	cmp x0, #0                                   // 24680
	ret                                          // 24684
	.fill 16, 1, 0

	.globl mldsa_sign
mldsa_sign:
	bti c                                        // 24704
	str x28, [sp, #-16]!                         // 24708
	str x19, [sp, #-16]!                         // 24712
	str x20, [sp, #-16]!                         // 24716
	str x21, [sp, #-16]!                         // 24720
	str x22, [sp, #-16]!                         // 24724
	str x23, [sp, #-16]!                         // 24728
	str x24, [sp, #-16]!                         // 24732
	str x25, [sp, #-16]!                         // 24736
	str x26, [sp, #-16]!                         // 24740
	str x27, [sp, #-16]!                         // 24744
	str x30, [sp, #-16]!                         // 24748
	str x1, [sp, #-16]!                          // 24752
	mov x28, x1                                  // 24756
	str x0, [x28]                                // 24760
	str x2, [x28, #8]                            // 24764
	str x3, [x28, #16]                           // 24768
	str x4, [x28, #24]                           // 24772
	str x5, [x28, #32]                           // 24776
	str x6, [x28, #40]                           // 24780
	str x7, [x28, #48]                           // 24784
	ldr x0, [sp, #192]                           // 24788
	str x0, [x28, #56]                           // 24792
	bl m_sign                                    // 24796
	ldr x6, [sp], #16                            // 24800
	add x7, x6, #19, lsl #12                     // 24804
	add x7, x7, #1584                            // 24808
	eor v0.16b, v0.16b, v0.16b                   // 24812
	cmp x6, x7                                   // 24816
	b.hs .L24840                                 // 24820
.L24824:
	str q0, [x6]                                 // 24824
	add x6, x6, #16                              // 24828
	cmp x6, x7                                   // 24832
	b.lo .L24824                                 // 24836
.L24840:
	ldr x30, [sp], #16                           // 24840
	ldr x27, [sp], #16                           // 24844
	ldr x26, [sp], #16                           // 24848
	ldr x25, [sp], #16                           // 24852
	ldr x24, [sp], #16                           // 24856
	ldr x23, [sp], #16                           // 24860
	ldr x22, [sp], #16                           // 24864
	ldr x21, [sp], #16                           // 24868
	ldr x20, [sp], #16                           // 24872
	ldr x19, [sp], #16                           // 24876
	ldr x28, [sp], #16                           // 24880
	mov x0, #0                                   // 24884
	mov x1, #0                                   // 24888
	mov x2, #0                                   // 24892
	mov x3, #0                                   // 24896
	mov x4, #0                                   // 24900
	mov x5, #0                                   // 24904
	mov x6, #0                                   // 24908
	mov x7, #0                                   // 24912
	mov x8, #0                                   // 24916
	mov x9, #0                                   // 24920
	mov x10, #0                                  // 24924
	mov x11, #0                                  // 24928
	mov x12, #0                                  // 24932
	mov x13, #0                                  // 24936
	mov x14, #0                                  // 24940
	mov x15, #0                                  // 24944
	mov x16, #0                                  // 24948
	mov x17, #0                                  // 24952
	eor v0.16b, v0.16b, v0.16b                   // 24956
	eor v1.16b, v1.16b, v1.16b                   // 24960
	eor v2.16b, v2.16b, v2.16b                   // 24964
	eor v3.16b, v3.16b, v3.16b                   // 24968
	eor v4.16b, v4.16b, v4.16b                   // 24972
	eor v5.16b, v5.16b, v5.16b                   // 24976
	eor v6.16b, v6.16b, v6.16b                   // 24980
	eor v7.16b, v7.16b, v7.16b                   // 24984
	eor v16.16b, v16.16b, v16.16b                // 24988
	eor v17.16b, v17.16b, v17.16b                // 24992
	eor v18.16b, v18.16b, v18.16b                // 24996
	eor v19.16b, v19.16b, v19.16b                // 25000
	eor v20.16b, v20.16b, v20.16b                // 25004
	eor v21.16b, v21.16b, v21.16b                // 25008
	eor v22.16b, v22.16b, v22.16b                // 25012
	eor v23.16b, v23.16b, v23.16b                // 25016
	eor v24.16b, v24.16b, v24.16b                // 25020
	eor v25.16b, v25.16b, v25.16b                // 25024
	eor v26.16b, v26.16b, v26.16b                // 25028
	eor v27.16b, v27.16b, v27.16b                // 25032
	eor v28.16b, v28.16b, v28.16b                // 25036
	eor v29.16b, v29.16b, v29.16b                // 25040
	eor v30.16b, v30.16b, v30.16b                // 25044
	eor v31.16b, v31.16b, v31.16b                // 25048
	mov w7, #1060                                // 25052
.L25056:
	str q0, [sp, #-16]!                          // 25056
	sub x7, x7, #1                               // 25060
	cmp x7, #0                                   // 25064
	b.ne .L25056                                 // 25068
	add sp, sp, #4, lsl #12                      // 25072
	add sp, sp, #576                             // 25076
	cmp x0, #0                                   // 25080
	ret                                          // 25084
	.fill 16, 1, 0

	.globl mldsa_sign_mu
mldsa_sign_mu:
	bti c                                        // 25104
	str x28, [sp, #-16]!                         // 25108
	str x19, [sp, #-16]!                         // 25112
	str x20, [sp, #-16]!                         // 25116
	str x21, [sp, #-16]!                         // 25120
	str x22, [sp, #-16]!                         // 25124
	str x23, [sp, #-16]!                         // 25128
	str x24, [sp, #-16]!                         // 25132
	str x25, [sp, #-16]!                         // 25136
	str x26, [sp, #-16]!                         // 25140
	str x27, [sp, #-16]!                         // 25144
	str x30, [sp, #-16]!                         // 25148
	str x1, [sp, #-16]!                          // 25152
	mov x28, x1                                  // 25156
	str x0, [x28]                                // 25160
	str x2, [x28, #8]                            // 25164
	str x3, [x28, #16]                           // 25168
	str x4, [x28, #24]                           // 25172
	str x5, [x28, #32]                           // 25176
	str x6, [x28, #40]                           // 25180
	str x7, [x28, #48]                           // 25184
	ldr x0, [sp, #192]                           // 25188
	str x0, [x28, #56]                           // 25192
	bl m_sign_mu                                 // 25196
	ldr x6, [sp], #16                            // 25200
	add x7, x6, #19, lsl #12                     // 25204
	add x7, x7, #1584                            // 25208
	eor v0.16b, v0.16b, v0.16b                   // 25212
	cmp x6, x7                                   // 25216
	b.hs .L25240                                 // 25220
.L25224:
	str q0, [x6]                                 // 25224
	add x6, x6, #16                              // 25228
	cmp x6, x7                                   // 25232
	b.lo .L25224                                 // 25236
.L25240:
	ldr x30, [sp], #16                           // 25240
	ldr x27, [sp], #16                           // 25244
	ldr x26, [sp], #16                           // 25248
	ldr x25, [sp], #16                           // 25252
	ldr x24, [sp], #16                           // 25256
	ldr x23, [sp], #16                           // 25260
	ldr x22, [sp], #16                           // 25264
	ldr x21, [sp], #16                           // 25268
	ldr x20, [sp], #16                           // 25272
	ldr x19, [sp], #16                           // 25276
	ldr x28, [sp], #16                           // 25280
	mov x0, #0                                   // 25284
	mov x1, #0                                   // 25288
	mov x2, #0                                   // 25292
	mov x3, #0                                   // 25296
	mov x4, #0                                   // 25300
	mov x5, #0                                   // 25304
	mov x6, #0                                   // 25308
	mov x7, #0                                   // 25312
	mov x8, #0                                   // 25316
	mov x9, #0                                   // 25320
	mov x10, #0                                  // 25324
	mov x11, #0                                  // 25328
	mov x12, #0                                  // 25332
	mov x13, #0                                  // 25336
	mov x14, #0                                  // 25340
	mov x15, #0                                  // 25344
	mov x16, #0                                  // 25348
	mov x17, #0                                  // 25352
	eor v0.16b, v0.16b, v0.16b                   // 25356
	eor v1.16b, v1.16b, v1.16b                   // 25360
	eor v2.16b, v2.16b, v2.16b                   // 25364
	eor v3.16b, v3.16b, v3.16b                   // 25368
	eor v4.16b, v4.16b, v4.16b                   // 25372
	eor v5.16b, v5.16b, v5.16b                   // 25376
	eor v6.16b, v6.16b, v6.16b                   // 25380
	eor v7.16b, v7.16b, v7.16b                   // 25384
	eor v16.16b, v16.16b, v16.16b                // 25388
	eor v17.16b, v17.16b, v17.16b                // 25392
	eor v18.16b, v18.16b, v18.16b                // 25396
	eor v19.16b, v19.16b, v19.16b                // 25400
	eor v20.16b, v20.16b, v20.16b                // 25404
	eor v21.16b, v21.16b, v21.16b                // 25408
	eor v22.16b, v22.16b, v22.16b                // 25412
	eor v23.16b, v23.16b, v23.16b                // 25416
	eor v24.16b, v24.16b, v24.16b                // 25420
	eor v25.16b, v25.16b, v25.16b                // 25424
	eor v26.16b, v26.16b, v26.16b                // 25428
	eor v27.16b, v27.16b, v27.16b                // 25432
	eor v28.16b, v28.16b, v28.16b                // 25436
	eor v29.16b, v29.16b, v29.16b                // 25440
	eor v30.16b, v30.16b, v30.16b                // 25444
	eor v31.16b, v31.16b, v31.16b                // 25448
	mov w7, #1060                                // 25452
.L25456:
	str q0, [sp, #-16]!                          // 25456
	sub x7, x7, #1                               // 25460
	cmp x7, #0                                   // 25464
	b.ne .L25456                                 // 25468
	add sp, sp, #4, lsl #12                      // 25472
	add sp, sp, #576                             // 25476
	cmp x0, #0                                   // 25480
	ret                                          // 25484
	.fill 16, 1, 0

	.globl mldsa_quick
mldsa_quick:
	bti c                                        // 25504
	str x28, [sp, #-16]!                         // 25508
	str x19, [sp, #-16]!                         // 25512
	str x20, [sp, #-16]!                         // 25516
	str x21, [sp, #-16]!                         // 25520
	str x22, [sp, #-16]!                         // 25524
	str x23, [sp, #-16]!                         // 25528
	str x24, [sp, #-16]!                         // 25532
	str x25, [sp, #-16]!                         // 25536
	str x26, [sp, #-16]!                         // 25540
	str x27, [sp, #-16]!                         // 25544
	str x30, [sp, #-16]!                         // 25548
	str x1, [sp, #-16]!                          // 25552
	mov x28, x1                                  // 25556
	str x0, [x28]                                // 25560
	str x2, [x28, #8]                            // 25564
	str x3, [x28, #16]                           // 25568
	str x4, [x28, #24]                           // 25572
	str x5, [x28, #32]                           // 25576
	str x6, [x28, #40]                           // 25580
	str x7, [x28, #48]                           // 25584
	ldr x0, [sp, #192]                           // 25588
	str x0, [x28, #56]                           // 25592
	bl m_quick                                   // 25596
	ldr x6, [sp], #16                            // 25600
	add x7, x6, #19, lsl #12                     // 25604
	add x7, x7, #1584                            // 25608
	eor v0.16b, v0.16b, v0.16b                   // 25612
	cmp x6, x7                                   // 25616
	b.hs .L25640                                 // 25620
.L25624:
	str q0, [x6]                                 // 25624
	add x6, x6, #16                              // 25628
	cmp x6, x7                                   // 25632
	b.lo .L25624                                 // 25636
.L25640:
	ldr x30, [sp], #16                           // 25640
	ldr x27, [sp], #16                           // 25644
	ldr x26, [sp], #16                           // 25648
	ldr x25, [sp], #16                           // 25652
	ldr x24, [sp], #16                           // 25656
	ldr x23, [sp], #16                           // 25660
	ldr x22, [sp], #16                           // 25664
	ldr x21, [sp], #16                           // 25668
	ldr x20, [sp], #16                           // 25672
	ldr x19, [sp], #16                           // 25676
	ldr x28, [sp], #16                           // 25680
	mov x0, #0                                   // 25684
	mov x1, #0                                   // 25688
	mov x2, #0                                   // 25692
	mov x3, #0                                   // 25696
	mov x4, #0                                   // 25700
	mov x5, #0                                   // 25704
	mov x6, #0                                   // 25708
	mov x7, #0                                   // 25712
	mov x8, #0                                   // 25716
	mov x9, #0                                   // 25720
	mov x10, #0                                  // 25724
	mov x11, #0                                  // 25728
	mov x12, #0                                  // 25732
	mov x13, #0                                  // 25736
	mov x14, #0                                  // 25740
	mov x15, #0                                  // 25744
	mov x16, #0                                  // 25748
	mov x17, #0                                  // 25752
	eor v0.16b, v0.16b, v0.16b                   // 25756
	eor v1.16b, v1.16b, v1.16b                   // 25760
	eor v2.16b, v2.16b, v2.16b                   // 25764
	eor v3.16b, v3.16b, v3.16b                   // 25768
	eor v4.16b, v4.16b, v4.16b                   // 25772
	eor v5.16b, v5.16b, v5.16b                   // 25776
	eor v6.16b, v6.16b, v6.16b                   // 25780
	eor v7.16b, v7.16b, v7.16b                   // 25784
	eor v16.16b, v16.16b, v16.16b                // 25788
	eor v17.16b, v17.16b, v17.16b                // 25792
	eor v18.16b, v18.16b, v18.16b                // 25796
	eor v19.16b, v19.16b, v19.16b                // 25800
	eor v20.16b, v20.16b, v20.16b                // 25804
	eor v21.16b, v21.16b, v21.16b                // 25808
	eor v22.16b, v22.16b, v22.16b                // 25812
	eor v23.16b, v23.16b, v23.16b                // 25816
	eor v24.16b, v24.16b, v24.16b                // 25820
	eor v25.16b, v25.16b, v25.16b                // 25824
	eor v26.16b, v26.16b, v26.16b                // 25828
	eor v27.16b, v27.16b, v27.16b                // 25832
	eor v28.16b, v28.16b, v28.16b                // 25836
	eor v29.16b, v29.16b, v29.16b                // 25840
	eor v30.16b, v30.16b, v30.16b                // 25844
	eor v31.16b, v31.16b, v31.16b                // 25848
	mov w7, #1060                                // 25852
.L25856:
	str q0, [sp, #-16]!                          // 25856
	sub x7, x7, #1                               // 25860
	cmp x7, #0                                   // 25864
	b.ne .L25856                                 // 25868
	add sp, sp, #4, lsl #12                      // 25872
	add sp, sp, #576                             // 25876
	cmp x0, #0                                   // 25880
	ret                                          // 25884
	.fill 16, 1, 0

	.globl mldsa_quick_mu
mldsa_quick_mu:
	bti c                                        // 25904
	str x28, [sp, #-16]!                         // 25908
	str x19, [sp, #-16]!                         // 25912
	str x20, [sp, #-16]!                         // 25916
	str x21, [sp, #-16]!                         // 25920
	str x22, [sp, #-16]!                         // 25924
	str x23, [sp, #-16]!                         // 25928
	str x24, [sp, #-16]!                         // 25932
	str x25, [sp, #-16]!                         // 25936
	str x26, [sp, #-16]!                         // 25940
	str x27, [sp, #-16]!                         // 25944
	str x30, [sp, #-16]!                         // 25948
	str x1, [sp, #-16]!                          // 25952
	mov x28, x1                                  // 25956
	str x0, [x28]                                // 25960
	str x2, [x28, #8]                            // 25964
	str x3, [x28, #16]                           // 25968
	str x4, [x28, #24]                           // 25972
	str x5, [x28, #32]                           // 25976
	str x6, [x28, #40]                           // 25980
	str x7, [x28, #48]                           // 25984
	ldr x0, [sp, #192]                           // 25988
	str x0, [x28, #56]                           // 25992
	bl m_quick_mu                                // 25996
	ldr x6, [sp], #16                            // 26000
	add x7, x6, #19, lsl #12                     // 26004
	add x7, x7, #1584                            // 26008
	eor v0.16b, v0.16b, v0.16b                   // 26012
	cmp x6, x7                                   // 26016
	b.hs .L26040                                 // 26020
.L26024:
	str q0, [x6]                                 // 26024
	add x6, x6, #16                              // 26028
	cmp x6, x7                                   // 26032
	b.lo .L26024                                 // 26036
.L26040:
	ldr x30, [sp], #16                           // 26040
	ldr x27, [sp], #16                           // 26044
	ldr x26, [sp], #16                           // 26048
	ldr x25, [sp], #16                           // 26052
	ldr x24, [sp], #16                           // 26056
	ldr x23, [sp], #16                           // 26060
	ldr x22, [sp], #16                           // 26064
	ldr x21, [sp], #16                           // 26068
	ldr x20, [sp], #16                           // 26072
	ldr x19, [sp], #16                           // 26076
	ldr x28, [sp], #16                           // 26080
	mov x0, #0                                   // 26084
	mov x1, #0                                   // 26088
	mov x2, #0                                   // 26092
	mov x3, #0                                   // 26096
	mov x4, #0                                   // 26100
	mov x5, #0                                   // 26104
	mov x6, #0                                   // 26108
	mov x7, #0                                   // 26112
	mov x8, #0                                   // 26116
	mov x9, #0                                   // 26120
	mov x10, #0                                  // 26124
	mov x11, #0                                  // 26128
	mov x12, #0                                  // 26132
	mov x13, #0                                  // 26136
	mov x14, #0                                  // 26140
	mov x15, #0                                  // 26144
	mov x16, #0                                  // 26148
	mov x17, #0                                  // 26152
	eor v0.16b, v0.16b, v0.16b                   // 26156
	eor v1.16b, v1.16b, v1.16b                   // 26160
	eor v2.16b, v2.16b, v2.16b                   // 26164
	eor v3.16b, v3.16b, v3.16b                   // 26168
	eor v4.16b, v4.16b, v4.16b                   // 26172
	eor v5.16b, v5.16b, v5.16b                   // 26176
	eor v6.16b, v6.16b, v6.16b                   // 26180
	eor v7.16b, v7.16b, v7.16b                   // 26184
	eor v16.16b, v16.16b, v16.16b                // 26188
	eor v17.16b, v17.16b, v17.16b                // 26192
	eor v18.16b, v18.16b, v18.16b                // 26196
	eor v19.16b, v19.16b, v19.16b                // 26200
	eor v20.16b, v20.16b, v20.16b                // 26204
	eor v21.16b, v21.16b, v21.16b                // 26208
	eor v22.16b, v22.16b, v22.16b                // 26212
	eor v23.16b, v23.16b, v23.16b                // 26216
	eor v24.16b, v24.16b, v24.16b                // 26220
	eor v25.16b, v25.16b, v25.16b                // 26224
	eor v26.16b, v26.16b, v26.16b                // 26228
	eor v27.16b, v27.16b, v27.16b                // 26232
	eor v28.16b, v28.16b, v28.16b                // 26236
	eor v29.16b, v29.16b, v29.16b                // 26240
	eor v30.16b, v30.16b, v30.16b                // 26244
	eor v31.16b, v31.16b, v31.16b                // 26248
	mov w7, #1060                                // 26252
.L26256:
	str q0, [sp, #-16]!                          // 26256
	sub x7, x7, #1                               // 26260
	cmp x7, #0                                   // 26264
	b.ne .L26256                                 // 26268
	add sp, sp, #4, lsl #12                      // 26272
	add sp, sp, #576                             // 26276
	cmp x0, #0                                   // 26280
	ret                                          // 26284
	.fill 16, 1, 0

	.globl mldsa_verify
mldsa_verify:
	bti c                                        // 26304
	str x28, [sp, #-16]!                         // 26308
	str x19, [sp, #-16]!                         // 26312
	str x20, [sp, #-16]!                         // 26316
	str x21, [sp, #-16]!                         // 26320
	str x22, [sp, #-16]!                         // 26324
	str x23, [sp, #-16]!                         // 26328
	str x24, [sp, #-16]!                         // 26332
	str x25, [sp, #-16]!                         // 26336
	str x26, [sp, #-16]!                         // 26340
	str x27, [sp, #-16]!                         // 26344
	str x30, [sp, #-16]!                         // 26348
	str x1, [sp, #-16]!                          // 26352
	mov x28, x1                                  // 26356
	str x0, [x28]                                // 26360
	str x2, [x28, #8]                            // 26364
	str x3, [x28, #16]                           // 26368
	str x4, [x28, #24]                           // 26372
	str x5, [x28, #32]                           // 26376
	str x6, [x28, #40]                           // 26380
	str x7, [x28, #48]                           // 26384
	ldr x0, [sp, #192]                           // 26388
	str x0, [x28, #56]                           // 26392
	ldr x0, [sp, #200]                           // 26396
	str x0, [x28, #64]                           // 26400
	bl m_verify                                  // 26404
	ldr x6, [sp], #16                            // 26408
	add x7, x6, #15, lsl #12                     // 26412
	add x7, x7, #2032                            // 26416
	eor v0.16b, v0.16b, v0.16b                   // 26420
	cmp x6, x7                                   // 26424
	b.hs .L26448                                 // 26428
.L26432:
	str q0, [x6]                                 // 26432
	add x6, x6, #16                              // 26436
	cmp x6, x7                                   // 26440
	b.lo .L26432                                 // 26444
.L26448:
	ldr x30, [sp], #16                           // 26448
	ldr x27, [sp], #16                           // 26452
	ldr x26, [sp], #16                           // 26456
	ldr x25, [sp], #16                           // 26460
	ldr x24, [sp], #16                           // 26464
	ldr x23, [sp], #16                           // 26468
	ldr x22, [sp], #16                           // 26472
	ldr x21, [sp], #16                           // 26476
	ldr x20, [sp], #16                           // 26480
	ldr x19, [sp], #16                           // 26484
	ldr x28, [sp], #16                           // 26488
	mov x0, #0                                   // 26492
	mov x1, #0                                   // 26496
	mov x2, #0                                   // 26500
	mov x3, #0                                   // 26504
	mov x4, #0                                   // 26508
	mov x5, #0                                   // 26512
	mov x6, #0                                   // 26516
	mov x7, #0                                   // 26520
	mov x8, #0                                   // 26524
	mov x9, #0                                   // 26528
	mov x10, #0                                  // 26532
	mov x11, #0                                  // 26536
	mov x12, #0                                  // 26540
	mov x13, #0                                  // 26544
	mov x14, #0                                  // 26548
	mov x15, #0                                  // 26552
	mov x16, #0                                  // 26556
	mov x17, #0                                  // 26560
	eor v0.16b, v0.16b, v0.16b                   // 26564
	eor v1.16b, v1.16b, v1.16b                   // 26568
	eor v2.16b, v2.16b, v2.16b                   // 26572
	eor v3.16b, v3.16b, v3.16b                   // 26576
	eor v4.16b, v4.16b, v4.16b                   // 26580
	eor v5.16b, v5.16b, v5.16b                   // 26584
	eor v6.16b, v6.16b, v6.16b                   // 26588
	eor v7.16b, v7.16b, v7.16b                   // 26592
	eor v16.16b, v16.16b, v16.16b                // 26596
	eor v17.16b, v17.16b, v17.16b                // 26600
	eor v18.16b, v18.16b, v18.16b                // 26604
	eor v19.16b, v19.16b, v19.16b                // 26608
	eor v20.16b, v20.16b, v20.16b                // 26612
	eor v21.16b, v21.16b, v21.16b                // 26616
	eor v22.16b, v22.16b, v22.16b                // 26620
	eor v23.16b, v23.16b, v23.16b                // 26624
	eor v24.16b, v24.16b, v24.16b                // 26628
	eor v25.16b, v25.16b, v25.16b                // 26632
	eor v26.16b, v26.16b, v26.16b                // 26636
	eor v27.16b, v27.16b, v27.16b                // 26640
	eor v28.16b, v28.16b, v28.16b                // 26644
	eor v29.16b, v29.16b, v29.16b                // 26648
	eor v30.16b, v30.16b, v30.16b                // 26652
	eor v31.16b, v31.16b, v31.16b                // 26656
	mov w7, #1060                                // 26660
.L26664:
	str q0, [sp, #-16]!                          // 26664
	sub x7, x7, #1                               // 26668
	cmp x7, #0                                   // 26672
	b.ne .L26664                                 // 26676
	add sp, sp, #4, lsl #12                      // 26680
	add sp, sp, #576                             // 26684
	cmp x0, #0                                   // 26688
	ret                                          // 26692
	.fill 8, 1, 0
