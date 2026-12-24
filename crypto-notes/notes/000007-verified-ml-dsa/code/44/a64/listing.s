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
// frame of 38128 bytes at x28: arguments and saved values from 0, ix from 64, x from 80, b from 208, pk from 1488, sk from 2800, A from 5360, s from 21744, t from 29936, u from 34032
m_keygen:
	str x30, [sp, #-16]!                         // 1696
	eor v0.16b, v0.16b, v0.16b                   // 1700
	add x0, x28, #64                             // 1704 &ix
	add x1, x28, #9, lsl #12                     // 1708
	add x1, x1, #1264                            // 1712 &next frame
.L1716:
	str q0, [x0]                                 // 1716 zeros
	add x0, x0, #16                              // 1720
	cmp x0, x1                                   // 1724
	b.lo .L1716                                  // 1728
	// ix[0] = 4;
	mov x0, #4                                   // 1732
	strb w0, [x28, #64]                          // 1736 ix
	// ix[1] = 4;
	strb w0, [x28, #65]                          // 1740 ix+1
	// p_shake256_2(coins, 32, ix, 2, x, 128);
	ldr x2, [x28]                                // 1744 io
	str x2, [x1]                                 // 1748 argument io
	ldr x3, [x28, #56]                           // 1752 coins
	str x3, [x1, #8]                             // 1756 argument m0
	mov x3, #32                                  // 1760
	str x3, [x1, #16]                            // 1764 argument m0_len
	add x4, x28, #64                             // 1768 &ix
	str x4, [x1, #24]                            // 1772 argument m1
	mov x5, #2                                   // 1776
	str x5, [x1, #32]                            // 1780 argument m1_len
	add x6, x28, #80                             // 1784 &x
	str x6, [x1, #40]                            // 1788 argument out
	mov x7, #128                                 // 1792
	str x7, [x1, #48]                            // 1796 argument out_len
	add x28, x28, #9, lsl #12                    // 1800
	add x28, x28, #1264                          // 1804
	bl m_shake256_2                              // 1808
	sub x28, x28, #9, lsl #12                    // 1812
	sub x28, x28, #1264                          // 1816
	// reveal(io, pk, x, 32);
	mov x27, #0                                  // 1820
	add x26, x28, #80                            // 1824 &x
	add x25, x28, #1488                          // 1828 &pk
.L1832:
	ldr b16, [x26, x27]                          // 1832 x
	mov x0, v16.d[0]                             // 1836
	strb w0, [x25, x27]                          // 1840 pk
	add x27, x27, #1                             // 1844
	cmp x27, #32                                 // 1848
	b.lo .L1832                                  // 1852
	add x0, x28, #9, lsl #12                     // 1856
	add x0, x0, #1264                            // 1860 &next frame
	str x25, [x0, #8]                            // 1864 argument p
	ldr x1, [x28]                                // 1868 io
	str x1, [x0]                                 // 1872 argument io
	mov x2, #32                                  // 1876
	str x2, [x0, #16]                            // 1880 argument len
	mov x3, #1                                   // 1884
	str x3, [x0, #24]                            // 1888 argument word
	add x28, x28, #9, lsl #12                    // 1892
	add x28, x28, #1264                          // 1896
	bl m_out1                                    // 1900
	sub x28, x28, #9, lsl #12                    // 1904
	sub x28, x28, #1264                          // 1908
	// uint64_t ok = p_expand(A, pk);
	add x0, x28, #9, lsl #12                     // 1912
	add x0, x0, #1264                            // 1916 &next frame
	ldr x1, [x28]                                // 1920 io
	str x1, [x0]                                 // 1924 argument io
	add x2, x28, #1, lsl #12                     // 1928
	add x2, x2, #1264                            // 1932 &A
	str x2, [x0, #8]                             // 1936 argument A
	add x3, x28, #1488                           // 1940 &pk
	str x3, [x0, #16]                            // 1944 argument rho
	add x28, x28, #9, lsl #12                    // 1948
	add x28, x28, #1264                          // 1952
	bl m_expand                                  // 1956
	sub x28, x28, #9, lsl #12                    // 1960
	sub x28, x28, #1264                          // 1964
	// ix[1] = 0;
	mov x1, #0                                   // 1968
	strb w1, [x28, #65]                          // 1972 ix+1
	// for (uint64_t r = 0; r < 8; r++) {
	str x0, [x28, #8]                            // 1976 ok
	ldr x27, [x28]                               // 1980 io
.L1984:
	//   ix[0] = (uint8_t)r;   [r=x1]
	strb w1, [x28, #64]                          // 1984 ix
	//   p_shake256_2(x + 32, 64, ix, 2, b, 512);   [io=x27]
	str x1, [x28, #16]                           // 1988 r
	add x0, x28, #9, lsl #12                     // 1992
	add x0, x0, #1264                            // 1996 &next frame
	str x27, [x0]                                // 2000 argument io
	add x2, x28, #112                            // 2004 &x+32
	str x2, [x0, #8]                             // 2008 argument m0
	mov x3, #64                                  // 2012
	str x3, [x0, #16]                            // 2016 argument m0_len
	add x4, x28, #64                             // 2020 &ix
	str x4, [x0, #24]                            // 2024 argument m1
	mov x5, #2                                   // 2028
	str x5, [x0, #32]                            // 2032 argument m1_len
	add x6, x28, #208                            // 2036 &b
	str x6, [x0, #40]                            // 2040 argument out
	mov x7, #512                                 // 2044
	str x7, [x0, #48]                            // 2048 argument out_len
	add x28, x28, #9, lsl #12                    // 2052
	add x28, x28, #1264                          // 2056
	bl m_shake256_2                              // 2060
	sub x28, x28, #9, lsl #12                    // 2064
	sub x28, x28, #1264                          // 2068
	//   uint64_t a = p_bounded(io, s + 256 * r, b);
	mov x0, #256                                 // 2072
	ldr x2, [x28, #16]                           // 2076 r
	mul x3, x0, x2                               // 2080
	add x4, x28, #5, lsl #12                     // 2084
	add x4, x4, #1264                            // 2088 &s
	add x3, x4, x3, lsl #2                       // 2092 &s
	add x5, x28, #9, lsl #12                     // 2096
	add x5, x5, #1264                            // 2100 &next frame
	str x3, [x5, #8]                             // 2104 argument a
	ldr x3, [x28]                                // 2108 io
	str x3, [x5]                                 // 2112 argument io
	add x6, x28, #208                            // 2116 &b
	str x6, [x5, #16]                            // 2120 argument s
	add x28, x28, #9, lsl #12                    // 2124
	add x28, x28, #1264                          // 2128
	bl m_bounded                                 // 2132
	sub x28, x28, #9, lsl #12                    // 2136
	sub x28, x28, #1264                          // 2140
	//   ok &= a;   [a=x0]
	ldr x2, [x28, #8]                            // 2144 ok
	and x0, x2, x0                               // 2148
	// }
	ldr x2, [x28, #16]                           // 2152 r
	add x1, x2, #1                               // 2156
	str x0, [x28, #8]                            // 2160 ok
	ldr x27, [x28]                               // 2164 io
	cmp x1, #8                                   // 2168
	b.lo .L1984                                  // 2172
	// if (ok == 0) {   [ok=x0]
	cmp x0, #0                                   // 2176
	b.ne .L2248                                  // 2180
	//   io->reply(io->ctx, pk, 0, pk, 0);   [io=x27]
	add x0, x28, #9, lsl #12                     // 2184
	add x0, x0, #1264                            // 2188 &next frame
	str x27, [x0]                                // 2192 argument io
	add x1, x28, #1488                           // 2196 &pk
	str x1, [x0, #8]                             // 2200 argument p
	mov x2, #0                                   // 2204
	str x2, [x0, #16]                            // 2208 argument len
	str x1, [x0, #24]                            // 2212 argument q
	str x2, [x0, #32]                            // 2216 argument q_len
	add x28, x28, #9, lsl #12                    // 2220
	add x28, x28, #1264                          // 2224
	bl m_out2                                    // 2228
	sub x28, x28, #9, lsl #12                    // 2232
	sub x28, x28, #1264                          // 2236
	//   return;
	ldr x30, [sp], #16                           // 2240
	ret                                          // 2244
.L2248:
	// p_pack(3, sk + 128, 768, s, 2048);   [io=x27]
	add x0, x28, #9, lsl #12                     // 2248
	add x0, x0, #1264                            // 2252 &next frame
	str x27, [x0]                                // 2256 argument io
	mov x1, #3                                   // 2260
	str x1, [x0, #8]                             // 2264 argument c
	add x2, x28, #2928                           // 2268 &sk+128
	str x2, [x0, #16]                            // 2272 argument o
	mov x3, #768                                 // 2276
	str x3, [x0, #24]                            // 2280 argument o_len
	add x4, x28, #5, lsl #12                     // 2284
	add x4, x4, #1264                            // 2288 &s
	str x4, [x0, #32]                            // 2292 argument a
	mov x5, #2048                                // 2296
	str x5, [x0, #40]                            // 2300 argument a_len
	add x28, x28, #9, lsl #12                    // 2304
	add x28, x28, #1264                          // 2308
	bl m_pack                                    // 2312
	sub x28, x28, #9, lsl #12                    // 2316
	sub x28, x28, #1264                          // 2320
	// p_ffrom(2, s, 2048);
	add x0, x28, #9, lsl #12                     // 2324
	add x0, x0, #1264                            // 2328 &next frame
	ldr x1, [x28]                                // 2332 io
	str x1, [x0]                                 // 2336 argument io
	mov x2, #2                                   // 2340
	str x2, [x0, #8]                             // 2344 argument x
	add x3, x28, #5, lsl #12                     // 2348
	add x3, x3, #1264                            // 2352 &s
	str x3, [x0, #16]                            // 2356 argument a
	mov x4, #2048                                // 2360
	str x4, [x0, #24]                            // 2364 argument a_len
	add x28, x28, #9, lsl #12                    // 2368
	add x28, x28, #1264                          // 2372
	bl m_ffrom                                   // 2376
	sub x28, x28, #9, lsl #12                    // 2380
	sub x28, x28, #1264                          // 2384
	// p_fabar(t, A, s);
	add x0, x28, #9, lsl #12                     // 2388
	add x0, x0, #1264                            // 2392 &next frame
	ldr x1, [x28]                                // 2396 io
	str x1, [x0]                                 // 2400 argument io
	add x2, x28, #7, lsl #12                     // 2404
	add x2, x2, #1264                            // 2408 &t
	str x2, [x0, #8]                             // 2412 argument w
	add x3, x28, #1, lsl #12                     // 2416
	add x3, x3, #1264                            // 2420 &A
	str x3, [x0, #16]                            // 2424 argument A
	add x4, x28, #5, lsl #12                     // 2428
	add x4, x4, #1264                            // 2432 &s
	str x4, [x0, #24]                            // 2436 argument y
	add x28, x28, #9, lsl #12                    // 2440
	add x28, x28, #1264                          // 2444
	bl m_fabar                                   // 2448
	sub x28, x28, #9, lsl #12                    // 2452
	sub x28, x28, #1264                          // 2456
	// p_split(u, t);
	add x0, x28, #9, lsl #12                     // 2460
	add x0, x0, #1264                            // 2464 &next frame
	ldr x1, [x28]                                // 2468 io
	str x1, [x0]                                 // 2472 argument io
	add x2, x28, #8, lsl #12                     // 2476
	add x2, x2, #1264                            // 2480 &u
	str x2, [x0, #8]                             // 2484 argument u
	add x3, x28, #7, lsl #12                     // 2488
	add x3, x3, #1264                            // 2492 &t
	str x3, [x0, #16]                            // 2496 argument t
	add x28, x28, #9, lsl #12                    // 2500
	add x28, x28, #1264                          // 2504
	bl m_split                                   // 2508
	sub x28, x28, #9, lsl #12                    // 2512
	sub x28, x28, #1264                          // 2516
	// p_pack(10, b, 1280, u, 1024);
	add x0, x28, #9, lsl #12                     // 2520
	add x0, x0, #1264                            // 2524 &next frame
	ldr x1, [x28]                                // 2528 io
	str x1, [x0]                                 // 2532 argument io
	mov x2, #10                                  // 2536
	str x2, [x0, #8]                             // 2540 argument c
	add x3, x28, #208                            // 2544 &b
	str x3, [x0, #16]                            // 2548 argument o
	mov x4, #1280                                // 2552
	str x4, [x0, #24]                            // 2556 argument o_len
	add x5, x28, #8, lsl #12                     // 2560
	add x5, x5, #1264                            // 2564 &u
	str x5, [x0, #32]                            // 2568 argument a
	mov x6, #1024                                // 2572
	str x6, [x0, #40]                            // 2576 argument a_len
	add x28, x28, #9, lsl #12                    // 2580
	add x28, x28, #1264                          // 2584
	bl m_pack                                    // 2588
	sub x28, x28, #9, lsl #12                    // 2592
	sub x28, x28, #1264                          // 2596
	// reveal(io, pk + 32, b, 1280);
	mov x27, #0                                  // 2600
	add x26, x28, #208                           // 2604 &b
	add x25, x28, #1520                          // 2608 &pk+32
.L2612:
	ldr b16, [x26, x27]                          // 2612 b
	mov x0, v16.d[0]                             // 2616
	strb w0, [x25, x27]                          // 2620 pk+32
	add x27, x27, #1                             // 2624
	cmp x27, #1280                               // 2628
	b.lo .L2612                                  // 2632
	add x0, x28, #9, lsl #12                     // 2636
	add x0, x0, #1264                            // 2640 &next frame
	str x25, [x0, #8]                            // 2644 argument p
	ldr x1, [x28]                                // 2648 io
	str x1, [x0]                                 // 2652 argument io
	mov x2, #1280                                // 2656
	str x2, [x0, #16]                            // 2660 argument len
	mov x3, #1                                   // 2664
	str x3, [x0, #24]                            // 2668 argument word
	add x28, x28, #9, lsl #12                    // 2672
	add x28, x28, #1264                          // 2676
	bl m_out1                                    // 2680
	sub x28, x28, #9, lsl #12                    // 2684
	sub x28, x28, #1264                          // 2688
	// p_pack(13, sk + 896, 1664, t, 1024);
	add x0, x28, #9, lsl #12                     // 2692
	add x0, x0, #1264                            // 2696 &next frame
	ldr x1, [x28]                                // 2700 io
	str x1, [x0]                                 // 2704 argument io
	mov x2, #13                                  // 2708
	str x2, [x0, #8]                             // 2712 argument c
	add x3, x28, #3696                           // 2716 &sk+896
	str x3, [x0, #16]                            // 2720 argument o
	mov x4, #1664                                // 2724
	str x4, [x0, #24]                            // 2728 argument o_len
	add x5, x28, #7, lsl #12                     // 2732
	add x5, x5, #1264                            // 2736 &t
	str x5, [x0, #32]                            // 2740 argument a
	mov x6, #1024                                // 2744
	str x6, [x0, #40]                            // 2748 argument a_len
	add x28, x28, #9, lsl #12                    // 2752
	add x28, x28, #1264                          // 2756
	bl m_pack                                    // 2760
	sub x28, x28, #9, lsl #12                    // 2764
	sub x28, x28, #1264                          // 2768
	// p_bcopy(sk, 32, x, 32);
	add x0, x28, #9, lsl #12                     // 2772
	add x0, x0, #1264                            // 2776 &next frame
	ldr x1, [x28]                                // 2780 io
	str x1, [x0]                                 // 2784 argument io
	add x2, x28, #2800                           // 2788 &sk
	str x2, [x0, #8]                             // 2792 argument a
	mov x3, #32                                  // 2796
	str x3, [x0, #16]                            // 2800 argument a_len
	add x4, x28, #80                             // 2804 &x
	str x4, [x0, #24]                            // 2808 argument b
	str x3, [x0, #32]                            // 2812 argument b_len
	add x28, x28, #9, lsl #12                    // 2816
	add x28, x28, #1264                          // 2820
	bl m_bcopy                                   // 2824
	sub x28, x28, #9, lsl #12                    // 2828
	sub x28, x28, #1264                          // 2832
	// p_bcopy(sk + 32, 32, x + 96, 32);
	add x0, x28, #9, lsl #12                     // 2836
	add x0, x0, #1264                            // 2840 &next frame
	ldr x1, [x28]                                // 2844 io
	str x1, [x0]                                 // 2848 argument io
	add x2, x28, #2832                           // 2852 &sk+32
	str x2, [x0, #8]                             // 2856 argument a
	mov x3, #32                                  // 2860
	str x3, [x0, #16]                            // 2864 argument a_len
	add x4, x28, #176                            // 2868 &x+96
	str x4, [x0, #24]                            // 2872 argument b
	str x3, [x0, #32]                            // 2876 argument b_len
	add x28, x28, #9, lsl #12                    // 2880
	add x28, x28, #1264                          // 2884
	bl m_bcopy                                   // 2888
	sub x28, x28, #9, lsl #12                    // 2892
	sub x28, x28, #1264                          // 2896
	// p_shake256_1(pk, 1312, sk + 64, 64);
	add x0, x28, #9, lsl #12                     // 2900
	add x0, x0, #1264                            // 2904 &next frame
	ldr x1, [x28]                                // 2908 io
	str x1, [x0]                                 // 2912 argument io
	add x2, x28, #1488                           // 2916 &pk
	str x2, [x0, #8]                             // 2920 argument m0
	mov x3, #1312                                // 2924
	str x3, [x0, #16]                            // 2928 argument m0_len
	add x4, x28, #2864                           // 2932 &sk+64
	str x4, [x0, #24]                            // 2936 argument out
	mov x5, #64                                  // 2940
	str x5, [x0, #32]                            // 2944 argument out_len
	add x28, x28, #9, lsl #12                    // 2948
	add x28, x28, #1264                          // 2952
	bl m_shake256_1                              // 2956
	sub x28, x28, #9, lsl #12                    // 2960
	sub x28, x28, #1264                          // 2964
	// io->reply(io->ctx, pk, 1312, sk, 2560);
	add x0, x28, #9, lsl #12                     // 2968
	add x0, x0, #1264                            // 2972 &next frame
	ldr x1, [x28]                                // 2976 io
	str x1, [x0]                                 // 2980 argument io
	add x1, x28, #1488                           // 2984 &pk
	str x1, [x0, #8]                             // 2988 argument p
	mov x2, #1312                                // 2992
	str x2, [x0, #16]                            // 2996 argument len
	add x3, x28, #2800                           // 3000 &sk
	str x3, [x0, #24]                            // 3004 argument q
	mov x4, #2560                                // 3008
	str x4, [x0, #32]                            // 3012 argument q_len
	add x28, x28, #9, lsl #12                    // 3016
	add x28, x28, #1264                          // 3020
	bl m_out2                                    // 3024
	sub x28, x28, #9, lsl #12                    // 3028
	sub x28, x28, #1264                          // 3032
	mov x0, #0                                   // 3036
	ldr x30, [sp], #16                           // 3040
	ret                                          // 3044
	.fill 8, 1, 0

// sign(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32])
// frame of 2560 bytes at x28: arguments and saved values from 0, mu from 64, sig from 128
m_sign:
	str x30, [sp, #-16]!                         // 3056
	eor v0.16b, v0.16b, v0.16b                   // 3060
	add x0, x28, #64                             // 3064 &mu
	add x1, x28, #2560                           // 3068 &next frame
.L3072:
	str q0, [x0]                                 // 3072 zeros
	add x0, x0, #16                              // 3076
	cmp x0, x1                                   // 3080
	b.lo .L3072                                  // 3084
	// if (priv_len != 2560) {
	ldr x0, [x28, #48]                           // 3088 priv_len
	cmp x0, #2560                                // 3092
	b.eq .L3152                                  // 3096
	//   io->reply(io->ctx, sig, 0, sig, 0);
	ldr x0, [x28]                                // 3100 io
	str x0, [x28, #2560]                         // 3104 argument io
	add x0, x28, #128                            // 3108 &sig
	str x0, [x28, #2568]                         // 3112 argument p
	mov x2, #0                                   // 3116
	str x2, [x28, #2576]                         // 3120 argument len
	str x0, [x28, #2584]                         // 3124 argument q
	str x2, [x28, #2592]                         // 3128 argument q_len
	add x28, x28, #2560                          // 3132
	bl m_out2                                    // 3136
	sub x28, x28, #2560                          // 3140
	//   return;
	ldr x30, [sp], #16                           // 3144
	ret                                          // 3148
.L3152:
	// p_shake256_2(priv + 64, 64, msg, msg_len, mu, 64);
	ldr x0, [x28, #40]                           // 3152 priv
	add x2, x0, #64                              // 3156
	str x2, [x28, #2568]                         // 3160 argument m0
	ldr x2, [x28]                                // 3164 io
	str x2, [x28, #2560]                         // 3168 argument io
	mov x3, #64                                  // 3172
	str x3, [x28, #2576]                         // 3176 argument m0_len
	ldr x4, [x28, #24]                           // 3180 msg
	str x4, [x28, #2584]                         // 3184 argument m1
	ldr x4, [x28, #32]                           // 3188 msg_len
	str x4, [x28, #2592]                         // 3192 argument m1_len
	add x4, x28, #64                             // 3196 &mu
	str x4, [x28, #2600]                         // 3200 argument out
	str x3, [x28, #2608]                         // 3204 argument out_len
	add x28, x28, #2560                          // 3208
	bl m_shake256_2                              // 3212
	sub x28, x28, #2560                          // 3216
	// uint64_t ok = p_signing(io, 0, sig, priv, mu, coins);
	ldr x0, [x28]                                // 3220 io
	str x0, [x28, #2560]                         // 3224 argument io
	mov x1, #0                                   // 3228
	str x1, [x28, #2568]                         // 3232 argument quick
	add x2, x28, #128                            // 3236 &sig
	str x2, [x28, #2576]                         // 3240 argument sig
	ldr x3, [x28, #40]                           // 3244 priv
	str x3, [x28, #2584]                         // 3248 argument sk
	add x3, x28, #64                             // 3252 &mu
	str x3, [x28, #2592]                         // 3256 argument mu
	ldr x4, [x28, #56]                           // 3260 coins
	str x4, [x28, #2600]                         // 3264 argument rnd
	add x28, x28, #2560                          // 3268
	bl m_signing                                 // 3272
	sub x28, x28, #2560                          // 3276
	// io->reply(io->ctx, sig, 2420 * ok, sig, 0);   [ok=x0]
	mov x1, #2420                                // 3280
	mul x0, x1, x0                               // 3284
	str x0, [x28, #2576]                         // 3288 argument len
	ldr x0, [x28]                                // 3292 io
	str x0, [x28, #2560]                         // 3296 argument io
	add x0, x28, #128                            // 3300 &sig
	str x0, [x28, #2568]                         // 3304 argument p
	str x0, [x28, #2584]                         // 3308 argument q
	mov x2, #0                                   // 3312
	str x2, [x28, #2592]                         // 3316 argument q_len
	add x28, x28, #2560                          // 3320
	bl m_out2                                    // 3324
	sub x28, x28, #2560                          // 3328
	mov x0, #0                                   // 3332
	ldr x30, [sp], #16                           // 3336
	ret                                          // 3340
	.fill 16, 1, 0

// sign_mu(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32])
// frame of 2560 bytes at x28: arguments and saved values from 0, mu from 64, sig from 128
m_sign_mu:
	str x30, [sp, #-16]!                         // 3360
	eor v0.16b, v0.16b, v0.16b                   // 3364
	add x0, x28, #64                             // 3368 &mu
	add x1, x28, #2560                           // 3372 &next frame
.L3376:
	str q0, [x0]                                 // 3376 zeros
	add x0, x0, #16                              // 3380
	cmp x0, x1                                   // 3384
	b.lo .L3376                                  // 3388
	// if (priv_len != 2560 || msg_len != 64) {
	ldr x0, [x28, #48]                           // 3392 priv_len
	cmp x0, #2560                                // 3396
	cset w0, ne                                  // 3400
	ldr x2, [x28, #32]                           // 3404 msg_len
	cmp x2, #64                                  // 3408
	cset w3, ne                                  // 3412
	orr w0, w0, w3                               // 3416
	cmp x0, #0                                   // 3420
	b.eq .L3480                                  // 3424
	//   io->reply(io->ctx, sig, 0, sig, 0);
	ldr x0, [x28]                                // 3428 io
	str x0, [x28, #2560]                         // 3432 argument io
	add x0, x28, #128                            // 3436 &sig
	str x0, [x28, #2568]                         // 3440 argument p
	mov x2, #0                                   // 3444
	str x2, [x28, #2576]                         // 3448 argument len
	str x0, [x28, #2584]                         // 3452 argument q
	str x2, [x28, #2592]                         // 3456 argument q_len
	add x28, x28, #2560                          // 3460
	bl m_out2                                    // 3464
	sub x28, x28, #2560                          // 3468
	//   return;
	ldr x30, [sp], #16                           // 3472
	ret                                          // 3476
.L3480:
	// p_bcopy(mu, 64, msg, msg_len);   [msg_len=x2]
	str x2, [x28, #2592]                         // 3480 argument b_len
	ldr x0, [x28]                                // 3484 io
	str x0, [x28, #2560]                         // 3488 argument io
	add x2, x28, #64                             // 3492 &mu
	str x2, [x28, #2568]                         // 3496 argument a
	mov x3, #64                                  // 3500
	str x3, [x28, #2576]                         // 3504 argument a_len
	ldr x4, [x28, #24]                           // 3508 msg
	str x4, [x28, #2584]                         // 3512 argument b
	add x28, x28, #2560                          // 3516
	bl m_bcopy                                   // 3520
	sub x28, x28, #2560                          // 3524
	// uint64_t ok = p_signing(io, 0, sig, priv, mu, coins);
	ldr x0, [x28]                                // 3528 io
	str x0, [x28, #2560]                         // 3532 argument io
	mov x1, #0                                   // 3536
	str x1, [x28, #2568]                         // 3540 argument quick
	add x2, x28, #128                            // 3544 &sig
	str x2, [x28, #2576]                         // 3548 argument sig
	ldr x3, [x28, #40]                           // 3552 priv
	str x3, [x28, #2584]                         // 3556 argument sk
	add x3, x28, #64                             // 3560 &mu
	str x3, [x28, #2592]                         // 3564 argument mu
	ldr x4, [x28, #56]                           // 3568 coins
	str x4, [x28, #2600]                         // 3572 argument rnd
	add x28, x28, #2560                          // 3576
	bl m_signing                                 // 3580
	sub x28, x28, #2560                          // 3584
	// io->reply(io->ctx, sig, 2420 * ok, sig, 0);   [ok=x0]
	mov x1, #2420                                // 3588
	mul x0, x1, x0                               // 3592
	str x0, [x28, #2576]                         // 3596 argument len
	ldr x0, [x28]                                // 3600 io
	str x0, [x28, #2560]                         // 3604 argument io
	add x0, x28, #128                            // 3608 &sig
	str x0, [x28, #2568]                         // 3612 argument p
	str x0, [x28, #2584]                         // 3616 argument q
	mov x2, #0                                   // 3620
	str x2, [x28, #2592]                         // 3624 argument q_len
	add x28, x28, #2560                          // 3628
	bl m_out2                                    // 3632
	sub x28, x28, #2560                          // 3636
	mov x0, #0                                   // 3640
	ldr x30, [sp], #16                           // 3644
	ret                                          // 3648
	.fill 12, 1, 0

// quick(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32])
// frame of 2560 bytes at x28: arguments and saved values from 0, mu from 64, sig from 128
m_quick:
	str x30, [sp, #-16]!                         // 3664
	eor v0.16b, v0.16b, v0.16b                   // 3668
	add x0, x28, #64                             // 3672 &mu
	add x1, x28, #2560                           // 3676 &next frame
.L3680:
	str q0, [x0]                                 // 3680 zeros
	add x0, x0, #16                              // 3684
	cmp x0, x1                                   // 3688
	b.lo .L3680                                  // 3692
	// if (priv_len != 2560) {
	ldr x0, [x28, #48]                           // 3696 priv_len
	cmp x0, #2560                                // 3700
	b.eq .L3760                                  // 3704
	//   io->reply(io->ctx, sig, 0, sig, 0);
	ldr x0, [x28]                                // 3708 io
	str x0, [x28, #2560]                         // 3712 argument io
	add x0, x28, #128                            // 3716 &sig
	str x0, [x28, #2568]                         // 3720 argument p
	mov x2, #0                                   // 3724
	str x2, [x28, #2576]                         // 3728 argument len
	str x0, [x28, #2584]                         // 3732 argument q
	str x2, [x28, #2592]                         // 3736 argument q_len
	add x28, x28, #2560                          // 3740
	bl m_out2                                    // 3744
	sub x28, x28, #2560                          // 3748
	//   return;
	ldr x30, [sp], #16                           // 3752
	ret                                          // 3756
.L3760:
	// p_shake256_2(priv + 64, 64, msg, msg_len, mu, 64);
	ldr x0, [x28, #40]                           // 3760 priv
	add x2, x0, #64                              // 3764
	str x2, [x28, #2568]                         // 3768 argument m0
	ldr x2, [x28]                                // 3772 io
	str x2, [x28, #2560]                         // 3776 argument io
	mov x3, #64                                  // 3780
	str x3, [x28, #2576]                         // 3784 argument m0_len
	ldr x4, [x28, #24]                           // 3788 msg
	str x4, [x28, #2584]                         // 3792 argument m1
	ldr x4, [x28, #32]                           // 3796 msg_len
	str x4, [x28, #2592]                         // 3800 argument m1_len
	add x4, x28, #64                             // 3804 &mu
	str x4, [x28, #2600]                         // 3808 argument out
	str x3, [x28, #2608]                         // 3812 argument out_len
	add x28, x28, #2560                          // 3816
	bl m_shake256_2                              // 3820
	sub x28, x28, #2560                          // 3824
	// uint64_t ok = p_signing(io, 1, sig, priv, mu, coins);
	ldr x0, [x28]                                // 3828 io
	str x0, [x28, #2560]                         // 3832 argument io
	mov x1, #1                                   // 3836
	str x1, [x28, #2568]                         // 3840 argument quick
	add x2, x28, #128                            // 3844 &sig
	str x2, [x28, #2576]                         // 3848 argument sig
	ldr x3, [x28, #40]                           // 3852 priv
	str x3, [x28, #2584]                         // 3856 argument sk
	add x3, x28, #64                             // 3860 &mu
	str x3, [x28, #2592]                         // 3864 argument mu
	ldr x4, [x28, #56]                           // 3868 coins
	str x4, [x28, #2600]                         // 3872 argument rnd
	add x28, x28, #2560                          // 3876
	bl m_signing                                 // 3880
	sub x28, x28, #2560                          // 3884
	// io->reply(io->ctx, sig, 2420 * ok, sig, 0);   [ok=x0]
	mov x1, #2420                                // 3888
	mul x0, x1, x0                               // 3892
	str x0, [x28, #2576]                         // 3896 argument len
	ldr x0, [x28]                                // 3900 io
	str x0, [x28, #2560]                         // 3904 argument io
	add x0, x28, #128                            // 3908 &sig
	str x0, [x28, #2568]                         // 3912 argument p
	str x0, [x28, #2584]                         // 3916 argument q
	mov x2, #0                                   // 3920
	str x2, [x28, #2592]                         // 3924 argument q_len
	add x28, x28, #2560                          // 3928
	bl m_out2                                    // 3932
	sub x28, x28, #2560                          // 3936
	mov x0, #0                                   // 3940
	ldr x30, [sp], #16                           // 3944
	ret                                          // 3948
	.fill 16, 1, 0

// quick_mu(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32])
// frame of 2560 bytes at x28: arguments and saved values from 0, mu from 64, sig from 128
m_quick_mu:
	str x30, [sp, #-16]!                         // 3968
	eor v0.16b, v0.16b, v0.16b                   // 3972
	add x0, x28, #64                             // 3976 &mu
	add x1, x28, #2560                           // 3980 &next frame
.L3984:
	str q0, [x0]                                 // 3984 zeros
	add x0, x0, #16                              // 3988
	cmp x0, x1                                   // 3992
	b.lo .L3984                                  // 3996
	// if (priv_len != 2560 || msg_len != 64) {
	ldr x0, [x28, #48]                           // 4000 priv_len
	cmp x0, #2560                                // 4004
	cset w0, ne                                  // 4008
	ldr x2, [x28, #32]                           // 4012 msg_len
	cmp x2, #64                                  // 4016
	cset w3, ne                                  // 4020
	orr w0, w0, w3                               // 4024
	cmp x0, #0                                   // 4028
	b.eq .L4088                                  // 4032
	//   io->reply(io->ctx, sig, 0, sig, 0);
	ldr x0, [x28]                                // 4036 io
	str x0, [x28, #2560]                         // 4040 argument io
	add x0, x28, #128                            // 4044 &sig
	str x0, [x28, #2568]                         // 4048 argument p
	mov x2, #0                                   // 4052
	str x2, [x28, #2576]                         // 4056 argument len
	str x0, [x28, #2584]                         // 4060 argument q
	str x2, [x28, #2592]                         // 4064 argument q_len
	add x28, x28, #2560                          // 4068
	bl m_out2                                    // 4072
	sub x28, x28, #2560                          // 4076
	//   return;
	ldr x30, [sp], #16                           // 4080
	ret                                          // 4084
.L4088:
	// p_bcopy(mu, 64, msg, msg_len);   [msg_len=x2]
	str x2, [x28, #2592]                         // 4088 argument b_len
	ldr x0, [x28]                                // 4092 io
	str x0, [x28, #2560]                         // 4096 argument io
	add x2, x28, #64                             // 4100 &mu
	str x2, [x28, #2568]                         // 4104 argument a
	mov x3, #64                                  // 4108
	str x3, [x28, #2576]                         // 4112 argument a_len
	ldr x4, [x28, #24]                           // 4116 msg
	str x4, [x28, #2584]                         // 4120 argument b
	add x28, x28, #2560                          // 4124
	bl m_bcopy                                   // 4128
	sub x28, x28, #2560                          // 4132
	// uint64_t ok = p_signing(io, 1, sig, priv, mu, coins);
	ldr x0, [x28]                                // 4136 io
	str x0, [x28, #2560]                         // 4140 argument io
	mov x1, #1                                   // 4144
	str x1, [x28, #2568]                         // 4148 argument quick
	add x2, x28, #128                            // 4152 &sig
	str x2, [x28, #2576]                         // 4156 argument sig
	ldr x3, [x28, #40]                           // 4160 priv
	str x3, [x28, #2584]                         // 4164 argument sk
	add x3, x28, #64                             // 4168 &mu
	str x3, [x28, #2592]                         // 4172 argument mu
	ldr x4, [x28, #56]                           // 4176 coins
	str x4, [x28, #2600]                         // 4180 argument rnd
	add x28, x28, #2560                          // 4184
	bl m_signing                                 // 4188
	sub x28, x28, #2560                          // 4192
	// io->reply(io->ctx, sig, 2420 * ok, sig, 0);   [ok=x0]
	mov x1, #2420                                // 4196
	mul x0, x1, x0                               // 4200
	str x0, [x28, #2576]                         // 4204 argument len
	ldr x0, [x28]                                // 4208 io
	str x0, [x28, #2560]                         // 4212 argument io
	add x0, x28, #128                            // 4216 &sig
	str x0, [x28, #2568]                         // 4220 argument p
	str x0, [x28, #2584]                         // 4224 argument q
	mov x2, #0                                   // 4228
	str x2, [x28, #2592]                         // 4232 argument q_len
	add x28, x28, #2560                          // 4236
	bl m_out2                                    // 4240
	sub x28, x28, #2560                          // 4244
	mov x0, #0                                   // 4248
	ldr x30, [sp], #16                           // 4252
	ret                                          // 4256
	.fill 12, 1, 0

// verify(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len)
// frame of 35456 bytes at x28: arguments and saved values from 0, out from 80, pk from 96, sig from 1408, h from 3840, A from 4864, tr from 21248, mu from 21312, c from 21376, z from 22400, t from 26496, w from 30592, b from 34688
m_verify:
	str x30, [sp, #-16]!                         // 4272
	eor v0.16b, v0.16b, v0.16b                   // 4276
	add x0, x28, #80                             // 4280 &out
	add x1, x28, #8, lsl #12                     // 4284
	add x1, x1, #2688                            // 4288 &next frame
.L4292:
	str q0, [x0]                                 // 4292 zeros
	add x0, x0, #16                              // 4296
	cmp x0, x1                                   // 4300
	b.lo .L4292                                  // 4304
	// if (inp_len != 1312 || priv_len != 2420) {
	ldr x0, [x28, #16]                           // 4308 inp_len
	cmp x0, #1312                                // 4312
	cset w2, ne                                  // 4316
	ldr x3, [x28, #48]                           // 4320 priv_len
	cmp x3, #2420                                // 4324
	cset w3, ne                                  // 4328
	orr w2, w2, w3                               // 4332
	cmp x2, #0                                   // 4336
	b.eq .L4408                                  // 4340
	//   io->reply(io->ctx, out, 1, out, 0);
	ldr x0, [x28]                                // 4344 io
	str x0, [x1]                                 // 4348 argument io
	add x0, x28, #80                             // 4352 &out
	str x0, [x1, #8]                             // 4356 argument p
	mov x2, #1                                   // 4360
	str x2, [x1, #16]                            // 4364 argument len
	str x0, [x1, #24]                            // 4368 argument q
	mov x3, #0                                   // 4372
	str x3, [x1, #32]                            // 4376 argument q_len
	add x28, x28, #8, lsl #12                    // 4380
	add x28, x28, #2688                          // 4384
	bl m_out2                                    // 4388
	sub x28, x28, #8, lsl #12                    // 4392
	sub x28, x28, #2688                          // 4396
	//   return;
	ldr x30, [sp], #16                           // 4400
	ret                                          // 4404
.L4408:
	// p_bcopy(pk, 1312, inp, inp_len);   [inp_len=x0]
	str x0, [x1, #32]                            // 4408 argument b_len
	ldr x0, [x28]                                // 4412 io
	str x0, [x1]                                 // 4416 argument io
	add x2, x28, #96                             // 4420 &pk
	str x2, [x1, #8]                             // 4424 argument a
	mov x3, #1312                                // 4428
	str x3, [x1, #16]                            // 4432 argument a_len
	ldr x4, [x28, #8]                            // 4436 inp
	str x4, [x1, #24]                            // 4440 argument b
	add x28, x28, #8, lsl #12                    // 4444
	add x28, x28, #2688                          // 4448
	bl m_bcopy                                   // 4452
	sub x28, x28, #8, lsl #12                    // 4456
	sub x28, x28, #2688                          // 4460
	// reveal(io, sig, priv, priv_len);
	mov x27, #0                                  // 4464
	ldr x26, [x28, #40]                          // 4468 priv
	add x25, x28, #1408                          // 4472 &sig
.L4476:
	ldr b16, [x26, x27]                          // 4476
	mov x0, v16.d[0]                             // 4480
	strb w0, [x25, x27]                          // 4484 sig
	add x27, x27, #1                             // 4488
	cmp x27, #2420                               // 4492
	b.lo .L4476                                  // 4496
	add x0, x28, #8, lsl #12                     // 4500
	add x0, x0, #2688                            // 4504 &next frame
	str x25, [x0, #8]                            // 4508 argument p
	ldr x1, [x28]                                // 4512 io
	str x1, [x0]                                 // 4516 argument io
	mov x2, #2420                                // 4520
	str x2, [x0, #16]                            // 4524 argument len
	mov x3, #1                                   // 4528
	str x3, [x0, #24]                            // 4532 argument word
	add x28, x28, #8, lsl #12                    // 4536
	add x28, x28, #2688                          // 4540
	bl m_out1                                    // 4544
	sub x28, x28, #8, lsl #12                    // 4548
	sub x28, x28, #2688                          // 4552
	// p_unpack18(z, 1024, sig + 32, 2304);
	add x0, x28, #8, lsl #12                     // 4556
	add x0, x0, #2688                            // 4560 &next frame
	ldr x1, [x28]                                // 4564 io
	str x1, [x0]                                 // 4568 argument io
	add x2, x28, #5, lsl #12                     // 4572
	add x2, x2, #1920                            // 4576 &z
	str x2, [x0, #8]                             // 4580 argument a
	mov x3, #1024                                // 4584
	str x3, [x0, #16]                            // 4588 argument a_len
	add x4, x28, #1440                           // 4592 &sig+32
	str x4, [x0, #24]                            // 4596 argument o
	mov x5, #2304                                // 4600
	str x5, [x0, #32]                            // 4604 argument o_len
	add x28, x28, #8, lsl #12                    // 4608
	add x28, x28, #2688                          // 4612
	bl m_unpack18                                // 4616
	sub x28, x28, #8, lsl #12                    // 4620
	sub x28, x28, #2688                          // 4624
	// uint64_t ok = p_unhint(h, sig + 2336);
	add x0, x28, #8, lsl #12                     // 4628
	add x0, x0, #2688                            // 4632 &next frame
	ldr x1, [x28]                                // 4636 io
	str x1, [x0]                                 // 4640 argument io
	add x2, x28, #3840                           // 4644 &h
	str x2, [x0, #8]                             // 4648 argument h
	add x3, x28, #3744                           // 4652 &sig+2336
	str x3, [x0, #16]                            // 4656 argument y
	add x28, x28, #8, lsl #12                    // 4660
	add x28, x28, #2688                          // 4664
	bl m_unhint                                  // 4668
	sub x28, x28, #8, lsl #12                    // 4672
	sub x28, x28, #2688                          // 4676
	// uint64_t vin_r = p_vin(79, 262066, z, 1024);
	str x0, [x28, #8]                            // 4680 ok
	add x1, x28, #8, lsl #12                     // 4684
	add x1, x1, #2688                            // 4688 &next frame
	ldr x2, [x28]                                // 4692 io
	str x2, [x1]                                 // 4696 argument io
	mov x3, #79                                  // 4700
	str x3, [x1, #8]                             // 4704 argument lo
	mov x4, #65458                               // 4708
	movk x4, #3, lsl #16                         // 4712
	str x4, [x1, #16]                            // 4716 argument hi
	add x5, x28, #5, lsl #12                     // 4720
	add x5, x5, #1920                            // 4724 &z
	str x5, [x1, #24]                            // 4728 argument a
	mov x6, #1024                                // 4732
	str x6, [x1, #32]                            // 4736 argument a_len
	add x28, x28, #8, lsl #12                    // 4740
	add x28, x28, #2688                          // 4744
	bl m_vin                                     // 4748
	sub x28, x28, #8, lsl #12                    // 4752
	sub x28, x28, #2688                          // 4756
	// if (ok == 0 || vin_r == 0) {   [vin_r=x0]
	ldr x1, [x28, #8]                            // 4760 ok
	cmp x1, #0                                   // 4764
	cset w1, eq                                  // 4768
	cmp x0, #0                                   // 4772
	cset w0, eq                                  // 4776
	orr w0, w1, w0                               // 4780
	cmp x0, #0                                   // 4784
	b.eq .L4864                                  // 4788
	//   io->reply(io->ctx, out, 1, out, 0);
	add x0, x28, #8, lsl #12                     // 4792
	add x0, x0, #2688                            // 4796 &next frame
	ldr x1, [x28]                                // 4800 io
	str x1, [x0]                                 // 4804 argument io
	add x1, x28, #80                             // 4808 &out
	str x1, [x0, #8]                             // 4812 argument p
	mov x2, #1                                   // 4816
	str x2, [x0, #16]                            // 4820 argument len
	str x1, [x0, #24]                            // 4824 argument q
	mov x3, #0                                   // 4828
	str x3, [x0, #32]                            // 4832 argument q_len
	add x28, x28, #8, lsl #12                    // 4836
	add x28, x28, #2688                          // 4840
	bl m_out2                                    // 4844
	sub x28, x28, #8, lsl #12                    // 4848
	sub x28, x28, #2688                          // 4852
	//   return;
	ldr x30, [sp], #16                           // 4856
	ret                                          // 4860
.L4864:
	// ok = p_expand(A, pk);
	add x0, x28, #8, lsl #12                     // 4864
	add x0, x0, #2688                            // 4868 &next frame
	ldr x1, [x28]                                // 4872 io
	str x1, [x0]                                 // 4876 argument io
	add x2, x28, #1, lsl #12                     // 4880
	add x2, x2, #768                             // 4884 &A
	str x2, [x0, #8]                             // 4888 argument A
	add x3, x28, #96                             // 4892 &pk
	str x3, [x0, #16]                            // 4896 argument rho
	add x28, x28, #8, lsl #12                    // 4900
	add x28, x28, #2688                          // 4904
	bl m_expand                                  // 4908
	sub x28, x28, #8, lsl #12                    // 4912
	sub x28, x28, #2688                          // 4916
	// uint64_t full = p_open_ball(c, sig);
	str x0, [x28, #8]                            // 4920 ok
	add x1, x28, #8, lsl #12                     // 4924
	add x1, x1, #2688                            // 4928 &next frame
	ldr x2, [x28]                                // 4932 io
	str x2, [x1]                                 // 4936 argument io
	add x3, x28, #5, lsl #12                     // 4940
	add x3, x3, #896                             // 4944 &c
	str x3, [x1, #8]                             // 4948 argument c
	add x4, x28, #1408                           // 4952 &sig
	str x4, [x1, #16]                            // 4956 argument ct
	add x28, x28, #8, lsl #12                    // 4960
	add x28, x28, #2688                          // 4964
	bl m_open_ball                               // 4968
	sub x28, x28, #8, lsl #12                    // 4972
	sub x28, x28, #2688                          // 4976
	// if (ok == 0 || full == 0) {   [full=x0]
	ldr x1, [x28, #8]                            // 4980 ok
	cmp x1, #0                                   // 4984
	cset w1, eq                                  // 4988
	cmp x0, #0                                   // 4992
	cset w0, eq                                  // 4996
	orr w0, w1, w0                               // 5000
	cmp x0, #0                                   // 5004
	b.eq .L5084                                  // 5008
	//   io->reply(io->ctx, out, 1, out, 0);
	add x0, x28, #8, lsl #12                     // 5012
	add x0, x0, #2688                            // 5016 &next frame
	ldr x1, [x28]                                // 5020 io
	str x1, [x0]                                 // 5024 argument io
	add x1, x28, #80                             // 5028 &out
	str x1, [x0, #8]                             // 5032 argument p
	mov x2, #1                                   // 5036
	str x2, [x0, #16]                            // 5040 argument len
	str x1, [x0, #24]                            // 5044 argument q
	mov x3, #0                                   // 5048
	str x3, [x0, #32]                            // 5052 argument q_len
	add x28, x28, #8, lsl #12                    // 5056
	add x28, x28, #2688                          // 5060
	bl m_out2                                    // 5064
	sub x28, x28, #8, lsl #12                    // 5068
	sub x28, x28, #2688                          // 5072
	//   return;
	ldr x30, [sp], #16                           // 5076
	ret                                          // 5080
.L5084:
	// p_shake256_1(pk, 1312, tr, 64);
	add x0, x28, #8, lsl #12                     // 5084
	add x0, x0, #2688                            // 5088 &next frame
	ldr x1, [x28]                                // 5092 io
	str x1, [x0]                                 // 5096 argument io
	add x2, x28, #96                             // 5100 &pk
	str x2, [x0, #8]                             // 5104 argument m0
	mov x3, #1312                                // 5108
	str x3, [x0, #16]                            // 5112 argument m0_len
	add x4, x28, #5, lsl #12                     // 5116
	add x4, x4, #768                             // 5120 &tr
	str x4, [x0, #24]                            // 5124 argument out
	mov x5, #64                                  // 5128
	str x5, [x0, #32]                            // 5132 argument out_len
	add x28, x28, #8, lsl #12                    // 5136
	add x28, x28, #2688                          // 5140
	bl m_shake256_1                              // 5144
	sub x28, x28, #8, lsl #12                    // 5148
	sub x28, x28, #2688                          // 5152
	// p_shake256_2(tr, 64, msg, msg_len, mu, 64);
	add x0, x28, #8, lsl #12                     // 5156
	add x0, x0, #2688                            // 5160 &next frame
	ldr x1, [x28]                                // 5164 io
	str x1, [x0]                                 // 5168 argument io
	add x2, x28, #5, lsl #12                     // 5172
	add x2, x2, #768                             // 5176 &tr
	str x2, [x0, #8]                             // 5180 argument m0
	mov x3, #64                                  // 5184
	str x3, [x0, #16]                            // 5188 argument m0_len
	ldr x4, [x28, #24]                           // 5192 msg
	str x4, [x0, #24]                            // 5196 argument m1
	ldr x4, [x28, #32]                           // 5200 msg_len
	str x4, [x0, #32]                            // 5204 argument m1_len
	add x4, x28, #5, lsl #12                     // 5208
	add x4, x4, #832                             // 5212 &mu
	str x4, [x0, #40]                            // 5216 argument out
	str x3, [x0, #48]                            // 5220 argument out_len
	add x28, x28, #8, lsl #12                    // 5224
	add x28, x28, #2688                          // 5228
	bl m_shake256_2                              // 5232
	sub x28, x28, #8, lsl #12                    // 5236
	sub x28, x28, #2688                          // 5240
	// p_ffrom(131072, z, 1024);
	add x0, x28, #8, lsl #12                     // 5244
	add x0, x0, #2688                            // 5248 &next frame
	ldr x1, [x28]                                // 5252 io
	str x1, [x0]                                 // 5256 argument io
	mov x2, #131072                              // 5260
	str x2, [x0, #8]                             // 5264 argument x
	add x3, x28, #5, lsl #12                     // 5268
	add x3, x3, #1920                            // 5272 &z
	str x3, [x0, #16]                            // 5276 argument a
	mov x4, #1024                                // 5280
	str x4, [x0, #24]                            // 5284 argument a_len
	add x28, x28, #8, lsl #12                    // 5288
	add x28, x28, #2688                          // 5292
	bl m_ffrom                                   // 5296
	sub x28, x28, #8, lsl #12                    // 5300
	sub x28, x28, #2688                          // 5304
	// p_unpack10(t, 1024, pk + 32, 1280);
	add x0, x28, #8, lsl #12                     // 5308
	add x0, x0, #2688                            // 5312 &next frame
	ldr x1, [x28]                                // 5316 io
	str x1, [x0]                                 // 5320 argument io
	add x2, x28, #6, lsl #12                     // 5324
	add x2, x2, #1920                            // 5328 &t
	str x2, [x0, #8]                             // 5332 argument a
	mov x3, #1024                                // 5336
	str x3, [x0, #16]                            // 5340 argument a_len
	add x4, x28, #128                            // 5344 &pk+32
	str x4, [x0, #24]                            // 5348 argument o
	mov x5, #1280                                // 5352
	str x5, [x0, #32]                            // 5356 argument o_len
	add x28, x28, #8, lsl #12                    // 5360
	add x28, x28, #2688                          // 5364
	bl m_unpack10                                // 5368
	sub x28, x28, #8, lsl #12                    // 5372
	sub x28, x28, #2688                          // 5376
	// for (uint64_t n = 0; n < 1024; n++) {
	mov x27, #0                                  // 5380
	add x26, x28, #6, lsl #12                    // 5384
	add x26, x26, #1920                          // 5388 &t
	mov x25, #8192                               // 5392
.L5396:
	//   t[n] = 8192 * t[n];   [n=x27]
	ldr s16, [x26, x27, lsl #2]                  // 5396 t
	mov x0, v16.d[0]                             // 5400
	mul w0, w25, w0                              // 5404
	str w0, [x26, x27, lsl #2]                   // 5408 t
	// }   [n=x27]
	add x27, x27, #1                             // 5412
	cmp x27, #1024                               // 5416
	b.lo .L5396                                  // 5420
	// p_fback(w, A, z, c, t);
	add x0, x28, #8, lsl #12                     // 5424
	add x0, x0, #2688                            // 5428 &next frame
	str x26, [x0, #40]                           // 5432 argument t
	ldr x1, [x28]                                // 5436 io
	str x1, [x0]                                 // 5440 argument io
	add x2, x28, #7, lsl #12                     // 5444
	add x2, x2, #1920                            // 5448 &w
	str x2, [x0, #8]                             // 5452 argument w
	add x3, x28, #1, lsl #12                     // 5456
	add x3, x3, #768                             // 5460 &A
	str x3, [x0, #16]                            // 5464 argument A
	add x4, x28, #5, lsl #12                     // 5468
	add x4, x4, #1920                            // 5472 &z
	str x4, [x0, #24]                            // 5476 argument z
	add x5, x28, #5, lsl #12                     // 5480
	add x5, x5, #896                             // 5484 &c
	str x5, [x0, #32]                            // 5488 argument c
	add x28, x28, #8, lsl #12                    // 5492
	add x28, x28, #2688                          // 5496
	bl m_fback                                   // 5500
	sub x28, x28, #8, lsl #12                    // 5504
	sub x28, x28, #2688                          // 5508
	// for (uint64_t n = 0; n < 1024; n++) {
	mov x27, #0                                  // 5512
	mov x26, #44                                 // 5516
	add x25, x28, #3840                          // 5520 &h
	add x24, x28, #6, lsl #12                    // 5524
	add x24, x24, #1920                          // 5528 &t
	mov x23, #59392                              // 5532
	movk x23, #2, lsl #16                        // 5536
	mov x22, #11275                              // 5540
	add x21, x28, #7, lsl #12                    // 5544
	add x21, x21, #1920                          // 5548 &w
.L5552:
	//   uint32_t use_hint_r = p_use_hint(h[n], w[n]);   [n=x27]
	ldrb w0, [x25, x27]                          // 5552 h
	ldr w1, [x21, x27, lsl #2]                   // 5556 w
	//     use_hint: uint32_t u = p_top(r);   [r=x1]
	//       top: return (((a + 127) >> 7) * 11275 + 8388608) >> 24;   [a=x1]
	add w2, w1, #127                             // 5560
	lsr w2, w2, #7                               // 5564
	mul w2, w2, w22                              // 5568
	add w2, w2, #2048, lsl #12                   // 5572
	lsr w2, w2, #24                              // 5576
	//     use_hint: if (h == 1) {   [h=x0]
	cmp x0, #1                                   // 5580
	b.ne .L5616                                  // 5584
	//       use_hint: if (u * 190464 < r) {   [u=x2 r=x1]
	mul w0, w2, w23                              // 5588
	cmp x0, x1                                   // 5592
	b.hs .L5608                                  // 5596
	//         use_hint: u += 1;   [u=x2]
	add w0, w2, #1                               // 5600
	b .L5612                                     // 5604
.L5608:
	//       use_hint: } else {
	//         use_hint: u += 43;   [u=x2]
	add w0, w2, #43                              // 5608
.L5612:
	mov x2, x0                                   // 5612
.L5616:
	//     use_hint: return u % 44;   [u=x2]
	udiv x0, x2, x26                             // 5616
	mul x0, x0, x26                              // 5620
	sub x0, x2, x0                               // 5624
	//   t[n] = use_hint_r;   [n=x27 use_hint_r=x0]
	str w0, [x24, x27, lsl #2]                   // 5628 t
	// }   [n=x27]
	add x27, x27, #1                             // 5632
	cmp x27, #1024                               // 5636
	b.lo .L5552                                  // 5640
	// p_pack(6, b, 768, t, 1024);
	add x0, x28, #8, lsl #12                     // 5644
	add x0, x0, #2688                            // 5648 &next frame
	str x24, [x0, #32]                           // 5652 argument a
	ldr x1, [x28]                                // 5656 io
	str x1, [x0]                                 // 5660 argument io
	mov x2, #6                                   // 5664
	str x2, [x0, #8]                             // 5668 argument c
	add x3, x28, #8, lsl #12                     // 5672
	add x3, x3, #1920                            // 5676 &b
	str x3, [x0, #16]                            // 5680 argument o
	mov x4, #768                                 // 5684
	str x4, [x0, #24]                            // 5688 argument o_len
	mov x5, #1024                                // 5692
	str x5, [x0, #40]                            // 5696 argument a_len
	add x28, x28, #8, lsl #12                    // 5700
	add x28, x28, #2688                          // 5704
	bl m_pack                                    // 5708
	sub x28, x28, #8, lsl #12                    // 5712
	sub x28, x28, #2688                          // 5716
	// p_shake256_2(mu, 64, b, 768, tr, 32);
	add x0, x28, #8, lsl #12                     // 5720
	add x0, x0, #2688                            // 5724 &next frame
	ldr x1, [x28]                                // 5728 io
	str x1, [x0]                                 // 5732 argument io
	add x2, x28, #5, lsl #12                     // 5736
	add x2, x2, #832                             // 5740 &mu
	str x2, [x0, #8]                             // 5744 argument m0
	mov x3, #64                                  // 5748
	str x3, [x0, #16]                            // 5752 argument m0_len
	add x4, x28, #8, lsl #12                     // 5756
	add x4, x4, #1920                            // 5760 &b
	str x4, [x0, #24]                            // 5764 argument m1
	mov x5, #768                                 // 5768
	str x5, [x0, #32]                            // 5772 argument m1_len
	add x6, x28, #5, lsl #12                     // 5776
	add x6, x6, #768                             // 5780 &tr
	str x6, [x0, #40]                            // 5784 argument out
	mov x7, #32                                  // 5788
	str x7, [x0, #48]                            // 5792 argument out_len
	add x28, x28, #8, lsl #12                    // 5796
	add x28, x28, #2688                          // 5800
	bl m_shake256_2                              // 5804
	sub x28, x28, #8, lsl #12                    // 5808
	sub x28, x28, #2688                          // 5812
	// uint64_t same_r = p_same(tr, 32, sig, 32);
	add x0, x28, #8, lsl #12                     // 5816
	add x0, x0, #2688                            // 5820 &next frame
	ldr x1, [x28]                                // 5824 io
	str x1, [x0]                                 // 5828 argument io
	add x2, x28, #5, lsl #12                     // 5832
	add x2, x2, #768                             // 5836 &tr
	str x2, [x0, #8]                             // 5840 argument a
	mov x3, #32                                  // 5844
	str x3, [x0, #16]                            // 5848 argument a_len
	add x4, x28, #1408                           // 5852 &sig
	str x4, [x0, #24]                            // 5856 argument b
	str x3, [x0, #32]                            // 5860 argument b_len
	add x28, x28, #8, lsl #12                    // 5864
	add x28, x28, #2688                          // 5868
	bl m_same                                    // 5872
	sub x28, x28, #8, lsl #12                    // 5876
	sub x28, x28, #2688                          // 5880
	// uint8_t same_r_2 = (uint8_t)same_r;   [same_r=x0]
	// out[0] = same_r_2;   [same_r_2=x0]
	strb w0, [x28, #80]                          // 5884 out
	// io->reply(io->ctx, out, 1, out, 0);
	add x0, x28, #8, lsl #12                     // 5888
	add x0, x0, #2688                            // 5892 &next frame
	ldr x1, [x28]                                // 5896 io
	str x1, [x0]                                 // 5900 argument io
	add x1, x28, #80                             // 5904 &out
	str x1, [x0, #8]                             // 5908 argument p
	mov x2, #1                                   // 5912
	str x2, [x0, #16]                            // 5916 argument len
	str x1, [x0, #24]                            // 5920 argument q
	mov x3, #0                                   // 5924
	str x3, [x0, #32]                            // 5928 argument q_len
	add x28, x28, #8, lsl #12                    // 5932
	add x28, x28, #2688                          // 5936
	bl m_out2                                    // 5940
	sub x28, x28, #8, lsl #12                    // 5944
	sub x28, x28, #2688                          // 5948
	mov x0, #0                                   // 5952
	ldr x30, [sp], #16                           // 5956
	ret                                          // 5960
	.fill 4, 1, 0

// same(const uint8_t *a, uint64_t a_len, const uint8_t *b, uint64_t b_len)
// frame of 48 bytes at x28: arguments and saved values from 0
m_same:
	str x30, [sp, #-16]!                         // 5968
	// uint8_t d = 0;
	// for (uint64_t i = 0; i < a_len; i++) {
	mov x0, #0                                   // 5972
	ldr x1, [x28, #16]                           // 5976 a_len
	cmp x1, #0                                   // 5980
	b.ls .L6036                                  // 5984
	mov x27, x0                                  // 5988
	ldr x26, [x28, #8]                           // 5992 a
	ldr x25, [x28, #24]                          // 5996 b
.L6000:
	//   d |= (uint8_t)(a[i] ^ b[i]);   [a=x26 i=x27 b=x25 d=x0]
	ldr b16, [x26, x27]                          // 6000 a
	mov x2, v16.d[0]                             // 6004
	ldr b16, [x25, x27]                          // 6008 b
	mov x3, v16.d[0]                             // 6012
	eor w2, w2, w3                               // 6016
	orr w0, w0, w2                               // 6020
	// }   [i=x27]
	add x27, x27, #1                             // 6024
	cmp x27, x1                                  // 6028
	b.lo .L6000                                  // 6032
.L6036:
	// return (uint8_t)ct_eq32(d, 0);   [d=x0]
	cmp x0, #0                                   // 6036
	cset w0, eq                                  // 6040
	ldr x30, [sp], #16                           // 6044
	ret                                          // 6048
	.fill 12, 1, 0

// fback(uint32_t w[restrict 1024], const uint32_t A[4096], const uint32_t z[1024], const uint32_t c[256], const uint32_t t[1024])
// frame of 5168 bytes at x28: arguments and saved values from 0, y from 48, u from 4144
m_fback:
	str x30, [sp, #-16]!                         // 6064
	eor v0.16b, v0.16b, v0.16b                   // 6068
	add x0, x28, #48                             // 6072 &y
	add x1, x28, #1, lsl #12                     // 6076
	add x1, x1, #1072                            // 6080 &next frame
.L6084:
	str q0, [x0]                                 // 6084 zeros
	add x0, x0, #16                              // 6088
	cmp x0, x1                                   // 6092
	b.lo .L6084                                  // 6096
	// p_vcopy(y, 1024, z, 1024);
	ldr x0, [x28]                                // 6100 io
	str x0, [x28, #5168]                         // 6104 argument io
	add x2, x28, #48                             // 6108 &y
	str x2, [x28, #5176]                         // 6112 argument a
	mov x3, #1024                                // 6116
	str x3, [x28, #5184]                         // 6120 argument a_len
	ldr x4, [x28, #24]                           // 6124 z
	str x4, [x28, #5192]                         // 6128 argument b
	str x3, [x28, #5200]                         // 6132 argument b_len
	add x28, x28, #1, lsl #12                    // 6136
	add x28, x28, #1072                          // 6140
	bl m_vcopy                                   // 6144
	sub x28, x28, #1, lsl #12                    // 6148
	sub x28, x28, #1072                          // 6152
	// for (uint64_t i = 0; i < 4; i++) {
	mov x27, #0                                  // 6156
	ldr x26, [x28]                               // 6160 io
.L6164:
	//   p_forth(y + 256 * i);   [i=x27 io=x26]
	mov x0, #256                                 // 6164
	mul x1, x0, x27                              // 6168
	add x2, x28, #48                             // 6172 &y
	add x1, x2, x1, lsl #2                       // 6176 &y
	str x27, [x28, #24]                          // 6180 i
	str x26, [x28, #5168]                        // 6184 argument io
	str x1, [x28, #5176]                         // 6188 argument a
	add x28, x28, #1, lsl #12                    // 6192
	add x28, x28, #1072                          // 6196
	bl m_forth                                   // 6200
	sub x28, x28, #1, lsl #12                    // 6204
	sub x28, x28, #1072                          // 6208
	// }
	ldr x0, [x28, #24]                           // 6212 i
	add x27, x0, #1                              // 6216
	ldr x26, [x28]                               // 6220 io
	cmp x27, #4                                  // 6224
	b.lo .L6164                                  // 6228
	// for (uint64_t r = 0; r < 4; r++) {
	mov x27, #0                                  // 6232
	ldr x25, [x28, #40]                          // 6236 t
.L6240:
	//   p_vcopy(u, 256, t + 256 * r, 256);   [r=x27 t=x25 io=x26]
	mov x0, #256                                 // 6240
	mul x1, x0, x27                              // 6244
	add x1, x25, x1, lsl #2                      // 6248
	str x27, [x28, #24]                          // 6252 r
	str x26, [x28, #5168]                        // 6256 argument io
	str x0, [x28, #5184]                         // 6260 argument a_len
	str x1, [x28, #5192]                         // 6264 argument b
	str x0, [x28, #5200]                         // 6268 argument b_len
	add x1, x28, #1, lsl #12                     // 6272
	add x1, x1, #48                              // 6276 &u
	str x1, [x28, #5176]                         // 6280 argument a
	add x28, x28, #1, lsl #12                    // 6284
	add x28, x28, #1072                          // 6288
	bl m_vcopy                                   // 6292
	sub x28, x28, #1, lsl #12                    // 6296
	sub x28, x28, #1072                          // 6300
	//   p_forth(u);
	ldr x0, [x28]                                // 6304 io
	str x0, [x28, #5168]                         // 6308 argument io
	add x1, x28, #1, lsl #12                     // 6312
	add x1, x1, #48                              // 6316 &u
	str x1, [x28, #5176]                         // 6320 argument a
	add x28, x28, #1, lsl #12                    // 6324
	add x28, x28, #1072                          // 6328
	bl m_forth                                   // 6332
	sub x28, x28, #1, lsl #12                    // 6336
	sub x28, x28, #1072                          // 6340
	//   p_frow(w + 256 * r, A + 1024 * r, y);
	mov x0, #256                                 // 6344
	ldr x1, [x28, #24]                           // 6348 r
	mul x2, x0, x1                               // 6352
	ldr x3, [x28, #8]                            // 6356 w
	add x2, x3, x2, lsl #2                       // 6360
	mov x4, #1024                                // 6364
	mul x5, x4, x1                               // 6368
	ldr x6, [x28, #16]                           // 6372 A
	add x5, x6, x5, lsl #2                       // 6376
	str x2, [x28, #5176]                         // 6380 argument w
	str x5, [x28, #5184]                         // 6384 argument A
	ldr x2, [x28]                                // 6388 io
	str x2, [x28, #5168]                         // 6392 argument io
	add x5, x28, #48                             // 6396 &y
	str x5, [x28, #5192]                         // 6400 argument y
	add x28, x28, #1, lsl #12                    // 6404
	add x28, x28, #1072                          // 6408
	bl m_frow                                    // 6412
	sub x28, x28, #1, lsl #12                    // 6416
	sub x28, x28, #1072                          // 6420
	//   for (uint64_t j = 0; j < 256; j++) {
	mov x26, #0                                  // 6424
	ldr x27, [x28, #24]                          // 6428 r
	ldr x25, [x28, #8]                           // 6432 w
	ldr x24, [x28, #32]                          // 6436 c
	mov x23, #256                                // 6440
	mov x22, #57345                              // 6444
	movk x22, #127, lsl #16                      // 6448
	mov x21, #57343                              // 6452
	movk x21, #64639, lsl #16                    // 6456
	add x20, x28, #1, lsl #12                    // 6460
	add x20, x20, #48                            // 6464 &u
	mov x19, #65024                              // 6468
	movk x19, #63, lsl #16                       // 6472
	mov x17, #49154                              // 6476
	movk x17, #255, lsl #16                      // 6480
.L6484:
	//     uint32_t mont_r = p_mont((uint64_t)c[j] * u[j]);   [c=x24 j=x26]
	ldr s16, [x24, x26, lsl #2]                  // 6484 c
	mov x0, v16.d[0]                             // 6488
	ldr s16, [x20, x26, lsl #2]                  // 6492 u
	mov x1, v16.d[0]                             // 6496
	mul x0, x0, x1                               // 6500
	//       mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x0]
	mov w1, w0                                   // 6504
	mul w1, w1, w21                              // 6508
	//       mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x1 p=x0]
	mul x1, x1, x22                              // 6512
	add x0, x0, x1                               // 6516
	lsr x0, x0, #32                              // 6520
	//     uint32_t x = w[256 * r + j] + 16760834 - mont_r;   [r=x27 j=x26 w=x25 mont_r=x0]
	mul x1, x23, x27                             // 6524
	add x1, x1, x26                              // 6528
	ldr s16, [x25, x1, lsl #2]                   // 6532 w
	mov x1, v16.d[0]                             // 6536
	add w1, w1, w17                              // 6540
	sub w0, w1, w0                               // 6544
	//     uint32_t mont_r_2 = p_mont((uint64_t)4193792 * x);   [x=x0]
	mul x0, x19, x0                              // 6548
	//       mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x0]
	mov w1, w0                                   // 6552
	mul w1, w1, w21                              // 6556
	//       mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x1 p=x0]
	mul x1, x1, x22                              // 6560
	add x0, x0, x1                               // 6564
	lsr x0, x0, #32                              // 6568
	//     w[256 * r + j] = mont_r_2;   [r=x27 j=x26 w=x25 mont_r_2=x0]
	mul x1, x23, x27                             // 6572
	add x1, x1, x26                              // 6576
	str w0, [x25, x1, lsl #2]                    // 6580 w
	//   }   [j=x26]
	add x26, x26, #1                             // 6584
	cmp x26, #256                                // 6588
	b.lo .L6484                                  // 6592
	//   p_backward(w + 256 * r);   [r=x27 w=x25]
	mul x0, x23, x27                             // 6596
	add x0, x25, x0, lsl #2                      // 6600
	str x0, [x28, #5176]                         // 6604 argument a
	ldr x0, [x28]                                // 6608 io
	str x0, [x28, #5168]                         // 6612 argument io
	add x28, x28, #1, lsl #12                    // 6616
	add x28, x28, #1072                          // 6620
	bl m_backward                                // 6624
	sub x28, x28, #1, lsl #12                    // 6628
	sub x28, x28, #1072                          // 6632
	// }
	ldr x0, [x28, #24]                           // 6636 r
	add x27, x0, #1                              // 6640
	ldr x26, [x28]                               // 6644 io
	ldr x25, [x28, #40]                          // 6648 t
	cmp x27, #4                                  // 6652
	b.lo .L6240                                  // 6656
	mov x0, #0                                   // 6660
	ldr x30, [sp], #16                           // 6664
	ret                                          // 6668
	.fill 16, 1, 0

// unpack10(uint32_t *restrict a, uint64_t a_len, const uint8_t *o, uint64_t o_len)
// frame of 48 bytes at x28: arguments and saved values from 0
m_unpack10:
	str x30, [sp, #-16]!                         // 6688
	// for (uint64_t i = 0, i_end = a_len >> 2; i < i_end; i++) {
	ldr x0, [x28, #16]                           // 6692 a_len
	lsr x0, x0, #2                               // 6696
	cmp x0, #0                                   // 6700
	b.ls .L6844                                  // 6704
	mov x27, #0                                  // 6708
	ldr x26, [x28, #8]                           // 6712 a
	ldr x25, [x28, #24]                          // 6716 o
	mov x24, #4                                  // 6720
	mov x23, #5                                  // 6724
.L6728:
	//   uint32_t x = p_load32(o + 5 * i);   [i=x27 o=x25]
	mul x1, x23, x27                             // 6728
	add x1, x25, x1                              // 6732
	//     load32: return s[0] + ((uint32_t)s[1] << 8) + ((uint32_t)s[2] << 16) + ((uint32_t)s[3] << 24);
	ldr s16, [x1]                                // 6736
	mov x1, v16.d[0]                             // 6740
	//   a[4 * i] = x & 0x3ff;   [i=x27 x=x1 a=x26]
	mul x2, x24, x27                             // 6744
	and w3, w1, #0x3ff                           // 6748
	str w3, [x26, x2, lsl #2]                    // 6752 a
	//   a[4 * i + 1] = (x >> 10) & 0x3ff;   [i=x27 x=x1 a=x26]
	mul x2, x24, x27                             // 6756
	lsr w3, w1, #10                              // 6760
	and w3, w3, #0x3ff                           // 6764
	add x4, x26, #4                              // 6768
	str w3, [x4, x2, lsl #2]                     // 6772
	//   a[4 * i + 2] = (x >> 20) & 0x3ff;   [i=x27 x=x1 a=x26]
	mul x2, x24, x27                             // 6776
	lsr w1, w1, #20                              // 6780
	and w1, w1, #0x3ff                           // 6784
	add x3, x26, #8                              // 6788
	str w1, [x3, x2, lsl #2]                     // 6792
	//   uint32_t load32_r = p_load32(o + (5 * i + 1));   [i=x27 o=x25]
	mul x1, x23, x27                             // 6796
	add x2, x25, #1                              // 6800
	add x1, x2, x1                               // 6804
	//     load32: return s[0] + ((uint32_t)s[1] << 8) + ((uint32_t)s[2] << 16) + ((uint32_t)s[3] << 24);
	ldr s16, [x1]                                // 6808
	mov x1, v16.d[0]                             // 6812
	//   a[4 * i + 3] = load32_r >> 22;   [i=x27 load32_r=x1 a=x26]
	mul x2, x24, x27                             // 6816
	lsr w1, w1, #22                              // 6820
	add x3, x26, #12                             // 6824
	str w1, [x3, x2, lsl #2]                     // 6828
	// }   [i=x27 i_end=x0]
	add x27, x27, #1                             // 6832
	cmp x27, x0                                  // 6836
	b.lo .L6728                                  // 6840
.L6844:
	mov x0, #0                                   // 6844
	ldr x30, [sp], #16                           // 6848
	ret                                          // 6852
	.fill 8, 1, 0

// vin(uint32_t lo, uint32_t hi, const uint32_t *a, uint64_t a_len)
// frame of 48 bytes at x28: arguments and saved values from 0
m_vin:
	str x30, [sp, #-16]!                         // 6864
	// uint64_t ok = 1;
	// for (uint64_t i = 0; i < a_len; i++) {
	mov x0, #1                                   // 6868
	ldr x1, [x28, #32]                           // 6872 a_len
	cmp x1, #0                                   // 6876
	b.ls .L6964                                  // 6880
	str x0, [x28]                                // 6884 =1
	mov x27, #0                                  // 6888
	ldr x26, [x28, #8]                           // 6892 lo
	ldr x25, [x28, #16]                          // 6896 hi
	ldr x24, [x28, #24]                          // 6900 a
.L6904:
	//   if (a[i] < lo || hi <= a[i]) {   [a=x24 i=x27 lo=x26 hi=x25]
	ldr w0, [x24, x27, lsl #2]                   // 6904 a
	cmp x0, x26                                  // 6908
	cset w0, lo                                  // 6912
	ldr w2, [x24, x27, lsl #2]                   // 6916 a
	cmp x25, x2                                  // 6920
	cset w2, ls                                  // 6924
	orr w0, w0, w2                               // 6928
	cmp x0, #0                                   // 6932
	b.eq .L6948                                  // 6936
	//     ok = 0;
	mov x0, #0                                   // 6940
	str x0, [x28]                                // 6944 =0
.L6948:
	// }   [i=x27]
	add x27, x27, #1                             // 6948
	cmp x27, x1                                  // 6952
	b.lo .L6904                                  // 6956
	ldr x0, [x28]                                // 6960 ok
.L6964:
	// return ok;
	ldr x30, [sp], #16                           // 6964
	ret                                          // 6968
	.fill 4, 1, 0

// unhint(uint8_t h[restrict 1024], const uint8_t y[84])
// frame of 32 bytes at x28: arguments and saved values from 0
m_unhint:
	str x30, [sp, #-16]!                         // 6976
	// p_bzero(h, 1024);
	ldr x0, [x28]                                // 6980 io
	str x0, [x28, #32]                           // 6984 argument io
	ldr x0, [x28, #8]                            // 6988 h
	str x0, [x28, #40]                           // 6992 argument a
	mov x1, #1024                                // 6996
	str x1, [x28, #48]                           // 7000 argument a_len
	add x28, x28, #32                            // 7004
	bl m_bzero                                   // 7008
	sub x28, x28, #32                            // 7012
	// uint64_t ok = 1;
	// uint64_t a = 0;
	// for (uint64_t i = 0; i < 4; i++) {
	mov x27, #1                                  // 7016
	mov x26, #0                                  // 7020
	mov x25, x26                                 // 7024
	ldr x24, [x28, #8]                           // 7028 h
	ldr x23, [x28, #16]                          // 7032 y
	mov x22, #256                                // 7036
	mov x21, x27                                 // 7040
.L7044:
	//   uint64_t e = y[80 + i];   [y=x23 i=x25]
	add x0, x23, #80                             // 7044
	ldrb w0, [x0, x25]                           // 7048
	//   if (e < a || 80 < e) {   [e=x0 a=x26]
	cmp x0, x26                                  // 7052
	cset w1, lo                                  // 7056
	cmp x0, #80                                  // 7060
	cset w2, hi                                  // 7064
	orr w1, w1, w2                               // 7068
	cmp x1, #0                                   // 7072
	b.eq .L7084                                  // 7076
	//     ok = 0;
	mov x27, #0                                  // 7080
.L7084:
	//   if (ok == 1) {   [ok=x27]
	cmp x27, #1                                  // 7084
	b.ne .L7168                                  // 7088
	//     for (uint64_t j = a, j_end = e; j < j_end; j++) {   [e=x0 a=x26]
	cmp x26, x0                                  // 7092
	b.hs .L7164                                  // 7096
	mov x20, x26                                 // 7100
.L7104:
	//       if (a < j) {   [a=x20 j=x26]
	cmp x20, x26                                 // 7104
	b.hs .L7136                                  // 7108
	//         if (y[j] <= y[j - 1]) {   [y=x23 j=x26]
	ldrb w1, [x23, x26]                          // 7112 y
	sub x2, x26, #1                              // 7116
	ldrb w2, [x23, x2]                           // 7120 y
	cmp x1, x2                                   // 7124
	b.hi .L7136                                  // 7128
	//           ok = 0;
	mov x27, #0                                  // 7132
.L7136:
	//       h[256 * i + y[j]] = 1;   [i=x25 y=x23 j=x26 h=x24]
	mul x1, x22, x25                             // 7136
	ldrb w2, [x23, x26]                          // 7140 y
	add x1, x1, x2                               // 7144
	strb w21, [x24, x1]                          // 7148 h
	//     }   [j=x26 j_end=x0]
	add x26, x26, #1                             // 7152
	cmp x26, x0                                  // 7156
	b.lo .L7104                                  // 7160
.L7164:
	//     a = e;   [e=x0]
	mov x26, x0                                  // 7164
.L7168:
	// }   [i=x25]
	add x25, x25, #1                             // 7168
	cmp x25, #4                                  // 7172
	b.lo .L7044                                  // 7176
	// for (uint64_t j = a; j < 80; j++) {   [a=x26]
	cmp x26, #80                                 // 7180
	b.hs .L7216                                  // 7184
.L7188:
	//   if (y[j] != 0) {   [y=x23 j=x26]
	ldrb w0, [x23, x26]                          // 7188 y
	cmp x0, #0                                   // 7192
	b.eq .L7204                                  // 7196
	//     ok = 0;
	mov x27, #0                                  // 7200
.L7204:
	// }   [j=x26]
	add x26, x26, #1                             // 7204
	cmp x26, #80                                 // 7208
	b.lo .L7188                                  // 7212
.L7216:
	// return ok;
	mov x0, x27                                  // 7216
	ldr x30, [sp], #16                           // 7220
	ret                                          // 7224
	.fill 4, 1, 0

// signing(const mldsa_io *io, uint64_t quick, uint8_t sig[2420], const uint8_t sk[2560], const uint8_t mu[64], const uint8_t rnd[32])
// frame of 24720 bytes at x28: arguments and saved values from 0, rho from 48, seed from 80, A from 144, s from 16528, t from 20624
m_signing:
	str x30, [sp, #-16]!                         // 7232
	eor v0.16b, v0.16b, v0.16b                   // 7236
	add x0, x28, #48                             // 7240 &rho
	add x1, x28, #6, lsl #12                     // 7244
	add x1, x1, #144                             // 7248 &next frame
.L7252:
	str q0, [x0]                                 // 7252 zeros
	add x0, x0, #16                              // 7256
	cmp x0, x1                                   // 7260
	b.lo .L7252                                  // 7264
	// reveal(io, rho, sk, 32);
	mov x27, #0                                  // 7268
	ldr x26, [x28, #24]                          // 7272 sk
	add x25, x28, #48                            // 7276 &rho
.L7280:
	ldr b16, [x26, x27]                          // 7280 sk
	mov x0, v16.d[0]                             // 7284
	strb w0, [x25, x27]                          // 7288 rho
	add x27, x27, #1                             // 7292
	cmp x27, #32                                 // 7296
	b.lo .L7280                                  // 7300
	str x25, [x28, #24728]                       // 7304 argument p
	ldr x0, [x28]                                // 7308 io
	str x0, [x28, #24720]                        // 7312 argument io
	mov x1, #32                                  // 7316
	str x1, [x28, #24736]                        // 7320 argument len
	mov x2, #1                                   // 7324
	str x2, [x28, #24744]                        // 7328 argument word
	add x28, x28, #6, lsl #12                    // 7332
	add x28, x28, #144                           // 7336
	bl m_out1                                    // 7340
	sub x28, x28, #6, lsl #12                    // 7344
	sub x28, x28, #144                           // 7348
	// uint64_t v = 2;
	// uint64_t ok = p_expand(A, rho);
	ldr x0, [x28]                                // 7352 io
	str x0, [x28, #24720]                        // 7356 argument io
	add x1, x28, #144                            // 7360 &A
	str x1, [x28, #24728]                        // 7364 argument A
	add x2, x28, #48                             // 7368 &rho
	str x2, [x28, #24736]                        // 7372 argument rho
	add x28, x28, #6, lsl #12                    // 7376
	add x28, x28, #144                           // 7380
	bl m_expand                                  // 7384
	sub x28, x28, #6, lsl #12                    // 7388
	sub x28, x28, #144                           // 7392
	// if (ok == 1) {   [ok=x0]
	mov x1, #2                                   // 7396
	cmp x0, #1                                   // 7400
	b.ne .L7980                                  // 7404
	//   p_shake256_3(sk + 32, 32, rnd, 32, mu, 64, seed, 64);
	ldr x0, [x28, #24]                           // 7408 sk
	add x2, x0, #32                              // 7412
	str x2, [x28, #24728]                        // 7416 argument m0
	ldr x2, [x28]                                // 7420 io
	str x2, [x28, #24720]                        // 7424 argument io
	mov x3, #32                                  // 7428
	str x3, [x28, #24736]                        // 7432 argument m0_len
	ldr x4, [x28, #40]                           // 7436 rnd
	str x4, [x28, #24744]                        // 7440 argument m1
	str x3, [x28, #24752]                        // 7444 argument m1_len
	ldr x4, [x28, #32]                           // 7448 mu
	str x4, [x28, #24760]                        // 7452 argument m2
	mov x5, #64                                  // 7456
	str x5, [x28, #24768]                        // 7460 argument m2_len
	add x6, x28, #80                             // 7464 &seed
	str x6, [x28, #24776]                        // 7468 argument out
	str x5, [x28, #24784]                        // 7472 argument out_len
	add x28, x28, #6, lsl #12                    // 7476
	add x28, x28, #144                           // 7480
	bl m_shake256_3                              // 7484
	sub x28, x28, #6, lsl #12                    // 7488
	sub x28, x28, #144                           // 7492
	//   p_secrets(s, sk + 128);
	ldr x0, [x28, #24]                           // 7496 sk
	add x1, x0, #128                             // 7500
	str x1, [x28, #24736]                        // 7504 argument x
	ldr x1, [x28]                                // 7508 io
	str x1, [x28, #24720]                        // 7512 argument io
	add x2, x28, #4, lsl #12                     // 7516
	add x2, x2, #144                             // 7520 &s
	str x2, [x28, #24728]                        // 7524 argument s
	add x28, x28, #6, lsl #12                    // 7528
	add x28, x28, #144                           // 7532
	bl m_secrets                                 // 7536
	sub x28, x28, #6, lsl #12                    // 7540
	sub x28, x28, #144                           // 7544
	//   p_unpack13(t, 1024, sk + 896, 1664);
	ldr x0, [x28, #24]                           // 7548 sk
	add x0, x0, #896                             // 7552
	str x0, [x28, #24744]                        // 7556 argument o
	ldr x0, [x28]                                // 7560 io
	str x0, [x28, #24720]                        // 7564 argument io
	add x1, x28, #5, lsl #12                     // 7568
	add x1, x1, #144                             // 7572 &t
	str x1, [x28, #24728]                        // 7576 argument a
	mov x2, #1024                                // 7580
	str x2, [x28, #24736]                        // 7584 argument a_len
	mov x3, #1664                                // 7588
	str x3, [x28, #24752]                        // 7592 argument o_len
	add x28, x28, #6, lsl #12                    // 7596
	add x28, x28, #144                           // 7600
	bl m_unpack13                                // 7604
	sub x28, x28, #6, lsl #12                    // 7608
	sub x28, x28, #144                           // 7612
	//   p_ffrom(4096, t, 1024);
	ldr x0, [x28]                                // 7616 io
	str x0, [x28, #24720]                        // 7620 argument io
	mov x1, #4096                                // 7624
	str x1, [x28, #24728]                        // 7628 argument x
	add x2, x28, #5, lsl #12                     // 7632
	add x2, x2, #144                             // 7636 &t
	str x2, [x28, #24736]                        // 7640 argument a
	mov x3, #1024                                // 7644
	str x3, [x28, #24744]                        // 7648 argument a_len
	add x28, x28, #6, lsl #12                    // 7652
	add x28, x28, #144                           // 7656
	bl m_ffrom                                   // 7660
	sub x28, x28, #6, lsl #12                    // 7664
	sub x28, x28, #144                           // 7668
	//   p_fntts(t, 1024);
	ldr x0, [x28]                                // 7672 io
	str x0, [x28, #24720]                        // 7676 argument io
	add x1, x28, #5, lsl #12                     // 7680
	add x1, x1, #144                             // 7684 &t
	str x1, [x28, #24728]                        // 7688 argument a
	mov x2, #1024                                // 7692
	str x2, [x28, #24736]                        // 7696 argument a_len
	add x28, x28, #6, lsl #12                    // 7700
	add x28, x28, #144                           // 7704
	bl m_fntts                                   // 7708
	sub x28, x28, #6, lsl #12                    // 7712
	sub x28, x28, #144                           // 7716
	//   v = 0;
	//   for (uint64_t i = 0; i < 1024; i++) {
	mov x27, #0                                  // 7720
	mov x26, x27                                 // 7724
	ldr x25, [x28]                               // 7728 io
	ldr x24, [x28, #8]                           // 7732 quick
	ldr x23, [x28, #16]                          // 7736 sig
	ldr x22, [x28, #32]                          // 7740 mu
.L7744:
	//     if (v == 0) {   [v=x27]
	cmp x27, #0                                  // 7744
	b.ne .L7964                                  // 7748
	//       if (quick == 1) {   [quick=x24]
	cmp x24, #1                                  // 7752
	b.ne .L7852                                  // 7756
	//         v = p_quick_pass(io, 4 * i, sig, A, s, t, mu, seed);   [i=x26 sig=x23 mu=x22 io=x25]
	mov x0, #4                                   // 7760
	mul x1, x0, x26                              // 7764
	str x26, [x28, #24]                          // 7768 i
	str x25, [x28, #24720]                       // 7772 argument io
	str x1, [x28, #24728]                        // 7776 argument k
	str x23, [x28, #24736]                       // 7780 argument sig
	str x22, [x28, #24768]                       // 7784 argument mu
	add x1, x28, #144                            // 7788 &A
	str x1, [x28, #24744]                        // 7792 argument A
	add x2, x28, #4, lsl #12                     // 7796
	add x2, x2, #144                             // 7800 &s
	str x2, [x28, #24752]                        // 7804 argument s
	add x3, x28, #5, lsl #12                     // 7808
	add x3, x3, #144                             // 7812 &t
	str x3, [x28, #24760]                        // 7816 argument t
	add x4, x28, #80                             // 7820 &seed
	str x4, [x28, #24776]                        // 7824 argument rho
	add x28, x28, #6, lsl #12                    // 7828
	add x28, x28, #144                           // 7832
	bl m_quick_pass                              // 7836
	sub x28, x28, #6, lsl #12                    // 7840
	sub x28, x28, #144                           // 7844
	b .L7940                                     // 7848
.L7852:
	//       } else {
	//         v = p_quiet_pass(io, 4 * i, sig, A, s, t, mu, seed);   [i=x26 sig=x23 mu=x22 io=x25]
	mov x0, #4                                   // 7852
	mul x1, x0, x26                              // 7856
	str x26, [x28, #24]                          // 7860 i
	str x25, [x28, #24720]                       // 7864 argument io
	str x1, [x28, #24728]                        // 7868 argument k
	str x23, [x28, #24736]                       // 7872 argument sig
	str x22, [x28, #24768]                       // 7876 argument mu
	add x1, x28, #144                            // 7880 &A
	str x1, [x28, #24744]                        // 7884 argument A
	add x2, x28, #4, lsl #12                     // 7888
	add x2, x2, #144                             // 7892 &s
	str x2, [x28, #24752]                        // 7896 argument s
	add x3, x28, #5, lsl #12                     // 7900
	add x3, x3, #144                             // 7904 &t
	str x3, [x28, #24760]                        // 7908 argument t
	add x4, x28, #80                             // 7912 &seed
	str x4, [x28, #24776]                        // 7916 argument rho
	add x28, x28, #6, lsl #12                    // 7920
	add x28, x28, #144                           // 7924
	bl m_quiet_pass                              // 7928
	sub x28, x28, #6, lsl #12                    // 7932
	sub x28, x28, #144                           // 7936
.L7940:
	ldr x25, [x28]                               // 7940 io
	ldr x24, [x28, #8]                           // 7944 quick
	mov x27, x0                                  // 7948
	ldr x23, [x28, #16]                          // 7952 sig
	ldr x22, [x28, #32]                          // 7956 mu
	ldr x26, [x28, #24]                          // 7960 i
.L7964:
	//   }   [i=x26]
	add x26, x26, #1                             // 7964
	cmp x26, #1024                               // 7968
	b.lo .L7744                                  // 7972
	mov x1, x27                                  // 7976
.L7980:
	// return v & 1;   [v=x1]
	and x0, x1, #0x1                             // 7980
	ldr x30, [sp], #16                           // 7984
	ret                                          // 7988
	.fill 8, 1, 0

// quiet_pass(const mldsa_io *io, uint64_t k, uint8_t sig[2420], const uint32_t A[4096], const uint32_t s[1024], const uint32_t t[1024], const uint8_t mu[64], const uint8_t rho[64])
// frame of 14448 bytes at x28: arguments and saved values from 0, scratch from 64, ct from 80, c from 112, z from 1136, w from 5232, h from 9328, p from 10352
m_quiet_pass:
	str x30, [sp, #-16]!                         // 8000
	eor v0.16b, v0.16b, v0.16b                   // 8004
	add x0, x28, #64                             // 8008 &scratch
	add x1, x28, #3, lsl #12                     // 8012
	add x1, x1, #2160                            // 8016 &next frame
.L8020:
	str q0, [x0]                                 // 8020 zeros
	add x0, x0, #16                              // 8024
	cmp x0, x1                                   // 8028
	b.lo .L8020                                  // 8032
	// p_commit_to(k, ct, z, w, A, mu, rho);
	ldr x0, [x28]                                // 8036 io
	str x0, [x28, #14448]                        // 8040 argument io
	ldr x2, [x28, #8]                            // 8044 k
	str x2, [x28, #14456]                        // 8048 argument k
	add x2, x28, #80                             // 8052 &ct
	str x2, [x28, #14464]                        // 8056 argument ct
	add x3, x28, #1136                           // 8060 &z
	str x3, [x28, #14472]                        // 8064 argument y
	add x4, x28, #1, lsl #12                     // 8068
	add x4, x4, #1136                            // 8072 &w
	str x4, [x28, #14480]                        // 8076 argument w
	ldr x5, [x28, #24]                           // 8080 A
	str x5, [x28, #14488]                        // 8084 argument A
	ldr x5, [x28, #48]                           // 8088 mu
	str x5, [x28, #14496]                        // 8092 argument mu
	ldr x5, [x28, #56]                           // 8096 rho
	str x5, [x28, #14504]                        // 8100 argument rho
	add x28, x28, #3, lsl #12                    // 8104
	add x28, x28, #2160                          // 8108
	bl m_commit_to                               // 8112
	sub x28, x28, #3, lsl #12                    // 8116
	sub x28, x28, #2160                          // 8120
	// uint32_t full = p_hidden_ball(c, ct);
	ldr x0, [x28]                                // 8124 io
	str x0, [x28, #14448]                        // 8128 argument io
	add x1, x28, #112                            // 8132 &c
	str x1, [x28, #14456]                        // 8136 argument c
	add x2, x28, #80                             // 8140 &ct
	str x2, [x28, #14464]                        // 8144 argument ct
	add x28, x28, #3, lsl #12                    // 8148
	add x28, x28, #2160                          // 8152
	bl m_hidden_ball                             // 8156
	sub x28, x28, #3, lsl #12                    // 8160
	sub x28, x28, #2160                          // 8164
	// uint32_t f = p_lows_joint(w, p, s, c);
	str x0, [x28, #8]                            // 8168 full
	ldr x1, [x28]                                // 8172 io
	str x1, [x28, #14448]                        // 8176 argument io
	add x2, x28, #1, lsl #12                     // 8180
	add x2, x2, #1136                            // 8184 &w
	str x2, [x28, #14456]                        // 8188 argument w
	add x3, x28, #2, lsl #12                     // 8192
	add x3, x3, #2160                            // 8196 &p
	str x3, [x28, #14464]                        // 8200 argument v
	ldr x4, [x28, #32]                           // 8204 s
	str x4, [x28, #14472]                        // 8208 argument s
	add x4, x28, #112                            // 8212 &c
	str x4, [x28, #14480]                        // 8216 argument c
	add x28, x28, #3, lsl #12                    // 8220
	add x28, x28, #2160                          // 8224
	bl m_lows_joint                              // 8228
	sub x28, x28, #3, lsl #12                    // 8232
	sub x28, x28, #2160                          // 8236
	// uint32_t g = p_answer_joint(z, p);
	str x0, [x28, #24]                           // 8240 f
	ldr x1, [x28]                                // 8244 io
	str x1, [x28, #14448]                        // 8248 argument io
	add x2, x28, #1136                           // 8252 &z
	str x2, [x28, #14456]                        // 8256 argument z
	add x3, x28, #2, lsl #12                     // 8260
	add x3, x3, #2160                            // 8264 &p
	str x3, [x28, #14464]                        // 8268 argument v
	add x28, x28, #3, lsl #12                    // 8272
	add x28, x28, #2160                          // 8276
	bl m_answer_joint                            // 8280
	sub x28, x28, #3, lsl #12                    // 8284
	sub x28, x28, #2160                          // 8288
	// uint32_t e = p_hinted(h, w, t, c);
	str x0, [x28, #32]                           // 8292 g
	ldr x1, [x28]                                // 8296 io
	str x1, [x28, #14448]                        // 8300 argument io
	add x2, x28, #2, lsl #12                     // 8304
	add x2, x2, #1136                            // 8308 &h
	str x2, [x28, #14456]                        // 8312 argument h
	add x3, x28, #1, lsl #12                     // 8316
	add x3, x3, #1136                            // 8320 &w
	str x3, [x28, #14464]                        // 8324 argument r
	ldr x4, [x28, #40]                           // 8328 t
	str x4, [x28, #14472]                        // 8332 argument t
	add x4, x28, #112                            // 8336 &c
	str x4, [x28, #14480]                        // 8340 argument c
	add x28, x28, #3, lsl #12                    // 8344
	add x28, x28, #2160                          // 8348
	bl m_hinted                                  // 8352
	sub x28, x28, #3, lsl #12                    // 8356
	sub x28, x28, #2160                          // 8360
	// uint32_t u = (full & (1 - (f | g | e))) + 2 * (1 - full);   [e=x0]
	ldr x1, [x28, #24]                           // 8364 f
	ldr x2, [x28, #32]                           // 8368 g
	orr w1, w1, w2                               // 8372
	orr w0, w1, w0                               // 8376
	mov x1, #1                                   // 8380
	sub w0, w1, w0                               // 8384
	ldr x2, [x28, #8]                            // 8388 full
	and w0, w2, w0                               // 8392
	sub w2, w1, w2                               // 8396
	mov x3, #2                                   // 8400
	mul w2, w3, w2                               // 8404
	add w0, w0, w2                               // 8408
	// uint64_t v = (uint64_t)reveal64(io, u);   [u=x0]
	str x0, [x28, #64]                           // 8412 scratch
	ldr x0, [x28]                                // 8416 io
	str x0, [x28, #14448]                        // 8420 argument io
	add x2, x28, #64                             // 8424 &scratch
	str x2, [x28, #14456]                        // 8428 argument p
	mov x4, #8                                   // 8432
	str x4, [x28, #14464]                        // 8436 argument len
	str x4, [x28, #14472]                        // 8440 argument word
	add x28, x28, #3, lsl #12                    // 8444
	add x28, x28, #2160                          // 8448
	bl m_out1                                    // 8452
	sub x28, x28, #3, lsl #12                    // 8456
	sub x28, x28, #2160                          // 8460
	ldr x0, [x28, #64]                           // 8464 scratch
	// if (v == 1) {   [v=x0]
	cmp x0, #1                                   // 8468
	b.ne .L8624                                  // 8472
	//   reveal(io, sig, ct, 32);
	mov x27, #0                                  // 8476
	ldr x26, [x28, #16]                          // 8480 sig
	add x25, x28, #80                            // 8484 &ct
.L8488:
	ldr b16, [x25, x27]                          // 8488 ct
	mov x1, v16.d[0]                             // 8492
	strb w1, [x26, x27]                          // 8496 sig
	add x27, x27, #1                             // 8500
	cmp x27, #32                                 // 8504
	b.lo .L8488                                  // 8508
	str x0, [x28, #8]                            // 8512 v
	str x26, [x28, #14456]                       // 8516 argument p
	ldr x1, [x28]                                // 8520 io
	str x1, [x28, #14448]                        // 8524 argument io
	mov x2, #32                                  // 8528
	str x2, [x28, #14464]                        // 8532 argument len
	mov x3, #1                                   // 8536
	str x3, [x28, #14472]                        // 8540 argument word
	add x28, x28, #3, lsl #12                    // 8544
	add x28, x28, #2160                          // 8548
	bl m_out1                                    // 8552
	sub x28, x28, #3, lsl #12                    // 8556
	sub x28, x28, #2160                          // 8560
	//   p_finish(io, sig, z, h);
	ldr x0, [x28]                                // 8564 io
	str x0, [x28, #14448]                        // 8568 argument io
	ldr x0, [x28, #16]                           // 8572 sig
	str x0, [x28, #14456]                        // 8576 argument sig
	add x0, x28, #1136                           // 8580 &z
	str x0, [x28, #14464]                        // 8584 argument z
	add x1, x28, #2, lsl #12                     // 8588
	add x1, x1, #1136                            // 8592 &h
	str x1, [x28, #14472]                        // 8596 argument h
	add x28, x28, #3, lsl #12                    // 8600
	add x28, x28, #2160                          // 8604
	bl m_finish                                  // 8608
	sub x28, x28, #3, lsl #12                    // 8612
	sub x28, x28, #2160                          // 8616
	ldr x0, [x28, #8]                            // 8620 v
.L8624:
	// return v;
	ldr x30, [sp], #16                           // 8624
	ret                                          // 8628
	.fill 8, 1, 0

// hidden_ball(uint32_t c[restrict 256], const uint8_t ct[32])
// frame of 1456 bytes at x28: arguments and saved values from 0, s from 48, pos from 304, d from 432, r from 944
m_hidden_ball:
	str x30, [sp, #-16]!                         // 8640
	eor v0.16b, v0.16b, v0.16b                   // 8644
	add x0, x28, #48                             // 8648 &s
	add x1, x28, #1456                           // 8652 &next frame
.L8656:
	str q0, [x0]                                 // 8656 zeros
	add x0, x0, #16                              // 8660
	cmp x0, x1                                   // 8664
	b.lo .L8656                                  // 8668
	// p_shake256_1(ct, 32, s, 256);
	ldr x0, [x28]                                // 8672 io
	str x0, [x28, #1456]                         // 8676 argument io
	ldr x2, [x28, #16]                           // 8680 ct
	str x2, [x28, #1464]                         // 8684 argument m0
	mov x2, #32                                  // 8688
	str x2, [x28, #1472]                         // 8692 argument m0_len
	add x3, x28, #48                             // 8696 &s
	str x3, [x28, #1480]                         // 8700 argument out
	mov x4, #256                                 // 8704
	str x4, [x28, #1488]                         // 8708 argument out_len
	add x28, x28, #1456                          // 8712
	bl m_shake256_1                              // 8716
	sub x28, x28, #1456                          // 8720
	// for (uint64_t k = 0; k < 256; k++) {
	mov x27, #0                                  // 8724
	add x26, x28, #944                           // 8728 &r
.L8732:
	//   r[k] = (uint16_t)k;   [k=x27]
	strh w27, [x26, x27, lsl #1]                 // 8732 r
	// }   [k=x27]
	add x27, x27, #1                             // 8736
	cmp x27, #256                                // 8740
	b.lo .L8732                                  // 8744
	// p_fplaces(pos, s, r);
	str x26, [x28, #1480]                        // 8748 argument r
	ldr x0, [x28]                                // 8752 io
	str x0, [x28, #1456]                         // 8756 argument io
	add x1, x28, #304                            // 8760 &pos
	str x1, [x28, #1464]                         // 8764 argument pos
	add x2, x28, #48                             // 8768 &s
	str x2, [x28, #1472]                         // 8772 argument s
	add x28, x28, #1456                          // 8776
	bl m_fplaces                                 // 8780
	sub x28, x28, #1456                          // 8784
	// uint64_t signs = p_load64(s);
	//   load64: uint32_t load32_r = p_load32(s);
	//   load64: uint32_t load32_r_2 = p_load32(s + 4);
	//   load64: return load32_r + ((uint64_t)load32_r_2 << 32);
	ldr x0, [x28, #48]                           // 8788 s
	// for (uint64_t i = 0; i < 39; i++) {
	str x0, [x28, #16]                           // 8792 signs
	mov x27, #0                                  // 8796
	ldr x26, [x28]                               // 8800 io
.L8804:
	//   uint16_t j = pos[i];   [i=x27]
	add x0, x28, #304                            // 8804 &pos
	ldr h16, [x0, x27, lsl #1]                   // 8808 pos
	mov x1, v16.d[0]                             // 8812
	//   uint16_t pick16_r = p_pick16(j, d, r);   [io=x26 j=x1]
	str x1, [x28, #24]                           // 8816 j
	str x27, [x28, #32]                          // 8820 i
	str x26, [x28, #1456]                        // 8824 argument io
	str x1, [x28, #1464]                         // 8828 argument j
	add x2, x28, #432                            // 8832 &d
	str x2, [x28, #1472]                         // 8836 argument d
	add x3, x28, #944                            // 8840 &r
	str x3, [x28, #1480]                         // 8844 argument r
	add x28, x28, #1456                          // 8848
	bl m_pick16                                  // 8852
	sub x28, x28, #1456                          // 8856
	//   d[217 + i] = pick16_r;   [pick16_r=x0]
	add x1, x28, #866                            // 8860 &d+434
	ldr x2, [x28, #32]                           // 8864 i
	strh w0, [x1, x2, lsl #1]                    // 8868 d+434
	//   p_put16(j, (uint16_t)(1 + ((signs >> i) & 1)), d, r);   [i=x2]
	ldr x0, [x28, #16]                           // 8872 signs
	lsr x3, x0, x2                               // 8876
	and x3, x3, #0x1                             // 8880
	add x3, x3, #1                               // 8884
	str x3, [x28, #1472]                         // 8888 argument v
	ldr x3, [x28]                                // 8892 io
	str x3, [x28, #1456]                         // 8896 argument io
	ldr x4, [x28, #24]                           // 8900 j
	str x4, [x28, #1464]                         // 8904 argument j
	add x4, x28, #432                            // 8908 &d
	str x4, [x28, #1480]                         // 8912 argument d
	add x5, x28, #944                            // 8916 &r
	str x5, [x28, #1488]                         // 8920 argument r
	add x28, x28, #1456                          // 8924
	bl m_put16                                   // 8928
	sub x28, x28, #1456                          // 8932
	// }
	ldr x0, [x28, #32]                           // 8936 i
	add x27, x0, #1                              // 8940
	ldr x26, [x28]                               // 8944 io
	cmp x27, #39                                 // 8948
	b.lo .L8804                                  // 8952
	// for (uint64_t k = 0; k < 256; k++) {
	mov x27, #0                                  // 8956
	ldr x25, [x28, #8]                           // 8960 c
	add x24, x28, #432                           // 8964 &d
	mov x23, #57344                              // 8968
	movk x23, #127, lsl #16                      // 8972
.L8976:
	//   c[k] = (d[k] & 1) + (uint32_t)8380416 * (d[k] >> 1);   [k=x27 c=x25]
	ldr h16, [x24, x27, lsl #1]                  // 8976 d
	mov x0, v16.d[0]                             // 8980
	and w0, w0, #0x1                             // 8984
	ldr h16, [x24, x27, lsl #1]                  // 8988 d
	mov x1, v16.d[0]                             // 8992
	lsr w1, w1, #1                               // 8996
	mul w1, w23, w1                              // 9000
	add w0, w0, w1                               // 9004
	str w0, [x25, x27, lsl #2]                   // 9008 c
	// }   [k=x27]
	add x27, x27, #1                             // 9012
	cmp x27, #256                                // 9016
	b.lo .L8976                                  // 9020
	// p_fntt(c);   [c=x25 io=x26]
	str x26, [x28, #1456]                        // 9024 argument io
	str x25, [x28, #1464]                        // 9028 argument a
	add x28, x28, #1456                          // 9032
	bl m_fntt                                    // 9036
	sub x28, x28, #1456                          // 9040
	// return (uint32_t)1 - (pos[38] >> 8);
	ldr h16, [x28, #380]                         // 9044 pos+76
	mov x0, v16.d[0]                             // 9048
	lsr w0, w0, #8                               // 9052
	mov x1, #1                                   // 9056
	sub w0, w1, w0                               // 9060
	ldr x30, [sp], #16                           // 9064
	ret                                          // 9068
	.fill 16, 1, 0

// put16(uint16_t j, uint16_t v, uint16_t d[restrict 256], const uint16_t r[256])
// frame of 48 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_put16:
	str x30, [sp, #-16]!                         // 9088
	// for (uint64_t k = 0; k < 256; k++) {
	//   d[k] ^= (uint16_t)((d[k] ^ v) & ((uint16_t)((r[k] ^ j) - 1) >> 9));
	// }
	ldr x0, [x28, #16]                           // 9092 v
	mov x1, #1                                   // 9096
	movk x1, #1, lsl #16                         // 9100
	mul w0, w0, w1                               // 9104
	dup v0.4s, w0                                // 9108
	ldr x0, [x28, #8]                            // 9112 j
	mul w0, w0, w1                               // 9116
	dup v1.4s, w0                                // 9120
	dup v2.4s, w1                                // 9124
	mov x27, #0                                  // 9128
	ldr x26, [x28, #24]                          // 9132 d
	ldr x25, [x28, #32]                          // 9136 r
.L9140:
	add x0, x26, x27, lsl #1                     // 9140
	ldr q3, [x0]                                 // 9144
	add x0, x26, x27, lsl #1                     // 9148
	ldr q4, [x0]                                 // 9152
	eor v4.16b, v4.16b, v0.16b                   // 9156
	add x0, x25, x27, lsl #1                     // 9160
	ldr q5, [x0]                                 // 9164
	eor v5.16b, v5.16b, v1.16b                   // 9168
	sub v5.8h, v5.8h, v2.8h                      // 9172
	ushr v5.8h, v5.8h, #9                        // 9176
	and v4.16b, v4.16b, v5.16b                   // 9180
	eor v3.16b, v3.16b, v4.16b                   // 9184
	add x0, x26, x27, lsl #1                     // 9188
	str q3, [x0]                                 // 9192
	add x27, x27, #8                             // 9196
	cmp x27, #256                                // 9200
	b.lo .L9140                                  // 9204
	mov x0, #0                                   // 9208
	ldr x30, [sp], #16                           // 9212
	ret                                          // 9216
	.fill 12, 1, 0

// pick16(uint16_t j, const uint16_t d[256], const uint16_t r[256])
// frame of 48 bytes at x28: arguments and saved values from 0, scratch from 32; loops work on 128 bits at a time
m_pick16:
	str x30, [sp, #-16]!                         // 9232
	// uint16_t old = 0;
	// for (uint64_t k = 0; k < 256; k++) {
	//   old += (uint16_t)(d[k] & ((uint16_t)((r[k] ^ j) - 1) >> 9));
	// }
	// return old;
	eor v0.16b, v0.16b, v0.16b                   // 9236
	add x0, x28, #32                             // 9240 &scratch
	add x1, x28, #48                             // 9244 &next frame
.L9248:
	str q0, [x0]                                 // 9248 zeros
	add x0, x0, #16                              // 9252
	cmp x0, x1                                   // 9256
	b.lo .L9248                                  // 9260
	ldr x0, [x28, #8]                            // 9264 j
	mov x2, #1                                   // 9268
	movk x2, #1, lsl #16                         // 9272
	mul w0, w0, w2                               // 9276
	dup v1.4s, w0                                // 9280
	dup v2.4s, w2                                // 9284
	mov x27, #0                                  // 9288
	ldr x26, [x28, #16]                          // 9292 d
	ldr x25, [x28, #24]                          // 9296 r
.L9300:
	add x0, x26, x27, lsl #1                     // 9300
	ldr q3, [x0]                                 // 9304
	add x0, x25, x27, lsl #1                     // 9308
	ldr q4, [x0]                                 // 9312
	eor v4.16b, v4.16b, v1.16b                   // 9316
	sub v4.8h, v4.8h, v2.8h                      // 9320
	ushr v4.8h, v4.8h, #9                        // 9324
	and v3.16b, v3.16b, v4.16b                   // 9328
	add v0.8h, v0.8h, v3.8h                      // 9332
	add x27, x27, #8                             // 9336
	cmp x27, #256                                // 9340
	b.lo .L9300                                  // 9344
	str q0, [x28, #32]                           // 9348 scratch
	ldr h16, [x28, #32]                          // 9352 scratch
	mov x0, v16.d[0]                             // 9356
	add x0, x0, #0                               // 9360
	ldr h16, [x28, #34]                          // 9364 scratch+2
	mov x1, v16.d[0]                             // 9368
	add x0, x0, x1                               // 9372
	ldr h16, [x28, #36]                          // 9376 scratch+4
	mov x1, v16.d[0]                             // 9380
	add x0, x0, x1                               // 9384
	ldr h16, [x28, #38]                          // 9388 scratch+6
	mov x1, v16.d[0]                             // 9392
	add x0, x0, x1                               // 9396
	ldr h16, [x28, #40]                          // 9400 scratch+8
	mov x1, v16.d[0]                             // 9404
	add x0, x0, x1                               // 9408
	ldr h16, [x28, #42]                          // 9412 scratch+10
	mov x1, v16.d[0]                             // 9416
	add x0, x0, x1                               // 9420
	ldr h16, [x28, #44]                          // 9424 scratch+12
	mov x1, v16.d[0]                             // 9428
	add x0, x0, x1                               // 9432
	ldr h16, [x28, #46]                          // 9436 scratch+14
	mov x1, v16.d[0]                             // 9440
	add x0, x0, x1                               // 9444
	uxth w0, w0                                  // 9448
	ldr x30, [sp], #16                           // 9452
	ret                                          // 9456
	.fill 12, 1, 0

// fplaces(uint16_t pos[restrict 64], const uint8_t s[256], const uint16_t r[256])
// frame of 64 bytes at x28: arguments and saved values from 0
m_fplaces:
	str x30, [sp, #-16]!                         // 9472
	// for (uint64_t k = 0; k < 64; k++) {
	mov x27, #0                                  // 9476
	ldr x26, [x28, #8]                           // 9480 pos
	mov x25, #256                                // 9484
.L9488:
	//   pos[k] = 256;   [pos=x26 k=x27]
	strh w25, [x26, x27, lsl #1]                 // 9488 pos
	// }   [k=x27]
	add x27, x27, #1                             // 9492
	cmp x27, #64                                 // 9496
	b.lo .L9488                                  // 9500
	// uint16_t n = 0;
	// for (uint64_t t = 8; t < 256; t++) {
	mov x27, #0                                  // 9504
	mov x25, #8                                  // 9508
	ldr x24, [x28]                               // 9512 io
	ldr x23, [x28, #16]                          // 9516 s
	ldr x22, [x28, #24]                          // 9520 r
.L9524:
	//   uint16_t j = s[t];   [s=x23 t=x25]
	ldr b16, [x23, x25]                          // 9524 s
	mov x0, v16.d[0]                             // 9528
	//   uint16_t take = (uint16_t)(ct_lt32(n, 39) & ct_le32(j, (uint16_t)(n + 217)));   [n=x27 j=x0]
	cmp x27, #39                                 // 9532
	cset w1, lo                                  // 9536
	add w2, w27, #217                            // 9540
	cmp x0, x2                                   // 9544
	cset w2, ls                                  // 9548
	and w1, w1, w2                               // 9552
	//   p_take16((uint16_t)(n + (uint16_t)((uint32_t)64 * (uint16_t)(1 - take))), (uint16_t)(256 - j), pos, r);   [take=x1 n=x27 j=x0 pos=x26 r=x22 io=x24]
	mov x2, #1                                   // 9556
	sub w3, w2, w1                               // 9560
	mov x4, #64                                  // 9564
	mul w3, w4, w3                               // 9568
	add w3, w27, w3                              // 9572
	mov x5, #256                                 // 9576
	sub w0, w5, w0                               // 9580
	str x1, [x28, #32]                           // 9584 take
	str x25, [x28, #40]                          // 9588 t
	str x27, [x28, #48]                          // 9592 n
	str x24, [x28, #64]                          // 9596 argument io
	str x3, [x28, #72]                           // 9600 argument j
	str x0, [x28, #80]                           // 9604 argument d
	str x26, [x28, #88]                          // 9608 argument p
	str x22, [x28, #96]                          // 9612 argument r
	add x28, x28, #64                            // 9616
	bl m_take16                                  // 9620
	sub x28, x28, #64                            // 9624
	//   n += take;
	ldr x0, [x28, #48]                           // 9628 n
	ldr x1, [x28, #32]                           // 9632 take
	add w27, w0, w1                              // 9636
	// }
	ldr x0, [x28, #40]                           // 9640 t
	add x25, x0, #1                              // 9644
	ldr x24, [x28]                               // 9648 io
	ldr x26, [x28, #8]                           // 9652 pos
	ldr x23, [x28, #16]                          // 9656 s
	ldr x22, [x28, #24]                          // 9660 r
	cmp x25, #256                                // 9664
	b.lo .L9524                                  // 9668
	mov x0, #0                                   // 9672
	ldr x30, [sp], #16                           // 9676
	ret                                          // 9680
	.fill 12, 1, 0

// take16(uint16_t j, uint16_t d, uint16_t p[restrict 64], const uint16_t r[64])
// frame of 48 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_take16:
	str x30, [sp, #-16]!                         // 9696
	// for (uint64_t k = 0; k < 64; k++) {
	//   p[k] -= (uint16_t)(d & ((uint16_t)((r[k] ^ j) - 1) >> 7));
	// }
	ldr x0, [x28, #16]                           // 9700 d
	mov x1, #1                                   // 9704
	movk x1, #1, lsl #16                         // 9708
	mul w0, w0, w1                               // 9712
	dup v0.4s, w0                                // 9716
	ldr x0, [x28, #8]                            // 9720 j
	mul w0, w0, w1                               // 9724
	dup v1.4s, w0                                // 9728
	dup v2.4s, w1                                // 9732
	mov x27, #0                                  // 9736
	ldr x26, [x28, #24]                          // 9740 p
	ldr x25, [x28, #32]                          // 9744 r
.L9748:
	add x0, x26, x27, lsl #1                     // 9748
	ldr q3, [x0]                                 // 9752
	add x0, x25, x27, lsl #1                     // 9756
	ldr q4, [x0]                                 // 9760
	eor v4.16b, v4.16b, v1.16b                   // 9764
	sub v4.8h, v4.8h, v2.8h                      // 9768
	ushr v4.8h, v4.8h, #7                        // 9772
	and v4.16b, v0.16b, v4.16b                   // 9776
	sub v3.8h, v3.8h, v4.8h                      // 9780
	add x0, x26, x27, lsl #1                     // 9784
	str q3, [x0]                                 // 9788
	add x27, x27, #8                             // 9792
	cmp x27, #64                                 // 9796
	b.lo .L9748                                  // 9800
	mov x0, #0                                   // 9804
	ldr x30, [sp], #16                           // 9808
	ret                                          // 9812
	.fill 8, 1, 0

// quick_pass(const mldsa_io *io, uint64_t k, uint8_t sig[2420], const uint32_t A[4096], const uint32_t s[1024], const uint32_t t[1024], const uint8_t mu[64], const uint8_t rho[64])
// frame of 14448 bytes at x28: arguments and saved values from 0, scratch from 64, ct from 80, c from 112, z from 1136, w from 5232, h from 9328, p from 10352
m_quick_pass:
	str x30, [sp, #-16]!                         // 9824
	eor v0.16b, v0.16b, v0.16b                   // 9828
	add x0, x28, #64                             // 9832 &scratch
	add x1, x28, #3, lsl #12                     // 9836
	add x1, x1, #2160                            // 9840 &next frame
.L9844:
	str q0, [x0]                                 // 9844 zeros
	add x0, x0, #16                              // 9848
	cmp x0, x1                                   // 9852
	b.lo .L9844                                  // 9856
	// p_commit_to(k, ct, z, w, A, mu, rho);
	ldr x0, [x28]                                // 9860 io
	str x0, [x28, #14448]                        // 9864 argument io
	ldr x2, [x28, #8]                            // 9868 k
	str x2, [x28, #14456]                        // 9872 argument k
	add x2, x28, #80                             // 9876 &ct
	str x2, [x28, #14464]                        // 9880 argument ct
	add x3, x28, #1136                           // 9884 &z
	str x3, [x28, #14472]                        // 9888 argument y
	add x4, x28, #1, lsl #12                     // 9892
	add x4, x4, #1136                            // 9896 &w
	str x4, [x28, #14480]                        // 9900 argument w
	ldr x5, [x28, #24]                           // 9904 A
	str x5, [x28, #14488]                        // 9908 argument A
	ldr x5, [x28, #48]                           // 9912 mu
	str x5, [x28, #14496]                        // 9916 argument mu
	ldr x5, [x28, #56]                           // 9920 rho
	str x5, [x28, #14504]                        // 9924 argument rho
	add x28, x28, #3, lsl #12                    // 9928
	add x28, x28, #2160                          // 9932
	bl m_commit_to                               // 9936
	sub x28, x28, #3, lsl #12                    // 9940
	sub x28, x28, #2160                          // 9944
	// reveal(io, sig, ct, 32);
	mov x27, #0                                  // 9948
	ldr x26, [x28, #16]                          // 9952 sig
	add x25, x28, #80                            // 9956 &ct
.L9960:
	ldr b16, [x25, x27]                          // 9960 ct
	mov x0, v16.d[0]                             // 9964
	strb w0, [x26, x27]                          // 9968 sig
	add x27, x27, #1                             // 9972
	cmp x27, #32                                 // 9976
	b.lo .L9960                                  // 9980
	str x26, [x28, #14456]                       // 9984 argument p
	ldr x0, [x28]                                // 9988 io
	str x0, [x28, #14448]                        // 9992 argument io
	mov x1, #32                                  // 9996
	str x1, [x28, #14464]                        // 10000 argument len
	mov x2, #1                                   // 10004
	str x2, [x28, #14472]                        // 10008 argument word
	add x28, x28, #3, lsl #12                    // 10012
	add x28, x28, #2160                          // 10016
	bl m_out1                                    // 10020
	sub x28, x28, #3, lsl #12                    // 10024
	sub x28, x28, #2160                          // 10028
	// uint64_t v = 2;
	// uint64_t full = p_open_ball(c, sig);
	ldr x0, [x28]                                // 10032 io
	str x0, [x28, #14448]                        // 10036 argument io
	add x1, x28, #112                            // 10040 &c
	str x1, [x28, #14456]                        // 10044 argument c
	ldr x2, [x28, #16]                           // 10048 sig
	str x2, [x28, #14464]                        // 10052 argument ct
	add x28, x28, #3, lsl #12                    // 10056
	add x28, x28, #2160                          // 10060
	bl m_open_ball                               // 10064
	sub x28, x28, #3, lsl #12                    // 10068
	sub x28, x28, #2160                          // 10072
	// if (full == 1) {   [full=x0]
	mov x1, #2                                   // 10076
	cmp x0, #1                                   // 10080
	b.ne .L10556                                 // 10084
	//   uint32_t f = p_lows_joint(w, p, s, c);
	ldr x0, [x28]                                // 10088 io
	str x0, [x28, #14448]                        // 10092 argument io
	add x2, x28, #1, lsl #12                     // 10096
	add x2, x2, #1136                            // 10100 &w
	str x2, [x28, #14456]                        // 10104 argument w
	add x3, x28, #2, lsl #12                     // 10108
	add x3, x3, #2160                            // 10112 &p
	str x3, [x28, #14464]                        // 10116 argument v
	ldr x4, [x28, #32]                           // 10120 s
	str x4, [x28, #14472]                        // 10124 argument s
	add x4, x28, #112                            // 10128 &c
	str x4, [x28, #14480]                        // 10132 argument c
	add x28, x28, #3, lsl #12                    // 10136
	add x28, x28, #2160                          // 10140
	bl m_lows_joint                              // 10144
	sub x28, x28, #3, lsl #12                    // 10148
	sub x28, x28, #2160                          // 10152
	//   v = (uint64_t)reveal64(io, (uint64_t)1 - f);   [f=x0]
	mov x1, #1                                   // 10156
	sub x0, x1, x0                               // 10160
	str x0, [x28, #64]                           // 10164 scratch
	ldr x0, [x28]                                // 10168 io
	str x0, [x28, #14448]                        // 10172 argument io
	add x2, x28, #64                             // 10176 &scratch
	str x2, [x28, #14456]                        // 10180 argument p
	mov x3, #8                                   // 10184
	str x3, [x28, #14464]                        // 10188 argument len
	str x3, [x28, #14472]                        // 10192 argument word
	add x28, x28, #3, lsl #12                    // 10196
	add x28, x28, #2160                          // 10200
	bl m_out1                                    // 10204
	sub x28, x28, #3, lsl #12                    // 10208
	sub x28, x28, #2160                          // 10212
	ldr x0, [x28, #64]                           // 10216 scratch
	//   if (v == 1) {   [v=x0]
	cmp x0, #1                                   // 10220
	b.ne .L10552                                 // 10224
	//     f = p_answer_joint(z, p);
	ldr x0, [x28]                                // 10228 io
	str x0, [x28, #14448]                        // 10232 argument io
	add x1, x28, #1136                           // 10236 &z
	str x1, [x28, #14456]                        // 10240 argument z
	add x2, x28, #2, lsl #12                     // 10244
	add x2, x2, #2160                            // 10248 &p
	str x2, [x28, #14464]                        // 10252 argument v
	add x28, x28, #3, lsl #12                    // 10256
	add x28, x28, #2160                          // 10260
	bl m_answer_joint                            // 10264
	sub x28, x28, #3, lsl #12                    // 10268
	sub x28, x28, #2160                          // 10272
	//     v = (uint64_t)reveal64(io, (uint64_t)1 - f);   [f=x0]
	mov x1, #1                                   // 10276
	sub x0, x1, x0                               // 10280
	str x0, [x28, #64]                           // 10284 scratch
	ldr x0, [x28]                                // 10288 io
	str x0, [x28, #14448]                        // 10292 argument io
	add x2, x28, #64                             // 10296 &scratch
	str x2, [x28, #14456]                        // 10300 argument p
	mov x3, #8                                   // 10304
	str x3, [x28, #14464]                        // 10308 argument len
	str x3, [x28, #14472]                        // 10312 argument word
	add x28, x28, #3, lsl #12                    // 10316
	add x28, x28, #2160                          // 10320
	bl m_out1                                    // 10324
	sub x28, x28, #3, lsl #12                    // 10328
	sub x28, x28, #2160                          // 10332
	ldr x0, [x28, #64]                           // 10336 scratch
	//     if (v == 1) {   [v=x0]
	cmp x0, #1                                   // 10340
	b.ne .L10552                                 // 10344
	//       f = p_hinted(h, w, t, c);
	ldr x0, [x28]                                // 10348 io
	str x0, [x28, #14448]                        // 10352 argument io
	add x1, x28, #2, lsl #12                     // 10356
	add x1, x1, #1136                            // 10360 &h
	str x1, [x28, #14456]                        // 10364 argument h
	add x2, x28, #1, lsl #12                     // 10368
	add x2, x2, #1136                            // 10372 &w
	str x2, [x28, #14464]                        // 10376 argument r
	ldr x3, [x28, #40]                           // 10380 t
	str x3, [x28, #14472]                        // 10384 argument t
	add x3, x28, #112                            // 10388 &c
	str x3, [x28, #14480]                        // 10392 argument c
	add x28, x28, #3, lsl #12                    // 10396
	add x28, x28, #2160                          // 10400
	bl m_hinted                                  // 10404
	sub x28, x28, #3, lsl #12                    // 10408
	sub x28, x28, #2160                          // 10412
	//       v = (uint64_t)reveal64(io, (uint64_t)1 - f);   [f=x0]
	mov x1, #1                                   // 10416
	sub x0, x1, x0                               // 10420
	str x0, [x28, #64]                           // 10424 scratch
	ldr x0, [x28]                                // 10428 io
	str x0, [x28, #14448]                        // 10432 argument io
	add x2, x28, #64                             // 10436 &scratch
	str x2, [x28, #14456]                        // 10440 argument p
	mov x3, #8                                   // 10444
	str x3, [x28, #14464]                        // 10448 argument len
	str x3, [x28, #14472]                        // 10452 argument word
	add x28, x28, #3, lsl #12                    // 10456
	add x28, x28, #2160                          // 10460
	bl m_out1                                    // 10464
	sub x28, x28, #3, lsl #12                    // 10468
	sub x28, x28, #2160                          // 10472
	ldr x0, [x28, #64]                           // 10476 scratch
	//       if (v == 1) {   [v=x0]
	cmp x0, #1                                   // 10480
	b.ne .L10552                                 // 10484
	//         p_finish(io, sig, z, h);
	str x0, [x28, #8]                            // 10488 v
	ldr x1, [x28]                                // 10492 io
	str x1, [x28, #14448]                        // 10496 argument io
	ldr x1, [x28, #16]                           // 10500 sig
	str x1, [x28, #14456]                        // 10504 argument sig
	add x1, x28, #1136                           // 10508 &z
	str x1, [x28, #14464]                        // 10512 argument z
	add x2, x28, #2, lsl #12                     // 10516
	add x2, x2, #1136                            // 10520 &h
	str x2, [x28, #14472]                        // 10524 argument h
	add x28, x28, #3, lsl #12                    // 10528
	add x28, x28, #2160                          // 10532
	bl m_finish                                  // 10536
	sub x28, x28, #3, lsl #12                    // 10540
	sub x28, x28, #2160                          // 10544
	ldr x0, [x28, #8]                            // 10548 v
.L10552:
	mov x1, x0                                   // 10552
.L10556:
	// return v;
	mov x0, x1                                   // 10556
	ldr x30, [sp], #16                           // 10560
	ret                                          // 10564
	.fill 8, 1, 0

// finish(const mldsa_io *io, uint8_t sig[2420], const uint32_t z[1024], const uint8_t h[1024])
// frame of 3360 bytes at x28: arguments and saved values from 0, b from 32, g from 2336
m_finish:
	str x30, [sp, #-16]!                         // 10576
	eor v0.16b, v0.16b, v0.16b                   // 10580
	add x0, x28, #32                             // 10584 &b
	add x1, x28, #3360                           // 10588 &next frame
.L10592:
	str q0, [x0]                                 // 10592 zeros
	add x0, x0, #16                              // 10596
	cmp x0, x1                                   // 10600
	b.lo .L10592                                 // 10604
	// p_pack(18, b, 2304, z, 1024);
	ldr x0, [x28]                                // 10608 io
	str x0, [x28, #3360]                         // 10612 argument io
	mov x2, #18                                  // 10616
	str x2, [x28, #3368]                         // 10620 argument c
	add x3, x28, #32                             // 10624 &b
	str x3, [x28, #3376]                         // 10628 argument o
	mov x4, #2304                                // 10632
	str x4, [x28, #3384]                         // 10636 argument o_len
	ldr x5, [x28, #16]                           // 10640 z
	str x5, [x28, #3392]                         // 10644 argument a
	mov x5, #1024                                // 10648
	str x5, [x28, #3400]                         // 10652 argument a_len
	add x28, x28, #3360                          // 10656
	bl m_pack                                    // 10660
	sub x28, x28, #3360                          // 10664
	// reveal(io, sig + 32, b, 2304);
	ldr x0, [x28, #8]                            // 10668 sig
	add x1, x0, #32                              // 10672
	mov x27, #0                                  // 10676
	add x26, x28, #32                            // 10680 &b
.L10684:
	ldr b16, [x26, x27]                          // 10684 b
	mov x2, v16.d[0]                             // 10688
	strb w2, [x1, x27]                           // 10692
	add x27, x27, #1                             // 10696
	cmp x27, #2304                               // 10700
	b.lo .L10684                                 // 10704
	str x1, [x28, #3368]                         // 10708 argument p
	ldr x1, [x28]                                // 10712 io
	str x1, [x28, #3360]                         // 10716 argument io
	mov x2, #2304                                // 10720
	str x2, [x28, #3376]                         // 10724 argument len
	mov x3, #1                                   // 10728
	str x3, [x28, #3384]                         // 10732 argument word
	add x28, x28, #3360                          // 10736
	bl m_out1                                    // 10740
	sub x28, x28, #3360                          // 10744
	// reveal(io, g, h, 1024);
	mov x27, #0                                  // 10748
	ldr x26, [x28, #24]                          // 10752 h
	add x25, x28, #2336                          // 10756 &g
.L10760:
	ldr b16, [x26, x27]                          // 10760
	mov x0, v16.d[0]                             // 10764
	strb w0, [x25, x27]                          // 10768 g
	add x27, x27, #1                             // 10772
	cmp x27, #1024                               // 10776
	b.lo .L10760                                 // 10780
	str x25, [x28, #3368]                        // 10784 argument p
	ldr x0, [x28]                                // 10788 io
	str x0, [x28, #3360]                         // 10792 argument io
	mov x1, #1024                                // 10796
	str x1, [x28, #3376]                         // 10800 argument len
	mov x2, #1                                   // 10804
	str x2, [x28, #3384]                         // 10808 argument word
	add x28, x28, #3360                          // 10812
	bl m_out1                                    // 10816
	sub x28, x28, #3360                          // 10820
	// p_bzero(sig + 2336, 84);
	ldr x0, [x28, #8]                            // 10824 sig
	add x1, x0, #2336                            // 10828
	str x1, [x28, #3368]                         // 10832 argument a
	ldr x1, [x28]                                // 10836 io
	str x1, [x28, #3360]                         // 10840 argument io
	mov x1, #84                                  // 10844
	str x1, [x28, #3376]                         // 10848 argument a_len
	add x28, x28, #3360                          // 10852
	bl m_bzero                                   // 10856
	sub x28, x28, #3360                          // 10860
	// uint64_t n = 0;
	// for (uint64_t i = 0; i < 4; i++) {
	mov x27, #0                                  // 10864
	mov x26, x27                                 // 10868
	ldr x25, [x28, #8]                           // 10872 sig
	mov x24, #256                                // 10876
	mov x23, x26                                 // 10880
	add x22, x28, #2336                          // 10884 &g
.L10888:
	//   for (uint64_t j = 0; j < 256; j++) {
	//     if (g[256 * i + j] == 1) {   [i=x26 j=x23]
	mul x0, x24, x26                             // 10888
	add x0, x0, x23                              // 10892
	ldrb w0, [x22, x0]                           // 10896 g
	cmp x0, #1                                   // 10900
	b.ne .L10920                                 // 10904
	//       sig[2336 + n] = (uint8_t)j;   [sig=x25 n=x27 j=x23]
	add x0, x25, #2336                           // 10908
	strb w23, [x0, x27]                          // 10912
	//       n += 1;   [n=x27]
	add x27, x27, #1                             // 10916
.L10920:
	//   }   [j=x23]
	add x23, x23, #1                             // 10920
	cmp x23, #256                                // 10924
	b.lo .L10888                                 // 10928
	//   sig[2416 + i] = (uint8_t)n;   [sig=x25 i=x26 n=x27]
	add x0, x25, #2416                           // 10932
	strb w27, [x0, x26]                          // 10936
	// }   [i=x26]
	add x26, x26, #1                             // 10940
	mov x23, #0                                  // 10944
	cmp x26, #4                                  // 10948
	b.lo .L10888                                 // 10952
	mov x0, x23                                  // 10956
	ldr x30, [sp], #16                           // 10960
	ret                                          // 10964
	.fill 8, 1, 0

// bzero(uint8_t *restrict a, uint64_t a_len)
// frame of 32 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_bzero:
	str x30, [sp, #-16]!                         // 10976
	// for (uint64_t i = 0; i < a_len; i++) {
	//   a[i] = 0;
	// }
	ldr x0, [x28, #16]                           // 10980 a_len
	and x1, x0, #0xf                             // 10984
	sub x1, x0, x1                               // 10988
	cmp x1, #0                                   // 10992
	b.ls .L11032                                 // 10996
	mov x27, #0                                  // 11000
	ldr x26, [x28, #8]                           // 11004 a
.L11008:
	add x2, x26, x27                             // 11008
	eor v0.16b, v0.16b, v0.16b                   // 11012
	str q0, [x2]                                 // 11016
	add x27, x27, #16                            // 11020
	cmp x27, x1                                  // 11024
	b.lo .L11008                                 // 11028
.L11032:
	cmp x1, x0                                   // 11032
	b.hs .L11068                                 // 11036
	ldr x27, [x28, #8]                           // 11040 a
	mov x26, #0                                  // 11044
.L11048:
	add x2, x27, x1                              // 11048
	strb w26, [x2]                               // 11052
	add x1, x1, #1                               // 11056
	cmp x1, x0                                   // 11060
	b.lo .L11048                                 // 11064
.L11068:
	mov x0, #0                                   // 11068
	ldr x30, [sp], #16                           // 11072
	ret                                          // 11076
	.fill 8, 1, 0

// hinted(uint8_t h[restrict 1024], const uint32_t r[1024], const uint32_t t[1024], const uint32_t c[256])
// frame of 8240 bytes at x28: arguments and saved values from 0, v from 48, u from 4144
m_hinted:
	str x30, [sp, #-16]!                         // 11088
	eor v0.16b, v0.16b, v0.16b                   // 11092
	add x0, x28, #48                             // 11096 &v
	add x1, x28, #2, lsl #12                     // 11100
	add x1, x1, #48                              // 11104 &next frame
.L11108:
	str q0, [x0]                                 // 11108 zeros
	add x0, x0, #16                              // 11112
	cmp x0, x1                                   // 11116
	b.lo .L11108                                 // 11120
	// p_fcmul(v, 1024, t, 1024, c);
	ldr x0, [x28]                                // 11124 io
	str x0, [x28, #8240]                         // 11128 argument io
	add x2, x28, #48                             // 11132 &v
	str x2, [x28, #8248]                         // 11136 argument v
	mov x3, #1024                                // 11140
	str x3, [x28, #8256]                         // 11144 argument v_len
	ldr x4, [x28, #24]                           // 11148 t
	str x4, [x28, #8264]                         // 11152 argument s
	str x3, [x28, #8272]                         // 11156 argument s_len
	ldr x4, [x28, #32]                           // 11160 c
	str x4, [x28, #8280]                         // 11164 argument c
	add x28, x28, #2, lsl #12                    // 11168
	add x28, x28, #48                            // 11172
	bl m_fcmul                                   // 11176
	sub x28, x28, #2, lsl #12                    // 11180
	sub x28, x28, #48                            // 11184
	// uint32_t f = p_far(v);
	ldr x0, [x28]                                // 11188 io
	str x0, [x28, #8240]                         // 11192 argument io
	add x1, x28, #48                             // 11196 &v
	str x1, [x28, #8248]                         // 11200 argument v
	add x28, x28, #2, lsl #12                    // 11204
	add x28, x28, #48                            // 11208
	bl m_far                                     // 11212
	sub x28, x28, #2, lsl #12                    // 11216
	sub x28, x28, #48                            // 11220
	// p_fadd(v, 1024, r, 1024);
	str x0, [x28, #24]                           // 11224 f
	ldr x1, [x28]                                // 11228 io
	str x1, [x28, #8240]                         // 11232 argument io
	add x2, x28, #48                             // 11236 &v
	str x2, [x28, #8248]                         // 11240 argument a
	mov x3, #1024                                // 11244
	str x3, [x28, #8256]                         // 11248 argument a_len
	ldr x4, [x28, #16]                           // 11252 r
	str x4, [x28, #8264]                         // 11256 argument b
	str x3, [x28, #8272]                         // 11260 argument b_len
	add x28, x28, #2, lsl #12                    // 11264
	add x28, x28, #48                            // 11268
	bl m_fadd                                    // 11272
	sub x28, x28, #2, lsl #12                    // 11276
	sub x28, x28, #48                            // 11280
	// p_tops(u, v);
	ldr x0, [x28]                                // 11284 io
	str x0, [x28, #8240]                         // 11288 argument io
	add x1, x28, #1, lsl #12                     // 11292
	add x1, x1, #48                              // 11296 &u
	str x1, [x28, #8248]                         // 11300 argument a
	add x2, x28, #48                             // 11304 &v
	str x2, [x28, #8256]                         // 11308 argument b
	add x28, x28, #2, lsl #12                    // 11312
	add x28, x28, #48                            // 11316
	bl m_tops                                    // 11320
	sub x28, x28, #2, lsl #12                    // 11324
	sub x28, x28, #48                            // 11328
	// p_tops(v, r);
	ldr x0, [x28]                                // 11332 io
	str x0, [x28, #8240]                         // 11336 argument io
	add x1, x28, #48                             // 11340 &v
	str x1, [x28, #8248]                         // 11344 argument a
	ldr x2, [x28, #16]                           // 11348 r
	str x2, [x28, #8256]                         // 11352 argument b
	add x28, x28, #2, lsl #12                    // 11356
	add x28, x28, #48                            // 11360
	bl m_tops                                    // 11364
	sub x28, x28, #2, lsl #12                    // 11368
	sub x28, x28, #48                            // 11372
	// p_wrap44(u);
	ldr x0, [x28]                                // 11376 io
	str x0, [x28, #8240]                         // 11380 argument io
	add x1, x28, #1, lsl #12                     // 11384
	add x1, x1, #48                              // 11388 &u
	str x1, [x28, #8248]                         // 11392 argument a
	add x28, x28, #2, lsl #12                    // 11396
	add x28, x28, #48                            // 11400
	bl m_wrap44                                  // 11404
	sub x28, x28, #2, lsl #12                    // 11408
	sub x28, x28, #48                            // 11412
	// p_wrap44(v);
	ldr x0, [x28]                                // 11416 io
	str x0, [x28, #8240]                         // 11420 argument io
	add x1, x28, #48                             // 11424 &v
	str x1, [x28, #8248]                         // 11428 argument a
	add x28, x28, #2, lsl #12                    // 11432
	add x28, x28, #48                            // 11436
	bl m_wrap44                                  // 11440
	sub x28, x28, #2, lsl #12                    // 11444
	sub x28, x28, #48                            // 11448
	// p_differ(u, v);
	ldr x0, [x28]                                // 11452 io
	str x0, [x28, #8240]                         // 11456 argument io
	add x1, x28, #1, lsl #12                     // 11460
	add x1, x1, #48                              // 11464 &u
	str x1, [x28, #8248]                         // 11468 argument a
	add x2, x28, #48                             // 11472 &v
	str x2, [x28, #8256]                         // 11476 argument b
	add x28, x28, #2, lsl #12                    // 11480
	add x28, x28, #48                            // 11484
	bl m_differ                                  // 11488
	sub x28, x28, #2, lsl #12                    // 11492
	sub x28, x28, #48                            // 11496
	// for (uint64_t n = 0; n < 1024; n++) {
	mov x27, #0                                  // 11500
	ldr x26, [x28, #8]                           // 11504 h
	add x25, x28, #1, lsl #12                    // 11508
	add x25, x25, #48                            // 11512 &u
.L11516:
	//   h[n] = (uint8_t)u[n];   [n=x27 h=x26]
	ldr s16, [x25, x27, lsl #2]                  // 11516 u
	mov x0, v16.d[0]                             // 11520
	strb w0, [x26, x27]                          // 11524 h
	// }   [n=x27]
	add x27, x27, #1                             // 11528
	cmp x27, #1024                               // 11532
	b.lo .L11516                                 // 11536
	// uint32_t total_r = p_total(u);
	str x25, [x28, #8248]                        // 11540 argument a
	ldr x0, [x28]                                // 11544 io
	str x0, [x28, #8240]                         // 11548 argument io
	add x28, x28, #2, lsl #12                    // 11552
	add x28, x28, #48                            // 11556
	bl m_total                                   // 11560
	sub x28, x28, #2, lsl #12                    // 11564
	sub x28, x28, #48                            // 11568
	// return ((0 - f) | (80 - total_r)) >> 31;   [total_r=x0]
	mov x1, #0                                   // 11572
	ldr x2, [x28, #24]                           // 11576 f
	sub w2, w1, w2                               // 11580
	mov x3, #80                                  // 11584
	sub w0, w3, w0                               // 11588
	orr w0, w2, w0                               // 11592
	lsr w0, w0, #31                              // 11596
	ldr x30, [sp], #16                           // 11600
	ret                                          // 11604
	.fill 8, 1, 0

// total(const uint32_t a[1024])
// frame of 32 bytes at x28: arguments and saved values from 0, scratch from 16; loops work on 128 bits at a time
m_total:
	str x30, [sp, #-16]!                         // 11616
	// uint32_t f = 0;
	// for (uint64_t n = 0; n < 1024; n++) {
	//   f += a[n];
	// }
	// return f;
	eor v0.16b, v0.16b, v0.16b                   // 11620
	add x0, x28, #16                             // 11624 &scratch
	add x1, x28, #32                             // 11628 &next frame
.L11632:
	str q0, [x0]                                 // 11632 zeros
	add x0, x0, #16                              // 11636
	cmp x0, x1                                   // 11640
	b.lo .L11632                                 // 11644
	mov x27, #0                                  // 11648
	ldr x26, [x28, #8]                           // 11652 a
.L11656:
	add x0, x26, x27, lsl #2                     // 11656
	ldr q1, [x0]                                 // 11660
	add v0.4s, v0.4s, v1.4s                      // 11664
	add x27, x27, #4                             // 11668
	cmp x27, #1024                               // 11672
	b.lo .L11656                                 // 11676
	str q0, [x28, #16]                           // 11680 scratch
	ldr s16, [x28, #16]                          // 11684 scratch
	mov x0, v16.d[0]                             // 11688
	add x0, x0, #0                               // 11692
	ldr s16, [x28, #20]                          // 11696 scratch+4
	mov x1, v16.d[0]                             // 11700
	add x0, x0, x1                               // 11704
	ldr s16, [x28, #24]                          // 11708 scratch+8
	mov x1, v16.d[0]                             // 11712
	add x0, x0, x1                               // 11716
	ldr s16, [x28, #28]                          // 11720 scratch+12
	mov x1, v16.d[0]                             // 11724
	add x0, x0, x1                               // 11728
	mov w0, w0                                   // 11732
	ldr x30, [sp], #16                           // 11736
	ret                                          // 11740
	.fill 16, 1, 0

// differ(uint32_t a[restrict 1024], const uint32_t b[1024])
// frame of 32 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_differ:
	str x30, [sp, #-16]!                         // 11760
	// for (uint64_t n = 0; n < 1024; n++) {
	//   a[n] = (((a[n] ^ b[n]) & 63) + 63) >> 6;
	// }
	mov x0, #63                                  // 11764
	dup v0.4s, w0                                // 11768
	mov x27, #0                                  // 11772
	ldr x26, [x28, #8]                           // 11776 a
	ldr x25, [x28, #16]                          // 11780 b
.L11784:
	add x0, x26, x27, lsl #2                     // 11784
	ldr q1, [x0]                                 // 11788
	add x0, x25, x27, lsl #2                     // 11792
	ldr q2, [x0]                                 // 11796
	eor v1.16b, v1.16b, v2.16b                   // 11800
	and v1.16b, v1.16b, v0.16b                   // 11804
	add v1.4s, v1.4s, v0.4s                      // 11808
	ushr v1.4s, v1.4s, #6                        // 11812
	add x0, x26, x27, lsl #2                     // 11816
	str q1, [x0]                                 // 11820
	add x27, x27, #4                             // 11824
	cmp x27, #1024                               // 11828
	b.lo .L11784                                 // 11832
	mov x0, #0                                   // 11836
	ldr x30, [sp], #16                           // 11840
	ret                                          // 11844
	.fill 8, 1, 0

// far(const uint32_t v[1024])
// frame of 32 bytes at x28: arguments and saved values from 0, scratch from 16; loops work on 128 bits at a time
m_far:
	str x30, [sp, #-16]!                         // 11856
	// uint32_t f = 0;
	// for (uint64_t n = 0; n < 1024; n++) {
	//   f += ((95231 - v[n]) & (v[n] - 8285186)) >> 30;
	// }
	// return f;
	eor v0.16b, v0.16b, v0.16b                   // 11860
	add x0, x28, #16                             // 11864 &scratch
	add x1, x28, #32                             // 11868 &next frame
.L11872:
	str q0, [x0]                                 // 11872 zeros
	add x0, x0, #16                              // 11876
	cmp x0, x1                                   // 11880
	b.lo .L11872                                 // 11884
	mov x0, #29695                               // 11888
	movk x0, #1, lsl #16                         // 11892
	dup v1.4s, w0                                // 11896
	mov x2, #27650                               // 11900
	movk x2, #126, lsl #16                       // 11904
	dup v2.4s, w2                                // 11908
	mov x27, #0                                  // 11912
	ldr x26, [x28, #8]                           // 11916 v
.L11920:
	add x0, x26, x27, lsl #2                     // 11920
	ldr q3, [x0]                                 // 11924
	sub v3.4s, v1.4s, v3.4s                      // 11928
	add x0, x26, x27, lsl #2                     // 11932
	ldr q4, [x0]                                 // 11936
	sub v4.4s, v4.4s, v2.4s                      // 11940
	and v3.16b, v3.16b, v4.16b                   // 11944
	ushr v3.4s, v3.4s, #30                       // 11948
	add v0.4s, v0.4s, v3.4s                      // 11952
	add x27, x27, #4                             // 11956
	cmp x27, #1024                               // 11960
	b.lo .L11920                                 // 11964
	str q0, [x28, #16]                           // 11968 scratch
	ldr s16, [x28, #16]                          // 11972 scratch
	mov x0, v16.d[0]                             // 11976
	add x0, x0, #0                               // 11980
	ldr s16, [x28, #20]                          // 11984 scratch+4
	mov x1, v16.d[0]                             // 11988
	add x0, x0, x1                               // 11992
	ldr s16, [x28, #24]                          // 11996 scratch+8
	mov x1, v16.d[0]                             // 12000
	add x0, x0, x1                               // 12004
	ldr s16, [x28, #28]                          // 12008 scratch+12
	mov x1, v16.d[0]                             // 12012
	add x0, x0, x1                               // 12016
	mov w0, w0                                   // 12020
	ldr x30, [sp], #16                           // 12024
	ret                                          // 12028
	.fill 16, 1, 0

// answer_joint(uint32_t z[restrict 1024], const uint32_t v[1024])
// frame of 32 bytes at x28: arguments and saved values from 0
m_answer_joint:
	str x30, [sp, #-16]!                         // 12048
	// p_low11(z, v);
	ldr x0, [x28]                                // 12052 io
	str x0, [x28, #32]                           // 12056 argument io
	ldr x1, [x28, #8]                            // 12060 z
	str x1, [x28, #40]                           // 12064 argument z
	ldr x2, [x28, #16]                           // 12068 v
	str x2, [x28, #48]                           // 12072 argument v
	add x28, x28, #32                            // 12076
	bl m_low11                                   // 12080
	sub x28, x28, #32                            // 12084
	// p_lower(z, 1024);
	ldr x0, [x28]                                // 12088 io
	str x0, [x28, #32]                           // 12092 argument io
	ldr x1, [x28, #8]                            // 12096 z
	str x1, [x28, #40]                           // 12100 argument a
	mov x2, #1024                                // 12104
	str x2, [x28, #48]                           // 12108 argument a_len
	add x28, x28, #32                            // 12112
	bl m_lower                                   // 12116
	sub x28, x28, #32                            // 12120
	// uint32_t out5_r = p_out5(79, 262065, z);
	ldr x0, [x28]                                // 12124 io
	str x0, [x28, #32]                           // 12128 argument io
	mov x0, #79                                  // 12132
	str x0, [x28, #40]                           // 12136 argument lo
	mov x1, #65457                               // 12140
	movk x1, #3, lsl #16                         // 12144
	str x1, [x28, #48]                           // 12148 argument hi
	ldr x2, [x28, #8]                            // 12152 z
	str x2, [x28, #56]                           // 12156 argument z
	add x28, x28, #32                            // 12160
	bl m_out5                                    // 12164
	sub x28, x28, #32                            // 12168
	// return (0 - out5_r) >> 31;   [out5_r=x0]
	mov x1, #0                                   // 12172
	sub w0, w1, w0                               // 12176
	lsr w0, w0, #31                              // 12180
	ldr x30, [sp], #16                           // 12184
	ret                                          // 12188
	.fill 16, 1, 0

// out5(uint32_t lo, uint32_t hi, const uint32_t z[1024])
// frame of 48 bytes at x28: arguments and saved values from 0, scratch from 32; loops work on 128 bits at a time
m_out5:
	str x30, [sp, #-16]!                         // 12208
	// uint32_t f = 0;
	// for (uint64_t n = 0; n < 1024; n++) {
	//   f += ((z[n] - lo) | (hi - z[n])) >> 30;
	// }
	// return f;
	eor v0.16b, v0.16b, v0.16b                   // 12212
	add x0, x28, #32                             // 12216 &scratch
	add x1, x28, #48                             // 12220 &next frame
.L12224:
	str q0, [x0]                                 // 12224 zeros
	add x0, x0, #16                              // 12228
	cmp x0, x1                                   // 12232
	b.lo .L12224                                 // 12236
	ldr x0, [x28, #8]                            // 12240 lo
	dup v1.4s, w0                                // 12244
	ldr x0, [x28, #16]                           // 12248 hi
	dup v2.4s, w0                                // 12252
	mov x27, #0                                  // 12256
	ldr x26, [x28, #24]                          // 12260 z
.L12264:
	add x0, x26, x27, lsl #2                     // 12264
	ldr q3, [x0]                                 // 12268
	sub v3.4s, v3.4s, v1.4s                      // 12272
	add x0, x26, x27, lsl #2                     // 12276
	ldr q4, [x0]                                 // 12280
	sub v4.4s, v2.4s, v4.4s                      // 12284
	orr v3.16b, v3.16b, v4.16b                   // 12288
	ushr v3.4s, v3.4s, #30                       // 12292
	add v0.4s, v0.4s, v3.4s                      // 12296
	add x27, x27, #4                             // 12300
	cmp x27, #1024                               // 12304
	b.lo .L12264                                 // 12308
	str q0, [x28, #32]                           // 12312 scratch
	ldr s16, [x28, #32]                          // 12316 scratch
	mov x0, v16.d[0]                             // 12320
	add x0, x0, #0                               // 12324
	ldr s16, [x28, #36]                          // 12328 scratch+4
	mov x1, v16.d[0]                             // 12332
	add x0, x0, x1                               // 12336
	ldr s16, [x28, #40]                          // 12340 scratch+8
	mov x1, v16.d[0]                             // 12344
	add x0, x0, x1                               // 12348
	ldr s16, [x28, #44]                          // 12352 scratch+12
	mov x1, v16.d[0]                             // 12356
	add x0, x0, x1                               // 12360
	mov w0, w0                                   // 12364
	ldr x30, [sp], #16                           // 12368
	ret                                          // 12372
	.fill 8, 1, 0

// low11(uint32_t z[restrict 1024], const uint32_t v[1024])
// frame of 32 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_low11:
	str x30, [sp, #-16]!                         // 12384
	// for (uint64_t i = 0; i < 1024; i++) {
	//   z[i] = 8512513 - z[i] - (v[i] & 0x7ff);
	// }
	mov x0, #58369                               // 12388
	movk x0, #129, lsl #16                       // 12392
	dup v0.4s, w0                                // 12396
	mov x1, #2047                                // 12400
	dup v1.4s, w1                                // 12404
	mov x27, #0                                  // 12408
	ldr x26, [x28, #8]                           // 12412 z
	ldr x25, [x28, #16]                          // 12416 v
.L12420:
	add x0, x26, x27, lsl #2                     // 12420
	ldr q2, [x0]                                 // 12424
	sub v2.4s, v0.4s, v2.4s                      // 12428
	add x0, x25, x27, lsl #2                     // 12432
	ldr q3, [x0]                                 // 12436
	and v3.16b, v3.16b, v1.16b                   // 12440
	sub v2.4s, v2.4s, v3.4s                      // 12444
	add x0, x26, x27, lsl #2                     // 12448
	str q2, [x0]                                 // 12452
	add x27, x27, #4                             // 12456
	cmp x27, #1024                               // 12460
	b.lo .L12420                                 // 12464
	mov x0, #0                                   // 12468
	ldr x30, [sp], #16                           // 12472
	ret                                          // 12476
	.fill 16, 1, 0

// lows_joint(uint32_t w[restrict 1024], uint32_t v[restrict 1024], const uint32_t s[1024], const uint32_t c[256])
// frame of 48 bytes at x28: arguments and saved values from 0
m_lows_joint:
	str x30, [sp, #-16]!                         // 12496
	// p_fcmul(v, 1024, s, 1024, c);
	ldr x0, [x28]                                // 12500 io
	str x0, [x28, #48]                           // 12504 argument io
	ldr x1, [x28, #16]                           // 12508 v
	str x1, [x28, #56]                           // 12512 argument v
	mov x2, #1024                                // 12516
	str x2, [x28, #64]                           // 12520 argument v_len
	ldr x3, [x28, #24]                           // 12524 s
	str x3, [x28, #72]                           // 12528 argument s
	str x2, [x28, #80]                           // 12532 argument s_len
	ldr x3, [x28, #32]                           // 12536 c
	str x3, [x28, #88]                           // 12540 argument c
	add x28, x28, #48                            // 12544
	bl m_fcmul                                   // 12548
	sub x28, x28, #48                            // 12552
	// p_lift11(v);
	ldr x0, [x28]                                // 12556 io
	str x0, [x28, #48]                           // 12560 argument io
	ldr x1, [x28, #16]                           // 12564 v
	str x1, [x28, #56]                           // 12568 argument a
	add x28, x28, #48                            // 12572
	bl m_lift11                                  // 12576
	sub x28, x28, #48                            // 12580
	// p_lower(v, 1024);
	ldr x0, [x28]                                // 12584 io
	str x0, [x28, #48]                           // 12588 argument io
	ldr x1, [x28, #16]                           // 12592 v
	str x1, [x28, #56]                           // 12596 argument a
	mov x2, #1024                                // 12600
	str x2, [x28, #64]                           // 12604 argument a_len
	add x28, x28, #48                            // 12608
	bl m_lower                                   // 12612
	sub x28, x28, #48                            // 12616
	// p_high11(w, v);
	ldr x0, [x28]                                // 12620 io
	str x0, [x28, #48]                           // 12624 argument io
	ldr x1, [x28, #8]                            // 12628 w
	str x1, [x28, #56]                           // 12632 argument w
	ldr x2, [x28, #16]                           // 12636 v
	str x2, [x28, #64]                           // 12640 argument v
	add x28, x28, #48                            // 12644
	bl m_high11                                  // 12648
	sub x28, x28, #48                            // 12652
	// p_fold(w, 1024);
	ldr x0, [x28]                                // 12656 io
	str x0, [x28, #48]                           // 12660 argument io
	ldr x1, [x28, #8]                            // 12664 w
	str x1, [x28, #56]                           // 12668 argument a
	mov x2, #1024                                // 12672
	str x2, [x28, #64]                           // 12676 argument a_len
	add x28, x28, #48                            // 12680
	bl m_fold                                    // 12684
	sub x28, x28, #48                            // 12688
	// p_lower(w, 1024);
	ldr x0, [x28]                                // 12692 io
	str x0, [x28, #48]                           // 12696 argument io
	ldr x1, [x28, #8]                            // 12700 w
	str x1, [x28, #56]                           // 12704 argument a
	mov x2, #1024                                // 12708
	str x2, [x28, #64]                           // 12712 argument a_len
	add x28, x28, #48                            // 12716
	bl m_lower                                   // 12720
	sub x28, x28, #48                            // 12724
	// uint32_t lowfails_r = p_lowfails(w);
	ldr x0, [x28]                                // 12728 io
	str x0, [x28, #48]                           // 12732 argument io
	ldr x0, [x28, #8]                            // 12736 w
	str x0, [x28, #56]                           // 12740 argument w
	add x28, x28, #48                            // 12744
	bl m_lowfails                                // 12748
	sub x28, x28, #48                            // 12752
	// return (0 - lowfails_r) >> 31;   [lowfails_r=x0]
	mov x1, #0                                   // 12756
	sub w0, w1, w0                               // 12760
	lsr w0, w0, #31                              // 12764
	ldr x30, [sp], #16                           // 12768
	ret                                          // 12772
	.fill 8, 1, 0

// lowfails(const uint32_t w[1024])
// frame of 32 bytes at x28: arguments and saved values from 0, scratch from 16; loops work on 128 bits at a time
m_lowfails:
	str x30, [sp, #-16]!                         // 12784
	// uint32_t f = 0;
	// for (uint64_t n = 0; n < 1024; n++) {
	//   uint32_t u = p_ftop(w[n]);
	//   uint32_t x = w[n] + 95153 + (u << 12) + (u << 11) - ((u << 17) + (u << 16) + ((u + 20) >> 6));
	//   f += (x | (190306 - x)) >> 30;
	// }
	// return f;
	eor v0.16b, v0.16b, v0.16b                   // 12788
	add x0, x28, #16                             // 12792 &scratch
	add x1, x28, #32                             // 12796 &next frame
.L12800:
	str q0, [x0]                                 // 12800 zeros
	add x0, x0, #16                              // 12804
	cmp x0, x1                                   // 12808
	b.lo .L12800                                 // 12812
	mov x0, #127                                 // 12816
	dup v1.4s, w0                                // 12820
	mov x2, #8388608                             // 12824
	dup v2.4s, w2                                // 12828
	mov x3, #29617                               // 12832
	movk x3, #1, lsl #16                         // 12836
	dup v3.4s, w3                                // 12840
	mov x4, #20                                  // 12844
	dup v4.4s, w4                                // 12848
	mov x5, #59234                               // 12852
	movk x5, #2, lsl #16                         // 12856
	dup v5.4s, w5                                // 12860
	mov x27, #0                                  // 12864
	ldr x26, [x28, #8]                           // 12868 w
.L12872:
	add x0, x26, x27, lsl #2                     // 12872
	ldr q6, [x0]                                 // 12876
	add v6.4s, v6.4s, v1.4s                      // 12880
	ushr v6.4s, v6.4s, #7                        // 12884
	shl v7.4s, v6.4s, #13                        // 12888
	shl v17.4s, v6.4s, #11                       // 12892
	add v7.4s, v7.4s, v17.4s                     // 12896
	shl v17.4s, v6.4s, #10                       // 12900
	add v7.4s, v7.4s, v17.4s                     // 12904
	shl v17.4s, v6.4s, #3                        // 12908
	add v7.4s, v7.4s, v17.4s                     // 12912
	shl v17.4s, v6.4s, #1                        // 12916
	add v7.4s, v7.4s, v17.4s                     // 12920
	add v6.4s, v7.4s, v6.4s                      // 12924
	add v6.4s, v6.4s, v2.4s                      // 12928
	ushr v6.4s, v6.4s, #24                       // 12932
	add x0, x26, x27, lsl #2                     // 12936
	ldr q7, [x0]                                 // 12940
	add v7.4s, v7.4s, v3.4s                      // 12944
	shl v17.4s, v6.4s, #12                       // 12948
	add v7.4s, v7.4s, v17.4s                     // 12952
	shl v17.4s, v6.4s, #11                       // 12956
	add v7.4s, v7.4s, v17.4s                     // 12960
	shl v17.4s, v6.4s, #17                       // 12964
	shl v18.4s, v6.4s, #16                       // 12968
	add v17.4s, v17.4s, v18.4s                   // 12972
	add v6.4s, v6.4s, v4.4s                      // 12976
	ushr v6.4s, v6.4s, #6                        // 12980
	add v6.4s, v17.4s, v6.4s                     // 12984
	sub v6.4s, v7.4s, v6.4s                      // 12988
	sub v7.4s, v5.4s, v6.4s                      // 12992
	orr v6.16b, v6.16b, v7.16b                   // 12996
	ushr v6.4s, v6.4s, #30                       // 13000
	add v0.4s, v0.4s, v6.4s                      // 13004
	add x27, x27, #4                             // 13008
	cmp x27, #1024                               // 13012
	b.lo .L12872                                 // 13016
	str q0, [x28, #16]                           // 13020 scratch
	ldr s16, [x28, #16]                          // 13024 scratch
	mov x0, v16.d[0]                             // 13028
	add x0, x0, #0                               // 13032
	ldr s16, [x28, #20]                          // 13036 scratch+4
	mov x1, v16.d[0]                             // 13040
	add x0, x0, x1                               // 13044
	ldr s16, [x28, #24]                          // 13048 scratch+8
	mov x1, v16.d[0]                             // 13052
	add x0, x0, x1                               // 13056
	ldr s16, [x28, #28]                          // 13060 scratch+12
	mov x1, v16.d[0]                             // 13064
	add x0, x0, x1                               // 13068
	mov w0, w0                                   // 13072
	ldr x30, [sp], #16                           // 13076
	ret                                          // 13080
	.fill 4, 1, 0

// high11(uint32_t w[restrict 1024], const uint32_t v[1024])
// frame of 32 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_high11:
	str x30, [sp, #-16]!                         // 13088
	// for (uint64_t i = 0; i < 1024; i++) {
	//   w[i] = w[i] + 8381441 - (v[i] >> 11);
	// }
	mov x0, #58369                               // 13092
	movk x0, #127, lsl #16                       // 13096
	dup v0.4s, w0                                // 13100
	mov x27, #0                                  // 13104
	ldr x26, [x28, #8]                           // 13108 w
	ldr x25, [x28, #16]                          // 13112 v
.L13116:
	add x0, x26, x27, lsl #2                     // 13116
	ldr q1, [x0]                                 // 13120
	add v1.4s, v1.4s, v0.4s                      // 13124
	add x0, x25, x27, lsl #2                     // 13128
	ldr q2, [x0]                                 // 13132
	ushr v2.4s, v2.4s, #11                       // 13136
	sub v1.4s, v1.4s, v2.4s                      // 13140
	add x0, x26, x27, lsl #2                     // 13144
	str q1, [x0]                                 // 13148
	add x27, x27, #4                             // 13152
	cmp x27, #1024                               // 13156
	b.lo .L13116                                 // 13160
	mov x0, #0                                   // 13164
	ldr x30, [sp], #16                           // 13168
	ret                                          // 13172
	.fill 8, 1, 0

// lift11(uint32_t a[restrict 1024])
// frame of 16 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_lift11:
	str x30, [sp, #-16]!                         // 13184
	// for (uint64_t i = 0; i < 1024; i++) {
	//   a[i] += 2098176;
	// }
	mov x0, #1024                                // 13188
	movk x0, #32, lsl #16                        // 13192
	dup v0.4s, w0                                // 13196
	mov x27, #0                                  // 13200
	ldr x26, [x28, #8]                           // 13204 a
.L13208:
	add x0, x26, x27, lsl #2                     // 13208
	ldr q1, [x0]                                 // 13212
	add v1.4s, v1.4s, v0.4s                      // 13216
	add x0, x26, x27, lsl #2                     // 13220
	str q1, [x0]                                 // 13224
	add x27, x27, #4                             // 13228
	cmp x27, #1024                               // 13232
	b.lo .L13208                                 // 13236
	mov x0, #0                                   // 13240
	ldr x30, [sp], #16                           // 13244
	ret                                          // 13248
	.fill 12, 1, 0

// fcmul(uint32_t *restrict v, uint64_t v_len, const uint32_t *s, uint64_t s_len, const uint32_t c[256])
// frame of 48 bytes at x28: arguments and saved values from 0
m_fcmul:
	str x30, [sp, #-16]!                         // 13264
	// for (uint64_t i = 0, i_end = v_len >> 8; i < i_end; i++) {
	ldr x0, [x28, #16]                           // 13268 v_len
	lsr x0, x0, #8                               // 13272
	cmp x0, #0                                   // 13276
	b.ls .L13468                                 // 13280
	str x0, [x28, #16]                           // 13284 i_end
	mov x27, #0                                  // 13288
	ldr x26, [x28, #8]                           // 13292 v
	ldr x25, [x28, #24]                          // 13296 s
	ldr x24, [x28, #40]                          // 13300 c
.L13304:
	//   for (uint64_t j = 0; j < 256; j++) {
	mov x23, #0                                  // 13304
	mov x22, #256                                // 13308
	mov x21, #57343                              // 13312
	movk x21, #64639, lsl #16                    // 13316
	mov x20, #57345                              // 13320
	movk x20, #127, lsl #16                      // 13324
.L13328:
	//     uint32_t mont_r = p_mont((uint64_t)c[j] * s[256 * i + j]);   [c=x24 j=x23 i=x27 s=x25]
	ldr s16, [x24, x23, lsl #2]                  // 13328 c
	mov x0, v16.d[0]                             // 13332
	mul x1, x22, x27                             // 13336
	add x1, x1, x23                              // 13340
	ldr s16, [x25, x1, lsl #2]                   // 13344 s
	mov x1, v16.d[0]                             // 13348
	mul x0, x0, x1                               // 13352
	//       mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x0]
	mov w1, w0                                   // 13356
	mul w1, w1, w21                              // 13360
	//       mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x1 p=x0]
	mul x1, x1, x20                              // 13364
	add x0, x0, x1                               // 13368
	lsr x0, x0, #32                              // 13372
	//     v[256 * i + j] = mont_r;   [i=x27 j=x23 v=x26 mont_r=x0]
	mul x1, x22, x27                             // 13376
	add x1, x1, x23                              // 13380
	str w0, [x26, x1, lsl #2]                    // 13384 v
	//   }   [j=x23]
	add x23, x23, #1                             // 13388
	cmp x23, #256                                // 13392
	b.lo .L13328                                 // 13396
	//   p_backward(v + 256 * i);   [i=x27 v=x26]
	mul x0, x22, x27                             // 13400
	add x0, x26, x0, lsl #2                      // 13404
	str x27, [x28, #32]                          // 13408 i
	str x0, [x28, #56]                           // 13412 argument a
	ldr x0, [x28]                                // 13416 io
	str x0, [x28, #48]                           // 13420 argument io
	add x28, x28, #48                            // 13424
	bl m_backward                                // 13428
	sub x28, x28, #48                            // 13432
	// }
	ldr x0, [x28, #32]                           // 13436 i
	add x27, x0, #1                              // 13440
	ldr x26, [x28, #8]                           // 13444 v
	ldr x25, [x28, #24]                          // 13448 s
	ldr x24, [x28, #40]                          // 13452 c
	ldr x0, [x28, #16]                           // 13456 i_end
	cmp x27, x0                                  // 13460
	b.lo .L13304                                 // 13464
.L13468:
	mov x0, #0                                   // 13468
	ldr x30, [sp], #16                           // 13472
	ret                                          // 13476
	.fill 8, 1, 0

// open_ball(uint32_t c[restrict 256], const uint8_t ct[32])
// frame of 288 bytes at x28: arguments and saved values from 0, s from 32
m_open_ball:
	str x30, [sp, #-16]!                         // 13488
	eor v0.16b, v0.16b, v0.16b                   // 13492
	add x0, x28, #32                             // 13496 &s
	add x1, x28, #288                            // 13500 &next frame
.L13504:
	str q0, [x0]                                 // 13504 zeros
	add x0, x0, #16                              // 13508
	cmp x0, x1                                   // 13512
	b.lo .L13504                                 // 13516
	// p_shake256_1(ct, 32, s, 256);
	ldr x0, [x28]                                // 13520 io
	str x0, [x28, #288]                          // 13524 argument io
	ldr x2, [x28, #16]                           // 13528 ct
	str x2, [x28, #296]                          // 13532 argument m0
	mov x2, #32                                  // 13536
	str x2, [x28, #304]                          // 13540 argument m0_len
	add x3, x28, #32                             // 13544 &s
	str x3, [x28, #312]                          // 13548 argument out
	mov x4, #256                                 // 13552
	str x4, [x28, #320]                          // 13556 argument out_len
	add x28, x28, #288                           // 13560
	bl m_shake256_1                              // 13564
	sub x28, x28, #288                           // 13568
	// p_vzero(c, 256);
	ldr x0, [x28]                                // 13572 io
	str x0, [x28, #288]                          // 13576 argument io
	ldr x1, [x28, #8]                            // 13580 c
	str x1, [x28, #296]                          // 13584 argument a
	mov x2, #256                                 // 13588
	str x2, [x28, #304]                          // 13592 argument a_len
	add x28, x28, #288                           // 13596
	bl m_vzero                                   // 13600
	sub x28, x28, #288                           // 13604
	// uint64_t signs = p_load64(s);
	//   load64: uint32_t load32_r = p_load32(s);
	//   load64: uint32_t load32_r_2 = p_load32(s + 4);
	//   load64: return load32_r + ((uint64_t)load32_r_2 << 32);
	ldr x0, [x28, #32]                           // 13608 s
	// uint64_t i = 217;
	// for (uint64_t t = 8; t < 256; t++) {
	mov x27, #217                                // 13612
	mov x26, #8                                  // 13616
	ldr x25, [x28, #8]                           // 13620 c
	add x24, x28, #32                            // 13624 &s
	mov x23, #57343                              // 13628
	movk x23, #127, lsl #16                      // 13632
.L13636:
	//   uint64_t j = s[t];   [t=x26]
	ldrb w1, [x24, x26]                          // 13636 s
	//   if (i < 256 && j <= i) {   [i=x27 j=x1]
	cmp x27, #256                                // 13640
	cset w2, lo                                  // 13644
	cmp x1, x27                                  // 13648
	cset w3, ls                                  // 13652
	and w2, w2, w3                               // 13656
	cmp x2, #0                                   // 13660
	b.eq .L13708                                 // 13664
	//     c[i] = c[j];   [c=x25 j=x1 i=x27]
	ldr s16, [x25, x1, lsl #2]                   // 13668 c
	mov x2, v16.d[0]                             // 13672
	str w2, [x25, x27, lsl #2]                   // 13676 c
	//     c[j] = (uint32_t)(1 + 8380415 * ((signs >> (i - 217)) & 1));   [i=x27 signs=x0 c=x25 j=x1]
	sub x2, x27, #217                            // 13680
	lsr x2, x0, x2                               // 13684
	and x2, x2, #0x1                             // 13688
	mul x2, x23, x2                              // 13692
	add x2, x2, #1                               // 13696
	str w2, [x25, x1, lsl #2]                    // 13700 c
	//     i += 1;   [i=x27]
	add x27, x27, #1                             // 13704
.L13708:
	// }   [t=x26]
	add x26, x26, #1                             // 13708
	cmp x26, #256                                // 13712
	b.lo .L13636                                 // 13716
	// p_fntt(c);   [c=x25]
	str x27, [x28, #16]                          // 13720 i
	str x25, [x28, #296]                         // 13724 argument a
	ldr x0, [x28]                                // 13728 io
	str x0, [x28, #288]                          // 13732 argument io
	add x28, x28, #288                           // 13736
	bl m_fntt                                    // 13740
	sub x28, x28, #288                           // 13744
	// return i >> 8;
	ldr x0, [x28, #16]                           // 13748 i
	lsr x0, x0, #8                               // 13752
	ldr x30, [sp], #16                           // 13756
	ret                                          // 13760
	.fill 12, 1, 0

// vzero(uint32_t *restrict a, uint64_t a_len)
// frame of 32 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_vzero:
	str x30, [sp, #-16]!                         // 13776
	// for (uint64_t i = 0; i < a_len; i++) {
	//   a[i] = 0;
	// }
	ldr x0, [x28, #16]                           // 13780 a_len
	and x1, x0, #0x3                             // 13784
	sub x1, x0, x1                               // 13788
	cmp x1, #0                                   // 13792
	b.ls .L13832                                 // 13796
	mov x27, #0                                  // 13800
	ldr x26, [x28, #8]                           // 13804 a
.L13808:
	add x2, x26, x27, lsl #2                     // 13808
	eor v0.16b, v0.16b, v0.16b                   // 13812
	str q0, [x2]                                 // 13816
	add x27, x27, #4                             // 13820
	cmp x27, x1                                  // 13824
	b.lo .L13808                                 // 13828
.L13832:
	cmp x1, x0                                   // 13832
	b.hs .L13868                                 // 13836
	ldr x27, [x28, #8]                           // 13840 a
	mov x26, #0                                  // 13844
.L13848:
	add x2, x27, x1, lsl #2                      // 13848
	str w26, [x2]                                // 13852
	add x1, x1, #1                               // 13856
	cmp x1, x0                                   // 13860
	b.lo .L13848                                 // 13864
.L13868:
	mov x0, #0                                   // 13868
	ldr x30, [sp], #16                           // 13872
	ret                                          // 13876
	.fill 8, 1, 0

// commit_to(uint64_t k, uint8_t ct[restrict 32], uint32_t y[restrict 1024], uint32_t w[restrict 1024], const uint32_t A[4096], const uint8_t mu[64], const uint8_t rho[64])
// frame of 4928 bytes at x28: arguments and saved values from 0, b from 64, v from 832
m_commit_to:
	str x30, [sp, #-16]!                         // 13888
	eor v0.16b, v0.16b, v0.16b                   // 13892
	add x0, x28, #64                             // 13896 &b
	add x1, x28, #1, lsl #12                     // 13900
	add x1, x1, #832                             // 13904 &next frame
.L13908:
	str q0, [x0]                                 // 13908 zeros
	add x0, x0, #16                              // 13912
	cmp x0, x1                                   // 13916
	b.lo .L13908                                 // 13920
	// p_mask(k, y, rho);
	ldr x0, [x28]                                // 13924 io
	str x0, [x28, #4928]                         // 13928 argument io
	ldr x2, [x28, #8]                            // 13932 k
	str x2, [x28, #4936]                         // 13936 argument k
	ldr x2, [x28, #24]                           // 13940 y
	str x2, [x28, #4944]                         // 13944 argument y
	ldr x3, [x28, #56]                           // 13948 rho
	str x3, [x28, #4952]                         // 13952 argument rho
	add x28, x28, #1, lsl #12                    // 13956
	add x28, x28, #832                           // 13960
	bl m_mask                                    // 13964
	sub x28, x28, #1, lsl #12                    // 13968
	sub x28, x28, #832                           // 13972
	// p_famul(w, A, y);
	ldr x0, [x28]                                // 13976 io
	str x0, [x28, #4928]                         // 13980 argument io
	ldr x1, [x28, #32]                           // 13984 w
	str x1, [x28, #4936]                         // 13988 argument w
	ldr x2, [x28, #40]                           // 13992 A
	str x2, [x28, #4944]                         // 13996 argument A
	ldr x2, [x28, #24]                           // 14000 y
	str x2, [x28, #4952]                         // 14004 argument y
	add x28, x28, #1, lsl #12                    // 14008
	add x28, x28, #832                           // 14012
	bl m_famul                                   // 14016
	sub x28, x28, #1, lsl #12                    // 14020
	sub x28, x28, #832                           // 14024
	// p_tops(v, w);
	ldr x0, [x28]                                // 14028 io
	str x0, [x28, #4928]                         // 14032 argument io
	add x1, x28, #832                            // 14036 &v
	str x1, [x28, #4936]                         // 14040 argument a
	ldr x2, [x28, #32]                           // 14044 w
	str x2, [x28, #4944]                         // 14048 argument b
	add x28, x28, #1, lsl #12                    // 14052
	add x28, x28, #832                           // 14056
	bl m_tops                                    // 14060
	sub x28, x28, #1, lsl #12                    // 14064
	sub x28, x28, #832                           // 14068
	// p_wrap44(v);
	ldr x0, [x28]                                // 14072 io
	str x0, [x28, #4928]                         // 14076 argument io
	add x1, x28, #832                            // 14080 &v
	str x1, [x28, #4936]                         // 14084 argument a
	add x28, x28, #1, lsl #12                    // 14088
	add x28, x28, #832                           // 14092
	bl m_wrap44                                  // 14096
	sub x28, x28, #1, lsl #12                    // 14100
	sub x28, x28, #832                           // 14104
	// p_pack(6, b, 768, v, 1024);
	ldr x0, [x28]                                // 14108 io
	str x0, [x28, #4928]                         // 14112 argument io
	mov x1, #6                                   // 14116
	str x1, [x28, #4936]                         // 14120 argument c
	add x2, x28, #64                             // 14124 &b
	str x2, [x28, #4944]                         // 14128 argument o
	mov x3, #768                                 // 14132
	str x3, [x28, #4952]                         // 14136 argument o_len
	add x4, x28, #832                            // 14140 &v
	str x4, [x28, #4960]                         // 14144 argument a
	mov x5, #1024                                // 14148
	str x5, [x28, #4968]                         // 14152 argument a_len
	add x28, x28, #1, lsl #12                    // 14156
	add x28, x28, #832                           // 14160
	bl m_pack                                    // 14164
	sub x28, x28, #1, lsl #12                    // 14168
	sub x28, x28, #832                           // 14172
	// p_shake256_2(mu, 64, b, 768, ct, 32);
	ldr x0, [x28]                                // 14176 io
	str x0, [x28, #4928]                         // 14180 argument io
	ldr x0, [x28, #48]                           // 14184 mu
	str x0, [x28, #4936]                         // 14188 argument m0
	mov x0, #64                                  // 14192
	str x0, [x28, #4944]                         // 14196 argument m0_len
	add x1, x28, #64                             // 14200 &b
	str x1, [x28, #4952]                         // 14204 argument m1
	mov x2, #768                                 // 14208
	str x2, [x28, #4960]                         // 14212 argument m1_len
	ldr x3, [x28, #16]                           // 14216 ct
	str x3, [x28, #4968]                         // 14220 argument out
	mov x3, #32                                  // 14224
	str x3, [x28, #4976]                         // 14228 argument out_len
	add x28, x28, #1, lsl #12                    // 14232
	add x28, x28, #832                           // 14236
	bl m_shake256_2                              // 14240
	sub x28, x28, #1, lsl #12                    // 14244
	sub x28, x28, #832                           // 14248
	mov x0, #0                                   // 14252
	ldr x30, [sp], #16                           // 14256
	ret                                          // 14260
	.fill 8, 1, 0

// wrap44(uint32_t a[restrict 1024])
// frame of 16 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_wrap44:
	str x30, [sp, #-16]!                         // 14272
	// for (uint64_t n = 0; n < 1024; n++) {
	//   a[n] &= (a[n] - 44) >> 26;
	// }
	mov x0, #44                                  // 14276
	dup v0.4s, w0                                // 14280
	mov x27, #0                                  // 14284
	ldr x26, [x28, #8]                           // 14288 a
.L14292:
	add x0, x26, x27, lsl #2                     // 14292
	ldr q1, [x0]                                 // 14296
	add x0, x26, x27, lsl #2                     // 14300
	ldr q2, [x0]                                 // 14304
	sub v2.4s, v2.4s, v0.4s                      // 14308
	ushr v2.4s, v2.4s, #26                       // 14312
	and v1.16b, v1.16b, v2.16b                   // 14316
	add x0, x26, x27, lsl #2                     // 14320
	str q1, [x0]                                 // 14324
	add x27, x27, #4                             // 14328
	cmp x27, #1024                               // 14332
	b.lo .L14292                                 // 14336
	mov x0, #0                                   // 14340
	ldr x30, [sp], #16                           // 14344
	ret                                          // 14348
	.fill 16, 1, 0

// tops(uint32_t a[restrict 1024], const uint32_t b[1024])
// frame of 32 bytes at x28: arguments and saved values from 0
m_tops:
	str x30, [sp, #-16]!                         // 14368
	// for (uint64_t n = 0; n < 1024; n++) {
	mov x27, #0                                  // 14372
	ldr x26, [x28, #8]                           // 14376 a
	ldr x25, [x28, #16]                          // 14380 b
.L14384:
	//   uint32_t ftop_r = p_ftop(b[n]);   [b=x25 n=x27]
	ldr s16, [x25, x27, lsl #2]                  // 14384 b
	mov x0, v16.d[0]                             // 14388
	//     ftop: uint32_t x = (a + 127) >> 7;   [a=x0]
	add w0, w0, #127                             // 14392
	lsr w0, w0, #7                               // 14396
	//     ftop: return ((x << 13) + (x << 11) + (x << 10) + (x << 3) + (x << 1) + x + 8388608) >> 24;   [x=x0]
	lsl w1, w0, #13                              // 14400
	lsl w2, w0, #11                              // 14404
	add w1, w1, w2                               // 14408
	lsl w2, w0, #10                              // 14412
	add w1, w1, w2                               // 14416
	lsl w2, w0, #3                               // 14420
	add w1, w1, w2                               // 14424
	lsl w2, w0, #1                               // 14428
	add w1, w1, w2                               // 14432
	add w0, w1, w0                               // 14436
	add w0, w0, #2048, lsl #12                   // 14440
	lsr w0, w0, #24                              // 14444
	//   a[n] = ftop_r;   [a=x26 n=x27 ftop_r=x0]
	str w0, [x26, x27, lsl #2]                   // 14448 a
	// }   [n=x27]
	add x27, x27, #1                             // 14452
	cmp x27, #1024                               // 14456
	b.lo .L14384                                 // 14460
	mov x0, #0                                   // 14464
	ldr x30, [sp], #16                           // 14468
	ret                                          // 14472
	.fill 4, 1, 0

// mask(uint64_t k, uint32_t y[restrict 1024], const uint8_t rho[64])
// frame of 640 bytes at x28: arguments and saved values from 0, b from 48, ix from 624
m_mask:
	str x30, [sp, #-16]!                         // 14480
	eor v0.16b, v0.16b, v0.16b                   // 14484
	add x0, x28, #48                             // 14488 &b
	add x1, x28, #640                            // 14492 &next frame
.L14496:
	str q0, [x0]                                 // 14496 zeros
	add x0, x0, #16                              // 14500
	cmp x0, x1                                   // 14504
	b.lo .L14496                                 // 14508
	// for (uint64_t r = 0; r < 4; r++) {
	mov x27, #0                                  // 14512
	ldr x26, [x28]                               // 14516 io
	ldr x25, [x28, #8]                           // 14520 k
	ldr x24, [x28, #24]                          // 14524 rho
.L14528:
	//   ix[0] = (uint8_t)(k + r);   [k=x25 r=x27]
	add x0, x25, x27                             // 14528
	uxtb w0, w0                                  // 14532
	strb w0, [x28, #624]                         // 14536 ix
	//   ix[1] = (uint8_t)((k + r) >> 8);   [k=x25 r=x27]
	add x0, x25, x27                             // 14540
	lsr x0, x0, #8                               // 14544
	uxtb w0, w0                                  // 14548
	strb w0, [x28, #625]                         // 14552 ix+1
	//   p_shake256_2(rho, 64, ix, 2, b, 576);   [rho=x24 io=x26]
	str x27, [x28, #32]                          // 14556 r
	str x26, [x28, #640]                         // 14560 argument io
	str x24, [x28, #648]                         // 14564 argument m0
	mov x0, #64                                  // 14568
	str x0, [x28, #656]                          // 14572 argument m0_len
	add x1, x28, #624                            // 14576 &ix
	str x1, [x28, #664]                          // 14580 argument m1
	mov x2, #2                                   // 14584
	str x2, [x28, #672]                          // 14588 argument m1_len
	add x3, x28, #48                             // 14592 &b
	str x3, [x28, #680]                          // 14596 argument out
	mov x4, #576                                 // 14600
	str x4, [x28, #688]                          // 14604 argument out_len
	add x28, x28, #640                           // 14608
	bl m_shake256_2                              // 14612
	sub x28, x28, #640                           // 14616
	//   p_unpack18(y + 256 * r, 256, b, 576);
	mov x0, #256                                 // 14620
	ldr x1, [x28, #32]                           // 14624 r
	mul x2, x0, x1                               // 14628
	ldr x3, [x28, #16]                           // 14632 y
	add x2, x3, x2, lsl #2                       // 14636
	str x2, [x28, #648]                          // 14640 argument a
	str x0, [x28, #656]                          // 14644 argument a_len
	ldr x2, [x28]                                // 14648 io
	str x2, [x28, #640]                          // 14652 argument io
	add x4, x28, #48                             // 14656 &b
	str x4, [x28, #664]                          // 14660 argument o
	mov x5, #576                                 // 14664
	str x5, [x28, #672]                          // 14668 argument o_len
	add x28, x28, #640                           // 14672
	bl m_unpack18                                // 14676
	sub x28, x28, #640                           // 14680
	// }
	ldr x0, [x28, #32]                           // 14684 r
	add x27, x0, #1                              // 14688
	ldr x26, [x28]                               // 14692 io
	ldr x25, [x28, #8]                           // 14696 k
	ldr x24, [x28, #24]                          // 14700 rho
	cmp x27, #4                                  // 14704
	b.lo .L14528                                 // 14708
	// p_ffrom(131072, y, 1024);   [io=x26]
	str x26, [x28, #640]                         // 14712 argument io
	mov x0, #131072                              // 14716
	str x0, [x28, #648]                          // 14720 argument x
	ldr x1, [x28, #16]                           // 14724 y
	str x1, [x28, #656]                          // 14728 argument a
	mov x1, #1024                                // 14732
	str x1, [x28, #664]                          // 14736 argument a_len
	add x28, x28, #640                           // 14740
	bl m_ffrom                                   // 14744
	sub x28, x28, #640                           // 14748
	mov x0, #0                                   // 14752
	ldr x30, [sp], #16                           // 14756
	ret                                          // 14760
	.fill 4, 1, 0

// unpack18(uint32_t *restrict a, uint64_t a_len, const uint8_t *o, uint64_t o_len)
// frame of 48 bytes at x28: arguments and saved values from 0
m_unpack18:
	str x30, [sp, #-16]!                         // 14768
	// for (uint64_t i = 0, i_end = a_len >> 2; i < i_end; i++) {
	ldr x0, [x28, #16]                           // 14772 a_len
	lsr x0, x0, #2                               // 14776
	cmp x0, #0                                   // 14780
	b.ls .L14920                                 // 14784
	mov x27, #0                                  // 14788
	ldr x26, [x28, #8]                           // 14792 a
	ldr x25, [x28, #24]                          // 14796 o
	mov x24, #4                                  // 14800
	mov x23, #9                                  // 14804
.L14808:
	//   uint64_t x = p_load64(o + 9 * i);   [i=x27 o=x25]
	mul x1, x23, x27                             // 14808
	add x1, x25, x1                              // 14812
	//     load64: uint32_t load32_r = p_load32(s);
	//     load64: uint32_t load32_r_2 = p_load32(s + 4);
	//     load64: return load32_r + ((uint64_t)load32_r_2 << 32);
	ldr x1, [x1]                                 // 14816
	//   a[4 * i] = (uint32_t)(x & 0x3ffff);   [i=x27 x=x1 a=x26]
	mul x2, x24, x27                             // 14820
	and x3, x1, #0x3ffff                         // 14824
	str w3, [x26, x2, lsl #2]                    // 14828 a
	//   a[4 * i + 1] = (uint32_t)((x >> 18) & 0x3ffff);   [i=x27 x=x1 a=x26]
	mul x2, x24, x27                             // 14832
	lsr x3, x1, #18                              // 14836
	and x3, x3, #0x3ffff                         // 14840
	add x4, x26, #4                              // 14844
	str w3, [x4, x2, lsl #2]                     // 14848
	//   a[4 * i + 2] = (uint32_t)((x >> 36) & 0x3ffff);   [i=x27 x=x1 a=x26]
	mul x2, x24, x27                             // 14852
	lsr x1, x1, #36                              // 14856
	and x1, x1, #0x3ffff                         // 14860
	add x3, x26, #8                              // 14864
	str w1, [x3, x2, lsl #2]                     // 14868
	//   uint32_t load32_r = p_load32(o + (9 * i + 5));   [i=x27 o=x25]
	mul x1, x23, x27                             // 14872
	add x2, x25, #5                              // 14876
	add x1, x2, x1                               // 14880
	//     load32: return s[0] + ((uint32_t)s[1] << 8) + ((uint32_t)s[2] << 16) + ((uint32_t)s[3] << 24);
	ldr s16, [x1]                                // 14884
	mov x1, v16.d[0]                             // 14888
	//   a[4 * i + 3] = load32_r >> 14;   [i=x27 load32_r=x1 a=x26]
	mul x2, x24, x27                             // 14892
	lsr w1, w1, #14                              // 14896
	add x3, x26, #12                             // 14900
	str w1, [x3, x2, lsl #2]                     // 14904
	// }   [i=x27 i_end=x0]
	add x27, x27, #1                             // 14908
	cmp x27, x0                                  // 14912
	b.lo .L14808                                 // 14916
.L14920:
	mov x0, #0                                   // 14920
	ldr x30, [sp], #16                           // 14924
	ret                                          // 14928
	.fill 12, 1, 0

// unpack13(uint32_t *restrict a, uint64_t a_len, const uint8_t *o, uint64_t o_len)
// frame of 48 bytes at x28: arguments and saved values from 0
m_unpack13:
	str x30, [sp, #-16]!                         // 14944
	// for (uint64_t i = 0, i_end = a_len >> 3; i < i_end; i++) {
	ldr x0, [x28, #16]                           // 14948 a_len
	lsr x0, x0, #3                               // 14952
	cmp x0, #0                                   // 14956
	b.ls .L15172                                 // 14960
	mov x27, #0                                  // 14964
	ldr x26, [x28, #8]                           // 14968 a
	ldr x25, [x28, #24]                          // 14972 o
	mov x24, #8                                  // 14976
	mov x23, #13                                 // 14980
.L14984:
	//   uint64_t x = p_load64(o + 13 * i);   [i=x27 o=x25]
	mul x1, x23, x27                             // 14984
	add x1, x25, x1                              // 14988
	//     load64: uint32_t load32_r = p_load32(s);
	//     load64: uint32_t load32_r_2 = p_load32(s + 4);
	//     load64: return load32_r + ((uint64_t)load32_r_2 << 32);
	ldr x1, [x1]                                 // 14992
	//   uint64_t y = p_load64(o + (13 * i + 5));   [i=x27 o=x25]
	mul x2, x23, x27                             // 14996
	add x3, x25, #5                              // 15000
	add x2, x3, x2                               // 15004
	//     load64: uint32_t load32_r = p_load32(s);
	//     load64: uint32_t load32_r_2 = p_load32(s + 4);
	//     load64: return load32_r + ((uint64_t)load32_r_2 << 32);
	ldr x2, [x2]                                 // 15008
	//   a[8 * i] = (uint32_t)(x & 0x1fff);   [i=x27 x=x1 a=x26]
	mul x3, x24, x27                             // 15012
	and x4, x1, #0x1fff                          // 15016
	str w4, [x26, x3, lsl #2]                    // 15020 a
	//   a[8 * i + 1] = (uint32_t)((x >> 13) & 0x1fff);   [i=x27 x=x1 a=x26]
	mul x3, x24, x27                             // 15024
	lsr x4, x1, #13                              // 15028
	and x4, x4, #0x1fff                          // 15032
	add x5, x26, #4                              // 15036
	str w4, [x5, x3, lsl #2]                     // 15040
	//   a[8 * i + 2] = (uint32_t)((x >> 26) & 0x1fff);   [i=x27 x=x1 a=x26]
	mul x3, x24, x27                             // 15044
	lsr x4, x1, #26                              // 15048
	and x4, x4, #0x1fff                          // 15052
	add x5, x26, #8                              // 15056
	str w4, [x5, x3, lsl #2]                     // 15060
	//   a[8 * i + 3] = (uint32_t)((x >> 39) & 0x1fff);   [i=x27 x=x1 a=x26]
	mul x3, x24, x27                             // 15064
	lsr x1, x1, #39                              // 15068
	and x1, x1, #0x1fff                          // 15072
	add x4, x26, #12                             // 15076
	str w1, [x4, x3, lsl #2]                     // 15080
	//   a[8 * i + 4] = (uint32_t)((y >> 12) & 0x1fff);   [i=x27 y=x2 a=x26]
	mul x1, x24, x27                             // 15084
	lsr x3, x2, #12                              // 15088
	and x3, x3, #0x1fff                          // 15092
	add x4, x26, #16                             // 15096
	str w3, [x4, x1, lsl #2]                     // 15100
	//   a[8 * i + 5] = (uint32_t)((y >> 25) & 0x1fff);   [i=x27 y=x2 a=x26]
	mul x1, x24, x27                             // 15104
	lsr x3, x2, #25                              // 15108
	and x3, x3, #0x1fff                          // 15112
	add x4, x26, #20                             // 15116
	str w3, [x4, x1, lsl #2]                     // 15120
	//   a[8 * i + 6] = (uint32_t)((y >> 38) & 0x1fff);   [i=x27 y=x2 a=x26]
	mul x1, x24, x27                             // 15124
	lsr x3, x2, #38                              // 15128
	and x3, x3, #0x1fff                          // 15132
	add x4, x26, #24                             // 15136
	str w3, [x4, x1, lsl #2]                     // 15140
	//   a[8 * i + 7] = (uint32_t)(y >> 51);   [i=x27 y=x2 a=x26]
	mul x1, x24, x27                             // 15144
	lsr x2, x2, #51                              // 15148
	add x3, x26, #28                             // 15152
	str w2, [x3, x1, lsl #2]                     // 15156
	// }   [i=x27 i_end=x0]
	add x27, x27, #1                             // 15160
	cmp x27, x0                                  // 15164
	b.lo .L14984                                 // 15168
.L15172:
	mov x0, #0                                   // 15172
	ldr x30, [sp], #16                           // 15176
	ret                                          // 15180
	.fill 16, 1, 0

// secrets(uint32_t s[restrict 1024], const uint8_t x[768])
// frame of 4128 bytes at x28: arguments and saved values from 0, t from 32
m_secrets:
	str x30, [sp, #-16]!                         // 15200
	eor v0.16b, v0.16b, v0.16b                   // 15204
	add x0, x28, #32                             // 15208 &t
	add x1, x28, #1, lsl #12                     // 15212
	add x1, x1, #32                              // 15216 &next frame
.L15220:
	str q0, [x0]                                 // 15220 zeros
	add x0, x0, #16                              // 15224
	cmp x0, x1                                   // 15228
	b.lo .L15220                                 // 15232
	// p_unpack3(t, 1024, x, 384);
	ldr x0, [x28]                                // 15236 io
	str x0, [x28, #4128]                         // 15240 argument io
	add x2, x28, #32                             // 15244 &t
	str x2, [x28, #4136]                         // 15248 argument a
	mov x3, #1024                                // 15252
	str x3, [x28, #4144]                         // 15256 argument a_len
	ldr x4, [x28, #16]                           // 15260 x
	str x4, [x28, #4152]                         // 15264 argument o
	mov x5, #384                                 // 15268
	str x5, [x28, #4160]                         // 15272 argument o_len
	add x28, x28, #1, lsl #12                    // 15276
	add x28, x28, #32                            // 15280
	bl m_unpack3                                 // 15284
	sub x28, x28, #1, lsl #12                    // 15288
	sub x28, x28, #32                            // 15292
	// p_unpack3(s, 1024, x + 384, 384);
	ldr x0, [x28, #16]                           // 15296 x
	add x0, x0, #384                             // 15300
	str x0, [x28, #4152]                         // 15304 argument o
	ldr x0, [x28]                                // 15308 io
	str x0, [x28, #4128]                         // 15312 argument io
	ldr x1, [x28, #8]                            // 15316 s
	str x1, [x28, #4136]                         // 15320 argument a
	mov x2, #1024                                // 15324
	str x2, [x28, #4144]                         // 15328 argument a_len
	mov x3, #384                                 // 15332
	str x3, [x28, #4160]                         // 15336 argument o_len
	add x28, x28, #1, lsl #12                    // 15340
	add x28, x28, #32                            // 15344
	bl m_unpack3                                 // 15348
	sub x28, x28, #1, lsl #12                    // 15352
	sub x28, x28, #32                            // 15356
	// p_joint(s, t);
	ldr x0, [x28]                                // 15360 io
	str x0, [x28, #4128]                         // 15364 argument io
	ldr x1, [x28, #8]                            // 15368 s
	str x1, [x28, #4136]                         // 15372 argument a
	add x2, x28, #32                             // 15376 &t
	str x2, [x28, #4144]                         // 15380 argument b
	add x28, x28, #1, lsl #12                    // 15384
	add x28, x28, #32                            // 15388
	bl m_joint                                   // 15392
	sub x28, x28, #1, lsl #12                    // 15396
	sub x28, x28, #32                            // 15400
	// p_lower(s, 1024);
	ldr x0, [x28]                                // 15404 io
	str x0, [x28, #4128]                         // 15408 argument io
	ldr x1, [x28, #8]                            // 15412 s
	str x1, [x28, #4136]                         // 15416 argument a
	mov x2, #1024                                // 15420
	str x2, [x28, #4144]                         // 15424 argument a_len
	add x28, x28, #1, lsl #12                    // 15428
	add x28, x28, #32                            // 15432
	bl m_lower                                   // 15436
	sub x28, x28, #1, lsl #12                    // 15440
	sub x28, x28, #32                            // 15444
	// p_fntts(s, 1024);
	ldr x0, [x28]                                // 15448 io
	str x0, [x28, #4128]                         // 15452 argument io
	ldr x0, [x28, #8]                            // 15456 s
	str x0, [x28, #4136]                         // 15460 argument a
	mov x0, #1024                                // 15464
	str x0, [x28, #4144]                         // 15468 argument a_len
	add x28, x28, #1, lsl #12                    // 15472
	add x28, x28, #32                            // 15476
	bl m_fntts                                   // 15480
	sub x28, x28, #1, lsl #12                    // 15484
	sub x28, x28, #32                            // 15488
	mov x0, #0                                   // 15492
	ldr x30, [sp], #16                           // 15496
	ret                                          // 15500
	.fill 16, 1, 0

// fntts(uint32_t *restrict a, uint64_t a_len)
// frame of 32 bytes at x28: arguments and saved values from 0
m_fntts:
	str x30, [sp, #-16]!                         // 15520
	// for (uint64_t i = 0, i_end = a_len >> 8; i < i_end; i++) {
	ldr x0, [x28, #16]                           // 15524 a_len
	lsr x0, x0, #8                               // 15528
	cmp x0, #0                                   // 15532
	b.ls .L15620                                 // 15536
	str x0, [x28, #16]                           // 15540 i_end
	mov x27, #0                                  // 15544
	ldr x26, [x28]                               // 15548 io
	ldr x25, [x28, #8]                           // 15552 a
.L15556:
	//   p_fntt(a + 256 * i);   [i=x27 a=x25 io=x26]
	mov x0, #256                                 // 15556
	mul x1, x0, x27                              // 15560
	add x1, x25, x1, lsl #2                      // 15564
	str x27, [x28, #24]                          // 15568 i
	str x26, [x28, #32]                          // 15572 argument io
	str x1, [x28, #40]                           // 15576 argument a
	add x28, x28, #32                            // 15580
	bl m_fntt                                    // 15584
	sub x28, x28, #32                            // 15588
	// }
	ldr x0, [x28, #24]                           // 15592 i
	add x27, x0, #1                              // 15596
	ldr x26, [x28]                               // 15600 io
	ldr x25, [x28, #8]                           // 15604 a
	ldr x0, [x28, #16]                           // 15608 i_end
	cmp x27, x0                                  // 15612
	b.lo .L15556                                 // 15616
.L15620:
	mov x0, #0                                   // 15620
	ldr x30, [sp], #16                           // 15624
	ret                                          // 15628
	.fill 16, 1, 0

// fntt(uint32_t a[restrict 256])
// frame of 16 bytes at x28: arguments and saved values from 0
m_fntt:
	str x30, [sp, #-16]!                         // 15648
	// p_forth(a);
	ldr x0, [x28]                                // 15652 io
	str x0, [x28, #16]                           // 15656 argument io
	ldr x1, [x28, #8]                            // 15660 a
	str x1, [x28, #24]                           // 15664 argument a
	add x28, x28, #16                            // 15668
	bl m_forth                                   // 15672
	sub x28, x28, #16                            // 15676
	// p_fold(a, 256);
	ldr x0, [x28]                                // 15680 io
	str x0, [x28, #16]                           // 15684 argument io
	ldr x1, [x28, #8]                            // 15688 a
	str x1, [x28, #24]                           // 15692 argument a
	mov x2, #256                                 // 15696
	str x2, [x28, #32]                           // 15700 argument a_len
	add x28, x28, #16                            // 15704
	bl m_fold                                    // 15708
	sub x28, x28, #16                            // 15712
	// p_lower(a, 256);
	ldr x0, [x28]                                // 15716 io
	str x0, [x28, #16]                           // 15720 argument io
	ldr x0, [x28, #8]                            // 15724 a
	str x0, [x28, #24]                           // 15728 argument a
	mov x0, #256                                 // 15732
	str x0, [x28, #32]                           // 15736 argument a_len
	add x28, x28, #16                            // 15740
	bl m_lower                                   // 15744
	sub x28, x28, #16                            // 15748
	mov x0, #0                                   // 15752
	ldr x30, [sp], #16                           // 15756
	ret                                          // 15760
	.fill 12, 1, 0

// joint(uint32_t a[restrict 1024], const uint32_t b[1024])
// frame of 32 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_joint:
	str x30, [sp, #-16]!                         // 15776
	// for (uint64_t i = 0; i < 1024; i++) {
	//   a[i] = 8384515 - b[i] - (a[i] << 11);
	// }
	mov x0, #61443                               // 15780
	movk x0, #127, lsl #16                       // 15784
	dup v0.4s, w0                                // 15788
	mov x27, #0                                  // 15792
	ldr x26, [x28, #8]                           // 15796 a
	ldr x25, [x28, #16]                          // 15800 b
.L15804:
	add x0, x25, x27, lsl #2                     // 15804
	ldr q1, [x0]                                 // 15808
	sub v1.4s, v0.4s, v1.4s                      // 15812
	add x0, x26, x27, lsl #2                     // 15816
	ldr q2, [x0]                                 // 15820
	shl v2.4s, v2.4s, #11                        // 15824
	sub v1.4s, v1.4s, v2.4s                      // 15828
	add x0, x26, x27, lsl #2                     // 15832
	str q1, [x0]                                 // 15836
	add x27, x27, #4                             // 15840
	cmp x27, #1024                               // 15844
	b.lo .L15804                                 // 15848
	mov x0, #0                                   // 15852
	ldr x30, [sp], #16                           // 15856
	ret                                          // 15860
	.fill 8, 1, 0

// unpack3(uint32_t *restrict a, uint64_t a_len, const uint8_t *o, uint64_t o_len)
// frame of 48 bytes at x28: arguments and saved values from 0
m_unpack3:
	str x30, [sp, #-16]!                         // 15872
	// p_unpack(3, a, a_len, o, o_len);
	ldr x0, [x28]                                // 15876 io
	str x0, [x28, #48]                           // 15880 argument io
	mov x0, #3                                   // 15884
	str x0, [x28, #56]                           // 15888 argument c
	ldr x1, [x28, #8]                            // 15892 a
	str x1, [x28, #64]                           // 15896 argument a
	ldr x1, [x28, #16]                           // 15900 a_len
	str x1, [x28, #72]                           // 15904 argument a_len
	ldr x1, [x28, #24]                           // 15908 o
	str x1, [x28, #80]                           // 15912 argument o
	ldr x1, [x28, #32]                           // 15916 o_len
	str x1, [x28, #88]                           // 15920 argument o_len
	add x28, x28, #48                            // 15924
	bl m_unpack                                  // 15928
	sub x28, x28, #48                            // 15932
	mov x0, #0                                   // 15936
	ldr x30, [sp], #16                           // 15940
	ret                                          // 15944
	.fill 4, 1, 0

// unpack(uint64_t c, uint32_t *restrict a, uint64_t a_len, const uint8_t *o, uint64_t o_len)
// frame of 48 bytes at x28: arguments and saved values from 0
m_unpack:
	str x30, [sp, #-16]!                         // 15952
	// uint64_t acc = 0;
	// for (uint64_t i = 0; i < a_len; i++) {
	ldr x0, [x28, #24]                           // 15956 a_len
	cmp x0, #0                                   // 15960
	b.ls .L16112                                 // 15964
	mov x27, #0                                  // 15968
	mov x26, x27                                 // 15972
	ldr x25, [x28, #8]                           // 15976 c
	ldr x24, [x28, #16]                          // 15980 a
	ldr x23, [x28, #32]                          // 15984 o
	mov x22, #8                                  // 15988
	mov x21, #1                                  // 15992
.L15996:
	//   for (uint64_t p = (i * c + 7) >> 3, p_end = ((i + 1) * c + 7) >> 3; p < p_end; p++) {   [i=x26 c=x25]
	mul x1, x26, x25                             // 15996
	add x1, x1, #7                               // 16000
	lsr x1, x1, #3                               // 16004
	add x2, x26, #1                              // 16008
	mul x2, x2, x25                              // 16012
	add x2, x2, #7                               // 16016
	lsr x2, x2, #3                               // 16020
	cmp x1, x2                                   // 16024
	b.hs .L16072                                 // 16028
.L16032:
	//     acc += (uint64_t)o[p] << (8 * p - i * c);   [o=x23 p=x1 i=x26 c=x25 acc=x27]
	ldr b16, [x23, x1]                           // 16032 o
	mov x3, v16.d[0]                             // 16036
	mul x4, x22, x1                              // 16040
	mul x5, x26, x25                             // 16044
	sub x4, x4, x5                               // 16048
	lsl x3, x3, x4                               // 16052
	add x27, x27, x3                             // 16056
	//   }   [p=x1 p_end=x2]
	add x1, x1, #1                               // 16060
	cmp x1, x2                                   // 16064
	b.lo .L16032                                 // 16068
.L16072:
	//   a[i] = (uint32_t)(acc & (((uint64_t)1 << c) - 1));   [c=x25 acc=x27 a=x24 i=x26]
	mov x1, #1                                   // 16072
	lsl x2, x1, x25                              // 16076
	sub x2, x2, #1                               // 16080
	and x2, x27, x2                              // 16084
	str w2, [x24, x26, lsl #2]                   // 16088 a
	//   acc = acc >> c;   [acc=x27 c=x25]
	lsr x27, x27, x25                            // 16092
	// }   [i=x26]
	add x26, x26, #1                             // 16096
	mov x21, x1                                  // 16100
	cmp x26, x0                                  // 16104
	b.lo .L15996                                 // 16108
.L16112:
	mov x0, #0                                   // 16112
	ldr x30, [sp], #16                           // 16116
	ret                                          // 16120
	.fill 4, 1, 0

// bcopy(uint8_t *restrict a, uint64_t a_len, const uint8_t *b, uint64_t b_len)
// frame of 48 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_bcopy:
	str x30, [sp, #-16]!                         // 16128
	// for (uint64_t i = 0; i < a_len; i++) {
	//   a[i] = b[i];
	// }
	ldr x0, [x28, #16]                           // 16132 a_len
	and x1, x0, #0xf                             // 16136
	sub x1, x0, x1                               // 16140
	cmp x1, #0                                   // 16144
	b.ls .L16192                                 // 16148
	mov x27, #0                                  // 16152
	ldr x26, [x28, #8]                           // 16156 a
	ldr x25, [x28, #24]                          // 16160 b
.L16164:
	add x2, x25, x27                             // 16164
	ldr q0, [x2]                                 // 16168
	add x2, x26, x27                             // 16172
	str q0, [x2]                                 // 16176
	add x27, x27, #16                            // 16180
	cmp x27, x1                                  // 16184
	b.lo .L16164                                 // 16188
.L16192:
	cmp x1, x0                                   // 16192
	b.hs .L16236                                 // 16196
	ldr x27, [x28, #8]                           // 16200 a
	ldr x26, [x28, #24]                          // 16204 b
.L16208:
	ldr b16, [x26, x1]                           // 16208 b
	mov x2, v16.d[0]                             // 16212
	add x3, x27, x1                              // 16216
	strb w2, [x3]                                // 16220
	add x1, x1, #1                               // 16224
	cmp x1, x0                                   // 16228
	b.lo .L16208                                 // 16232
.L16236:
	mov x0, #0                                   // 16236
	ldr x30, [sp], #16                           // 16240
	ret                                          // 16244
	.fill 8, 1, 0

// split(uint32_t u[restrict 1024], uint32_t t[restrict 1024])
// frame of 32 bytes at x28: arguments and saved values from 0
m_split:
	str x30, [sp, #-16]!                         // 16256
	// for (uint64_t n = 0; n < 1024; n++) {
	mov x27, #0                                  // 16260
	ldr x26, [x28, #8]                           // 16264 u
	ldr x25, [x28, #16]                          // 16268 t
.L16272:
	//   uint32_t a = (t[n] + 0xfff) >> 13;   [t=x25 n=x27]
	ldr s16, [x25, x27, lsl #2]                  // 16272 t
	mov x0, v16.d[0]                             // 16276
	add w0, w0, #4095                            // 16280
	lsr w0, w0, #13                              // 16284
	//   u[n] = a;   [u=x26 n=x27 a=x0]
	str w0, [x26, x27, lsl #2]                   // 16288 u
	//   t[n] = 4096 + (a << 13) - t[n];   [a=x0 t=x25 n=x27]
	lsl w0, w0, #13                              // 16292
	add w0, w0, #1, lsl #12                      // 16296
	ldr s16, [x25, x27, lsl #2]                  // 16300 t
	mov x1, v16.d[0]                             // 16304
	sub w0, w0, w1                               // 16308
	str w0, [x25, x27, lsl #2]                   // 16312 t
	// }   [n=x27]
	add x27, x27, #1                             // 16316
	cmp x27, #1024                               // 16320
	b.lo .L16272                                 // 16324
	mov x0, #0                                   // 16328
	ldr x30, [sp], #16                           // 16332
	ret                                          // 16336
	.fill 12, 1, 0

// fabar(uint32_t w[restrict 1024], const uint32_t A[4096], const uint32_t y[2048])
// frame of 32 bytes at x28: arguments and saved values from 0
m_fabar:
	str x30, [sp, #-16]!                         // 16352
	// p_famul(w, A, y);
	ldr x0, [x28]                                // 16356 io
	str x0, [x28, #32]                           // 16360 argument io
	ldr x1, [x28, #8]                            // 16364 w
	str x1, [x28, #40]                           // 16368 argument w
	ldr x2, [x28, #16]                           // 16372 A
	str x2, [x28, #48]                           // 16376 argument A
	ldr x2, [x28, #24]                           // 16380 y
	str x2, [x28, #56]                           // 16384 argument y
	add x28, x28, #32                            // 16388
	bl m_famul                                   // 16392
	sub x28, x28, #32                            // 16396
	// p_fadd(w, 1024, y + 1024, 1024);
	ldr x0, [x28, #24]                           // 16400 y
	add x0, x0, #1, lsl #12                      // 16404
	str x0, [x28, #56]                           // 16408 argument b
	ldr x0, [x28]                                // 16412 io
	str x0, [x28, #32]                           // 16416 argument io
	ldr x0, [x28, #8]                            // 16420 w
	str x0, [x28, #40]                           // 16424 argument a
	mov x0, #1024                                // 16428
	str x0, [x28, #48]                           // 16432 argument a_len
	str x0, [x28, #64]                           // 16436 argument b_len
	add x28, x28, #32                            // 16440
	bl m_fadd                                    // 16444
	sub x28, x28, #32                            // 16448
	mov x0, #0                                   // 16452
	ldr x30, [sp], #16                           // 16456
	ret                                          // 16460
	.fill 16, 1, 0

// fadd(uint32_t *restrict a, uint64_t a_len, const uint32_t *b, uint64_t b_len)
// frame of 48 bytes at x28: arguments and saved values from 0
m_fadd:
	str x30, [sp, #-16]!                         // 16480
	// p_plus(a, a_len, b, b_len);
	ldr x0, [x28]                                // 16484 io
	str x0, [x28, #48]                           // 16488 argument io
	ldr x1, [x28, #8]                            // 16492 a
	str x1, [x28, #56]                           // 16496 argument a
	ldr x2, [x28, #16]                           // 16500 a_len
	str x2, [x28, #64]                           // 16504 argument a_len
	ldr x3, [x28, #24]                           // 16508 b
	str x3, [x28, #72]                           // 16512 argument b
	ldr x3, [x28, #32]                           // 16516 b_len
	str x3, [x28, #80]                           // 16520 argument b_len
	add x28, x28, #48                            // 16524
	bl m_plus                                    // 16528
	sub x28, x28, #48                            // 16532
	// p_lower(a, a_len);
	ldr x0, [x28]                                // 16536 io
	str x0, [x28, #48]                           // 16540 argument io
	ldr x0, [x28, #8]                            // 16544 a
	str x0, [x28, #56]                           // 16548 argument a
	ldr x0, [x28, #16]                           // 16552 a_len
	str x0, [x28, #64]                           // 16556 argument a_len
	add x28, x28, #48                            // 16560
	bl m_lower                                   // 16564
	sub x28, x28, #48                            // 16568
	mov x0, #0                                   // 16572
	ldr x30, [sp], #16                           // 16576
	ret                                          // 16580
	.fill 8, 1, 0

// plus(uint32_t *restrict a, uint64_t a_len, const uint32_t *b, uint64_t b_len)
// frame of 48 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_plus:
	str x30, [sp, #-16]!                         // 16592
	// for (uint64_t i = 0; i < a_len; i++) {
	//   a[i] += b[i];
	// }
	ldr x0, [x28, #16]                           // 16596 a_len
	and x1, x0, #0x3                             // 16600
	sub x1, x0, x1                               // 16604
	cmp x1, #0                                   // 16608
	b.ls .L16668                                 // 16612
	mov x27, #0                                  // 16616
	ldr x26, [x28, #8]                           // 16620 a
	ldr x25, [x28, #24]                          // 16624 b
.L16628:
	add x2, x26, x27, lsl #2                     // 16628
	ldr q0, [x2]                                 // 16632
	add x2, x25, x27, lsl #2                     // 16636
	ldr q1, [x2]                                 // 16640
	add v0.4s, v0.4s, v1.4s                      // 16644
	add x2, x26, x27, lsl #2                     // 16648
	str q0, [x2]                                 // 16652
	add x27, x27, #4                             // 16656
	cmp x27, x1                                  // 16660
	b.lo .L16628                                 // 16664
.L16668:
	cmp x1, x0                                   // 16668
	b.hs .L16724                                 // 16672
	ldr x27, [x28, #8]                           // 16676 a
	ldr x26, [x28, #24]                          // 16680 b
.L16684:
	ldr s16, [x27, x1, lsl #2]                   // 16684 a
	mov x2, v16.d[0]                             // 16688
	ldr s16, [x26, x1, lsl #2]                   // 16692 b
	mov x3, v16.d[0]                             // 16696
	add w2, w2, w3                               // 16700
	add x3, x27, x1, lsl #2                      // 16704
	str w2, [x3]                                 // 16708
	add x1, x1, #1                               // 16712
	cmp x1, x0                                   // 16716
	b.lo .L16684                                 // 16720
.L16724:
	mov x0, #0                                   // 16724
	ldr x30, [sp], #16                           // 16728
	ret                                          // 16732
	.fill 16, 1, 0

// famul(uint32_t w[restrict 1024], const uint32_t A[4096], const uint32_t y[1024])
// frame of 4128 bytes at x28: arguments and saved values from 0, t from 32
m_famul:
	str x30, [sp, #-16]!                         // 16752
	eor v0.16b, v0.16b, v0.16b                   // 16756
	add x0, x28, #32                             // 16760 &t
	add x1, x28, #1, lsl #12                     // 16764
	add x1, x1, #32                              // 16768 &next frame
.L16772:
	str q0, [x0]                                 // 16772 zeros
	add x0, x0, #16                              // 16776
	cmp x0, x1                                   // 16780
	b.lo .L16772                                 // 16784
	// p_vcopy(t, 1024, y, 1024);
	ldr x0, [x28]                                // 16788 io
	str x0, [x28, #4128]                         // 16792 argument io
	add x2, x28, #32                             // 16796 &t
	str x2, [x28, #4136]                         // 16800 argument a
	mov x3, #1024                                // 16804
	str x3, [x28, #4144]                         // 16808 argument a_len
	ldr x4, [x28, #24]                           // 16812 y
	str x4, [x28, #4152]                         // 16816 argument b
	str x3, [x28, #4160]                         // 16820 argument b_len
	add x28, x28, #1, lsl #12                    // 16824
	add x28, x28, #32                            // 16828
	bl m_vcopy                                   // 16832
	sub x28, x28, #1, lsl #12                    // 16836
	sub x28, x28, #32                            // 16840
	// for (uint64_t i = 0; i < 4; i++) {
	mov x27, #0                                  // 16844
	ldr x26, [x28]                               // 16848 io
.L16852:
	//   p_forth(t + 256 * i);   [i=x27 io=x26]
	mov x0, #256                                 // 16852
	mul x1, x0, x27                              // 16856
	add x2, x28, #32                             // 16860 &t
	add x1, x2, x1, lsl #2                       // 16864 &t
	str x27, [x28, #24]                          // 16868 i
	str x26, [x28, #4128]                        // 16872 argument io
	str x1, [x28, #4136]                         // 16876 argument a
	add x28, x28, #1, lsl #12                    // 16880
	add x28, x28, #32                            // 16884
	bl m_forth                                   // 16888
	sub x28, x28, #1, lsl #12                    // 16892
	sub x28, x28, #32                            // 16896
	// }
	ldr x0, [x28, #24]                           // 16900 i
	add x27, x0, #1                              // 16904
	ldr x26, [x28]                               // 16908 io
	cmp x27, #4                                  // 16912
	b.lo .L16852                                 // 16916
	// for (uint64_t r = 0; r < 4; r++) {
	mov x27, #0                                  // 16920
	ldr x25, [x28, #8]                           // 16924 w
	ldr x24, [x28, #16]                          // 16928 A
.L16932:
	//   p_frow(w + 256 * r, A + 1024 * r, t);   [r=x27 w=x25 A=x24 io=x26]
	mov x0, #256                                 // 16932
	mul x1, x0, x27                              // 16936
	add x1, x25, x1, lsl #2                      // 16940
	mov x2, #1024                                // 16944
	mul x3, x2, x27                              // 16948
	add x3, x24, x3, lsl #2                      // 16952
	str x27, [x28, #24]                          // 16956 r
	str x26, [x28, #4128]                        // 16960 argument io
	str x1, [x28, #4136]                         // 16964 argument w
	str x3, [x28, #4144]                         // 16968 argument A
	add x1, x28, #32                             // 16972 &t
	str x1, [x28, #4152]                         // 16976 argument y
	add x28, x28, #1, lsl #12                    // 16980
	add x28, x28, #32                            // 16984
	bl m_frow                                    // 16988
	sub x28, x28, #1, lsl #12                    // 16992
	sub x28, x28, #32                            // 16996
	//   p_backward(w + 256 * r);
	mov x0, #256                                 // 17000
	ldr x1, [x28, #24]                           // 17004 r
	mul x2, x0, x1                               // 17008
	ldr x3, [x28, #8]                            // 17012 w
	add x2, x3, x2, lsl #2                       // 17016
	str x2, [x28, #4136]                         // 17020 argument a
	ldr x2, [x28]                                // 17024 io
	str x2, [x28, #4128]                         // 17028 argument io
	add x28, x28, #1, lsl #12                    // 17032
	add x28, x28, #32                            // 17036
	bl m_backward                                // 17040
	sub x28, x28, #1, lsl #12                    // 17044
	sub x28, x28, #32                            // 17048
	// }
	ldr x0, [x28, #24]                           // 17052 r
	add x27, x0, #1                              // 17056
	ldr x26, [x28]                               // 17060 io
	ldr x25, [x28, #8]                           // 17064 w
	ldr x24, [x28, #16]                          // 17068 A
	cmp x27, #4                                  // 17072
	b.lo .L16932                                 // 17076
	mov x0, #0                                   // 17080
	ldr x30, [sp], #16                           // 17084
	ret                                          // 17088
	.fill 12, 1, 0

// backward(uint32_t a[restrict 256])
// frame of 48 bytes at x28: arguments and saved values from 0
m_backward:
	str x30, [sp, #-16]!                         // 17104
	// for (uint64_t l = 0; l < 3; l++) {
	mov x27, #0                                  // 17108
	ldr x26, [x28, #8]                           // 17112 a
	mov x25, #2                                  // 17116
	mov x24, #57343                              // 17120
	movk x24, #64639, lsl #16                    // 17124
	mov x23, #57345                              // 17128
	movk x23, #127, lsl #16                      // 17132
	mov x22, #128                                // 17136
	movk x22, #16368, lsl #16                    // 17140
	mov x21, #3                                  // 17144
	adr x20, m_twiddles                          // 17148
.L17152:
	//   uint64_t h = (uint64_t)1 << (2 * l);   [l=x27]
	mul x0, x25, x27                             // 17152
	mov x1, #1                                   // 17156
	lsl x0, x1, x0                               // 17160
	//   uint64_t top = ((uint64_t)128 >> (2 * l)) - 1;   [l=x27]
	mul x2, x25, x27                             // 17164
	mov x3, #128                                 // 17168
	lsr x2, x3, x2                               // 17172
	sub x2, x2, #1                               // 17176
	//   for (uint64_t b = 0, b_end = (uint64_t)64 >> (2 * l); b < b_end; b++) {   [l=x27]
	mul x4, x25, x27                             // 17180
	mov x5, #64                                  // 17184
	lsr x4, x5, x4                               // 17188
	cmp x4, #0                                   // 17192
	b.ls .L17576                                 // 17196
	str x27, [x28, #16]                          // 17200 l
	str x4, [x28, #24]                           // 17204 b_end
	str x0, [x28, #32]                           // 17208 h
	str x2, [x28, #40]                           // 17212 top
	mov x19, #0                                  // 17216
	adr x17, m_twiddles+4                        // 17220
	mov x16, #256                                // 17224
	movk x16, #32736, lsl #16                    // 17228
.L17232:
	//     uint32_t z = p_twiddles[top - b];   [top=x2 b=x19]
	sub x1, x2, x19                              // 17232
	ldr w1, [x20, x1, lsl #2]                    // 17236 twiddles
	//     uint32_t y = p_twiddles[2 * (top - b) + 1];   [top=x2 b=x19]
	sub x3, x2, x19                              // 17240
	mul x3, x25, x3                              // 17244
	ldr w3, [x17, x3, lsl #2]                    // 17248 twiddles+4
	//     uint32_t x = p_twiddles[2 * (top - b)];   [top=x2 b=x19]
	sub x4, x2, x19                              // 17252
	mul x4, x25, x4                              // 17256
	ldr w4, [x20, x4, lsl #2]                    // 17260 twiddles
	//     uint64_t s = 4 * h * b;   [h=x0 b=x19]
	mov x5, #4                                   // 17264
	mul x6, x5, x0                               // 17268
	mul x6, x6, x19                              // 17272
	//     for (uint64_t j = s, j_end = s + h; j < j_end; j++) {   [s=x6 h=x0]
	add x7, x6, x0                               // 17276
	cmp x6, x7                                   // 17280
	b.hs .L17548                                 // 17284
	mov x27, #49154                              // 17288
	movk x27, #255, lsl #16                      // 17292
.L17296:
	//       uint32_t r = a[j];   [a=x26 j=x6]
	ldr s16, [x26, x6, lsl #2]                   // 17296 a
	mov x5, v16.d[0]                             // 17300
	//       uint32_t t = a[j + h];   [j=x6 h=x0 a=x26]
	add x8, x6, x0                               // 17304
	ldr s16, [x26, x8, lsl #2]                   // 17308 a
	mov x8, v16.d[0]                             // 17312
	//       uint32_t u = a[j + 2 * h];   [h=x0 j=x6 a=x26]
	mul x9, x25, x0                              // 17316
	add x9, x6, x9                               // 17320
	ldr s16, [x26, x9, lsl #2]                   // 17324 a
	mov x9, v16.d[0]                             // 17328
	//       uint32_t v = a[j + 3 * h];   [h=x0 j=x6 a=x26]
	mul x10, x21, x0                             // 17332
	add x10, x6, x10                             // 17336
	ldr s16, [x26, x10, lsl #2]                  // 17340 a
	mov x10, v16.d[0]                            // 17344
	//       uint32_t e = t + 0x3ff00080 - r;   [t=x8 r=x5]
	add w11, w8, w22                             // 17348
	sub w11, w11, w5                             // 17352
	//       e = p_mont((uint64_t)y * e);   [y=x3 e=x11]
	mul x11, x3, x11                             // 17356
	//         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x11]
	mov w12, w11                                 // 17360
	mul w12, w12, w24                            // 17364
	//         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x12 p=x11]
	mul x12, x12, x23                            // 17368
	add x11, x11, x12                            // 17372
	lsr x11, x11, #32                            // 17376
	//       uint32_t f = v + 0x3ff00080 - u;   [v=x10 u=x9]
	add w12, w10, w22                            // 17380
	sub w12, w12, w9                             // 17384
	//       f = p_mont((uint64_t)x * f);   [x=x4 f=x12]
	mul x12, x4, x12                             // 17388
	//         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x12]
	mov w13, w12                                 // 17392
	mul w13, w13, w24                            // 17396
	//         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x13 p=x12]
	mul x13, x13, x23                            // 17400
	add x12, x12, x13                            // 17404
	lsr x12, x12, #32                            // 17408
	//       a[j] = r + t + u + v;   [r=x5 t=x8 u=x9 v=x10 a=x26 j=x6]
	add w13, w5, w8                              // 17412
	add w13, w13, w9                             // 17416
	add w13, w13, w10                            // 17420
	str w13, [x26, x6, lsl #2]                   // 17424 a
	//       a[j + h] = e + f;   [j=x6 h=x0 e=x11 f=x12 a=x26]
	add x13, x6, x0                              // 17428
	add w14, w11, w12                            // 17432
	str w14, [x26, x13, lsl #2]                  // 17436 a
	//       u = u + v + 0x7fe00100 - r - t;   [u=x9 v=x10 r=x5 t=x8]
	add w9, w9, w10                              // 17440
	add w9, w9, w16                              // 17444
	sub w5, w9, w5                               // 17448
	sub w5, w5, w8                               // 17452
	//       uint32_t mont_r = p_mont((uint64_t)z * u);   [z=x1 u=x5]
	mul x5, x1, x5                               // 17456
	//         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x5]
	mov w8, w5                                   // 17460
	mul w8, w8, w24                              // 17464
	//         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x8 p=x5]
	mul x8, x8, x23                              // 17468
	add x5, x5, x8                               // 17472
	lsr x5, x5, #32                              // 17476
	//       a[j + 2 * h] = mont_r;   [h=x0 j=x6 a=x26 mont_r=x5]
	mul x8, x25, x0                              // 17480
	add x8, x6, x8                               // 17484
	str w5, [x26, x8, lsl #2]                    // 17488 a
	//       f = f + 16760834 - e;   [f=x12 e=x11]
	add w5, w12, w27                             // 17492
	sub w5, w5, w11                              // 17496
	//       uint32_t mont_r_2 = p_mont((uint64_t)z * f);   [z=x1 f=x5]
	mul x5, x1, x5                               // 17500
	//         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x5]
	mov w8, w5                                   // 17504
	mul w8, w8, w24                              // 17508
	//         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x8 p=x5]
	mul x8, x8, x23                              // 17512
	add x5, x5, x8                               // 17516
	lsr x5, x5, #32                              // 17520
	//       a[j + 3 * h] = mont_r_2;   [h=x0 j=x6 a=x26 mont_r_2=x5]
	mul x8, x21, x0                              // 17524
	add x8, x6, x8                               // 17528
	str w5, [x26, x8, lsl #2]                    // 17532 a
	//     }   [j=x6 j_end=x7]
	add x6, x6, #1                               // 17536
	cmp x6, x7                                   // 17540
	b.lo .L17296                                 // 17544
.L17548:
	//   }   [b=x19]
	add x19, x19, #1                             // 17548
	adr x20, m_twiddles                          // 17552
	adr x17, m_twiddles+4                        // 17556
	ldr x1, [x28, #24]                           // 17560 b_end
	cmp x19, x1                                  // 17564
	b.lo .L17232                                 // 17568
	ldr x27, [x28, #16]                          // 17572 l
.L17576:
	// }   [l=x27]
	add x27, x27, #1                             // 17576
	cmp x27, #3                                  // 17580
	b.lo .L17152                                 // 17584
	// for (uint64_t j = 0; j < 64; j++) {
	mov x27, #0                                  // 17588
	mov x25, #47601                              // 17592
	movk x25, #81, lsl #16                       // 17596
	mov x21, #49154                              // 17600
	movk x21, #255, lsl #16                      // 17604
	mov x20, #13792                              // 17608
	movk x20, #67, lsl #16                       // 17612
	mov x19, #256                                // 17616
	movk x19, #32736, lsl #16                    // 17620
	mov x17, #41978                              // 17624
	mov x16, #45544                              // 17628
	movk x16, #18, lsl #16                       // 17632
	mov x15, #25847                              // 17636
.L17640:
	//   uint32_t r_2 = a[j];   [a=x26 j=x27]
	ldr s16, [x26, x27, lsl #2]                  // 17640 a
	mov x0, v16.d[0]                             // 17644
	//   uint32_t t_2 = a[j + 64];   [a=x26 j=x27]
	add x1, x26, #256                            // 17648
	ldr s16, [x1, x27, lsl #2]                   // 17652
	mov x1, v16.d[0]                             // 17656
	//   uint32_t u_2 = a[j + 128];   [a=x26 j=x27]
	add x2, x26, #512                            // 17660
	ldr s16, [x2, x27, lsl #2]                   // 17664
	mov x2, v16.d[0]                             // 17668
	//   uint32_t v_2 = a[j + 192];   [a=x26 j=x27]
	add x3, x26, #768                            // 17672
	ldr s16, [x3, x27, lsl #2]                   // 17676
	mov x3, v16.d[0]                             // 17680
	//   uint32_t e_2 = t_2 + 0x3ff00080 - r_2;   [t_2=x1 r_2=x0]
	add w4, w1, w22                              // 17684
	sub w4, w4, w0                               // 17688
	//   e_2 = p_mont((uint64_t)5356017 * e_2);   [e_2=x4]
	mul x4, x25, x4                              // 17692
	//     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x4]
	mov w5, w4                                   // 17696
	mul w5, w5, w24                              // 17700
	//     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x5 p=x4]
	mul x5, x5, x23                              // 17704
	add x4, x4, x5                               // 17708
	lsr x4, x4, #32                              // 17712
	//   uint32_t f_2 = v_2 + 0x3ff00080 - u_2;   [v_2=x3 u_2=x2]
	add w5, w3, w22                              // 17716
	sub w5, w5, w2                               // 17720
	//   f_2 = p_mont((uint64_t)1225192 * f_2);   [f_2=x5]
	mul x5, x16, x5                              // 17724
	//     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x5]
	mov w6, w5                                   // 17728
	mul w6, w6, w24                              // 17732
	//     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x6 p=x5]
	mul x6, x6, x23                              // 17736
	add x5, x5, x6                               // 17740
	lsr x5, x5, #32                              // 17744
	//   uint32_t g = r_2 + t_2 + u_2 + v_2;   [r_2=x0 t_2=x1 u_2=x2 v_2=x3]
	add w6, w0, w1                               // 17748
	add w6, w6, w2                               // 17752
	add w6, w6, w3                               // 17756
	//   uint32_t mont_r_3 = p_mont((uint64_t)41978 * g);   [g=x6]
	mul x6, x17, x6                              // 17760
	//     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x6]
	mov w7, w6                                   // 17764
	mul w7, w7, w24                              // 17768
	//     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x7 p=x6]
	mul x7, x7, x23                              // 17772
	add x6, x6, x7                               // 17776
	lsr x6, x6, #32                              // 17780
	//   a[j] = mont_r_3;   [a=x26 j=x27 mont_r_3=x6]
	str w6, [x26, x27, lsl #2]                   // 17784 a
	//   a[j + 64] = e_2 + f_2;   [e_2=x4 f_2=x5 a=x26 j=x27]
	add w6, w4, w5                               // 17788
	add x7, x26, #256                            // 17792
	str w6, [x7, x27, lsl #2]                    // 17796
	//   u_2 = u_2 + v_2 + 0x7fe00100 - r_2 - t_2;   [u_2=x2 v_2=x3 r_2=x0 t_2=x1]
	add w2, w2, w3                               // 17800
	add w2, w2, w19                              // 17804
	sub w0, w2, w0                               // 17808
	sub w0, w0, w1                               // 17812
	//   uint32_t mont_r_4 = p_mont((uint64_t)4404704 * u_2);   [u_2=x0]
	mul x0, x20, x0                              // 17816
	//     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x0]
	mov w1, w0                                   // 17820
	mul w1, w1, w24                              // 17824
	//     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x1 p=x0]
	mul x1, x1, x23                              // 17828
	add x0, x0, x1                               // 17832
	lsr x0, x0, #32                              // 17836
	//   a[j + 128] = mont_r_4;   [a=x26 j=x27 mont_r_4=x0]
	add x1, x26, #512                            // 17840
	str w0, [x1, x27, lsl #2]                    // 17844
	//   f_2 = f_2 + 16760834 - e_2;   [f_2=x5 e_2=x4]
	add w0, w5, w21                              // 17848
	sub w0, w0, w4                               // 17852
	//   uint32_t mont_r_5 = p_mont((uint64_t)25847 * f_2);   [f_2=x0]
	mul x0, x15, x0                              // 17856
	//     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x0]
	mov w1, w0                                   // 17860
	mul w1, w1, w24                              // 17864
	//     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x1 p=x0]
	mul x1, x1, x23                              // 17868
	add x0, x0, x1                               // 17872
	lsr x0, x0, #32                              // 17876
	//   a[j + 192] = mont_r_5;   [a=x26 j=x27 mont_r_5=x0]
	add x1, x26, #768                            // 17880
	str w0, [x1, x27, lsl #2]                    // 17884
	// }   [j=x27]
	add x27, x27, #1                             // 17888
	cmp x27, #64                                 // 17892
	b.lo .L17640                                 // 17896
	// p_fold(a, 256);   [a=x26]
	str x26, [x28, #56]                          // 17900 argument a
	ldr x0, [x28]                                // 17904 io
	str x0, [x28, #48]                           // 17908 argument io
	mov x1, #256                                 // 17912
	str x1, [x28, #64]                           // 17916 argument a_len
	add x28, x28, #48                            // 17920
	bl m_fold                                    // 17924
	sub x28, x28, #48                            // 17928
	// p_lower(a, 256);
	ldr x0, [x28]                                // 17932 io
	str x0, [x28, #48]                           // 17936 argument io
	ldr x0, [x28, #8]                            // 17940 a
	str x0, [x28, #56]                           // 17944 argument a
	mov x0, #256                                 // 17948
	str x0, [x28, #64]                           // 17952 argument a_len
	add x28, x28, #48                            // 17956
	bl m_lower                                   // 17960
	sub x28, x28, #48                            // 17964
	mov x0, #0                                   // 17968
	ldr x30, [sp], #16                           // 17972
	ret                                          // 17976
	.fill 4, 1, 0

// fold(uint32_t *restrict a, uint64_t a_len)
// frame of 32 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_fold:
	str x30, [sp, #-16]!                         // 17984
	// for (uint64_t i = 0; i < a_len; i++) {
	//   a[i] = (a[i] & 0x7fffff) + ((a[i] >> 23) << 13) - (a[i] >> 23);
	// }
	mov x0, #65535                               // 17988
	movk x0, #127, lsl #16                       // 17992
	dup v0.4s, w0                                // 17996
	ldr x1, [x28, #16]                           // 18000 a_len
	and x2, x1, #0x3                             // 18004
	sub x2, x1, x2                               // 18008
	cmp x2, #0                                   // 18012
	b.ls .L18096                                 // 18016
	mov x27, #0                                  // 18020
	ldr x26, [x28, #8]                           // 18024 a
.L18028:
	add x0, x26, x27, lsl #2                     // 18028
	ldr q1, [x0]                                 // 18032
	and v1.16b, v1.16b, v0.16b                   // 18036
	add x0, x26, x27, lsl #2                     // 18040
	ldr q2, [x0]                                 // 18044
	ushr v2.4s, v2.4s, #23                       // 18048
	shl v2.4s, v2.4s, #13                        // 18052
	add v1.4s, v1.4s, v2.4s                      // 18056
	add x0, x26, x27, lsl #2                     // 18060
	ldr q2, [x0]                                 // 18064
	ushr v2.4s, v2.4s, #23                       // 18068
	sub v1.4s, v1.4s, v2.4s                      // 18072
	add x0, x26, x27, lsl #2                     // 18076
	str q1, [x0]                                 // 18080
	add x27, x27, #4                             // 18084
	cmp x27, x2                                  // 18088
	b.lo .L18028                                 // 18092
.L18096:
	cmp x2, x1                                   // 18096
	b.hs .L18176                                 // 18100
	ldr x27, [x28, #8]                           // 18104 a
.L18108:
	ldr s16, [x27, x2, lsl #2]                   // 18108 a
	mov x0, v16.d[0]                             // 18112
	and w0, w0, #0x7fffff                        // 18116
	ldr s16, [x27, x2, lsl #2]                   // 18120 a
	mov x3, v16.d[0]                             // 18124
	lsr w3, w3, #23                              // 18128
	lsl w3, w3, #13                              // 18132
	add w0, w0, w3                               // 18136
	ldr s16, [x27, x2, lsl #2]                   // 18140 a
	mov x3, v16.d[0]                             // 18144
	lsr w3, w3, #23                              // 18148
	sub w0, w0, w3                               // 18152
	add x3, x27, x2, lsl #2                      // 18156
	str w0, [x3]                                 // 18160
	add x2, x2, #1                               // 18164
	cmp x2, x1                                   // 18168
	b.lo .L18108                                 // 18172
.L18176:
	mov x0, #0                                   // 18176
	ldr x30, [sp], #16                           // 18180
	ret                                          // 18184
	.fill 4, 1, 0

// frow(uint32_t w[restrict 256], const uint32_t A[1024], const uint32_t y[1024])
// frame of 32 bytes at x28: arguments and saved values from 0
m_frow:
	str x30, [sp, #-16]!                         // 18192
	// for (uint64_t j = 0; j < 256; j++) {
	mov x27, #0                                  // 18196
	ldr x26, [x28, #8]                           // 18200 w
	ldr x25, [x28, #16]                          // 18204 A
	ldr x24, [x28, #24]                          // 18208 y
	mov x23, #57343                              // 18212
	movk x23, #64639, lsl #16                    // 18216
	mov x22, #57345                              // 18220
	movk x22, #127, lsl #16                      // 18224
.L18228:
	//   uint32_t mont_r = p_mont((uint64_t)A[j] * y[j] + (uint64_t)A[256 + j] * y[256 + j] + (uint64_t)A[512 + j] * y[512 + j] + (uint64_t)A[768 + j] * y[768 + j]);   [A=x25 j=x27 y=x24]
	ldr s16, [x25, x27, lsl #2]                  // 18228 A
	mov x0, v16.d[0]                             // 18232
	ldr s16, [x24, x27, lsl #2]                  // 18236 y
	mov x1, v16.d[0]                             // 18240
	mul x0, x0, x1                               // 18244
	add x1, x25, #1024                           // 18248
	ldr s16, [x1, x27, lsl #2]                   // 18252
	mov x1, v16.d[0]                             // 18256
	add x2, x24, #1024                           // 18260
	ldr s16, [x2, x27, lsl #2]                   // 18264
	mov x2, v16.d[0]                             // 18268
	mul x1, x1, x2                               // 18272
	add x0, x0, x1                               // 18276
	add x1, x25, #2048                           // 18280
	ldr s16, [x1, x27, lsl #2]                   // 18284
	mov x1, v16.d[0]                             // 18288
	add x2, x24, #2048                           // 18292
	ldr s16, [x2, x27, lsl #2]                   // 18296
	mov x2, v16.d[0]                             // 18300
	mul x1, x1, x2                               // 18304
	add x0, x0, x1                               // 18308
	add x1, x25, #3072                           // 18312
	ldr s16, [x1, x27, lsl #2]                   // 18316
	mov x1, v16.d[0]                             // 18320
	add x2, x24, #3072                           // 18324
	ldr s16, [x2, x27, lsl #2]                   // 18328
	mov x2, v16.d[0]                             // 18332
	mul x1, x1, x2                               // 18336
	add x0, x0, x1                               // 18340
	//     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x0]
	mov w1, w0                                   // 18344
	mul w1, w1, w23                              // 18348
	//     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x1 p=x0]
	mul x1, x1, x22                              // 18352
	add x0, x0, x1                               // 18356
	lsr x0, x0, #32                              // 18360
	//   w[j] = mont_r;   [w=x26 j=x27 mont_r=x0]
	str w0, [x26, x27, lsl #2]                   // 18364 w
	// }   [j=x27]
	add x27, x27, #1                             // 18368
	cmp x27, #256                                // 18372
	b.lo .L18228                                 // 18376
	mov x0, #0                                   // 18380
	ldr x30, [sp], #16                           // 18384
	ret                                          // 18388
	.fill 8, 1, 0

// forth(uint32_t a[restrict 256])
// frame of 32 bytes at x28: arguments and saved values from 0
m_forth:
	str x30, [sp, #-16]!                         // 18400
	// for (uint64_t l = 0; l < 4; l++) {
	mov x27, #0                                  // 18404
	ldr x26, [x28, #8]                           // 18408 a
	mov x25, #2                                  // 18412
	mov x24, #57345                              // 18416
	movk x24, #127, lsl #16                      // 18420
	mov x23, #57343                              // 18424
	movk x23, #64639, lsl #16                    // 18428
	mov x22, #49154                              // 18432
	movk x22, #255, lsl #16                      // 18436
	mov x21, #3                                  // 18440
	adr x20, m_twiddles                          // 18444
	mov x19, #64                                 // 18448
	mov x17, x27                                 // 18452
.L18456:
	//   uint64_t h = (uint64_t)64 >> (2 * l);   [l=x27]
	mul x0, x25, x27                             // 18456
	lsr x0, x19, x0                              // 18460
	//   uint64_t nb = (uint64_t)1 << (2 * l);   [l=x27]
	mul x1, x25, x27                             // 18464
	mov x2, #1                                   // 18468
	lsl x1, x2, x1                               // 18472
	//   for (uint64_t b = 0, b_end = nb; b < b_end; b++) {   [nb=x1]
	cmp x1, #0                                   // 18476
	b.ls .L18844                                 // 18480
	str x27, [x28]                               // 18484 l
	str x0, [x28, #16]                           // 18488 h
	str x1, [x28, #24]                           // 18492 nb
	mov x19, #32772                              // 18496
	movk x19, #511, lsl #16                      // 18500
	mov x16, #4                                  // 18504
	adr x15, m_twiddles+4                        // 18508
.L18512:
	//     uint32_t z = p_twiddles[nb + b];   [nb=x1 b=x17]
	add x2, x1, x17                              // 18512
	ldr w2, [x20, x2, lsl #2]                    // 18516 twiddles
	//     uint32_t y = p_twiddles[2 * (nb + b)];   [nb=x1 b=x17]
	add x3, x1, x17                              // 18520
	mul x3, x25, x3                              // 18524
	ldr w3, [x20, x3, lsl #2]                    // 18528 twiddles
	//     uint32_t x = p_twiddles[2 * (nb + b) + 1];   [nb=x1 b=x17]
	add x4, x1, x17                              // 18532
	mul x4, x25, x4                              // 18536
	ldr w4, [x15, x4, lsl #2]                    // 18540 twiddles+4
	//     uint64_t s = 4 * h * b;   [h=x0 b=x17]
	mul x5, x16, x0                              // 18544
	mul x5, x5, x17                              // 18548
	//     for (uint64_t j = s, j_end = s + h; j < j_end; j++) {   [s=x5 h=x0]
	add x6, x5, x0                               // 18552
	cmp x5, x6                                   // 18556
	b.hs .L18816                                 // 18560
.L18564:
	//       uint32_t r = p_mont((uint64_t)z * a[j + 2 * h]);   [h=x0 j=x5 a=x26 z=x2]
	mul x7, x25, x0                              // 18564
	add x7, x5, x7                               // 18568
	ldr s16, [x26, x7, lsl #2]                   // 18572 a
	mov x7, v16.d[0]                             // 18576
	mul x7, x2, x7                               // 18580
	//         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x7]
	mov w8, w7                                   // 18584
	mul w8, w8, w23                              // 18588
	//         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x8 p=x7]
	mul x8, x8, x24                              // 18592
	add x7, x7, x8                               // 18596
	lsr x7, x7, #32                              // 18600
	//       uint32_t t = p_mont((uint64_t)z * a[j + 3 * h]);   [h=x0 j=x5 a=x26 z=x2]
	mul x8, x21, x0                              // 18604
	add x8, x5, x8                               // 18608
	ldr s16, [x26, x8, lsl #2]                   // 18612 a
	mov x8, v16.d[0]                             // 18616
	mul x8, x2, x8                               // 18620
	//         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x8]
	mov w9, w8                                   // 18624
	mul w9, w9, w23                              // 18628
	//         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x9 p=x8]
	mul x9, x9, x24                              // 18632
	add x8, x8, x9                               // 18636
	lsr x8, x8, #32                              // 18640
	//       uint32_t u = a[j];   [a=x26 j=x5]
	ldr s16, [x26, x5, lsl #2]                   // 18644 a
	mov x9, v16.d[0]                             // 18648
	//       uint32_t v = a[j + h];   [j=x5 h=x0 a=x26]
	add x10, x5, x0                              // 18652
	ldr s16, [x26, x10, lsl #2]                  // 18656 a
	mov x10, v16.d[0]                            // 18660
	//       uint32_t e = v + t;   [v=x10 t=x8]
	add w11, w10, w8                             // 18664
	//       e = p_mont((uint64_t)y * e);   [y=x3 e=x11]
	mul x11, x3, x11                             // 18668
	//         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x11]
	mov w12, w11                                 // 18672
	mul w12, w12, w23                            // 18676
	//         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x12 p=x11]
	mul x12, x12, x24                            // 18680
	add x11, x11, x12                            // 18684
	lsr x11, x11, #32                            // 18688
	//       uint32_t f = v + 16760834 - t;   [v=x10 t=x8]
	add w10, w10, w22                            // 18692
	sub w8, w10, w8                              // 18696
	//       f = p_mont((uint64_t)x * f);   [x=x4 f=x8]
	mul x8, x4, x8                               // 18700
	//         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x8]
	mov w10, w8                                  // 18704
	mul w10, w10, w23                            // 18708
	//         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x10 p=x8]
	mul x10, x10, x24                            // 18712
	add x8, x8, x10                              // 18716
	lsr x8, x8, #32                              // 18720
	//       a[j] = u + r + e;   [u=x9 r=x7 e=x11 a=x26 j=x5]
	add w10, w9, w7                              // 18724
	add w10, w10, w11                            // 18728
	str w10, [x26, x5, lsl #2]                   // 18732 a
	//       a[j + h] = u + r + 16760834 - e;   [j=x5 h=x0 u=x9 r=x7 e=x11 a=x26]
	add x10, x5, x0                              // 18736
	add w12, w9, w7                              // 18740
	add w12, w12, w22                            // 18744
	sub w11, w12, w11                            // 18748
	str w11, [x26, x10, lsl #2]                  // 18752 a
	//       a[j + 2 * h] = u + 16760834 - r + f;   [h=x0 j=x5 u=x9 r=x7 f=x8 a=x26]
	mul x10, x25, x0                             // 18756
	add x10, x5, x10                             // 18760
	add w11, w9, w22                             // 18764
	sub w11, w11, w7                             // 18768
	add w11, w11, w8                             // 18772
	str w11, [x26, x10, lsl #2]                  // 18776 a
	//       a[j + 3 * h] = u + 0x1ff8004 - r - f;   [h=x0 j=x5 u=x9 r=x7 f=x8 a=x26]
	mul x10, x21, x0                             // 18780
	add x10, x5, x10                             // 18784
	add w9, w9, w19                              // 18788
	sub w7, w9, w7                               // 18792
	sub w7, w7, w8                               // 18796
	str w7, [x26, x10, lsl #2]                   // 18800 a
	//     }   [j=x5 j_end=x6]
	add x5, x5, #1                               // 18804
	cmp x5, x6                                   // 18808
	b.lo .L18564                                 // 18812
.L18816:
	//   }   [b=x17 b_end=x1]
	add x17, x17, #1                             // 18816
	adr x20, m_twiddles                          // 18820
	mov x16, #4                                  // 18824
	adr x15, m_twiddles+4                        // 18828
	cmp x17, x1                                  // 18832
	b.lo .L18512                                 // 18836
	ldr x27, [x28]                               // 18840 l
.L18844:
	// }   [l=x27]
	add x27, x27, #1                             // 18844
	mov x19, #64                                 // 18848
	mov x17, #0                                  // 18852
	cmp x27, #4                                  // 18856
	b.lo .L18456                                 // 18860
	mov x0, x17                                  // 18864
	ldr x30, [sp], #16                           // 18868
	ret                                          // 18872
	.fill 4, 1, 0

// ffrom(uint32_t x, uint32_t *restrict a, uint64_t a_len)
// frame of 32 bytes at x28: arguments and saved values from 0
m_ffrom:
	str x30, [sp, #-16]!                         // 18880
	// p_turn(x, a, a_len);
	ldr x0, [x28]                                // 18884 io
	str x0, [x28, #32]                           // 18888 argument io
	ldr x1, [x28, #8]                            // 18892 x
	str x1, [x28, #40]                           // 18896 argument x
	ldr x1, [x28, #16]                           // 18900 a
	str x1, [x28, #48]                           // 18904 argument a
	ldr x2, [x28, #24]                           // 18908 a_len
	str x2, [x28, #56]                           // 18912 argument a_len
	add x28, x28, #32                            // 18916
	bl m_turn                                    // 18920
	sub x28, x28, #32                            // 18924
	// p_lower(a, a_len);
	ldr x0, [x28]                                // 18928 io
	str x0, [x28, #32]                           // 18932 argument io
	ldr x0, [x28, #16]                           // 18936 a
	str x0, [x28, #40]                           // 18940 argument a
	ldr x0, [x28, #24]                           // 18944 a_len
	str x0, [x28, #48]                           // 18948 argument a_len
	add x28, x28, #32                            // 18952
	bl m_lower                                   // 18956
	sub x28, x28, #32                            // 18960
	mov x0, #0                                   // 18964
	ldr x30, [sp], #16                           // 18968
	ret                                          // 18972
	.fill 16, 1, 0

// lower(uint32_t *restrict a, uint64_t a_len)
// frame of 32 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_lower:
	str x30, [sp, #-16]!                         // 18992
	// for (uint64_t i = 0; i < a_len; i++) {
	//   a[i] = a[i] - 8380417 + (8380417 & (0 - ((a[i] - 8380417) >> 30)));
	// }
	mov x0, #57345                               // 18996
	movk x0, #127, lsl #16                       // 19000
	dup v0.4s, w0                                // 19004
	ldr x1, [x28, #16]                           // 19008 a_len
	and x2, x1, #0x3                             // 19012
	sub x2, x1, x2                               // 19016
	cmp x2, #0                                   // 19020
	b.ls .L19100                                 // 19024
	mov x27, #0                                  // 19028
	ldr x26, [x28, #8]                           // 19032 a
.L19036:
	add x0, x26, x27, lsl #2                     // 19036
	ldr q1, [x0]                                 // 19040
	sub v1.4s, v1.4s, v0.4s                      // 19044
	add x0, x26, x27, lsl #2                     // 19048
	ldr q2, [x0]                                 // 19052
	sub v2.4s, v2.4s, v0.4s                      // 19056
	ushr v2.4s, v2.4s, #30                       // 19060
	eor v3.16b, v3.16b, v3.16b                   // 19064
	sub v2.4s, v3.4s, v2.4s                      // 19068
	and v2.16b, v0.16b, v2.16b                   // 19072
	add v1.4s, v1.4s, v2.4s                      // 19076
	add x0, x26, x27, lsl #2                     // 19080
	str q1, [x0]                                 // 19084
	add x27, x27, #4                             // 19088
	cmp x27, x2                                  // 19092
	b.lo .L19036                                 // 19096
.L19100:
	cmp x2, x1                                   // 19100
	b.hs .L19184                                 // 19104
	ldr x27, [x28, #8]                           // 19108 a
	mov x26, #57345                              // 19112
	movk x26, #127, lsl #16                      // 19116
	mov x25, #0                                  // 19120
.L19124:
	ldr s16, [x27, x2, lsl #2]                   // 19124 a
	mov x0, v16.d[0]                             // 19128
	sub w0, w0, w26                              // 19132
	ldr s16, [x27, x2, lsl #2]                   // 19136 a
	mov x3, v16.d[0]                             // 19140
	sub w3, w3, w26                              // 19144
	lsr w3, w3, #30                              // 19148
	sub w3, w25, w3                              // 19152
	and w3, w26, w3                              // 19156
	add w0, w0, w3                               // 19160
	add x3, x27, x2, lsl #2                      // 19164
	str w0, [x3]                                 // 19168
	add x2, x2, #1                               // 19172
	cmp x2, x1                                   // 19176
	b.lo .L19124                                 // 19180
.L19184:
	mov x0, #0                                   // 19184
	ldr x30, [sp], #16                           // 19188
	ret                                          // 19192
	.fill 4, 1, 0

// turn(uint32_t x, uint32_t *restrict a, uint64_t a_len)
// frame of 32 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_turn:
	str x30, [sp, #-16]!                         // 19200
	// for (uint64_t i = 0; i < a_len; i++) {
	//   a[i] = x + 8380417 - a[i];
	// }
	ldr x0, [x28, #8]                            // 19204 x
	dup v0.4s, w0                                // 19208
	mov x1, #57345                               // 19212
	movk x1, #127, lsl #16                       // 19216
	dup v1.4s, w1                                // 19220
	ldr x2, [x28, #24]                           // 19224 a_len
	and x3, x2, #0x3                             // 19228
	sub x3, x2, x3                               // 19232
	cmp x3, #0                                   // 19236
	b.ls .L19288                                 // 19240
	mov x27, #0                                  // 19244
	ldr x26, [x28, #16]                          // 19248 a
.L19252:
	add v2.4s, v0.4s, v1.4s                      // 19252
	add x1, x26, x27, lsl #2                     // 19256
	ldr q3, [x1]                                 // 19260
	sub v2.4s, v2.4s, v3.4s                      // 19264
	add x1, x26, x27, lsl #2                     // 19268
	str q2, [x1]                                 // 19272
	add x27, x27, #4                             // 19276
	cmp x27, x3                                  // 19280
	b.lo .L19252                                 // 19284
.L19288:
	cmp x3, x2                                   // 19288
	b.hs .L19344                                 // 19292
	ldr x27, [x28, #16]                          // 19296 a
	mov x26, #57345                              // 19300
	movk x26, #127, lsl #16                      // 19304
.L19308:
	add w1, w0, w26                              // 19308
	ldr s16, [x27, x3, lsl #2]                   // 19312 a
	mov x4, v16.d[0]                             // 19316
	sub w1, w1, w4                               // 19320
	add x4, x27, x3, lsl #2                      // 19324
	str w1, [x4]                                 // 19328
	add x3, x3, #1                               // 19332
	cmp x3, x2                                   // 19336
	b.lo .L19308                                 // 19340
.L19344:
	mov x0, #0                                   // 19344
	ldr x30, [sp], #16                           // 19348
	ret                                          // 19352
	.fill 4, 1, 0

// pack(uint64_t c, uint8_t *restrict o, uint64_t o_len, const uint32_t *a, uint64_t a_len)
// frame of 48 bytes at x28: arguments and saved values from 0
m_pack:
	str x30, [sp, #-16]!                         // 19360
	// uint64_t acc = 0;
	// for (uint64_t i = 0; i < a_len; i++) {
	ldr x0, [x28, #40]                           // 19364 a_len
	cmp x0, #0                                   // 19368
	b.ls .L19484                                 // 19372
	mov x27, #0                                  // 19376
	mov x26, x27                                 // 19380
	ldr x25, [x28, #8]                           // 19384 c
	ldr x24, [x28, #16]                          // 19388 o
	ldr x23, [x28, #32]                          // 19392 a
.L19396:
	//   acc += (uint64_t)a[i] << ((i * c) & 7);   [a=x23 i=x26 c=x25 acc=x27]
	ldr s16, [x23, x26, lsl #2]                  // 19396 a
	mov x1, v16.d[0]                             // 19400
	mul x2, x26, x25                             // 19404
	and x2, x2, #0x7                             // 19408
	lsl x1, x1, x2                               // 19412
	add x27, x27, x1                             // 19416
	//   for (uint64_t p = (i * c) >> 3, p_end = ((i + 1) * c) >> 3; p < p_end; p++) {   [i=x26 c=x25]
	mul x1, x26, x25                             // 19420
	lsr x1, x1, #3                               // 19424
	add x2, x26, #1                              // 19428
	mul x2, x2, x25                              // 19432
	lsr x2, x2, #3                               // 19436
	cmp x1, x2                                   // 19440
	b.hs .L19472                                 // 19444
.L19448:
	//     o[p] = (uint8_t)acc;   [acc=x27 o=x24 p=x1]
	uxtb w3, w27                                 // 19448
	strb w3, [x24, x1]                           // 19452 o
	//     acc = acc >> 8;   [acc=x27]
	lsr x27, x27, #8                             // 19456
	//   }   [p=x1 p_end=x2]
	add x1, x1, #1                               // 19460
	cmp x1, x2                                   // 19464
	b.lo .L19448                                 // 19468
.L19472:
	// }   [i=x26]
	add x26, x26, #1                             // 19472
	cmp x26, x0                                  // 19476
	b.lo .L19396                                 // 19480
.L19484:
	mov x0, #0                                   // 19484
	ldr x30, [sp], #16                           // 19488
	ret                                          // 19492
	.fill 8, 1, 0

// bounded(const mldsa_io *io, uint32_t a[256], const uint8_t s[512])
// frame of 2096 bytes at x28: arguments and saved values from 0, p from 32, m from 544, b from 1056
m_bounded:
	str x30, [sp, #-16]!                         // 19504
	eor v0.16b, v0.16b, v0.16b                   // 19508
	add x0, x28, #32                             // 19512 &p
	add x1, x28, #2096                           // 19516 &next frame
.L19520:
	str q0, [x0]                                 // 19520 zeros
	add x0, x0, #16                              // 19524
	cmp x0, x1                                   // 19528
	b.lo .L19520                                 // 19532
	// for (uint64_t t = 0; t < 512; t++) {
	mov x27, #0                                  // 19536
	ldr x26, [x28, #16]                          // 19540 s
	mov x25, #2                                  // 19544
	add x24, x28, #32                            // 19548 &p
.L19552:
	//   p[t] = (uint8_t)(((uint8_t)((s[t] & 15) - 15) >> 7) + (uint8_t)((uint32_t)2 * ((uint8_t)((s[t] >> 4) - 15) >> 7)));   [s=x26 t=x27]
	ldr b16, [x26, x27]                          // 19552 s
	mov x0, v16.d[0]                             // 19556
	and w0, w0, #0xf                             // 19560
	sub w0, w0, #15                              // 19564
	uxtb w0, w0                                  // 19568
	lsr w0, w0, #7                               // 19572
	ldr b16, [x26, x27]                          // 19576 s
	mov x1, v16.d[0]                             // 19580
	lsr w1, w1, #4                               // 19584
	sub w1, w1, #15                              // 19588
	uxtb w1, w1                                  // 19592
	lsr w1, w1, #7                               // 19596
	mul w1, w25, w1                              // 19600
	add w0, w0, w1                               // 19604
	strb w0, [x24, x27]                          // 19608 p
	// }   [t=x27]
	add x27, x27, #1                             // 19612
	cmp x27, #512                                // 19616
	b.lo .L19552                                 // 19620
	// reveal(io, m, p, 512);
	mov x27, #0                                  // 19624
	add x25, x28, #544                           // 19628 &m
.L19632:
	ldr b16, [x24, x27]                          // 19632 p
	mov x0, v16.d[0]                             // 19636
	strb w0, [x25, x27]                          // 19640 m
	add x27, x27, #1                             // 19644
	cmp x27, #512                                // 19648
	b.lo .L19632                                 // 19652
	str x25, [x28, #2104]                        // 19656 argument p
	ldr x0, [x28]                                // 19660 io
	str x0, [x28, #2096]                         // 19664 argument io
	mov x1, #512                                 // 19668
	str x1, [x28, #2112]                         // 19672 argument len
	mov x2, #1                                   // 19676
	str x2, [x28, #2120]                         // 19680 argument word
	add x28, x28, #2096                          // 19684
	bl m_out1                                    // 19688
	sub x28, x28, #2096                          // 19692
	// uint64_t n = 0;
	// for (uint64_t t = 0; t < 512; t++) {
	mov x27, #0                                  // 19696
	mov x26, x27                                 // 19700
	ldr x25, [x28, #16]                          // 19704 s
	add x24, x28, #1056                          // 19708 &b
	add x23, x28, #544                           // 19712 &m
.L19716:
	//   if (n < 256) {   [n=x27]
	cmp x27, #256                                // 19716
	b.hs .L19780                                 // 19720
	//     b[n] = s[t] & 15;   [s=x25 t=x26 n=x27]
	ldr b16, [x25, x26]                          // 19724 s
	mov x0, v16.d[0]                             // 19728
	and w0, w0, #0xf                             // 19732
	str w0, [x24, x27, lsl #2]                   // 19736 b
	//     n += m[t] & 1;   [t=x26 n=x27]
	ldrb w0, [x23, x26]                          // 19740 m
	and x0, x0, #0x1                             // 19744
	add x27, x27, x0                             // 19748
	//     b[n] = s[t] >> 4;   [s=x25 t=x26 n=x27]
	ldr b16, [x25, x26]                          // 19752 s
	mov x0, v16.d[0]                             // 19756
	lsr w0, w0, #4                               // 19760
	str w0, [x24, x27, lsl #2]                   // 19764 b
	//     n += (uint64_t)m[t] >> 1;   [t=x26 n=x27]
	ldrb w0, [x23, x26]                          // 19768 m
	lsr x0, x0, #1                               // 19772
	add x27, x27, x0                             // 19776
.L19780:
	// }   [t=x26]
	add x26, x26, #1                             // 19780
	cmp x26, #512                                // 19784
	b.lo .L19716                                 // 19788
	// p_vcopy(a, 256, b, 256);
	str x27, [x28, #16]                          // 19792 n
	str x24, [x28, #2120]                        // 19796 argument b
	ldr x0, [x28]                                // 19800 io
	str x0, [x28, #2096]                         // 19804 argument io
	ldr x1, [x28, #8]                            // 19808 a
	str x1, [x28, #2104]                         // 19812 argument a
	mov x2, #256                                 // 19816
	str x2, [x28, #2112]                         // 19820 argument a_len
	str x2, [x28, #2128]                         // 19824 argument b_len
	add x28, x28, #2096                          // 19828
	bl m_vcopy                                   // 19832
	sub x28, x28, #2096                          // 19836
	// p_fifth(a);
	ldr x0, [x28]                                // 19840 io
	str x0, [x28, #2096]                         // 19844 argument io
	ldr x0, [x28, #8]                            // 19848 a
	str x0, [x28, #2104]                         // 19852 argument a
	add x28, x28, #2096                          // 19856
	bl m_fifth                                   // 19860
	sub x28, x28, #2096                          // 19864
	// return n >> 8;
	ldr x0, [x28, #16]                           // 19868 n
	lsr x0, x0, #8                               // 19872
	ldr x30, [sp], #16                           // 19876
	ret                                          // 19880
	.fill 4, 1, 0

// fifth(uint32_t a[restrict 256])
// frame of 16 bytes at x28: arguments and saved values from 0
m_fifth:
	str x30, [sp, #-16]!                         // 19888
	// for (uint64_t i = 0; i < 256; i++) {
	mov x27, #0                                  // 19892
	ldr x26, [x28, #8]                           // 19896 a
	mov x25, #205                                // 19900
	mov x24, #5                                  // 19904
.L19908:
	//   a[i] = (a[i] & 15) - 5 * ((205 * (a[i] & 15)) >> 10);   [a=x26 i=x27]
	ldr s16, [x26, x27, lsl #2]                  // 19908 a
	mov x0, v16.d[0]                             // 19912
	and w0, w0, #0xf                             // 19916
	ldr s16, [x26, x27, lsl #2]                  // 19920 a
	mov x1, v16.d[0]                             // 19924
	and w1, w1, #0xf                             // 19928
	mul w1, w25, w1                              // 19932
	lsr w1, w1, #10                              // 19936
	mul w1, w24, w1                              // 19940
	sub w0, w0, w1                               // 19944
	str w0, [x26, x27, lsl #2]                   // 19948 a
	// }   [i=x27]
	add x27, x27, #1                             // 19952
	cmp x27, #256                                // 19956
	b.lo .L19908                                 // 19960
	mov x0, #0                                   // 19964
	ldr x30, [sp], #16                           // 19968
	ret                                          // 19972
	.fill 8, 1, 0

// vcopy(uint32_t *restrict a, uint64_t a_len, const uint32_t *b, uint64_t b_len)
// frame of 48 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_vcopy:
	str x30, [sp, #-16]!                         // 19984
	// for (uint64_t i = 0; i < a_len; i++) {
	//   a[i] = b[i];
	// }
	ldr x0, [x28, #16]                           // 19988 a_len
	and x1, x0, #0x3                             // 19992
	sub x1, x0, x1                               // 19996
	cmp x1, #0                                   // 20000
	b.ls .L20048                                 // 20004
	mov x27, #0                                  // 20008
	ldr x26, [x28, #8]                           // 20012 a
	ldr x25, [x28, #24]                          // 20016 b
.L20020:
	add x2, x25, x27, lsl #2                     // 20020
	ldr q0, [x2]                                 // 20024
	add x2, x26, x27, lsl #2                     // 20028
	str q0, [x2]                                 // 20032
	add x27, x27, #4                             // 20036
	cmp x27, x1                                  // 20040
	b.lo .L20020                                 // 20044
.L20048:
	cmp x1, x0                                   // 20048
	b.hs .L20092                                 // 20052
	ldr x27, [x28, #8]                           // 20056 a
	ldr x26, [x28, #24]                          // 20060 b
.L20064:
	ldr s16, [x26, x1, lsl #2]                   // 20064 b
	mov x2, v16.d[0]                             // 20068
	add x3, x27, x1, lsl #2                      // 20072
	str w2, [x3]                                 // 20076
	add x1, x1, #1                               // 20080
	cmp x1, x0                                   // 20084
	b.lo .L20064                                 // 20088
.L20092:
	mov x0, #0                                   // 20092
	ldr x30, [sp], #16                           // 20096
	ret                                          // 20100
	.fill 8, 1, 0

// expand(uint32_t A[restrict 4096], const uint8_t rho[32])
// frame of 1072 bytes at x28: arguments and saved values from 0, s from 48, ix from 1056
m_expand:
	str x30, [sp, #-16]!                         // 20112
	eor v0.16b, v0.16b, v0.16b                   // 20116
	add x0, x28, #48                             // 20120 &s
	add x1, x28, #1072                           // 20124 &next frame
.L20128:
	str q0, [x0]                                 // 20128 zeros
	add x0, x0, #16                              // 20132
	cmp x0, x1                                   // 20136
	b.lo .L20128                                 // 20140
	// uint64_t ok = 1;
	// for (uint64_t r = 0; r < 4; r++) {
	mov x0, #1                                   // 20144
	str x0, [x28, #24]                           // 20148 =1
	mov x27, #0                                  // 20152
	ldr x26, [x28]                               // 20156 io
	ldr x25, [x28, #16]                          // 20160 rho
.L20164:
	//   for (uint64_t c = 0; c < 4; c++) {
	str x27, [x28, #32]                          // 20164 r
	mov x24, #0                                  // 20168
.L20172:
	//     ix[0] = (uint8_t)c;   [c=x24]
	strb w24, [x28, #1056]                       // 20172 ix
	//     ix[1] = (uint8_t)r;   [r=x27]
	strb w27, [x28, #1057]                       // 20176 ix+1
	//     p_shake128_2(rho, 32, ix, 2, s, 840);   [rho=x25 io=x26]
	str x24, [x28, #40]                          // 20180 c
	str x26, [x28, #1072]                        // 20184 argument io
	str x25, [x28, #1080]                        // 20188 argument m0
	mov x0, #32                                  // 20192
	str x0, [x28, #1088]                         // 20196 argument m0_len
	add x1, x28, #1056                           // 20200 &ix
	str x1, [x28, #1096]                         // 20204 argument m1
	mov x2, #2                                   // 20208
	str x2, [x28, #1104]                         // 20212 argument m1_len
	add x3, x28, #48                             // 20216 &s
	str x3, [x28, #1112]                         // 20220 argument out
	mov x4, #840                                 // 20224
	str x4, [x28, #1120]                         // 20228 argument out_len
	add x28, x28, #1072                          // 20232
	bl m_shake128_2                              // 20236
	sub x28, x28, #1072                          // 20240
	//     uint64_t a = p_uniform(280, A + 256 * (4 * r + c), s);
	mov x0, #4                                   // 20244
	ldr x1, [x28, #32]                           // 20248 r
	mul x2, x0, x1                               // 20252
	ldr x3, [x28, #40]                           // 20256 c
	add x2, x2, x3                               // 20260
	mov x4, #256                                 // 20264
	mul x2, x4, x2                               // 20268
	ldr x5, [x28, #8]                            // 20272 A
	add x2, x5, x2, lsl #2                       // 20276
	str x2, [x28, #1088]                         // 20280 argument a
	ldr x2, [x28]                                // 20284 io
	str x2, [x28, #1072]                         // 20288 argument io
	mov x6, #280                                 // 20292
	str x6, [x28, #1080]                         // 20296 argument k
	add x7, x28, #48                             // 20300 &s
	str x7, [x28, #1096]                         // 20304 argument s
	add x28, x28, #1072                          // 20308
	bl m_uniform                                 // 20312
	sub x28, x28, #1072                          // 20316
	//     if (a == 0) {   [a=x0]
	cmp x0, #0                                   // 20320
	b.ne .L20472                                 // 20324
	//       p_shake128_2(rho, 32, ix, 2, s, 1008);
	ldr x0, [x28]                                // 20328 io
	str x0, [x28, #1072]                         // 20332 argument io
	ldr x1, [x28, #16]                           // 20336 rho
	str x1, [x28, #1080]                         // 20340 argument m0
	mov x2, #32                                  // 20344
	str x2, [x28, #1088]                         // 20348 argument m0_len
	add x3, x28, #1056                           // 20352 &ix
	str x3, [x28, #1096]                         // 20356 argument m1
	mov x4, #2                                   // 20360
	str x4, [x28, #1104]                         // 20364 argument m1_len
	add x5, x28, #48                             // 20368 &s
	str x5, [x28, #1112]                         // 20372 argument out
	mov x6, #1008                                // 20376
	str x6, [x28, #1120]                         // 20380 argument out_len
	add x28, x28, #1072                          // 20384
	bl m_shake128_2                              // 20388
	sub x28, x28, #1072                          // 20392
	//       a = p_uniform(336, A + 256 * (4 * r + c), s);
	mov x0, #4                                   // 20396
	ldr x1, [x28, #32]                           // 20400 r
	mul x2, x0, x1                               // 20404
	ldr x3, [x28, #40]                           // 20408 c
	add x2, x2, x3                               // 20412
	mov x4, #256                                 // 20416
	mul x2, x4, x2                               // 20420
	ldr x5, [x28, #8]                            // 20424 A
	add x2, x5, x2, lsl #2                       // 20428
	str x2, [x28, #1088]                         // 20432 argument a
	ldr x2, [x28]                                // 20436 io
	str x2, [x28, #1072]                         // 20440 argument io
	mov x6, #336                                 // 20444
	str x6, [x28, #1080]                         // 20448 argument k
	add x7, x28, #48                             // 20452 &s
	str x7, [x28, #1096]                         // 20456 argument s
	add x28, x28, #1072                          // 20460
	bl m_uniform                                 // 20464
	sub x28, x28, #1072                          // 20468
.L20472:
	//     ok &= a;   [a=x0]
	ldr x1, [x28, #24]                           // 20472 ok
	and x0, x1, x0                               // 20476
	//   }
	ldr x1, [x28, #40]                           // 20480 c
	add x24, x1, #1                              // 20484
	str x0, [x28, #24]                           // 20488 ok
	ldr x26, [x28]                               // 20492 io
	ldr x27, [x28, #32]                          // 20496 r
	ldr x25, [x28, #16]                          // 20500 rho
	cmp x24, #4                                  // 20504
	b.lo .L20172                                 // 20508
	// }   [r=x27]
	add x27, x27, #1                             // 20512
	cmp x27, #4                                  // 20516
	b.lo .L20164                                 // 20520
	// return ok;
	ldr x30, [sp], #16                           // 20524
	ret                                          // 20528
	.fill 12, 1, 0

// uniform(uint64_t k, uint32_t a[restrict 256], const uint8_t s[1008])
// frame of 32 bytes at x28: arguments and saved values from 0
m_uniform:
	str x30, [sp, #-16]!                         // 20544
	// uint64_t n = 0;
	// for (uint64_t t = 0, t_end = k; t < t_end; t++) {
	mov x0, #0                                   // 20548
	ldr x1, [x28, #8]                            // 20552 k
	cmp x1, #0                                   // 20556
	b.ls .L20664                                 // 20560
	mov x27, x0                                  // 20564
	ldr x26, [x28, #16]                          // 20568 a
	ldr x25, [x28, #24]                          // 20572 s
	mov x24, #3                                  // 20576
	mov x23, #57345                              // 20580
	movk x23, #127, lsl #16                      // 20584
.L20588:
	//   uint32_t load24_r = p_load24(s + 3 * t);   [t=x27 s=x25]
	mul x2, x24, x27                             // 20588
	add x2, x25, x2                              // 20592
	//     load24: return s[0] + ((uint32_t)s[1] << 8) + ((uint32_t)s[2] << 16);
	ldrh w3, [x2]                                // 20596
	ldrb w2, [x2, #2]                            // 20600
	lsl x2, x2, #16                              // 20604
	add x2, x3, x2                               // 20608
	//   uint32_t z = load24_r & 0x7fffff;   [load24_r=x2]
	and w2, w2, #0x7fffff                        // 20612
	//   if (z < 8380417 && n < 256) {   [z=x2 n=x0]
	cmp x2, x23                                  // 20616
	cset w3, lo                                  // 20620
	cmp x0, #256                                 // 20624
	cset w4, lo                                  // 20628
	and w3, w3, w4                               // 20632
	cmp x3, #0                                   // 20636
	b.eq .L20652                                 // 20640
	//     a[n] = z;   [a=x26 n=x0 z=x2]
	str w2, [x26, x0, lsl #2]                    // 20644 a
	//     n += 1;   [n=x0]
	add x0, x0, #1                               // 20648
.L20652:
	// }   [t=x27 t_end=x1]
	add x27, x27, #1                             // 20652
	cmp x27, x1                                  // 20656
	b.lo .L20588                                 // 20660
.L20664:
	// return n >> 8;   [n=x0]
	lsr x0, x0, #8                               // 20664
	ldr x30, [sp], #16                           // 20668
	ret                                          // 20672
	.fill 12, 1, 0

// shake128_2(const uint8_t *m0, uint64_t m0_len, const uint8_t *m1, uint64_t m1_len, uint8_t *restrict out, uint64_t out_len)
// frame of 272 bytes at x28: arguments and saved values from 0, state from 64
m_shake128_2:
	str x30, [sp, #-16]!                         // 20688
	eor v0.16b, v0.16b, v0.16b                   // 20692
	add x0, x28, #64                             // 20696 &state
	add x1, x28, #272                            // 20700 &next frame
.L20704:
	str q0, [x0]                                 // 20704 zeros
	add x0, x0, #16                              // 20708
	cmp x0, x1                                   // 20712
	b.lo .L20704                                 // 20716
	// uint64_t pos = 0;
	// pos = p_sponge_absorb(pos, 168, state, m0, m0_len);   [pos=0]
	ldr x0, [x28]                                // 20720 io
	str x0, [x28, #272]                          // 20724 argument io
	mov x2, #0                                   // 20728
	str x2, [x28, #280]                          // 20732 argument p
	mov x3, #168                                 // 20736
	str x3, [x28, #288]                          // 20740 argument rate
	add x4, x28, #64                             // 20744 &state
	str x4, [x28, #296]                          // 20748 argument a
	ldr x5, [x28, #8]                            // 20752 m0
	str x5, [x28, #304]                          // 20756 argument m
	ldr x5, [x28, #16]                           // 20760 m0_len
	str x5, [x28, #312]                          // 20764 argument m_len
	add x28, x28, #272                           // 20768
	bl m_sponge_absorb                           // 20772
	sub x28, x28, #272                           // 20776
	// pos = p_sponge_absorb(pos, 168, state, m1, m1_len);   [pos=x0]
	str x0, [x28, #280]                          // 20780 argument p
	ldr x0, [x28]                                // 20784 io
	str x0, [x28, #272]                          // 20788 argument io
	mov x1, #168                                 // 20792
	str x1, [x28, #288]                          // 20796 argument rate
	add x2, x28, #64                             // 20800 &state
	str x2, [x28, #296]                          // 20804 argument a
	ldr x3, [x28, #24]                           // 20808 m1
	str x3, [x28, #304]                          // 20812 argument m
	ldr x3, [x28, #32]                           // 20816 m1_len
	str x3, [x28, #312]                          // 20820 argument m_len
	add x28, x28, #272                           // 20824
	bl m_sponge_absorb                           // 20828
	sub x28, x28, #272                           // 20832
	// p_sponge_squeeze(pos, 168, 31, state, out, out_len);   [pos=x0]
	str x0, [x28, #280]                          // 20836 argument p
	ldr x0, [x28]                                // 20840 io
	str x0, [x28, #272]                          // 20844 argument io
	mov x0, #168                                 // 20848
	str x0, [x28, #288]                          // 20852 argument rate
	mov x1, #31                                  // 20856
	str x1, [x28, #296]                          // 20860 argument d
	add x2, x28, #64                             // 20864 &state
	str x2, [x28, #304]                          // 20868 argument a
	ldr x3, [x28, #40]                           // 20872 out
	str x3, [x28, #312]                          // 20876 argument out
	ldr x3, [x28, #48]                           // 20880 out_len
	str x3, [x28, #320]                          // 20884 argument out_len
	add x28, x28, #272                           // 20888
	bl m_sponge_squeeze                          // 20892
	sub x28, x28, #272                           // 20896
	mov x0, #0                                   // 20900
	ldr x30, [sp], #16                           // 20904
	ret                                          // 20908
	.fill 16, 1, 0

// shake256_2(const uint8_t *m0, uint64_t m0_len, const uint8_t *m1, uint64_t m1_len, uint8_t *restrict out, uint64_t out_len)
// frame of 272 bytes at x28: arguments and saved values from 0, state from 64
m_shake256_2:
	str x30, [sp, #-16]!                         // 20928
	eor v0.16b, v0.16b, v0.16b                   // 20932
	add x0, x28, #64                             // 20936 &state
	add x1, x28, #272                            // 20940 &next frame
.L20944:
	str q0, [x0]                                 // 20944 zeros
	add x0, x0, #16                              // 20948
	cmp x0, x1                                   // 20952
	b.lo .L20944                                 // 20956
	// uint64_t pos = 0;
	// pos = p_sponge_absorb(pos, 136, state, m0, m0_len);   [pos=0]
	ldr x0, [x28]                                // 20960 io
	str x0, [x28, #272]                          // 20964 argument io
	mov x2, #0                                   // 20968
	str x2, [x28, #280]                          // 20972 argument p
	mov x3, #136                                 // 20976
	str x3, [x28, #288]                          // 20980 argument rate
	add x4, x28, #64                             // 20984 &state
	str x4, [x28, #296]                          // 20988 argument a
	ldr x5, [x28, #8]                            // 20992 m0
	str x5, [x28, #304]                          // 20996 argument m
	ldr x5, [x28, #16]                           // 21000 m0_len
	str x5, [x28, #312]                          // 21004 argument m_len
	add x28, x28, #272                           // 21008
	bl m_sponge_absorb                           // 21012
	sub x28, x28, #272                           // 21016
	// pos = p_sponge_absorb(pos, 136, state, m1, m1_len);   [pos=x0]
	str x0, [x28, #280]                          // 21020 argument p
	ldr x0, [x28]                                // 21024 io
	str x0, [x28, #272]                          // 21028 argument io
	mov x1, #136                                 // 21032
	str x1, [x28, #288]                          // 21036 argument rate
	add x2, x28, #64                             // 21040 &state
	str x2, [x28, #296]                          // 21044 argument a
	ldr x3, [x28, #24]                           // 21048 m1
	str x3, [x28, #304]                          // 21052 argument m
	ldr x3, [x28, #32]                           // 21056 m1_len
	str x3, [x28, #312]                          // 21060 argument m_len
	add x28, x28, #272                           // 21064
	bl m_sponge_absorb                           // 21068
	sub x28, x28, #272                           // 21072
	// p_sponge_squeeze(pos, 136, 31, state, out, out_len);   [pos=x0]
	str x0, [x28, #280]                          // 21076 argument p
	ldr x0, [x28]                                // 21080 io
	str x0, [x28, #272]                          // 21084 argument io
	mov x0, #136                                 // 21088
	str x0, [x28, #288]                          // 21092 argument rate
	mov x1, #31                                  // 21096
	str x1, [x28, #296]                          // 21100 argument d
	add x2, x28, #64                             // 21104 &state
	str x2, [x28, #304]                          // 21108 argument a
	ldr x3, [x28, #40]                           // 21112 out
	str x3, [x28, #312]                          // 21116 argument out
	ldr x3, [x28, #48]                           // 21120 out_len
	str x3, [x28, #320]                          // 21124 argument out_len
	add x28, x28, #272                           // 21128
	bl m_sponge_squeeze                          // 21132
	sub x28, x28, #272                           // 21136
	mov x0, #0                                   // 21140
	ldr x30, [sp], #16                           // 21144
	ret                                          // 21148
	.fill 16, 1, 0

// shake256_1(const uint8_t *m0, uint64_t m0_len, uint8_t *restrict out, uint64_t out_len)
// frame of 256 bytes at x28: arguments and saved values from 0, state from 48
m_shake256_1:
	str x30, [sp, #-16]!                         // 21168
	eor v0.16b, v0.16b, v0.16b                   // 21172
	add x0, x28, #48                             // 21176 &state
	add x1, x28, #256                            // 21180 &next frame
.L21184:
	str q0, [x0]                                 // 21184 zeros
	add x0, x0, #16                              // 21188
	cmp x0, x1                                   // 21192
	b.lo .L21184                                 // 21196
	// uint64_t pos = 0;
	// pos = p_sponge_absorb(pos, 136, state, m0, m0_len);   [pos=0]
	ldr x0, [x28]                                // 21200 io
	str x0, [x28, #256]                          // 21204 argument io
	mov x2, #0                                   // 21208
	str x2, [x28, #264]                          // 21212 argument p
	mov x3, #136                                 // 21216
	str x3, [x28, #272]                          // 21220 argument rate
	add x4, x28, #48                             // 21224 &state
	str x4, [x28, #280]                          // 21228 argument a
	ldr x5, [x28, #8]                            // 21232 m0
	str x5, [x28, #288]                          // 21236 argument m
	ldr x5, [x28, #16]                           // 21240 m0_len
	str x5, [x28, #296]                          // 21244 argument m_len
	add x28, x28, #256                           // 21248
	bl m_sponge_absorb                           // 21252
	sub x28, x28, #256                           // 21256
	// p_sponge_squeeze(pos, 136, 31, state, out, out_len);   [pos=x0]
	str x0, [x28, #264]                          // 21260 argument p
	ldr x0, [x28]                                // 21264 io
	str x0, [x28, #256]                          // 21268 argument io
	mov x0, #136                                 // 21272
	str x0, [x28, #272]                          // 21276 argument rate
	mov x1, #31                                  // 21280
	str x1, [x28, #280]                          // 21284 argument d
	add x2, x28, #48                             // 21288 &state
	str x2, [x28, #288]                          // 21292 argument a
	ldr x3, [x28, #24]                           // 21296 out
	str x3, [x28, #296]                          // 21300 argument out
	ldr x3, [x28, #32]                           // 21304 out_len
	str x3, [x28, #304]                          // 21308 argument out_len
	add x28, x28, #256                           // 21312
	bl m_sponge_squeeze                          // 21316
	sub x28, x28, #256                           // 21320
	mov x0, #0                                   // 21324
	ldr x30, [sp], #16                           // 21328
	ret                                          // 21332
	.fill 8, 1, 0

// shake256_3(const uint8_t *m0, uint64_t m0_len, const uint8_t *m1, uint64_t m1_len, const uint8_t *m2, uint64_t m2_len, uint8_t *restrict out, uint64_t out_len)
// frame of 288 bytes at x28: arguments and saved values from 0, state from 80
m_shake256_3:
	str x30, [sp, #-16]!                         // 21344
	eor v0.16b, v0.16b, v0.16b                   // 21348
	add x0, x28, #80                             // 21352 &state
	add x1, x28, #288                            // 21356 &next frame
.L21360:
	str q0, [x0]                                 // 21360 zeros
	add x0, x0, #16                              // 21364
	cmp x0, x1                                   // 21368
	b.lo .L21360                                 // 21372
	// uint64_t pos = 0;
	// pos = p_sponge_absorb(pos, 136, state, m0, m0_len);   [pos=0]
	ldr x0, [x28]                                // 21376 io
	str x0, [x28, #288]                          // 21380 argument io
	mov x2, #0                                   // 21384
	str x2, [x28, #296]                          // 21388 argument p
	mov x3, #136                                 // 21392
	str x3, [x28, #304]                          // 21396 argument rate
	add x4, x28, #80                             // 21400 &state
	str x4, [x28, #312]                          // 21404 argument a
	ldr x5, [x28, #8]                            // 21408 m0
	str x5, [x28, #320]                          // 21412 argument m
	ldr x5, [x28, #16]                           // 21416 m0_len
	str x5, [x28, #328]                          // 21420 argument m_len
	add x28, x28, #288                           // 21424
	bl m_sponge_absorb                           // 21428
	sub x28, x28, #288                           // 21432
	// pos = p_sponge_absorb(pos, 136, state, m1, m1_len);   [pos=x0]
	str x0, [x28, #296]                          // 21436 argument p
	ldr x0, [x28]                                // 21440 io
	str x0, [x28, #288]                          // 21444 argument io
	mov x1, #136                                 // 21448
	str x1, [x28, #304]                          // 21452 argument rate
	add x2, x28, #80                             // 21456 &state
	str x2, [x28, #312]                          // 21460 argument a
	ldr x3, [x28, #24]                           // 21464 m1
	str x3, [x28, #320]                          // 21468 argument m
	ldr x3, [x28, #32]                           // 21472 m1_len
	str x3, [x28, #328]                          // 21476 argument m_len
	add x28, x28, #288                           // 21480
	bl m_sponge_absorb                           // 21484
	sub x28, x28, #288                           // 21488
	// pos = p_sponge_absorb(pos, 136, state, m2, m2_len);   [pos=x0]
	str x0, [x28, #296]                          // 21492 argument p
	ldr x0, [x28]                                // 21496 io
	str x0, [x28, #288]                          // 21500 argument io
	mov x1, #136                                 // 21504
	str x1, [x28, #304]                          // 21508 argument rate
	add x2, x28, #80                             // 21512 &state
	str x2, [x28, #312]                          // 21516 argument a
	ldr x3, [x28, #40]                           // 21520 m2
	str x3, [x28, #320]                          // 21524 argument m
	ldr x3, [x28, #48]                           // 21528 m2_len
	str x3, [x28, #328]                          // 21532 argument m_len
	add x28, x28, #288                           // 21536
	bl m_sponge_absorb                           // 21540
	sub x28, x28, #288                           // 21544
	// p_sponge_squeeze(pos, 136, 31, state, out, out_len);   [pos=x0]
	str x0, [x28, #296]                          // 21548 argument p
	ldr x0, [x28]                                // 21552 io
	str x0, [x28, #288]                          // 21556 argument io
	mov x0, #136                                 // 21560
	str x0, [x28, #304]                          // 21564 argument rate
	mov x1, #31                                  // 21568
	str x1, [x28, #312]                          // 21572 argument d
	add x2, x28, #80                             // 21576 &state
	str x2, [x28, #320]                          // 21580 argument a
	ldr x3, [x28, #56]                           // 21584 out
	str x3, [x28, #328]                          // 21588 argument out
	ldr x3, [x28, #64]                           // 21592 out_len
	str x3, [x28, #336]                          // 21596 argument out_len
	add x28, x28, #288                           // 21600
	bl m_sponge_squeeze                          // 21604
	sub x28, x28, #288                           // 21608
	mov x0, #0                                   // 21612
	ldr x30, [sp], #16                           // 21616
	ret                                          // 21620
	.fill 8, 1, 0

// sponge_squeeze(uint64_t p, uint64_t rate, uint64_t d, uint64_t a[restrict 25], uint8_t *restrict out, uint64_t out_len)
// frame of 64 bytes at x28: arguments and saved values from 0
m_sponge_squeeze:
	str x30, [sp, #-16]!                         // 21632
	// p_sponge_xor(p, d, a);
	//   sponge_xor: a[p >> 3] ^= (uint64_t)(uint8_t)b << (8 * (p & 7));
	ldr x0, [x28, #8]                            // 21636 p
	lsr x1, x0, #3                               // 21640
	lsr x2, x0, #3                               // 21644
	ldr x3, [x28, #32]                           // 21648 sponge_squeeze.a
	ldr x2, [x3, x2, lsl #3]                     // 21652 sponge_squeeze.a
	ldr x4, [x28, #24]                           // 21656 b
	uxtb w4, w4                                  // 21660
	and x0, x0, #0x7                             // 21664
	mov x5, #8                                   // 21668
	mul x0, x5, x0                               // 21672
	lsl x0, x4, x0                               // 21676
	eor x0, x2, x0                               // 21680
	str x0, [x3, x1, lsl #3]                     // 21684 sponge_squeeze.a
	// p_sponge_xor(rate - 1, 128, a);
	ldr x0, [x28, #16]                           // 21688 rate
	sub x1, x0, #1                               // 21692
	//   sponge_xor: a[p >> 3] ^= (uint64_t)(uint8_t)b << (8 * (p & 7));   [p=x1 sponge_squeeze.a=x3 b=128]
	lsr x2, x1, #3                               // 21696
	lsr x4, x1, #3                               // 21700
	ldr x4, [x3, x4, lsl #3]                     // 21704 sponge_squeeze.a
	and x1, x1, #0x7                             // 21708
	mul x1, x5, x1                               // 21712
	mov x6, #128                                 // 21716
	lsl x1, x6, x1                               // 21720
	eor x1, x4, x1                               // 21724
	str x1, [x3, x2, lsl #3]                     // 21728 sponge_squeeze.a
	// uint64_t blocks = out_len / rate;   [rate=x0]
	ldr x1, [x28, #48]                           // 21732 out_len
	udiv x2, x1, x0                              // 21736
	// for (uint64_t i = 0, i_end = blocks; i < i_end; i++) {   [blocks=x2]
	cmp x2, #0                                   // 21740
	b.ls .L21884                                 // 21744
	str x2, [x28, #24]                           // 21748 blocks
	mov x4, #0                                   // 21752
	str x4, [x28, #8]                            // 21756 =0
	ldr x27, [x28]                               // 21760 io
.L21764:
	//   p_keccak_f(a);   [a=x3 io=x27]
	str x27, [x28, #64]                          // 21764 argument io
	str x3, [x28, #72]                           // 21768 argument a
	add x28, x28, #64                            // 21772
	bl m_keccak_f                                // 21776
	sub x28, x28, #64                            // 21780
	//   p_sponge_read(out + rate * i, rate, a);
	ldr x0, [x28, #16]                           // 21784 rate
	ldr x1, [x28, #8]                            // 21788 i
	mul x2, x0, x1                               // 21792
	ldr x3, [x28, #40]                           // 21796 out
	add x2, x3, x2                               // 21800
	str x2, [x28, #72]                           // 21804 argument out
	str x0, [x28, #80]                           // 21808 argument out_len
	ldr x2, [x28]                                // 21812 io
	str x2, [x28, #64]                           // 21816 argument io
	ldr x4, [x28, #32]                           // 21820 a
	str x4, [x28, #88]                           // 21824 argument a
	add x28, x28, #64                            // 21828
	bl m_sponge_read                             // 21832
	sub x28, x28, #64                            // 21836
	// }
	ldr x0, [x28, #8]                            // 21840 i
	add x0, x0, #1                               // 21844
	str x0, [x28, #8]                            // 21848 i
	ldr x27, [x28]                               // 21852 io
	ldr x3, [x28, #32]                           // 21856 a
	ldr x1, [x28, #24]                           // 21860 blocks
	cmp x0, x1                                   // 21864
	b.lo .L21764                                 // 21868
	ldr x0, [x28, #16]                           // 21872 rate
	mov x2, x1                                   // 21876
	ldr x1, [x28, #48]                           // 21880 out_len
.L21884:
	// uint64_t rest = out_len % rate;   [out_len=x1 rate=x0]
	udiv x4, x1, x0                              // 21884
	mul x4, x4, x0                               // 21888
	sub x1, x1, x4                               // 21892
	// if (rest != 0) {   [rest=x1]
	cmp x1, #0                                   // 21896
	b.eq .L21996                                 // 21900
	//   p_keccak_f(a);   [a=x3]
	str x1, [x28, #8]                            // 21904 rest
	str x2, [x28, #24]                           // 21908 blocks
	str x3, [x28, #72]                           // 21912 argument a
	ldr x4, [x28]                                // 21916 io
	str x4, [x28, #64]                           // 21920 argument io
	add x28, x28, #64                            // 21924
	bl m_keccak_f                                // 21928
	sub x28, x28, #64                            // 21932
	//   p_sponge_read(out + rate * blocks, rest, a);
	ldr x0, [x28, #16]                           // 21936 rate
	ldr x1, [x28, #24]                           // 21940 blocks
	mul x0, x0, x1                               // 21944
	ldr x1, [x28, #40]                           // 21948 out
	add x0, x1, x0                               // 21952
	str x0, [x28, #72]                           // 21956 argument out
	ldr x0, [x28]                                // 21960 io
	str x0, [x28, #64]                           // 21964 argument io
	ldr x0, [x28, #8]                            // 21968 rest
	str x0, [x28, #80]                           // 21972 argument out_len
	ldr x0, [x28, #32]                           // 21976 a
	str x0, [x28, #88]                           // 21980 argument a
	add x28, x28, #64                            // 21984
	bl m_sponge_read                             // 21988
	sub x28, x28, #64                            // 21992
.L21996:
	mov x0, #0                                   // 21996
	ldr x30, [sp], #16                           // 22000
	ret                                          // 22004
	.fill 8, 1, 0

// sponge_read(uint8_t *restrict out, uint64_t out_len, const uint64_t a[25])
// frame of 32 bytes at x28: arguments and saved values from 0
m_sponge_read:
	str x30, [sp, #-16]!                         // 22016
	// for (uint64_t i = 0, i_end = out_len >> 3; i < i_end; i++) {
	ldr x0, [x28, #16]                           // 22020 out_len
	lsr x1, x0, #3                               // 22024
	cmp x1, #0                                   // 22028
	b.ls .L22168                                 // 22032
	mov x27, #0                                  // 22036
	ldr x26, [x28, #8]                           // 22040 out
	ldr x25, [x28, #24]                          // 22044 a
	mov x24, #8                                  // 22048
.L22052:
	//   p_store_lane(a[i], out + 8 * i);   [a=x25 i=x27 out=x26]
	ldr x2, [x25, x27, lsl #3]                   // 22052 a
	mul x3, x24, x27                             // 22056
	add x3, x26, x3                              // 22060
	//     store_lane: out[0] = (uint8_t)v;   [v=x2]
	uxtb w4, w2                                  // 22064
	strb w4, [x3]                                // 22068
	//     store_lane: out[1] = (uint8_t)(v >> 8);   [v=x2]
	lsr x4, x2, #8                               // 22072
	uxtb w4, w4                                  // 22076
	strb w4, [x3, #1]                            // 22080
	//     store_lane: out[2] = (uint8_t)(v >> 16);   [v=x2]
	lsr x4, x2, #16                              // 22084
	uxtb w4, w4                                  // 22088
	strb w4, [x3, #2]                            // 22092
	//     store_lane: out[3] = (uint8_t)(v >> 24);   [v=x2]
	lsr x4, x2, #24                              // 22096
	uxtb w4, w4                                  // 22100
	strb w4, [x3, #3]                            // 22104
	//     store_lane: out[4] = (uint8_t)(v >> 32);   [v=x2]
	lsr x4, x2, #32                              // 22108
	uxtb w4, w4                                  // 22112
	strb w4, [x3, #4]                            // 22116
	//     store_lane: out[5] = (uint8_t)(v >> 40);   [v=x2]
	lsr x4, x2, #40                              // 22120
	uxtb w4, w4                                  // 22124
	strb w4, [x3, #5]                            // 22128
	//     store_lane: out[6] = (uint8_t)(v >> 48);   [v=x2]
	lsr x4, x2, #48                              // 22132
	uxtb w4, w4                                  // 22136
	strb w4, [x3, #6]                            // 22140
	//     store_lane: out[7] = (uint8_t)(v >> 56);   [v=x2]
	lsr x2, x2, #56                              // 22144
	uxtb w2, w2                                  // 22148
	strb w2, [x3, #7]                            // 22152
	// }   [i=x27 i_end=x1]
	add x27, x27, #1                             // 22156
	cmp x27, x1                                  // 22160
	b.lo .L22052                                 // 22164
.L22168:
	// for (uint64_t j = out_len - (out_len & 7); j < out_len; j++) {   [out_len=x0]
	and x1, x0, #0x7                             // 22168
	sub x1, x0, x1                               // 22172
	cmp x1, x0                                   // 22176
	b.hs .L22236                                 // 22180
	ldr x27, [x28, #8]                           // 22184 out
	ldr x26, [x28, #24]                          // 22188 a
	mov x25, #8                                  // 22192
.L22196:
	//   out[j] = (uint8_t)(a[j >> 3] >> (8 * (j & 7)));   [j=x1 a=x26 out=x27]
	lsr x2, x1, #3                               // 22196
	ldr x2, [x26, x2, lsl #3]                    // 22200 a
	and x3, x1, #0x7                             // 22204
	mul x3, x25, x3                              // 22208
	lsr x2, x2, x3                               // 22212
	uxtb w2, w2                                  // 22216
	strb w2, [x27, x1]                           // 22220 out
	// }   [j=x1]
	add x1, x1, #1                               // 22224
	cmp x1, x0                                   // 22228
	b.lo .L22196                                 // 22232
.L22236:
	mov x0, #0                                   // 22236
	ldr x30, [sp], #16                           // 22240
	ret                                          // 22244
	.fill 8, 1, 0

// sponge_absorb(uint64_t p, uint64_t rate, uint64_t a[restrict 25], const uint8_t *m, uint64_t m_len)
// frame of 48 bytes at x28: arguments and saved values from 0
m_sponge_absorb:
	str x30, [sp, #-16]!                         // 22256
	// uint64_t pos = p;
	// for (uint64_t i = 0; i < m_len; i++) {
	ldr x0, [x28, #40]                           // 22260 m_len
	cmp x0, #0                                   // 22264
	b.ls .L22424                                 // 22268
	ldr x27, [x28, #8]                           // 22272 p
	mov x26, #0                                  // 22276
	ldr x25, [x28]                               // 22280 io
	ldr x24, [x28, #16]                          // 22284 rate
	ldr x23, [x28, #24]                          // 22288 a
	ldr x22, [x28, #32]                          // 22292 m
.L22296:
	//   p_sponge_xor(pos, m[i], a);   [m=x22 i=x26 pos=x27]
	ldr b16, [x22, x26]                          // 22296 m
	mov x1, v16.d[0]                             // 22300
	//     sponge_xor: a[p >> 3] ^= (uint64_t)(uint8_t)b << (8 * (p & 7));   [p=x27 sponge_absorb.a=x23 b=x1]
	lsr x2, x27, #3                              // 22304
	lsr x3, x27, #3                              // 22308
	ldr x3, [x23, x3, lsl #3]                    // 22312 sponge_absorb.a
	uxtb w1, w1                                  // 22316
	and x4, x27, #0x7                            // 22320
	mov x5, #8                                   // 22324
	mul x4, x5, x4                               // 22328
	lsl x1, x1, x4                               // 22332
	eor x1, x3, x1                               // 22336
	str x1, [x23, x2, lsl #3]                    // 22340 sponge_absorb.a
	//   pos += 1;   [pos=x27]
	add x27, x27, #1                             // 22344
	//   if (pos == rate) {   [pos=x27 rate=x24]
	cmp x27, x24                                 // 22348
	b.ne .L22408                                 // 22352
	//     p_keccak_f(a);   [a=x23 io=x25]
	str x26, [x28, #8]                           // 22356 i
	str x25, [x28, #48]                          // 22360 argument io
	str x23, [x28, #56]                          // 22364 argument a
	add x28, x28, #48                            // 22368
	bl m_keccak_f                                // 22372
	sub x28, x28, #48                            // 22376
	//     pos = 0;
	ldr x25, [x28]                               // 22380 io
	ldr x24, [x28, #16]                          // 22384 rate
	mov x27, #0                                  // 22388
	ldr x23, [x28, #24]                          // 22392 a
	ldr x22, [x28, #32]                          // 22396 m
	ldr x26, [x28, #8]                           // 22400 i
	ldr x0, [x28, #40]                           // 22404
.L22408:
	// }   [i=x26]
	add x26, x26, #1                             // 22408
	cmp x26, x0                                  // 22412
	b.lo .L22296                                 // 22416
	str x27, [x28, #8]                           // 22420 pos
.L22424:
	// return pos;
	ldr x0, [x28, #8]                            // 22424 pos
	ldr x30, [sp], #16                           // 22428
	ret                                          // 22432
	.fill 12, 1, 0

// keccak_f(uint64_t a[restrict 25])
// frame of 256 bytes at x28: arguments and saved values from 0
m_keccak_f:
	str x30, [sp, #-16]!                         // 22448
	// uint64_t a0 = a[0];
	ldr x0, [x28, #8]                            // 22452 a
	ldr x1, [x0]                                 // 22456 a
	// uint64_t a1 = a[1];   [a=x0]
	ldr x2, [x0, #8]                             // 22460 a+8
	// uint64_t a2 = a[2];   [a=x0]
	ldr x3, [x0, #16]                            // 22464 a+16
	// uint64_t a3 = a[3];   [a=x0]
	ldr x4, [x0, #24]                            // 22468 a+24
	// uint64_t a4 = a[4];   [a=x0]
	ldr x5, [x0, #32]                            // 22472 a+32
	// uint64_t a5 = a[5];   [a=x0]
	ldr x6, [x0, #40]                            // 22476 a+40
	// uint64_t a6 = a[6];   [a=x0]
	ldr x7, [x0, #48]                            // 22480 a+48
	// uint64_t a7 = a[7];   [a=x0]
	ldr x8, [x0, #56]                            // 22484 a+56
	// uint64_t a8 = a[8];   [a=x0]
	ldr x9, [x0, #64]                            // 22488 a+64
	// uint64_t a9 = a[9];   [a=x0]
	ldr x10, [x0, #72]                           // 22492 a+72
	// uint64_t a10 = a[10];   [a=x0]
	ldr x11, [x0, #80]                           // 22496 a+80
	// uint64_t a11 = a[11];   [a=x0]
	ldr x12, [x0, #88]                           // 22500 a+88
	// uint64_t a12 = a[12];   [a=x0]
	ldr x13, [x0, #96]                           // 22504 a+96
	// uint64_t a13 = a[13];   [a=x0]
	ldr x14, [x0, #104]                          // 22508 a+104
	// uint64_t a14 = a[14];   [a=x0]
	ldr x15, [x0, #112]                          // 22512 a+112
	// uint64_t a15 = a[15];   [a=x0]
	ldr x16, [x0, #120]                          // 22516 a+120
	// uint64_t a16 = a[16];   [a=x0]
	ldr x17, [x0, #128]                          // 22520 a+128
	// uint64_t a17 = a[17];   [a=x0]
	ldr x19, [x0, #136]                          // 22524 a+136
	// uint64_t a18 = a[18];   [a=x0]
	ldr x20, [x0, #144]                          // 22528 a+144
	// uint64_t a19 = a[19];   [a=x0]
	ldr x21, [x0, #152]                          // 22532 a+152
	// uint64_t a20 = a[20];   [a=x0]
	ldr x22, [x0, #160]                          // 22536 a+160
	// uint64_t a21 = a[21];   [a=x0]
	ldr x23, [x0, #168]                          // 22540 a+168
	// uint64_t a22 = a[22];   [a=x0]
	ldr x24, [x0, #176]                          // 22544 a+176
	// uint64_t a23 = a[23];   [a=x0]
	ldr x25, [x0, #184]                          // 22548 a+184
	// uint64_t a24 = a[24];   [a=x0]
	ldr x26, [x0, #192]                          // 22552 a+192
	// for (uint64_t r = 0; r < 12; r++) {
	str x1, [x28]                                // 22556 a0
	str x3, [x28, #16]                           // 22560 a2
	str x4, [x28, #24]                           // 22564 a3
	str x5, [x28, #32]                           // 22568 a4
	str x6, [x28, #40]                           // 22572 a5
	str x7, [x28, #48]                           // 22576 a6
	str x8, [x28, #56]                           // 22580 a7
	str x9, [x28, #64]                           // 22584 a8
	str x10, [x28, #72]                          // 22588 a9
	str x11, [x28, #80]                          // 22592 a10
	str x12, [x28, #88]                          // 22596 a11
	str x13, [x28, #96]                          // 22600 a12
	str x14, [x28, #104]                         // 22604 a13
	str x16, [x28, #112]                         // 22608 a15
	str x17, [x28, #120]                         // 22612 a16
	str x19, [x28, #128]                         // 22616 a17
	str x20, [x28, #136]                         // 22620 a18
	str x21, [x28, #144]                         // 22624 a19
	str x22, [x28, #152]                         // 22628 a20
	str x23, [x28, #160]                         // 22632 a21
	str x24, [x28, #168]                         // 22636 a22
	str x25, [x28, #176]                         // 22640 a23
	str x26, [x28, #184]                         // 22644 a24
	mov x27, #0                                  // 22648
.L22652:
	//   uint64_t c0 = a0 ^ a5 ^ a10 ^ a15 ^ a20;
	ldr x0, [x28]                                // 22652 a0
	ldr x1, [x28, #40]                           // 22656 a5
	eor x3, x0, x1                               // 22660
	ldr x4, [x28, #80]                           // 22664 a10
	eor x3, x3, x4                               // 22668
	ldr x5, [x28, #112]                          // 22672 a15
	eor x3, x3, x5                               // 22676
	ldr x6, [x28, #152]                          // 22680 a20
	eor x3, x3, x6                               // 22684
	//   uint64_t c1 = a1 ^ a6 ^ a11 ^ a16 ^ a21;   [a1=x2]
	ldr x7, [x28, #48]                           // 22688 a6
	eor x8, x2, x7                               // 22692
	ldr x9, [x28, #88]                           // 22696 a11
	eor x8, x8, x9                               // 22700
	ldr x10, [x28, #120]                         // 22704 a16
	eor x8, x8, x10                              // 22708
	ldr x11, [x28, #160]                         // 22712 a21
	eor x8, x8, x11                              // 22716
	//   uint64_t c2 = a2 ^ a7 ^ a12 ^ a17 ^ a22;
	ldr x12, [x28, #16]                          // 22720 a2
	ldr x13, [x28, #56]                          // 22724 a7
	eor x14, x12, x13                            // 22728
	ldr x16, [x28, #96]                          // 22732 a12
	eor x14, x14, x16                            // 22736
	ldr x17, [x28, #128]                         // 22740 a17
	eor x14, x14, x17                            // 22744
	ldr x19, [x28, #168]                         // 22748 a22
	eor x14, x14, x19                            // 22752
	//   uint64_t c3 = a3 ^ a8 ^ a13 ^ a18 ^ a23;
	ldr x20, [x28, #24]                          // 22756 a3
	ldr x21, [x28, #64]                          // 22760 a8
	eor x22, x20, x21                            // 22764
	ldr x23, [x28, #104]                         // 22768 a13
	eor x22, x22, x23                            // 22772
	ldr x24, [x28, #136]                         // 22776 a18
	eor x22, x22, x24                            // 22780
	ldr x25, [x28, #176]                         // 22784 a23
	eor x22, x22, x25                            // 22788
	//   uint64_t c4 = a4 ^ a9 ^ a14 ^ a19 ^ a24;   [a14=x15]
	ldr x26, [x28, #32]                          // 22792 a4
	ldr x11, [x28, #72]                          // 22796 a9
	eor x5, x26, x11                             // 22800
	eor x5, x5, x15                              // 22804
	ldr x21, [x28, #144]                         // 22808 a19
	eor x5, x5, x21                              // 22812
	ldr x12, [x28, #184]                         // 22816 a24
	eor x5, x5, x12                              // 22820
	//   uint64_t d0 = c4 ^ rotl64(c1, 1);   [c1=x8 c4=x5]
	str x15, [x28, #192]                         // 22824 a14
	ror x15, x8, #63                             // 22828
	eor x15, x5, x15                             // 22832
	//   uint64_t d1 = c0 ^ rotl64(c2, 1);   [c2=x14 c0=x3]
	ror x25, x14, #63                            // 22836
	eor x25, x3, x25                             // 22840
	//   uint64_t d2 = c1 ^ rotl64(c3, 1);   [c3=x22 c1=x8]
	ror x17, x22, #63                            // 22844
	eor x8, x8, x17                              // 22848
	//   uint64_t d3 = c2 ^ rotl64(c4, 1);   [c4=x5 c2=x14]
	ror x5, x5, #63                              // 22852
	eor x5, x14, x5                              // 22856
	//   uint64_t d4 = c3 ^ rotl64(c0, 1);   [c0=x3 c3=x22]
	ror x3, x3, #63                              // 22860
	eor x3, x22, x3                              // 22864
	//   uint64_t b0 = rotl64(a0 ^ d0, 0);   [a0=x0 d0=x15]
	eor x0, x0, x15                              // 22868
	//   uint64_t b1 = rotl64(a6 ^ d1, 44);   [a6=x7 d1=x25]
	eor x7, x7, x25                              // 22872
	ror x7, x7, #20                              // 22876
	//   uint64_t b2 = rotl64(a12 ^ d2, 43);   [a12=x16 d2=x8]
	eor x14, x16, x8                             // 22880
	ror x14, x14, #21                            // 22884
	//   uint64_t b3 = rotl64(a18 ^ d3, 21);   [a18=x24 d3=x5]
	eor x16, x24, x5                             // 22888
	ror x16, x16, #43                            // 22892
	//   uint64_t b4 = rotl64(a24 ^ d4, 14);   [a24=x12 d4=x3]
	eor x12, x12, x3                             // 22896
	ror x12, x12, #50                            // 22900
	//   uint64_t e0 = b0 ^ (~b1 & b2) ^ p_keccak_rc[2 * r];   [b1=x7 b2=x14 b0=x0 r=x27]
	mvn x17, x7                                  // 22904
	and x17, x17, x14                            // 22908
	eor x17, x0, x17                             // 22912
	mov x22, #2                                  // 22916
	mul x24, x22, x27                            // 22920
	adr x22, m_keccak_rc                         // 22924
	ldr x24, [x22, x24, lsl #3]                  // 22928 keccak_rc
	eor x17, x17, x24                            // 22932
	//   uint64_t e1 = b1 ^ (~b2 & b3);   [b2=x14 b3=x16 b1=x7]
	mvn x24, x14                                 // 22936
	and x24, x24, x16                            // 22940
	eor x24, x7, x24                             // 22944
	//   uint64_t e2 = b2 ^ (~b3 & b4);   [b3=x16 b4=x12 b2=x14]
	mvn x22, x16                                 // 22948
	and x22, x22, x12                            // 22952
	eor x14, x14, x22                            // 22956
	//   uint64_t e3 = b3 ^ (~b4 & b0);   [b4=x12 b0=x0 b3=x16]
	mvn x22, x12                                 // 22960
	and x22, x22, x0                             // 22964
	eor x16, x16, x22                            // 22968
	//   uint64_t e4 = b4 ^ (~b0 & b1);   [b0=x0 b1=x7 b4=x12]
	mvn x0, x0                                   // 22972
	and x0, x0, x7                               // 22976
	eor x0, x12, x0                              // 22980
	//   uint64_t b5 = rotl64(a3 ^ d3, 28);   [a3=x20 d3=x5]
	eor x7, x20, x5                              // 22984
	ror x7, x7, #36                              // 22988
	//   uint64_t b6 = rotl64(a9 ^ d4, 20);   [a9=x11 d4=x3]
	eor x11, x11, x3                             // 22992
	ror x11, x11, #44                            // 22996
	//   uint64_t b7 = rotl64(a10 ^ d0, 3);   [a10=x4 d0=x15]
	eor x4, x4, x15                              // 23000
	ror x4, x4, #61                              // 23004
	//   uint64_t b8 = rotl64(a16 ^ d1, 45);   [a16=x10 d1=x25]
	eor x10, x10, x25                            // 23008
	ror x10, x10, #19                            // 23012
	//   uint64_t b9 = rotl64(a22 ^ d2, 61);   [a22=x19 d2=x8]
	eor x12, x19, x8                             // 23016
	ror x12, x12, #3                             // 23020
	//   uint64_t e5 = b5 ^ (~b6 & b7);   [b6=x11 b7=x4 b5=x7]
	mvn x19, x11                                 // 23024
	and x19, x19, x4                             // 23028
	eor x19, x7, x19                             // 23032
	//   uint64_t e6 = b6 ^ (~b7 & b8);   [b7=x4 b8=x10 b6=x11]
	mvn x20, x4                                  // 23036
	and x20, x20, x10                            // 23040
	eor x20, x11, x20                            // 23044
	//   uint64_t e7 = b7 ^ (~b8 & b9);   [b8=x10 b9=x12 b7=x4]
	mvn x22, x10                                 // 23048
	and x22, x22, x12                            // 23052
	eor x4, x4, x22                              // 23056
	//   uint64_t e8 = b8 ^ (~b9 & b5);   [b9=x12 b5=x7 b8=x10]
	mvn x22, x12                                 // 23060
	and x22, x22, x7                             // 23064
	eor x10, x10, x22                            // 23068
	//   uint64_t e9 = b9 ^ (~b5 & b6);   [b5=x7 b6=x11 b9=x12]
	mvn x7, x7                                   // 23072
	and x7, x7, x11                              // 23076
	eor x7, x12, x7                              // 23080
	//   uint64_t b10 = rotl64(a1 ^ d1, 1);   [a1=x2 d1=x25]
	eor x11, x2, x25                             // 23084
	ror x11, x11, #63                            // 23088
	//   uint64_t b11 = rotl64(a7 ^ d2, 6);   [a7=x13 d2=x8]
	eor x12, x13, x8                             // 23092
	ror x12, x12, #58                            // 23096
	//   uint64_t b12 = rotl64(a13 ^ d3, 25);   [a13=x23 d3=x5]
	eor x13, x23, x5                             // 23100
	ror x13, x13, #39                            // 23104
	//   uint64_t b13 = rotl64(a19 ^ d4, 8);   [a19=x21 d4=x3]
	eor x21, x21, x3                             // 23108
	ror x21, x21, #56                            // 23112
	//   uint64_t b14 = rotl64(a20 ^ d0, 18);   [a20=x6 d0=x15]
	eor x6, x6, x15                              // 23116
	ror x6, x6, #46                              // 23120
	//   uint64_t e10 = b10 ^ (~b11 & b12);   [b11=x12 b12=x13 b10=x11]
	mvn x22, x12                                 // 23124
	and x22, x22, x13                            // 23128
	eor x22, x11, x22                            // 23132
	//   uint64_t e11 = b11 ^ (~b12 & b13);   [b12=x13 b13=x21 b11=x12]
	mvn x23, x13                                 // 23136
	and x23, x23, x21                            // 23140
	eor x23, x12, x23                            // 23144
	//   uint64_t e12 = b12 ^ (~b13 & b14);   [b13=x21 b14=x6 b12=x13]
	mvn x2, x21                                  // 23148
	and x2, x2, x6                               // 23152
	eor x13, x13, x2                             // 23156
	//   uint64_t e13 = b13 ^ (~b14 & b10);   [b14=x6 b10=x11 b13=x21]
	mvn x2, x6                                   // 23160
	and x2, x2, x11                              // 23164
	eor x21, x21, x2                             // 23168
	//   uint64_t e14 = b14 ^ (~b10 & b11);   [b10=x11 b11=x12 b14=x6]
	mvn x11, x11                                 // 23172
	and x11, x11, x12                            // 23176
	eor x6, x6, x11                              // 23180
	//   uint64_t b15 = rotl64(a4 ^ d4, 27);   [a4=x26 d4=x3]
	eor x11, x26, x3                             // 23184
	ror x11, x11, #37                            // 23188
	//   uint64_t b16 = rotl64(a5 ^ d0, 36);   [a5=x1 d0=x15]
	eor x1, x1, x15                              // 23192
	ror x1, x1, #28                              // 23196
	//   uint64_t b17 = rotl64(a11 ^ d1, 10);   [a11=x9 d1=x25]
	eor x9, x9, x25                              // 23200
	ror x9, x9, #54                              // 23204
	//   uint64_t b18 = rotl64(a17 ^ d2, 15);   [d2=x8]
	ldr x12, [x28, #128]                         // 23208 a17
	eor x12, x12, x8                             // 23212
	ror x12, x12, #49                            // 23216
	//   uint64_t b19 = rotl64(a23 ^ d3, 56);   [d3=x5]
	ldr x26, [x28, #176]                         // 23220 a23
	eor x26, x26, x5                             // 23224
	ror x26, x26, #8                             // 23228
	//   uint64_t e15 = b15 ^ (~b16 & b17);   [b16=x1 b17=x9 b15=x11]
	mvn x2, x1                                   // 23232
	and x2, x2, x9                               // 23236
	eor x2, x11, x2                              // 23240
	//   uint64_t e16 = b16 ^ (~b17 & b18);   [b17=x9 b18=x12 b16=x1]
	str x27, [x28, #200]                         // 23244 r
	mvn x27, x9                                  // 23248
	and x27, x27, x12                            // 23252
	eor x27, x1, x27                             // 23256
	//   uint64_t e17 = b17 ^ (~b18 & b19);   [b18=x12 b19=x26 b17=x9]
	str x6, [x28, #208]                          // 23260 e14
	mvn x6, x12                                  // 23264
	and x6, x6, x26                              // 23268
	eor x6, x9, x6                               // 23272
	//   uint64_t e18 = b18 ^ (~b19 & b15);   [b19=x26 b15=x11 b18=x12]
	mvn x9, x26                                  // 23276
	and x9, x9, x11                              // 23280
	eor x9, x12, x9                              // 23284
	//   uint64_t e19 = b19 ^ (~b15 & b16);   [b15=x11 b16=x1 b19=x26]
	mvn x11, x11                                 // 23288
	and x1, x11, x1                              // 23292
	eor x1, x26, x1                              // 23296
	//   uint64_t b20 = rotl64(a2 ^ d2, 62);   [d2=x8]
	ldr x11, [x28, #16]                          // 23300 a2
	eor x8, x11, x8                              // 23304
	ror x8, x8, #2                               // 23308
	//   uint64_t b21 = rotl64(a8 ^ d3, 55);   [d3=x5]
	ldr x11, [x28, #64]                          // 23312 a8
	eor x5, x11, x5                              // 23316
	ror x5, x5, #9                               // 23320
	//   uint64_t b22 = rotl64(a14 ^ d4, 39);   [d4=x3]
	ldr x11, [x28, #192]                         // 23324 a14
	eor x3, x11, x3                              // 23328
	ror x3, x3, #25                              // 23332
	//   uint64_t b23 = rotl64(a15 ^ d0, 41);   [d0=x15]
	ldr x11, [x28, #112]                         // 23336 a15
	eor x11, x11, x15                            // 23340
	ror x11, x11, #23                            // 23344
	//   uint64_t b24 = rotl64(a21 ^ d1, 2);   [d1=x25]
	ldr x12, [x28, #160]                         // 23348 a21
	eor x12, x12, x25                            // 23352
	ror x12, x12, #62                            // 23356
	//   uint64_t e20 = b20 ^ (~b21 & b22);   [b21=x5 b22=x3 b20=x8]
	mvn x25, x5                                  // 23360
	and x25, x25, x3                             // 23364
	eor x25, x8, x25                             // 23368
	//   uint64_t e21 = b21 ^ (~b22 & b23);   [b22=x3 b23=x11 b21=x5]
	mvn x26, x3                                  // 23372
	and x26, x26, x11                            // 23376
	eor x26, x5, x26                             // 23380
	//   uint64_t e22 = b22 ^ (~b23 & b24);   [b23=x11 b24=x12 b22=x3]
	mvn x15, x11                                 // 23384
	and x15, x15, x12                            // 23388
	eor x3, x3, x15                              // 23392
	//   uint64_t e23 = b23 ^ (~b24 & b20);   [b24=x12 b20=x8 b23=x11]
	mvn x15, x12                                 // 23396
	and x15, x15, x8                             // 23400
	eor x11, x11, x15                            // 23404
	//   uint64_t e24 = b24 ^ (~b20 & b21);   [b20=x8 b21=x5 b24=x12]
	mvn x8, x8                                   // 23408
	and x5, x8, x5                               // 23412
	eor x5, x12, x5                              // 23416
	//   uint64_t cx0 = e0 ^ e5 ^ e10 ^ e15 ^ e20;   [e0=x17 e5=x19 e10=x22 e15=x2 e20=x25]
	eor x8, x17, x19                             // 23420
	eor x8, x8, x22                              // 23424
	eor x8, x8, x2                               // 23428
	eor x8, x8, x25                              // 23432
	//   uint64_t cx1 = e1 ^ e6 ^ e11 ^ e16 ^ e21;   [e1=x24 e6=x20 e11=x23 e16=x27 e21=x26]
	eor x12, x24, x20                            // 23436
	eor x12, x12, x23                            // 23440
	eor x12, x12, x27                            // 23444
	eor x12, x12, x26                            // 23448
	//   uint64_t cx2 = e2 ^ e7 ^ e12 ^ e17 ^ e22;   [e2=x14 e7=x4 e12=x13 e17=x6 e22=x3]
	eor x15, x14, x4                             // 23452
	eor x15, x15, x13                            // 23456
	eor x15, x15, x6                             // 23460
	eor x15, x15, x3                             // 23464
	//   uint64_t cx3 = e3 ^ e8 ^ e13 ^ e18 ^ e23;   [e3=x16 e8=x10 e13=x21 e18=x9 e23=x11]
	str x26, [x28, #192]                         // 23468 e21
	eor x26, x16, x10                            // 23472
	eor x26, x26, x21                            // 23476
	eor x26, x26, x9                             // 23480
	eor x26, x26, x11                            // 23484
	//   uint64_t cx4 = e4 ^ e9 ^ e14 ^ e19 ^ e24;   [e4=x0 e9=x7 e19=x1 e24=x5]
	str x2, [x28, #216]                          // 23488 e15
	eor x2, x0, x7                               // 23492
	str x10, [x28, #224]                         // 23496 e8
	ldr x10, [x28, #208]                         // 23500 e14
	eor x2, x2, x10                              // 23504
	eor x2, x2, x1                               // 23508
	eor x2, x2, x5                               // 23512
	//   uint64_t dx0 = cx4 ^ rotl64(cx1, 1);   [cx1=x12 cx4=x2]
	ror x10, x12, #63                            // 23516
	eor x10, x2, x10                             // 23520
	//   uint64_t dx1 = cx0 ^ rotl64(cx2, 1);   [cx2=x15 cx0=x8]
	str x14, [x28, #232]                         // 23524 e2
	ror x14, x15, #63                            // 23528
	eor x14, x8, x14                             // 23532
	//   uint64_t dx2 = cx1 ^ rotl64(cx3, 1);   [cx3=x26 cx1=x12]
	str x11, [x28, #240]                         // 23536 e23
	ror x11, x26, #63                            // 23540
	eor x11, x12, x11                            // 23544
	//   uint64_t dx3 = cx2 ^ rotl64(cx4, 1);   [cx4=x2 cx2=x15]
	ror x12, x2, #63                             // 23548
	eor x12, x15, x12                            // 23552
	//   uint64_t dx4 = cx3 ^ rotl64(cx0, 1);   [cx0=x8 cx3=x26]
	ror x8, x8, #63                              // 23556
	eor x8, x26, x8                              // 23560
	//   uint64_t bx0 = rotl64(e0 ^ dx0, 0);   [e0=x17 dx0=x10]
	eor x17, x17, x10                            // 23564
	//   uint64_t bx1 = rotl64(e6 ^ dx1, 44);   [e6=x20 dx1=x14]
	eor x20, x20, x14                            // 23568
	ror x20, x20, #20                            // 23572
	//   uint64_t bx2 = rotl64(e12 ^ dx2, 43);   [e12=x13 dx2=x11]
	eor x13, x13, x11                            // 23576
	ror x13, x13, #21                            // 23580
	//   uint64_t bx3 = rotl64(e18 ^ dx3, 21);   [e18=x9 dx3=x12]
	eor x9, x9, x12                              // 23584
	ror x9, x9, #43                              // 23588
	//   uint64_t bx4 = rotl64(e24 ^ dx4, 14);   [e24=x5 dx4=x8]
	eor x5, x5, x8                               // 23592
	ror x5, x5, #50                              // 23596
	//   a0 = bx0 ^ (~bx1 & bx2) ^ p_keccak_rc[2 * r + 1];   [bx1=x20 bx2=x13 bx0=x17]
	mvn x26, x20                                 // 23600
	and x26, x26, x13                            // 23604
	eor x26, x17, x26                            // 23608
	mov x2, #2                                   // 23612
	ldr x15, [x28, #200]                         // 23616 r
	mul x2, x2, x15                              // 23620
	adr x15, m_keccak_rc+8                       // 23624
	ldr x2, [x15, x2, lsl #3]                    // 23628 keccak_rc+8
	eor x26, x26, x2                             // 23632
	//   a1 = bx1 ^ (~bx2 & bx3);   [bx2=x13 bx3=x9 bx1=x20]
	mvn x2, x13                                  // 23636
	and x2, x2, x9                               // 23640
	eor x2, x20, x2                              // 23644
	//   a2 = bx2 ^ (~bx3 & bx4);   [bx3=x9 bx4=x5 bx2=x13]
	mvn x15, x9                                  // 23648
	and x15, x15, x5                             // 23652
	eor x13, x13, x15                            // 23656
	//   a3 = bx3 ^ (~bx4 & bx0);   [bx4=x5 bx0=x17 bx3=x9]
	mvn x15, x5                                  // 23660
	and x15, x15, x17                            // 23664
	eor x9, x9, x15                              // 23668
	//   a4 = bx4 ^ (~bx0 & bx1);   [bx0=x17 bx1=x20 bx4=x5]
	mvn x17, x17                                 // 23672
	and x17, x17, x20                            // 23676
	eor x5, x5, x17                              // 23680
	//   uint64_t bx5 = rotl64(e3 ^ dx3, 28);   [e3=x16 dx3=x12]
	eor x16, x16, x12                            // 23684
	ror x16, x16, #36                            // 23688
	//   uint64_t bx6 = rotl64(e9 ^ dx4, 20);   [e9=x7 dx4=x8]
	eor x7, x7, x8                               // 23692
	ror x7, x7, #44                              // 23696
	//   uint64_t bx7 = rotl64(e10 ^ dx0, 3);   [e10=x22 dx0=x10]
	eor x17, x22, x10                            // 23700
	ror x17, x17, #61                            // 23704
	//   uint64_t bx8 = rotl64(e16 ^ dx1, 45);   [e16=x27 dx1=x14]
	eor x20, x27, x14                            // 23708
	ror x20, x20, #19                            // 23712
	//   uint64_t bx9 = rotl64(e22 ^ dx2, 61);   [e22=x3 dx2=x11]
	eor x3, x3, x11                              // 23716
	ror x3, x3, #3                               // 23720
	//   a5 = bx5 ^ (~bx6 & bx7);   [bx6=x7 bx7=x17 bx5=x16]
	mvn x22, x7                                  // 23724
	and x22, x22, x17                            // 23728
	eor x22, x16, x22                            // 23732
	//   a6 = bx6 ^ (~bx7 & bx8);   [bx7=x17 bx8=x20 bx6=x7]
	mvn x15, x17                                 // 23736
	and x15, x15, x20                            // 23740
	eor x15, x7, x15                             // 23744
	//   a7 = bx7 ^ (~bx8 & bx9);   [bx8=x20 bx9=x3 bx7=x17]
	mvn x27, x20                                 // 23748
	and x27, x27, x3                             // 23752
	eor x17, x17, x27                            // 23756
	//   a8 = bx8 ^ (~bx9 & bx5);   [bx9=x3 bx5=x16 bx8=x20]
	mvn x27, x3                                  // 23760
	and x27, x27, x16                            // 23764
	eor x20, x20, x27                            // 23768
	//   a9 = bx9 ^ (~bx5 & bx6);   [bx5=x16 bx6=x7 bx9=x3]
	mvn x16, x16                                 // 23772
	and x7, x16, x7                              // 23776
	eor x3, x3, x7                               // 23780
	//   uint64_t bx10 = rotl64(e1 ^ dx1, 1);   [e1=x24 dx1=x14]
	eor x7, x24, x14                             // 23784
	ror x7, x7, #63                              // 23788
	//   uint64_t bx11 = rotl64(e7 ^ dx2, 6);   [e7=x4 dx2=x11]
	eor x4, x4, x11                              // 23792
	ror x4, x4, #58                              // 23796
	//   uint64_t bx12 = rotl64(e13 ^ dx3, 25);   [e13=x21 dx3=x12]
	eor x16, x21, x12                            // 23800
	ror x16, x16, #39                            // 23804
	//   uint64_t bx13 = rotl64(e19 ^ dx4, 8);   [e19=x1 dx4=x8]
	eor x1, x1, x8                               // 23808
	ror x1, x1, #56                              // 23812
	//   uint64_t bx14 = rotl64(e20 ^ dx0, 18);   [e20=x25 dx0=x10]
	eor x21, x25, x10                            // 23816
	ror x21, x21, #46                            // 23820
	//   a10 = bx10 ^ (~bx11 & bx12);   [bx11=x4 bx12=x16 bx10=x7]
	mvn x24, x4                                  // 23824
	and x24, x24, x16                            // 23828
	eor x24, x7, x24                             // 23832
	//   a11 = bx11 ^ (~bx12 & bx13);   [bx12=x16 bx13=x1 bx11=x4]
	mvn x25, x16                                 // 23836
	and x25, x25, x1                             // 23840
	eor x25, x4, x25                             // 23844
	//   a12 = bx12 ^ (~bx13 & bx14);   [bx13=x1 bx14=x21 bx12=x16]
	mvn x27, x1                                  // 23848
	and x27, x27, x21                            // 23852
	eor x16, x16, x27                            // 23856
	//   a13 = bx13 ^ (~bx14 & bx10);   [bx14=x21 bx10=x7 bx13=x1]
	mvn x27, x21                                 // 23860
	and x27, x27, x7                             // 23864
	eor x1, x1, x27                              // 23868
	//   a14 = bx14 ^ (~bx10 & bx11);   [bx10=x7 bx11=x4 bx14=x21]
	mvn x7, x7                                   // 23872
	and x4, x7, x4                               // 23876
	eor x4, x21, x4                              // 23880
	//   uint64_t bx15 = rotl64(e4 ^ dx4, 27);   [e4=x0 dx4=x8]
	eor x0, x0, x8                               // 23884
	ror x0, x0, #37                              // 23888
	//   uint64_t bx16 = rotl64(e5 ^ dx0, 36);   [e5=x19 dx0=x10]
	eor x7, x19, x10                             // 23892
	ror x7, x7, #28                              // 23896
	//   uint64_t bx17 = rotl64(e11 ^ dx1, 10);   [e11=x23 dx1=x14]
	eor x19, x23, x14                            // 23900
	ror x19, x19, #54                            // 23904
	//   uint64_t bx18 = rotl64(e17 ^ dx2, 15);   [e17=x6 dx2=x11]
	eor x6, x6, x11                              // 23908
	ror x6, x6, #49                              // 23912
	//   uint64_t bx19 = rotl64(e23 ^ dx3, 56);   [dx3=x12]
	ldr x21, [x28, #240]                         // 23916 e23
	eor x21, x21, x12                            // 23920
	ror x21, x21, #8                             // 23924
	//   a15 = bx15 ^ (~bx16 & bx17);   [bx16=x7 bx17=x19 bx15=x0]
	mvn x23, x7                                  // 23928
	and x23, x23, x19                            // 23932
	eor x23, x0, x23                             // 23936
	//   a16 = bx16 ^ (~bx17 & bx18);   [bx17=x19 bx18=x6 bx16=x7]
	mvn x27, x19                                 // 23940
	and x27, x27, x6                             // 23944
	eor x27, x7, x27                             // 23948
	//   a17 = bx17 ^ (~bx18 & bx19);   [bx18=x6 bx19=x21 bx17=x19]
	str x4, [x28, #240]                          // 23952 a14
	mvn x4, x6                                   // 23956
	and x4, x4, x21                              // 23960
	eor x4, x19, x4                              // 23964
	//   a18 = bx18 ^ (~bx19 & bx15);   [bx19=x21 bx15=x0 bx18=x6]
	mvn x19, x21                                 // 23968
	and x19, x19, x0                             // 23972
	eor x6, x6, x19                              // 23976
	//   a19 = bx19 ^ (~bx15 & bx16);   [bx15=x0 bx16=x7 bx19=x21]
	mvn x0, x0                                   // 23980
	and x0, x0, x7                               // 23984
	eor x0, x21, x0                              // 23988
	//   uint64_t bx20 = rotl64(e2 ^ dx2, 62);   [dx2=x11]
	ldr x7, [x28, #232]                          // 23992 e2
	eor x7, x7, x11                              // 23996
	ror x7, x7, #2                               // 24000
	//   uint64_t bx21 = rotl64(e8 ^ dx3, 55);   [dx3=x12]
	ldr x11, [x28, #224]                         // 24004 e8
	eor x11, x11, x12                            // 24008
	ror x11, x11, #9                             // 24012
	//   uint64_t bx22 = rotl64(e14 ^ dx4, 39);   [dx4=x8]
	ldr x12, [x28, #208]                         // 24016 e14
	eor x8, x12, x8                              // 24020
	ror x8, x8, #25                              // 24024
	//   uint64_t bx23 = rotl64(e15 ^ dx0, 41);   [dx0=x10]
	ldr x12, [x28, #216]                         // 24028 e15
	eor x10, x12, x10                            // 24032
	ror x10, x10, #23                            // 24036
	//   uint64_t bx24 = rotl64(e21 ^ dx1, 2);   [dx1=x14]
	ldr x12, [x28, #192]                         // 24040 e21
	eor x12, x12, x14                            // 24044
	ror x12, x12, #62                            // 24048
	//   a20 = bx20 ^ (~bx21 & bx22);   [bx21=x11 bx22=x8 bx20=x7]
	mvn x14, x11                                 // 24052
	and x14, x14, x8                             // 24056
	eor x14, x7, x14                             // 24060
	//   a21 = bx21 ^ (~bx22 & bx23);   [bx22=x8 bx23=x10 bx21=x11]
	mvn x19, x8                                  // 24064
	and x19, x19, x10                            // 24068
	eor x19, x11, x19                            // 24072
	//   a22 = bx22 ^ (~bx23 & bx24);   [bx23=x10 bx24=x12 bx22=x8]
	mvn x21, x10                                 // 24076
	and x21, x21, x12                            // 24080
	eor x8, x8, x21                              // 24084
	//   a23 = bx23 ^ (~bx24 & bx20);   [bx24=x12 bx20=x7 bx23=x10]
	mvn x21, x12                                 // 24088
	and x21, x21, x7                             // 24092
	eor x10, x10, x21                            // 24096
	//   a24 = bx24 ^ (~bx20 & bx21);   [bx20=x7 bx21=x11 bx24=x12]
	mvn x7, x7                                   // 24100
	and x7, x7, x11                              // 24104
	eor x7, x12, x7                              // 24108
	// }
	ldr x11, [x28, #200]                         // 24112 r
	add x11, x11, #1                             // 24116
	str x26, [x28]                               // 24120 a0
	str x13, [x28, #16]                          // 24124 a2
	str x9, [x28, #24]                           // 24128 a3
	str x5, [x28, #32]                           // 24132 a4
	str x22, [x28, #40]                          // 24136 a5
	str x15, [x28, #48]                          // 24140 a6
	str x17, [x28, #56]                          // 24144 a7
	str x20, [x28, #64]                          // 24148 a8
	str x3, [x28, #72]                           // 24152 a9
	str x24, [x28, #80]                          // 24156 a10
	str x25, [x28, #88]                          // 24160 a11
	str x16, [x28, #96]                          // 24164 a12
	str x1, [x28, #104]                          // 24168 a13
	str x23, [x28, #112]                         // 24172 a15
	str x27, [x28, #120]                         // 24176 a16
	str x4, [x28, #128]                          // 24180 a17
	str x6, [x28, #136]                          // 24184 a18
	str x0, [x28, #144]                          // 24188 a19
	str x14, [x28, #152]                         // 24192 a20
	str x19, [x28, #160]                         // 24196 a21
	str x8, [x28, #168]                          // 24200 a22
	str x10, [x28, #176]                         // 24204 a23
	str x7, [x28, #184]                          // 24208 a24
	ldr x15, [x28, #240]                         // 24212 a14
	mov x27, x11                                 // 24216
	cmp x11, #12                                 // 24220
	b.lo .L22652                                 // 24224
	// a[0] = a0;   [a0=x26]
	ldr x11, [x28, #8]                           // 24228 a
	str x26, [x11]                               // 24232 a
	// a[1] = a1;   [a=x11 a1=x2]
	str x2, [x11, #8]                            // 24236 a+8
	// a[2] = a2;   [a=x11 a2=x13]
	str x13, [x11, #16]                          // 24240 a+16
	// a[3] = a3;   [a=x11 a3=x9]
	str x9, [x11, #24]                           // 24244 a+24
	// a[4] = a4;   [a=x11 a4=x5]
	str x5, [x11, #32]                           // 24248 a+32
	// a[5] = a5;   [a=x11 a5=x22]
	str x22, [x11, #40]                          // 24252 a+40
	// a[6] = a6;   [a=x11]
	ldr x2, [x28, #48]                           // 24256 a6
	str x2, [x11, #48]                           // 24260 a+48
	// a[7] = a7;   [a=x11 a7=x17]
	str x17, [x11, #56]                          // 24264 a+56
	// a[8] = a8;   [a=x11 a8=x20]
	str x20, [x11, #64]                          // 24268 a+64
	// a[9] = a9;   [a=x11 a9=x3]
	str x3, [x11, #72]                           // 24272 a+72
	// a[10] = a10;   [a=x11 a10=x24]
	str x24, [x11, #80]                          // 24276 a+80
	// a[11] = a11;   [a=x11 a11=x25]
	str x25, [x11, #88]                          // 24280 a+88
	// a[12] = a12;   [a=x11 a12=x16]
	str x16, [x11, #96]                          // 24284 a+96
	// a[13] = a13;   [a=x11 a13=x1]
	str x1, [x11, #104]                          // 24288 a+104
	// a[14] = a14;   [a=x11 a14=x15]
	str x15, [x11, #112]                         // 24292 a+112
	// a[15] = a15;   [a=x11 a15=x23]
	str x23, [x11, #120]                         // 24296 a+120
	// a[16] = a16;   [a=x11]
	ldr x1, [x28, #120]                          // 24300 a16
	str x1, [x11, #128]                          // 24304 a+128
	// a[17] = a17;   [a=x11 a17=x4]
	str x4, [x11, #136]                          // 24308 a+136
	// a[18] = a18;   [a=x11 a18=x6]
	str x6, [x11, #144]                          // 24312 a+144
	// a[19] = a19;   [a=x11 a19=x0]
	str x0, [x11, #152]                          // 24316 a+152
	// a[20] = a20;   [a=x11 a20=x14]
	str x14, [x11, #160]                         // 24320 a+160
	// a[21] = a21;   [a=x11 a21=x19]
	str x19, [x11, #168]                         // 24324 a+168
	// a[22] = a22;   [a=x11 a22=x8]
	str x8, [x11, #176]                          // 24328 a+176
	// a[23] = a23;   [a=x11 a23=x10]
	str x10, [x11, #184]                         // 24332 a+184
	// a[24] = a24;   [a=x11 a24=x7]
	str x7, [x11, #192]                          // 24336 a+192
	mov x0, #0                                   // 24340
	ldr x30, [sp], #16                           // 24344
	ret                                          // 24348
	.fill 16, 1, 0

	.globl mldsa_keygen
mldsa_keygen:
	bti c                                        // 24368
	str x28, [sp, #-16]!                         // 24372
	str x19, [sp, #-16]!                         // 24376
	str x20, [sp, #-16]!                         // 24380
	str x21, [sp, #-16]!                         // 24384
	str x22, [sp, #-16]!                         // 24388
	str x23, [sp, #-16]!                         // 24392
	str x24, [sp, #-16]!                         // 24396
	str x25, [sp, #-16]!                         // 24400
	str x26, [sp, #-16]!                         // 24404
	str x27, [sp, #-16]!                         // 24408
	str x30, [sp, #-16]!                         // 24412
	str x1, [sp, #-16]!                          // 24416
	mov x28, x1                                  // 24420
	str x0, [x28]                                // 24424
	str x2, [x28, #8]                            // 24428
	str x3, [x28, #16]                           // 24432
	str x4, [x28, #24]                           // 24436
	str x5, [x28, #32]                           // 24440
	str x6, [x28, #40]                           // 24444
	str x7, [x28, #48]                           // 24448
	ldr x0, [sp, #192]                           // 24452
	str x0, [x28, #56]                           // 24456
	bl m_keygen                                  // 24460
	ldr x6, [sp], #16                            // 24464
	add x7, x6, #10, lsl #12                     // 24468
	add x7, x7, #1664                            // 24472
	eor v0.16b, v0.16b, v0.16b                   // 24476
	cmp x6, x7                                   // 24480
	b.hs .L24504                                 // 24484
.L24488:
	str q0, [x6]                                 // 24488
	add x6, x6, #16                              // 24492
	cmp x6, x7                                   // 24496
	b.lo .L24488                                 // 24500
.L24504:
	ldr x30, [sp], #16                           // 24504
	ldr x27, [sp], #16                           // 24508
	ldr x26, [sp], #16                           // 24512
	ldr x25, [sp], #16                           // 24516
	ldr x24, [sp], #16                           // 24520
	ldr x23, [sp], #16                           // 24524
	ldr x22, [sp], #16                           // 24528
	ldr x21, [sp], #16                           // 24532
	ldr x20, [sp], #16                           // 24536
	ldr x19, [sp], #16                           // 24540
	ldr x28, [sp], #16                           // 24544
	mov x0, #0                                   // 24548
	mov x1, #0                                   // 24552
	mov x2, #0                                   // 24556
	mov x3, #0                                   // 24560
	mov x4, #0                                   // 24564
	mov x5, #0                                   // 24568
	mov x6, #0                                   // 24572
	mov x7, #0                                   // 24576
	mov x8, #0                                   // 24580
	mov x9, #0                                   // 24584
	mov x10, #0                                  // 24588
	mov x11, #0                                  // 24592
	mov x12, #0                                  // 24596
	mov x13, #0                                  // 24600
	mov x14, #0                                  // 24604
	mov x15, #0                                  // 24608
	mov x16, #0                                  // 24612
	mov x17, #0                                  // 24616
	eor v0.16b, v0.16b, v0.16b                   // 24620
	eor v1.16b, v1.16b, v1.16b                   // 24624
	eor v2.16b, v2.16b, v2.16b                   // 24628
	eor v3.16b, v3.16b, v3.16b                   // 24632
	eor v4.16b, v4.16b, v4.16b                   // 24636
	eor v5.16b, v5.16b, v5.16b                   // 24640
	eor v6.16b, v6.16b, v6.16b                   // 24644
	eor v7.16b, v7.16b, v7.16b                   // 24648
	eor v16.16b, v16.16b, v16.16b                // 24652
	eor v17.16b, v17.16b, v17.16b                // 24656
	eor v18.16b, v18.16b, v18.16b                // 24660
	eor v19.16b, v19.16b, v19.16b                // 24664
	eor v20.16b, v20.16b, v20.16b                // 24668
	eor v21.16b, v21.16b, v21.16b                // 24672
	eor v22.16b, v22.16b, v22.16b                // 24676
	eor v23.16b, v23.16b, v23.16b                // 24680
	eor v24.16b, v24.16b, v24.16b                // 24684
	eor v25.16b, v25.16b, v25.16b                // 24688
	eor v26.16b, v26.16b, v26.16b                // 24692
	eor v27.16b, v27.16b, v27.16b                // 24696
	eor v28.16b, v28.16b, v28.16b                // 24700
	eor v29.16b, v29.16b, v29.16b                // 24704
	eor v30.16b, v30.16b, v30.16b                // 24708
	eor v31.16b, v31.16b, v31.16b                // 24712
	mov w7, #1060                                // 24716
.L24720:
	str q0, [sp, #-16]!                          // 24720
	sub x7, x7, #1                               // 24724
	cmp x7, #0                                   // 24728
	b.ne .L24720                                 // 24732
	add sp, sp, #4, lsl #12                      // 24736
	add sp, sp, #576                             // 24740
	cmp x0, #0                                   // 24744
	ret                                          // 24748
	.fill 16, 1, 0

	.globl mldsa_sign
mldsa_sign:
	bti c                                        // 24768
	str x28, [sp, #-16]!                         // 24772
	str x19, [sp, #-16]!                         // 24776
	str x20, [sp, #-16]!                         // 24780
	str x21, [sp, #-16]!                         // 24784
	str x22, [sp, #-16]!                         // 24788
	str x23, [sp, #-16]!                         // 24792
	str x24, [sp, #-16]!                         // 24796
	str x25, [sp, #-16]!                         // 24800
	str x26, [sp, #-16]!                         // 24804
	str x27, [sp, #-16]!                         // 24808
	str x30, [sp, #-16]!                         // 24812
	str x1, [sp, #-16]!                          // 24816
	mov x28, x1                                  // 24820
	str x0, [x28]                                // 24824
	str x2, [x28, #8]                            // 24828
	str x3, [x28, #16]                           // 24832
	str x4, [x28, #24]                           // 24836
	str x5, [x28, #32]                           // 24840
	str x6, [x28, #40]                           // 24844
	str x7, [x28, #48]                           // 24848
	ldr x0, [sp, #192]                           // 24852
	str x0, [x28, #56]                           // 24856
	bl m_sign                                    // 24860
	ldr x6, [sp], #16                            // 24864
	add x7, x6, #12, lsl #12                     // 24868
	add x7, x7, #1968                            // 24872
	eor v0.16b, v0.16b, v0.16b                   // 24876
	cmp x6, x7                                   // 24880
	b.hs .L24904                                 // 24884
.L24888:
	str q0, [x6]                                 // 24888
	add x6, x6, #16                              // 24892
	cmp x6, x7                                   // 24896
	b.lo .L24888                                 // 24900
.L24904:
	ldr x30, [sp], #16                           // 24904
	ldr x27, [sp], #16                           // 24908
	ldr x26, [sp], #16                           // 24912
	ldr x25, [sp], #16                           // 24916
	ldr x24, [sp], #16                           // 24920
	ldr x23, [sp], #16                           // 24924
	ldr x22, [sp], #16                           // 24928
	ldr x21, [sp], #16                           // 24932
	ldr x20, [sp], #16                           // 24936
	ldr x19, [sp], #16                           // 24940
	ldr x28, [sp], #16                           // 24944
	mov x0, #0                                   // 24948
	mov x1, #0                                   // 24952
	mov x2, #0                                   // 24956
	mov x3, #0                                   // 24960
	mov x4, #0                                   // 24964
	mov x5, #0                                   // 24968
	mov x6, #0                                   // 24972
	mov x7, #0                                   // 24976
	mov x8, #0                                   // 24980
	mov x9, #0                                   // 24984
	mov x10, #0                                  // 24988
	mov x11, #0                                  // 24992
	mov x12, #0                                  // 24996
	mov x13, #0                                  // 25000
	mov x14, #0                                  // 25004
	mov x15, #0                                  // 25008
	mov x16, #0                                  // 25012
	mov x17, #0                                  // 25016
	eor v0.16b, v0.16b, v0.16b                   // 25020
	eor v1.16b, v1.16b, v1.16b                   // 25024
	eor v2.16b, v2.16b, v2.16b                   // 25028
	eor v3.16b, v3.16b, v3.16b                   // 25032
	eor v4.16b, v4.16b, v4.16b                   // 25036
	eor v5.16b, v5.16b, v5.16b                   // 25040
	eor v6.16b, v6.16b, v6.16b                   // 25044
	eor v7.16b, v7.16b, v7.16b                   // 25048
	eor v16.16b, v16.16b, v16.16b                // 25052
	eor v17.16b, v17.16b, v17.16b                // 25056
	eor v18.16b, v18.16b, v18.16b                // 25060
	eor v19.16b, v19.16b, v19.16b                // 25064
	eor v20.16b, v20.16b, v20.16b                // 25068
	eor v21.16b, v21.16b, v21.16b                // 25072
	eor v22.16b, v22.16b, v22.16b                // 25076
	eor v23.16b, v23.16b, v23.16b                // 25080
	eor v24.16b, v24.16b, v24.16b                // 25084
	eor v25.16b, v25.16b, v25.16b                // 25088
	eor v26.16b, v26.16b, v26.16b                // 25092
	eor v27.16b, v27.16b, v27.16b                // 25096
	eor v28.16b, v28.16b, v28.16b                // 25100
	eor v29.16b, v29.16b, v29.16b                // 25104
	eor v30.16b, v30.16b, v30.16b                // 25108
	eor v31.16b, v31.16b, v31.16b                // 25112
	mov w7, #1060                                // 25116
.L25120:
	str q0, [sp, #-16]!                          // 25120
	sub x7, x7, #1                               // 25124
	cmp x7, #0                                   // 25128
	b.ne .L25120                                 // 25132
	add sp, sp, #4, lsl #12                      // 25136
	add sp, sp, #576                             // 25140
	cmp x0, #0                                   // 25144
	ret                                          // 25148
	.fill 16, 1, 0

	.globl mldsa_sign_mu
mldsa_sign_mu:
	bti c                                        // 25168
	str x28, [sp, #-16]!                         // 25172
	str x19, [sp, #-16]!                         // 25176
	str x20, [sp, #-16]!                         // 25180
	str x21, [sp, #-16]!                         // 25184
	str x22, [sp, #-16]!                         // 25188
	str x23, [sp, #-16]!                         // 25192
	str x24, [sp, #-16]!                         // 25196
	str x25, [sp, #-16]!                         // 25200
	str x26, [sp, #-16]!                         // 25204
	str x27, [sp, #-16]!                         // 25208
	str x30, [sp, #-16]!                         // 25212
	str x1, [sp, #-16]!                          // 25216
	mov x28, x1                                  // 25220
	str x0, [x28]                                // 25224
	str x2, [x28, #8]                            // 25228
	str x3, [x28, #16]                           // 25232
	str x4, [x28, #24]                           // 25236
	str x5, [x28, #32]                           // 25240
	str x6, [x28, #40]                           // 25244
	str x7, [x28, #48]                           // 25248
	ldr x0, [sp, #192]                           // 25252
	str x0, [x28, #56]                           // 25256
	bl m_sign_mu                                 // 25260
	ldr x6, [sp], #16                            // 25264
	add x7, x6, #12, lsl #12                     // 25268
	add x7, x7, #1968                            // 25272
	eor v0.16b, v0.16b, v0.16b                   // 25276
	cmp x6, x7                                   // 25280
	b.hs .L25304                                 // 25284
.L25288:
	str q0, [x6]                                 // 25288
	add x6, x6, #16                              // 25292
	cmp x6, x7                                   // 25296
	b.lo .L25288                                 // 25300
.L25304:
	ldr x30, [sp], #16                           // 25304
	ldr x27, [sp], #16                           // 25308
	ldr x26, [sp], #16                           // 25312
	ldr x25, [sp], #16                           // 25316
	ldr x24, [sp], #16                           // 25320
	ldr x23, [sp], #16                           // 25324
	ldr x22, [sp], #16                           // 25328
	ldr x21, [sp], #16                           // 25332
	ldr x20, [sp], #16                           // 25336
	ldr x19, [sp], #16                           // 25340
	ldr x28, [sp], #16                           // 25344
	mov x0, #0                                   // 25348
	mov x1, #0                                   // 25352
	mov x2, #0                                   // 25356
	mov x3, #0                                   // 25360
	mov x4, #0                                   // 25364
	mov x5, #0                                   // 25368
	mov x6, #0                                   // 25372
	mov x7, #0                                   // 25376
	mov x8, #0                                   // 25380
	mov x9, #0                                   // 25384
	mov x10, #0                                  // 25388
	mov x11, #0                                  // 25392
	mov x12, #0                                  // 25396
	mov x13, #0                                  // 25400
	mov x14, #0                                  // 25404
	mov x15, #0                                  // 25408
	mov x16, #0                                  // 25412
	mov x17, #0                                  // 25416
	eor v0.16b, v0.16b, v0.16b                   // 25420
	eor v1.16b, v1.16b, v1.16b                   // 25424
	eor v2.16b, v2.16b, v2.16b                   // 25428
	eor v3.16b, v3.16b, v3.16b                   // 25432
	eor v4.16b, v4.16b, v4.16b                   // 25436
	eor v5.16b, v5.16b, v5.16b                   // 25440
	eor v6.16b, v6.16b, v6.16b                   // 25444
	eor v7.16b, v7.16b, v7.16b                   // 25448
	eor v16.16b, v16.16b, v16.16b                // 25452
	eor v17.16b, v17.16b, v17.16b                // 25456
	eor v18.16b, v18.16b, v18.16b                // 25460
	eor v19.16b, v19.16b, v19.16b                // 25464
	eor v20.16b, v20.16b, v20.16b                // 25468
	eor v21.16b, v21.16b, v21.16b                // 25472
	eor v22.16b, v22.16b, v22.16b                // 25476
	eor v23.16b, v23.16b, v23.16b                // 25480
	eor v24.16b, v24.16b, v24.16b                // 25484
	eor v25.16b, v25.16b, v25.16b                // 25488
	eor v26.16b, v26.16b, v26.16b                // 25492
	eor v27.16b, v27.16b, v27.16b                // 25496
	eor v28.16b, v28.16b, v28.16b                // 25500
	eor v29.16b, v29.16b, v29.16b                // 25504
	eor v30.16b, v30.16b, v30.16b                // 25508
	eor v31.16b, v31.16b, v31.16b                // 25512
	mov w7, #1060                                // 25516
.L25520:
	str q0, [sp, #-16]!                          // 25520
	sub x7, x7, #1                               // 25524
	cmp x7, #0                                   // 25528
	b.ne .L25520                                 // 25532
	add sp, sp, #4, lsl #12                      // 25536
	add sp, sp, #576                             // 25540
	cmp x0, #0                                   // 25544
	ret                                          // 25548
	.fill 16, 1, 0

	.globl mldsa_quick
mldsa_quick:
	bti c                                        // 25568
	str x28, [sp, #-16]!                         // 25572
	str x19, [sp, #-16]!                         // 25576
	str x20, [sp, #-16]!                         // 25580
	str x21, [sp, #-16]!                         // 25584
	str x22, [sp, #-16]!                         // 25588
	str x23, [sp, #-16]!                         // 25592
	str x24, [sp, #-16]!                         // 25596
	str x25, [sp, #-16]!                         // 25600
	str x26, [sp, #-16]!                         // 25604
	str x27, [sp, #-16]!                         // 25608
	str x30, [sp, #-16]!                         // 25612
	str x1, [sp, #-16]!                          // 25616
	mov x28, x1                                  // 25620
	str x0, [x28]                                // 25624
	str x2, [x28, #8]                            // 25628
	str x3, [x28, #16]                           // 25632
	str x4, [x28, #24]                           // 25636
	str x5, [x28, #32]                           // 25640
	str x6, [x28, #40]                           // 25644
	str x7, [x28, #48]                           // 25648
	ldr x0, [sp, #192]                           // 25652
	str x0, [x28, #56]                           // 25656
	bl m_quick                                   // 25660
	ldr x6, [sp], #16                            // 25664
	add x7, x6, #12, lsl #12                     // 25668
	add x7, x7, #1968                            // 25672
	eor v0.16b, v0.16b, v0.16b                   // 25676
	cmp x6, x7                                   // 25680
	b.hs .L25704                                 // 25684
.L25688:
	str q0, [x6]                                 // 25688
	add x6, x6, #16                              // 25692
	cmp x6, x7                                   // 25696
	b.lo .L25688                                 // 25700
.L25704:
	ldr x30, [sp], #16                           // 25704
	ldr x27, [sp], #16                           // 25708
	ldr x26, [sp], #16                           // 25712
	ldr x25, [sp], #16                           // 25716
	ldr x24, [sp], #16                           // 25720
	ldr x23, [sp], #16                           // 25724
	ldr x22, [sp], #16                           // 25728
	ldr x21, [sp], #16                           // 25732
	ldr x20, [sp], #16                           // 25736
	ldr x19, [sp], #16                           // 25740
	ldr x28, [sp], #16                           // 25744
	mov x0, #0                                   // 25748
	mov x1, #0                                   // 25752
	mov x2, #0                                   // 25756
	mov x3, #0                                   // 25760
	mov x4, #0                                   // 25764
	mov x5, #0                                   // 25768
	mov x6, #0                                   // 25772
	mov x7, #0                                   // 25776
	mov x8, #0                                   // 25780
	mov x9, #0                                   // 25784
	mov x10, #0                                  // 25788
	mov x11, #0                                  // 25792
	mov x12, #0                                  // 25796
	mov x13, #0                                  // 25800
	mov x14, #0                                  // 25804
	mov x15, #0                                  // 25808
	mov x16, #0                                  // 25812
	mov x17, #0                                  // 25816
	eor v0.16b, v0.16b, v0.16b                   // 25820
	eor v1.16b, v1.16b, v1.16b                   // 25824
	eor v2.16b, v2.16b, v2.16b                   // 25828
	eor v3.16b, v3.16b, v3.16b                   // 25832
	eor v4.16b, v4.16b, v4.16b                   // 25836
	eor v5.16b, v5.16b, v5.16b                   // 25840
	eor v6.16b, v6.16b, v6.16b                   // 25844
	eor v7.16b, v7.16b, v7.16b                   // 25848
	eor v16.16b, v16.16b, v16.16b                // 25852
	eor v17.16b, v17.16b, v17.16b                // 25856
	eor v18.16b, v18.16b, v18.16b                // 25860
	eor v19.16b, v19.16b, v19.16b                // 25864
	eor v20.16b, v20.16b, v20.16b                // 25868
	eor v21.16b, v21.16b, v21.16b                // 25872
	eor v22.16b, v22.16b, v22.16b                // 25876
	eor v23.16b, v23.16b, v23.16b                // 25880
	eor v24.16b, v24.16b, v24.16b                // 25884
	eor v25.16b, v25.16b, v25.16b                // 25888
	eor v26.16b, v26.16b, v26.16b                // 25892
	eor v27.16b, v27.16b, v27.16b                // 25896
	eor v28.16b, v28.16b, v28.16b                // 25900
	eor v29.16b, v29.16b, v29.16b                // 25904
	eor v30.16b, v30.16b, v30.16b                // 25908
	eor v31.16b, v31.16b, v31.16b                // 25912
	mov w7, #1060                                // 25916
.L25920:
	str q0, [sp, #-16]!                          // 25920
	sub x7, x7, #1                               // 25924
	cmp x7, #0                                   // 25928
	b.ne .L25920                                 // 25932
	add sp, sp, #4, lsl #12                      // 25936
	add sp, sp, #576                             // 25940
	cmp x0, #0                                   // 25944
	ret                                          // 25948
	.fill 16, 1, 0

	.globl mldsa_quick_mu
mldsa_quick_mu:
	bti c                                        // 25968
	str x28, [sp, #-16]!                         // 25972
	str x19, [sp, #-16]!                         // 25976
	str x20, [sp, #-16]!                         // 25980
	str x21, [sp, #-16]!                         // 25984
	str x22, [sp, #-16]!                         // 25988
	str x23, [sp, #-16]!                         // 25992
	str x24, [sp, #-16]!                         // 25996
	str x25, [sp, #-16]!                         // 26000
	str x26, [sp, #-16]!                         // 26004
	str x27, [sp, #-16]!                         // 26008
	str x30, [sp, #-16]!                         // 26012
	str x1, [sp, #-16]!                          // 26016
	mov x28, x1                                  // 26020
	str x0, [x28]                                // 26024
	str x2, [x28, #8]                            // 26028
	str x3, [x28, #16]                           // 26032
	str x4, [x28, #24]                           // 26036
	str x5, [x28, #32]                           // 26040
	str x6, [x28, #40]                           // 26044
	str x7, [x28, #48]                           // 26048
	ldr x0, [sp, #192]                           // 26052
	str x0, [x28, #56]                           // 26056
	bl m_quick_mu                                // 26060
	ldr x6, [sp], #16                            // 26064
	add x7, x6, #12, lsl #12                     // 26068
	add x7, x7, #1968                            // 26072
	eor v0.16b, v0.16b, v0.16b                   // 26076
	cmp x6, x7                                   // 26080
	b.hs .L26104                                 // 26084
.L26088:
	str q0, [x6]                                 // 26088
	add x6, x6, #16                              // 26092
	cmp x6, x7                                   // 26096
	b.lo .L26088                                 // 26100
.L26104:
	ldr x30, [sp], #16                           // 26104
	ldr x27, [sp], #16                           // 26108
	ldr x26, [sp], #16                           // 26112
	ldr x25, [sp], #16                           // 26116
	ldr x24, [sp], #16                           // 26120
	ldr x23, [sp], #16                           // 26124
	ldr x22, [sp], #16                           // 26128
	ldr x21, [sp], #16                           // 26132
	ldr x20, [sp], #16                           // 26136
	ldr x19, [sp], #16                           // 26140
	ldr x28, [sp], #16                           // 26144
	mov x0, #0                                   // 26148
	mov x1, #0                                   // 26152
	mov x2, #0                                   // 26156
	mov x3, #0                                   // 26160
	mov x4, #0                                   // 26164
	mov x5, #0                                   // 26168
	mov x6, #0                                   // 26172
	mov x7, #0                                   // 26176
	mov x8, #0                                   // 26180
	mov x9, #0                                   // 26184
	mov x10, #0                                  // 26188
	mov x11, #0                                  // 26192
	mov x12, #0                                  // 26196
	mov x13, #0                                  // 26200
	mov x14, #0                                  // 26204
	mov x15, #0                                  // 26208
	mov x16, #0                                  // 26212
	mov x17, #0                                  // 26216
	eor v0.16b, v0.16b, v0.16b                   // 26220
	eor v1.16b, v1.16b, v1.16b                   // 26224
	eor v2.16b, v2.16b, v2.16b                   // 26228
	eor v3.16b, v3.16b, v3.16b                   // 26232
	eor v4.16b, v4.16b, v4.16b                   // 26236
	eor v5.16b, v5.16b, v5.16b                   // 26240
	eor v6.16b, v6.16b, v6.16b                   // 26244
	eor v7.16b, v7.16b, v7.16b                   // 26248
	eor v16.16b, v16.16b, v16.16b                // 26252
	eor v17.16b, v17.16b, v17.16b                // 26256
	eor v18.16b, v18.16b, v18.16b                // 26260
	eor v19.16b, v19.16b, v19.16b                // 26264
	eor v20.16b, v20.16b, v20.16b                // 26268
	eor v21.16b, v21.16b, v21.16b                // 26272
	eor v22.16b, v22.16b, v22.16b                // 26276
	eor v23.16b, v23.16b, v23.16b                // 26280
	eor v24.16b, v24.16b, v24.16b                // 26284
	eor v25.16b, v25.16b, v25.16b                // 26288
	eor v26.16b, v26.16b, v26.16b                // 26292
	eor v27.16b, v27.16b, v27.16b                // 26296
	eor v28.16b, v28.16b, v28.16b                // 26300
	eor v29.16b, v29.16b, v29.16b                // 26304
	eor v30.16b, v30.16b, v30.16b                // 26308
	eor v31.16b, v31.16b, v31.16b                // 26312
	mov w7, #1060                                // 26316
.L26320:
	str q0, [sp, #-16]!                          // 26320
	sub x7, x7, #1                               // 26324
	cmp x7, #0                                   // 26328
	b.ne .L26320                                 // 26332
	add sp, sp, #4, lsl #12                      // 26336
	add sp, sp, #576                             // 26340
	cmp x0, #0                                   // 26344
	ret                                          // 26348
	.fill 16, 1, 0

	.globl mldsa_verify
mldsa_verify:
	bti c                                        // 26368
	str x28, [sp, #-16]!                         // 26372
	str x19, [sp, #-16]!                         // 26376
	str x20, [sp, #-16]!                         // 26380
	str x21, [sp, #-16]!                         // 26384
	str x22, [sp, #-16]!                         // 26388
	str x23, [sp, #-16]!                         // 26392
	str x24, [sp, #-16]!                         // 26396
	str x25, [sp, #-16]!                         // 26400
	str x26, [sp, #-16]!                         // 26404
	str x27, [sp, #-16]!                         // 26408
	str x30, [sp, #-16]!                         // 26412
	str x1, [sp, #-16]!                          // 26416
	mov x28, x1                                  // 26420
	str x0, [x28]                                // 26424
	str x2, [x28, #8]                            // 26428
	str x3, [x28, #16]                           // 26432
	str x4, [x28, #24]                           // 26436
	str x5, [x28, #32]                           // 26440
	str x6, [x28, #40]                           // 26444
	str x7, [x28, #48]                           // 26448
	ldr x0, [sp, #192]                           // 26452
	str x0, [x28, #56]                           // 26456
	ldr x0, [sp, #200]                           // 26460
	str x0, [x28, #64]                           // 26464
	bl m_verify                                  // 26468
	ldr x6, [sp], #16                            // 26472
	add x7, x6, #10, lsl #12                     // 26476
	add x7, x7, #0                               // 26480
	eor v0.16b, v0.16b, v0.16b                   // 26484
	cmp x6, x7                                   // 26488
	b.hs .L26512                                 // 26492
.L26496:
	str q0, [x6]                                 // 26496
	add x6, x6, #16                              // 26500
	cmp x6, x7                                   // 26504
	b.lo .L26496                                 // 26508
.L26512:
	ldr x30, [sp], #16                           // 26512
	ldr x27, [sp], #16                           // 26516
	ldr x26, [sp], #16                           // 26520
	ldr x25, [sp], #16                           // 26524
	ldr x24, [sp], #16                           // 26528
	ldr x23, [sp], #16                           // 26532
	ldr x22, [sp], #16                           // 26536
	ldr x21, [sp], #16                           // 26540
	ldr x20, [sp], #16                           // 26544
	ldr x19, [sp], #16                           // 26548
	ldr x28, [sp], #16                           // 26552
	mov x0, #0                                   // 26556
	mov x1, #0                                   // 26560
	mov x2, #0                                   // 26564
	mov x3, #0                                   // 26568
	mov x4, #0                                   // 26572
	mov x5, #0                                   // 26576
	mov x6, #0                                   // 26580
	mov x7, #0                                   // 26584
	mov x8, #0                                   // 26588
	mov x9, #0                                   // 26592
	mov x10, #0                                  // 26596
	mov x11, #0                                  // 26600
	mov x12, #0                                  // 26604
	mov x13, #0                                  // 26608
	mov x14, #0                                  // 26612
	mov x15, #0                                  // 26616
	mov x16, #0                                  // 26620
	mov x17, #0                                  // 26624
	eor v0.16b, v0.16b, v0.16b                   // 26628
	eor v1.16b, v1.16b, v1.16b                   // 26632
	eor v2.16b, v2.16b, v2.16b                   // 26636
	eor v3.16b, v3.16b, v3.16b                   // 26640
	eor v4.16b, v4.16b, v4.16b                   // 26644
	eor v5.16b, v5.16b, v5.16b                   // 26648
	eor v6.16b, v6.16b, v6.16b                   // 26652
	eor v7.16b, v7.16b, v7.16b                   // 26656
	eor v16.16b, v16.16b, v16.16b                // 26660
	eor v17.16b, v17.16b, v17.16b                // 26664
	eor v18.16b, v18.16b, v18.16b                // 26668
	eor v19.16b, v19.16b, v19.16b                // 26672
	eor v20.16b, v20.16b, v20.16b                // 26676
	eor v21.16b, v21.16b, v21.16b                // 26680
	eor v22.16b, v22.16b, v22.16b                // 26684
	eor v23.16b, v23.16b, v23.16b                // 26688
	eor v24.16b, v24.16b, v24.16b                // 26692
	eor v25.16b, v25.16b, v25.16b                // 26696
	eor v26.16b, v26.16b, v26.16b                // 26700
	eor v27.16b, v27.16b, v27.16b                // 26704
	eor v28.16b, v28.16b, v28.16b                // 26708
	eor v29.16b, v29.16b, v29.16b                // 26712
	eor v30.16b, v30.16b, v30.16b                // 26716
	eor v31.16b, v31.16b, v31.16b                // 26720
	mov w7, #1060                                // 26724
.L26728:
	str q0, [sp, #-16]!                          // 26728
	sub x7, x7, #1                               // 26732
	cmp x7, #0                                   // 26736
	b.ne .L26728                                 // 26740
	add sp, sp, #4, lsl #12                      // 26744
	add sp, sp, #576                             // 26748
	cmp x0, #0                                   // 26752
	ret                                          // 26756
	.fill 8, 1, 0
