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
// frame of 99344 bytes at x28: arguments and saved values from 0, ix from 64, x from 80, b from 208, pk from 2768, sk from 5360, A from 10256, s from 67600, t from 82960, u from 91152
m_keygen:
	str x30, [sp, #-16]!                         // 1696
	eor v0.16b, v0.16b, v0.16b                   // 1700
	add x0, x28, #64                             // 1704 &ix
	add x1, x28, #24, lsl #12                    // 1708
	add x1, x1, #1040                            // 1712 &next frame
.L1716:
	str q0, [x0]                                 // 1716 zeros
	add x0, x0, #16                              // 1720
	cmp x0, x1                                   // 1724
	b.lo .L1716                                  // 1728
	// ix[0] = 8;
	mov x0, #8                                   // 1732
	strb w0, [x28, #64]                          // 1736 ix
	// ix[1] = 7;
	mov x2, #7                                   // 1740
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
	add x28, x28, #24, lsl #12                   // 1804
	add x28, x28, #1040                          // 1808
	bl m_shake256_2                              // 1812
	sub x28, x28, #24, lsl #12                   // 1816
	sub x28, x28, #1040                          // 1820
	// reveal(io, pk, x, 32);
	mov x27, #0                                  // 1824
	add x26, x28, #80                            // 1828 &x
	add x25, x28, #2768                          // 1832 &pk
.L1836:
	ldr b16, [x26, x27]                          // 1836 x
	mov x0, v16.d[0]                             // 1840
	strb w0, [x25, x27]                          // 1844 pk
	add x27, x27, #1                             // 1848
	cmp x27, #32                                 // 1852
	b.lo .L1836                                  // 1856
	add x0, x28, #24, lsl #12                    // 1860
	add x0, x0, #1040                            // 1864 &next frame
	str x25, [x0, #8]                            // 1868 argument p
	ldr x1, [x28]                                // 1872 io
	str x1, [x0]                                 // 1876 argument io
	mov x2, #32                                  // 1880
	str x2, [x0, #16]                            // 1884 argument len
	mov x3, #1                                   // 1888
	str x3, [x0, #24]                            // 1892 argument word
	add x28, x28, #24, lsl #12                   // 1896
	add x28, x28, #1040                          // 1900
	bl m_out1                                    // 1904
	sub x28, x28, #24, lsl #12                   // 1908
	sub x28, x28, #1040                          // 1912
	// uint64_t ok = p_expand(A, pk);
	add x0, x28, #24, lsl #12                    // 1916
	add x0, x0, #1040                            // 1920 &next frame
	ldr x1, [x28]                                // 1924 io
	str x1, [x0]                                 // 1928 argument io
	add x2, x28, #2, lsl #12                     // 1932
	add x2, x2, #2064                            // 1936 &A
	str x2, [x0, #8]                             // 1940 argument A
	add x3, x28, #2768                           // 1944 &pk
	str x3, [x0, #16]                            // 1948 argument rho
	add x28, x28, #24, lsl #12                   // 1952
	add x28, x28, #1040                          // 1956
	bl m_expand                                  // 1960
	sub x28, x28, #24, lsl #12                   // 1964
	sub x28, x28, #1040                          // 1968
	// ix[1] = 0;
	mov x1, #0                                   // 1972
	strb w1, [x28, #65]                          // 1976 ix+1
	// for (uint64_t r = 0; r < 15; r++) {
	str x0, [x28, #8]                            // 1980 ok
	ldr x27, [x28]                               // 1984 io
.L1988:
	//   ix[0] = (uint8_t)r;   [r=x1]
	strb w1, [x28, #64]                          // 1988 ix
	//   p_shake256_2(x + 32, 64, ix, 2, b, 512);   [io=x27]
	str x1, [x28, #16]                           // 1992 r
	add x0, x28, #24, lsl #12                    // 1996
	add x0, x0, #1040                            // 2000 &next frame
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
	add x28, x28, #24, lsl #12                   // 2056
	add x28, x28, #1040                          // 2060
	bl m_shake256_2                              // 2064
	sub x28, x28, #24, lsl #12                   // 2068
	sub x28, x28, #1040                          // 2072
	//   uint64_t a = p_bounded(io, s + 256 * r, b);
	mov x0, #256                                 // 2076
	ldr x2, [x28, #16]                           // 2080 r
	mul x3, x0, x2                               // 2084
	add x4, x28, #16, lsl #12                    // 2088
	add x4, x4, #2064                            // 2092 &s
	add x3, x4, x3, lsl #2                       // 2096 &s
	add x5, x28, #24, lsl #12                    // 2100
	add x5, x5, #1040                            // 2104 &next frame
	str x3, [x5, #8]                             // 2108 argument a
	ldr x3, [x28]                                // 2112 io
	str x3, [x5]                                 // 2116 argument io
	add x6, x28, #208                            // 2120 &b
	str x6, [x5, #16]                            // 2124 argument s
	add x28, x28, #24, lsl #12                   // 2128
	add x28, x28, #1040                          // 2132
	bl m_bounded                                 // 2136
	sub x28, x28, #24, lsl #12                   // 2140
	sub x28, x28, #1040                          // 2144
	//   ok &= a;   [a=x0]
	ldr x2, [x28, #8]                            // 2148 ok
	and x0, x2, x0                               // 2152
	// }
	ldr x2, [x28, #16]                           // 2156 r
	add x1, x2, #1                               // 2160
	str x0, [x28, #8]                            // 2164 ok
	ldr x27, [x28]                               // 2168 io
	cmp x1, #15                                  // 2172
	b.lo .L1988                                  // 2176
	// if (ok == 0) {   [ok=x0]
	cmp x0, #0                                   // 2180
	b.ne .L2252                                  // 2184
	//   io->reply(io->ctx, pk, 0, pk, 0);   [io=x27]
	add x0, x28, #24, lsl #12                    // 2188
	add x0, x0, #1040                            // 2192 &next frame
	str x27, [x0]                                // 2196 argument io
	add x1, x28, #2768                           // 2200 &pk
	str x1, [x0, #8]                             // 2204 argument p
	mov x2, #0                                   // 2208
	str x2, [x0, #16]                            // 2212 argument len
	str x1, [x0, #24]                            // 2216 argument q
	str x2, [x0, #32]                            // 2220 argument q_len
	add x28, x28, #24, lsl #12                   // 2224
	add x28, x28, #1040                          // 2228
	bl m_out2                                    // 2232
	sub x28, x28, #24, lsl #12                   // 2236
	sub x28, x28, #1040                          // 2240
	//   return;
	ldr x30, [sp], #16                           // 2244
	ret                                          // 2248
.L2252:
	// p_pack(3, sk + 128, 1440, s, 3840);   [io=x27]
	add x0, x28, #24, lsl #12                    // 2252
	add x0, x0, #1040                            // 2256 &next frame
	str x27, [x0]                                // 2260 argument io
	mov x1, #3                                   // 2264
	str x1, [x0, #8]                             // 2268 argument c
	add x2, x28, #1, lsl #12                     // 2272
	add x2, x2, #1392                            // 2276 &sk+128
	str x2, [x0, #16]                            // 2280 argument o
	mov x3, #1440                                // 2284
	str x3, [x0, #24]                            // 2288 argument o_len
	add x4, x28, #16, lsl #12                    // 2292
	add x4, x4, #2064                            // 2296 &s
	str x4, [x0, #32]                            // 2300 argument a
	mov x5, #3840                                // 2304
	str x5, [x0, #40]                            // 2308 argument a_len
	add x28, x28, #24, lsl #12                   // 2312
	add x28, x28, #1040                          // 2316
	bl m_pack                                    // 2320
	sub x28, x28, #24, lsl #12                   // 2324
	sub x28, x28, #1040                          // 2328
	// p_ffrom(2, s, 3840);
	add x0, x28, #24, lsl #12                    // 2332
	add x0, x0, #1040                            // 2336 &next frame
	ldr x1, [x28]                                // 2340 io
	str x1, [x0]                                 // 2344 argument io
	mov x2, #2                                   // 2348
	str x2, [x0, #8]                             // 2352 argument x
	add x3, x28, #16, lsl #12                    // 2356
	add x3, x3, #2064                            // 2360 &s
	str x3, [x0, #16]                            // 2364 argument a
	mov x4, #3840                                // 2368
	str x4, [x0, #24]                            // 2372 argument a_len
	add x28, x28, #24, lsl #12                   // 2376
	add x28, x28, #1040                          // 2380
	bl m_ffrom                                   // 2384
	sub x28, x28, #24, lsl #12                   // 2388
	sub x28, x28, #1040                          // 2392
	// p_fabar(t, A, s);
	add x0, x28, #24, lsl #12                    // 2396
	add x0, x0, #1040                            // 2400 &next frame
	ldr x1, [x28]                                // 2404 io
	str x1, [x0]                                 // 2408 argument io
	add x2, x28, #20, lsl #12                    // 2412
	add x2, x2, #1040                            // 2416 &t
	str x2, [x0, #8]                             // 2420 argument w
	add x3, x28, #2, lsl #12                     // 2424
	add x3, x3, #2064                            // 2428 &A
	str x3, [x0, #16]                            // 2432 argument A
	add x4, x28, #16, lsl #12                    // 2436
	add x4, x4, #2064                            // 2440 &s
	str x4, [x0, #24]                            // 2444 argument y
	add x28, x28, #24, lsl #12                   // 2448
	add x28, x28, #1040                          // 2452
	bl m_fabar                                   // 2456
	sub x28, x28, #24, lsl #12                   // 2460
	sub x28, x28, #1040                          // 2464
	// p_split(u, t);
	add x0, x28, #24, lsl #12                    // 2468
	add x0, x0, #1040                            // 2472 &next frame
	ldr x1, [x28]                                // 2476 io
	str x1, [x0]                                 // 2480 argument io
	add x2, x28, #22, lsl #12                    // 2484
	add x2, x2, #1040                            // 2488 &u
	str x2, [x0, #8]                             // 2492 argument u
	add x3, x28, #20, lsl #12                    // 2496
	add x3, x3, #1040                            // 2500 &t
	str x3, [x0, #16]                            // 2504 argument t
	add x28, x28, #24, lsl #12                   // 2508
	add x28, x28, #1040                          // 2512
	bl m_split                                   // 2516
	sub x28, x28, #24, lsl #12                   // 2520
	sub x28, x28, #1040                          // 2524
	// p_pack(10, b, 2560, u, 2048);
	add x0, x28, #24, lsl #12                    // 2528
	add x0, x0, #1040                            // 2532 &next frame
	ldr x1, [x28]                                // 2536 io
	str x1, [x0]                                 // 2540 argument io
	mov x2, #10                                  // 2544
	str x2, [x0, #8]                             // 2548 argument c
	add x3, x28, #208                            // 2552 &b
	str x3, [x0, #16]                            // 2556 argument o
	mov x4, #2560                                // 2560
	str x4, [x0, #24]                            // 2564 argument o_len
	add x5, x28, #22, lsl #12                    // 2568
	add x5, x5, #1040                            // 2572 &u
	str x5, [x0, #32]                            // 2576 argument a
	mov x6, #2048                                // 2580
	str x6, [x0, #40]                            // 2584 argument a_len
	add x28, x28, #24, lsl #12                   // 2588
	add x28, x28, #1040                          // 2592
	bl m_pack                                    // 2596
	sub x28, x28, #24, lsl #12                   // 2600
	sub x28, x28, #1040                          // 2604
	// reveal(io, pk + 32, b, 2560);
	mov x27, #0                                  // 2608
	add x26, x28, #208                           // 2612 &b
	add x25, x28, #2800                          // 2616 &pk+32
.L2620:
	ldr b16, [x26, x27]                          // 2620 b
	mov x0, v16.d[0]                             // 2624
	strb w0, [x25, x27]                          // 2628 pk+32
	add x27, x27, #1                             // 2632
	cmp x27, #2560                               // 2636
	b.lo .L2620                                  // 2640
	add x0, x28, #24, lsl #12                    // 2644
	add x0, x0, #1040                            // 2648 &next frame
	str x25, [x0, #8]                            // 2652 argument p
	ldr x1, [x28]                                // 2656 io
	str x1, [x0]                                 // 2660 argument io
	mov x2, #2560                                // 2664
	str x2, [x0, #16]                            // 2668 argument len
	mov x3, #1                                   // 2672
	str x3, [x0, #24]                            // 2676 argument word
	add x28, x28, #24, lsl #12                   // 2680
	add x28, x28, #1040                          // 2684
	bl m_out1                                    // 2688
	sub x28, x28, #24, lsl #12                   // 2692
	sub x28, x28, #1040                          // 2696
	// p_pack(13, sk + 1568, 3328, t, 2048);
	add x0, x28, #24, lsl #12                    // 2700
	add x0, x0, #1040                            // 2704 &next frame
	ldr x1, [x28]                                // 2708 io
	str x1, [x0]                                 // 2712 argument io
	mov x2, #13                                  // 2716
	str x2, [x0, #8]                             // 2720 argument c
	add x3, x28, #1, lsl #12                     // 2724
	add x3, x3, #2832                            // 2728 &sk+1568
	str x3, [x0, #16]                            // 2732 argument o
	mov x4, #3328                                // 2736
	str x4, [x0, #24]                            // 2740 argument o_len
	add x5, x28, #20, lsl #12                    // 2744
	add x5, x5, #1040                            // 2748 &t
	str x5, [x0, #32]                            // 2752 argument a
	mov x6, #2048                                // 2756
	str x6, [x0, #40]                            // 2760 argument a_len
	add x28, x28, #24, lsl #12                   // 2764
	add x28, x28, #1040                          // 2768
	bl m_pack                                    // 2772
	sub x28, x28, #24, lsl #12                   // 2776
	sub x28, x28, #1040                          // 2780
	// p_bcopy(sk, 32, x, 32);
	add x0, x28, #24, lsl #12                    // 2784
	add x0, x0, #1040                            // 2788 &next frame
	ldr x1, [x28]                                // 2792 io
	str x1, [x0]                                 // 2796 argument io
	add x2, x28, #1, lsl #12                     // 2800
	add x2, x2, #1264                            // 2804 &sk
	str x2, [x0, #8]                             // 2808 argument a
	mov x3, #32                                  // 2812
	str x3, [x0, #16]                            // 2816 argument a_len
	add x4, x28, #80                             // 2820 &x
	str x4, [x0, #24]                            // 2824 argument b
	str x3, [x0, #32]                            // 2828 argument b_len
	add x28, x28, #24, lsl #12                   // 2832
	add x28, x28, #1040                          // 2836
	bl m_bcopy                                   // 2840
	sub x28, x28, #24, lsl #12                   // 2844
	sub x28, x28, #1040                          // 2848
	// p_bcopy(sk + 32, 32, x + 96, 32);
	add x0, x28, #24, lsl #12                    // 2852
	add x0, x0, #1040                            // 2856 &next frame
	ldr x1, [x28]                                // 2860 io
	str x1, [x0]                                 // 2864 argument io
	add x2, x28, #1, lsl #12                     // 2868
	add x2, x2, #1296                            // 2872 &sk+32
	str x2, [x0, #8]                             // 2876 argument a
	mov x3, #32                                  // 2880
	str x3, [x0, #16]                            // 2884 argument a_len
	add x4, x28, #176                            // 2888 &x+96
	str x4, [x0, #24]                            // 2892 argument b
	str x3, [x0, #32]                            // 2896 argument b_len
	add x28, x28, #24, lsl #12                   // 2900
	add x28, x28, #1040                          // 2904
	bl m_bcopy                                   // 2908
	sub x28, x28, #24, lsl #12                   // 2912
	sub x28, x28, #1040                          // 2916
	// p_shake256_1(pk, 2592, sk + 64, 64);
	add x0, x28, #24, lsl #12                    // 2920
	add x0, x0, #1040                            // 2924 &next frame
	ldr x1, [x28]                                // 2928 io
	str x1, [x0]                                 // 2932 argument io
	add x2, x28, #2768                           // 2936 &pk
	str x2, [x0, #8]                             // 2940 argument m0
	mov x3, #2592                                // 2944
	str x3, [x0, #16]                            // 2948 argument m0_len
	add x4, x28, #1, lsl #12                     // 2952
	add x4, x4, #1328                            // 2956 &sk+64
	str x4, [x0, #24]                            // 2960 argument out
	mov x5, #64                                  // 2964
	str x5, [x0, #32]                            // 2968 argument out_len
	add x28, x28, #24, lsl #12                   // 2972
	add x28, x28, #1040                          // 2976
	bl m_shake256_1                              // 2980
	sub x28, x28, #24, lsl #12                   // 2984
	sub x28, x28, #1040                          // 2988
	// io->reply(io->ctx, pk, 2592, sk, 4896);
	add x0, x28, #24, lsl #12                    // 2992
	add x0, x0, #1040                            // 2996 &next frame
	ldr x1, [x28]                                // 3000 io
	str x1, [x0]                                 // 3004 argument io
	add x1, x28, #2768                           // 3008 &pk
	str x1, [x0, #8]                             // 3012 argument p
	mov x2, #2592                                // 3016
	str x2, [x0, #16]                            // 3020 argument len
	add x3, x28, #1, lsl #12                     // 3024
	add x3, x3, #1264                            // 3028 &sk
	str x3, [x0, #24]                            // 3032 argument q
	mov x4, #4896                                // 3036
	str x4, [x0, #32]                            // 3040 argument q_len
	add x28, x28, #24, lsl #12                   // 3044
	add x28, x28, #1040                          // 3048
	bl m_out2                                    // 3052
	sub x28, x28, #24, lsl #12                   // 3056
	sub x28, x28, #1040                          // 3060
	mov x0, #0                                   // 3064
	ldr x30, [sp], #16                           // 3068
	ret                                          // 3072
	.fill 12, 1, 0

// sign(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32])
// frame of 4768 bytes at x28: arguments and saved values from 0, mu from 64, sig from 128
m_sign:
	str x30, [sp, #-16]!                         // 3088
	eor v0.16b, v0.16b, v0.16b                   // 3092
	add x0, x28, #64                             // 3096 &mu
	add x1, x28, #1, lsl #12                     // 3100
	add x1, x1, #672                             // 3104 &next frame
.L3108:
	str q0, [x0]                                 // 3108 zeros
	add x0, x0, #16                              // 3112
	cmp x0, x1                                   // 3116
	b.lo .L3108                                  // 3120
	// if (priv_len != 4896 || msg_len == 0) {
	ldr x0, [x28, #48]                           // 3124 priv_len
	mov x2, #4896                                // 3128
	cmp x0, x2                                   // 3132
	cset w0, ne                                  // 3136
	ldr x3, [x28, #32]                           // 3140 msg_len
	cmp x3, #0                                   // 3144
	cset w4, eq                                  // 3148
	orr w0, w0, w4                               // 3152
	cmp x0, #0                                   // 3156
	b.eq .L3224                                  // 3160
	//   io->reply(io->ctx, sig, 0, sig, 0);
	ldr x0, [x28]                                // 3164 io
	str x0, [x28, #4768]                         // 3168 argument io
	add x0, x28, #128                            // 3172 &sig
	str x0, [x28, #4776]                         // 3176 argument p
	mov x3, #0                                   // 3180
	str x3, [x28, #4784]                         // 3184 argument len
	str x0, [x28, #4792]                         // 3188 argument q
	str x3, [x28, #4800]                         // 3192 argument q_len
	add x28, x28, #1, lsl #12                    // 3196
	add x28, x28, #672                           // 3200
	bl m_out2                                    // 3204
	sub x28, x28, #1, lsl #12                    // 3208
	sub x28, x28, #672                           // 3212
	//   return;
	ldr x30, [sp], #16                           // 3216
	ret                                          // 3220
.L3224:
	// p_shake256_2(priv + 64, 64, msg, msg_len, mu, 64);   [msg_len=x3]
	ldr x0, [x28, #40]                           // 3224 priv
	add x4, x0, #64                              // 3228
	str x4, [x28, #4776]                         // 3232 argument m0
	str x3, [x28, #4800]                         // 3236 argument m1_len
	ldr x3, [x28]                                // 3240 io
	str x3, [x28, #4768]                         // 3244 argument io
	mov x4, #64                                  // 3248
	str x4, [x28, #4784]                         // 3252 argument m0_len
	ldr x5, [x28, #24]                           // 3256 msg
	str x5, [x28, #4792]                         // 3260 argument m1
	add x5, x28, #64                             // 3264 &mu
	str x5, [x28, #4808]                         // 3268 argument out
	str x4, [x28, #4816]                         // 3272 argument out_len
	add x28, x28, #1, lsl #12                    // 3276
	add x28, x28, #672                           // 3280
	bl m_shake256_2                              // 3284
	sub x28, x28, #1, lsl #12                    // 3288
	sub x28, x28, #672                           // 3292
	// uint64_t ok = p_signing(io, 0, sig, priv, mu, coins);
	ldr x0, [x28]                                // 3296 io
	str x0, [x28, #4768]                         // 3300 argument io
	mov x1, #0                                   // 3304
	str x1, [x28, #4776]                         // 3308 argument quick
	add x2, x28, #128                            // 3312 &sig
	str x2, [x28, #4784]                         // 3316 argument sig
	ldr x3, [x28, #40]                           // 3320 priv
	str x3, [x28, #4792]                         // 3324 argument sk
	add x3, x28, #64                             // 3328 &mu
	str x3, [x28, #4800]                         // 3332 argument mu
	ldr x4, [x28, #56]                           // 3336 coins
	str x4, [x28, #4808]                         // 3340 argument rnd
	add x28, x28, #1, lsl #12                    // 3344
	add x28, x28, #672                           // 3348
	bl m_signing                                 // 3352
	sub x28, x28, #1, lsl #12                    // 3356
	sub x28, x28, #672                           // 3360
	// io->reply(io->ctx, sig, 4627 * ok, sig, 0);   [ok=x0]
	mov x1, #4627                                // 3364
	mul x0, x1, x0                               // 3368
	str x0, [x28, #4784]                         // 3372 argument len
	ldr x0, [x28]                                // 3376 io
	str x0, [x28, #4768]                         // 3380 argument io
	add x0, x28, #128                            // 3384 &sig
	str x0, [x28, #4776]                         // 3388 argument p
	str x0, [x28, #4792]                         // 3392 argument q
	mov x2, #0                                   // 3396
	str x2, [x28, #4800]                         // 3400 argument q_len
	add x28, x28, #1, lsl #12                    // 3404
	add x28, x28, #672                           // 3408
	bl m_out2                                    // 3412
	sub x28, x28, #1, lsl #12                    // 3416
	sub x28, x28, #672                           // 3420
	mov x0, #0                                   // 3424
	ldr x30, [sp], #16                           // 3428
	ret                                          // 3432
	.fill 4, 1, 0

// sign_mu(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32])
// frame of 4768 bytes at x28: arguments and saved values from 0, mu from 64, sig from 128
m_sign_mu:
	str x30, [sp, #-16]!                         // 3440
	eor v0.16b, v0.16b, v0.16b                   // 3444
	add x0, x28, #64                             // 3448 &mu
	add x1, x28, #1, lsl #12                     // 3452
	add x1, x1, #672                             // 3456 &next frame
.L3460:
	str q0, [x0]                                 // 3460 zeros
	add x0, x0, #16                              // 3464
	cmp x0, x1                                   // 3468
	b.lo .L3460                                  // 3472
	// if (priv_len != 4896 || msg_len != 64) {
	ldr x0, [x28, #48]                           // 3476 priv_len
	mov x2, #4896                                // 3480
	cmp x0, x2                                   // 3484
	cset w0, ne                                  // 3488
	ldr x3, [x28, #32]                           // 3492 msg_len
	cmp x3, #64                                  // 3496
	cset w4, ne                                  // 3500
	orr w0, w0, w4                               // 3504
	cmp x0, #0                                   // 3508
	b.eq .L3576                                  // 3512
	//   io->reply(io->ctx, sig, 0, sig, 0);
	ldr x0, [x28]                                // 3516 io
	str x0, [x28, #4768]                         // 3520 argument io
	add x0, x28, #128                            // 3524 &sig
	str x0, [x28, #4776]                         // 3528 argument p
	mov x3, #0                                   // 3532
	str x3, [x28, #4784]                         // 3536 argument len
	str x0, [x28, #4792]                         // 3540 argument q
	str x3, [x28, #4800]                         // 3544 argument q_len
	add x28, x28, #1, lsl #12                    // 3548
	add x28, x28, #672                           // 3552
	bl m_out2                                    // 3556
	sub x28, x28, #1, lsl #12                    // 3560
	sub x28, x28, #672                           // 3564
	//   return;
	ldr x30, [sp], #16                           // 3568
	ret                                          // 3572
.L3576:
	// p_bcopy(mu, 64, msg, msg_len);   [msg_len=x3]
	str x3, [x28, #4800]                         // 3576 argument b_len
	ldr x0, [x28]                                // 3580 io
	str x0, [x28, #4768]                         // 3584 argument io
	add x3, x28, #64                             // 3588 &mu
	str x3, [x28, #4776]                         // 3592 argument a
	mov x4, #64                                  // 3596
	str x4, [x28, #4784]                         // 3600 argument a_len
	ldr x5, [x28, #24]                           // 3604 msg
	str x5, [x28, #4792]                         // 3608 argument b
	add x28, x28, #1, lsl #12                    // 3612
	add x28, x28, #672                           // 3616
	bl m_bcopy                                   // 3620
	sub x28, x28, #1, lsl #12                    // 3624
	sub x28, x28, #672                           // 3628
	// uint64_t ok = p_signing(io, 0, sig, priv, mu, coins);
	ldr x0, [x28]                                // 3632 io
	str x0, [x28, #4768]                         // 3636 argument io
	mov x1, #0                                   // 3640
	str x1, [x28, #4776]                         // 3644 argument quick
	add x2, x28, #128                            // 3648 &sig
	str x2, [x28, #4784]                         // 3652 argument sig
	ldr x3, [x28, #40]                           // 3656 priv
	str x3, [x28, #4792]                         // 3660 argument sk
	add x3, x28, #64                             // 3664 &mu
	str x3, [x28, #4800]                         // 3668 argument mu
	ldr x4, [x28, #56]                           // 3672 coins
	str x4, [x28, #4808]                         // 3676 argument rnd
	add x28, x28, #1, lsl #12                    // 3680
	add x28, x28, #672                           // 3684
	bl m_signing                                 // 3688
	sub x28, x28, #1, lsl #12                    // 3692
	sub x28, x28, #672                           // 3696
	// io->reply(io->ctx, sig, 4627 * ok, sig, 0);   [ok=x0]
	mov x1, #4627                                // 3700
	mul x0, x1, x0                               // 3704
	str x0, [x28, #4784]                         // 3708 argument len
	ldr x0, [x28]                                // 3712 io
	str x0, [x28, #4768]                         // 3716 argument io
	add x0, x28, #128                            // 3720 &sig
	str x0, [x28, #4776]                         // 3724 argument p
	str x0, [x28, #4792]                         // 3728 argument q
	mov x2, #0                                   // 3732
	str x2, [x28, #4800]                         // 3736 argument q_len
	add x28, x28, #1, lsl #12                    // 3740
	add x28, x28, #672                           // 3744
	bl m_out2                                    // 3748
	sub x28, x28, #1, lsl #12                    // 3752
	sub x28, x28, #672                           // 3756
	mov x0, #0                                   // 3760
	ldr x30, [sp], #16                           // 3764
	ret                                          // 3768
	.fill 4, 1, 0

// quick(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32])
// frame of 4768 bytes at x28: arguments and saved values from 0, mu from 64, sig from 128
m_quick:
	str x30, [sp, #-16]!                         // 3776
	eor v0.16b, v0.16b, v0.16b                   // 3780
	add x0, x28, #64                             // 3784 &mu
	add x1, x28, #1, lsl #12                     // 3788
	add x1, x1, #672                             // 3792 &next frame
.L3796:
	str q0, [x0]                                 // 3796 zeros
	add x0, x0, #16                              // 3800
	cmp x0, x1                                   // 3804
	b.lo .L3796                                  // 3808
	// if (priv_len != 4896 || msg_len == 0) {
	ldr x0, [x28, #48]                           // 3812 priv_len
	mov x2, #4896                                // 3816
	cmp x0, x2                                   // 3820
	cset w0, ne                                  // 3824
	ldr x3, [x28, #32]                           // 3828 msg_len
	cmp x3, #0                                   // 3832
	cset w4, eq                                  // 3836
	orr w0, w0, w4                               // 3840
	cmp x0, #0                                   // 3844
	b.eq .L3912                                  // 3848
	//   io->reply(io->ctx, sig, 0, sig, 0);
	ldr x0, [x28]                                // 3852 io
	str x0, [x28, #4768]                         // 3856 argument io
	add x0, x28, #128                            // 3860 &sig
	str x0, [x28, #4776]                         // 3864 argument p
	mov x3, #0                                   // 3868
	str x3, [x28, #4784]                         // 3872 argument len
	str x0, [x28, #4792]                         // 3876 argument q
	str x3, [x28, #4800]                         // 3880 argument q_len
	add x28, x28, #1, lsl #12                    // 3884
	add x28, x28, #672                           // 3888
	bl m_out2                                    // 3892
	sub x28, x28, #1, lsl #12                    // 3896
	sub x28, x28, #672                           // 3900
	//   return;
	ldr x30, [sp], #16                           // 3904
	ret                                          // 3908
.L3912:
	// p_shake256_2(priv + 64, 64, msg, msg_len, mu, 64);   [msg_len=x3]
	ldr x0, [x28, #40]                           // 3912 priv
	add x4, x0, #64                              // 3916
	str x4, [x28, #4776]                         // 3920 argument m0
	str x3, [x28, #4800]                         // 3924 argument m1_len
	ldr x3, [x28]                                // 3928 io
	str x3, [x28, #4768]                         // 3932 argument io
	mov x4, #64                                  // 3936
	str x4, [x28, #4784]                         // 3940 argument m0_len
	ldr x5, [x28, #24]                           // 3944 msg
	str x5, [x28, #4792]                         // 3948 argument m1
	add x5, x28, #64                             // 3952 &mu
	str x5, [x28, #4808]                         // 3956 argument out
	str x4, [x28, #4816]                         // 3960 argument out_len
	add x28, x28, #1, lsl #12                    // 3964
	add x28, x28, #672                           // 3968
	bl m_shake256_2                              // 3972
	sub x28, x28, #1, lsl #12                    // 3976
	sub x28, x28, #672                           // 3980
	// uint64_t ok = p_signing(io, 1, sig, priv, mu, coins);
	ldr x0, [x28]                                // 3984 io
	str x0, [x28, #4768]                         // 3988 argument io
	mov x1, #1                                   // 3992
	str x1, [x28, #4776]                         // 3996 argument quick
	add x2, x28, #128                            // 4000 &sig
	str x2, [x28, #4784]                         // 4004 argument sig
	ldr x3, [x28, #40]                           // 4008 priv
	str x3, [x28, #4792]                         // 4012 argument sk
	add x3, x28, #64                             // 4016 &mu
	str x3, [x28, #4800]                         // 4020 argument mu
	ldr x4, [x28, #56]                           // 4024 coins
	str x4, [x28, #4808]                         // 4028 argument rnd
	add x28, x28, #1, lsl #12                    // 4032
	add x28, x28, #672                           // 4036
	bl m_signing                                 // 4040
	sub x28, x28, #1, lsl #12                    // 4044
	sub x28, x28, #672                           // 4048
	// io->reply(io->ctx, sig, 4627 * ok, sig, 0);   [ok=x0]
	mov x1, #4627                                // 4052
	mul x0, x1, x0                               // 4056
	str x0, [x28, #4784]                         // 4060 argument len
	ldr x0, [x28]                                // 4064 io
	str x0, [x28, #4768]                         // 4068 argument io
	add x0, x28, #128                            // 4072 &sig
	str x0, [x28, #4776]                         // 4076 argument p
	str x0, [x28, #4792]                         // 4080 argument q
	mov x2, #0                                   // 4084
	str x2, [x28, #4800]                         // 4088 argument q_len
	add x28, x28, #1, lsl #12                    // 4092
	add x28, x28, #672                           // 4096
	bl m_out2                                    // 4100
	sub x28, x28, #1, lsl #12                    // 4104
	sub x28, x28, #672                           // 4108
	mov x0, #0                                   // 4112
	ldr x30, [sp], #16                           // 4116
	ret                                          // 4120
	.fill 4, 1, 0

// quick_mu(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32])
// frame of 4768 bytes at x28: arguments and saved values from 0, mu from 64, sig from 128
m_quick_mu:
	str x30, [sp, #-16]!                         // 4128
	eor v0.16b, v0.16b, v0.16b                   // 4132
	add x0, x28, #64                             // 4136 &mu
	add x1, x28, #1, lsl #12                     // 4140
	add x1, x1, #672                             // 4144 &next frame
.L4148:
	str q0, [x0]                                 // 4148 zeros
	add x0, x0, #16                              // 4152
	cmp x0, x1                                   // 4156
	b.lo .L4148                                  // 4160
	// if (priv_len != 4896 || msg_len != 64) {
	ldr x0, [x28, #48]                           // 4164 priv_len
	mov x2, #4896                                // 4168
	cmp x0, x2                                   // 4172
	cset w0, ne                                  // 4176
	ldr x3, [x28, #32]                           // 4180 msg_len
	cmp x3, #64                                  // 4184
	cset w4, ne                                  // 4188
	orr w0, w0, w4                               // 4192
	cmp x0, #0                                   // 4196
	b.eq .L4264                                  // 4200
	//   io->reply(io->ctx, sig, 0, sig, 0);
	ldr x0, [x28]                                // 4204 io
	str x0, [x28, #4768]                         // 4208 argument io
	add x0, x28, #128                            // 4212 &sig
	str x0, [x28, #4776]                         // 4216 argument p
	mov x3, #0                                   // 4220
	str x3, [x28, #4784]                         // 4224 argument len
	str x0, [x28, #4792]                         // 4228 argument q
	str x3, [x28, #4800]                         // 4232 argument q_len
	add x28, x28, #1, lsl #12                    // 4236
	add x28, x28, #672                           // 4240
	bl m_out2                                    // 4244
	sub x28, x28, #1, lsl #12                    // 4248
	sub x28, x28, #672                           // 4252
	//   return;
	ldr x30, [sp], #16                           // 4256
	ret                                          // 4260
.L4264:
	// p_bcopy(mu, 64, msg, msg_len);   [msg_len=x3]
	str x3, [x28, #4800]                         // 4264 argument b_len
	ldr x0, [x28]                                // 4268 io
	str x0, [x28, #4768]                         // 4272 argument io
	add x3, x28, #64                             // 4276 &mu
	str x3, [x28, #4776]                         // 4280 argument a
	mov x4, #64                                  // 4284
	str x4, [x28, #4784]                         // 4288 argument a_len
	ldr x5, [x28, #24]                           // 4292 msg
	str x5, [x28, #4792]                         // 4296 argument b
	add x28, x28, #1, lsl #12                    // 4300
	add x28, x28, #672                           // 4304
	bl m_bcopy                                   // 4308
	sub x28, x28, #1, lsl #12                    // 4312
	sub x28, x28, #672                           // 4316
	// uint64_t ok = p_signing(io, 1, sig, priv, mu, coins);
	ldr x0, [x28]                                // 4320 io
	str x0, [x28, #4768]                         // 4324 argument io
	mov x1, #1                                   // 4328
	str x1, [x28, #4776]                         // 4332 argument quick
	add x2, x28, #128                            // 4336 &sig
	str x2, [x28, #4784]                         // 4340 argument sig
	ldr x3, [x28, #40]                           // 4344 priv
	str x3, [x28, #4792]                         // 4348 argument sk
	add x3, x28, #64                             // 4352 &mu
	str x3, [x28, #4800]                         // 4356 argument mu
	ldr x4, [x28, #56]                           // 4360 coins
	str x4, [x28, #4808]                         // 4364 argument rnd
	add x28, x28, #1, lsl #12                    // 4368
	add x28, x28, #672                           // 4372
	bl m_signing                                 // 4376
	sub x28, x28, #1, lsl #12                    // 4380
	sub x28, x28, #672                           // 4384
	// io->reply(io->ctx, sig, 4627 * ok, sig, 0);   [ok=x0]
	mov x1, #4627                                // 4388
	mul x0, x1, x0                               // 4392
	str x0, [x28, #4784]                         // 4396 argument len
	ldr x0, [x28]                                // 4400 io
	str x0, [x28, #4768]                         // 4404 argument io
	add x0, x28, #128                            // 4408 &sig
	str x0, [x28, #4776]                         // 4412 argument p
	str x0, [x28, #4792]                         // 4416 argument q
	mov x2, #0                                   // 4420
	str x2, [x28, #4800]                         // 4424 argument q_len
	add x28, x28, #1, lsl #12                    // 4428
	add x28, x28, #672                           // 4432
	bl m_out2                                    // 4436
	sub x28, x28, #1, lsl #12                    // 4440
	sub x28, x28, #672                           // 4444
	mov x0, #0                                   // 4448
	ldr x30, [sp], #16                           // 4452
	ret                                          // 4456
	.fill 4, 1, 0

// verify(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len)
// frame of 92448 bytes at x28: arguments and saved values from 0, out from 80, pk from 96, sig from 2688, h from 7328, A from 9376, tr from 66720, mu from 66784, c from 66848, z from 67872, t from 75040, w from 83232, b from 91424
m_verify:
	str x30, [sp, #-16]!                         // 4464
	eor v0.16b, v0.16b, v0.16b                   // 4468
	add x0, x28, #80                             // 4472 &out
	add x1, x28, #22, lsl #12                    // 4476
	add x1, x1, #2336                            // 4480 &next frame
.L4484:
	str q0, [x0]                                 // 4484 zeros
	add x0, x0, #16                              // 4488
	cmp x0, x1                                   // 4492
	b.lo .L4484                                  // 4496
	// if (inp_len != 2592 || priv_len != 4627 || msg_len == 0) {
	ldr x0, [x28, #16]                           // 4500 inp_len
	cmp x0, #2592                                // 4504
	cset w2, ne                                  // 4508
	ldr x3, [x28, #48]                           // 4512 priv_len
	mov x4, #4627                                // 4516
	cmp x3, x4                                   // 4520
	cset w3, ne                                  // 4524
	orr w2, w2, w3                               // 4528
	ldr x3, [x28, #32]                           // 4532 msg_len
	cmp x3, #0                                   // 4536
	cset w5, eq                                  // 4540
	orr w2, w2, w5                               // 4544
	cmp x2, #0                                   // 4548
	b.eq .L4620                                  // 4552
	//   io->reply(io->ctx, out, 1, out, 0);
	ldr x0, [x28]                                // 4556 io
	str x0, [x1]                                 // 4560 argument io
	add x0, x28, #80                             // 4564 &out
	str x0, [x1, #8]                             // 4568 argument p
	mov x2, #1                                   // 4572
	str x2, [x1, #16]                            // 4576 argument len
	str x0, [x1, #24]                            // 4580 argument q
	mov x3, #0                                   // 4584
	str x3, [x1, #32]                            // 4588 argument q_len
	add x28, x28, #22, lsl #12                   // 4592
	add x28, x28, #2336                          // 4596
	bl m_out2                                    // 4600
	sub x28, x28, #22, lsl #12                   // 4604
	sub x28, x28, #2336                          // 4608
	//   return;
	ldr x30, [sp], #16                           // 4612
	ret                                          // 4616
.L4620:
	// p_bcopy(pk, 2592, inp, inp_len);   [inp_len=x0]
	str x0, [x1, #32]                            // 4620 argument b_len
	ldr x0, [x28]                                // 4624 io
	str x0, [x1]                                 // 4628 argument io
	add x2, x28, #96                             // 4632 &pk
	str x2, [x1, #8]                             // 4636 argument a
	mov x5, #2592                                // 4640
	str x5, [x1, #16]                            // 4644 argument a_len
	ldr x6, [x28, #8]                            // 4648 inp
	str x6, [x1, #24]                            // 4652 argument b
	add x28, x28, #22, lsl #12                   // 4656
	add x28, x28, #2336                          // 4660
	bl m_bcopy                                   // 4664
	sub x28, x28, #22, lsl #12                   // 4668
	sub x28, x28, #2336                          // 4672
	// reveal(io, sig, priv, priv_len);
	mov x27, #0                                  // 4676
	ldr x26, [x28, #40]                          // 4680 priv
	add x25, x28, #2688                          // 4684 &sig
.L4688:
	ldr b16, [x26, x27]                          // 4688
	mov x0, v16.d[0]                             // 4692
	strb w0, [x25, x27]                          // 4696 sig
	add x27, x27, #1                             // 4700
	mov x0, #4627                                // 4704
	cmp x27, x0                                  // 4708
	b.lo .L4688                                  // 4712
	add x1, x28, #22, lsl #12                    // 4716
	add x1, x1, #2336                            // 4720 &next frame
	str x25, [x1, #8]                            // 4724 argument p
	str x0, [x1, #16]                            // 4728 argument len
	ldr x2, [x28]                                // 4732 io
	str x2, [x1]                                 // 4736 argument io
	mov x3, #1                                   // 4740
	str x3, [x1, #24]                            // 4744 argument word
	add x28, x28, #22, lsl #12                   // 4748
	add x28, x28, #2336                          // 4752
	bl m_out1                                    // 4756
	sub x28, x28, #22, lsl #12                   // 4760
	sub x28, x28, #2336                          // 4764
	// p_unpack20(z, 1792, sig + 64, 4480);
	add x0, x28, #22, lsl #12                    // 4768
	add x0, x0, #2336                            // 4772 &next frame
	ldr x1, [x28]                                // 4776 io
	str x1, [x0]                                 // 4780 argument io
	add x2, x28, #16, lsl #12                    // 4784
	add x2, x2, #2336                            // 4788 &z
	str x2, [x0, #8]                             // 4792 argument a
	mov x3, #1792                                // 4796
	str x3, [x0, #16]                            // 4800 argument a_len
	add x4, x28, #2752                           // 4804 &sig+64
	str x4, [x0, #24]                            // 4808 argument o
	mov x5, #4480                                // 4812
	str x5, [x0, #32]                            // 4816 argument o_len
	add x28, x28, #22, lsl #12                   // 4820
	add x28, x28, #2336                          // 4824
	bl m_unpack20                                // 4828
	sub x28, x28, #22, lsl #12                   // 4832
	sub x28, x28, #2336                          // 4836
	// uint64_t ok = p_unhint(h, sig + 4544);
	add x0, x28, #22, lsl #12                    // 4840
	add x0, x0, #2336                            // 4844 &next frame
	ldr x1, [x28]                                // 4848 io
	str x1, [x0]                                 // 4852 argument io
	add x2, x28, #1, lsl #12                     // 4856
	add x2, x2, #3232                            // 4860 &h
	str x2, [x0, #8]                             // 4864 argument h
	add x3, x28, #1, lsl #12                     // 4868
	add x3, x3, #3136                            // 4872 &sig+4544
	str x3, [x0, #16]                            // 4876 argument y
	add x28, x28, #22, lsl #12                   // 4880
	add x28, x28, #2336                          // 4884
	bl m_unhint                                  // 4888
	sub x28, x28, #22, lsl #12                   // 4892
	sub x28, x28, #2336                          // 4896
	// uint64_t vin_r = p_vin(121, 1048456, z, 1792);
	str x0, [x28, #8]                            // 4900 ok
	add x1, x28, #22, lsl #12                    // 4904
	add x1, x1, #2336                            // 4908 &next frame
	ldr x2, [x28]                                // 4912 io
	str x2, [x1]                                 // 4916 argument io
	mov x3, #121                                 // 4920
	str x3, [x1, #8]                             // 4924 argument lo
	mov x4, #65416                               // 4928
	movk x4, #15, lsl #16                        // 4932
	str x4, [x1, #16]                            // 4936 argument hi
	add x5, x28, #16, lsl #12                    // 4940
	add x5, x5, #2336                            // 4944 &z
	str x5, [x1, #24]                            // 4948 argument a
	mov x6, #1792                                // 4952
	str x6, [x1, #32]                            // 4956 argument a_len
	add x28, x28, #22, lsl #12                   // 4960
	add x28, x28, #2336                          // 4964
	bl m_vin                                     // 4968
	sub x28, x28, #22, lsl #12                   // 4972
	sub x28, x28, #2336                          // 4976
	// if (ok == 0 || vin_r == 0) {   [vin_r=x0]
	ldr x1, [x28, #8]                            // 4980 ok
	cmp x1, #0                                   // 4984
	cset w1, eq                                  // 4988
	cmp x0, #0                                   // 4992
	cset w0, eq                                  // 4996
	orr w0, w1, w0                               // 5000
	cmp x0, #0                                   // 5004
	b.eq .L5084                                  // 5008
	//   io->reply(io->ctx, out, 1, out, 0);
	add x0, x28, #22, lsl #12                    // 5012
	add x0, x0, #2336                            // 5016 &next frame
	ldr x1, [x28]                                // 5020 io
	str x1, [x0]                                 // 5024 argument io
	add x1, x28, #80                             // 5028 &out
	str x1, [x0, #8]                             // 5032 argument p
	mov x2, #1                                   // 5036
	str x2, [x0, #16]                            // 5040 argument len
	str x1, [x0, #24]                            // 5044 argument q
	mov x3, #0                                   // 5048
	str x3, [x0, #32]                            // 5052 argument q_len
	add x28, x28, #22, lsl #12                   // 5056
	add x28, x28, #2336                          // 5060
	bl m_out2                                    // 5064
	sub x28, x28, #22, lsl #12                   // 5068
	sub x28, x28, #2336                          // 5072
	//   return;
	ldr x30, [sp], #16                           // 5076
	ret                                          // 5080
.L5084:
	// ok = p_expand(A, pk);
	add x0, x28, #22, lsl #12                    // 5084
	add x0, x0, #2336                            // 5088 &next frame
	ldr x1, [x28]                                // 5092 io
	str x1, [x0]                                 // 5096 argument io
	add x2, x28, #2, lsl #12                     // 5100
	add x2, x2, #1184                            // 5104 &A
	str x2, [x0, #8]                             // 5108 argument A
	add x3, x28, #96                             // 5112 &pk
	str x3, [x0, #16]                            // 5116 argument rho
	add x28, x28, #22, lsl #12                   // 5120
	add x28, x28, #2336                          // 5124
	bl m_expand                                  // 5128
	sub x28, x28, #22, lsl #12                   // 5132
	sub x28, x28, #2336                          // 5136
	// uint64_t full = p_open_ball(c, sig);
	str x0, [x28, #8]                            // 5140 ok
	add x1, x28, #22, lsl #12                    // 5144
	add x1, x1, #2336                            // 5148 &next frame
	ldr x2, [x28]                                // 5152 io
	str x2, [x1]                                 // 5156 argument io
	add x3, x28, #16, lsl #12                    // 5160
	add x3, x3, #1312                            // 5164 &c
	str x3, [x1, #8]                             // 5168 argument c
	add x4, x28, #2688                           // 5172 &sig
	str x4, [x1, #16]                            // 5176 argument ct
	add x28, x28, #22, lsl #12                   // 5180
	add x28, x28, #2336                          // 5184
	bl m_open_ball                               // 5188
	sub x28, x28, #22, lsl #12                   // 5192
	sub x28, x28, #2336                          // 5196
	// if (ok == 0 || full == 0) {   [full=x0]
	ldr x1, [x28, #8]                            // 5200 ok
	cmp x1, #0                                   // 5204
	cset w1, eq                                  // 5208
	cmp x0, #0                                   // 5212
	cset w0, eq                                  // 5216
	orr w0, w1, w0                               // 5220
	cmp x0, #0                                   // 5224
	b.eq .L5304                                  // 5228
	//   io->reply(io->ctx, out, 1, out, 0);
	add x0, x28, #22, lsl #12                    // 5232
	add x0, x0, #2336                            // 5236 &next frame
	ldr x1, [x28]                                // 5240 io
	str x1, [x0]                                 // 5244 argument io
	add x1, x28, #80                             // 5248 &out
	str x1, [x0, #8]                             // 5252 argument p
	mov x2, #1                                   // 5256
	str x2, [x0, #16]                            // 5260 argument len
	str x1, [x0, #24]                            // 5264 argument q
	mov x3, #0                                   // 5268
	str x3, [x0, #32]                            // 5272 argument q_len
	add x28, x28, #22, lsl #12                   // 5276
	add x28, x28, #2336                          // 5280
	bl m_out2                                    // 5284
	sub x28, x28, #22, lsl #12                   // 5288
	sub x28, x28, #2336                          // 5292
	//   return;
	ldr x30, [sp], #16                           // 5296
	ret                                          // 5300
.L5304:
	// p_shake256_1(pk, 2592, tr, 64);
	add x0, x28, #22, lsl #12                    // 5304
	add x0, x0, #2336                            // 5308 &next frame
	ldr x1, [x28]                                // 5312 io
	str x1, [x0]                                 // 5316 argument io
	add x2, x28, #96                             // 5320 &pk
	str x2, [x0, #8]                             // 5324 argument m0
	mov x3, #2592                                // 5328
	str x3, [x0, #16]                            // 5332 argument m0_len
	add x4, x28, #16, lsl #12                    // 5336
	add x4, x4, #1184                            // 5340 &tr
	str x4, [x0, #24]                            // 5344 argument out
	mov x5, #64                                  // 5348
	str x5, [x0, #32]                            // 5352 argument out_len
	add x28, x28, #22, lsl #12                   // 5356
	add x28, x28, #2336                          // 5360
	bl m_shake256_1                              // 5364
	sub x28, x28, #22, lsl #12                   // 5368
	sub x28, x28, #2336                          // 5372
	// p_shake256_2(tr, 64, msg, msg_len, mu, 64);
	add x0, x28, #22, lsl #12                    // 5376
	add x0, x0, #2336                            // 5380 &next frame
	ldr x1, [x28]                                // 5384 io
	str x1, [x0]                                 // 5388 argument io
	add x2, x28, #16, lsl #12                    // 5392
	add x2, x2, #1184                            // 5396 &tr
	str x2, [x0, #8]                             // 5400 argument m0
	mov x3, #64                                  // 5404
	str x3, [x0, #16]                            // 5408 argument m0_len
	ldr x4, [x28, #24]                           // 5412 msg
	str x4, [x0, #24]                            // 5416 argument m1
	ldr x4, [x28, #32]                           // 5420 msg_len
	str x4, [x0, #32]                            // 5424 argument m1_len
	add x4, x28, #16, lsl #12                    // 5428
	add x4, x4, #1248                            // 5432 &mu
	str x4, [x0, #40]                            // 5436 argument out
	str x3, [x0, #48]                            // 5440 argument out_len
	add x28, x28, #22, lsl #12                   // 5444
	add x28, x28, #2336                          // 5448
	bl m_shake256_2                              // 5452
	sub x28, x28, #22, lsl #12                   // 5456
	sub x28, x28, #2336                          // 5460
	// p_ffrom(524288, z, 1792);
	add x0, x28, #22, lsl #12                    // 5464
	add x0, x0, #2336                            // 5468 &next frame
	ldr x1, [x28]                                // 5472 io
	str x1, [x0]                                 // 5476 argument io
	mov x2, #524288                              // 5480
	str x2, [x0, #8]                             // 5484 argument x
	add x3, x28, #16, lsl #12                    // 5488
	add x3, x3, #2336                            // 5492 &z
	str x3, [x0, #16]                            // 5496 argument a
	mov x4, #1792                                // 5500
	str x4, [x0, #24]                            // 5504 argument a_len
	add x28, x28, #22, lsl #12                   // 5508
	add x28, x28, #2336                          // 5512
	bl m_ffrom                                   // 5516
	sub x28, x28, #22, lsl #12                   // 5520
	sub x28, x28, #2336                          // 5524
	// p_unpack10(t, 2048, pk + 32, 2560);
	add x0, x28, #22, lsl #12                    // 5528
	add x0, x0, #2336                            // 5532 &next frame
	ldr x1, [x28]                                // 5536 io
	str x1, [x0]                                 // 5540 argument io
	add x2, x28, #18, lsl #12                    // 5544
	add x2, x2, #1312                            // 5548 &t
	str x2, [x0, #8]                             // 5552 argument a
	mov x3, #2048                                // 5556
	str x3, [x0, #16]                            // 5560 argument a_len
	add x4, x28, #128                            // 5564 &pk+32
	str x4, [x0, #24]                            // 5568 argument o
	mov x5, #2560                                // 5572
	str x5, [x0, #32]                            // 5576 argument o_len
	add x28, x28, #22, lsl #12                   // 5580
	add x28, x28, #2336                          // 5584
	bl m_unpack10                                // 5588
	sub x28, x28, #22, lsl #12                   // 5592
	sub x28, x28, #2336                          // 5596
	// for (uint64_t n = 0; n < 2048; n++) {
	mov x27, #0                                  // 5600
	add x26, x28, #18, lsl #12                   // 5604
	add x26, x26, #1312                          // 5608 &t
	mov x25, #8192                               // 5612
.L5616:
	//   t[n] = 8192 * t[n];   [n=x27]
	ldr s16, [x26, x27, lsl #2]                  // 5616 t
	mov x0, v16.d[0]                             // 5620
	mul w0, w25, w0                              // 5624
	str w0, [x26, x27, lsl #2]                   // 5628 t
	// }   [n=x27]
	add x27, x27, #1                             // 5632
	cmp x27, #2048                               // 5636
	b.lo .L5616                                  // 5640
	// p_fback(w, A, z, c, t);
	add x0, x28, #22, lsl #12                    // 5644
	add x0, x0, #2336                            // 5648 &next frame
	str x26, [x0, #40]                           // 5652 argument t
	ldr x1, [x28]                                // 5656 io
	str x1, [x0]                                 // 5660 argument io
	add x2, x28, #20, lsl #12                    // 5664
	add x2, x2, #1312                            // 5668 &w
	str x2, [x0, #8]                             // 5672 argument w
	add x3, x28, #2, lsl #12                     // 5676
	add x3, x3, #1184                            // 5680 &A
	str x3, [x0, #16]                            // 5684 argument A
	add x4, x28, #16, lsl #12                    // 5688
	add x4, x4, #2336                            // 5692 &z
	str x4, [x0, #24]                            // 5696 argument z
	add x5, x28, #16, lsl #12                    // 5700
	add x5, x5, #1312                            // 5704 &c
	str x5, [x0, #32]                            // 5708 argument c
	add x28, x28, #22, lsl #12                   // 5712
	add x28, x28, #2336                          // 5716
	bl m_fback                                   // 5720
	sub x28, x28, #22, lsl #12                   // 5724
	sub x28, x28, #2336                          // 5728
	// for (uint64_t n = 0; n < 1024; n++) {
	mov x27, #0                                  // 5732
	mov x26, #2                                  // 5736
	mov x25, #1025                               // 5740
	mov x24, #65024                              // 5744
	movk x24, #7, lsl #16                        // 5748
	mov x23, #16                                 // 5752
	add x22, x28, #1, lsl #12                    // 5756
	add x22, x22, #3232                          // 5760 &h
	add x21, x28, #20, lsl #12                   // 5764
	add x21, x21, #1316                          // 5768 &w+4
	add x20, x28, #22, lsl #12                   // 5772
	add x20, x20, #1312                          // 5776 &b
	add x19, x28, #1, lsl #12                    // 5780
	add x19, x19, #3233                          // 5784 &h+1
	add x17, x28, #20, lsl #12                   // 5788
	add x17, x17, #1312                          // 5792 &w
.L5796:
	//   uint32_t use_hint_r = p_use_hint(h[2 * n], w[2 * n]);   [n=x27]
	mul x0, x26, x27                             // 5796
	ldrb w0, [x22, x0]                           // 5800 h
	mul x1, x26, x27                             // 5804
	ldr w1, [x17, x1, lsl #2]                    // 5808 w
	//     use_hint: uint32_t u = p_top(r);   [r=x1]
	//       top: return (((a + 127) >> 7) * 1025 + 2097152) >> 22;   [a=x1]
	add w2, w1, #127                             // 5812
	lsr w2, w2, #7                               // 5816
	mul w2, w2, w25                              // 5820
	add w2, w2, #512, lsl #12                    // 5824
	lsr w2, w2, #22                              // 5828
	//     use_hint: if (h == 1) {   [h=x0]
	cmp x0, #1                                   // 5832
	b.ne .L5868                                  // 5836
	//       use_hint: if (u * 523776 < r) {   [u=x2 r=x1]
	mul w0, w2, w24                              // 5840
	cmp x0, x1                                   // 5844
	b.hs .L5860                                  // 5848
	//         use_hint: u += 1;   [u=x2]
	add w0, w2, #1                               // 5852
	b .L5864                                     // 5856
.L5860:
	//       use_hint: } else {
	//         use_hint: u += 15;   [u=x2]
	add w0, w2, #15                              // 5860
.L5864:
	mov x2, x0                                   // 5864
.L5868:
	//     use_hint: return u & 15;   [u=x2]
	and w0, w2, #0xf                             // 5868
	//   uint32_t use_hint_r_2 = p_use_hint(h[2 * n + 1], w[2 * n + 1]);   [n=x27]
	mul x1, x26, x27                             // 5872
	ldrb w1, [x19, x1]                           // 5876 h+1
	mul x2, x26, x27                             // 5880
	ldr w2, [x21, x2, lsl #2]                    // 5884 w+4
	//     use_hint: uint32_t u = p_top(r);   [r=x2]
	//       top: return (((a + 127) >> 7) * 1025 + 2097152) >> 22;   [a=x2]
	add w3, w2, #127                             // 5888
	lsr w3, w3, #7                               // 5892
	mul w3, w3, w25                              // 5896
	add w3, w3, #512, lsl #12                    // 5900
	lsr w3, w3, #22                              // 5904
	//     use_hint: if (h == 1) {   [h=x1]
	cmp x1, #1                                   // 5908
	b.ne .L5944                                  // 5912
	//       use_hint: if (u * 523776 < r) {   [u=x3 r=x2]
	mul w1, w3, w24                              // 5916
	cmp x1, x2                                   // 5920
	b.hs .L5936                                  // 5924
	//         use_hint: u += 1;   [u=x3]
	add w1, w3, #1                               // 5928
	b .L5940                                     // 5932
.L5936:
	//       use_hint: } else {
	//         use_hint: u += 15;   [u=x3]
	add w1, w3, #15                              // 5936
.L5940:
	mov x3, x1                                   // 5940
.L5944:
	//     use_hint: return u & 15;   [u=x3]
	and w1, w3, #0xf                             // 5944
	//   b[n] = (uint8_t)(use_hint_r + 16 * use_hint_r_2);   [use_hint_r_2=x1 use_hint_r=x0 n=x27]
	mul w1, w23, w1                              // 5948
	add w0, w0, w1                               // 5952
	strb w0, [x20, x27]                          // 5956 b
	// }   [n=x27]
	add x27, x27, #1                             // 5960
	cmp x27, #1024                               // 5964
	b.lo .L5796                                  // 5968
	// p_shake256_2(mu, 64, b, 1024, tr, 64);
	add x0, x28, #22, lsl #12                    // 5972
	add x0, x0, #2336                            // 5976 &next frame
	str x20, [x0, #24]                           // 5980 argument m1
	ldr x1, [x28]                                // 5984 io
	str x1, [x0]                                 // 5988 argument io
	add x2, x28, #16, lsl #12                    // 5992
	add x2, x2, #1248                            // 5996 &mu
	str x2, [x0, #8]                             // 6000 argument m0
	mov x3, #64                                  // 6004
	str x3, [x0, #16]                            // 6008 argument m0_len
	mov x4, #1024                                // 6012
	str x4, [x0, #32]                            // 6016 argument m1_len
	add x5, x28, #16, lsl #12                    // 6020
	add x5, x5, #1184                            // 6024 &tr
	str x5, [x0, #40]                            // 6028 argument out
	str x3, [x0, #48]                            // 6032 argument out_len
	add x28, x28, #22, lsl #12                   // 6036
	add x28, x28, #2336                          // 6040
	bl m_shake256_2                              // 6044
	sub x28, x28, #22, lsl #12                   // 6048
	sub x28, x28, #2336                          // 6052
	// uint64_t same_r = p_same(tr, 64, sig, 64);
	add x0, x28, #22, lsl #12                    // 6056
	add x0, x0, #2336                            // 6060 &next frame
	ldr x1, [x28]                                // 6064 io
	str x1, [x0]                                 // 6068 argument io
	add x2, x28, #16, lsl #12                    // 6072
	add x2, x2, #1184                            // 6076 &tr
	str x2, [x0, #8]                             // 6080 argument a
	mov x3, #64                                  // 6084
	str x3, [x0, #16]                            // 6088 argument a_len
	add x4, x28, #2688                           // 6092 &sig
	str x4, [x0, #24]                            // 6096 argument b
	str x3, [x0, #32]                            // 6100 argument b_len
	add x28, x28, #22, lsl #12                   // 6104
	add x28, x28, #2336                          // 6108
	bl m_same                                    // 6112
	sub x28, x28, #22, lsl #12                   // 6116
	sub x28, x28, #2336                          // 6120
	// uint8_t same_r_2 = (uint8_t)same_r;   [same_r=x0]
	// out[0] = same_r_2;   [same_r_2=x0]
	strb w0, [x28, #80]                          // 6124 out
	// io->reply(io->ctx, out, 1, out, 0);
	add x0, x28, #22, lsl #12                    // 6128
	add x0, x0, #2336                            // 6132 &next frame
	ldr x1, [x28]                                // 6136 io
	str x1, [x0]                                 // 6140 argument io
	add x1, x28, #80                             // 6144 &out
	str x1, [x0, #8]                             // 6148 argument p
	mov x2, #1                                   // 6152
	str x2, [x0, #16]                            // 6156 argument len
	str x1, [x0, #24]                            // 6160 argument q
	mov x3, #0                                   // 6164
	str x3, [x0, #32]                            // 6168 argument q_len
	add x28, x28, #22, lsl #12                   // 6172
	add x28, x28, #2336                          // 6176
	bl m_out2                                    // 6180
	sub x28, x28, #22, lsl #12                   // 6184
	sub x28, x28, #2336                          // 6188
	mov x0, #0                                   // 6192
	ldr x30, [sp], #16                           // 6196
	ret                                          // 6200
	.fill 4, 1, 0

// same(const uint8_t *a, uint64_t a_len, const uint8_t *b, uint64_t b_len)
// frame of 48 bytes at x28: arguments and saved values from 0
m_same:
	str x30, [sp, #-16]!                         // 6208
	// uint8_t d = 0;
	// for (uint64_t i = 0; i < a_len; i++) {
	mov x0, #0                                   // 6212
	ldr x1, [x28, #16]                           // 6216 a_len
	cmp x1, #0                                   // 6220
	b.ls .L6276                                  // 6224
	mov x27, x0                                  // 6228
	ldr x26, [x28, #8]                           // 6232 a
	ldr x25, [x28, #24]                          // 6236 b
.L6240:
	//   d |= (uint8_t)(a[i] ^ b[i]);   [a=x26 i=x27 b=x25 d=x0]
	ldr b16, [x26, x27]                          // 6240 a
	mov x2, v16.d[0]                             // 6244
	ldr b16, [x25, x27]                          // 6248 b
	mov x3, v16.d[0]                             // 6252
	eor w2, w2, w3                               // 6256
	orr w0, w0, w2                               // 6260
	// }   [i=x27]
	add x27, x27, #1                             // 6264
	cmp x27, x1                                  // 6268
	b.lo .L6240                                  // 6272
.L6276:
	// return (uint8_t)ct_eq32(d, 0);   [d=x0]
	cmp x0, #0                                   // 6276
	cset w0, eq                                  // 6280
	ldr x30, [sp], #16                           // 6284
	ret                                          // 6288
	.fill 12, 1, 0

// fback(uint32_t w[restrict 2048], const uint32_t A[14336], const uint32_t z[1792], const uint32_t c[256], const uint32_t t[2048])
// frame of 8240 bytes at x28: arguments and saved values from 0, y from 48, u from 7216
m_fback:
	str x30, [sp, #-16]!                         // 6304
	eor v0.16b, v0.16b, v0.16b                   // 6308
	add x0, x28, #48                             // 6312 &y
	add x1, x28, #2, lsl #12                     // 6316
	add x1, x1, #48                              // 6320 &next frame
.L6324:
	str q0, [x0]                                 // 6324 zeros
	add x0, x0, #16                              // 6328
	cmp x0, x1                                   // 6332
	b.lo .L6324                                  // 6336
	// p_vcopy(y, 1792, z, 1792);
	ldr x0, [x28]                                // 6340 io
	str x0, [x28, #8240]                         // 6344 argument io
	add x2, x28, #48                             // 6348 &y
	str x2, [x28, #8248]                         // 6352 argument a
	mov x3, #1792                                // 6356
	str x3, [x28, #8256]                         // 6360 argument a_len
	ldr x4, [x28, #24]                           // 6364 z
	str x4, [x28, #8264]                         // 6368 argument b
	str x3, [x28, #8272]                         // 6372 argument b_len
	add x28, x28, #2, lsl #12                    // 6376
	add x28, x28, #48                            // 6380
	bl m_vcopy                                   // 6384
	sub x28, x28, #2, lsl #12                    // 6388
	sub x28, x28, #48                            // 6392
	// for (uint64_t i = 0; i < 7; i++) {
	mov x27, #0                                  // 6396
	ldr x26, [x28]                               // 6400 io
.L6404:
	//   p_forth(y + 256 * i);   [i=x27 io=x26]
	mov x0, #256                                 // 6404
	mul x1, x0, x27                              // 6408
	add x2, x28, #48                             // 6412 &y
	add x1, x2, x1, lsl #2                       // 6416 &y
	str x27, [x28, #24]                          // 6420 i
	str x26, [x28, #8240]                        // 6424 argument io
	str x1, [x28, #8248]                         // 6428 argument a
	add x28, x28, #2, lsl #12                    // 6432
	add x28, x28, #48                            // 6436
	bl m_forth                                   // 6440
	sub x28, x28, #2, lsl #12                    // 6444
	sub x28, x28, #48                            // 6448
	// }
	ldr x0, [x28, #24]                           // 6452 i
	add x27, x0, #1                              // 6456
	ldr x26, [x28]                               // 6460 io
	cmp x27, #7                                  // 6464
	b.lo .L6404                                  // 6468
	// for (uint64_t r = 0; r < 8; r++) {
	mov x27, #0                                  // 6472
	ldr x25, [x28, #40]                          // 6476 t
.L6480:
	//   p_vcopy(u, 256, t + 256 * r, 256);   [r=x27 t=x25 io=x26]
	mov x0, #256                                 // 6480
	mul x1, x0, x27                              // 6484
	add x1, x25, x1, lsl #2                      // 6488
	str x27, [x28, #24]                          // 6492 r
	str x26, [x28, #8240]                        // 6496 argument io
	str x0, [x28, #8256]                         // 6500 argument a_len
	str x1, [x28, #8264]                         // 6504 argument b
	str x0, [x28, #8272]                         // 6508 argument b_len
	add x1, x28, #1, lsl #12                     // 6512
	add x1, x1, #3120                            // 6516 &u
	str x1, [x28, #8248]                         // 6520 argument a
	add x28, x28, #2, lsl #12                    // 6524
	add x28, x28, #48                            // 6528
	bl m_vcopy                                   // 6532
	sub x28, x28, #2, lsl #12                    // 6536
	sub x28, x28, #48                            // 6540
	//   p_forth(u);
	ldr x0, [x28]                                // 6544 io
	str x0, [x28, #8240]                         // 6548 argument io
	add x1, x28, #1, lsl #12                     // 6552
	add x1, x1, #3120                            // 6556 &u
	str x1, [x28, #8248]                         // 6560 argument a
	add x28, x28, #2, lsl #12                    // 6564
	add x28, x28, #48                            // 6568
	bl m_forth                                   // 6572
	sub x28, x28, #2, lsl #12                    // 6576
	sub x28, x28, #48                            // 6580
	//   p_frow(w + 256 * r, A + 1792 * r, y);
	mov x0, #256                                 // 6584
	ldr x1, [x28, #24]                           // 6588 r
	mul x2, x0, x1                               // 6592
	ldr x3, [x28, #8]                            // 6596 w
	add x2, x3, x2, lsl #2                       // 6600
	mov x4, #1792                                // 6604
	mul x5, x4, x1                               // 6608
	ldr x6, [x28, #16]                           // 6612 A
	add x5, x6, x5, lsl #2                       // 6616
	str x2, [x28, #8248]                         // 6620 argument w
	str x5, [x28, #8256]                         // 6624 argument A
	ldr x2, [x28]                                // 6628 io
	str x2, [x28, #8240]                         // 6632 argument io
	add x5, x28, #48                             // 6636 &y
	str x5, [x28, #8264]                         // 6640 argument y
	add x28, x28, #2, lsl #12                    // 6644
	add x28, x28, #48                            // 6648
	bl m_frow                                    // 6652
	sub x28, x28, #2, lsl #12                    // 6656
	sub x28, x28, #48                            // 6660
	//   for (uint64_t j = 0; j < 256; j++) {
	mov x26, #0                                  // 6664
	ldr x27, [x28, #24]                          // 6668 r
	ldr x25, [x28, #8]                           // 6672 w
	ldr x24, [x28, #32]                          // 6676 c
	mov x23, #256                                // 6680
	mov x22, #57345                              // 6684
	movk x22, #127, lsl #16                      // 6688
	mov x21, #57343                              // 6692
	movk x21, #64639, lsl #16                    // 6696
	add x20, x28, #1, lsl #12                    // 6700
	add x20, x20, #3120                          // 6704 &u
	mov x19, #65024                              // 6708
	movk x19, #63, lsl #16                       // 6712
	mov x17, #49154                              // 6716
	movk x17, #255, lsl #16                      // 6720
.L6724:
	//     uint32_t mont_r = p_mont((uint64_t)c[j] * u[j]);   [c=x24 j=x26]
	ldr s16, [x24, x26, lsl #2]                  // 6724 c
	mov x0, v16.d[0]                             // 6728
	ldr s16, [x20, x26, lsl #2]                  // 6732 u
	mov x1, v16.d[0]                             // 6736
	mul x0, x0, x1                               // 6740
	//       mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x0]
	mov w1, w0                                   // 6744
	mul w1, w1, w21                              // 6748
	//       mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x1 p=x0]
	mul x1, x1, x22                              // 6752
	add x0, x0, x1                               // 6756
	lsr x0, x0, #32                              // 6760
	//     uint32_t x = w[256 * r + j] + 16760834 - mont_r;   [r=x27 j=x26 w=x25 mont_r=x0]
	mul x1, x23, x27                             // 6764
	add x1, x1, x26                              // 6768
	ldr s16, [x25, x1, lsl #2]                   // 6772 w
	mov x1, v16.d[0]                             // 6776
	add w1, w1, w17                              // 6780
	sub w0, w1, w0                               // 6784
	//     uint32_t mont_r_2 = p_mont((uint64_t)4193792 * x);   [x=x0]
	mul x0, x19, x0                              // 6788
	//       mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x0]
	mov w1, w0                                   // 6792
	mul w1, w1, w21                              // 6796
	//       mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x1 p=x0]
	mul x1, x1, x22                              // 6800
	add x0, x0, x1                               // 6804
	lsr x0, x0, #32                              // 6808
	//     w[256 * r + j] = mont_r_2;   [r=x27 j=x26 w=x25 mont_r_2=x0]
	mul x1, x23, x27                             // 6812
	add x1, x1, x26                              // 6816
	str w0, [x25, x1, lsl #2]                    // 6820 w
	//   }   [j=x26]
	add x26, x26, #1                             // 6824
	cmp x26, #256                                // 6828
	b.lo .L6724                                  // 6832
	//   p_backward(w + 256 * r);   [r=x27 w=x25]
	mul x0, x23, x27                             // 6836
	add x0, x25, x0, lsl #2                      // 6840
	str x0, [x28, #8248]                         // 6844 argument a
	ldr x0, [x28]                                // 6848 io
	str x0, [x28, #8240]                         // 6852 argument io
	add x28, x28, #2, lsl #12                    // 6856
	add x28, x28, #48                            // 6860
	bl m_backward                                // 6864
	sub x28, x28, #2, lsl #12                    // 6868
	sub x28, x28, #48                            // 6872
	// }
	ldr x0, [x28, #24]                           // 6876 r
	add x27, x0, #1                              // 6880
	ldr x26, [x28]                               // 6884 io
	ldr x25, [x28, #40]                          // 6888 t
	cmp x27, #8                                  // 6892
	b.lo .L6480                                  // 6896
	mov x0, #0                                   // 6900
	ldr x30, [sp], #16                           // 6904
	ret                                          // 6908
	.fill 16, 1, 0

// unpack10(uint32_t *restrict a, uint64_t a_len, const uint8_t *o, uint64_t o_len)
// frame of 48 bytes at x28: arguments and saved values from 0
m_unpack10:
	str x30, [sp, #-16]!                         // 6928
	// for (uint64_t i = 0, i_end = a_len >> 2; i < i_end; i++) {
	ldr x0, [x28, #16]                           // 6932 a_len
	lsr x0, x0, #2                               // 6936
	cmp x0, #0                                   // 6940
	b.ls .L7084                                  // 6944
	mov x27, #0                                  // 6948
	ldr x26, [x28, #8]                           // 6952 a
	ldr x25, [x28, #24]                          // 6956 o
	mov x24, #4                                  // 6960
	mov x23, #5                                  // 6964
.L6968:
	//   uint32_t x = p_load32(o + 5 * i);   [i=x27 o=x25]
	mul x1, x23, x27                             // 6968
	add x1, x25, x1                              // 6972
	//     load32: return s[0] + ((uint32_t)s[1] << 8) + ((uint32_t)s[2] << 16) + ((uint32_t)s[3] << 24);
	ldr s16, [x1]                                // 6976
	mov x1, v16.d[0]                             // 6980
	//   a[4 * i] = x & 0x3ff;   [i=x27 x=x1 a=x26]
	mul x2, x24, x27                             // 6984
	and w3, w1, #0x3ff                           // 6988
	str w3, [x26, x2, lsl #2]                    // 6992 a
	//   a[4 * i + 1] = (x >> 10) & 0x3ff;   [i=x27 x=x1 a=x26]
	mul x2, x24, x27                             // 6996
	lsr w3, w1, #10                              // 7000
	and w3, w3, #0x3ff                           // 7004
	add x4, x26, #4                              // 7008
	str w3, [x4, x2, lsl #2]                     // 7012
	//   a[4 * i + 2] = (x >> 20) & 0x3ff;   [i=x27 x=x1 a=x26]
	mul x2, x24, x27                             // 7016
	lsr w1, w1, #20                              // 7020
	and w1, w1, #0x3ff                           // 7024
	add x3, x26, #8                              // 7028
	str w1, [x3, x2, lsl #2]                     // 7032
	//   uint32_t load32_r = p_load32(o + (5 * i + 1));   [i=x27 o=x25]
	mul x1, x23, x27                             // 7036
	add x2, x25, #1                              // 7040
	add x1, x2, x1                               // 7044
	//     load32: return s[0] + ((uint32_t)s[1] << 8) + ((uint32_t)s[2] << 16) + ((uint32_t)s[3] << 24);
	ldr s16, [x1]                                // 7048
	mov x1, v16.d[0]                             // 7052
	//   a[4 * i + 3] = load32_r >> 22;   [i=x27 load32_r=x1 a=x26]
	mul x2, x24, x27                             // 7056
	lsr w1, w1, #22                              // 7060
	add x3, x26, #12                             // 7064
	str w1, [x3, x2, lsl #2]                     // 7068
	// }   [i=x27 i_end=x0]
	add x27, x27, #1                             // 7072
	cmp x27, x0                                  // 7076
	b.lo .L6968                                  // 7080
.L7084:
	mov x0, #0                                   // 7084
	ldr x30, [sp], #16                           // 7088
	ret                                          // 7092
	.fill 8, 1, 0

// vin(uint32_t lo, uint32_t hi, const uint32_t *a, uint64_t a_len)
// frame of 48 bytes at x28: arguments and saved values from 0
m_vin:
	str x30, [sp, #-16]!                         // 7104
	// uint64_t ok = 1;
	// for (uint64_t i = 0; i < a_len; i++) {
	mov x0, #1                                   // 7108
	ldr x1, [x28, #32]                           // 7112 a_len
	cmp x1, #0                                   // 7116
	b.ls .L7204                                  // 7120
	str x0, [x28]                                // 7124 =1
	mov x27, #0                                  // 7128
	ldr x26, [x28, #8]                           // 7132 lo
	ldr x25, [x28, #16]                          // 7136 hi
	ldr x24, [x28, #24]                          // 7140 a
.L7144:
	//   if (a[i] < lo || hi <= a[i]) {   [a=x24 i=x27 lo=x26 hi=x25]
	ldr w0, [x24, x27, lsl #2]                   // 7144 a
	cmp x0, x26                                  // 7148
	cset w0, lo                                  // 7152
	ldr w2, [x24, x27, lsl #2]                   // 7156 a
	cmp x25, x2                                  // 7160
	cset w2, ls                                  // 7164
	orr w0, w0, w2                               // 7168
	cmp x0, #0                                   // 7172
	b.eq .L7188                                  // 7176
	//     ok = 0;
	mov x0, #0                                   // 7180
	str x0, [x28]                                // 7184 =0
.L7188:
	// }   [i=x27]
	add x27, x27, #1                             // 7188
	cmp x27, x1                                  // 7192
	b.lo .L7144                                  // 7196
	ldr x0, [x28]                                // 7200 ok
.L7204:
	// return ok;
	ldr x30, [sp], #16                           // 7204
	ret                                          // 7208
	.fill 4, 1, 0

// unhint(uint8_t h[restrict 2048], const uint8_t y[83])
// frame of 32 bytes at x28: arguments and saved values from 0
m_unhint:
	str x30, [sp, #-16]!                         // 7216
	// p_bzero(h, 2048);
	ldr x0, [x28]                                // 7220 io
	str x0, [x28, #32]                           // 7224 argument io
	ldr x0, [x28, #8]                            // 7228 h
	str x0, [x28, #40]                           // 7232 argument a
	mov x1, #2048                                // 7236
	str x1, [x28, #48]                           // 7240 argument a_len
	add x28, x28, #32                            // 7244
	bl m_bzero                                   // 7248
	sub x28, x28, #32                            // 7252
	// uint64_t ok = 1;
	// uint64_t a = 0;
	// for (uint64_t i = 0; i < 8; i++) {
	mov x27, #1                                  // 7256
	mov x26, #0                                  // 7260
	mov x25, x26                                 // 7264
	ldr x24, [x28, #8]                           // 7268 h
	ldr x23, [x28, #16]                          // 7272 y
	mov x22, #256                                // 7276
	mov x21, x27                                 // 7280
.L7284:
	//   uint64_t e = y[75 + i];   [y=x23 i=x25]
	add x0, x23, #75                             // 7284
	ldrb w0, [x0, x25]                           // 7288
	//   if (e < a || 75 < e) {   [e=x0 a=x26]
	cmp x0, x26                                  // 7292
	cset w1, lo                                  // 7296
	cmp x0, #75                                  // 7300
	cset w2, hi                                  // 7304
	orr w1, w1, w2                               // 7308
	cmp x1, #0                                   // 7312
	b.eq .L7324                                  // 7316
	//     ok = 0;
	mov x27, #0                                  // 7320
.L7324:
	//   if (ok == 1) {   [ok=x27]
	cmp x27, #1                                  // 7324
	b.ne .L7408                                  // 7328
	//     for (uint64_t j = a, j_end = e; j < j_end; j++) {   [e=x0 a=x26]
	cmp x26, x0                                  // 7332
	b.hs .L7404                                  // 7336
	mov x20, x26                                 // 7340
.L7344:
	//       if (a < j) {   [a=x20 j=x26]
	cmp x20, x26                                 // 7344
	b.hs .L7376                                  // 7348
	//         if (y[j] <= y[j - 1]) {   [y=x23 j=x26]
	ldrb w1, [x23, x26]                          // 7352 y
	sub x2, x26, #1                              // 7356
	ldrb w2, [x23, x2]                           // 7360 y
	cmp x1, x2                                   // 7364
	b.hi .L7376                                  // 7368
	//           ok = 0;
	mov x27, #0                                  // 7372
.L7376:
	//       h[256 * i + y[j]] = 1;   [i=x25 y=x23 j=x26 h=x24]
	mul x1, x22, x25                             // 7376
	ldrb w2, [x23, x26]                          // 7380 y
	add x1, x1, x2                               // 7384
	strb w21, [x24, x1]                          // 7388 h
	//     }   [j=x26 j_end=x0]
	add x26, x26, #1                             // 7392
	cmp x26, x0                                  // 7396
	b.lo .L7344                                  // 7400
.L7404:
	//     a = e;   [e=x0]
	mov x26, x0                                  // 7404
.L7408:
	// }   [i=x25]
	add x25, x25, #1                             // 7408
	cmp x25, #8                                  // 7412
	b.lo .L7284                                  // 7416
	// for (uint64_t j = a; j < 75; j++) {   [a=x26]
	cmp x26, #75                                 // 7420
	b.hs .L7456                                  // 7424
.L7428:
	//   if (y[j] != 0) {   [y=x23 j=x26]
	ldrb w0, [x23, x26]                          // 7428 y
	cmp x0, #0                                   // 7432
	b.eq .L7444                                  // 7436
	//     ok = 0;
	mov x27, #0                                  // 7440
.L7444:
	// }   [j=x26]
	add x26, x26, #1                             // 7444
	cmp x26, #75                                 // 7448
	b.lo .L7428                                  // 7452
.L7456:
	// return ok;
	mov x0, x27                                  // 7456
	ldr x30, [sp], #16                           // 7460
	ret                                          // 7464
	.fill 4, 1, 0

// signing(const mldsa_io *io, uint64_t quick, uint8_t sig[4627], const uint8_t sk[4896], const uint8_t mu[64], const uint8_t rnd[32])
// frame of 73872 bytes at x28: arguments and saved values from 0, rho from 48, seed from 80, A from 144, s from 57488, t from 65680
m_signing:
	str x30, [sp, #-16]!                         // 7472
	eor v0.16b, v0.16b, v0.16b                   // 7476
	add x0, x28, #48                             // 7480 &rho
	add x1, x28, #18, lsl #12                    // 7484
	add x1, x1, #144                             // 7488 &next frame
.L7492:
	str q0, [x0]                                 // 7492 zeros
	add x0, x0, #16                              // 7496
	cmp x0, x1                                   // 7500
	b.lo .L7492                                  // 7504
	// reveal(io, rho, sk, 32);
	mov x27, #0                                  // 7508
	ldr x26, [x28, #24]                          // 7512 sk
	add x25, x28, #48                            // 7516 &rho
.L7520:
	ldr b16, [x26, x27]                          // 7520 sk
	mov x0, v16.d[0]                             // 7524
	strb w0, [x25, x27]                          // 7528 rho
	add x27, x27, #1                             // 7532
	cmp x27, #32                                 // 7536
	b.lo .L7520                                  // 7540
	add x0, x28, #18, lsl #12                    // 7544
	add x0, x0, #144                             // 7548 &next frame
	str x25, [x0, #8]                            // 7552 argument p
	ldr x1, [x28]                                // 7556 io
	str x1, [x0]                                 // 7560 argument io
	mov x2, #32                                  // 7564
	str x2, [x0, #16]                            // 7568 argument len
	mov x3, #1                                   // 7572
	str x3, [x0, #24]                            // 7576 argument word
	add x28, x28, #18, lsl #12                   // 7580
	add x28, x28, #144                           // 7584
	bl m_out1                                    // 7588
	sub x28, x28, #18, lsl #12                   // 7592
	sub x28, x28, #144                           // 7596
	// uint64_t v = 2;
	// uint64_t ok = p_expand(A, rho);
	add x0, x28, #18, lsl #12                    // 7600
	add x0, x0, #144                             // 7604 &next frame
	ldr x1, [x28]                                // 7608 io
	str x1, [x0]                                 // 7612 argument io
	add x2, x28, #144                            // 7616 &A
	str x2, [x0, #8]                             // 7620 argument A
	add x3, x28, #48                             // 7624 &rho
	str x3, [x0, #16]                            // 7628 argument rho
	add x28, x28, #18, lsl #12                   // 7632
	add x28, x28, #144                           // 7636
	bl m_expand                                  // 7640
	sub x28, x28, #18, lsl #12                   // 7644
	sub x28, x28, #144                           // 7648
	// if (ok == 1) {   [ok=x0]
	mov x1, #2                                   // 7652
	cmp x0, #1                                   // 7656
	b.ne .L8292                                  // 7660
	//   p_shake256_3(sk + 32, 32, rnd, 32, mu, 64, seed, 64);
	ldr x0, [x28, #24]                           // 7664 sk
	add x2, x0, #32                              // 7668
	add x3, x28, #18, lsl #12                    // 7672
	add x3, x3, #144                             // 7676 &next frame
	str x2, [x3, #8]                             // 7680 argument m0
	ldr x2, [x28]                                // 7684 io
	str x2, [x3]                                 // 7688 argument io
	mov x4, #32                                  // 7692
	str x4, [x3, #16]                            // 7696 argument m0_len
	ldr x5, [x28, #40]                           // 7700 rnd
	str x5, [x3, #24]                            // 7704 argument m1
	str x4, [x3, #32]                            // 7708 argument m1_len
	ldr x5, [x28, #32]                           // 7712 mu
	str x5, [x3, #40]                            // 7716 argument m2
	mov x6, #64                                  // 7720
	str x6, [x3, #48]                            // 7724 argument m2_len
	add x7, x28, #80                             // 7728 &seed
	str x7, [x3, #56]                            // 7732 argument out
	str x6, [x3, #64]                            // 7736 argument out_len
	add x28, x28, #18, lsl #12                   // 7740
	add x28, x28, #144                           // 7744
	bl m_shake256_3                              // 7748
	sub x28, x28, #18, lsl #12                   // 7752
	sub x28, x28, #144                           // 7756
	//   p_secrets(s, sk + 128);
	ldr x0, [x28, #24]                           // 7760 sk
	add x1, x0, #128                             // 7764
	add x2, x28, #18, lsl #12                    // 7768
	add x2, x2, #144                             // 7772 &next frame
	str x1, [x2, #16]                            // 7776 argument x
	ldr x1, [x28]                                // 7780 io
	str x1, [x2]                                 // 7784 argument io
	add x3, x28, #14, lsl #12                    // 7788
	add x3, x3, #144                             // 7792 &s
	str x3, [x2, #8]                             // 7796 argument s
	add x28, x28, #18, lsl #12                   // 7800
	add x28, x28, #144                           // 7804
	bl m_secrets                                 // 7808
	sub x28, x28, #18, lsl #12                   // 7812
	sub x28, x28, #144                           // 7816
	//   p_unpack13(t, 2048, sk + 1568, 3328);
	ldr x0, [x28, #24]                           // 7820 sk
	add x0, x0, #1568                            // 7824
	add x1, x28, #18, lsl #12                    // 7828
	add x1, x1, #144                             // 7832 &next frame
	str x0, [x1, #24]                            // 7836 argument o
	ldr x0, [x28]                                // 7840 io
	str x0, [x1]                                 // 7844 argument io
	add x2, x28, #16, lsl #12                    // 7848
	add x2, x2, #144                             // 7852 &t
	str x2, [x1, #8]                             // 7856 argument a
	mov x3, #2048                                // 7860
	str x3, [x1, #16]                            // 7864 argument a_len
	mov x4, #3328                                // 7868
	str x4, [x1, #32]                            // 7872 argument o_len
	add x28, x28, #18, lsl #12                   // 7876
	add x28, x28, #144                           // 7880
	bl m_unpack13                                // 7884
	sub x28, x28, #18, lsl #12                   // 7888
	sub x28, x28, #144                           // 7892
	//   p_ffrom(4096, t, 2048);
	add x0, x28, #18, lsl #12                    // 7896
	add x0, x0, #144                             // 7900 &next frame
	ldr x1, [x28]                                // 7904 io
	str x1, [x0]                                 // 7908 argument io
	mov x2, #4096                                // 7912
	str x2, [x0, #8]                             // 7916 argument x
	add x3, x28, #16, lsl #12                    // 7920
	add x3, x3, #144                             // 7924 &t
	str x3, [x0, #16]                            // 7928 argument a
	mov x4, #2048                                // 7932
	str x4, [x0, #24]                            // 7936 argument a_len
	add x28, x28, #18, lsl #12                   // 7940
	add x28, x28, #144                           // 7944
	bl m_ffrom                                   // 7948
	sub x28, x28, #18, lsl #12                   // 7952
	sub x28, x28, #144                           // 7956
	//   p_fntts(t, 2048);
	add x0, x28, #18, lsl #12                    // 7960
	add x0, x0, #144                             // 7964 &next frame
	ldr x1, [x28]                                // 7968 io
	str x1, [x0]                                 // 7972 argument io
	add x2, x28, #16, lsl #12                    // 7976
	add x2, x2, #144                             // 7980 &t
	str x2, [x0, #8]                             // 7984 argument a
	mov x3, #2048                                // 7988
	str x3, [x0, #16]                            // 7992 argument a_len
	add x28, x28, #18, lsl #12                   // 7996
	add x28, x28, #144                           // 8000
	bl m_fntts                                   // 8004
	sub x28, x28, #18, lsl #12                   // 8008
	sub x28, x28, #144                           // 8012
	//   v = 0;
	//   for (uint64_t i = 0; i < 1024; i++) {
	mov x27, #0                                  // 8016
	mov x26, x27                                 // 8020
	ldr x25, [x28]                               // 8024 io
	ldr x24, [x28, #8]                           // 8028 quick
	ldr x23, [x28, #16]                          // 8032 sig
	ldr x22, [x28, #32]                          // 8036 mu
.L8040:
	//     if (v == 0) {   [v=x27]
	cmp x27, #0                                  // 8040
	b.ne .L8276                                  // 8044
	//       if (quick == 1) {   [quick=x24]
	cmp x24, #1                                  // 8048
	b.ne .L8156                                  // 8052
	//         v = p_quick_pass(io, 7 * i, sig, A, s, t, mu, seed);   [i=x26 sig=x23 mu=x22 io=x25]
	mov x0, #7                                   // 8056
	mul x1, x0, x26                              // 8060
	str x26, [x28, #24]                          // 8064 i
	add x2, x28, #18, lsl #12                    // 8068
	add x2, x2, #144                             // 8072 &next frame
	str x25, [x2]                                // 8076 argument io
	str x1, [x2, #8]                             // 8080 argument k
	str x23, [x2, #16]                           // 8084 argument sig
	str x22, [x2, #48]                           // 8088 argument mu
	add x1, x28, #144                            // 8092 &A
	str x1, [x2, #24]                            // 8096 argument A
	add x3, x28, #14, lsl #12                    // 8100
	add x3, x3, #144                             // 8104 &s
	str x3, [x2, #32]                            // 8108 argument s
	add x4, x28, #16, lsl #12                    // 8112
	add x4, x4, #144                             // 8116 &t
	str x4, [x2, #40]                            // 8120 argument t
	add x5, x28, #80                             // 8124 &seed
	str x5, [x2, #56]                            // 8128 argument rho
	add x28, x28, #18, lsl #12                   // 8132
	add x28, x28, #144                           // 8136
	bl m_quick_pass                              // 8140
	sub x28, x28, #18, lsl #12                   // 8144
	sub x28, x28, #144                           // 8148
	b .L8252                                     // 8152
.L8156:
	//       } else {
	//         v = p_quiet_pass(io, 7 * i, sig, A, s, t, mu, seed);   [i=x26 sig=x23 mu=x22 io=x25]
	mov x0, #7                                   // 8156
	mul x1, x0, x26                              // 8160
	str x26, [x28, #24]                          // 8164 i
	add x2, x28, #18, lsl #12                    // 8168
	add x2, x2, #144                             // 8172 &next frame
	str x25, [x2]                                // 8176 argument io
	str x1, [x2, #8]                             // 8180 argument k
	str x23, [x2, #16]                           // 8184 argument sig
	str x22, [x2, #48]                           // 8188 argument mu
	add x1, x28, #144                            // 8192 &A
	str x1, [x2, #24]                            // 8196 argument A
	add x3, x28, #14, lsl #12                    // 8200
	add x3, x3, #144                             // 8204 &s
	str x3, [x2, #32]                            // 8208 argument s
	add x4, x28, #16, lsl #12                    // 8212
	add x4, x4, #144                             // 8216 &t
	str x4, [x2, #40]                            // 8220 argument t
	add x5, x28, #80                             // 8224 &seed
	str x5, [x2, #56]                            // 8228 argument rho
	add x28, x28, #18, lsl #12                   // 8232
	add x28, x28, #144                           // 8236
	bl m_quiet_pass                              // 8240
	sub x28, x28, #18, lsl #12                   // 8244
	sub x28, x28, #144                           // 8248
.L8252:
	ldr x25, [x28]                               // 8252 io
	ldr x24, [x28, #8]                           // 8256 quick
	mov x27, x0                                  // 8260
	ldr x23, [x28, #16]                          // 8264 sig
	ldr x22, [x28, #32]                          // 8268 mu
	ldr x26, [x28, #24]                          // 8272 i
.L8276:
	//   }   [i=x26]
	add x26, x26, #1                             // 8276
	cmp x26, #1024                               // 8280
	b.lo .L8040                                  // 8284
	mov x1, x27                                  // 8288
.L8292:
	// return v & 1;   [v=x1]
	and x0, x1, #0x1                             // 8292
	ldr x30, [sp], #16                           // 8296
	ret                                          // 8300
	.fill 16, 1, 0

// quiet_pass(const mldsa_io *io, uint64_t k, uint8_t sig[4627], const uint32_t A[14336], const uint32_t s[2048], const uint32_t t[2048], const uint8_t mu[64], const uint8_t rho[64])
// frame of 26768 bytes at x28: arguments and saved values from 0, scratch from 64, ct from 80, c from 144, z from 1168, w from 8336, h from 16528, p from 18576
m_quiet_pass:
	str x30, [sp, #-16]!                         // 8320
	eor v0.16b, v0.16b, v0.16b                   // 8324
	add x0, x28, #64                             // 8328 &scratch
	add x1, x28, #6, lsl #12                     // 8332
	add x1, x1, #2192                            // 8336 &next frame
.L8340:
	str q0, [x0]                                 // 8340 zeros
	add x0, x0, #16                              // 8344
	cmp x0, x1                                   // 8348
	b.lo .L8340                                  // 8352
	// p_commit_to(k, ct, z, w, A, mu, rho);
	ldr x0, [x28]                                // 8356 io
	str x0, [x28, #26768]                        // 8360 argument io
	ldr x2, [x28, #8]                            // 8364 k
	str x2, [x28, #26776]                        // 8368 argument k
	add x2, x28, #80                             // 8372 &ct
	str x2, [x28, #26784]                        // 8376 argument ct
	add x3, x28, #1168                           // 8380 &z
	str x3, [x28, #26792]                        // 8384 argument y
	add x4, x28, #2, lsl #12                     // 8388
	add x4, x4, #144                             // 8392 &w
	str x4, [x28, #26800]                        // 8396 argument w
	ldr x5, [x28, #24]                           // 8400 A
	str x5, [x28, #26808]                        // 8404 argument A
	ldr x5, [x28, #48]                           // 8408 mu
	str x5, [x28, #26816]                        // 8412 argument mu
	ldr x5, [x28, #56]                           // 8416 rho
	str x5, [x28, #26824]                        // 8420 argument rho
	add x28, x28, #6, lsl #12                    // 8424
	add x28, x28, #2192                          // 8428
	bl m_commit_to                               // 8432
	sub x28, x28, #6, lsl #12                    // 8436
	sub x28, x28, #2192                          // 8440
	// uint32_t full = p_hidden_ball(c, ct);
	ldr x0, [x28]                                // 8444 io
	str x0, [x28, #26768]                        // 8448 argument io
	add x1, x28, #144                            // 8452 &c
	str x1, [x28, #26776]                        // 8456 argument c
	add x2, x28, #80                             // 8460 &ct
	str x2, [x28, #26784]                        // 8464 argument ct
	add x28, x28, #6, lsl #12                    // 8468
	add x28, x28, #2192                          // 8472
	bl m_hidden_ball                             // 8476
	sub x28, x28, #6, lsl #12                    // 8480
	sub x28, x28, #2192                          // 8484
	// uint32_t f = p_lows_joint(w, p, s, c);
	str x0, [x28, #8]                            // 8488 full
	ldr x1, [x28]                                // 8492 io
	str x1, [x28, #26768]                        // 8496 argument io
	add x2, x28, #2, lsl #12                     // 8500
	add x2, x2, #144                             // 8504 &w
	str x2, [x28, #26776]                        // 8508 argument w
	add x3, x28, #4, lsl #12                     // 8512
	add x3, x3, #2192                            // 8516 &p
	str x3, [x28, #26784]                        // 8520 argument v
	ldr x4, [x28, #32]                           // 8524 s
	str x4, [x28, #26792]                        // 8528 argument s
	add x4, x28, #144                            // 8532 &c
	str x4, [x28, #26800]                        // 8536 argument c
	add x28, x28, #6, lsl #12                    // 8540
	add x28, x28, #2192                          // 8544
	bl m_lows_joint                              // 8548
	sub x28, x28, #6, lsl #12                    // 8552
	sub x28, x28, #2192                          // 8556
	// uint32_t g = p_answer_joint(z, p);
	str x0, [x28, #24]                           // 8560 f
	ldr x1, [x28]                                // 8564 io
	str x1, [x28, #26768]                        // 8568 argument io
	add x2, x28, #1168                           // 8572 &z
	str x2, [x28, #26776]                        // 8576 argument z
	add x3, x28, #4, lsl #12                     // 8580
	add x3, x3, #2192                            // 8584 &p
	str x3, [x28, #26784]                        // 8588 argument v
	add x28, x28, #6, lsl #12                    // 8592
	add x28, x28, #2192                          // 8596
	bl m_answer_joint                            // 8600
	sub x28, x28, #6, lsl #12                    // 8604
	sub x28, x28, #2192                          // 8608
	// uint32_t e = p_hinted(h, w, t, c);
	str x0, [x28, #32]                           // 8612 g
	ldr x1, [x28]                                // 8616 io
	str x1, [x28, #26768]                        // 8620 argument io
	add x2, x28, #4, lsl #12                     // 8624
	add x2, x2, #144                             // 8628 &h
	str x2, [x28, #26776]                        // 8632 argument h
	add x3, x28, #2, lsl #12                     // 8636
	add x3, x3, #144                             // 8640 &w
	str x3, [x28, #26784]                        // 8644 argument r
	ldr x4, [x28, #40]                           // 8648 t
	str x4, [x28, #26792]                        // 8652 argument t
	add x4, x28, #144                            // 8656 &c
	str x4, [x28, #26800]                        // 8660 argument c
	add x28, x28, #6, lsl #12                    // 8664
	add x28, x28, #2192                          // 8668
	bl m_hinted                                  // 8672
	sub x28, x28, #6, lsl #12                    // 8676
	sub x28, x28, #2192                          // 8680
	// uint32_t u = (full & (1 - (f | g | e))) + 2 * (1 - full);   [e=x0]
	ldr x1, [x28, #24]                           // 8684 f
	ldr x2, [x28, #32]                           // 8688 g
	orr w1, w1, w2                               // 8692
	orr w0, w1, w0                               // 8696
	mov x1, #1                                   // 8700
	sub w0, w1, w0                               // 8704
	ldr x2, [x28, #8]                            // 8708 full
	and w0, w2, w0                               // 8712
	sub w2, w1, w2                               // 8716
	mov x3, #2                                   // 8720
	mul w2, w3, w2                               // 8724
	add w0, w0, w2                               // 8728
	// uint64_t v = (uint64_t)reveal64(io, u);   [u=x0]
	str x0, [x28, #64]                           // 8732 scratch
	ldr x0, [x28]                                // 8736 io
	str x0, [x28, #26768]                        // 8740 argument io
	add x2, x28, #64                             // 8744 &scratch
	str x2, [x28, #26776]                        // 8748 argument p
	mov x4, #8                                   // 8752
	str x4, [x28, #26784]                        // 8756 argument len
	str x4, [x28, #26792]                        // 8760 argument word
	add x28, x28, #6, lsl #12                    // 8764
	add x28, x28, #2192                          // 8768
	bl m_out1                                    // 8772
	sub x28, x28, #6, lsl #12                    // 8776
	sub x28, x28, #2192                          // 8780
	ldr x0, [x28, #64]                           // 8784 scratch
	// if (v == 1) {   [v=x0]
	cmp x0, #1                                   // 8788
	b.ne .L8944                                  // 8792
	//   reveal(io, sig, ct, 64);
	mov x27, #0                                  // 8796
	ldr x26, [x28, #16]                          // 8800 sig
	add x25, x28, #80                            // 8804 &ct
.L8808:
	ldr b16, [x25, x27]                          // 8808 ct
	mov x1, v16.d[0]                             // 8812
	strb w1, [x26, x27]                          // 8816 sig
	add x27, x27, #1                             // 8820
	cmp x27, #64                                 // 8824
	b.lo .L8808                                  // 8828
	str x0, [x28, #8]                            // 8832 v
	str x26, [x28, #26776]                       // 8836 argument p
	ldr x1, [x28]                                // 8840 io
	str x1, [x28, #26768]                        // 8844 argument io
	mov x2, #64                                  // 8848
	str x2, [x28, #26784]                        // 8852 argument len
	mov x3, #1                                   // 8856
	str x3, [x28, #26792]                        // 8860 argument word
	add x28, x28, #6, lsl #12                    // 8864
	add x28, x28, #2192                          // 8868
	bl m_out1                                    // 8872
	sub x28, x28, #6, lsl #12                    // 8876
	sub x28, x28, #2192                          // 8880
	//   p_finish(io, sig, z, h);
	ldr x0, [x28]                                // 8884 io
	str x0, [x28, #26768]                        // 8888 argument io
	ldr x0, [x28, #16]                           // 8892 sig
	str x0, [x28, #26776]                        // 8896 argument sig
	add x0, x28, #1168                           // 8900 &z
	str x0, [x28, #26784]                        // 8904 argument z
	add x1, x28, #4, lsl #12                     // 8908
	add x1, x1, #144                             // 8912 &h
	str x1, [x28, #26792]                        // 8916 argument h
	add x28, x28, #6, lsl #12                    // 8920
	add x28, x28, #2192                          // 8924
	bl m_finish                                  // 8928
	sub x28, x28, #6, lsl #12                    // 8932
	sub x28, x28, #2192                          // 8936
	ldr x0, [x28, #8]                            // 8940 v
.L8944:
	// return v;
	ldr x30, [sp], #16                           // 8944
	ret                                          // 8948
	.fill 8, 1, 0

// hidden_ball(uint32_t c[restrict 256], const uint8_t ct[64])
// frame of 1584 bytes at x28: arguments and saved values from 0, s from 48, pos from 432, d from 560, r from 1072
m_hidden_ball:
	str x30, [sp, #-16]!                         // 8960
	eor v0.16b, v0.16b, v0.16b                   // 8964
	add x0, x28, #48                             // 8968 &s
	add x1, x28, #1584                           // 8972 &next frame
.L8976:
	str q0, [x0]                                 // 8976 zeros
	add x0, x0, #16                              // 8980
	cmp x0, x1                                   // 8984
	b.lo .L8976                                  // 8988
	// p_shake256_1(ct, 64, s, 384);
	ldr x0, [x28]                                // 8992 io
	str x0, [x28, #1584]                         // 8996 argument io
	ldr x2, [x28, #16]                           // 9000 ct
	str x2, [x28, #1592]                         // 9004 argument m0
	mov x2, #64                                  // 9008
	str x2, [x28, #1600]                         // 9012 argument m0_len
	add x3, x28, #48                             // 9016 &s
	str x3, [x28, #1608]                         // 9020 argument out
	mov x4, #384                                 // 9024
	str x4, [x28, #1616]                         // 9028 argument out_len
	add x28, x28, #1584                          // 9032
	bl m_shake256_1                              // 9036
	sub x28, x28, #1584                          // 9040
	// for (uint64_t k = 0; k < 256; k++) {
	mov x27, #0                                  // 9044
	add x26, x28, #1072                          // 9048 &r
.L9052:
	//   r[k] = (uint16_t)k;   [k=x27]
	strh w27, [x26, x27, lsl #1]                 // 9052 r
	// }   [k=x27]
	add x27, x27, #1                             // 9056
	cmp x27, #256                                // 9060
	b.lo .L9052                                  // 9064
	// p_fplaces(pos, s, r);
	str x26, [x28, #1608]                        // 9068 argument r
	ldr x0, [x28]                                // 9072 io
	str x0, [x28, #1584]                         // 9076 argument io
	add x1, x28, #432                            // 9080 &pos
	str x1, [x28, #1592]                         // 9084 argument pos
	add x2, x28, #48                             // 9088 &s
	str x2, [x28, #1600]                         // 9092 argument s
	add x28, x28, #1584                          // 9096
	bl m_fplaces                                 // 9100
	sub x28, x28, #1584                          // 9104
	// uint64_t signs = p_load64(s);
	//   load64: uint32_t load32_r = p_load32(s);
	//   load64: uint32_t load32_r_2 = p_load32(s + 4);
	//   load64: return load32_r + ((uint64_t)load32_r_2 << 32);
	ldr x0, [x28, #48]                           // 9108 s
	// for (uint64_t i = 0; i < 60; i++) {
	str x0, [x28, #16]                           // 9112 signs
	mov x27, #0                                  // 9116
	ldr x26, [x28]                               // 9120 io
.L9124:
	//   uint16_t j = pos[i];   [i=x27]
	add x0, x28, #432                            // 9124 &pos
	ldr h16, [x0, x27, lsl #1]                   // 9128 pos
	mov x1, v16.d[0]                             // 9132
	//   uint16_t pick16_r = p_pick16(j, d, r);   [io=x26 j=x1]
	str x1, [x28, #24]                           // 9136 j
	str x27, [x28, #32]                          // 9140 i
	str x26, [x28, #1584]                        // 9144 argument io
	str x1, [x28, #1592]                         // 9148 argument j
	add x2, x28, #560                            // 9152 &d
	str x2, [x28, #1600]                         // 9156 argument d
	add x3, x28, #1072                           // 9160 &r
	str x3, [x28, #1608]                         // 9164 argument r
	add x28, x28, #1584                          // 9168
	bl m_pick16                                  // 9172
	sub x28, x28, #1584                          // 9176
	//   d[196 + i] = pick16_r;   [pick16_r=x0]
	add x1, x28, #952                            // 9180 &d+392
	ldr x2, [x28, #32]                           // 9184 i
	strh w0, [x1, x2, lsl #1]                    // 9188 d+392
	//   p_put16(j, (uint16_t)(1 + ((signs >> i) & 1)), d, r);   [i=x2]
	ldr x0, [x28, #16]                           // 9192 signs
	lsr x3, x0, x2                               // 9196
	and x3, x3, #0x1                             // 9200
	add x3, x3, #1                               // 9204
	str x3, [x28, #1600]                         // 9208 argument v
	ldr x3, [x28]                                // 9212 io
	str x3, [x28, #1584]                         // 9216 argument io
	ldr x4, [x28, #24]                           // 9220 j
	str x4, [x28, #1592]                         // 9224 argument j
	add x4, x28, #560                            // 9228 &d
	str x4, [x28, #1608]                         // 9232 argument d
	add x5, x28, #1072                           // 9236 &r
	str x5, [x28, #1616]                         // 9240 argument r
	add x28, x28, #1584                          // 9244
	bl m_put16                                   // 9248
	sub x28, x28, #1584                          // 9252
	// }
	ldr x0, [x28, #32]                           // 9256 i
	add x27, x0, #1                              // 9260
	ldr x26, [x28]                               // 9264 io
	cmp x27, #60                                 // 9268
	b.lo .L9124                                  // 9272
	// for (uint64_t k = 0; k < 256; k++) {
	mov x27, #0                                  // 9276
	ldr x25, [x28, #8]                           // 9280 c
	add x24, x28, #560                           // 9284 &d
	mov x23, #57344                              // 9288
	movk x23, #127, lsl #16                      // 9292
.L9296:
	//   c[k] = (d[k] & 1) + (uint32_t)8380416 * (d[k] >> 1);   [k=x27 c=x25]
	ldr h16, [x24, x27, lsl #1]                  // 9296 d
	mov x0, v16.d[0]                             // 9300
	and w0, w0, #0x1                             // 9304
	ldr h16, [x24, x27, lsl #1]                  // 9308 d
	mov x1, v16.d[0]                             // 9312
	lsr w1, w1, #1                               // 9316
	mul w1, w23, w1                              // 9320
	add w0, w0, w1                               // 9324
	str w0, [x25, x27, lsl #2]                   // 9328 c
	// }   [k=x27]
	add x27, x27, #1                             // 9332
	cmp x27, #256                                // 9336
	b.lo .L9296                                  // 9340
	// p_fntt(c);   [c=x25 io=x26]
	str x26, [x28, #1584]                        // 9344 argument io
	str x25, [x28, #1592]                        // 9348 argument a
	add x28, x28, #1584                          // 9352
	bl m_fntt                                    // 9356
	sub x28, x28, #1584                          // 9360
	// return (uint32_t)1 - (pos[59] >> 8);
	ldr h16, [x28, #550]                         // 9364 pos+118
	mov x0, v16.d[0]                             // 9368
	lsr w0, w0, #8                               // 9372
	mov x1, #1                                   // 9376
	sub w0, w1, w0                               // 9380
	ldr x30, [sp], #16                           // 9384
	ret                                          // 9388
	.fill 16, 1, 0

// put16(uint16_t j, uint16_t v, uint16_t d[restrict 256], const uint16_t r[256])
// frame of 48 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_put16:
	str x30, [sp, #-16]!                         // 9408
	// for (uint64_t k = 0; k < 256; k++) {
	//   d[k] ^= (uint16_t)((d[k] ^ v) & ((uint16_t)((r[k] ^ j) - 1) >> 9));
	// }
	ldr x0, [x28, #16]                           // 9412 v
	mov x1, #1                                   // 9416
	movk x1, #1, lsl #16                         // 9420
	mul w0, w0, w1                               // 9424
	dup v0.4s, w0                                // 9428
	ldr x0, [x28, #8]                            // 9432 j
	mul w0, w0, w1                               // 9436
	dup v1.4s, w0                                // 9440
	dup v2.4s, w1                                // 9444
	mov x27, #0                                  // 9448
	ldr x26, [x28, #24]                          // 9452 d
	ldr x25, [x28, #32]                          // 9456 r
.L9460:
	add x0, x26, x27, lsl #1                     // 9460
	ldr q3, [x0]                                 // 9464
	add x0, x26, x27, lsl #1                     // 9468
	ldr q4, [x0]                                 // 9472
	eor v4.16b, v4.16b, v0.16b                   // 9476
	add x0, x25, x27, lsl #1                     // 9480
	ldr q5, [x0]                                 // 9484
	eor v5.16b, v5.16b, v1.16b                   // 9488
	sub v5.8h, v5.8h, v2.8h                      // 9492
	ushr v5.8h, v5.8h, #9                        // 9496
	and v4.16b, v4.16b, v5.16b                   // 9500
	eor v3.16b, v3.16b, v4.16b                   // 9504
	add x0, x26, x27, lsl #1                     // 9508
	str q3, [x0]                                 // 9512
	add x27, x27, #8                             // 9516
	cmp x27, #256                                // 9520
	b.lo .L9460                                  // 9524
	mov x0, #0                                   // 9528
	ldr x30, [sp], #16                           // 9532
	ret                                          // 9536
	.fill 12, 1, 0

// pick16(uint16_t j, const uint16_t d[256], const uint16_t r[256])
// frame of 48 bytes at x28: arguments and saved values from 0, scratch from 32; loops work on 128 bits at a time
m_pick16:
	str x30, [sp, #-16]!                         // 9552
	// uint16_t old = 0;
	// for (uint64_t k = 0; k < 256; k++) {
	//   old += (uint16_t)(d[k] & ((uint16_t)((r[k] ^ j) - 1) >> 9));
	// }
	// return old;
	eor v0.16b, v0.16b, v0.16b                   // 9556
	add x0, x28, #32                             // 9560 &scratch
	add x1, x28, #48                             // 9564 &next frame
.L9568:
	str q0, [x0]                                 // 9568 zeros
	add x0, x0, #16                              // 9572
	cmp x0, x1                                   // 9576
	b.lo .L9568                                  // 9580
	ldr x0, [x28, #8]                            // 9584 j
	mov x2, #1                                   // 9588
	movk x2, #1, lsl #16                         // 9592
	mul w0, w0, w2                               // 9596
	dup v1.4s, w0                                // 9600
	dup v2.4s, w2                                // 9604
	mov x27, #0                                  // 9608
	ldr x26, [x28, #16]                          // 9612 d
	ldr x25, [x28, #24]                          // 9616 r
.L9620:
	add x0, x26, x27, lsl #1                     // 9620
	ldr q3, [x0]                                 // 9624
	add x0, x25, x27, lsl #1                     // 9628
	ldr q4, [x0]                                 // 9632
	eor v4.16b, v4.16b, v1.16b                   // 9636
	sub v4.8h, v4.8h, v2.8h                      // 9640
	ushr v4.8h, v4.8h, #9                        // 9644
	and v3.16b, v3.16b, v4.16b                   // 9648
	add v0.8h, v0.8h, v3.8h                      // 9652
	add x27, x27, #8                             // 9656
	cmp x27, #256                                // 9660
	b.lo .L9620                                  // 9664
	str q0, [x28, #32]                           // 9668 scratch
	ldr h16, [x28, #32]                          // 9672 scratch
	mov x0, v16.d[0]                             // 9676
	add x0, x0, #0                               // 9680
	ldr h16, [x28, #34]                          // 9684 scratch+2
	mov x1, v16.d[0]                             // 9688
	add x0, x0, x1                               // 9692
	ldr h16, [x28, #36]                          // 9696 scratch+4
	mov x1, v16.d[0]                             // 9700
	add x0, x0, x1                               // 9704
	ldr h16, [x28, #38]                          // 9708 scratch+6
	mov x1, v16.d[0]                             // 9712
	add x0, x0, x1                               // 9716
	ldr h16, [x28, #40]                          // 9720 scratch+8
	mov x1, v16.d[0]                             // 9724
	add x0, x0, x1                               // 9728
	ldr h16, [x28, #42]                          // 9732 scratch+10
	mov x1, v16.d[0]                             // 9736
	add x0, x0, x1                               // 9740
	ldr h16, [x28, #44]                          // 9744 scratch+12
	mov x1, v16.d[0]                             // 9748
	add x0, x0, x1                               // 9752
	ldr h16, [x28, #46]                          // 9756 scratch+14
	mov x1, v16.d[0]                             // 9760
	add x0, x0, x1                               // 9764
	uxth w0, w0                                  // 9768
	ldr x30, [sp], #16                           // 9772
	ret                                          // 9776
	.fill 12, 1, 0

// fplaces(uint16_t pos[restrict 64], const uint8_t s[384], const uint16_t r[256])
// frame of 64 bytes at x28: arguments and saved values from 0
m_fplaces:
	str x30, [sp, #-16]!                         // 9792
	// for (uint64_t k = 0; k < 64; k++) {
	mov x27, #0                                  // 9796
	ldr x26, [x28, #8]                           // 9800 pos
	mov x25, #256                                // 9804
.L9808:
	//   pos[k] = 256;   [pos=x26 k=x27]
	strh w25, [x26, x27, lsl #1]                 // 9808 pos
	// }   [k=x27]
	add x27, x27, #1                             // 9812
	cmp x27, #64                                 // 9816
	b.lo .L9808                                  // 9820
	// uint16_t n = 0;
	// for (uint64_t t = 8; t < 384; t++) {
	mov x27, #0                                  // 9824
	mov x25, #8                                  // 9828
	ldr x24, [x28]                               // 9832 io
	ldr x23, [x28, #16]                          // 9836 s
	ldr x22, [x28, #24]                          // 9840 r
.L9844:
	//   uint16_t j = s[t];   [s=x23 t=x25]
	ldr b16, [x23, x25]                          // 9844 s
	mov x0, v16.d[0]                             // 9848
	//   uint16_t take = (uint16_t)(ct_lt32(n, 60) & ct_le32(j, (uint16_t)(n + 196)));   [n=x27 j=x0]
	cmp x27, #60                                 // 9852
	cset w1, lo                                  // 9856
	add w2, w27, #196                            // 9860
	cmp x0, x2                                   // 9864
	cset w2, ls                                  // 9868
	and w1, w1, w2                               // 9872
	//   p_take16((uint16_t)(n + (uint16_t)((uint32_t)64 * (uint16_t)(1 - take))), (uint16_t)(256 - j), pos, r);   [take=x1 n=x27 j=x0 pos=x26 r=x22 io=x24]
	mov x2, #1                                   // 9876
	sub w3, w2, w1                               // 9880
	mov x4, #64                                  // 9884
	mul w3, w4, w3                               // 9888
	add w3, w27, w3                              // 9892
	mov x5, #256                                 // 9896
	sub w0, w5, w0                               // 9900
	str x1, [x28, #32]                           // 9904 take
	str x25, [x28, #40]                          // 9908 t
	str x27, [x28, #48]                          // 9912 n
	str x24, [x28, #64]                          // 9916 argument io
	str x3, [x28, #72]                           // 9920 argument j
	str x0, [x28, #80]                           // 9924 argument d
	str x26, [x28, #88]                          // 9928 argument p
	str x22, [x28, #96]                          // 9932 argument r
	add x28, x28, #64                            // 9936
	bl m_take16                                  // 9940
	sub x28, x28, #64                            // 9944
	//   n += take;
	ldr x0, [x28, #48]                           // 9948 n
	ldr x1, [x28, #32]                           // 9952 take
	add w27, w0, w1                              // 9956
	// }
	ldr x0, [x28, #40]                           // 9960 t
	add x25, x0, #1                              // 9964
	ldr x24, [x28]                               // 9968 io
	ldr x26, [x28, #8]                           // 9972 pos
	ldr x23, [x28, #16]                          // 9976 s
	ldr x22, [x28, #24]                          // 9980 r
	cmp x25, #384                                // 9984
	b.lo .L9844                                  // 9988
	mov x0, #0                                   // 9992
	ldr x30, [sp], #16                           // 9996
	ret                                          // 10000
	.fill 12, 1, 0

// take16(uint16_t j, uint16_t d, uint16_t p[restrict 64], const uint16_t r[64])
// frame of 48 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_take16:
	str x30, [sp, #-16]!                         // 10016
	// for (uint64_t k = 0; k < 64; k++) {
	//   p[k] -= (uint16_t)(d & ((uint16_t)((r[k] ^ j) - 1) >> 7));
	// }
	ldr x0, [x28, #16]                           // 10020 d
	mov x1, #1                                   // 10024
	movk x1, #1, lsl #16                         // 10028
	mul w0, w0, w1                               // 10032
	dup v0.4s, w0                                // 10036
	ldr x0, [x28, #8]                            // 10040 j
	mul w0, w0, w1                               // 10044
	dup v1.4s, w0                                // 10048
	dup v2.4s, w1                                // 10052
	mov x27, #0                                  // 10056
	ldr x26, [x28, #24]                          // 10060 p
	ldr x25, [x28, #32]                          // 10064 r
.L10068:
	add x0, x26, x27, lsl #1                     // 10068
	ldr q3, [x0]                                 // 10072
	add x0, x25, x27, lsl #1                     // 10076
	ldr q4, [x0]                                 // 10080
	eor v4.16b, v4.16b, v1.16b                   // 10084
	sub v4.8h, v4.8h, v2.8h                      // 10088
	ushr v4.8h, v4.8h, #7                        // 10092
	and v4.16b, v0.16b, v4.16b                   // 10096
	sub v3.8h, v3.8h, v4.8h                      // 10100
	add x0, x26, x27, lsl #1                     // 10104
	str q3, [x0]                                 // 10108
	add x27, x27, #8                             // 10112
	cmp x27, #64                                 // 10116
	b.lo .L10068                                 // 10120
	mov x0, #0                                   // 10124
	ldr x30, [sp], #16                           // 10128
	ret                                          // 10132
	.fill 8, 1, 0

// quick_pass(const mldsa_io *io, uint64_t k, uint8_t sig[4627], const uint32_t A[14336], const uint32_t s[2048], const uint32_t t[2048], const uint8_t mu[64], const uint8_t rho[64])
// frame of 26768 bytes at x28: arguments and saved values from 0, scratch from 64, ct from 80, c from 144, z from 1168, w from 8336, h from 16528, p from 18576
m_quick_pass:
	str x30, [sp, #-16]!                         // 10144
	eor v0.16b, v0.16b, v0.16b                   // 10148
	add x0, x28, #64                             // 10152 &scratch
	add x1, x28, #6, lsl #12                     // 10156
	add x1, x1, #2192                            // 10160 &next frame
.L10164:
	str q0, [x0]                                 // 10164 zeros
	add x0, x0, #16                              // 10168
	cmp x0, x1                                   // 10172
	b.lo .L10164                                 // 10176
	// p_commit_to(k, ct, z, w, A, mu, rho);
	ldr x0, [x28]                                // 10180 io
	str x0, [x28, #26768]                        // 10184 argument io
	ldr x2, [x28, #8]                            // 10188 k
	str x2, [x28, #26776]                        // 10192 argument k
	add x2, x28, #80                             // 10196 &ct
	str x2, [x28, #26784]                        // 10200 argument ct
	add x3, x28, #1168                           // 10204 &z
	str x3, [x28, #26792]                        // 10208 argument y
	add x4, x28, #2, lsl #12                     // 10212
	add x4, x4, #144                             // 10216 &w
	str x4, [x28, #26800]                        // 10220 argument w
	ldr x5, [x28, #24]                           // 10224 A
	str x5, [x28, #26808]                        // 10228 argument A
	ldr x5, [x28, #48]                           // 10232 mu
	str x5, [x28, #26816]                        // 10236 argument mu
	ldr x5, [x28, #56]                           // 10240 rho
	str x5, [x28, #26824]                        // 10244 argument rho
	add x28, x28, #6, lsl #12                    // 10248
	add x28, x28, #2192                          // 10252
	bl m_commit_to                               // 10256
	sub x28, x28, #6, lsl #12                    // 10260
	sub x28, x28, #2192                          // 10264
	// reveal(io, sig, ct, 64);
	mov x27, #0                                  // 10268
	ldr x26, [x28, #16]                          // 10272 sig
	add x25, x28, #80                            // 10276 &ct
.L10280:
	ldr b16, [x25, x27]                          // 10280 ct
	mov x0, v16.d[0]                             // 10284
	strb w0, [x26, x27]                          // 10288 sig
	add x27, x27, #1                             // 10292
	cmp x27, #64                                 // 10296
	b.lo .L10280                                 // 10300
	str x26, [x28, #26776]                       // 10304 argument p
	ldr x0, [x28]                                // 10308 io
	str x0, [x28, #26768]                        // 10312 argument io
	mov x1, #64                                  // 10316
	str x1, [x28, #26784]                        // 10320 argument len
	mov x2, #1                                   // 10324
	str x2, [x28, #26792]                        // 10328 argument word
	add x28, x28, #6, lsl #12                    // 10332
	add x28, x28, #2192                          // 10336
	bl m_out1                                    // 10340
	sub x28, x28, #6, lsl #12                    // 10344
	sub x28, x28, #2192                          // 10348
	// uint64_t v = 2;
	// uint64_t full = p_open_ball(c, sig);
	ldr x0, [x28]                                // 10352 io
	str x0, [x28, #26768]                        // 10356 argument io
	add x1, x28, #144                            // 10360 &c
	str x1, [x28, #26776]                        // 10364 argument c
	ldr x2, [x28, #16]                           // 10368 sig
	str x2, [x28, #26784]                        // 10372 argument ct
	add x28, x28, #6, lsl #12                    // 10376
	add x28, x28, #2192                          // 10380
	bl m_open_ball                               // 10384
	sub x28, x28, #6, lsl #12                    // 10388
	sub x28, x28, #2192                          // 10392
	// if (full == 1) {   [full=x0]
	mov x1, #2                                   // 10396
	cmp x0, #1                                   // 10400
	b.ne .L10876                                 // 10404
	//   uint32_t f = p_lows_joint(w, p, s, c);
	ldr x0, [x28]                                // 10408 io
	str x0, [x28, #26768]                        // 10412 argument io
	add x2, x28, #2, lsl #12                     // 10416
	add x2, x2, #144                             // 10420 &w
	str x2, [x28, #26776]                        // 10424 argument w
	add x3, x28, #4, lsl #12                     // 10428
	add x3, x3, #2192                            // 10432 &p
	str x3, [x28, #26784]                        // 10436 argument v
	ldr x4, [x28, #32]                           // 10440 s
	str x4, [x28, #26792]                        // 10444 argument s
	add x4, x28, #144                            // 10448 &c
	str x4, [x28, #26800]                        // 10452 argument c
	add x28, x28, #6, lsl #12                    // 10456
	add x28, x28, #2192                          // 10460
	bl m_lows_joint                              // 10464
	sub x28, x28, #6, lsl #12                    // 10468
	sub x28, x28, #2192                          // 10472
	//   v = (uint64_t)reveal64(io, (uint64_t)1 - f);   [f=x0]
	mov x1, #1                                   // 10476
	sub x0, x1, x0                               // 10480
	str x0, [x28, #64]                           // 10484 scratch
	ldr x0, [x28]                                // 10488 io
	str x0, [x28, #26768]                        // 10492 argument io
	add x2, x28, #64                             // 10496 &scratch
	str x2, [x28, #26776]                        // 10500 argument p
	mov x3, #8                                   // 10504
	str x3, [x28, #26784]                        // 10508 argument len
	str x3, [x28, #26792]                        // 10512 argument word
	add x28, x28, #6, lsl #12                    // 10516
	add x28, x28, #2192                          // 10520
	bl m_out1                                    // 10524
	sub x28, x28, #6, lsl #12                    // 10528
	sub x28, x28, #2192                          // 10532
	ldr x0, [x28, #64]                           // 10536 scratch
	//   if (v == 1) {   [v=x0]
	cmp x0, #1                                   // 10540
	b.ne .L10872                                 // 10544
	//     f = p_answer_joint(z, p);
	ldr x0, [x28]                                // 10548 io
	str x0, [x28, #26768]                        // 10552 argument io
	add x1, x28, #1168                           // 10556 &z
	str x1, [x28, #26776]                        // 10560 argument z
	add x2, x28, #4, lsl #12                     // 10564
	add x2, x2, #2192                            // 10568 &p
	str x2, [x28, #26784]                        // 10572 argument v
	add x28, x28, #6, lsl #12                    // 10576
	add x28, x28, #2192                          // 10580
	bl m_answer_joint                            // 10584
	sub x28, x28, #6, lsl #12                    // 10588
	sub x28, x28, #2192                          // 10592
	//     v = (uint64_t)reveal64(io, (uint64_t)1 - f);   [f=x0]
	mov x1, #1                                   // 10596
	sub x0, x1, x0                               // 10600
	str x0, [x28, #64]                           // 10604 scratch
	ldr x0, [x28]                                // 10608 io
	str x0, [x28, #26768]                        // 10612 argument io
	add x2, x28, #64                             // 10616 &scratch
	str x2, [x28, #26776]                        // 10620 argument p
	mov x3, #8                                   // 10624
	str x3, [x28, #26784]                        // 10628 argument len
	str x3, [x28, #26792]                        // 10632 argument word
	add x28, x28, #6, lsl #12                    // 10636
	add x28, x28, #2192                          // 10640
	bl m_out1                                    // 10644
	sub x28, x28, #6, lsl #12                    // 10648
	sub x28, x28, #2192                          // 10652
	ldr x0, [x28, #64]                           // 10656 scratch
	//     if (v == 1) {   [v=x0]
	cmp x0, #1                                   // 10660
	b.ne .L10872                                 // 10664
	//       f = p_hinted(h, w, t, c);
	ldr x0, [x28]                                // 10668 io
	str x0, [x28, #26768]                        // 10672 argument io
	add x1, x28, #4, lsl #12                     // 10676
	add x1, x1, #144                             // 10680 &h
	str x1, [x28, #26776]                        // 10684 argument h
	add x2, x28, #2, lsl #12                     // 10688
	add x2, x2, #144                             // 10692 &w
	str x2, [x28, #26784]                        // 10696 argument r
	ldr x3, [x28, #40]                           // 10700 t
	str x3, [x28, #26792]                        // 10704 argument t
	add x3, x28, #144                            // 10708 &c
	str x3, [x28, #26800]                        // 10712 argument c
	add x28, x28, #6, lsl #12                    // 10716
	add x28, x28, #2192                          // 10720
	bl m_hinted                                  // 10724
	sub x28, x28, #6, lsl #12                    // 10728
	sub x28, x28, #2192                          // 10732
	//       v = (uint64_t)reveal64(io, (uint64_t)1 - f);   [f=x0]
	mov x1, #1                                   // 10736
	sub x0, x1, x0                               // 10740
	str x0, [x28, #64]                           // 10744 scratch
	ldr x0, [x28]                                // 10748 io
	str x0, [x28, #26768]                        // 10752 argument io
	add x2, x28, #64                             // 10756 &scratch
	str x2, [x28, #26776]                        // 10760 argument p
	mov x3, #8                                   // 10764
	str x3, [x28, #26784]                        // 10768 argument len
	str x3, [x28, #26792]                        // 10772 argument word
	add x28, x28, #6, lsl #12                    // 10776
	add x28, x28, #2192                          // 10780
	bl m_out1                                    // 10784
	sub x28, x28, #6, lsl #12                    // 10788
	sub x28, x28, #2192                          // 10792
	ldr x0, [x28, #64]                           // 10796 scratch
	//       if (v == 1) {   [v=x0]
	cmp x0, #1                                   // 10800
	b.ne .L10872                                 // 10804
	//         p_finish(io, sig, z, h);
	str x0, [x28, #8]                            // 10808 v
	ldr x1, [x28]                                // 10812 io
	str x1, [x28, #26768]                        // 10816 argument io
	ldr x1, [x28, #16]                           // 10820 sig
	str x1, [x28, #26776]                        // 10824 argument sig
	add x1, x28, #1168                           // 10828 &z
	str x1, [x28, #26784]                        // 10832 argument z
	add x2, x28, #4, lsl #12                     // 10836
	add x2, x2, #144                             // 10840 &h
	str x2, [x28, #26792]                        // 10844 argument h
	add x28, x28, #6, lsl #12                    // 10848
	add x28, x28, #2192                          // 10852
	bl m_finish                                  // 10856
	sub x28, x28, #6, lsl #12                    // 10860
	sub x28, x28, #2192                          // 10864
	ldr x0, [x28, #8]                            // 10868 v
.L10872:
	mov x1, x0                                   // 10872
.L10876:
	// return v;
	mov x0, x1                                   // 10876
	ldr x30, [sp], #16                           // 10880
	ret                                          // 10884
	.fill 8, 1, 0

// finish(const mldsa_io *io, uint8_t sig[4627], const uint32_t z[1792], const uint8_t h[2048])
// frame of 6560 bytes at x28: arguments and saved values from 0, b from 32, g from 4512
m_finish:
	str x30, [sp, #-16]!                         // 10896
	eor v0.16b, v0.16b, v0.16b                   // 10900
	add x0, x28, #32                             // 10904 &b
	add x1, x28, #1, lsl #12                     // 10908
	add x1, x1, #2464                            // 10912 &next frame
.L10916:
	str q0, [x0]                                 // 10916 zeros
	add x0, x0, #16                              // 10920
	cmp x0, x1                                   // 10924
	b.lo .L10916                                 // 10928
	// p_pack(20, b, 4480, z, 1792);
	ldr x0, [x28]                                // 10932 io
	str x0, [x28, #6560]                         // 10936 argument io
	mov x2, #20                                  // 10940
	str x2, [x28, #6568]                         // 10944 argument c
	add x3, x28, #32                             // 10948 &b
	str x3, [x28, #6576]                         // 10952 argument o
	mov x4, #4480                                // 10956
	str x4, [x28, #6584]                         // 10960 argument o_len
	ldr x5, [x28, #16]                           // 10964 z
	str x5, [x28, #6592]                         // 10968 argument a
	mov x5, #1792                                // 10972
	str x5, [x28, #6600]                         // 10976 argument a_len
	add x28, x28, #1, lsl #12                    // 10980
	add x28, x28, #2464                          // 10984
	bl m_pack                                    // 10988
	sub x28, x28, #1, lsl #12                    // 10992
	sub x28, x28, #2464                          // 10996
	// reveal(io, sig + 64, b, 4480);
	ldr x0, [x28, #8]                            // 11000 sig
	add x1, x0, #64                              // 11004
	mov x27, #0                                  // 11008
	add x26, x28, #32                            // 11012 &b
.L11016:
	ldr b16, [x26, x27]                          // 11016 b
	mov x2, v16.d[0]                             // 11020
	strb w2, [x1, x27]                           // 11024
	add x27, x27, #1                             // 11028
	mov x2, #4480                                // 11032
	cmp x27, x2                                  // 11036
	b.lo .L11016                                 // 11040
	str x1, [x28, #6568]                         // 11044 argument p
	str x2, [x28, #6576]                         // 11048 argument len
	ldr x1, [x28]                                // 11052 io
	str x1, [x28, #6560]                         // 11056 argument io
	mov x3, #1                                   // 11060
	str x3, [x28, #6584]                         // 11064 argument word
	add x28, x28, #1, lsl #12                    // 11068
	add x28, x28, #2464                          // 11072
	bl m_out1                                    // 11076
	sub x28, x28, #1, lsl #12                    // 11080
	sub x28, x28, #2464                          // 11084
	// reveal(io, g, h, 2048);
	mov x27, #0                                  // 11088
	ldr x26, [x28, #24]                          // 11092 h
	add x25, x28, #1, lsl #12                    // 11096
	add x25, x25, #416                           // 11100 &g
.L11104:
	ldr b16, [x26, x27]                          // 11104
	mov x0, v16.d[0]                             // 11108
	strb w0, [x25, x27]                          // 11112 g
	add x27, x27, #1                             // 11116
	cmp x27, #2048                               // 11120
	b.lo .L11104                                 // 11124
	str x25, [x28, #6568]                        // 11128 argument p
	ldr x0, [x28]                                // 11132 io
	str x0, [x28, #6560]                         // 11136 argument io
	mov x1, #2048                                // 11140
	str x1, [x28, #6576]                         // 11144 argument len
	mov x2, #1                                   // 11148
	str x2, [x28, #6584]                         // 11152 argument word
	add x28, x28, #1, lsl #12                    // 11156
	add x28, x28, #2464                          // 11160
	bl m_out1                                    // 11164
	sub x28, x28, #1, lsl #12                    // 11168
	sub x28, x28, #2464                          // 11172
	// p_bzero(sig + 4544, 83);
	ldr x0, [x28, #8]                            // 11176 sig
	mov x1, #4544                                // 11180
	add x2, x0, x1                               // 11184
	str x2, [x28, #6568]                         // 11188 argument a
	ldr x2, [x28]                                // 11192 io
	str x2, [x28, #6560]                         // 11196 argument io
	mov x2, #83                                  // 11200
	str x2, [x28, #6576]                         // 11204 argument a_len
	add x28, x28, #1, lsl #12                    // 11208
	add x28, x28, #2464                          // 11212
	bl m_bzero                                   // 11216
	sub x28, x28, #1, lsl #12                    // 11220
	sub x28, x28, #2464                          // 11224
	// uint64_t n = 0;
	// for (uint64_t i = 0; i < 8; i++) {
	mov x27, #0                                  // 11228
	mov x26, x27                                 // 11232
	ldr x25, [x28, #8]                           // 11236 sig
	mov x24, #256                                // 11240
	mov x23, x26                                 // 11244
	add x22, x28, #1, lsl #12                    // 11248
	add x22, x22, #416                           // 11252 &g
.L11256:
	//   for (uint64_t j = 0; j < 256; j++) {
	//     if (g[256 * i + j] == 1) {   [i=x26 j=x23]
	mul x0, x24, x26                             // 11256
	add x0, x0, x23                              // 11260
	ldrb w0, [x22, x0]                           // 11264 g
	cmp x0, #1                                   // 11268
	b.ne .L11292                                 // 11272
	//       sig[4544 + n] = (uint8_t)j;   [sig=x25 n=x27 j=x23]
	mov x0, #4544                                // 11276
	add x1, x25, x0                              // 11280
	strb w23, [x1, x27]                          // 11284
	//       n += 1;   [n=x27]
	add x27, x27, #1                             // 11288
.L11292:
	//   }   [j=x23]
	add x23, x23, #1                             // 11292
	cmp x23, #256                                // 11296
	b.lo .L11256                                 // 11300
	//   sig[4619 + i] = (uint8_t)n;   [sig=x25 i=x26 n=x27]
	mov x0, #4619                                // 11304
	add x1, x25, x0                              // 11308
	strb w27, [x1, x26]                          // 11312
	// }   [i=x26]
	add x26, x26, #1                             // 11316
	mov x23, #0                                  // 11320
	cmp x26, #8                                  // 11324
	b.lo .L11256                                 // 11328
	mov x0, x23                                  // 11332
	ldr x30, [sp], #16                           // 11336
	ret                                          // 11340
	.fill 16, 1, 0

// bzero(uint8_t *restrict a, uint64_t a_len)
// frame of 32 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_bzero:
	str x30, [sp, #-16]!                         // 11360
	// for (uint64_t i = 0; i < a_len; i++) {
	//   a[i] = 0;
	// }
	ldr x0, [x28, #16]                           // 11364 a_len
	and x1, x0, #0xf                             // 11368
	sub x1, x0, x1                               // 11372
	cmp x1, #0                                   // 11376
	b.ls .L11416                                 // 11380
	mov x27, #0                                  // 11384
	ldr x26, [x28, #8]                           // 11388 a
.L11392:
	add x2, x26, x27                             // 11392
	eor v0.16b, v0.16b, v0.16b                   // 11396
	str q0, [x2]                                 // 11400
	add x27, x27, #16                            // 11404
	cmp x27, x1                                  // 11408
	b.lo .L11392                                 // 11412
.L11416:
	cmp x1, x0                                   // 11416
	b.hs .L11452                                 // 11420
	ldr x27, [x28, #8]                           // 11424 a
	mov x26, #0                                  // 11428
.L11432:
	add x2, x27, x1                              // 11432
	strb w26, [x2]                               // 11436
	add x1, x1, #1                               // 11440
	cmp x1, x0                                   // 11444
	b.lo .L11432                                 // 11448
.L11452:
	mov x0, #0                                   // 11452
	ldr x30, [sp], #16                           // 11456
	ret                                          // 11460
	.fill 8, 1, 0

// hinted(uint8_t h[restrict 2048], const uint32_t r[2048], const uint32_t t[2048], const uint32_t c[256])
// frame of 16432 bytes at x28: arguments and saved values from 0, v from 48, u from 8240
m_hinted:
	str x30, [sp, #-16]!                         // 11472
	eor v0.16b, v0.16b, v0.16b                   // 11476
	add x0, x28, #48                             // 11480 &v
	add x1, x28, #4, lsl #12                     // 11484
	add x1, x1, #48                              // 11488 &next frame
.L11492:
	str q0, [x0]                                 // 11492 zeros
	add x0, x0, #16                              // 11496
	cmp x0, x1                                   // 11500
	b.lo .L11492                                 // 11504
	// p_fcmul(v, 2048, t, 2048, c);
	ldr x0, [x28]                                // 11508 io
	str x0, [x28, #16432]                        // 11512 argument io
	add x2, x28, #48                             // 11516 &v
	str x2, [x28, #16440]                        // 11520 argument v
	mov x3, #2048                                // 11524
	str x3, [x28, #16448]                        // 11528 argument v_len
	ldr x4, [x28, #24]                           // 11532 t
	str x4, [x28, #16456]                        // 11536 argument s
	str x3, [x28, #16464]                        // 11540 argument s_len
	ldr x4, [x28, #32]                           // 11544 c
	str x4, [x28, #16472]                        // 11548 argument c
	add x28, x28, #4, lsl #12                    // 11552
	add x28, x28, #48                            // 11556
	bl m_fcmul                                   // 11560
	sub x28, x28, #4, lsl #12                    // 11564
	sub x28, x28, #48                            // 11568
	// uint32_t f = p_far(v);
	ldr x0, [x28]                                // 11572 io
	str x0, [x28, #16432]                        // 11576 argument io
	add x1, x28, #48                             // 11580 &v
	str x1, [x28, #16440]                        // 11584 argument v
	add x28, x28, #4, lsl #12                    // 11588
	add x28, x28, #48                            // 11592
	bl m_far                                     // 11596
	sub x28, x28, #4, lsl #12                    // 11600
	sub x28, x28, #48                            // 11604
	// p_fadd(v, 2048, r, 2048);
	str x0, [x28, #24]                           // 11608 f
	ldr x1, [x28]                                // 11612 io
	str x1, [x28, #16432]                        // 11616 argument io
	add x2, x28, #48                             // 11620 &v
	str x2, [x28, #16440]                        // 11624 argument a
	mov x3, #2048                                // 11628
	str x3, [x28, #16448]                        // 11632 argument a_len
	ldr x4, [x28, #16]                           // 11636 r
	str x4, [x28, #16456]                        // 11640 argument b
	str x3, [x28, #16464]                        // 11644 argument b_len
	add x28, x28, #4, lsl #12                    // 11648
	add x28, x28, #48                            // 11652
	bl m_fadd                                    // 11656
	sub x28, x28, #4, lsl #12                    // 11660
	sub x28, x28, #48                            // 11664
	// p_tops(u, v);
	ldr x0, [x28]                                // 11668 io
	str x0, [x28, #16432]                        // 11672 argument io
	add x1, x28, #2, lsl #12                     // 11676
	add x1, x1, #48                              // 11680 &u
	str x1, [x28, #16440]                        // 11684 argument a
	add x2, x28, #48                             // 11688 &v
	str x2, [x28, #16448]                        // 11692 argument b
	add x28, x28, #4, lsl #12                    // 11696
	add x28, x28, #48                            // 11700
	bl m_tops                                    // 11704
	sub x28, x28, #4, lsl #12                    // 11708
	sub x28, x28, #48                            // 11712
	// p_tops(v, r);
	ldr x0, [x28]                                // 11716 io
	str x0, [x28, #16432]                        // 11720 argument io
	add x1, x28, #48                             // 11724 &v
	str x1, [x28, #16440]                        // 11728 argument a
	ldr x2, [x28, #16]                           // 11732 r
	str x2, [x28, #16448]                        // 11736 argument b
	add x28, x28, #4, lsl #12                    // 11740
	add x28, x28, #48                            // 11744
	bl m_tops                                    // 11748
	sub x28, x28, #4, lsl #12                    // 11752
	sub x28, x28, #48                            // 11756
	// p_differ(u, v);
	ldr x0, [x28]                                // 11760 io
	str x0, [x28, #16432]                        // 11764 argument io
	add x1, x28, #2, lsl #12                     // 11768
	add x1, x1, #48                              // 11772 &u
	str x1, [x28, #16440]                        // 11776 argument a
	add x2, x28, #48                             // 11780 &v
	str x2, [x28, #16448]                        // 11784 argument b
	add x28, x28, #4, lsl #12                    // 11788
	add x28, x28, #48                            // 11792
	bl m_differ                                  // 11796
	sub x28, x28, #4, lsl #12                    // 11800
	sub x28, x28, #48                            // 11804
	// for (uint64_t n = 0; n < 2048; n++) {
	mov x27, #0                                  // 11808
	ldr x26, [x28, #8]                           // 11812 h
	add x25, x28, #2, lsl #12                    // 11816
	add x25, x25, #48                            // 11820 &u
.L11824:
	//   h[n] = (uint8_t)u[n];   [n=x27 h=x26]
	ldr s16, [x25, x27, lsl #2]                  // 11824 u
	mov x0, v16.d[0]                             // 11828
	strb w0, [x26, x27]                          // 11832 h
	// }   [n=x27]
	add x27, x27, #1                             // 11836
	cmp x27, #2048                               // 11840
	b.lo .L11824                                 // 11844
	// uint32_t total_r = p_total(u);
	str x25, [x28, #16440]                       // 11848 argument a
	ldr x0, [x28]                                // 11852 io
	str x0, [x28, #16432]                        // 11856 argument io
	add x28, x28, #4, lsl #12                    // 11860
	add x28, x28, #48                            // 11864
	bl m_total                                   // 11868
	sub x28, x28, #4, lsl #12                    // 11872
	sub x28, x28, #48                            // 11876
	// return ((0 - f) | (75 - total_r)) >> 31;   [total_r=x0]
	mov x1, #0                                   // 11880
	ldr x2, [x28, #24]                           // 11884 f
	sub w2, w1, w2                               // 11888
	mov x3, #75                                  // 11892
	sub w0, w3, w0                               // 11896
	orr w0, w2, w0                               // 11900
	lsr w0, w0, #31                              // 11904
	ldr x30, [sp], #16                           // 11908
	ret                                          // 11912
	.fill 4, 1, 0

// total(const uint32_t a[2048])
// frame of 32 bytes at x28: arguments and saved values from 0, scratch from 16; loops work on 128 bits at a time
m_total:
	str x30, [sp, #-16]!                         // 11920
	// uint32_t f = 0;
	// for (uint64_t n = 0; n < 2048; n++) {
	//   f += a[n];
	// }
	// return f;
	eor v0.16b, v0.16b, v0.16b                   // 11924
	add x0, x28, #16                             // 11928 &scratch
	add x1, x28, #32                             // 11932 &next frame
.L11936:
	str q0, [x0]                                 // 11936 zeros
	add x0, x0, #16                              // 11940
	cmp x0, x1                                   // 11944
	b.lo .L11936                                 // 11948
	mov x27, #0                                  // 11952
	ldr x26, [x28, #8]                           // 11956 a
.L11960:
	add x0, x26, x27, lsl #2                     // 11960
	ldr q1, [x0]                                 // 11964
	add v0.4s, v0.4s, v1.4s                      // 11968
	add x27, x27, #4                             // 11972
	cmp x27, #2048                               // 11976
	b.lo .L11960                                 // 11980
	str q0, [x28, #16]                           // 11984 scratch
	ldr s16, [x28, #16]                          // 11988 scratch
	mov x0, v16.d[0]                             // 11992
	add x0, x0, #0                               // 11996
	ldr s16, [x28, #20]                          // 12000 scratch+4
	mov x1, v16.d[0]                             // 12004
	add x0, x0, x1                               // 12008
	ldr s16, [x28, #24]                          // 12012 scratch+8
	mov x1, v16.d[0]                             // 12016
	add x0, x0, x1                               // 12020
	ldr s16, [x28, #28]                          // 12024 scratch+12
	mov x1, v16.d[0]                             // 12028
	add x0, x0, x1                               // 12032
	mov w0, w0                                   // 12036
	ldr x30, [sp], #16                           // 12040
	ret                                          // 12044
	.fill 16, 1, 0

// differ(uint32_t a[restrict 2048], const uint32_t b[2048])
// frame of 32 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_differ:
	str x30, [sp, #-16]!                         // 12064
	// for (uint64_t n = 0; n < 2048; n++) {
	//   a[n] = (((a[n] ^ b[n]) & 15) + 15) >> 4;
	// }
	mov x0, #15                                  // 12068
	dup v0.4s, w0                                // 12072
	mov x27, #0                                  // 12076
	ldr x26, [x28, #8]                           // 12080 a
	ldr x25, [x28, #16]                          // 12084 b
.L12088:
	add x0, x26, x27, lsl #2                     // 12088
	ldr q1, [x0]                                 // 12092
	add x0, x25, x27, lsl #2                     // 12096
	ldr q2, [x0]                                 // 12100
	eor v1.16b, v1.16b, v2.16b                   // 12104
	and v1.16b, v1.16b, v0.16b                   // 12108
	add v1.4s, v1.4s, v0.4s                      // 12112
	ushr v1.4s, v1.4s, #4                        // 12116
	add x0, x26, x27, lsl #2                     // 12120
	str q1, [x0]                                 // 12124
	add x27, x27, #4                             // 12128
	cmp x27, #2048                               // 12132
	b.lo .L12088                                 // 12136
	mov x0, #0                                   // 12140
	ldr x30, [sp], #16                           // 12144
	ret                                          // 12148
	.fill 8, 1, 0

// tops(uint32_t a[restrict 2048], const uint32_t b[2048])
// frame of 32 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_tops:
	str x30, [sp, #-16]!                         // 12160
	// for (uint64_t n = 0; n < 2048; n++) {
	//   a[n] = ((((b[n] + 127) >> 7) << 10) + ((b[n] + 127) >> 7) + 2097152) >> 22;
	// }
	mov x0, #127                                 // 12164
	dup v0.4s, w0                                // 12168
	mov x1, #2097152                             // 12172
	dup v1.4s, w1                                // 12176
	mov x27, #0                                  // 12180
	ldr x26, [x28, #8]                           // 12184 a
	ldr x25, [x28, #16]                          // 12188 b
.L12192:
	add x0, x25, x27, lsl #2                     // 12192
	ldr q2, [x0]                                 // 12196
	add v2.4s, v2.4s, v0.4s                      // 12200
	ushr v2.4s, v2.4s, #7                        // 12204
	shl v2.4s, v2.4s, #10                        // 12208
	add x0, x25, x27, lsl #2                     // 12212
	ldr q3, [x0]                                 // 12216
	add v3.4s, v3.4s, v0.4s                      // 12220
	ushr v3.4s, v3.4s, #7                        // 12224
	add v2.4s, v2.4s, v3.4s                      // 12228
	add v2.4s, v2.4s, v1.4s                      // 12232
	ushr v2.4s, v2.4s, #22                       // 12236
	add x0, x26, x27, lsl #2                     // 12240
	str q2, [x0]                                 // 12244
	add x27, x27, #4                             // 12248
	cmp x27, #2048                               // 12252
	b.lo .L12192                                 // 12256
	mov x0, #0                                   // 12260
	ldr x30, [sp], #16                           // 12264
	ret                                          // 12268
	.fill 16, 1, 0

// far(const uint32_t v[2048])
// frame of 32 bytes at x28: arguments and saved values from 0, scratch from 16; loops work on 128 bits at a time
m_far:
	str x30, [sp, #-16]!                         // 12288
	// uint32_t f = 0;
	// for (uint64_t n = 0; n < 2048; n++) {
	//   f += ((261887 - v[n]) & (v[n] - 8118530)) >> 30;
	// }
	// return f;
	eor v0.16b, v0.16b, v0.16b                   // 12292
	add x0, x28, #16                             // 12296 &scratch
	add x1, x28, #32                             // 12300 &next frame
.L12304:
	str q0, [x0]                                 // 12304 zeros
	add x0, x0, #16                              // 12308
	cmp x0, x1                                   // 12312
	b.lo .L12304                                 // 12316
	mov x0, #65279                               // 12320
	movk x0, #3, lsl #16                         // 12324
	dup v1.4s, w0                                // 12328
	mov x2, #57602                               // 12332
	movk x2, #123, lsl #16                       // 12336
	dup v2.4s, w2                                // 12340
	mov x27, #0                                  // 12344
	ldr x26, [x28, #8]                           // 12348 v
.L12352:
	add x0, x26, x27, lsl #2                     // 12352
	ldr q3, [x0]                                 // 12356
	sub v3.4s, v1.4s, v3.4s                      // 12360
	add x0, x26, x27, lsl #2                     // 12364
	ldr q4, [x0]                                 // 12368
	sub v4.4s, v4.4s, v2.4s                      // 12372
	and v3.16b, v3.16b, v4.16b                   // 12376
	ushr v3.4s, v3.4s, #30                       // 12380
	add v0.4s, v0.4s, v3.4s                      // 12384
	add x27, x27, #4                             // 12388
	cmp x27, #2048                               // 12392
	b.lo .L12352                                 // 12396
	str q0, [x28, #16]                           // 12400 scratch
	ldr s16, [x28, #16]                          // 12404 scratch
	mov x0, v16.d[0]                             // 12408
	add x0, x0, #0                               // 12412
	ldr s16, [x28, #20]                          // 12416 scratch+4
	mov x1, v16.d[0]                             // 12420
	add x0, x0, x1                               // 12424
	ldr s16, [x28, #24]                          // 12428 scratch+8
	mov x1, v16.d[0]                             // 12432
	add x0, x0, x1                               // 12436
	ldr s16, [x28, #28]                          // 12440 scratch+12
	mov x1, v16.d[0]                             // 12444
	add x0, x0, x1                               // 12448
	mov w0, w0                                   // 12452
	ldr x30, [sp], #16                           // 12456
	ret                                          // 12460
	.fill 16, 1, 0

// answer_joint(uint32_t z[restrict 1792], const uint32_t v[1792])
// frame of 32 bytes at x28: arguments and saved values from 0
m_answer_joint:
	str x30, [sp, #-16]!                         // 12480
	// p_low11(z, v);
	ldr x0, [x28]                                // 12484 io
	str x0, [x28, #32]                           // 12488 argument io
	ldr x1, [x28, #8]                            // 12492 z
	str x1, [x28, #40]                           // 12496 argument z
	ldr x2, [x28, #16]                           // 12500 v
	str x2, [x28, #48]                           // 12504 argument v
	add x28, x28, #32                            // 12508
	bl m_low11                                   // 12512
	sub x28, x28, #32                            // 12516
	// p_lower(z, 1792);
	ldr x0, [x28]                                // 12520 io
	str x0, [x28, #32]                           // 12524 argument io
	ldr x1, [x28, #8]                            // 12528 z
	str x1, [x28, #40]                           // 12532 argument a
	mov x2, #1792                                // 12536
	str x2, [x28, #48]                           // 12540 argument a_len
	add x28, x28, #32                            // 12544
	bl m_lower                                   // 12548
	sub x28, x28, #32                            // 12552
	// uint32_t out5_r = p_out5(121, 1048455, z);
	ldr x0, [x28]                                // 12556 io
	str x0, [x28, #32]                           // 12560 argument io
	mov x0, #121                                 // 12564
	str x0, [x28, #40]                           // 12568 argument lo
	mov x1, #65415                               // 12572
	movk x1, #15, lsl #16                        // 12576
	str x1, [x28, #48]                           // 12580 argument hi
	ldr x2, [x28, #8]                            // 12584 z
	str x2, [x28, #56]                           // 12588 argument z
	add x28, x28, #32                            // 12592
	bl m_out5                                    // 12596
	sub x28, x28, #32                            // 12600
	// return (0 - out5_r) >> 31;   [out5_r=x0]
	mov x1, #0                                   // 12604
	sub w0, w1, w0                               // 12608
	lsr w0, w0, #31                              // 12612
	ldr x30, [sp], #16                           // 12616
	ret                                          // 12620
	.fill 16, 1, 0

// out5(uint32_t lo, uint32_t hi, const uint32_t z[1792])
// frame of 48 bytes at x28: arguments and saved values from 0, scratch from 32; loops work on 128 bits at a time
m_out5:
	str x30, [sp, #-16]!                         // 12640
	// uint32_t f = 0;
	// for (uint64_t n = 0; n < 1792; n++) {
	//   f += ((z[n] - lo) | (hi - z[n])) >> 30;
	// }
	// return f;
	eor v0.16b, v0.16b, v0.16b                   // 12644
	add x0, x28, #32                             // 12648 &scratch
	add x1, x28, #48                             // 12652 &next frame
.L12656:
	str q0, [x0]                                 // 12656 zeros
	add x0, x0, #16                              // 12660
	cmp x0, x1                                   // 12664
	b.lo .L12656                                 // 12668
	ldr x0, [x28, #8]                            // 12672 lo
	dup v1.4s, w0                                // 12676
	ldr x0, [x28, #16]                           // 12680 hi
	dup v2.4s, w0                                // 12684
	mov x27, #0                                  // 12688
	ldr x26, [x28, #24]                          // 12692 z
.L12696:
	add x0, x26, x27, lsl #2                     // 12696
	ldr q3, [x0]                                 // 12700
	sub v3.4s, v3.4s, v1.4s                      // 12704
	add x0, x26, x27, lsl #2                     // 12708
	ldr q4, [x0]                                 // 12712
	sub v4.4s, v2.4s, v4.4s                      // 12716
	orr v3.16b, v3.16b, v4.16b                   // 12720
	ushr v3.4s, v3.4s, #30                       // 12724
	add v0.4s, v0.4s, v3.4s                      // 12728
	add x27, x27, #4                             // 12732
	cmp x27, #1792                               // 12736
	b.lo .L12696                                 // 12740
	str q0, [x28, #32]                           // 12744 scratch
	ldr s16, [x28, #32]                          // 12748 scratch
	mov x0, v16.d[0]                             // 12752
	add x0, x0, #0                               // 12756
	ldr s16, [x28, #36]                          // 12760 scratch+4
	mov x1, v16.d[0]                             // 12764
	add x0, x0, x1                               // 12768
	ldr s16, [x28, #40]                          // 12772 scratch+8
	mov x1, v16.d[0]                             // 12776
	add x0, x0, x1                               // 12780
	ldr s16, [x28, #44]                          // 12784 scratch+12
	mov x1, v16.d[0]                             // 12788
	add x0, x0, x1                               // 12792
	mov w0, w0                                   // 12796
	ldr x30, [sp], #16                           // 12800
	ret                                          // 12804
	.fill 8, 1, 0

// low11(uint32_t z[restrict 1792], const uint32_t v[1792])
// frame of 32 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_low11:
	str x30, [sp, #-16]!                         // 12816
	// for (uint64_t i = 0; i < 1792; i++) {
	//   z[i] = 8905729 - z[i] - (v[i] & 0x7ff);
	// }
	mov x0, #58369                               // 12820
	movk x0, #135, lsl #16                       // 12824
	dup v0.4s, w0                                // 12828
	mov x1, #2047                                // 12832
	dup v1.4s, w1                                // 12836
	mov x27, #0                                  // 12840
	ldr x26, [x28, #8]                           // 12844 z
	ldr x25, [x28, #16]                          // 12848 v
.L12852:
	add x0, x26, x27, lsl #2                     // 12852
	ldr q2, [x0]                                 // 12856
	sub v2.4s, v0.4s, v2.4s                      // 12860
	add x0, x25, x27, lsl #2                     // 12864
	ldr q3, [x0]                                 // 12868
	and v3.16b, v3.16b, v1.16b                   // 12872
	sub v2.4s, v2.4s, v3.4s                      // 12876
	add x0, x26, x27, lsl #2                     // 12880
	str q2, [x0]                                 // 12884
	add x27, x27, #4                             // 12888
	cmp x27, #1792                               // 12892
	b.lo .L12852                                 // 12896
	mov x0, #0                                   // 12900
	ldr x30, [sp], #16                           // 12904
	ret                                          // 12908
	.fill 16, 1, 0

// lows_joint(uint32_t w[restrict 2048], uint32_t v[restrict 2048], const uint32_t s[2048], const uint32_t c[256])
// frame of 48 bytes at x28: arguments and saved values from 0
m_lows_joint:
	str x30, [sp, #-16]!                         // 12928
	// p_fcmul(v, 2048, s, 2048, c);
	ldr x0, [x28]                                // 12932 io
	str x0, [x28, #48]                           // 12936 argument io
	ldr x1, [x28, #16]                           // 12940 v
	str x1, [x28, #56]                           // 12944 argument v
	mov x2, #2048                                // 12948
	str x2, [x28, #64]                           // 12952 argument v_len
	ldr x3, [x28, #24]                           // 12956 s
	str x3, [x28, #72]                           // 12960 argument s
	str x2, [x28, #80]                           // 12964 argument s_len
	ldr x3, [x28, #32]                           // 12968 c
	str x3, [x28, #88]                           // 12972 argument c
	add x28, x28, #48                            // 12976
	bl m_fcmul                                   // 12980
	sub x28, x28, #48                            // 12984
	// p_lift11(v);
	ldr x0, [x28]                                // 12988 io
	str x0, [x28, #48]                           // 12992 argument io
	ldr x1, [x28, #16]                           // 12996 v
	str x1, [x28, #56]                           // 13000 argument a
	add x28, x28, #48                            // 13004
	bl m_lift11                                  // 13008
	sub x28, x28, #48                            // 13012
	// p_lower(v, 1792);
	ldr x0, [x28]                                // 13016 io
	str x0, [x28, #48]                           // 13020 argument io
	ldr x1, [x28, #16]                           // 13024 v
	str x1, [x28, #56]                           // 13028 argument a
	mov x2, #1792                                // 13032
	str x2, [x28, #64]                           // 13036 argument a_len
	add x28, x28, #48                            // 13040
	bl m_lower                                   // 13044
	sub x28, x28, #48                            // 13048
	// p_high11(w, v);
	ldr x0, [x28]                                // 13052 io
	str x0, [x28, #48]                           // 13056 argument io
	ldr x1, [x28, #8]                            // 13060 w
	str x1, [x28, #56]                           // 13064 argument w
	ldr x2, [x28, #16]                           // 13068 v
	str x2, [x28, #64]                           // 13072 argument v
	add x28, x28, #48                            // 13076
	bl m_high11                                  // 13080
	sub x28, x28, #48                            // 13084
	// p_fold(w, 1792);
	ldr x0, [x28]                                // 13088 io
	str x0, [x28, #48]                           // 13092 argument io
	ldr x1, [x28, #8]                            // 13096 w
	str x1, [x28, #56]                           // 13100 argument a
	mov x2, #1792                                // 13104
	str x2, [x28, #64]                           // 13108 argument a_len
	add x28, x28, #48                            // 13112
	bl m_fold                                    // 13116
	sub x28, x28, #48                            // 13120
	// p_minus(w + 1792, 256, v + 1792, 256);
	ldr x0, [x28, #8]                            // 13124 w
	mov x1, #7168                                // 13128
	add x2, x0, x1                               // 13132
	ldr x3, [x28, #16]                           // 13136 v
	add x3, x3, x1                               // 13140
	str x2, [x28, #56]                           // 13144 argument a
	str x3, [x28, #72]                           // 13148 argument b
	ldr x2, [x28]                                // 13152 io
	str x2, [x28, #48]                           // 13156 argument io
	mov x3, #256                                 // 13160
	str x3, [x28, #64]                           // 13164 argument a_len
	str x3, [x28, #80]                           // 13168 argument b_len
	add x28, x28, #48                            // 13172
	bl m_minus                                   // 13176
	sub x28, x28, #48                            // 13180
	// p_lower(w, 2048);
	ldr x0, [x28]                                // 13184 io
	str x0, [x28, #48]                           // 13188 argument io
	ldr x1, [x28, #8]                            // 13192 w
	str x1, [x28, #56]                           // 13196 argument a
	mov x2, #2048                                // 13200
	str x2, [x28, #64]                           // 13204 argument a_len
	add x28, x28, #48                            // 13208
	bl m_lower                                   // 13212
	sub x28, x28, #48                            // 13216
	// uint32_t lowfails_r = p_lowfails(w);
	ldr x0, [x28]                                // 13220 io
	str x0, [x28, #48]                           // 13224 argument io
	ldr x0, [x28, #8]                            // 13228 w
	str x0, [x28, #56]                           // 13232 argument w
	add x28, x28, #48                            // 13236
	bl m_lowfails                                // 13240
	sub x28, x28, #48                            // 13244
	// return (0 - lowfails_r) >> 31;   [lowfails_r=x0]
	mov x1, #0                                   // 13248
	sub w0, w1, w0                               // 13252
	lsr w0, w0, #31                              // 13256
	ldr x30, [sp], #16                           // 13260
	ret                                          // 13264
	.fill 12, 1, 0

// lowfails(const uint32_t w[2048])
// frame of 32 bytes at x28: arguments and saved values from 0, scratch from 16; loops work on 128 bits at a time
m_lowfails:
	str x30, [sp, #-16]!                         // 13280
	// uint32_t f = 0;
	// for (uint64_t n = 0; n < 2048; n++) {
	//   uint32_t u = p_ftop(w[n]);
	//   uint32_t x = w[n] + 261767 + (u << 9) - ((u << 19) + (u >> 4));
	//   f += (x | (523534 - x)) >> 30;
	// }
	// return f;
	eor v0.16b, v0.16b, v0.16b                   // 13284
	add x0, x28, #16                             // 13288 &scratch
	add x1, x28, #32                             // 13292 &next frame
.L13296:
	str q0, [x0]                                 // 13296 zeros
	add x0, x0, #16                              // 13300
	cmp x0, x1                                   // 13304
	b.lo .L13296                                 // 13308
	mov x0, #127                                 // 13312
	dup v1.4s, w0                                // 13316
	mov x2, #2097152                             // 13320
	dup v2.4s, w2                                // 13324
	mov x3, #65159                               // 13328
	movk x3, #3, lsl #16                         // 13332
	dup v3.4s, w3                                // 13336
	mov x4, #64782                               // 13340
	movk x4, #7, lsl #16                         // 13344
	dup v4.4s, w4                                // 13348
	mov x27, #0                                  // 13352
	ldr x26, [x28, #8]                           // 13356 w
.L13360:
	add x0, x26, x27, lsl #2                     // 13360
	ldr q5, [x0]                                 // 13364
	add v5.4s, v5.4s, v1.4s                      // 13368
	ushr v5.4s, v5.4s, #7                        // 13372
	shl v6.4s, v5.4s, #10                        // 13376
	add v5.4s, v6.4s, v5.4s                      // 13380
	add v5.4s, v5.4s, v2.4s                      // 13384
	ushr v5.4s, v5.4s, #22                       // 13388
	add x0, x26, x27, lsl #2                     // 13392
	ldr q6, [x0]                                 // 13396
	add v6.4s, v6.4s, v3.4s                      // 13400
	shl v7.4s, v5.4s, #9                         // 13404
	add v6.4s, v6.4s, v7.4s                      // 13408
	shl v7.4s, v5.4s, #19                        // 13412
	ushr v5.4s, v5.4s, #4                        // 13416
	add v5.4s, v7.4s, v5.4s                      // 13420
	sub v5.4s, v6.4s, v5.4s                      // 13424
	sub v6.4s, v4.4s, v5.4s                      // 13428
	orr v5.16b, v5.16b, v6.16b                   // 13432
	ushr v5.4s, v5.4s, #30                       // 13436
	add v0.4s, v0.4s, v5.4s                      // 13440
	add x27, x27, #4                             // 13444
	cmp x27, #2048                               // 13448
	b.lo .L13360                                 // 13452
	str q0, [x28, #16]                           // 13456 scratch
	ldr s16, [x28, #16]                          // 13460 scratch
	mov x0, v16.d[0]                             // 13464
	add x0, x0, #0                               // 13468
	ldr s16, [x28, #20]                          // 13472 scratch+4
	mov x1, v16.d[0]                             // 13476
	add x0, x0, x1                               // 13480
	ldr s16, [x28, #24]                          // 13484 scratch+8
	mov x1, v16.d[0]                             // 13488
	add x0, x0, x1                               // 13492
	ldr s16, [x28, #28]                          // 13496 scratch+12
	mov x1, v16.d[0]                             // 13500
	add x0, x0, x1                               // 13504
	mov w0, w0                                   // 13508
	ldr x30, [sp], #16                           // 13512
	ret                                          // 13516
	.fill 16, 1, 0

// minus(uint32_t *restrict a, uint64_t a_len, const uint32_t *b, uint64_t b_len)
// frame of 48 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_minus:
	str x30, [sp, #-16]!                         // 13536
	// for (uint64_t i = 0; i < a_len; i++) {
	//   a[i] = a[i] + 8380417 - b[i];
	// }
	mov x0, #57345                               // 13540
	movk x0, #127, lsl #16                       // 13544
	dup v0.4s, w0                                // 13548
	ldr x1, [x28, #16]                           // 13552 a_len
	and x2, x1, #0x3                             // 13556
	sub x2, x1, x2                               // 13560
	cmp x2, #0                                   // 13564
	b.ls .L13628                                 // 13568
	mov x27, #0                                  // 13572
	ldr x26, [x28, #8]                           // 13576 a
	ldr x25, [x28, #24]                          // 13580 b
.L13584:
	add x0, x26, x27, lsl #2                     // 13584
	ldr q1, [x0]                                 // 13588
	add v1.4s, v1.4s, v0.4s                      // 13592
	add x0, x25, x27, lsl #2                     // 13596
	ldr q2, [x0]                                 // 13600
	sub v1.4s, v1.4s, v2.4s                      // 13604
	add x0, x26, x27, lsl #2                     // 13608
	str q1, [x0]                                 // 13612
	add x27, x27, #4                             // 13616
	cmp x27, x2                                  // 13620
	b.lo .L13584                                 // 13624
.L13628:
	cmp x2, x1                                   // 13628
	b.hs .L13696                                 // 13632
	ldr x27, [x28, #8]                           // 13636 a
	ldr x26, [x28, #24]                          // 13640 b
	mov x25, #57345                              // 13644
	movk x25, #127, lsl #16                      // 13648
.L13652:
	ldr s16, [x27, x2, lsl #2]                   // 13652 a
	mov x0, v16.d[0]                             // 13656
	add w0, w0, w25                              // 13660
	ldr s16, [x26, x2, lsl #2]                   // 13664 b
	mov x3, v16.d[0]                             // 13668
	sub w0, w0, w3                               // 13672
	add x3, x27, x2, lsl #2                      // 13676
	str w0, [x3]                                 // 13680
	add x2, x2, #1                               // 13684
	cmp x2, x1                                   // 13688
	b.lo .L13652                                 // 13692
.L13696:
	mov x0, #0                                   // 13696
	ldr x30, [sp], #16                           // 13700
	ret                                          // 13704
	.fill 4, 1, 0

// high11(uint32_t w[restrict 1792], const uint32_t v[1792])
// frame of 32 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_high11:
	str x30, [sp, #-16]!                         // 13712
	// for (uint64_t i = 0; i < 1792; i++) {
	//   w[i] = w[i] + 8381441 - (v[i] >> 11);
	// }
	mov x0, #58369                               // 13716
	movk x0, #127, lsl #16                       // 13720
	dup v0.4s, w0                                // 13724
	mov x27, #0                                  // 13728
	ldr x26, [x28, #8]                           // 13732 w
	ldr x25, [x28, #16]                          // 13736 v
.L13740:
	add x0, x26, x27, lsl #2                     // 13740
	ldr q1, [x0]                                 // 13744
	add v1.4s, v1.4s, v0.4s                      // 13748
	add x0, x25, x27, lsl #2                     // 13752
	ldr q2, [x0]                                 // 13756
	ushr v2.4s, v2.4s, #11                       // 13760
	sub v1.4s, v1.4s, v2.4s                      // 13764
	add x0, x26, x27, lsl #2                     // 13768
	str q1, [x0]                                 // 13772
	add x27, x27, #4                             // 13776
	cmp x27, #1792                               // 13780
	b.lo .L13740                                 // 13784
	mov x0, #0                                   // 13788
	ldr x30, [sp], #16                           // 13792
	ret                                          // 13796
	.fill 8, 1, 0

// lift11(uint32_t a[restrict 1792])
// frame of 16 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_lift11:
	str x30, [sp, #-16]!                         // 13808
	// for (uint64_t i = 0; i < 1792; i++) {
	//   a[i] += 2098176;
	// }
	mov x0, #1024                                // 13812
	movk x0, #32, lsl #16                        // 13816
	dup v0.4s, w0                                // 13820
	mov x27, #0                                  // 13824
	ldr x26, [x28, #8]                           // 13828 a
.L13832:
	add x0, x26, x27, lsl #2                     // 13832
	ldr q1, [x0]                                 // 13836
	add v1.4s, v1.4s, v0.4s                      // 13840
	add x0, x26, x27, lsl #2                     // 13844
	str q1, [x0]                                 // 13848
	add x27, x27, #4                             // 13852
	cmp x27, #1792                               // 13856
	b.lo .L13832                                 // 13860
	mov x0, #0                                   // 13864
	ldr x30, [sp], #16                           // 13868
	ret                                          // 13872
	.fill 12, 1, 0

// fcmul(uint32_t *restrict v, uint64_t v_len, const uint32_t *s, uint64_t s_len, const uint32_t c[256])
// frame of 48 bytes at x28: arguments and saved values from 0
m_fcmul:
	str x30, [sp, #-16]!                         // 13888
	// for (uint64_t i = 0, i_end = v_len >> 8; i < i_end; i++) {
	ldr x0, [x28, #16]                           // 13892 v_len
	lsr x0, x0, #8                               // 13896
	cmp x0, #0                                   // 13900
	b.ls .L14092                                 // 13904
	str x0, [x28, #16]                           // 13908 i_end
	mov x27, #0                                  // 13912
	ldr x26, [x28, #8]                           // 13916 v
	ldr x25, [x28, #24]                          // 13920 s
	ldr x24, [x28, #40]                          // 13924 c
.L13928:
	//   for (uint64_t j = 0; j < 256; j++) {
	mov x23, #0                                  // 13928
	mov x22, #256                                // 13932
	mov x21, #57343                              // 13936
	movk x21, #64639, lsl #16                    // 13940
	mov x20, #57345                              // 13944
	movk x20, #127, lsl #16                      // 13948
.L13952:
	//     uint32_t mont_r = p_mont((uint64_t)c[j] * s[256 * i + j]);   [c=x24 j=x23 i=x27 s=x25]
	ldr s16, [x24, x23, lsl #2]                  // 13952 c
	mov x0, v16.d[0]                             // 13956
	mul x1, x22, x27                             // 13960
	add x1, x1, x23                              // 13964
	ldr s16, [x25, x1, lsl #2]                   // 13968 s
	mov x1, v16.d[0]                             // 13972
	mul x0, x0, x1                               // 13976
	//       mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x0]
	mov w1, w0                                   // 13980
	mul w1, w1, w21                              // 13984
	//       mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x1 p=x0]
	mul x1, x1, x20                              // 13988
	add x0, x0, x1                               // 13992
	lsr x0, x0, #32                              // 13996
	//     v[256 * i + j] = mont_r;   [i=x27 j=x23 v=x26 mont_r=x0]
	mul x1, x22, x27                             // 14000
	add x1, x1, x23                              // 14004
	str w0, [x26, x1, lsl #2]                    // 14008 v
	//   }   [j=x23]
	add x23, x23, #1                             // 14012
	cmp x23, #256                                // 14016
	b.lo .L13952                                 // 14020
	//   p_backward(v + 256 * i);   [i=x27 v=x26]
	mul x0, x22, x27                             // 14024
	add x0, x26, x0, lsl #2                      // 14028
	str x27, [x28, #32]                          // 14032 i
	str x0, [x28, #56]                           // 14036 argument a
	ldr x0, [x28]                                // 14040 io
	str x0, [x28, #48]                           // 14044 argument io
	add x28, x28, #48                            // 14048
	bl m_backward                                // 14052
	sub x28, x28, #48                            // 14056
	// }
	ldr x0, [x28, #32]                           // 14060 i
	add x27, x0, #1                              // 14064
	ldr x26, [x28, #8]                           // 14068 v
	ldr x25, [x28, #24]                          // 14072 s
	ldr x24, [x28, #40]                          // 14076 c
	ldr x0, [x28, #16]                           // 14080 i_end
	cmp x27, x0                                  // 14084
	b.lo .L13928                                 // 14088
.L14092:
	mov x0, #0                                   // 14092
	ldr x30, [sp], #16                           // 14096
	ret                                          // 14100
	.fill 8, 1, 0

// open_ball(uint32_t c[restrict 256], const uint8_t ct[64])
// frame of 416 bytes at x28: arguments and saved values from 0, s from 32
m_open_ball:
	str x30, [sp, #-16]!                         // 14112
	eor v0.16b, v0.16b, v0.16b                   // 14116
	add x0, x28, #32                             // 14120 &s
	add x1, x28, #416                            // 14124 &next frame
.L14128:
	str q0, [x0]                                 // 14128 zeros
	add x0, x0, #16                              // 14132
	cmp x0, x1                                   // 14136
	b.lo .L14128                                 // 14140
	// p_shake256_1(ct, 64, s, 384);
	ldr x0, [x28]                                // 14144 io
	str x0, [x28, #416]                          // 14148 argument io
	ldr x2, [x28, #16]                           // 14152 ct
	str x2, [x28, #424]                          // 14156 argument m0
	mov x2, #64                                  // 14160
	str x2, [x28, #432]                          // 14164 argument m0_len
	add x3, x28, #32                             // 14168 &s
	str x3, [x28, #440]                          // 14172 argument out
	mov x4, #384                                 // 14176
	str x4, [x28, #448]                          // 14180 argument out_len
	add x28, x28, #416                           // 14184
	bl m_shake256_1                              // 14188
	sub x28, x28, #416                           // 14192
	// p_vzero(c, 256);
	ldr x0, [x28]                                // 14196 io
	str x0, [x28, #416]                          // 14200 argument io
	ldr x1, [x28, #8]                            // 14204 c
	str x1, [x28, #424]                          // 14208 argument a
	mov x2, #256                                 // 14212
	str x2, [x28, #432]                          // 14216 argument a_len
	add x28, x28, #416                           // 14220
	bl m_vzero                                   // 14224
	sub x28, x28, #416                           // 14228
	// uint64_t signs = p_load64(s);
	//   load64: uint32_t load32_r = p_load32(s);
	//   load64: uint32_t load32_r_2 = p_load32(s + 4);
	//   load64: return load32_r + ((uint64_t)load32_r_2 << 32);
	ldr x0, [x28, #32]                           // 14232 s
	// uint64_t i = 196;
	// for (uint64_t t = 8; t < 384; t++) {
	mov x27, #196                                // 14236
	mov x26, #8                                  // 14240
	ldr x25, [x28, #8]                           // 14244 c
	add x24, x28, #32                            // 14248 &s
	mov x23, #57343                              // 14252
	movk x23, #127, lsl #16                      // 14256
.L14260:
	//   uint64_t j = s[t];   [t=x26]
	ldrb w1, [x24, x26]                          // 14260 s
	//   if (i < 256 && j <= i) {   [i=x27 j=x1]
	cmp x27, #256                                // 14264
	cset w2, lo                                  // 14268
	cmp x1, x27                                  // 14272
	cset w3, ls                                  // 14276
	and w2, w2, w3                               // 14280
	cmp x2, #0                                   // 14284
	b.eq .L14332                                 // 14288
	//     c[i] = c[j];   [c=x25 j=x1 i=x27]
	ldr s16, [x25, x1, lsl #2]                   // 14292 c
	mov x2, v16.d[0]                             // 14296
	str w2, [x25, x27, lsl #2]                   // 14300 c
	//     c[j] = (uint32_t)(1 + 8380415 * ((signs >> (i - 196)) & 1));   [i=x27 signs=x0 c=x25 j=x1]
	sub x2, x27, #196                            // 14304
	lsr x2, x0, x2                               // 14308
	and x2, x2, #0x1                             // 14312
	mul x2, x23, x2                              // 14316
	add x2, x2, #1                               // 14320
	str w2, [x25, x1, lsl #2]                    // 14324 c
	//     i += 1;   [i=x27]
	add x27, x27, #1                             // 14328
.L14332:
	// }   [t=x26]
	add x26, x26, #1                             // 14332
	cmp x26, #384                                // 14336
	b.lo .L14260                                 // 14340
	// p_fntt(c);   [c=x25]
	str x27, [x28, #16]                          // 14344 i
	str x25, [x28, #424]                         // 14348 argument a
	ldr x0, [x28]                                // 14352 io
	str x0, [x28, #416]                          // 14356 argument io
	add x28, x28, #416                           // 14360
	bl m_fntt                                    // 14364
	sub x28, x28, #416                           // 14368
	// return i >> 8;
	ldr x0, [x28, #16]                           // 14372 i
	lsr x0, x0, #8                               // 14376
	ldr x30, [sp], #16                           // 14380
	ret                                          // 14384
	.fill 12, 1, 0

// vzero(uint32_t *restrict a, uint64_t a_len)
// frame of 32 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_vzero:
	str x30, [sp, #-16]!                         // 14400
	// for (uint64_t i = 0; i < a_len; i++) {
	//   a[i] = 0;
	// }
	ldr x0, [x28, #16]                           // 14404 a_len
	and x1, x0, #0x3                             // 14408
	sub x1, x0, x1                               // 14412
	cmp x1, #0                                   // 14416
	b.ls .L14456                                 // 14420
	mov x27, #0                                  // 14424
	ldr x26, [x28, #8]                           // 14428 a
.L14432:
	add x2, x26, x27, lsl #2                     // 14432
	eor v0.16b, v0.16b, v0.16b                   // 14436
	str q0, [x2]                                 // 14440
	add x27, x27, #4                             // 14444
	cmp x27, x1                                  // 14448
	b.lo .L14432                                 // 14452
.L14456:
	cmp x1, x0                                   // 14456
	b.hs .L14492                                 // 14460
	ldr x27, [x28, #8]                           // 14464 a
	mov x26, #0                                  // 14468
.L14472:
	add x2, x27, x1, lsl #2                      // 14472
	str w26, [x2]                                // 14476
	add x1, x1, #1                               // 14480
	cmp x1, x0                                   // 14484
	b.lo .L14472                                 // 14488
.L14492:
	mov x0, #0                                   // 14492
	ldr x30, [sp], #16                           // 14496
	ret                                          // 14500
	.fill 8, 1, 0

// commit_to(uint64_t k, uint8_t ct[restrict 64], uint32_t y[restrict 1792], uint32_t w[restrict 2048], const uint32_t A[14336], const uint8_t mu[64], const uint8_t rho[64])
// frame of 1088 bytes at x28: arguments and saved values from 0, b from 64
m_commit_to:
	str x30, [sp, #-16]!                         // 14512
	eor v0.16b, v0.16b, v0.16b                   // 14516
	add x0, x28, #64                             // 14520 &b
	add x1, x28, #1088                           // 14524 &next frame
.L14528:
	str q0, [x0]                                 // 14528 zeros
	add x0, x0, #16                              // 14532
	cmp x0, x1                                   // 14536
	b.lo .L14528                                 // 14540
	// p_mask(k, y, rho);
	ldr x0, [x28]                                // 14544 io
	str x0, [x28, #1088]                         // 14548 argument io
	ldr x2, [x28, #8]                            // 14552 k
	str x2, [x28, #1096]                         // 14556 argument k
	ldr x2, [x28, #24]                           // 14560 y
	str x2, [x28, #1104]                         // 14564 argument y
	ldr x3, [x28, #56]                           // 14568 rho
	str x3, [x28, #1112]                         // 14572 argument rho
	add x28, x28, #1088                          // 14576
	bl m_mask                                    // 14580
	sub x28, x28, #1088                          // 14584
	// p_famul(w, A, y);
	ldr x0, [x28]                                // 14588 io
	str x0, [x28, #1088]                         // 14592 argument io
	ldr x1, [x28, #32]                           // 14596 w
	str x1, [x28, #1096]                         // 14600 argument w
	ldr x2, [x28, #40]                           // 14604 A
	str x2, [x28, #1104]                         // 14608 argument A
	ldr x2, [x28, #24]                           // 14612 y
	str x2, [x28, #1112]                         // 14616 argument y
	add x28, x28, #1088                          // 14620
	bl m_famul                                   // 14624
	sub x28, x28, #1088                          // 14628
	// for (uint64_t n = 0; n < 1024; n++) {
	mov x27, #0                                  // 14632
	ldr x26, [x28, #32]                          // 14636 w
	mov x25, #2                                  // 14640
	mov x24, #1025                               // 14644
	add x23, x28, #64                            // 14648 &b
	mov x22, #16                                 // 14652
.L14656:
	//   uint32_t top_r = p_top(w[2 * n]);   [n=x27 w=x26]
	mul x0, x25, x27                             // 14656
	ldr s16, [x26, x0, lsl #2]                   // 14660 w
	mov x0, v16.d[0]                             // 14664
	//     top: return (((a + 127) >> 7) * 1025 + 2097152) >> 22;   [a=x0]
	add w0, w0, #127                             // 14668
	lsr w0, w0, #7                               // 14672
	mul w0, w0, w24                              // 14676
	add w0, w0, #512, lsl #12                    // 14680
	lsr w0, w0, #22                              // 14684
	//   uint32_t top_r_2 = p_top(w[2 * n + 1]);   [n=x27 w=x26]
	mul x1, x25, x27                             // 14688
	add x2, x26, #4                              // 14692
	ldr s16, [x2, x1, lsl #2]                    // 14696
	mov x1, v16.d[0]                             // 14700
	//     top: return (((a + 127) >> 7) * 1025 + 2097152) >> 22;   [a=x1]
	add w1, w1, #127                             // 14704
	lsr w1, w1, #7                               // 14708
	mul w1, w1, w24                              // 14712
	add w1, w1, #512, lsl #12                    // 14716
	lsr w1, w1, #22                              // 14720
	//   b[n] = (uint8_t)((top_r & 15) + 16 * (top_r_2 & 15));   [top_r=x0 top_r_2=x1 n=x27]
	and w0, w0, #0xf                             // 14724
	and w1, w1, #0xf                             // 14728
	mul w1, w22, w1                              // 14732
	add w0, w0, w1                               // 14736
	strb w0, [x23, x27]                          // 14740 b
	// }   [n=x27]
	add x27, x27, #1                             // 14744
	cmp x27, #1024                               // 14748
	b.lo .L14656                                 // 14752
	// p_shake256_2(mu, 64, b, 1024, ct, 64);
	str x23, [x28, #1112]                        // 14756 argument m1
	ldr x0, [x28]                                // 14760 io
	str x0, [x28, #1088]                         // 14764 argument io
	ldr x0, [x28, #48]                           // 14768 mu
	str x0, [x28, #1096]                         // 14772 argument m0
	mov x0, #64                                  // 14776
	str x0, [x28, #1104]                         // 14780 argument m0_len
	mov x1, #1024                                // 14784
	str x1, [x28, #1120]                         // 14788 argument m1_len
	ldr x2, [x28, #16]                           // 14792 ct
	str x2, [x28, #1128]                         // 14796 argument out
	str x0, [x28, #1136]                         // 14800 argument out_len
	add x28, x28, #1088                          // 14804
	bl m_shake256_2                              // 14808
	sub x28, x28, #1088                          // 14812
	mov x0, #0                                   // 14816
	ldr x30, [sp], #16                           // 14820
	ret                                          // 14824
	.fill 4, 1, 0

// mask(uint64_t k, uint32_t y[restrict 1792], const uint8_t rho[64])
// frame of 704 bytes at x28: arguments and saved values from 0, b from 48, ix from 688
m_mask:
	str x30, [sp, #-16]!                         // 14832
	eor v0.16b, v0.16b, v0.16b                   // 14836
	add x0, x28, #48                             // 14840 &b
	add x1, x28, #704                            // 14844 &next frame
.L14848:
	str q0, [x0]                                 // 14848 zeros
	add x0, x0, #16                              // 14852
	cmp x0, x1                                   // 14856
	b.lo .L14848                                 // 14860
	// for (uint64_t r = 0; r < 7; r++) {
	mov x27, #0                                  // 14864
	ldr x26, [x28]                               // 14868 io
	ldr x25, [x28, #8]                           // 14872 k
	ldr x24, [x28, #24]                          // 14876 rho
.L14880:
	//   ix[0] = (uint8_t)(k + r);   [k=x25 r=x27]
	add x0, x25, x27                             // 14880
	uxtb w0, w0                                  // 14884
	strb w0, [x28, #688]                         // 14888 ix
	//   ix[1] = (uint8_t)((k + r) >> 8);   [k=x25 r=x27]
	add x0, x25, x27                             // 14892
	lsr x0, x0, #8                               // 14896
	uxtb w0, w0                                  // 14900
	strb w0, [x28, #689]                         // 14904 ix+1
	//   p_shake256_2(rho, 64, ix, 2, b, 640);   [rho=x24 io=x26]
	str x27, [x28, #32]                          // 14908 r
	str x26, [x28, #704]                         // 14912 argument io
	str x24, [x28, #712]                         // 14916 argument m0
	mov x0, #64                                  // 14920
	str x0, [x28, #720]                          // 14924 argument m0_len
	add x1, x28, #688                            // 14928 &ix
	str x1, [x28, #728]                          // 14932 argument m1
	mov x2, #2                                   // 14936
	str x2, [x28, #736]                          // 14940 argument m1_len
	add x3, x28, #48                             // 14944 &b
	str x3, [x28, #744]                          // 14948 argument out
	mov x4, #640                                 // 14952
	str x4, [x28, #752]                          // 14956 argument out_len
	add x28, x28, #704                           // 14960
	bl m_shake256_2                              // 14964
	sub x28, x28, #704                           // 14968
	//   p_unpack20(y + 256 * r, 256, b, 640);
	mov x0, #256                                 // 14972
	ldr x1, [x28, #32]                           // 14976 r
	mul x2, x0, x1                               // 14980
	ldr x3, [x28, #16]                           // 14984 y
	add x2, x3, x2, lsl #2                       // 14988
	str x2, [x28, #712]                          // 14992 argument a
	str x0, [x28, #720]                          // 14996 argument a_len
	ldr x2, [x28]                                // 15000 io
	str x2, [x28, #704]                          // 15004 argument io
	add x4, x28, #48                             // 15008 &b
	str x4, [x28, #728]                          // 15012 argument o
	mov x5, #640                                 // 15016
	str x5, [x28, #736]                          // 15020 argument o_len
	add x28, x28, #704                           // 15024
	bl m_unpack20                                // 15028
	sub x28, x28, #704                           // 15032
	// }
	ldr x0, [x28, #32]                           // 15036 r
	add x27, x0, #1                              // 15040
	ldr x26, [x28]                               // 15044 io
	ldr x25, [x28, #8]                           // 15048 k
	ldr x24, [x28, #24]                          // 15052 rho
	cmp x27, #7                                  // 15056
	b.lo .L14880                                 // 15060
	// p_ffrom(524288, y, 1792);   [io=x26]
	str x26, [x28, #704]                         // 15064 argument io
	mov x0, #524288                              // 15068
	str x0, [x28, #712]                          // 15072 argument x
	ldr x1, [x28, #16]                           // 15076 y
	str x1, [x28, #720]                          // 15080 argument a
	mov x1, #1792                                // 15084
	str x1, [x28, #728]                          // 15088 argument a_len
	add x28, x28, #704                           // 15092
	bl m_ffrom                                   // 15096
	sub x28, x28, #704                           // 15100
	mov x0, #0                                   // 15104
	ldr x30, [sp], #16                           // 15108
	ret                                          // 15112
	.fill 4, 1, 0

// unpack20(uint32_t *restrict a, uint64_t a_len, const uint8_t *o, uint64_t o_len)
// frame of 48 bytes at x28: arguments and saved values from 0
m_unpack20:
	str x30, [sp, #-16]!                         // 15120
	// for (uint64_t i = 0, i_end = a_len >> 1; i < i_end; i++) {
	ldr x0, [x28, #16]                           // 15124 a_len
	lsr x0, x0, #1                               // 15128
	cmp x0, #0                                   // 15132
	b.ls .L15236                                 // 15136
	mov x27, #0                                  // 15140
	ldr x26, [x28, #8]                           // 15144 a
	ldr x25, [x28, #24]                          // 15148 o
	mov x24, #5                                  // 15152
	mov x23, #2                                  // 15156
.L15160:
	//   uint32_t load32_r = p_load32(o + 5 * i);   [i=x27 o=x25]
	mul x1, x24, x27                             // 15160
	add x1, x25, x1                              // 15164
	//     load32: return s[0] + ((uint32_t)s[1] << 8) + ((uint32_t)s[2] << 16) + ((uint32_t)s[3] << 24);
	ldr s16, [x1]                                // 15168
	mov x1, v16.d[0]                             // 15172
	//   a[2 * i] = load32_r & 0xfffff;   [i=x27 load32_r=x1 a=x26]
	mul x2, x23, x27                             // 15176
	and w1, w1, #0xfffff                         // 15180
	str w1, [x26, x2, lsl #2]                    // 15184 a
	//   uint32_t load32_r_2 = p_load32(o + (5 * i + 1));   [i=x27 o=x25]
	mul x1, x24, x27                             // 15188
	add x2, x25, #1                              // 15192
	add x1, x2, x1                               // 15196
	//     load32: return s[0] + ((uint32_t)s[1] << 8) + ((uint32_t)s[2] << 16) + ((uint32_t)s[3] << 24);
	ldr s16, [x1]                                // 15200
	mov x1, v16.d[0]                             // 15204
	//   a[2 * i + 1] = load32_r_2 >> 12;   [i=x27 load32_r_2=x1 a=x26]
	mul x2, x23, x27                             // 15208
	lsr w1, w1, #12                              // 15212
	add x3, x26, #4                              // 15216
	str w1, [x3, x2, lsl #2]                     // 15220
	// }   [i=x27 i_end=x0]
	add x27, x27, #1                             // 15224
	cmp x27, x0                                  // 15228
	b.lo .L15160                                 // 15232
.L15236:
	mov x0, #0                                   // 15236
	ldr x30, [sp], #16                           // 15240
	ret                                          // 15244
	.fill 16, 1, 0

// unpack13(uint32_t *restrict a, uint64_t a_len, const uint8_t *o, uint64_t o_len)
// frame of 48 bytes at x28: arguments and saved values from 0
m_unpack13:
	str x30, [sp, #-16]!                         // 15264
	// for (uint64_t i = 0, i_end = a_len >> 3; i < i_end; i++) {
	ldr x0, [x28, #16]                           // 15268 a_len
	lsr x0, x0, #3                               // 15272
	cmp x0, #0                                   // 15276
	b.ls .L15492                                 // 15280
	mov x27, #0                                  // 15284
	ldr x26, [x28, #8]                           // 15288 a
	ldr x25, [x28, #24]                          // 15292 o
	mov x24, #8                                  // 15296
	mov x23, #13                                 // 15300
.L15304:
	//   uint64_t x = p_load64(o + 13 * i);   [i=x27 o=x25]
	mul x1, x23, x27                             // 15304
	add x1, x25, x1                              // 15308
	//     load64: uint32_t load32_r = p_load32(s);
	//     load64: uint32_t load32_r_2 = p_load32(s + 4);
	//     load64: return load32_r + ((uint64_t)load32_r_2 << 32);
	ldr x1, [x1]                                 // 15312
	//   uint64_t y = p_load64(o + (13 * i + 5));   [i=x27 o=x25]
	mul x2, x23, x27                             // 15316
	add x3, x25, #5                              // 15320
	add x2, x3, x2                               // 15324
	//     load64: uint32_t load32_r = p_load32(s);
	//     load64: uint32_t load32_r_2 = p_load32(s + 4);
	//     load64: return load32_r + ((uint64_t)load32_r_2 << 32);
	ldr x2, [x2]                                 // 15328
	//   a[8 * i] = (uint32_t)(x & 0x1fff);   [i=x27 x=x1 a=x26]
	mul x3, x24, x27                             // 15332
	and x4, x1, #0x1fff                          // 15336
	str w4, [x26, x3, lsl #2]                    // 15340 a
	//   a[8 * i + 1] = (uint32_t)((x >> 13) & 0x1fff);   [i=x27 x=x1 a=x26]
	mul x3, x24, x27                             // 15344
	lsr x4, x1, #13                              // 15348
	and x4, x4, #0x1fff                          // 15352
	add x5, x26, #4                              // 15356
	str w4, [x5, x3, lsl #2]                     // 15360
	//   a[8 * i + 2] = (uint32_t)((x >> 26) & 0x1fff);   [i=x27 x=x1 a=x26]
	mul x3, x24, x27                             // 15364
	lsr x4, x1, #26                              // 15368
	and x4, x4, #0x1fff                          // 15372
	add x5, x26, #8                              // 15376
	str w4, [x5, x3, lsl #2]                     // 15380
	//   a[8 * i + 3] = (uint32_t)((x >> 39) & 0x1fff);   [i=x27 x=x1 a=x26]
	mul x3, x24, x27                             // 15384
	lsr x1, x1, #39                              // 15388
	and x1, x1, #0x1fff                          // 15392
	add x4, x26, #12                             // 15396
	str w1, [x4, x3, lsl #2]                     // 15400
	//   a[8 * i + 4] = (uint32_t)((y >> 12) & 0x1fff);   [i=x27 y=x2 a=x26]
	mul x1, x24, x27                             // 15404
	lsr x3, x2, #12                              // 15408
	and x3, x3, #0x1fff                          // 15412
	add x4, x26, #16                             // 15416
	str w3, [x4, x1, lsl #2]                     // 15420
	//   a[8 * i + 5] = (uint32_t)((y >> 25) & 0x1fff);   [i=x27 y=x2 a=x26]
	mul x1, x24, x27                             // 15424
	lsr x3, x2, #25                              // 15428
	and x3, x3, #0x1fff                          // 15432
	add x4, x26, #20                             // 15436
	str w3, [x4, x1, lsl #2]                     // 15440
	//   a[8 * i + 6] = (uint32_t)((y >> 38) & 0x1fff);   [i=x27 y=x2 a=x26]
	mul x1, x24, x27                             // 15444
	lsr x3, x2, #38                              // 15448
	and x3, x3, #0x1fff                          // 15452
	add x4, x26, #24                             // 15456
	str w3, [x4, x1, lsl #2]                     // 15460
	//   a[8 * i + 7] = (uint32_t)(y >> 51);   [i=x27 y=x2 a=x26]
	mul x1, x24, x27                             // 15464
	lsr x2, x2, #51                              // 15468
	add x3, x26, #28                             // 15472
	str w2, [x3, x1, lsl #2]                     // 15476
	// }   [i=x27 i_end=x0]
	add x27, x27, #1                             // 15480
	cmp x27, x0                                  // 15484
	b.lo .L15304                                 // 15488
.L15492:
	mov x0, #0                                   // 15492
	ldr x30, [sp], #16                           // 15496
	ret                                          // 15500
	.fill 16, 1, 0

// secrets(uint32_t s[restrict 2048], const uint8_t x[1440])
// frame of 7200 bytes at x28: arguments and saved values from 0, t from 32
m_secrets:
	str x30, [sp, #-16]!                         // 15520
	eor v0.16b, v0.16b, v0.16b                   // 15524
	add x0, x28, #32                             // 15528 &t
	add x1, x28, #1, lsl #12                     // 15532
	add x1, x1, #3104                            // 15536 &next frame
.L15540:
	str q0, [x0]                                 // 15540 zeros
	add x0, x0, #16                              // 15544
	cmp x0, x1                                   // 15548
	b.lo .L15540                                 // 15552
	// p_unpack3(t, 1792, x, 672);
	ldr x0, [x28]                                // 15556 io
	str x0, [x28, #7200]                         // 15560 argument io
	add x2, x28, #32                             // 15564 &t
	str x2, [x28, #7208]                         // 15568 argument a
	mov x3, #1792                                // 15572
	str x3, [x28, #7216]                         // 15576 argument a_len
	ldr x4, [x28, #16]                           // 15580 x
	str x4, [x28, #7224]                         // 15584 argument o
	mov x5, #672                                 // 15588
	str x5, [x28, #7232]                         // 15592 argument o_len
	add x28, x28, #1, lsl #12                    // 15596
	add x28, x28, #3104                          // 15600
	bl m_unpack3                                 // 15604
	sub x28, x28, #1, lsl #12                    // 15608
	sub x28, x28, #3104                          // 15612
	// p_unpack3(s, 2048, x + 672, 768);
	ldr x0, [x28, #16]                           // 15616 x
	add x0, x0, #672                             // 15620
	str x0, [x28, #7224]                         // 15624 argument o
	ldr x0, [x28]                                // 15628 io
	str x0, [x28, #7200]                         // 15632 argument io
	ldr x1, [x28, #8]                            // 15636 s
	str x1, [x28, #7208]                         // 15640 argument a
	mov x2, #2048                                // 15644
	str x2, [x28, #7216]                         // 15648 argument a_len
	mov x3, #768                                 // 15652
	str x3, [x28, #7232]                         // 15656 argument o_len
	add x28, x28, #1, lsl #12                    // 15660
	add x28, x28, #3104                          // 15664
	bl m_unpack3                                 // 15668
	sub x28, x28, #1, lsl #12                    // 15672
	sub x28, x28, #3104                          // 15676
	// p_joint(s, t);
	ldr x0, [x28]                                // 15680 io
	str x0, [x28, #7200]                         // 15684 argument io
	ldr x1, [x28, #8]                            // 15688 s
	str x1, [x28, #7208]                         // 15692 argument a
	add x2, x28, #32                             // 15696 &t
	str x2, [x28, #7216]                         // 15700 argument b
	add x28, x28, #1, lsl #12                    // 15704
	add x28, x28, #3104                          // 15708
	bl m_joint                                   // 15712
	sub x28, x28, #1, lsl #12                    // 15716
	sub x28, x28, #3104                          // 15720
	// p_turn(2, s + 1792, 256);
	ldr x0, [x28, #8]                            // 15724 s
	mov x1, #7168                                // 15728
	add x2, x0, x1                               // 15732
	str x2, [x28, #7216]                         // 15736 argument a
	ldr x2, [x28]                                // 15740 io
	str x2, [x28, #7200]                         // 15744 argument io
	mov x3, #2                                   // 15748
	str x3, [x28, #7208]                         // 15752 argument x
	mov x4, #256                                 // 15756
	str x4, [x28, #7224]                         // 15760 argument a_len
	add x28, x28, #1, lsl #12                    // 15764
	add x28, x28, #3104                          // 15768
	bl m_turn                                    // 15772
	sub x28, x28, #1, lsl #12                    // 15776
	sub x28, x28, #3104                          // 15780
	// p_lower(s, 2048);
	ldr x0, [x28]                                // 15784 io
	str x0, [x28, #7200]                         // 15788 argument io
	ldr x1, [x28, #8]                            // 15792 s
	str x1, [x28, #7208]                         // 15796 argument a
	mov x2, #2048                                // 15800
	str x2, [x28, #7216]                         // 15804 argument a_len
	add x28, x28, #1, lsl #12                    // 15808
	add x28, x28, #3104                          // 15812
	bl m_lower                                   // 15816
	sub x28, x28, #1, lsl #12                    // 15820
	sub x28, x28, #3104                          // 15824
	// p_fntts(s, 2048);
	ldr x0, [x28]                                // 15828 io
	str x0, [x28, #7200]                         // 15832 argument io
	ldr x0, [x28, #8]                            // 15836 s
	str x0, [x28, #7208]                         // 15840 argument a
	mov x0, #2048                                // 15844
	str x0, [x28, #7216]                         // 15848 argument a_len
	add x28, x28, #1, lsl #12                    // 15852
	add x28, x28, #3104                          // 15856
	bl m_fntts                                   // 15860
	sub x28, x28, #1, lsl #12                    // 15864
	sub x28, x28, #3104                          // 15868
	mov x0, #0                                   // 15872
	ldr x30, [sp], #16                           // 15876
	ret                                          // 15880
	.fill 4, 1, 0

// fntts(uint32_t *restrict a, uint64_t a_len)
// frame of 32 bytes at x28: arguments and saved values from 0
m_fntts:
	str x30, [sp, #-16]!                         // 15888
	// for (uint64_t i = 0, i_end = a_len >> 8; i < i_end; i++) {
	ldr x0, [x28, #16]                           // 15892 a_len
	lsr x0, x0, #8                               // 15896
	cmp x0, #0                                   // 15900
	b.ls .L15988                                 // 15904
	str x0, [x28, #16]                           // 15908 i_end
	mov x27, #0                                  // 15912
	ldr x26, [x28]                               // 15916 io
	ldr x25, [x28, #8]                           // 15920 a
.L15924:
	//   p_fntt(a + 256 * i);   [i=x27 a=x25 io=x26]
	mov x0, #256                                 // 15924
	mul x1, x0, x27                              // 15928
	add x1, x25, x1, lsl #2                      // 15932
	str x27, [x28, #24]                          // 15936 i
	str x26, [x28, #32]                          // 15940 argument io
	str x1, [x28, #40]                           // 15944 argument a
	add x28, x28, #32                            // 15948
	bl m_fntt                                    // 15952
	sub x28, x28, #32                            // 15956
	// }
	ldr x0, [x28, #24]                           // 15960 i
	add x27, x0, #1                              // 15964
	ldr x26, [x28]                               // 15968 io
	ldr x25, [x28, #8]                           // 15972 a
	ldr x0, [x28, #16]                           // 15976 i_end
	cmp x27, x0                                  // 15980
	b.lo .L15924                                 // 15984
.L15988:
	mov x0, #0                                   // 15988
	ldr x30, [sp], #16                           // 15992
	ret                                          // 15996
	.fill 16, 1, 0

// fntt(uint32_t a[restrict 256])
// frame of 16 bytes at x28: arguments and saved values from 0
m_fntt:
	str x30, [sp, #-16]!                         // 16016
	// p_forth(a);
	ldr x0, [x28]                                // 16020 io
	str x0, [x28, #16]                           // 16024 argument io
	ldr x1, [x28, #8]                            // 16028 a
	str x1, [x28, #24]                           // 16032 argument a
	add x28, x28, #16                            // 16036
	bl m_forth                                   // 16040
	sub x28, x28, #16                            // 16044
	// p_fold(a, 256);
	ldr x0, [x28]                                // 16048 io
	str x0, [x28, #16]                           // 16052 argument io
	ldr x1, [x28, #8]                            // 16056 a
	str x1, [x28, #24]                           // 16060 argument a
	mov x2, #256                                 // 16064
	str x2, [x28, #32]                           // 16068 argument a_len
	add x28, x28, #16                            // 16072
	bl m_fold                                    // 16076
	sub x28, x28, #16                            // 16080
	// p_lower(a, 256);
	ldr x0, [x28]                                // 16084 io
	str x0, [x28, #16]                           // 16088 argument io
	ldr x0, [x28, #8]                            // 16092 a
	str x0, [x28, #24]                           // 16096 argument a
	mov x0, #256                                 // 16100
	str x0, [x28, #32]                           // 16104 argument a_len
	add x28, x28, #16                            // 16108
	bl m_lower                                   // 16112
	sub x28, x28, #16                            // 16116
	mov x0, #0                                   // 16120
	ldr x30, [sp], #16                           // 16124
	ret                                          // 16128
	.fill 12, 1, 0

// joint(uint32_t a[restrict 1792], const uint32_t b[1792])
// frame of 32 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_joint:
	str x30, [sp, #-16]!                         // 16144
	// for (uint64_t i = 0; i < 1792; i++) {
	//   a[i] = 8384515 - b[i] - (a[i] << 11);
	// }
	mov x0, #61443                               // 16148
	movk x0, #127, lsl #16                       // 16152
	dup v0.4s, w0                                // 16156
	mov x27, #0                                  // 16160
	ldr x26, [x28, #8]                           // 16164 a
	ldr x25, [x28, #16]                          // 16168 b
.L16172:
	add x0, x25, x27, lsl #2                     // 16172
	ldr q1, [x0]                                 // 16176
	sub v1.4s, v0.4s, v1.4s                      // 16180
	add x0, x26, x27, lsl #2                     // 16184
	ldr q2, [x0]                                 // 16188
	shl v2.4s, v2.4s, #11                        // 16192
	sub v1.4s, v1.4s, v2.4s                      // 16196
	add x0, x26, x27, lsl #2                     // 16200
	str q1, [x0]                                 // 16204
	add x27, x27, #4                             // 16208
	cmp x27, #1792                               // 16212
	b.lo .L16172                                 // 16216
	mov x0, #0                                   // 16220
	ldr x30, [sp], #16                           // 16224
	ret                                          // 16228
	.fill 8, 1, 0

// unpack3(uint32_t *restrict a, uint64_t a_len, const uint8_t *o, uint64_t o_len)
// frame of 48 bytes at x28: arguments and saved values from 0
m_unpack3:
	str x30, [sp, #-16]!                         // 16240
	// p_unpack(3, a, a_len, o, o_len);
	ldr x0, [x28]                                // 16244 io
	str x0, [x28, #48]                           // 16248 argument io
	mov x0, #3                                   // 16252
	str x0, [x28, #56]                           // 16256 argument c
	ldr x1, [x28, #8]                            // 16260 a
	str x1, [x28, #64]                           // 16264 argument a
	ldr x1, [x28, #16]                           // 16268 a_len
	str x1, [x28, #72]                           // 16272 argument a_len
	ldr x1, [x28, #24]                           // 16276 o
	str x1, [x28, #80]                           // 16280 argument o
	ldr x1, [x28, #32]                           // 16284 o_len
	str x1, [x28, #88]                           // 16288 argument o_len
	add x28, x28, #48                            // 16292
	bl m_unpack                                  // 16296
	sub x28, x28, #48                            // 16300
	mov x0, #0                                   // 16304
	ldr x30, [sp], #16                           // 16308
	ret                                          // 16312
	.fill 4, 1, 0

// unpack(uint64_t c, uint32_t *restrict a, uint64_t a_len, const uint8_t *o, uint64_t o_len)
// frame of 48 bytes at x28: arguments and saved values from 0
m_unpack:
	str x30, [sp, #-16]!                         // 16320
	// uint64_t acc = 0;
	// for (uint64_t i = 0; i < a_len; i++) {
	ldr x0, [x28, #24]                           // 16324 a_len
	cmp x0, #0                                   // 16328
	b.ls .L16480                                 // 16332
	mov x27, #0                                  // 16336
	mov x26, x27                                 // 16340
	ldr x25, [x28, #8]                           // 16344 c
	ldr x24, [x28, #16]                          // 16348 a
	ldr x23, [x28, #32]                          // 16352 o
	mov x22, #8                                  // 16356
	mov x21, #1                                  // 16360
.L16364:
	//   for (uint64_t p = (i * c + 7) >> 3, p_end = ((i + 1) * c + 7) >> 3; p < p_end; p++) {   [i=x26 c=x25]
	mul x1, x26, x25                             // 16364
	add x1, x1, #7                               // 16368
	lsr x1, x1, #3                               // 16372
	add x2, x26, #1                              // 16376
	mul x2, x2, x25                              // 16380
	add x2, x2, #7                               // 16384
	lsr x2, x2, #3                               // 16388
	cmp x1, x2                                   // 16392
	b.hs .L16440                                 // 16396
.L16400:
	//     acc += (uint64_t)o[p] << (8 * p - i * c);   [o=x23 p=x1 i=x26 c=x25 acc=x27]
	ldr b16, [x23, x1]                           // 16400 o
	mov x3, v16.d[0]                             // 16404
	mul x4, x22, x1                              // 16408
	mul x5, x26, x25                             // 16412
	sub x4, x4, x5                               // 16416
	lsl x3, x3, x4                               // 16420
	add x27, x27, x3                             // 16424
	//   }   [p=x1 p_end=x2]
	add x1, x1, #1                               // 16428
	cmp x1, x2                                   // 16432
	b.lo .L16400                                 // 16436
.L16440:
	//   a[i] = (uint32_t)(acc & (((uint64_t)1 << c) - 1));   [c=x25 acc=x27 a=x24 i=x26]
	mov x1, #1                                   // 16440
	lsl x2, x1, x25                              // 16444
	sub x2, x2, #1                               // 16448
	and x2, x27, x2                              // 16452
	str w2, [x24, x26, lsl #2]                   // 16456 a
	//   acc = acc >> c;   [acc=x27 c=x25]
	lsr x27, x27, x25                            // 16460
	// }   [i=x26]
	add x26, x26, #1                             // 16464
	mov x21, x1                                  // 16468
	cmp x26, x0                                  // 16472
	b.lo .L16364                                 // 16476
.L16480:
	mov x0, #0                                   // 16480
	ldr x30, [sp], #16                           // 16484
	ret                                          // 16488
	.fill 4, 1, 0

// bcopy(uint8_t *restrict a, uint64_t a_len, const uint8_t *b, uint64_t b_len)
// frame of 48 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_bcopy:
	str x30, [sp, #-16]!                         // 16496
	// for (uint64_t i = 0; i < a_len; i++) {
	//   a[i] = b[i];
	// }
	ldr x0, [x28, #16]                           // 16500 a_len
	and x1, x0, #0xf                             // 16504
	sub x1, x0, x1                               // 16508
	cmp x1, #0                                   // 16512
	b.ls .L16560                                 // 16516
	mov x27, #0                                  // 16520
	ldr x26, [x28, #8]                           // 16524 a
	ldr x25, [x28, #24]                          // 16528 b
.L16532:
	add x2, x25, x27                             // 16532
	ldr q0, [x2]                                 // 16536
	add x2, x26, x27                             // 16540
	str q0, [x2]                                 // 16544
	add x27, x27, #16                            // 16548
	cmp x27, x1                                  // 16552
	b.lo .L16532                                 // 16556
.L16560:
	cmp x1, x0                                   // 16560
	b.hs .L16604                                 // 16564
	ldr x27, [x28, #8]                           // 16568 a
	ldr x26, [x28, #24]                          // 16572 b
.L16576:
	ldr b16, [x26, x1]                           // 16576 b
	mov x2, v16.d[0]                             // 16580
	add x3, x27, x1                              // 16584
	strb w2, [x3]                                // 16588
	add x1, x1, #1                               // 16592
	cmp x1, x0                                   // 16596
	b.lo .L16576                                 // 16600
.L16604:
	mov x0, #0                                   // 16604
	ldr x30, [sp], #16                           // 16608
	ret                                          // 16612
	.fill 8, 1, 0

// split(uint32_t u[restrict 2048], uint32_t t[restrict 2048])
// frame of 32 bytes at x28: arguments and saved values from 0
m_split:
	str x30, [sp, #-16]!                         // 16624
	// for (uint64_t n = 0; n < 2048; n++) {
	mov x27, #0                                  // 16628
	ldr x26, [x28, #8]                           // 16632 u
	ldr x25, [x28, #16]                          // 16636 t
.L16640:
	//   uint32_t a = (t[n] + 0xfff) >> 13;   [t=x25 n=x27]
	ldr s16, [x25, x27, lsl #2]                  // 16640 t
	mov x0, v16.d[0]                             // 16644
	add w0, w0, #4095                            // 16648
	lsr w0, w0, #13                              // 16652
	//   u[n] = a;   [u=x26 n=x27 a=x0]
	str w0, [x26, x27, lsl #2]                   // 16656 u
	//   t[n] = 4096 + (a << 13) - t[n];   [a=x0 t=x25 n=x27]
	lsl w0, w0, #13                              // 16660
	add w0, w0, #1, lsl #12                      // 16664
	ldr s16, [x25, x27, lsl #2]                  // 16668 t
	mov x1, v16.d[0]                             // 16672
	sub w0, w0, w1                               // 16676
	str w0, [x25, x27, lsl #2]                   // 16680 t
	// }   [n=x27]
	add x27, x27, #1                             // 16684
	cmp x27, #2048                               // 16688
	b.lo .L16640                                 // 16692
	mov x0, #0                                   // 16696
	ldr x30, [sp], #16                           // 16700
	ret                                          // 16704
	.fill 12, 1, 0

// fabar(uint32_t w[restrict 2048], const uint32_t A[14336], const uint32_t y[3840])
// frame of 32 bytes at x28: arguments and saved values from 0
m_fabar:
	str x30, [sp, #-16]!                         // 16720
	// p_famul(w, A, y);
	ldr x0, [x28]                                // 16724 io
	str x0, [x28, #32]                           // 16728 argument io
	ldr x1, [x28, #8]                            // 16732 w
	str x1, [x28, #40]                           // 16736 argument w
	ldr x2, [x28, #16]                           // 16740 A
	str x2, [x28, #48]                           // 16744 argument A
	ldr x2, [x28, #24]                           // 16748 y
	str x2, [x28, #56]                           // 16752 argument y
	add x28, x28, #32                            // 16756
	bl m_famul                                   // 16760
	sub x28, x28, #32                            // 16764
	// p_fadd(w, 2048, y + 1792, 2048);
	ldr x0, [x28, #24]                           // 16768 y
	mov x1, #7168                                // 16772
	add x0, x0, x1                               // 16776
	str x0, [x28, #56]                           // 16780 argument b
	ldr x0, [x28]                                // 16784 io
	str x0, [x28, #32]                           // 16788 argument io
	ldr x0, [x28, #8]                            // 16792 w
	str x0, [x28, #40]                           // 16796 argument a
	mov x0, #2048                                // 16800
	str x0, [x28, #48]                           // 16804 argument a_len
	str x0, [x28, #64]                           // 16808 argument b_len
	add x28, x28, #32                            // 16812
	bl m_fadd                                    // 16816
	sub x28, x28, #32                            // 16820
	mov x0, #0                                   // 16824
	ldr x30, [sp], #16                           // 16828
	ret                                          // 16832
	.fill 12, 1, 0

// fadd(uint32_t *restrict a, uint64_t a_len, const uint32_t *b, uint64_t b_len)
// frame of 48 bytes at x28: arguments and saved values from 0
m_fadd:
	str x30, [sp, #-16]!                         // 16848
	// p_plus(a, a_len, b, b_len);
	ldr x0, [x28]                                // 16852 io
	str x0, [x28, #48]                           // 16856 argument io
	ldr x1, [x28, #8]                            // 16860 a
	str x1, [x28, #56]                           // 16864 argument a
	ldr x2, [x28, #16]                           // 16868 a_len
	str x2, [x28, #64]                           // 16872 argument a_len
	ldr x3, [x28, #24]                           // 16876 b
	str x3, [x28, #72]                           // 16880 argument b
	ldr x3, [x28, #32]                           // 16884 b_len
	str x3, [x28, #80]                           // 16888 argument b_len
	add x28, x28, #48                            // 16892
	bl m_plus                                    // 16896
	sub x28, x28, #48                            // 16900
	// p_lower(a, a_len);
	ldr x0, [x28]                                // 16904 io
	str x0, [x28, #48]                           // 16908 argument io
	ldr x0, [x28, #8]                            // 16912 a
	str x0, [x28, #56]                           // 16916 argument a
	ldr x0, [x28, #16]                           // 16920 a_len
	str x0, [x28, #64]                           // 16924 argument a_len
	add x28, x28, #48                            // 16928
	bl m_lower                                   // 16932
	sub x28, x28, #48                            // 16936
	mov x0, #0                                   // 16940
	ldr x30, [sp], #16                           // 16944
	ret                                          // 16948
	.fill 8, 1, 0

// plus(uint32_t *restrict a, uint64_t a_len, const uint32_t *b, uint64_t b_len)
// frame of 48 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_plus:
	str x30, [sp, #-16]!                         // 16960
	// for (uint64_t i = 0; i < a_len; i++) {
	//   a[i] += b[i];
	// }
	ldr x0, [x28, #16]                           // 16964 a_len
	and x1, x0, #0x3                             // 16968
	sub x1, x0, x1                               // 16972
	cmp x1, #0                                   // 16976
	b.ls .L17036                                 // 16980
	mov x27, #0                                  // 16984
	ldr x26, [x28, #8]                           // 16988 a
	ldr x25, [x28, #24]                          // 16992 b
.L16996:
	add x2, x26, x27, lsl #2                     // 16996
	ldr q0, [x2]                                 // 17000
	add x2, x25, x27, lsl #2                     // 17004
	ldr q1, [x2]                                 // 17008
	add v0.4s, v0.4s, v1.4s                      // 17012
	add x2, x26, x27, lsl #2                     // 17016
	str q0, [x2]                                 // 17020
	add x27, x27, #4                             // 17024
	cmp x27, x1                                  // 17028
	b.lo .L16996                                 // 17032
.L17036:
	cmp x1, x0                                   // 17036
	b.hs .L17092                                 // 17040
	ldr x27, [x28, #8]                           // 17044 a
	ldr x26, [x28, #24]                          // 17048 b
.L17052:
	ldr s16, [x27, x1, lsl #2]                   // 17052 a
	mov x2, v16.d[0]                             // 17056
	ldr s16, [x26, x1, lsl #2]                   // 17060 b
	mov x3, v16.d[0]                             // 17064
	add w2, w2, w3                               // 17068
	add x3, x27, x1, lsl #2                      // 17072
	str w2, [x3]                                 // 17076
	add x1, x1, #1                               // 17080
	cmp x1, x0                                   // 17084
	b.lo .L17052                                 // 17088
.L17092:
	mov x0, #0                                   // 17092
	ldr x30, [sp], #16                           // 17096
	ret                                          // 17100
	.fill 16, 1, 0

// famul(uint32_t w[restrict 2048], const uint32_t A[14336], const uint32_t y[1792])
// frame of 7200 bytes at x28: arguments and saved values from 0, t from 32
m_famul:
	str x30, [sp, #-16]!                         // 17120
	eor v0.16b, v0.16b, v0.16b                   // 17124
	add x0, x28, #32                             // 17128 &t
	add x1, x28, #1, lsl #12                     // 17132
	add x1, x1, #3104                            // 17136 &next frame
.L17140:
	str q0, [x0]                                 // 17140 zeros
	add x0, x0, #16                              // 17144
	cmp x0, x1                                   // 17148
	b.lo .L17140                                 // 17152
	// p_vcopy(t, 1792, y, 1792);
	ldr x0, [x28]                                // 17156 io
	str x0, [x28, #7200]                         // 17160 argument io
	add x2, x28, #32                             // 17164 &t
	str x2, [x28, #7208]                         // 17168 argument a
	mov x3, #1792                                // 17172
	str x3, [x28, #7216]                         // 17176 argument a_len
	ldr x4, [x28, #24]                           // 17180 y
	str x4, [x28, #7224]                         // 17184 argument b
	str x3, [x28, #7232]                         // 17188 argument b_len
	add x28, x28, #1, lsl #12                    // 17192
	add x28, x28, #3104                          // 17196
	bl m_vcopy                                   // 17200
	sub x28, x28, #1, lsl #12                    // 17204
	sub x28, x28, #3104                          // 17208
	// for (uint64_t i = 0; i < 7; i++) {
	mov x27, #0                                  // 17212
	ldr x26, [x28]                               // 17216 io
.L17220:
	//   p_forth(t + 256 * i);   [i=x27 io=x26]
	mov x0, #256                                 // 17220
	mul x1, x0, x27                              // 17224
	add x2, x28, #32                             // 17228 &t
	add x1, x2, x1, lsl #2                       // 17232 &t
	str x27, [x28, #24]                          // 17236 i
	str x26, [x28, #7200]                        // 17240 argument io
	str x1, [x28, #7208]                         // 17244 argument a
	add x28, x28, #1, lsl #12                    // 17248
	add x28, x28, #3104                          // 17252
	bl m_forth                                   // 17256
	sub x28, x28, #1, lsl #12                    // 17260
	sub x28, x28, #3104                          // 17264
	// }
	ldr x0, [x28, #24]                           // 17268 i
	add x27, x0, #1                              // 17272
	ldr x26, [x28]                               // 17276 io
	cmp x27, #7                                  // 17280
	b.lo .L17220                                 // 17284
	// for (uint64_t r = 0; r < 8; r++) {
	mov x27, #0                                  // 17288
	ldr x25, [x28, #8]                           // 17292 w
	ldr x24, [x28, #16]                          // 17296 A
.L17300:
	//   p_frow(w + 256 * r, A + 1792 * r, t);   [r=x27 w=x25 A=x24 io=x26]
	mov x0, #256                                 // 17300
	mul x1, x0, x27                              // 17304
	add x1, x25, x1, lsl #2                      // 17308
	mov x2, #1792                                // 17312
	mul x3, x2, x27                              // 17316
	add x3, x24, x3, lsl #2                      // 17320
	str x27, [x28, #24]                          // 17324 r
	str x26, [x28, #7200]                        // 17328 argument io
	str x1, [x28, #7208]                         // 17332 argument w
	str x3, [x28, #7216]                         // 17336 argument A
	add x1, x28, #32                             // 17340 &t
	str x1, [x28, #7224]                         // 17344 argument y
	add x28, x28, #1, lsl #12                    // 17348
	add x28, x28, #3104                          // 17352
	bl m_frow                                    // 17356
	sub x28, x28, #1, lsl #12                    // 17360
	sub x28, x28, #3104                          // 17364
	//   p_backward(w + 256 * r);
	mov x0, #256                                 // 17368
	ldr x1, [x28, #24]                           // 17372 r
	mul x2, x0, x1                               // 17376
	ldr x3, [x28, #8]                            // 17380 w
	add x2, x3, x2, lsl #2                       // 17384
	str x2, [x28, #7208]                         // 17388 argument a
	ldr x2, [x28]                                // 17392 io
	str x2, [x28, #7200]                         // 17396 argument io
	add x28, x28, #1, lsl #12                    // 17400
	add x28, x28, #3104                          // 17404
	bl m_backward                                // 17408
	sub x28, x28, #1, lsl #12                    // 17412
	sub x28, x28, #3104                          // 17416
	// }
	ldr x0, [x28, #24]                           // 17420 r
	add x27, x0, #1                              // 17424
	ldr x26, [x28]                               // 17428 io
	ldr x25, [x28, #8]                           // 17432 w
	ldr x24, [x28, #16]                          // 17436 A
	cmp x27, #8                                  // 17440
	b.lo .L17300                                 // 17444
	mov x0, #0                                   // 17448
	ldr x30, [sp], #16                           // 17452
	ret                                          // 17456
	.fill 12, 1, 0

// backward(uint32_t a[restrict 256])
// frame of 48 bytes at x28: arguments and saved values from 0
m_backward:
	str x30, [sp, #-16]!                         // 17472
	// for (uint64_t l = 0; l < 3; l++) {
	mov x27, #0                                  // 17476
	ldr x26, [x28, #8]                           // 17480 a
	mov x25, #2                                  // 17484
	mov x24, #57343                              // 17488
	movk x24, #64639, lsl #16                    // 17492
	mov x23, #57345                              // 17496
	movk x23, #127, lsl #16                      // 17500
	mov x22, #128                                // 17504
	movk x22, #16368, lsl #16                    // 17508
	mov x21, #3                                  // 17512
	adr x20, m_twiddles                          // 17516
.L17520:
	//   uint64_t h = (uint64_t)1 << (2 * l);   [l=x27]
	mul x0, x25, x27                             // 17520
	mov x1, #1                                   // 17524
	lsl x0, x1, x0                               // 17528
	//   uint64_t top = ((uint64_t)128 >> (2 * l)) - 1;   [l=x27]
	mul x2, x25, x27                             // 17532
	mov x3, #128                                 // 17536
	lsr x2, x3, x2                               // 17540
	sub x2, x2, #1                               // 17544
	//   for (uint64_t b = 0, b_end = (uint64_t)64 >> (2 * l); b < b_end; b++) {   [l=x27]
	mul x4, x25, x27                             // 17548
	mov x5, #64                                  // 17552
	lsr x4, x5, x4                               // 17556
	cmp x4, #0                                   // 17560
	b.ls .L17944                                 // 17564
	str x27, [x28, #16]                          // 17568 l
	str x4, [x28, #24]                           // 17572 b_end
	str x0, [x28, #32]                           // 17576 h
	str x2, [x28, #40]                           // 17580 top
	mov x19, #0                                  // 17584
	adr x17, m_twiddles+4                        // 17588
	mov x16, #256                                // 17592
	movk x16, #32736, lsl #16                    // 17596
.L17600:
	//     uint32_t z = p_twiddles[top - b];   [top=x2 b=x19]
	sub x1, x2, x19                              // 17600
	ldr w1, [x20, x1, lsl #2]                    // 17604 twiddles
	//     uint32_t y = p_twiddles[2 * (top - b) + 1];   [top=x2 b=x19]
	sub x3, x2, x19                              // 17608
	mul x3, x25, x3                              // 17612
	ldr w3, [x17, x3, lsl #2]                    // 17616 twiddles+4
	//     uint32_t x = p_twiddles[2 * (top - b)];   [top=x2 b=x19]
	sub x4, x2, x19                              // 17620
	mul x4, x25, x4                              // 17624
	ldr w4, [x20, x4, lsl #2]                    // 17628 twiddles
	//     uint64_t s = 4 * h * b;   [h=x0 b=x19]
	mov x5, #4                                   // 17632
	mul x6, x5, x0                               // 17636
	mul x6, x6, x19                              // 17640
	//     for (uint64_t j = s, j_end = s + h; j < j_end; j++) {   [s=x6 h=x0]
	add x7, x6, x0                               // 17644
	cmp x6, x7                                   // 17648
	b.hs .L17916                                 // 17652
	mov x27, #49154                              // 17656
	movk x27, #255, lsl #16                      // 17660
.L17664:
	//       uint32_t r = a[j];   [a=x26 j=x6]
	ldr s16, [x26, x6, lsl #2]                   // 17664 a
	mov x5, v16.d[0]                             // 17668
	//       uint32_t t = a[j + h];   [j=x6 h=x0 a=x26]
	add x8, x6, x0                               // 17672
	ldr s16, [x26, x8, lsl #2]                   // 17676 a
	mov x8, v16.d[0]                             // 17680
	//       uint32_t u = a[j + 2 * h];   [h=x0 j=x6 a=x26]
	mul x9, x25, x0                              // 17684
	add x9, x6, x9                               // 17688
	ldr s16, [x26, x9, lsl #2]                   // 17692 a
	mov x9, v16.d[0]                             // 17696
	//       uint32_t v = a[j + 3 * h];   [h=x0 j=x6 a=x26]
	mul x10, x21, x0                             // 17700
	add x10, x6, x10                             // 17704
	ldr s16, [x26, x10, lsl #2]                  // 17708 a
	mov x10, v16.d[0]                            // 17712
	//       uint32_t e = t + 0x3ff00080 - r;   [t=x8 r=x5]
	add w11, w8, w22                             // 17716
	sub w11, w11, w5                             // 17720
	//       e = p_mont((uint64_t)y * e);   [y=x3 e=x11]
	mul x11, x3, x11                             // 17724
	//         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x11]
	mov w12, w11                                 // 17728
	mul w12, w12, w24                            // 17732
	//         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x12 p=x11]
	mul x12, x12, x23                            // 17736
	add x11, x11, x12                            // 17740
	lsr x11, x11, #32                            // 17744
	//       uint32_t f = v + 0x3ff00080 - u;   [v=x10 u=x9]
	add w12, w10, w22                            // 17748
	sub w12, w12, w9                             // 17752
	//       f = p_mont((uint64_t)x * f);   [x=x4 f=x12]
	mul x12, x4, x12                             // 17756
	//         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x12]
	mov w13, w12                                 // 17760
	mul w13, w13, w24                            // 17764
	//         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x13 p=x12]
	mul x13, x13, x23                            // 17768
	add x12, x12, x13                            // 17772
	lsr x12, x12, #32                            // 17776
	//       a[j] = r + t + u + v;   [r=x5 t=x8 u=x9 v=x10 a=x26 j=x6]
	add w13, w5, w8                              // 17780
	add w13, w13, w9                             // 17784
	add w13, w13, w10                            // 17788
	str w13, [x26, x6, lsl #2]                   // 17792 a
	//       a[j + h] = e + f;   [j=x6 h=x0 e=x11 f=x12 a=x26]
	add x13, x6, x0                              // 17796
	add w14, w11, w12                            // 17800
	str w14, [x26, x13, lsl #2]                  // 17804 a
	//       u = u + v + 0x7fe00100 - r - t;   [u=x9 v=x10 r=x5 t=x8]
	add w9, w9, w10                              // 17808
	add w9, w9, w16                              // 17812
	sub w5, w9, w5                               // 17816
	sub w5, w5, w8                               // 17820
	//       uint32_t mont_r = p_mont((uint64_t)z * u);   [z=x1 u=x5]
	mul x5, x1, x5                               // 17824
	//         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x5]
	mov w8, w5                                   // 17828
	mul w8, w8, w24                              // 17832
	//         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x8 p=x5]
	mul x8, x8, x23                              // 17836
	add x5, x5, x8                               // 17840
	lsr x5, x5, #32                              // 17844
	//       a[j + 2 * h] = mont_r;   [h=x0 j=x6 a=x26 mont_r=x5]
	mul x8, x25, x0                              // 17848
	add x8, x6, x8                               // 17852
	str w5, [x26, x8, lsl #2]                    // 17856 a
	//       f = f + 16760834 - e;   [f=x12 e=x11]
	add w5, w12, w27                             // 17860
	sub w5, w5, w11                              // 17864
	//       uint32_t mont_r_2 = p_mont((uint64_t)z * f);   [z=x1 f=x5]
	mul x5, x1, x5                               // 17868
	//         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x5]
	mov w8, w5                                   // 17872
	mul w8, w8, w24                              // 17876
	//         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x8 p=x5]
	mul x8, x8, x23                              // 17880
	add x5, x5, x8                               // 17884
	lsr x5, x5, #32                              // 17888
	//       a[j + 3 * h] = mont_r_2;   [h=x0 j=x6 a=x26 mont_r_2=x5]
	mul x8, x21, x0                              // 17892
	add x8, x6, x8                               // 17896
	str w5, [x26, x8, lsl #2]                    // 17900 a
	//     }   [j=x6 j_end=x7]
	add x6, x6, #1                               // 17904
	cmp x6, x7                                   // 17908
	b.lo .L17664                                 // 17912
.L17916:
	//   }   [b=x19]
	add x19, x19, #1                             // 17916
	adr x20, m_twiddles                          // 17920
	adr x17, m_twiddles+4                        // 17924
	ldr x1, [x28, #24]                           // 17928 b_end
	cmp x19, x1                                  // 17932
	b.lo .L17600                                 // 17936
	ldr x27, [x28, #16]                          // 17940 l
.L17944:
	// }   [l=x27]
	add x27, x27, #1                             // 17944
	cmp x27, #3                                  // 17948
	b.lo .L17520                                 // 17952
	// for (uint64_t j = 0; j < 64; j++) {
	mov x27, #0                                  // 17956
	mov x25, #47601                              // 17960
	movk x25, #81, lsl #16                       // 17964
	mov x21, #49154                              // 17968
	movk x21, #255, lsl #16                      // 17972
	mov x20, #13792                              // 17976
	movk x20, #67, lsl #16                       // 17980
	mov x19, #256                                // 17984
	movk x19, #32736, lsl #16                    // 17988
	mov x17, #41978                              // 17992
	mov x16, #45544                              // 17996
	movk x16, #18, lsl #16                       // 18000
	mov x15, #25847                              // 18004
.L18008:
	//   uint32_t r_2 = a[j];   [a=x26 j=x27]
	ldr s16, [x26, x27, lsl #2]                  // 18008 a
	mov x0, v16.d[0]                             // 18012
	//   uint32_t t_2 = a[j + 64];   [a=x26 j=x27]
	add x1, x26, #256                            // 18016
	ldr s16, [x1, x27, lsl #2]                   // 18020
	mov x1, v16.d[0]                             // 18024
	//   uint32_t u_2 = a[j + 128];   [a=x26 j=x27]
	add x2, x26, #512                            // 18028
	ldr s16, [x2, x27, lsl #2]                   // 18032
	mov x2, v16.d[0]                             // 18036
	//   uint32_t v_2 = a[j + 192];   [a=x26 j=x27]
	add x3, x26, #768                            // 18040
	ldr s16, [x3, x27, lsl #2]                   // 18044
	mov x3, v16.d[0]                             // 18048
	//   uint32_t e_2 = t_2 + 0x3ff00080 - r_2;   [t_2=x1 r_2=x0]
	add w4, w1, w22                              // 18052
	sub w4, w4, w0                               // 18056
	//   e_2 = p_mont((uint64_t)5356017 * e_2);   [e_2=x4]
	mul x4, x25, x4                              // 18060
	//     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x4]
	mov w5, w4                                   // 18064
	mul w5, w5, w24                              // 18068
	//     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x5 p=x4]
	mul x5, x5, x23                              // 18072
	add x4, x4, x5                               // 18076
	lsr x4, x4, #32                              // 18080
	//   uint32_t f_2 = v_2 + 0x3ff00080 - u_2;   [v_2=x3 u_2=x2]
	add w5, w3, w22                              // 18084
	sub w5, w5, w2                               // 18088
	//   f_2 = p_mont((uint64_t)1225192 * f_2);   [f_2=x5]
	mul x5, x16, x5                              // 18092
	//     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x5]
	mov w6, w5                                   // 18096
	mul w6, w6, w24                              // 18100
	//     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x6 p=x5]
	mul x6, x6, x23                              // 18104
	add x5, x5, x6                               // 18108
	lsr x5, x5, #32                              // 18112
	//   uint32_t g = r_2 + t_2 + u_2 + v_2;   [r_2=x0 t_2=x1 u_2=x2 v_2=x3]
	add w6, w0, w1                               // 18116
	add w6, w6, w2                               // 18120
	add w6, w6, w3                               // 18124
	//   uint32_t mont_r_3 = p_mont((uint64_t)41978 * g);   [g=x6]
	mul x6, x17, x6                              // 18128
	//     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x6]
	mov w7, w6                                   // 18132
	mul w7, w7, w24                              // 18136
	//     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x7 p=x6]
	mul x7, x7, x23                              // 18140
	add x6, x6, x7                               // 18144
	lsr x6, x6, #32                              // 18148
	//   a[j] = mont_r_3;   [a=x26 j=x27 mont_r_3=x6]
	str w6, [x26, x27, lsl #2]                   // 18152 a
	//   a[j + 64] = e_2 + f_2;   [e_2=x4 f_2=x5 a=x26 j=x27]
	add w6, w4, w5                               // 18156
	add x7, x26, #256                            // 18160
	str w6, [x7, x27, lsl #2]                    // 18164
	//   u_2 = u_2 + v_2 + 0x7fe00100 - r_2 - t_2;   [u_2=x2 v_2=x3 r_2=x0 t_2=x1]
	add w2, w2, w3                               // 18168
	add w2, w2, w19                              // 18172
	sub w0, w2, w0                               // 18176
	sub w0, w0, w1                               // 18180
	//   uint32_t mont_r_4 = p_mont((uint64_t)4404704 * u_2);   [u_2=x0]
	mul x0, x20, x0                              // 18184
	//     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x0]
	mov w1, w0                                   // 18188
	mul w1, w1, w24                              // 18192
	//     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x1 p=x0]
	mul x1, x1, x23                              // 18196
	add x0, x0, x1                               // 18200
	lsr x0, x0, #32                              // 18204
	//   a[j + 128] = mont_r_4;   [a=x26 j=x27 mont_r_4=x0]
	add x1, x26, #512                            // 18208
	str w0, [x1, x27, lsl #2]                    // 18212
	//   f_2 = f_2 + 16760834 - e_2;   [f_2=x5 e_2=x4]
	add w0, w5, w21                              // 18216
	sub w0, w0, w4                               // 18220
	//   uint32_t mont_r_5 = p_mont((uint64_t)25847 * f_2);   [f_2=x0]
	mul x0, x15, x0                              // 18224
	//     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x0]
	mov w1, w0                                   // 18228
	mul w1, w1, w24                              // 18232
	//     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x1 p=x0]
	mul x1, x1, x23                              // 18236
	add x0, x0, x1                               // 18240
	lsr x0, x0, #32                              // 18244
	//   a[j + 192] = mont_r_5;   [a=x26 j=x27 mont_r_5=x0]
	add x1, x26, #768                            // 18248
	str w0, [x1, x27, lsl #2]                    // 18252
	// }   [j=x27]
	add x27, x27, #1                             // 18256
	cmp x27, #64                                 // 18260
	b.lo .L18008                                 // 18264
	// p_fold(a, 256);   [a=x26]
	str x26, [x28, #56]                          // 18268 argument a
	ldr x0, [x28]                                // 18272 io
	str x0, [x28, #48]                           // 18276 argument io
	mov x1, #256                                 // 18280
	str x1, [x28, #64]                           // 18284 argument a_len
	add x28, x28, #48                            // 18288
	bl m_fold                                    // 18292
	sub x28, x28, #48                            // 18296
	// p_lower(a, 256);
	ldr x0, [x28]                                // 18300 io
	str x0, [x28, #48]                           // 18304 argument io
	ldr x0, [x28, #8]                            // 18308 a
	str x0, [x28, #56]                           // 18312 argument a
	mov x0, #256                                 // 18316
	str x0, [x28, #64]                           // 18320 argument a_len
	add x28, x28, #48                            // 18324
	bl m_lower                                   // 18328
	sub x28, x28, #48                            // 18332
	mov x0, #0                                   // 18336
	ldr x30, [sp], #16                           // 18340
	ret                                          // 18344
	.fill 4, 1, 0

// fold(uint32_t *restrict a, uint64_t a_len)
// frame of 32 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_fold:
	str x30, [sp, #-16]!                         // 18352
	// for (uint64_t i = 0; i < a_len; i++) {
	//   a[i] = (a[i] & 0x7fffff) + ((a[i] >> 23) << 13) - (a[i] >> 23);
	// }
	mov x0, #65535                               // 18356
	movk x0, #127, lsl #16                       // 18360
	dup v0.4s, w0                                // 18364
	ldr x1, [x28, #16]                           // 18368 a_len
	and x2, x1, #0x3                             // 18372
	sub x2, x1, x2                               // 18376
	cmp x2, #0                                   // 18380
	b.ls .L18464                                 // 18384
	mov x27, #0                                  // 18388
	ldr x26, [x28, #8]                           // 18392 a
.L18396:
	add x0, x26, x27, lsl #2                     // 18396
	ldr q1, [x0]                                 // 18400
	and v1.16b, v1.16b, v0.16b                   // 18404
	add x0, x26, x27, lsl #2                     // 18408
	ldr q2, [x0]                                 // 18412
	ushr v2.4s, v2.4s, #23                       // 18416
	shl v2.4s, v2.4s, #13                        // 18420
	add v1.4s, v1.4s, v2.4s                      // 18424
	add x0, x26, x27, lsl #2                     // 18428
	ldr q2, [x0]                                 // 18432
	ushr v2.4s, v2.4s, #23                       // 18436
	sub v1.4s, v1.4s, v2.4s                      // 18440
	add x0, x26, x27, lsl #2                     // 18444
	str q1, [x0]                                 // 18448
	add x27, x27, #4                             // 18452
	cmp x27, x2                                  // 18456
	b.lo .L18396                                 // 18460
.L18464:
	cmp x2, x1                                   // 18464
	b.hs .L18544                                 // 18468
	ldr x27, [x28, #8]                           // 18472 a
.L18476:
	ldr s16, [x27, x2, lsl #2]                   // 18476 a
	mov x0, v16.d[0]                             // 18480
	and w0, w0, #0x7fffff                        // 18484
	ldr s16, [x27, x2, lsl #2]                   // 18488 a
	mov x3, v16.d[0]                             // 18492
	lsr w3, w3, #23                              // 18496
	lsl w3, w3, #13                              // 18500
	add w0, w0, w3                               // 18504
	ldr s16, [x27, x2, lsl #2]                   // 18508 a
	mov x3, v16.d[0]                             // 18512
	lsr w3, w3, #23                              // 18516
	sub w0, w0, w3                               // 18520
	add x3, x27, x2, lsl #2                      // 18524
	str w0, [x3]                                 // 18528
	add x2, x2, #1                               // 18532
	cmp x2, x1                                   // 18536
	b.lo .L18476                                 // 18540
.L18544:
	mov x0, #0                                   // 18544
	ldr x30, [sp], #16                           // 18548
	ret                                          // 18552
	.fill 4, 1, 0

// frow(uint32_t w[restrict 256], const uint32_t A[1792], const uint32_t y[1792])
// frame of 32 bytes at x28: arguments and saved values from 0
m_frow:
	str x30, [sp, #-16]!                         // 18560
	// for (uint64_t j = 0; j < 256; j++) {
	mov x27, #0                                  // 18564
	ldr x26, [x28, #8]                           // 18568 w
	ldr x25, [x28, #16]                          // 18572 A
	ldr x24, [x28, #24]                          // 18576 y
	mov x23, #57343                              // 18580
	movk x23, #64639, lsl #16                    // 18584
	mov x22, #57345                              // 18588
	movk x22, #127, lsl #16                      // 18592
.L18596:
	//   uint32_t mont_r = p_mont((uint64_t)A[j] * y[j] + (uint64_t)A[256 + j] * y[256 + j] + (uint64_t)A[512 + j] * y[512 + j] + (uint64_t)A[768 + j] * y[768 + j] + (uint64_t)A[1024 + j] * y[1024 + j] + (uint64_t)A[1280 + j] * y[1280 + j] + (uint64_t)A[1536 + j] * y[1536 + j]);   [A=x25 j=x27 y=x24]
	ldr s16, [x25, x27, lsl #2]                  // 18596 A
	mov x0, v16.d[0]                             // 18600
	ldr s16, [x24, x27, lsl #2]                  // 18604 y
	mov x1, v16.d[0]                             // 18608
	mul x0, x0, x1                               // 18612
	add x1, x25, #1024                           // 18616
	ldr s16, [x1, x27, lsl #2]                   // 18620
	mov x1, v16.d[0]                             // 18624
	add x2, x24, #1024                           // 18628
	ldr s16, [x2, x27, lsl #2]                   // 18632
	mov x2, v16.d[0]                             // 18636
	mul x1, x1, x2                               // 18640
	add x0, x0, x1                               // 18644
	add x1, x25, #2048                           // 18648
	ldr s16, [x1, x27, lsl #2]                   // 18652
	mov x1, v16.d[0]                             // 18656
	add x2, x24, #2048                           // 18660
	ldr s16, [x2, x27, lsl #2]                   // 18664
	mov x2, v16.d[0]                             // 18668
	mul x1, x1, x2                               // 18672
	add x0, x0, x1                               // 18676
	add x1, x25, #3072                           // 18680
	ldr s16, [x1, x27, lsl #2]                   // 18684
	mov x1, v16.d[0]                             // 18688
	add x2, x24, #3072                           // 18692
	ldr s16, [x2, x27, lsl #2]                   // 18696
	mov x2, v16.d[0]                             // 18700
	mul x1, x1, x2                               // 18704
	add x0, x0, x1                               // 18708
	add x1, x25, #1, lsl #12                     // 18712
	ldr s16, [x1, x27, lsl #2]                   // 18716
	mov x1, v16.d[0]                             // 18720
	add x2, x24, #1, lsl #12                     // 18724
	ldr s16, [x2, x27, lsl #2]                   // 18728
	mov x2, v16.d[0]                             // 18732
	mul x1, x1, x2                               // 18736
	add x0, x0, x1                               // 18740
	mov x1, #5120                                // 18744
	add x2, x25, x1                              // 18748
	ldr s16, [x2, x27, lsl #2]                   // 18752
	mov x2, v16.d[0]                             // 18756
	add x3, x24, x1                              // 18760
	ldr s16, [x3, x27, lsl #2]                   // 18764
	mov x3, v16.d[0]                             // 18768
	mul x2, x2, x3                               // 18772
	add x0, x0, x2                               // 18776
	mov x2, #6144                                // 18780
	add x3, x25, x2                              // 18784
	ldr s16, [x3, x27, lsl #2]                   // 18788
	mov x3, v16.d[0]                             // 18792
	add x4, x24, x2                              // 18796
	ldr s16, [x4, x27, lsl #2]                   // 18800
	mov x4, v16.d[0]                             // 18804
	mul x3, x3, x4                               // 18808
	add x0, x0, x3                               // 18812
	//     mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x0]
	mov w3, w0                                   // 18816
	mul w3, w3, w23                              // 18820
	//     mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x3 p=x0]
	mul x3, x3, x22                              // 18824
	add x0, x0, x3                               // 18828
	lsr x0, x0, #32                              // 18832
	//   w[j] = mont_r;   [w=x26 j=x27 mont_r=x0]
	str w0, [x26, x27, lsl #2]                   // 18836 w
	// }   [j=x27]
	add x27, x27, #1                             // 18840
	cmp x27, #256                                // 18844
	b.lo .L18596                                 // 18848
	mov x0, #0                                   // 18852
	ldr x30, [sp], #16                           // 18856
	ret                                          // 18860
	.fill 16, 1, 0

// forth(uint32_t a[restrict 256])
// frame of 32 bytes at x28: arguments and saved values from 0
m_forth:
	str x30, [sp, #-16]!                         // 18880
	// for (uint64_t l = 0; l < 4; l++) {
	mov x27, #0                                  // 18884
	ldr x26, [x28, #8]                           // 18888 a
	mov x25, #2                                  // 18892
	mov x24, #57345                              // 18896
	movk x24, #127, lsl #16                      // 18900
	mov x23, #57343                              // 18904
	movk x23, #64639, lsl #16                    // 18908
	mov x22, #49154                              // 18912
	movk x22, #255, lsl #16                      // 18916
	mov x21, #3                                  // 18920
	adr x20, m_twiddles                          // 18924
	mov x19, #64                                 // 18928
	mov x17, x27                                 // 18932
.L18936:
	//   uint64_t h = (uint64_t)64 >> (2 * l);   [l=x27]
	mul x0, x25, x27                             // 18936
	lsr x0, x19, x0                              // 18940
	//   uint64_t nb = (uint64_t)1 << (2 * l);   [l=x27]
	mul x1, x25, x27                             // 18944
	mov x2, #1                                   // 18948
	lsl x1, x2, x1                               // 18952
	//   for (uint64_t b = 0, b_end = nb; b < b_end; b++) {   [nb=x1]
	cmp x1, #0                                   // 18956
	b.ls .L19324                                 // 18960
	str x27, [x28]                               // 18964 l
	str x0, [x28, #16]                           // 18968 h
	str x1, [x28, #24]                           // 18972 nb
	mov x19, #32772                              // 18976
	movk x19, #511, lsl #16                      // 18980
	mov x16, #4                                  // 18984
	adr x15, m_twiddles+4                        // 18988
.L18992:
	//     uint32_t z = p_twiddles[nb + b];   [nb=x1 b=x17]
	add x2, x1, x17                              // 18992
	ldr w2, [x20, x2, lsl #2]                    // 18996 twiddles
	//     uint32_t y = p_twiddles[2 * (nb + b)];   [nb=x1 b=x17]
	add x3, x1, x17                              // 19000
	mul x3, x25, x3                              // 19004
	ldr w3, [x20, x3, lsl #2]                    // 19008 twiddles
	//     uint32_t x = p_twiddles[2 * (nb + b) + 1];   [nb=x1 b=x17]
	add x4, x1, x17                              // 19012
	mul x4, x25, x4                              // 19016
	ldr w4, [x15, x4, lsl #2]                    // 19020 twiddles+4
	//     uint64_t s = 4 * h * b;   [h=x0 b=x17]
	mul x5, x16, x0                              // 19024
	mul x5, x5, x17                              // 19028
	//     for (uint64_t j = s, j_end = s + h; j < j_end; j++) {   [s=x5 h=x0]
	add x6, x5, x0                               // 19032
	cmp x5, x6                                   // 19036
	b.hs .L19296                                 // 19040
.L19044:
	//       uint32_t r = p_mont((uint64_t)z * a[j + 2 * h]);   [h=x0 j=x5 a=x26 z=x2]
	mul x7, x25, x0                              // 19044
	add x7, x5, x7                               // 19048
	ldr s16, [x26, x7, lsl #2]                   // 19052 a
	mov x7, v16.d[0]                             // 19056
	mul x7, x2, x7                               // 19060
	//         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x7]
	mov w8, w7                                   // 19064
	mul w8, w8, w23                              // 19068
	//         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x8 p=x7]
	mul x8, x8, x24                              // 19072
	add x7, x7, x8                               // 19076
	lsr x7, x7, #32                              // 19080
	//       uint32_t t = p_mont((uint64_t)z * a[j + 3 * h]);   [h=x0 j=x5 a=x26 z=x2]
	mul x8, x21, x0                              // 19084
	add x8, x5, x8                               // 19088
	ldr s16, [x26, x8, lsl #2]                   // 19092 a
	mov x8, v16.d[0]                             // 19096
	mul x8, x2, x8                               // 19100
	//         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x8]
	mov w9, w8                                   // 19104
	mul w9, w9, w23                              // 19108
	//         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x9 p=x8]
	mul x9, x9, x24                              // 19112
	add x8, x8, x9                               // 19116
	lsr x8, x8, #32                              // 19120
	//       uint32_t u = a[j];   [a=x26 j=x5]
	ldr s16, [x26, x5, lsl #2]                   // 19124 a
	mov x9, v16.d[0]                             // 19128
	//       uint32_t v = a[j + h];   [j=x5 h=x0 a=x26]
	add x10, x5, x0                              // 19132
	ldr s16, [x26, x10, lsl #2]                  // 19136 a
	mov x10, v16.d[0]                            // 19140
	//       uint32_t e = v + t;   [v=x10 t=x8]
	add w11, w10, w8                             // 19144
	//       e = p_mont((uint64_t)y * e);   [y=x3 e=x11]
	mul x11, x3, x11                             // 19148
	//         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x11]
	mov w12, w11                                 // 19152
	mul w12, w12, w23                            // 19156
	//         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x12 p=x11]
	mul x12, x12, x24                            // 19160
	add x11, x11, x12                            // 19164
	lsr x11, x11, #32                            // 19168
	//       uint32_t f = v + 16760834 - t;   [v=x10 t=x8]
	add w10, w10, w22                            // 19172
	sub w8, w10, w8                              // 19176
	//       f = p_mont((uint64_t)x * f);   [x=x4 f=x8]
	mul x8, x4, x8                               // 19180
	//         mont: uint32_t m = (uint32_t)p * 0xfc7fdfffu;   [p=x8]
	mov w10, w8                                  // 19184
	mul w10, w10, w23                            // 19188
	//         mont: return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);   [m=x10 p=x8]
	mul x10, x10, x24                            // 19192
	add x8, x8, x10                              // 19196
	lsr x8, x8, #32                              // 19200
	//       a[j] = u + r + e;   [u=x9 r=x7 e=x11 a=x26 j=x5]
	add w10, w9, w7                              // 19204
	add w10, w10, w11                            // 19208
	str w10, [x26, x5, lsl #2]                   // 19212 a
	//       a[j + h] = u + r + 16760834 - e;   [j=x5 h=x0 u=x9 r=x7 e=x11 a=x26]
	add x10, x5, x0                              // 19216
	add w12, w9, w7                              // 19220
	add w12, w12, w22                            // 19224
	sub w11, w12, w11                            // 19228
	str w11, [x26, x10, lsl #2]                  // 19232 a
	//       a[j + 2 * h] = u + 16760834 - r + f;   [h=x0 j=x5 u=x9 r=x7 f=x8 a=x26]
	mul x10, x25, x0                             // 19236
	add x10, x5, x10                             // 19240
	add w11, w9, w22                             // 19244
	sub w11, w11, w7                             // 19248
	add w11, w11, w8                             // 19252
	str w11, [x26, x10, lsl #2]                  // 19256 a
	//       a[j + 3 * h] = u + 0x1ff8004 - r - f;   [h=x0 j=x5 u=x9 r=x7 f=x8 a=x26]
	mul x10, x21, x0                             // 19260
	add x10, x5, x10                             // 19264
	add w9, w9, w19                              // 19268
	sub w7, w9, w7                               // 19272
	sub w7, w7, w8                               // 19276
	str w7, [x26, x10, lsl #2]                   // 19280 a
	//     }   [j=x5 j_end=x6]
	add x5, x5, #1                               // 19284
	cmp x5, x6                                   // 19288
	b.lo .L19044                                 // 19292
.L19296:
	//   }   [b=x17 b_end=x1]
	add x17, x17, #1                             // 19296
	adr x20, m_twiddles                          // 19300
	mov x16, #4                                  // 19304
	adr x15, m_twiddles+4                        // 19308
	cmp x17, x1                                  // 19312
	b.lo .L18992                                 // 19316
	ldr x27, [x28]                               // 19320 l
.L19324:
	// }   [l=x27]
	add x27, x27, #1                             // 19324
	mov x19, #64                                 // 19328
	mov x17, #0                                  // 19332
	cmp x27, #4                                  // 19336
	b.lo .L18936                                 // 19340
	mov x0, x17                                  // 19344
	ldr x30, [sp], #16                           // 19348
	ret                                          // 19352
	.fill 4, 1, 0

// ffrom(uint32_t x, uint32_t *restrict a, uint64_t a_len)
// frame of 32 bytes at x28: arguments and saved values from 0
m_ffrom:
	str x30, [sp, #-16]!                         // 19360
	// p_turn(x, a, a_len);
	ldr x0, [x28]                                // 19364 io
	str x0, [x28, #32]                           // 19368 argument io
	ldr x1, [x28, #8]                            // 19372 x
	str x1, [x28, #40]                           // 19376 argument x
	ldr x1, [x28, #16]                           // 19380 a
	str x1, [x28, #48]                           // 19384 argument a
	ldr x2, [x28, #24]                           // 19388 a_len
	str x2, [x28, #56]                           // 19392 argument a_len
	add x28, x28, #32                            // 19396
	bl m_turn                                    // 19400
	sub x28, x28, #32                            // 19404
	// p_lower(a, a_len);
	ldr x0, [x28]                                // 19408 io
	str x0, [x28, #32]                           // 19412 argument io
	ldr x0, [x28, #16]                           // 19416 a
	str x0, [x28, #40]                           // 19420 argument a
	ldr x0, [x28, #24]                           // 19424 a_len
	str x0, [x28, #48]                           // 19428 argument a_len
	add x28, x28, #32                            // 19432
	bl m_lower                                   // 19436
	sub x28, x28, #32                            // 19440
	mov x0, #0                                   // 19444
	ldr x30, [sp], #16                           // 19448
	ret                                          // 19452
	.fill 16, 1, 0

// lower(uint32_t *restrict a, uint64_t a_len)
// frame of 32 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_lower:
	str x30, [sp, #-16]!                         // 19472
	// for (uint64_t i = 0; i < a_len; i++) {
	//   a[i] = a[i] - 8380417 + (8380417 & (0 - ((a[i] - 8380417) >> 30)));
	// }
	mov x0, #57345                               // 19476
	movk x0, #127, lsl #16                       // 19480
	dup v0.4s, w0                                // 19484
	ldr x1, [x28, #16]                           // 19488 a_len
	and x2, x1, #0x3                             // 19492
	sub x2, x1, x2                               // 19496
	cmp x2, #0                                   // 19500
	b.ls .L19580                                 // 19504
	mov x27, #0                                  // 19508
	ldr x26, [x28, #8]                           // 19512 a
.L19516:
	add x0, x26, x27, lsl #2                     // 19516
	ldr q1, [x0]                                 // 19520
	sub v1.4s, v1.4s, v0.4s                      // 19524
	add x0, x26, x27, lsl #2                     // 19528
	ldr q2, [x0]                                 // 19532
	sub v2.4s, v2.4s, v0.4s                      // 19536
	ushr v2.4s, v2.4s, #30                       // 19540
	eor v3.16b, v3.16b, v3.16b                   // 19544
	sub v2.4s, v3.4s, v2.4s                      // 19548
	and v2.16b, v0.16b, v2.16b                   // 19552
	add v1.4s, v1.4s, v2.4s                      // 19556
	add x0, x26, x27, lsl #2                     // 19560
	str q1, [x0]                                 // 19564
	add x27, x27, #4                             // 19568
	cmp x27, x2                                  // 19572
	b.lo .L19516                                 // 19576
.L19580:
	cmp x2, x1                                   // 19580
	b.hs .L19664                                 // 19584
	ldr x27, [x28, #8]                           // 19588 a
	mov x26, #57345                              // 19592
	movk x26, #127, lsl #16                      // 19596
	mov x25, #0                                  // 19600
.L19604:
	ldr s16, [x27, x2, lsl #2]                   // 19604 a
	mov x0, v16.d[0]                             // 19608
	sub w0, w0, w26                              // 19612
	ldr s16, [x27, x2, lsl #2]                   // 19616 a
	mov x3, v16.d[0]                             // 19620
	sub w3, w3, w26                              // 19624
	lsr w3, w3, #30                              // 19628
	sub w3, w25, w3                              // 19632
	and w3, w26, w3                              // 19636
	add w0, w0, w3                               // 19640
	add x3, x27, x2, lsl #2                      // 19644
	str w0, [x3]                                 // 19648
	add x2, x2, #1                               // 19652
	cmp x2, x1                                   // 19656
	b.lo .L19604                                 // 19660
.L19664:
	mov x0, #0                                   // 19664
	ldr x30, [sp], #16                           // 19668
	ret                                          // 19672
	.fill 4, 1, 0

// turn(uint32_t x, uint32_t *restrict a, uint64_t a_len)
// frame of 32 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_turn:
	str x30, [sp, #-16]!                         // 19680
	// for (uint64_t i = 0; i < a_len; i++) {
	//   a[i] = x + 8380417 - a[i];
	// }
	ldr x0, [x28, #8]                            // 19684 x
	dup v0.4s, w0                                // 19688
	mov x1, #57345                               // 19692
	movk x1, #127, lsl #16                       // 19696
	dup v1.4s, w1                                // 19700
	ldr x2, [x28, #24]                           // 19704 a_len
	and x3, x2, #0x3                             // 19708
	sub x3, x2, x3                               // 19712
	cmp x3, #0                                   // 19716
	b.ls .L19768                                 // 19720
	mov x27, #0                                  // 19724
	ldr x26, [x28, #16]                          // 19728 a
.L19732:
	add v2.4s, v0.4s, v1.4s                      // 19732
	add x1, x26, x27, lsl #2                     // 19736
	ldr q3, [x1]                                 // 19740
	sub v2.4s, v2.4s, v3.4s                      // 19744
	add x1, x26, x27, lsl #2                     // 19748
	str q2, [x1]                                 // 19752
	add x27, x27, #4                             // 19756
	cmp x27, x3                                  // 19760
	b.lo .L19732                                 // 19764
.L19768:
	cmp x3, x2                                   // 19768
	b.hs .L19824                                 // 19772
	ldr x27, [x28, #16]                          // 19776 a
	mov x26, #57345                              // 19780
	movk x26, #127, lsl #16                      // 19784
.L19788:
	add w1, w0, w26                              // 19788
	ldr s16, [x27, x3, lsl #2]                   // 19792 a
	mov x4, v16.d[0]                             // 19796
	sub w1, w1, w4                               // 19800
	add x4, x27, x3, lsl #2                      // 19804
	str w1, [x4]                                 // 19808
	add x3, x3, #1                               // 19812
	cmp x3, x2                                   // 19816
	b.lo .L19788                                 // 19820
.L19824:
	mov x0, #0                                   // 19824
	ldr x30, [sp], #16                           // 19828
	ret                                          // 19832
	.fill 4, 1, 0

// pack(uint64_t c, uint8_t *restrict o, uint64_t o_len, const uint32_t *a, uint64_t a_len)
// frame of 48 bytes at x28: arguments and saved values from 0
m_pack:
	str x30, [sp, #-16]!                         // 19840
	// uint64_t acc = 0;
	// for (uint64_t i = 0; i < a_len; i++) {
	ldr x0, [x28, #40]                           // 19844 a_len
	cmp x0, #0                                   // 19848
	b.ls .L19964                                 // 19852
	mov x27, #0                                  // 19856
	mov x26, x27                                 // 19860
	ldr x25, [x28, #8]                           // 19864 c
	ldr x24, [x28, #16]                          // 19868 o
	ldr x23, [x28, #32]                          // 19872 a
.L19876:
	//   acc += (uint64_t)a[i] << ((i * c) & 7);   [a=x23 i=x26 c=x25 acc=x27]
	ldr s16, [x23, x26, lsl #2]                  // 19876 a
	mov x1, v16.d[0]                             // 19880
	mul x2, x26, x25                             // 19884
	and x2, x2, #0x7                             // 19888
	lsl x1, x1, x2                               // 19892
	add x27, x27, x1                             // 19896
	//   for (uint64_t p = (i * c) >> 3, p_end = ((i + 1) * c) >> 3; p < p_end; p++) {   [i=x26 c=x25]
	mul x1, x26, x25                             // 19900
	lsr x1, x1, #3                               // 19904
	add x2, x26, #1                              // 19908
	mul x2, x2, x25                              // 19912
	lsr x2, x2, #3                               // 19916
	cmp x1, x2                                   // 19920
	b.hs .L19952                                 // 19924
.L19928:
	//     o[p] = (uint8_t)acc;   [acc=x27 o=x24 p=x1]
	uxtb w3, w27                                 // 19928
	strb w3, [x24, x1]                           // 19932 o
	//     acc = acc >> 8;   [acc=x27]
	lsr x27, x27, #8                             // 19936
	//   }   [p=x1 p_end=x2]
	add x1, x1, #1                               // 19940
	cmp x1, x2                                   // 19944
	b.lo .L19928                                 // 19948
.L19952:
	// }   [i=x26]
	add x26, x26, #1                             // 19952
	cmp x26, x0                                  // 19956
	b.lo .L19876                                 // 19960
.L19964:
	mov x0, #0                                   // 19964
	ldr x30, [sp], #16                           // 19968
	ret                                          // 19972
	.fill 8, 1, 0

// bounded(const mldsa_io *io, uint32_t a[256], const uint8_t s[512])
// frame of 2096 bytes at x28: arguments and saved values from 0, p from 32, m from 544, b from 1056
m_bounded:
	str x30, [sp, #-16]!                         // 19984
	eor v0.16b, v0.16b, v0.16b                   // 19988
	add x0, x28, #32                             // 19992 &p
	add x1, x28, #2096                           // 19996 &next frame
.L20000:
	str q0, [x0]                                 // 20000 zeros
	add x0, x0, #16                              // 20004
	cmp x0, x1                                   // 20008
	b.lo .L20000                                 // 20012
	// for (uint64_t t = 0; t < 512; t++) {
	mov x27, #0                                  // 20016
	ldr x26, [x28, #16]                          // 20020 s
	mov x25, #2                                  // 20024
	add x24, x28, #32                            // 20028 &p
.L20032:
	//   p[t] = (uint8_t)(((uint8_t)((s[t] & 15) - 15) >> 7) + (uint8_t)((uint32_t)2 * ((uint8_t)((s[t] >> 4) - 15) >> 7)));   [s=x26 t=x27]
	ldr b16, [x26, x27]                          // 20032 s
	mov x0, v16.d[0]                             // 20036
	and w0, w0, #0xf                             // 20040
	sub w0, w0, #15                              // 20044
	uxtb w0, w0                                  // 20048
	lsr w0, w0, #7                               // 20052
	ldr b16, [x26, x27]                          // 20056 s
	mov x1, v16.d[0]                             // 20060
	lsr w1, w1, #4                               // 20064
	sub w1, w1, #15                              // 20068
	uxtb w1, w1                                  // 20072
	lsr w1, w1, #7                               // 20076
	mul w1, w25, w1                              // 20080
	add w0, w0, w1                               // 20084
	strb w0, [x24, x27]                          // 20088 p
	// }   [t=x27]
	add x27, x27, #1                             // 20092
	cmp x27, #512                                // 20096
	b.lo .L20032                                 // 20100
	// reveal(io, m, p, 512);
	mov x27, #0                                  // 20104
	add x25, x28, #544                           // 20108 &m
.L20112:
	ldr b16, [x24, x27]                          // 20112 p
	mov x0, v16.d[0]                             // 20116
	strb w0, [x25, x27]                          // 20120 m
	add x27, x27, #1                             // 20124
	cmp x27, #512                                // 20128
	b.lo .L20112                                 // 20132
	str x25, [x28, #2104]                        // 20136 argument p
	ldr x0, [x28]                                // 20140 io
	str x0, [x28, #2096]                         // 20144 argument io
	mov x1, #512                                 // 20148
	str x1, [x28, #2112]                         // 20152 argument len
	mov x2, #1                                   // 20156
	str x2, [x28, #2120]                         // 20160 argument word
	add x28, x28, #2096                          // 20164
	bl m_out1                                    // 20168
	sub x28, x28, #2096                          // 20172
	// uint64_t n = 0;
	// for (uint64_t t = 0; t < 512; t++) {
	mov x27, #0                                  // 20176
	mov x26, x27                                 // 20180
	ldr x25, [x28, #16]                          // 20184 s
	add x24, x28, #1056                          // 20188 &b
	add x23, x28, #544                           // 20192 &m
.L20196:
	//   if (n < 256) {   [n=x27]
	cmp x27, #256                                // 20196
	b.hs .L20260                                 // 20200
	//     b[n] = s[t] & 15;   [s=x25 t=x26 n=x27]
	ldr b16, [x25, x26]                          // 20204 s
	mov x0, v16.d[0]                             // 20208
	and w0, w0, #0xf                             // 20212
	str w0, [x24, x27, lsl #2]                   // 20216 b
	//     n += m[t] & 1;   [t=x26 n=x27]
	ldrb w0, [x23, x26]                          // 20220 m
	and x0, x0, #0x1                             // 20224
	add x27, x27, x0                             // 20228
	//     b[n] = s[t] >> 4;   [s=x25 t=x26 n=x27]
	ldr b16, [x25, x26]                          // 20232 s
	mov x0, v16.d[0]                             // 20236
	lsr w0, w0, #4                               // 20240
	str w0, [x24, x27, lsl #2]                   // 20244 b
	//     n += (uint64_t)m[t] >> 1;   [t=x26 n=x27]
	ldrb w0, [x23, x26]                          // 20248 m
	lsr x0, x0, #1                               // 20252
	add x27, x27, x0                             // 20256
.L20260:
	// }   [t=x26]
	add x26, x26, #1                             // 20260
	cmp x26, #512                                // 20264
	b.lo .L20196                                 // 20268
	// p_vcopy(a, 256, b, 256);
	str x27, [x28, #16]                          // 20272 n
	str x24, [x28, #2120]                        // 20276 argument b
	ldr x0, [x28]                                // 20280 io
	str x0, [x28, #2096]                         // 20284 argument io
	ldr x1, [x28, #8]                            // 20288 a
	str x1, [x28, #2104]                         // 20292 argument a
	mov x2, #256                                 // 20296
	str x2, [x28, #2112]                         // 20300 argument a_len
	str x2, [x28, #2128]                         // 20304 argument b_len
	add x28, x28, #2096                          // 20308
	bl m_vcopy                                   // 20312
	sub x28, x28, #2096                          // 20316
	// p_fifth(a);
	ldr x0, [x28]                                // 20320 io
	str x0, [x28, #2096]                         // 20324 argument io
	ldr x0, [x28, #8]                            // 20328 a
	str x0, [x28, #2104]                         // 20332 argument a
	add x28, x28, #2096                          // 20336
	bl m_fifth                                   // 20340
	sub x28, x28, #2096                          // 20344
	// return n >> 8;
	ldr x0, [x28, #16]                           // 20348 n
	lsr x0, x0, #8                               // 20352
	ldr x30, [sp], #16                           // 20356
	ret                                          // 20360
	.fill 4, 1, 0

// fifth(uint32_t a[restrict 256])
// frame of 16 bytes at x28: arguments and saved values from 0
m_fifth:
	str x30, [sp, #-16]!                         // 20368
	// for (uint64_t i = 0; i < 256; i++) {
	mov x27, #0                                  // 20372
	ldr x26, [x28, #8]                           // 20376 a
	mov x25, #205                                // 20380
	mov x24, #5                                  // 20384
.L20388:
	//   a[i] = (a[i] & 15) - 5 * ((205 * (a[i] & 15)) >> 10);   [a=x26 i=x27]
	ldr s16, [x26, x27, lsl #2]                  // 20388 a
	mov x0, v16.d[0]                             // 20392
	and w0, w0, #0xf                             // 20396
	ldr s16, [x26, x27, lsl #2]                  // 20400 a
	mov x1, v16.d[0]                             // 20404
	and w1, w1, #0xf                             // 20408
	mul w1, w25, w1                              // 20412
	lsr w1, w1, #10                              // 20416
	mul w1, w24, w1                              // 20420
	sub w0, w0, w1                               // 20424
	str w0, [x26, x27, lsl #2]                   // 20428 a
	// }   [i=x27]
	add x27, x27, #1                             // 20432
	cmp x27, #256                                // 20436
	b.lo .L20388                                 // 20440
	mov x0, #0                                   // 20444
	ldr x30, [sp], #16                           // 20448
	ret                                          // 20452
	.fill 8, 1, 0

// vcopy(uint32_t *restrict a, uint64_t a_len, const uint32_t *b, uint64_t b_len)
// frame of 48 bytes at x28: arguments and saved values from 0; loops work on 128 bits at a time
m_vcopy:
	str x30, [sp, #-16]!                         // 20464
	// for (uint64_t i = 0; i < a_len; i++) {
	//   a[i] = b[i];
	// }
	ldr x0, [x28, #16]                           // 20468 a_len
	and x1, x0, #0x3                             // 20472
	sub x1, x0, x1                               // 20476
	cmp x1, #0                                   // 20480
	b.ls .L20528                                 // 20484
	mov x27, #0                                  // 20488
	ldr x26, [x28, #8]                           // 20492 a
	ldr x25, [x28, #24]                          // 20496 b
.L20500:
	add x2, x25, x27, lsl #2                     // 20500
	ldr q0, [x2]                                 // 20504
	add x2, x26, x27, lsl #2                     // 20508
	str q0, [x2]                                 // 20512
	add x27, x27, #4                             // 20516
	cmp x27, x1                                  // 20520
	b.lo .L20500                                 // 20524
.L20528:
	cmp x1, x0                                   // 20528
	b.hs .L20572                                 // 20532
	ldr x27, [x28, #8]                           // 20536 a
	ldr x26, [x28, #24]                          // 20540 b
.L20544:
	ldr s16, [x26, x1, lsl #2]                   // 20544 b
	mov x2, v16.d[0]                             // 20548
	add x3, x27, x1, lsl #2                      // 20552
	str w2, [x3]                                 // 20556
	add x1, x1, #1                               // 20560
	cmp x1, x0                                   // 20564
	b.lo .L20544                                 // 20568
.L20572:
	mov x0, #0                                   // 20572
	ldr x30, [sp], #16                           // 20576
	ret                                          // 20580
	.fill 8, 1, 0

// expand(uint32_t A[restrict 14336], const uint8_t rho[32])
// frame of 1072 bytes at x28: arguments and saved values from 0, s from 48, ix from 1056
m_expand:
	str x30, [sp, #-16]!                         // 20592
	eor v0.16b, v0.16b, v0.16b                   // 20596
	add x0, x28, #48                             // 20600 &s
	add x1, x28, #1072                           // 20604 &next frame
.L20608:
	str q0, [x0]                                 // 20608 zeros
	add x0, x0, #16                              // 20612
	cmp x0, x1                                   // 20616
	b.lo .L20608                                 // 20620
	// uint64_t ok = 1;
	// for (uint64_t r = 0; r < 8; r++) {
	mov x0, #1                                   // 20624
	str x0, [x28, #24]                           // 20628 =1
	mov x27, #0                                  // 20632
	ldr x26, [x28]                               // 20636 io
	ldr x25, [x28, #16]                          // 20640 rho
.L20644:
	//   for (uint64_t c = 0; c < 7; c++) {
	str x27, [x28, #32]                          // 20644 r
	mov x24, #0                                  // 20648
.L20652:
	//     ix[0] = (uint8_t)c;   [c=x24]
	strb w24, [x28, #1056]                       // 20652 ix
	//     ix[1] = (uint8_t)r;   [r=x27]
	strb w27, [x28, #1057]                       // 20656 ix+1
	//     p_shake128_2(rho, 32, ix, 2, s, 840);   [rho=x25 io=x26]
	str x24, [x28, #40]                          // 20660 c
	str x26, [x28, #1072]                        // 20664 argument io
	str x25, [x28, #1080]                        // 20668 argument m0
	mov x0, #32                                  // 20672
	str x0, [x28, #1088]                         // 20676 argument m0_len
	add x1, x28, #1056                           // 20680 &ix
	str x1, [x28, #1096]                         // 20684 argument m1
	mov x2, #2                                   // 20688
	str x2, [x28, #1104]                         // 20692 argument m1_len
	add x3, x28, #48                             // 20696 &s
	str x3, [x28, #1112]                         // 20700 argument out
	mov x4, #840                                 // 20704
	str x4, [x28, #1120]                         // 20708 argument out_len
	add x28, x28, #1072                          // 20712
	bl m_shake128_2                              // 20716
	sub x28, x28, #1072                          // 20720
	//     uint64_t a = p_uniform(280, A + 256 * (7 * r + c), s);
	mov x0, #7                                   // 20724
	ldr x1, [x28, #32]                           // 20728 r
	mul x2, x0, x1                               // 20732
	ldr x3, [x28, #40]                           // 20736 c
	add x2, x2, x3                               // 20740
	mov x4, #256                                 // 20744
	mul x2, x4, x2                               // 20748
	ldr x5, [x28, #8]                            // 20752 A
	add x2, x5, x2, lsl #2                       // 20756
	str x2, [x28, #1088]                         // 20760 argument a
	ldr x2, [x28]                                // 20764 io
	str x2, [x28, #1072]                         // 20768 argument io
	mov x6, #280                                 // 20772
	str x6, [x28, #1080]                         // 20776 argument k
	add x7, x28, #48                             // 20780 &s
	str x7, [x28, #1096]                         // 20784 argument s
	add x28, x28, #1072                          // 20788
	bl m_uniform                                 // 20792
	sub x28, x28, #1072                          // 20796
	//     if (a == 0) {   [a=x0]
	cmp x0, #0                                   // 20800
	b.ne .L20952                                 // 20804
	//       p_shake128_2(rho, 32, ix, 2, s, 1008);
	ldr x0, [x28]                                // 20808 io
	str x0, [x28, #1072]                         // 20812 argument io
	ldr x1, [x28, #16]                           // 20816 rho
	str x1, [x28, #1080]                         // 20820 argument m0
	mov x2, #32                                  // 20824
	str x2, [x28, #1088]                         // 20828 argument m0_len
	add x3, x28, #1056                           // 20832 &ix
	str x3, [x28, #1096]                         // 20836 argument m1
	mov x4, #2                                   // 20840
	str x4, [x28, #1104]                         // 20844 argument m1_len
	add x5, x28, #48                             // 20848 &s
	str x5, [x28, #1112]                         // 20852 argument out
	mov x6, #1008                                // 20856
	str x6, [x28, #1120]                         // 20860 argument out_len
	add x28, x28, #1072                          // 20864
	bl m_shake128_2                              // 20868
	sub x28, x28, #1072                          // 20872
	//       a = p_uniform(336, A + 256 * (7 * r + c), s);
	mov x0, #7                                   // 20876
	ldr x1, [x28, #32]                           // 20880 r
	mul x2, x0, x1                               // 20884
	ldr x3, [x28, #40]                           // 20888 c
	add x2, x2, x3                               // 20892
	mov x4, #256                                 // 20896
	mul x2, x4, x2                               // 20900
	ldr x5, [x28, #8]                            // 20904 A
	add x2, x5, x2, lsl #2                       // 20908
	str x2, [x28, #1088]                         // 20912 argument a
	ldr x2, [x28]                                // 20916 io
	str x2, [x28, #1072]                         // 20920 argument io
	mov x6, #336                                 // 20924
	str x6, [x28, #1080]                         // 20928 argument k
	add x7, x28, #48                             // 20932 &s
	str x7, [x28, #1096]                         // 20936 argument s
	add x28, x28, #1072                          // 20940
	bl m_uniform                                 // 20944
	sub x28, x28, #1072                          // 20948
.L20952:
	//     ok &= a;   [a=x0]
	ldr x1, [x28, #24]                           // 20952 ok
	and x0, x1, x0                               // 20956
	//   }
	ldr x1, [x28, #40]                           // 20960 c
	add x24, x1, #1                              // 20964
	str x0, [x28, #24]                           // 20968 ok
	ldr x26, [x28]                               // 20972 io
	ldr x27, [x28, #32]                          // 20976 r
	ldr x25, [x28, #16]                          // 20980 rho
	cmp x24, #7                                  // 20984
	b.lo .L20652                                 // 20988
	// }   [r=x27]
	add x27, x27, #1                             // 20992
	cmp x27, #8                                  // 20996
	b.lo .L20644                                 // 21000
	// return ok;
	ldr x30, [sp], #16                           // 21004
	ret                                          // 21008
	.fill 12, 1, 0

// uniform(uint64_t k, uint32_t a[restrict 256], const uint8_t s[1008])
// frame of 32 bytes at x28: arguments and saved values from 0
m_uniform:
	str x30, [sp, #-16]!                         // 21024
	// uint64_t n = 0;
	// for (uint64_t t = 0, t_end = k; t < t_end; t++) {
	mov x0, #0                                   // 21028
	ldr x1, [x28, #8]                            // 21032 k
	cmp x1, #0                                   // 21036
	b.ls .L21144                                 // 21040
	mov x27, x0                                  // 21044
	ldr x26, [x28, #16]                          // 21048 a
	ldr x25, [x28, #24]                          // 21052 s
	mov x24, #3                                  // 21056
	mov x23, #57345                              // 21060
	movk x23, #127, lsl #16                      // 21064
.L21068:
	//   uint32_t load24_r = p_load24(s + 3 * t);   [t=x27 s=x25]
	mul x2, x24, x27                             // 21068
	add x2, x25, x2                              // 21072
	//     load24: return s[0] + ((uint32_t)s[1] << 8) + ((uint32_t)s[2] << 16);
	ldrh w3, [x2]                                // 21076
	ldrb w2, [x2, #2]                            // 21080
	lsl x2, x2, #16                              // 21084
	add x2, x3, x2                               // 21088
	//   uint32_t z = load24_r & 0x7fffff;   [load24_r=x2]
	and w2, w2, #0x7fffff                        // 21092
	//   if (z < 8380417 && n < 256) {   [z=x2 n=x0]
	cmp x2, x23                                  // 21096
	cset w3, lo                                  // 21100
	cmp x0, #256                                 // 21104
	cset w4, lo                                  // 21108
	and w3, w3, w4                               // 21112
	cmp x3, #0                                   // 21116
	b.eq .L21132                                 // 21120
	//     a[n] = z;   [a=x26 n=x0 z=x2]
	str w2, [x26, x0, lsl #2]                    // 21124 a
	//     n += 1;   [n=x0]
	add x0, x0, #1                               // 21128
.L21132:
	// }   [t=x27 t_end=x1]
	add x27, x27, #1                             // 21132
	cmp x27, x1                                  // 21136
	b.lo .L21068                                 // 21140
.L21144:
	// return n >> 8;   [n=x0]
	lsr x0, x0, #8                               // 21144
	ldr x30, [sp], #16                           // 21148
	ret                                          // 21152
	.fill 12, 1, 0

// shake128_2(const uint8_t *m0, uint64_t m0_len, const uint8_t *m1, uint64_t m1_len, uint8_t *restrict out, uint64_t out_len)
// frame of 272 bytes at x28: arguments and saved values from 0, state from 64
m_shake128_2:
	str x30, [sp, #-16]!                         // 21168
	eor v0.16b, v0.16b, v0.16b                   // 21172
	add x0, x28, #64                             // 21176 &state
	add x1, x28, #272                            // 21180 &next frame
.L21184:
	str q0, [x0]                                 // 21184 zeros
	add x0, x0, #16                              // 21188
	cmp x0, x1                                   // 21192
	b.lo .L21184                                 // 21196
	// uint64_t pos = 0;
	// pos = p_sponge_absorb(pos, 168, state, m0, m0_len);   [pos=0]
	ldr x0, [x28]                                // 21200 io
	str x0, [x28, #272]                          // 21204 argument io
	mov x2, #0                                   // 21208
	str x2, [x28, #280]                          // 21212 argument p
	mov x3, #168                                 // 21216
	str x3, [x28, #288]                          // 21220 argument rate
	add x4, x28, #64                             // 21224 &state
	str x4, [x28, #296]                          // 21228 argument a
	ldr x5, [x28, #8]                            // 21232 m0
	str x5, [x28, #304]                          // 21236 argument m
	ldr x5, [x28, #16]                           // 21240 m0_len
	str x5, [x28, #312]                          // 21244 argument m_len
	add x28, x28, #272                           // 21248
	bl m_sponge_absorb                           // 21252
	sub x28, x28, #272                           // 21256
	// pos = p_sponge_absorb(pos, 168, state, m1, m1_len);   [pos=x0]
	str x0, [x28, #280]                          // 21260 argument p
	ldr x0, [x28]                                // 21264 io
	str x0, [x28, #272]                          // 21268 argument io
	mov x1, #168                                 // 21272
	str x1, [x28, #288]                          // 21276 argument rate
	add x2, x28, #64                             // 21280 &state
	str x2, [x28, #296]                          // 21284 argument a
	ldr x3, [x28, #24]                           // 21288 m1
	str x3, [x28, #304]                          // 21292 argument m
	ldr x3, [x28, #32]                           // 21296 m1_len
	str x3, [x28, #312]                          // 21300 argument m_len
	add x28, x28, #272                           // 21304
	bl m_sponge_absorb                           // 21308
	sub x28, x28, #272                           // 21312
	// p_sponge_squeeze(pos, 168, 31, state, out, out_len);   [pos=x0]
	str x0, [x28, #280]                          // 21316 argument p
	ldr x0, [x28]                                // 21320 io
	str x0, [x28, #272]                          // 21324 argument io
	mov x0, #168                                 // 21328
	str x0, [x28, #288]                          // 21332 argument rate
	mov x1, #31                                  // 21336
	str x1, [x28, #296]                          // 21340 argument d
	add x2, x28, #64                             // 21344 &state
	str x2, [x28, #304]                          // 21348 argument a
	ldr x3, [x28, #40]                           // 21352 out
	str x3, [x28, #312]                          // 21356 argument out
	ldr x3, [x28, #48]                           // 21360 out_len
	str x3, [x28, #320]                          // 21364 argument out_len
	add x28, x28, #272                           // 21368
	bl m_sponge_squeeze                          // 21372
	sub x28, x28, #272                           // 21376
	mov x0, #0                                   // 21380
	ldr x30, [sp], #16                           // 21384
	ret                                          // 21388
	.fill 16, 1, 0

// shake256_2(const uint8_t *m0, uint64_t m0_len, const uint8_t *m1, uint64_t m1_len, uint8_t *restrict out, uint64_t out_len)
// frame of 272 bytes at x28: arguments and saved values from 0, state from 64
m_shake256_2:
	str x30, [sp, #-16]!                         // 21408
	eor v0.16b, v0.16b, v0.16b                   // 21412
	add x0, x28, #64                             // 21416 &state
	add x1, x28, #272                            // 21420 &next frame
.L21424:
	str q0, [x0]                                 // 21424 zeros
	add x0, x0, #16                              // 21428
	cmp x0, x1                                   // 21432
	b.lo .L21424                                 // 21436
	// uint64_t pos = 0;
	// pos = p_sponge_absorb(pos, 136, state, m0, m0_len);   [pos=0]
	ldr x0, [x28]                                // 21440 io
	str x0, [x28, #272]                          // 21444 argument io
	mov x2, #0                                   // 21448
	str x2, [x28, #280]                          // 21452 argument p
	mov x3, #136                                 // 21456
	str x3, [x28, #288]                          // 21460 argument rate
	add x4, x28, #64                             // 21464 &state
	str x4, [x28, #296]                          // 21468 argument a
	ldr x5, [x28, #8]                            // 21472 m0
	str x5, [x28, #304]                          // 21476 argument m
	ldr x5, [x28, #16]                           // 21480 m0_len
	str x5, [x28, #312]                          // 21484 argument m_len
	add x28, x28, #272                           // 21488
	bl m_sponge_absorb                           // 21492
	sub x28, x28, #272                           // 21496
	// pos = p_sponge_absorb(pos, 136, state, m1, m1_len);   [pos=x0]
	str x0, [x28, #280]                          // 21500 argument p
	ldr x0, [x28]                                // 21504 io
	str x0, [x28, #272]                          // 21508 argument io
	mov x1, #136                                 // 21512
	str x1, [x28, #288]                          // 21516 argument rate
	add x2, x28, #64                             // 21520 &state
	str x2, [x28, #296]                          // 21524 argument a
	ldr x3, [x28, #24]                           // 21528 m1
	str x3, [x28, #304]                          // 21532 argument m
	ldr x3, [x28, #32]                           // 21536 m1_len
	str x3, [x28, #312]                          // 21540 argument m_len
	add x28, x28, #272                           // 21544
	bl m_sponge_absorb                           // 21548
	sub x28, x28, #272                           // 21552
	// p_sponge_squeeze(pos, 136, 31, state, out, out_len);   [pos=x0]
	str x0, [x28, #280]                          // 21556 argument p
	ldr x0, [x28]                                // 21560 io
	str x0, [x28, #272]                          // 21564 argument io
	mov x0, #136                                 // 21568
	str x0, [x28, #288]                          // 21572 argument rate
	mov x1, #31                                  // 21576
	str x1, [x28, #296]                          // 21580 argument d
	add x2, x28, #64                             // 21584 &state
	str x2, [x28, #304]                          // 21588 argument a
	ldr x3, [x28, #40]                           // 21592 out
	str x3, [x28, #312]                          // 21596 argument out
	ldr x3, [x28, #48]                           // 21600 out_len
	str x3, [x28, #320]                          // 21604 argument out_len
	add x28, x28, #272                           // 21608
	bl m_sponge_squeeze                          // 21612
	sub x28, x28, #272                           // 21616
	mov x0, #0                                   // 21620
	ldr x30, [sp], #16                           // 21624
	ret                                          // 21628
	.fill 16, 1, 0

// shake256_1(const uint8_t *m0, uint64_t m0_len, uint8_t *restrict out, uint64_t out_len)
// frame of 256 bytes at x28: arguments and saved values from 0, state from 48
m_shake256_1:
	str x30, [sp, #-16]!                         // 21648
	eor v0.16b, v0.16b, v0.16b                   // 21652
	add x0, x28, #48                             // 21656 &state
	add x1, x28, #256                            // 21660 &next frame
.L21664:
	str q0, [x0]                                 // 21664 zeros
	add x0, x0, #16                              // 21668
	cmp x0, x1                                   // 21672
	b.lo .L21664                                 // 21676
	// uint64_t pos = 0;
	// pos = p_sponge_absorb(pos, 136, state, m0, m0_len);   [pos=0]
	ldr x0, [x28]                                // 21680 io
	str x0, [x28, #256]                          // 21684 argument io
	mov x2, #0                                   // 21688
	str x2, [x28, #264]                          // 21692 argument p
	mov x3, #136                                 // 21696
	str x3, [x28, #272]                          // 21700 argument rate
	add x4, x28, #48                             // 21704 &state
	str x4, [x28, #280]                          // 21708 argument a
	ldr x5, [x28, #8]                            // 21712 m0
	str x5, [x28, #288]                          // 21716 argument m
	ldr x5, [x28, #16]                           // 21720 m0_len
	str x5, [x28, #296]                          // 21724 argument m_len
	add x28, x28, #256                           // 21728
	bl m_sponge_absorb                           // 21732
	sub x28, x28, #256                           // 21736
	// p_sponge_squeeze(pos, 136, 31, state, out, out_len);   [pos=x0]
	str x0, [x28, #264]                          // 21740 argument p
	ldr x0, [x28]                                // 21744 io
	str x0, [x28, #256]                          // 21748 argument io
	mov x0, #136                                 // 21752
	str x0, [x28, #272]                          // 21756 argument rate
	mov x1, #31                                  // 21760
	str x1, [x28, #280]                          // 21764 argument d
	add x2, x28, #48                             // 21768 &state
	str x2, [x28, #288]                          // 21772 argument a
	ldr x3, [x28, #24]                           // 21776 out
	str x3, [x28, #296]                          // 21780 argument out
	ldr x3, [x28, #32]                           // 21784 out_len
	str x3, [x28, #304]                          // 21788 argument out_len
	add x28, x28, #256                           // 21792
	bl m_sponge_squeeze                          // 21796
	sub x28, x28, #256                           // 21800
	mov x0, #0                                   // 21804
	ldr x30, [sp], #16                           // 21808
	ret                                          // 21812
	.fill 8, 1, 0

// shake256_3(const uint8_t *m0, uint64_t m0_len, const uint8_t *m1, uint64_t m1_len, const uint8_t *m2, uint64_t m2_len, uint8_t *restrict out, uint64_t out_len)
// frame of 288 bytes at x28: arguments and saved values from 0, state from 80
m_shake256_3:
	str x30, [sp, #-16]!                         // 21824
	eor v0.16b, v0.16b, v0.16b                   // 21828
	add x0, x28, #80                             // 21832 &state
	add x1, x28, #288                            // 21836 &next frame
.L21840:
	str q0, [x0]                                 // 21840 zeros
	add x0, x0, #16                              // 21844
	cmp x0, x1                                   // 21848
	b.lo .L21840                                 // 21852
	// uint64_t pos = 0;
	// pos = p_sponge_absorb(pos, 136, state, m0, m0_len);   [pos=0]
	ldr x0, [x28]                                // 21856 io
	str x0, [x28, #288]                          // 21860 argument io
	mov x2, #0                                   // 21864
	str x2, [x28, #296]                          // 21868 argument p
	mov x3, #136                                 // 21872
	str x3, [x28, #304]                          // 21876 argument rate
	add x4, x28, #80                             // 21880 &state
	str x4, [x28, #312]                          // 21884 argument a
	ldr x5, [x28, #8]                            // 21888 m0
	str x5, [x28, #320]                          // 21892 argument m
	ldr x5, [x28, #16]                           // 21896 m0_len
	str x5, [x28, #328]                          // 21900 argument m_len
	add x28, x28, #288                           // 21904
	bl m_sponge_absorb                           // 21908
	sub x28, x28, #288                           // 21912
	// pos = p_sponge_absorb(pos, 136, state, m1, m1_len);   [pos=x0]
	str x0, [x28, #296]                          // 21916 argument p
	ldr x0, [x28]                                // 21920 io
	str x0, [x28, #288]                          // 21924 argument io
	mov x1, #136                                 // 21928
	str x1, [x28, #304]                          // 21932 argument rate
	add x2, x28, #80                             // 21936 &state
	str x2, [x28, #312]                          // 21940 argument a
	ldr x3, [x28, #24]                           // 21944 m1
	str x3, [x28, #320]                          // 21948 argument m
	ldr x3, [x28, #32]                           // 21952 m1_len
	str x3, [x28, #328]                          // 21956 argument m_len
	add x28, x28, #288                           // 21960
	bl m_sponge_absorb                           // 21964
	sub x28, x28, #288                           // 21968
	// pos = p_sponge_absorb(pos, 136, state, m2, m2_len);   [pos=x0]
	str x0, [x28, #296]                          // 21972 argument p
	ldr x0, [x28]                                // 21976 io
	str x0, [x28, #288]                          // 21980 argument io
	mov x1, #136                                 // 21984
	str x1, [x28, #304]                          // 21988 argument rate
	add x2, x28, #80                             // 21992 &state
	str x2, [x28, #312]                          // 21996 argument a
	ldr x3, [x28, #40]                           // 22000 m2
	str x3, [x28, #320]                          // 22004 argument m
	ldr x3, [x28, #48]                           // 22008 m2_len
	str x3, [x28, #328]                          // 22012 argument m_len
	add x28, x28, #288                           // 22016
	bl m_sponge_absorb                           // 22020
	sub x28, x28, #288                           // 22024
	// p_sponge_squeeze(pos, 136, 31, state, out, out_len);   [pos=x0]
	str x0, [x28, #296]                          // 22028 argument p
	ldr x0, [x28]                                // 22032 io
	str x0, [x28, #288]                          // 22036 argument io
	mov x0, #136                                 // 22040
	str x0, [x28, #304]                          // 22044 argument rate
	mov x1, #31                                  // 22048
	str x1, [x28, #312]                          // 22052 argument d
	add x2, x28, #80                             // 22056 &state
	str x2, [x28, #320]                          // 22060 argument a
	ldr x3, [x28, #56]                           // 22064 out
	str x3, [x28, #328]                          // 22068 argument out
	ldr x3, [x28, #64]                           // 22072 out_len
	str x3, [x28, #336]                          // 22076 argument out_len
	add x28, x28, #288                           // 22080
	bl m_sponge_squeeze                          // 22084
	sub x28, x28, #288                           // 22088
	mov x0, #0                                   // 22092
	ldr x30, [sp], #16                           // 22096
	ret                                          // 22100
	.fill 8, 1, 0

// sponge_squeeze(uint64_t p, uint64_t rate, uint64_t d, uint64_t a[restrict 25], uint8_t *restrict out, uint64_t out_len)
// frame of 64 bytes at x28: arguments and saved values from 0
m_sponge_squeeze:
	str x30, [sp, #-16]!                         // 22112
	// p_sponge_xor(p, d, a);
	//   sponge_xor: a[p >> 3] ^= (uint64_t)(uint8_t)b << (8 * (p & 7));
	ldr x0, [x28, #8]                            // 22116 p
	lsr x1, x0, #3                               // 22120
	lsr x2, x0, #3                               // 22124
	ldr x3, [x28, #32]                           // 22128 sponge_squeeze.a
	ldr x2, [x3, x2, lsl #3]                     // 22132 sponge_squeeze.a
	ldr x4, [x28, #24]                           // 22136 b
	uxtb w4, w4                                  // 22140
	and x0, x0, #0x7                             // 22144
	mov x5, #8                                   // 22148
	mul x0, x5, x0                               // 22152
	lsl x0, x4, x0                               // 22156
	eor x0, x2, x0                               // 22160
	str x0, [x3, x1, lsl #3]                     // 22164 sponge_squeeze.a
	// p_sponge_xor(rate - 1, 128, a);
	ldr x0, [x28, #16]                           // 22168 rate
	sub x1, x0, #1                               // 22172
	//   sponge_xor: a[p >> 3] ^= (uint64_t)(uint8_t)b << (8 * (p & 7));   [p=x1 sponge_squeeze.a=x3 b=128]
	lsr x2, x1, #3                               // 22176
	lsr x4, x1, #3                               // 22180
	ldr x4, [x3, x4, lsl #3]                     // 22184 sponge_squeeze.a
	and x1, x1, #0x7                             // 22188
	mul x1, x5, x1                               // 22192
	mov x6, #128                                 // 22196
	lsl x1, x6, x1                               // 22200
	eor x1, x4, x1                               // 22204
	str x1, [x3, x2, lsl #3]                     // 22208 sponge_squeeze.a
	// uint64_t blocks = out_len / rate;   [rate=x0]
	ldr x1, [x28, #48]                           // 22212 out_len
	udiv x2, x1, x0                              // 22216
	// for (uint64_t i = 0, i_end = blocks; i < i_end; i++) {   [blocks=x2]
	cmp x2, #0                                   // 22220
	b.ls .L22364                                 // 22224
	str x2, [x28, #24]                           // 22228 blocks
	mov x4, #0                                   // 22232
	str x4, [x28, #8]                            // 22236 =0
	ldr x27, [x28]                               // 22240 io
.L22244:
	//   p_keccak_f(a);   [a=x3 io=x27]
	str x27, [x28, #64]                          // 22244 argument io
	str x3, [x28, #72]                           // 22248 argument a
	add x28, x28, #64                            // 22252
	bl m_keccak_f                                // 22256
	sub x28, x28, #64                            // 22260
	//   p_sponge_read(out + rate * i, rate, a);
	ldr x0, [x28, #16]                           // 22264 rate
	ldr x1, [x28, #8]                            // 22268 i
	mul x2, x0, x1                               // 22272
	ldr x3, [x28, #40]                           // 22276 out
	add x2, x3, x2                               // 22280
	str x2, [x28, #72]                           // 22284 argument out
	str x0, [x28, #80]                           // 22288 argument out_len
	ldr x2, [x28]                                // 22292 io
	str x2, [x28, #64]                           // 22296 argument io
	ldr x4, [x28, #32]                           // 22300 a
	str x4, [x28, #88]                           // 22304 argument a
	add x28, x28, #64                            // 22308
	bl m_sponge_read                             // 22312
	sub x28, x28, #64                            // 22316
	// }
	ldr x0, [x28, #8]                            // 22320 i
	add x0, x0, #1                               // 22324
	str x0, [x28, #8]                            // 22328 i
	ldr x27, [x28]                               // 22332 io
	ldr x3, [x28, #32]                           // 22336 a
	ldr x1, [x28, #24]                           // 22340 blocks
	cmp x0, x1                                   // 22344
	b.lo .L22244                                 // 22348
	ldr x0, [x28, #16]                           // 22352 rate
	mov x2, x1                                   // 22356
	ldr x1, [x28, #48]                           // 22360 out_len
.L22364:
	// uint64_t rest = out_len % rate;   [out_len=x1 rate=x0]
	udiv x4, x1, x0                              // 22364
	mul x4, x4, x0                               // 22368
	sub x1, x1, x4                               // 22372
	// if (rest != 0) {   [rest=x1]
	cmp x1, #0                                   // 22376
	b.eq .L22476                                 // 22380
	//   p_keccak_f(a);   [a=x3]
	str x1, [x28, #8]                            // 22384 rest
	str x2, [x28, #24]                           // 22388 blocks
	str x3, [x28, #72]                           // 22392 argument a
	ldr x4, [x28]                                // 22396 io
	str x4, [x28, #64]                           // 22400 argument io
	add x28, x28, #64                            // 22404
	bl m_keccak_f                                // 22408
	sub x28, x28, #64                            // 22412
	//   p_sponge_read(out + rate * blocks, rest, a);
	ldr x0, [x28, #16]                           // 22416 rate
	ldr x1, [x28, #24]                           // 22420 blocks
	mul x0, x0, x1                               // 22424
	ldr x1, [x28, #40]                           // 22428 out
	add x0, x1, x0                               // 22432
	str x0, [x28, #72]                           // 22436 argument out
	ldr x0, [x28]                                // 22440 io
	str x0, [x28, #64]                           // 22444 argument io
	ldr x0, [x28, #8]                            // 22448 rest
	str x0, [x28, #80]                           // 22452 argument out_len
	ldr x0, [x28, #32]                           // 22456 a
	str x0, [x28, #88]                           // 22460 argument a
	add x28, x28, #64                            // 22464
	bl m_sponge_read                             // 22468
	sub x28, x28, #64                            // 22472
.L22476:
	mov x0, #0                                   // 22476
	ldr x30, [sp], #16                           // 22480
	ret                                          // 22484
	.fill 8, 1, 0

// sponge_read(uint8_t *restrict out, uint64_t out_len, const uint64_t a[25])
// frame of 32 bytes at x28: arguments and saved values from 0
m_sponge_read:
	str x30, [sp, #-16]!                         // 22496
	// for (uint64_t i = 0, i_end = out_len >> 3; i < i_end; i++) {
	ldr x0, [x28, #16]                           // 22500 out_len
	lsr x1, x0, #3                               // 22504
	cmp x1, #0                                   // 22508
	b.ls .L22648                                 // 22512
	mov x27, #0                                  // 22516
	ldr x26, [x28, #8]                           // 22520 out
	ldr x25, [x28, #24]                          // 22524 a
	mov x24, #8                                  // 22528
.L22532:
	//   p_store_lane(a[i], out + 8 * i);   [a=x25 i=x27 out=x26]
	ldr x2, [x25, x27, lsl #3]                   // 22532 a
	mul x3, x24, x27                             // 22536
	add x3, x26, x3                              // 22540
	//     store_lane: out[0] = (uint8_t)v;   [v=x2]
	uxtb w4, w2                                  // 22544
	strb w4, [x3]                                // 22548
	//     store_lane: out[1] = (uint8_t)(v >> 8);   [v=x2]
	lsr x4, x2, #8                               // 22552
	uxtb w4, w4                                  // 22556
	strb w4, [x3, #1]                            // 22560
	//     store_lane: out[2] = (uint8_t)(v >> 16);   [v=x2]
	lsr x4, x2, #16                              // 22564
	uxtb w4, w4                                  // 22568
	strb w4, [x3, #2]                            // 22572
	//     store_lane: out[3] = (uint8_t)(v >> 24);   [v=x2]
	lsr x4, x2, #24                              // 22576
	uxtb w4, w4                                  // 22580
	strb w4, [x3, #3]                            // 22584
	//     store_lane: out[4] = (uint8_t)(v >> 32);   [v=x2]
	lsr x4, x2, #32                              // 22588
	uxtb w4, w4                                  // 22592
	strb w4, [x3, #4]                            // 22596
	//     store_lane: out[5] = (uint8_t)(v >> 40);   [v=x2]
	lsr x4, x2, #40                              // 22600
	uxtb w4, w4                                  // 22604
	strb w4, [x3, #5]                            // 22608
	//     store_lane: out[6] = (uint8_t)(v >> 48);   [v=x2]
	lsr x4, x2, #48                              // 22612
	uxtb w4, w4                                  // 22616
	strb w4, [x3, #6]                            // 22620
	//     store_lane: out[7] = (uint8_t)(v >> 56);   [v=x2]
	lsr x2, x2, #56                              // 22624
	uxtb w2, w2                                  // 22628
	strb w2, [x3, #7]                            // 22632
	// }   [i=x27 i_end=x1]
	add x27, x27, #1                             // 22636
	cmp x27, x1                                  // 22640
	b.lo .L22532                                 // 22644
.L22648:
	// for (uint64_t j = out_len - (out_len & 7); j < out_len; j++) {   [out_len=x0]
	and x1, x0, #0x7                             // 22648
	sub x1, x0, x1                               // 22652
	cmp x1, x0                                   // 22656
	b.hs .L22716                                 // 22660
	ldr x27, [x28, #8]                           // 22664 out
	ldr x26, [x28, #24]                          // 22668 a
	mov x25, #8                                  // 22672
.L22676:
	//   out[j] = (uint8_t)(a[j >> 3] >> (8 * (j & 7)));   [j=x1 a=x26 out=x27]
	lsr x2, x1, #3                               // 22676
	ldr x2, [x26, x2, lsl #3]                    // 22680 a
	and x3, x1, #0x7                             // 22684
	mul x3, x25, x3                              // 22688
	lsr x2, x2, x3                               // 22692
	uxtb w2, w2                                  // 22696
	strb w2, [x27, x1]                           // 22700 out
	// }   [j=x1]
	add x1, x1, #1                               // 22704
	cmp x1, x0                                   // 22708
	b.lo .L22676                                 // 22712
.L22716:
	mov x0, #0                                   // 22716
	ldr x30, [sp], #16                           // 22720
	ret                                          // 22724
	.fill 8, 1, 0

// sponge_absorb(uint64_t p, uint64_t rate, uint64_t a[restrict 25], const uint8_t *m, uint64_t m_len)
// frame of 48 bytes at x28: arguments and saved values from 0
m_sponge_absorb:
	str x30, [sp, #-16]!                         // 22736
	// uint64_t pos = p;
	// for (uint64_t i = 0; i < m_len; i++) {
	ldr x0, [x28, #40]                           // 22740 m_len
	cmp x0, #0                                   // 22744
	b.ls .L22904                                 // 22748
	ldr x27, [x28, #8]                           // 22752 p
	mov x26, #0                                  // 22756
	ldr x25, [x28]                               // 22760 io
	ldr x24, [x28, #16]                          // 22764 rate
	ldr x23, [x28, #24]                          // 22768 a
	ldr x22, [x28, #32]                          // 22772 m
.L22776:
	//   p_sponge_xor(pos, m[i], a);   [m=x22 i=x26 pos=x27]
	ldr b16, [x22, x26]                          // 22776 m
	mov x1, v16.d[0]                             // 22780
	//     sponge_xor: a[p >> 3] ^= (uint64_t)(uint8_t)b << (8 * (p & 7));   [p=x27 sponge_absorb.a=x23 b=x1]
	lsr x2, x27, #3                              // 22784
	lsr x3, x27, #3                              // 22788
	ldr x3, [x23, x3, lsl #3]                    // 22792 sponge_absorb.a
	uxtb w1, w1                                  // 22796
	and x4, x27, #0x7                            // 22800
	mov x5, #8                                   // 22804
	mul x4, x5, x4                               // 22808
	lsl x1, x1, x4                               // 22812
	eor x1, x3, x1                               // 22816
	str x1, [x23, x2, lsl #3]                    // 22820 sponge_absorb.a
	//   pos += 1;   [pos=x27]
	add x27, x27, #1                             // 22824
	//   if (pos == rate) {   [pos=x27 rate=x24]
	cmp x27, x24                                 // 22828
	b.ne .L22888                                 // 22832
	//     p_keccak_f(a);   [a=x23 io=x25]
	str x26, [x28, #8]                           // 22836 i
	str x25, [x28, #48]                          // 22840 argument io
	str x23, [x28, #56]                          // 22844 argument a
	add x28, x28, #48                            // 22848
	bl m_keccak_f                                // 22852
	sub x28, x28, #48                            // 22856
	//     pos = 0;
	ldr x25, [x28]                               // 22860 io
	ldr x24, [x28, #16]                          // 22864 rate
	mov x27, #0                                  // 22868
	ldr x23, [x28, #24]                          // 22872 a
	ldr x22, [x28, #32]                          // 22876 m
	ldr x26, [x28, #8]                           // 22880 i
	ldr x0, [x28, #40]                           // 22884
.L22888:
	// }   [i=x26]
	add x26, x26, #1                             // 22888
	cmp x26, x0                                  // 22892
	b.lo .L22776                                 // 22896
	str x27, [x28, #8]                           // 22900 pos
.L22904:
	// return pos;
	ldr x0, [x28, #8]                            // 22904 pos
	ldr x30, [sp], #16                           // 22908
	ret                                          // 22912
	.fill 12, 1, 0

// keccak_f(uint64_t a[restrict 25])
// frame of 256 bytes at x28: arguments and saved values from 0
m_keccak_f:
	str x30, [sp, #-16]!                         // 22928
	// uint64_t a0 = a[0];
	ldr x0, [x28, #8]                            // 22932 a
	ldr x1, [x0]                                 // 22936 a
	// uint64_t a1 = a[1];   [a=x0]
	ldr x2, [x0, #8]                             // 22940 a+8
	// uint64_t a2 = a[2];   [a=x0]
	ldr x3, [x0, #16]                            // 22944 a+16
	// uint64_t a3 = a[3];   [a=x0]
	ldr x4, [x0, #24]                            // 22948 a+24
	// uint64_t a4 = a[4];   [a=x0]
	ldr x5, [x0, #32]                            // 22952 a+32
	// uint64_t a5 = a[5];   [a=x0]
	ldr x6, [x0, #40]                            // 22956 a+40
	// uint64_t a6 = a[6];   [a=x0]
	ldr x7, [x0, #48]                            // 22960 a+48
	// uint64_t a7 = a[7];   [a=x0]
	ldr x8, [x0, #56]                            // 22964 a+56
	// uint64_t a8 = a[8];   [a=x0]
	ldr x9, [x0, #64]                            // 22968 a+64
	// uint64_t a9 = a[9];   [a=x0]
	ldr x10, [x0, #72]                           // 22972 a+72
	// uint64_t a10 = a[10];   [a=x0]
	ldr x11, [x0, #80]                           // 22976 a+80
	// uint64_t a11 = a[11];   [a=x0]
	ldr x12, [x0, #88]                           // 22980 a+88
	// uint64_t a12 = a[12];   [a=x0]
	ldr x13, [x0, #96]                           // 22984 a+96
	// uint64_t a13 = a[13];   [a=x0]
	ldr x14, [x0, #104]                          // 22988 a+104
	// uint64_t a14 = a[14];   [a=x0]
	ldr x15, [x0, #112]                          // 22992 a+112
	// uint64_t a15 = a[15];   [a=x0]
	ldr x16, [x0, #120]                          // 22996 a+120
	// uint64_t a16 = a[16];   [a=x0]
	ldr x17, [x0, #128]                          // 23000 a+128
	// uint64_t a17 = a[17];   [a=x0]
	ldr x19, [x0, #136]                          // 23004 a+136
	// uint64_t a18 = a[18];   [a=x0]
	ldr x20, [x0, #144]                          // 23008 a+144
	// uint64_t a19 = a[19];   [a=x0]
	ldr x21, [x0, #152]                          // 23012 a+152
	// uint64_t a20 = a[20];   [a=x0]
	ldr x22, [x0, #160]                          // 23016 a+160
	// uint64_t a21 = a[21];   [a=x0]
	ldr x23, [x0, #168]                          // 23020 a+168
	// uint64_t a22 = a[22];   [a=x0]
	ldr x24, [x0, #176]                          // 23024 a+176
	// uint64_t a23 = a[23];   [a=x0]
	ldr x25, [x0, #184]                          // 23028 a+184
	// uint64_t a24 = a[24];   [a=x0]
	ldr x26, [x0, #192]                          // 23032 a+192
	// for (uint64_t r = 0; r < 12; r++) {
	str x1, [x28]                                // 23036 a0
	str x3, [x28, #16]                           // 23040 a2
	str x4, [x28, #24]                           // 23044 a3
	str x5, [x28, #32]                           // 23048 a4
	str x6, [x28, #40]                           // 23052 a5
	str x7, [x28, #48]                           // 23056 a6
	str x8, [x28, #56]                           // 23060 a7
	str x9, [x28, #64]                           // 23064 a8
	str x10, [x28, #72]                          // 23068 a9
	str x11, [x28, #80]                          // 23072 a10
	str x12, [x28, #88]                          // 23076 a11
	str x13, [x28, #96]                          // 23080 a12
	str x14, [x28, #104]                         // 23084 a13
	str x16, [x28, #112]                         // 23088 a15
	str x17, [x28, #120]                         // 23092 a16
	str x19, [x28, #128]                         // 23096 a17
	str x20, [x28, #136]                         // 23100 a18
	str x21, [x28, #144]                         // 23104 a19
	str x22, [x28, #152]                         // 23108 a20
	str x23, [x28, #160]                         // 23112 a21
	str x24, [x28, #168]                         // 23116 a22
	str x25, [x28, #176]                         // 23120 a23
	str x26, [x28, #184]                         // 23124 a24
	mov x27, #0                                  // 23128
.L23132:
	//   uint64_t c0 = a0 ^ a5 ^ a10 ^ a15 ^ a20;
	ldr x0, [x28]                                // 23132 a0
	ldr x1, [x28, #40]                           // 23136 a5
	eor x3, x0, x1                               // 23140
	ldr x4, [x28, #80]                           // 23144 a10
	eor x3, x3, x4                               // 23148
	ldr x5, [x28, #112]                          // 23152 a15
	eor x3, x3, x5                               // 23156
	ldr x6, [x28, #152]                          // 23160 a20
	eor x3, x3, x6                               // 23164
	//   uint64_t c1 = a1 ^ a6 ^ a11 ^ a16 ^ a21;   [a1=x2]
	ldr x7, [x28, #48]                           // 23168 a6
	eor x8, x2, x7                               // 23172
	ldr x9, [x28, #88]                           // 23176 a11
	eor x8, x8, x9                               // 23180
	ldr x10, [x28, #120]                         // 23184 a16
	eor x8, x8, x10                              // 23188
	ldr x11, [x28, #160]                         // 23192 a21
	eor x8, x8, x11                              // 23196
	//   uint64_t c2 = a2 ^ a7 ^ a12 ^ a17 ^ a22;
	ldr x12, [x28, #16]                          // 23200 a2
	ldr x13, [x28, #56]                          // 23204 a7
	eor x14, x12, x13                            // 23208
	ldr x16, [x28, #96]                          // 23212 a12
	eor x14, x14, x16                            // 23216
	ldr x17, [x28, #128]                         // 23220 a17
	eor x14, x14, x17                            // 23224
	ldr x19, [x28, #168]                         // 23228 a22
	eor x14, x14, x19                            // 23232
	//   uint64_t c3 = a3 ^ a8 ^ a13 ^ a18 ^ a23;
	ldr x20, [x28, #24]                          // 23236 a3
	ldr x21, [x28, #64]                          // 23240 a8
	eor x22, x20, x21                            // 23244
	ldr x23, [x28, #104]                         // 23248 a13
	eor x22, x22, x23                            // 23252
	ldr x24, [x28, #136]                         // 23256 a18
	eor x22, x22, x24                            // 23260
	ldr x25, [x28, #176]                         // 23264 a23
	eor x22, x22, x25                            // 23268
	//   uint64_t c4 = a4 ^ a9 ^ a14 ^ a19 ^ a24;   [a14=x15]
	ldr x26, [x28, #32]                          // 23272 a4
	ldr x11, [x28, #72]                          // 23276 a9
	eor x5, x26, x11                             // 23280
	eor x5, x5, x15                              // 23284
	ldr x21, [x28, #144]                         // 23288 a19
	eor x5, x5, x21                              // 23292
	ldr x12, [x28, #184]                         // 23296 a24
	eor x5, x5, x12                              // 23300
	//   uint64_t d0 = c4 ^ rotl64(c1, 1);   [c1=x8 c4=x5]
	str x15, [x28, #192]                         // 23304 a14
	ror x15, x8, #63                             // 23308
	eor x15, x5, x15                             // 23312
	//   uint64_t d1 = c0 ^ rotl64(c2, 1);   [c2=x14 c0=x3]
	ror x25, x14, #63                            // 23316
	eor x25, x3, x25                             // 23320
	//   uint64_t d2 = c1 ^ rotl64(c3, 1);   [c3=x22 c1=x8]
	ror x17, x22, #63                            // 23324
	eor x8, x8, x17                              // 23328
	//   uint64_t d3 = c2 ^ rotl64(c4, 1);   [c4=x5 c2=x14]
	ror x5, x5, #63                              // 23332
	eor x5, x14, x5                              // 23336
	//   uint64_t d4 = c3 ^ rotl64(c0, 1);   [c0=x3 c3=x22]
	ror x3, x3, #63                              // 23340
	eor x3, x22, x3                              // 23344
	//   uint64_t b0 = rotl64(a0 ^ d0, 0);   [a0=x0 d0=x15]
	eor x0, x0, x15                              // 23348
	//   uint64_t b1 = rotl64(a6 ^ d1, 44);   [a6=x7 d1=x25]
	eor x7, x7, x25                              // 23352
	ror x7, x7, #20                              // 23356
	//   uint64_t b2 = rotl64(a12 ^ d2, 43);   [a12=x16 d2=x8]
	eor x14, x16, x8                             // 23360
	ror x14, x14, #21                            // 23364
	//   uint64_t b3 = rotl64(a18 ^ d3, 21);   [a18=x24 d3=x5]
	eor x16, x24, x5                             // 23368
	ror x16, x16, #43                            // 23372
	//   uint64_t b4 = rotl64(a24 ^ d4, 14);   [a24=x12 d4=x3]
	eor x12, x12, x3                             // 23376
	ror x12, x12, #50                            // 23380
	//   uint64_t e0 = b0 ^ (~b1 & b2) ^ p_keccak_rc[2 * r];   [b1=x7 b2=x14 b0=x0 r=x27]
	mvn x17, x7                                  // 23384
	and x17, x17, x14                            // 23388
	eor x17, x0, x17                             // 23392
	mov x22, #2                                  // 23396
	mul x24, x22, x27                            // 23400
	adr x22, m_keccak_rc                         // 23404
	ldr x24, [x22, x24, lsl #3]                  // 23408 keccak_rc
	eor x17, x17, x24                            // 23412
	//   uint64_t e1 = b1 ^ (~b2 & b3);   [b2=x14 b3=x16 b1=x7]
	mvn x24, x14                                 // 23416
	and x24, x24, x16                            // 23420
	eor x24, x7, x24                             // 23424
	//   uint64_t e2 = b2 ^ (~b3 & b4);   [b3=x16 b4=x12 b2=x14]
	mvn x22, x16                                 // 23428
	and x22, x22, x12                            // 23432
	eor x14, x14, x22                            // 23436
	//   uint64_t e3 = b3 ^ (~b4 & b0);   [b4=x12 b0=x0 b3=x16]
	mvn x22, x12                                 // 23440
	and x22, x22, x0                             // 23444
	eor x16, x16, x22                            // 23448
	//   uint64_t e4 = b4 ^ (~b0 & b1);   [b0=x0 b1=x7 b4=x12]
	mvn x0, x0                                   // 23452
	and x0, x0, x7                               // 23456
	eor x0, x12, x0                              // 23460
	//   uint64_t b5 = rotl64(a3 ^ d3, 28);   [a3=x20 d3=x5]
	eor x7, x20, x5                              // 23464
	ror x7, x7, #36                              // 23468
	//   uint64_t b6 = rotl64(a9 ^ d4, 20);   [a9=x11 d4=x3]
	eor x11, x11, x3                             // 23472
	ror x11, x11, #44                            // 23476
	//   uint64_t b7 = rotl64(a10 ^ d0, 3);   [a10=x4 d0=x15]
	eor x4, x4, x15                              // 23480
	ror x4, x4, #61                              // 23484
	//   uint64_t b8 = rotl64(a16 ^ d1, 45);   [a16=x10 d1=x25]
	eor x10, x10, x25                            // 23488
	ror x10, x10, #19                            // 23492
	//   uint64_t b9 = rotl64(a22 ^ d2, 61);   [a22=x19 d2=x8]
	eor x12, x19, x8                             // 23496
	ror x12, x12, #3                             // 23500
	//   uint64_t e5 = b5 ^ (~b6 & b7);   [b6=x11 b7=x4 b5=x7]
	mvn x19, x11                                 // 23504
	and x19, x19, x4                             // 23508
	eor x19, x7, x19                             // 23512
	//   uint64_t e6 = b6 ^ (~b7 & b8);   [b7=x4 b8=x10 b6=x11]
	mvn x20, x4                                  // 23516
	and x20, x20, x10                            // 23520
	eor x20, x11, x20                            // 23524
	//   uint64_t e7 = b7 ^ (~b8 & b9);   [b8=x10 b9=x12 b7=x4]
	mvn x22, x10                                 // 23528
	and x22, x22, x12                            // 23532
	eor x4, x4, x22                              // 23536
	//   uint64_t e8 = b8 ^ (~b9 & b5);   [b9=x12 b5=x7 b8=x10]
	mvn x22, x12                                 // 23540
	and x22, x22, x7                             // 23544
	eor x10, x10, x22                            // 23548
	//   uint64_t e9 = b9 ^ (~b5 & b6);   [b5=x7 b6=x11 b9=x12]
	mvn x7, x7                                   // 23552
	and x7, x7, x11                              // 23556
	eor x7, x12, x7                              // 23560
	//   uint64_t b10 = rotl64(a1 ^ d1, 1);   [a1=x2 d1=x25]
	eor x11, x2, x25                             // 23564
	ror x11, x11, #63                            // 23568
	//   uint64_t b11 = rotl64(a7 ^ d2, 6);   [a7=x13 d2=x8]
	eor x12, x13, x8                             // 23572
	ror x12, x12, #58                            // 23576
	//   uint64_t b12 = rotl64(a13 ^ d3, 25);   [a13=x23 d3=x5]
	eor x13, x23, x5                             // 23580
	ror x13, x13, #39                            // 23584
	//   uint64_t b13 = rotl64(a19 ^ d4, 8);   [a19=x21 d4=x3]
	eor x21, x21, x3                             // 23588
	ror x21, x21, #56                            // 23592
	//   uint64_t b14 = rotl64(a20 ^ d0, 18);   [a20=x6 d0=x15]
	eor x6, x6, x15                              // 23596
	ror x6, x6, #46                              // 23600
	//   uint64_t e10 = b10 ^ (~b11 & b12);   [b11=x12 b12=x13 b10=x11]
	mvn x22, x12                                 // 23604
	and x22, x22, x13                            // 23608
	eor x22, x11, x22                            // 23612
	//   uint64_t e11 = b11 ^ (~b12 & b13);   [b12=x13 b13=x21 b11=x12]
	mvn x23, x13                                 // 23616
	and x23, x23, x21                            // 23620
	eor x23, x12, x23                            // 23624
	//   uint64_t e12 = b12 ^ (~b13 & b14);   [b13=x21 b14=x6 b12=x13]
	mvn x2, x21                                  // 23628
	and x2, x2, x6                               // 23632
	eor x13, x13, x2                             // 23636
	//   uint64_t e13 = b13 ^ (~b14 & b10);   [b14=x6 b10=x11 b13=x21]
	mvn x2, x6                                   // 23640
	and x2, x2, x11                              // 23644
	eor x21, x21, x2                             // 23648
	//   uint64_t e14 = b14 ^ (~b10 & b11);   [b10=x11 b11=x12 b14=x6]
	mvn x11, x11                                 // 23652
	and x11, x11, x12                            // 23656
	eor x6, x6, x11                              // 23660
	//   uint64_t b15 = rotl64(a4 ^ d4, 27);   [a4=x26 d4=x3]
	eor x11, x26, x3                             // 23664
	ror x11, x11, #37                            // 23668
	//   uint64_t b16 = rotl64(a5 ^ d0, 36);   [a5=x1 d0=x15]
	eor x1, x1, x15                              // 23672
	ror x1, x1, #28                              // 23676
	//   uint64_t b17 = rotl64(a11 ^ d1, 10);   [a11=x9 d1=x25]
	eor x9, x9, x25                              // 23680
	ror x9, x9, #54                              // 23684
	//   uint64_t b18 = rotl64(a17 ^ d2, 15);   [d2=x8]
	ldr x12, [x28, #128]                         // 23688 a17
	eor x12, x12, x8                             // 23692
	ror x12, x12, #49                            // 23696
	//   uint64_t b19 = rotl64(a23 ^ d3, 56);   [d3=x5]
	ldr x26, [x28, #176]                         // 23700 a23
	eor x26, x26, x5                             // 23704
	ror x26, x26, #8                             // 23708
	//   uint64_t e15 = b15 ^ (~b16 & b17);   [b16=x1 b17=x9 b15=x11]
	mvn x2, x1                                   // 23712
	and x2, x2, x9                               // 23716
	eor x2, x11, x2                              // 23720
	//   uint64_t e16 = b16 ^ (~b17 & b18);   [b17=x9 b18=x12 b16=x1]
	str x27, [x28, #200]                         // 23724 r
	mvn x27, x9                                  // 23728
	and x27, x27, x12                            // 23732
	eor x27, x1, x27                             // 23736
	//   uint64_t e17 = b17 ^ (~b18 & b19);   [b18=x12 b19=x26 b17=x9]
	str x6, [x28, #208]                          // 23740 e14
	mvn x6, x12                                  // 23744
	and x6, x6, x26                              // 23748
	eor x6, x9, x6                               // 23752
	//   uint64_t e18 = b18 ^ (~b19 & b15);   [b19=x26 b15=x11 b18=x12]
	mvn x9, x26                                  // 23756
	and x9, x9, x11                              // 23760
	eor x9, x12, x9                              // 23764
	//   uint64_t e19 = b19 ^ (~b15 & b16);   [b15=x11 b16=x1 b19=x26]
	mvn x11, x11                                 // 23768
	and x1, x11, x1                              // 23772
	eor x1, x26, x1                              // 23776
	//   uint64_t b20 = rotl64(a2 ^ d2, 62);   [d2=x8]
	ldr x11, [x28, #16]                          // 23780 a2
	eor x8, x11, x8                              // 23784
	ror x8, x8, #2                               // 23788
	//   uint64_t b21 = rotl64(a8 ^ d3, 55);   [d3=x5]
	ldr x11, [x28, #64]                          // 23792 a8
	eor x5, x11, x5                              // 23796
	ror x5, x5, #9                               // 23800
	//   uint64_t b22 = rotl64(a14 ^ d4, 39);   [d4=x3]
	ldr x11, [x28, #192]                         // 23804 a14
	eor x3, x11, x3                              // 23808
	ror x3, x3, #25                              // 23812
	//   uint64_t b23 = rotl64(a15 ^ d0, 41);   [d0=x15]
	ldr x11, [x28, #112]                         // 23816 a15
	eor x11, x11, x15                            // 23820
	ror x11, x11, #23                            // 23824
	//   uint64_t b24 = rotl64(a21 ^ d1, 2);   [d1=x25]
	ldr x12, [x28, #160]                         // 23828 a21
	eor x12, x12, x25                            // 23832
	ror x12, x12, #62                            // 23836
	//   uint64_t e20 = b20 ^ (~b21 & b22);   [b21=x5 b22=x3 b20=x8]
	mvn x25, x5                                  // 23840
	and x25, x25, x3                             // 23844
	eor x25, x8, x25                             // 23848
	//   uint64_t e21 = b21 ^ (~b22 & b23);   [b22=x3 b23=x11 b21=x5]
	mvn x26, x3                                  // 23852
	and x26, x26, x11                            // 23856
	eor x26, x5, x26                             // 23860
	//   uint64_t e22 = b22 ^ (~b23 & b24);   [b23=x11 b24=x12 b22=x3]
	mvn x15, x11                                 // 23864
	and x15, x15, x12                            // 23868
	eor x3, x3, x15                              // 23872
	//   uint64_t e23 = b23 ^ (~b24 & b20);   [b24=x12 b20=x8 b23=x11]
	mvn x15, x12                                 // 23876
	and x15, x15, x8                             // 23880
	eor x11, x11, x15                            // 23884
	//   uint64_t e24 = b24 ^ (~b20 & b21);   [b20=x8 b21=x5 b24=x12]
	mvn x8, x8                                   // 23888
	and x5, x8, x5                               // 23892
	eor x5, x12, x5                              // 23896
	//   uint64_t cx0 = e0 ^ e5 ^ e10 ^ e15 ^ e20;   [e0=x17 e5=x19 e10=x22 e15=x2 e20=x25]
	eor x8, x17, x19                             // 23900
	eor x8, x8, x22                              // 23904
	eor x8, x8, x2                               // 23908
	eor x8, x8, x25                              // 23912
	//   uint64_t cx1 = e1 ^ e6 ^ e11 ^ e16 ^ e21;   [e1=x24 e6=x20 e11=x23 e16=x27 e21=x26]
	eor x12, x24, x20                            // 23916
	eor x12, x12, x23                            // 23920
	eor x12, x12, x27                            // 23924
	eor x12, x12, x26                            // 23928
	//   uint64_t cx2 = e2 ^ e7 ^ e12 ^ e17 ^ e22;   [e2=x14 e7=x4 e12=x13 e17=x6 e22=x3]
	eor x15, x14, x4                             // 23932
	eor x15, x15, x13                            // 23936
	eor x15, x15, x6                             // 23940
	eor x15, x15, x3                             // 23944
	//   uint64_t cx3 = e3 ^ e8 ^ e13 ^ e18 ^ e23;   [e3=x16 e8=x10 e13=x21 e18=x9 e23=x11]
	str x26, [x28, #192]                         // 23948 e21
	eor x26, x16, x10                            // 23952
	eor x26, x26, x21                            // 23956
	eor x26, x26, x9                             // 23960
	eor x26, x26, x11                            // 23964
	//   uint64_t cx4 = e4 ^ e9 ^ e14 ^ e19 ^ e24;   [e4=x0 e9=x7 e19=x1 e24=x5]
	str x2, [x28, #216]                          // 23968 e15
	eor x2, x0, x7                               // 23972
	str x10, [x28, #224]                         // 23976 e8
	ldr x10, [x28, #208]                         // 23980 e14
	eor x2, x2, x10                              // 23984
	eor x2, x2, x1                               // 23988
	eor x2, x2, x5                               // 23992
	//   uint64_t dx0 = cx4 ^ rotl64(cx1, 1);   [cx1=x12 cx4=x2]
	ror x10, x12, #63                            // 23996
	eor x10, x2, x10                             // 24000
	//   uint64_t dx1 = cx0 ^ rotl64(cx2, 1);   [cx2=x15 cx0=x8]
	str x14, [x28, #232]                         // 24004 e2
	ror x14, x15, #63                            // 24008
	eor x14, x8, x14                             // 24012
	//   uint64_t dx2 = cx1 ^ rotl64(cx3, 1);   [cx3=x26 cx1=x12]
	str x11, [x28, #240]                         // 24016 e23
	ror x11, x26, #63                            // 24020
	eor x11, x12, x11                            // 24024
	//   uint64_t dx3 = cx2 ^ rotl64(cx4, 1);   [cx4=x2 cx2=x15]
	ror x12, x2, #63                             // 24028
	eor x12, x15, x12                            // 24032
	//   uint64_t dx4 = cx3 ^ rotl64(cx0, 1);   [cx0=x8 cx3=x26]
	ror x8, x8, #63                              // 24036
	eor x8, x26, x8                              // 24040
	//   uint64_t bx0 = rotl64(e0 ^ dx0, 0);   [e0=x17 dx0=x10]
	eor x17, x17, x10                            // 24044
	//   uint64_t bx1 = rotl64(e6 ^ dx1, 44);   [e6=x20 dx1=x14]
	eor x20, x20, x14                            // 24048
	ror x20, x20, #20                            // 24052
	//   uint64_t bx2 = rotl64(e12 ^ dx2, 43);   [e12=x13 dx2=x11]
	eor x13, x13, x11                            // 24056
	ror x13, x13, #21                            // 24060
	//   uint64_t bx3 = rotl64(e18 ^ dx3, 21);   [e18=x9 dx3=x12]
	eor x9, x9, x12                              // 24064
	ror x9, x9, #43                              // 24068
	//   uint64_t bx4 = rotl64(e24 ^ dx4, 14);   [e24=x5 dx4=x8]
	eor x5, x5, x8                               // 24072
	ror x5, x5, #50                              // 24076
	//   a0 = bx0 ^ (~bx1 & bx2) ^ p_keccak_rc[2 * r + 1];   [bx1=x20 bx2=x13 bx0=x17]
	mvn x26, x20                                 // 24080
	and x26, x26, x13                            // 24084
	eor x26, x17, x26                            // 24088
	mov x2, #2                                   // 24092
	ldr x15, [x28, #200]                         // 24096 r
	mul x2, x2, x15                              // 24100
	adr x15, m_keccak_rc+8                       // 24104
	ldr x2, [x15, x2, lsl #3]                    // 24108 keccak_rc+8
	eor x26, x26, x2                             // 24112
	//   a1 = bx1 ^ (~bx2 & bx3);   [bx2=x13 bx3=x9 bx1=x20]
	mvn x2, x13                                  // 24116
	and x2, x2, x9                               // 24120
	eor x2, x20, x2                              // 24124
	//   a2 = bx2 ^ (~bx3 & bx4);   [bx3=x9 bx4=x5 bx2=x13]
	mvn x15, x9                                  // 24128
	and x15, x15, x5                             // 24132
	eor x13, x13, x15                            // 24136
	//   a3 = bx3 ^ (~bx4 & bx0);   [bx4=x5 bx0=x17 bx3=x9]
	mvn x15, x5                                  // 24140
	and x15, x15, x17                            // 24144
	eor x9, x9, x15                              // 24148
	//   a4 = bx4 ^ (~bx0 & bx1);   [bx0=x17 bx1=x20 bx4=x5]
	mvn x17, x17                                 // 24152
	and x17, x17, x20                            // 24156
	eor x5, x5, x17                              // 24160
	//   uint64_t bx5 = rotl64(e3 ^ dx3, 28);   [e3=x16 dx3=x12]
	eor x16, x16, x12                            // 24164
	ror x16, x16, #36                            // 24168
	//   uint64_t bx6 = rotl64(e9 ^ dx4, 20);   [e9=x7 dx4=x8]
	eor x7, x7, x8                               // 24172
	ror x7, x7, #44                              // 24176
	//   uint64_t bx7 = rotl64(e10 ^ dx0, 3);   [e10=x22 dx0=x10]
	eor x17, x22, x10                            // 24180
	ror x17, x17, #61                            // 24184
	//   uint64_t bx8 = rotl64(e16 ^ dx1, 45);   [e16=x27 dx1=x14]
	eor x20, x27, x14                            // 24188
	ror x20, x20, #19                            // 24192
	//   uint64_t bx9 = rotl64(e22 ^ dx2, 61);   [e22=x3 dx2=x11]
	eor x3, x3, x11                              // 24196
	ror x3, x3, #3                               // 24200
	//   a5 = bx5 ^ (~bx6 & bx7);   [bx6=x7 bx7=x17 bx5=x16]
	mvn x22, x7                                  // 24204
	and x22, x22, x17                            // 24208
	eor x22, x16, x22                            // 24212
	//   a6 = bx6 ^ (~bx7 & bx8);   [bx7=x17 bx8=x20 bx6=x7]
	mvn x15, x17                                 // 24216
	and x15, x15, x20                            // 24220
	eor x15, x7, x15                             // 24224
	//   a7 = bx7 ^ (~bx8 & bx9);   [bx8=x20 bx9=x3 bx7=x17]
	mvn x27, x20                                 // 24228
	and x27, x27, x3                             // 24232
	eor x17, x17, x27                            // 24236
	//   a8 = bx8 ^ (~bx9 & bx5);   [bx9=x3 bx5=x16 bx8=x20]
	mvn x27, x3                                  // 24240
	and x27, x27, x16                            // 24244
	eor x20, x20, x27                            // 24248
	//   a9 = bx9 ^ (~bx5 & bx6);   [bx5=x16 bx6=x7 bx9=x3]
	mvn x16, x16                                 // 24252
	and x7, x16, x7                              // 24256
	eor x3, x3, x7                               // 24260
	//   uint64_t bx10 = rotl64(e1 ^ dx1, 1);   [e1=x24 dx1=x14]
	eor x7, x24, x14                             // 24264
	ror x7, x7, #63                              // 24268
	//   uint64_t bx11 = rotl64(e7 ^ dx2, 6);   [e7=x4 dx2=x11]
	eor x4, x4, x11                              // 24272
	ror x4, x4, #58                              // 24276
	//   uint64_t bx12 = rotl64(e13 ^ dx3, 25);   [e13=x21 dx3=x12]
	eor x16, x21, x12                            // 24280
	ror x16, x16, #39                            // 24284
	//   uint64_t bx13 = rotl64(e19 ^ dx4, 8);   [e19=x1 dx4=x8]
	eor x1, x1, x8                               // 24288
	ror x1, x1, #56                              // 24292
	//   uint64_t bx14 = rotl64(e20 ^ dx0, 18);   [e20=x25 dx0=x10]
	eor x21, x25, x10                            // 24296
	ror x21, x21, #46                            // 24300
	//   a10 = bx10 ^ (~bx11 & bx12);   [bx11=x4 bx12=x16 bx10=x7]
	mvn x24, x4                                  // 24304
	and x24, x24, x16                            // 24308
	eor x24, x7, x24                             // 24312
	//   a11 = bx11 ^ (~bx12 & bx13);   [bx12=x16 bx13=x1 bx11=x4]
	mvn x25, x16                                 // 24316
	and x25, x25, x1                             // 24320
	eor x25, x4, x25                             // 24324
	//   a12 = bx12 ^ (~bx13 & bx14);   [bx13=x1 bx14=x21 bx12=x16]
	mvn x27, x1                                  // 24328
	and x27, x27, x21                            // 24332
	eor x16, x16, x27                            // 24336
	//   a13 = bx13 ^ (~bx14 & bx10);   [bx14=x21 bx10=x7 bx13=x1]
	mvn x27, x21                                 // 24340
	and x27, x27, x7                             // 24344
	eor x1, x1, x27                              // 24348
	//   a14 = bx14 ^ (~bx10 & bx11);   [bx10=x7 bx11=x4 bx14=x21]
	mvn x7, x7                                   // 24352
	and x4, x7, x4                               // 24356
	eor x4, x21, x4                              // 24360
	//   uint64_t bx15 = rotl64(e4 ^ dx4, 27);   [e4=x0 dx4=x8]
	eor x0, x0, x8                               // 24364
	ror x0, x0, #37                              // 24368
	//   uint64_t bx16 = rotl64(e5 ^ dx0, 36);   [e5=x19 dx0=x10]
	eor x7, x19, x10                             // 24372
	ror x7, x7, #28                              // 24376
	//   uint64_t bx17 = rotl64(e11 ^ dx1, 10);   [e11=x23 dx1=x14]
	eor x19, x23, x14                            // 24380
	ror x19, x19, #54                            // 24384
	//   uint64_t bx18 = rotl64(e17 ^ dx2, 15);   [e17=x6 dx2=x11]
	eor x6, x6, x11                              // 24388
	ror x6, x6, #49                              // 24392
	//   uint64_t bx19 = rotl64(e23 ^ dx3, 56);   [dx3=x12]
	ldr x21, [x28, #240]                         // 24396 e23
	eor x21, x21, x12                            // 24400
	ror x21, x21, #8                             // 24404
	//   a15 = bx15 ^ (~bx16 & bx17);   [bx16=x7 bx17=x19 bx15=x0]
	mvn x23, x7                                  // 24408
	and x23, x23, x19                            // 24412
	eor x23, x0, x23                             // 24416
	//   a16 = bx16 ^ (~bx17 & bx18);   [bx17=x19 bx18=x6 bx16=x7]
	mvn x27, x19                                 // 24420
	and x27, x27, x6                             // 24424
	eor x27, x7, x27                             // 24428
	//   a17 = bx17 ^ (~bx18 & bx19);   [bx18=x6 bx19=x21 bx17=x19]
	str x4, [x28, #240]                          // 24432 a14
	mvn x4, x6                                   // 24436
	and x4, x4, x21                              // 24440
	eor x4, x19, x4                              // 24444
	//   a18 = bx18 ^ (~bx19 & bx15);   [bx19=x21 bx15=x0 bx18=x6]
	mvn x19, x21                                 // 24448
	and x19, x19, x0                             // 24452
	eor x6, x6, x19                              // 24456
	//   a19 = bx19 ^ (~bx15 & bx16);   [bx15=x0 bx16=x7 bx19=x21]
	mvn x0, x0                                   // 24460
	and x0, x0, x7                               // 24464
	eor x0, x21, x0                              // 24468
	//   uint64_t bx20 = rotl64(e2 ^ dx2, 62);   [dx2=x11]
	ldr x7, [x28, #232]                          // 24472 e2
	eor x7, x7, x11                              // 24476
	ror x7, x7, #2                               // 24480
	//   uint64_t bx21 = rotl64(e8 ^ dx3, 55);   [dx3=x12]
	ldr x11, [x28, #224]                         // 24484 e8
	eor x11, x11, x12                            // 24488
	ror x11, x11, #9                             // 24492
	//   uint64_t bx22 = rotl64(e14 ^ dx4, 39);   [dx4=x8]
	ldr x12, [x28, #208]                         // 24496 e14
	eor x8, x12, x8                              // 24500
	ror x8, x8, #25                              // 24504
	//   uint64_t bx23 = rotl64(e15 ^ dx0, 41);   [dx0=x10]
	ldr x12, [x28, #216]                         // 24508 e15
	eor x10, x12, x10                            // 24512
	ror x10, x10, #23                            // 24516
	//   uint64_t bx24 = rotl64(e21 ^ dx1, 2);   [dx1=x14]
	ldr x12, [x28, #192]                         // 24520 e21
	eor x12, x12, x14                            // 24524
	ror x12, x12, #62                            // 24528
	//   a20 = bx20 ^ (~bx21 & bx22);   [bx21=x11 bx22=x8 bx20=x7]
	mvn x14, x11                                 // 24532
	and x14, x14, x8                             // 24536
	eor x14, x7, x14                             // 24540
	//   a21 = bx21 ^ (~bx22 & bx23);   [bx22=x8 bx23=x10 bx21=x11]
	mvn x19, x8                                  // 24544
	and x19, x19, x10                            // 24548
	eor x19, x11, x19                            // 24552
	//   a22 = bx22 ^ (~bx23 & bx24);   [bx23=x10 bx24=x12 bx22=x8]
	mvn x21, x10                                 // 24556
	and x21, x21, x12                            // 24560
	eor x8, x8, x21                              // 24564
	//   a23 = bx23 ^ (~bx24 & bx20);   [bx24=x12 bx20=x7 bx23=x10]
	mvn x21, x12                                 // 24568
	and x21, x21, x7                             // 24572
	eor x10, x10, x21                            // 24576
	//   a24 = bx24 ^ (~bx20 & bx21);   [bx20=x7 bx21=x11 bx24=x12]
	mvn x7, x7                                   // 24580
	and x7, x7, x11                              // 24584
	eor x7, x12, x7                              // 24588
	// }
	ldr x11, [x28, #200]                         // 24592 r
	add x11, x11, #1                             // 24596
	str x26, [x28]                               // 24600 a0
	str x13, [x28, #16]                          // 24604 a2
	str x9, [x28, #24]                           // 24608 a3
	str x5, [x28, #32]                           // 24612 a4
	str x22, [x28, #40]                          // 24616 a5
	str x15, [x28, #48]                          // 24620 a6
	str x17, [x28, #56]                          // 24624 a7
	str x20, [x28, #64]                          // 24628 a8
	str x3, [x28, #72]                           // 24632 a9
	str x24, [x28, #80]                          // 24636 a10
	str x25, [x28, #88]                          // 24640 a11
	str x16, [x28, #96]                          // 24644 a12
	str x1, [x28, #104]                          // 24648 a13
	str x23, [x28, #112]                         // 24652 a15
	str x27, [x28, #120]                         // 24656 a16
	str x4, [x28, #128]                          // 24660 a17
	str x6, [x28, #136]                          // 24664 a18
	str x0, [x28, #144]                          // 24668 a19
	str x14, [x28, #152]                         // 24672 a20
	str x19, [x28, #160]                         // 24676 a21
	str x8, [x28, #168]                          // 24680 a22
	str x10, [x28, #176]                         // 24684 a23
	str x7, [x28, #184]                          // 24688 a24
	ldr x15, [x28, #240]                         // 24692 a14
	mov x27, x11                                 // 24696
	cmp x11, #12                                 // 24700
	b.lo .L23132                                 // 24704
	// a[0] = a0;   [a0=x26]
	ldr x11, [x28, #8]                           // 24708 a
	str x26, [x11]                               // 24712 a
	// a[1] = a1;   [a=x11 a1=x2]
	str x2, [x11, #8]                            // 24716 a+8
	// a[2] = a2;   [a=x11 a2=x13]
	str x13, [x11, #16]                          // 24720 a+16
	// a[3] = a3;   [a=x11 a3=x9]
	str x9, [x11, #24]                           // 24724 a+24
	// a[4] = a4;   [a=x11 a4=x5]
	str x5, [x11, #32]                           // 24728 a+32
	// a[5] = a5;   [a=x11 a5=x22]
	str x22, [x11, #40]                          // 24732 a+40
	// a[6] = a6;   [a=x11]
	ldr x2, [x28, #48]                           // 24736 a6
	str x2, [x11, #48]                           // 24740 a+48
	// a[7] = a7;   [a=x11 a7=x17]
	str x17, [x11, #56]                          // 24744 a+56
	// a[8] = a8;   [a=x11 a8=x20]
	str x20, [x11, #64]                          // 24748 a+64
	// a[9] = a9;   [a=x11 a9=x3]
	str x3, [x11, #72]                           // 24752 a+72
	// a[10] = a10;   [a=x11 a10=x24]
	str x24, [x11, #80]                          // 24756 a+80
	// a[11] = a11;   [a=x11 a11=x25]
	str x25, [x11, #88]                          // 24760 a+88
	// a[12] = a12;   [a=x11 a12=x16]
	str x16, [x11, #96]                          // 24764 a+96
	// a[13] = a13;   [a=x11 a13=x1]
	str x1, [x11, #104]                          // 24768 a+104
	// a[14] = a14;   [a=x11 a14=x15]
	str x15, [x11, #112]                         // 24772 a+112
	// a[15] = a15;   [a=x11 a15=x23]
	str x23, [x11, #120]                         // 24776 a+120
	// a[16] = a16;   [a=x11]
	ldr x1, [x28, #120]                          // 24780 a16
	str x1, [x11, #128]                          // 24784 a+128
	// a[17] = a17;   [a=x11 a17=x4]
	str x4, [x11, #136]                          // 24788 a+136
	// a[18] = a18;   [a=x11 a18=x6]
	str x6, [x11, #144]                          // 24792 a+144
	// a[19] = a19;   [a=x11 a19=x0]
	str x0, [x11, #152]                          // 24796 a+152
	// a[20] = a20;   [a=x11 a20=x14]
	str x14, [x11, #160]                         // 24800 a+160
	// a[21] = a21;   [a=x11 a21=x19]
	str x19, [x11, #168]                         // 24804 a+168
	// a[22] = a22;   [a=x11 a22=x8]
	str x8, [x11, #176]                          // 24808 a+176
	// a[23] = a23;   [a=x11 a23=x10]
	str x10, [x11, #184]                         // 24812 a+184
	// a[24] = a24;   [a=x11 a24=x7]
	str x7, [x11, #192]                          // 24816 a+192
	mov x0, #0                                   // 24820
	ldr x30, [sp], #16                           // 24824
	ret                                          // 24828
	.fill 16, 1, 0

	.globl mldsa_keygen
mldsa_keygen:
	bti c                                        // 24848
	str x28, [sp, #-16]!                         // 24852
	str x19, [sp, #-16]!                         // 24856
	str x20, [sp, #-16]!                         // 24860
	str x21, [sp, #-16]!                         // 24864
	str x22, [sp, #-16]!                         // 24868
	str x23, [sp, #-16]!                         // 24872
	str x24, [sp, #-16]!                         // 24876
	str x25, [sp, #-16]!                         // 24880
	str x26, [sp, #-16]!                         // 24884
	str x27, [sp, #-16]!                         // 24888
	str x30, [sp, #-16]!                         // 24892
	str x1, [sp, #-16]!                          // 24896
	mov x28, x1                                  // 24900
	str x0, [x28]                                // 24904
	str x2, [x28, #8]                            // 24908
	str x3, [x28, #16]                           // 24912
	str x4, [x28, #24]                           // 24916
	str x5, [x28, #32]                           // 24920
	str x6, [x28, #40]                           // 24924
	str x7, [x28, #48]                           // 24928
	ldr x0, [sp, #192]                           // 24932
	str x0, [x28, #56]                           // 24936
	bl m_keygen                                  // 24940
	ldr x6, [sp], #16                            // 24944
	add x7, x6, #26, lsl #12                     // 24948
	add x7, x7, #416                             // 24952
	eor v0.16b, v0.16b, v0.16b                   // 24956
	cmp x6, x7                                   // 24960
	b.hs .L24984                                 // 24964
.L24968:
	str q0, [x6]                                 // 24968
	add x6, x6, #16                              // 24972
	cmp x6, x7                                   // 24976
	b.lo .L24968                                 // 24980
.L24984:
	ldr x30, [sp], #16                           // 24984
	ldr x27, [sp], #16                           // 24988
	ldr x26, [sp], #16                           // 24992
	ldr x25, [sp], #16                           // 24996
	ldr x24, [sp], #16                           // 25000
	ldr x23, [sp], #16                           // 25004
	ldr x22, [sp], #16                           // 25008
	ldr x21, [sp], #16                           // 25012
	ldr x20, [sp], #16                           // 25016
	ldr x19, [sp], #16                           // 25020
	ldr x28, [sp], #16                           // 25024
	mov x0, #0                                   // 25028
	mov x1, #0                                   // 25032
	mov x2, #0                                   // 25036
	mov x3, #0                                   // 25040
	mov x4, #0                                   // 25044
	mov x5, #0                                   // 25048
	mov x6, #0                                   // 25052
	mov x7, #0                                   // 25056
	mov x8, #0                                   // 25060
	mov x9, #0                                   // 25064
	mov x10, #0                                  // 25068
	mov x11, #0                                  // 25072
	mov x12, #0                                  // 25076
	mov x13, #0                                  // 25080
	mov x14, #0                                  // 25084
	mov x15, #0                                  // 25088
	mov x16, #0                                  // 25092
	mov x17, #0                                  // 25096
	eor v0.16b, v0.16b, v0.16b                   // 25100
	eor v1.16b, v1.16b, v1.16b                   // 25104
	eor v2.16b, v2.16b, v2.16b                   // 25108
	eor v3.16b, v3.16b, v3.16b                   // 25112
	eor v4.16b, v4.16b, v4.16b                   // 25116
	eor v5.16b, v5.16b, v5.16b                   // 25120
	eor v6.16b, v6.16b, v6.16b                   // 25124
	eor v7.16b, v7.16b, v7.16b                   // 25128
	eor v16.16b, v16.16b, v16.16b                // 25132
	eor v17.16b, v17.16b, v17.16b                // 25136
	eor v18.16b, v18.16b, v18.16b                // 25140
	eor v19.16b, v19.16b, v19.16b                // 25144
	eor v20.16b, v20.16b, v20.16b                // 25148
	eor v21.16b, v21.16b, v21.16b                // 25152
	eor v22.16b, v22.16b, v22.16b                // 25156
	eor v23.16b, v23.16b, v23.16b                // 25160
	eor v24.16b, v24.16b, v24.16b                // 25164
	eor v25.16b, v25.16b, v25.16b                // 25168
	eor v26.16b, v26.16b, v26.16b                // 25172
	eor v27.16b, v27.16b, v27.16b                // 25176
	eor v28.16b, v28.16b, v28.16b                // 25180
	eor v29.16b, v29.16b, v29.16b                // 25184
	eor v30.16b, v30.16b, v30.16b                // 25188
	eor v31.16b, v31.16b, v31.16b                // 25192
	mov w7, #1060                                // 25196
.L25200:
	str q0, [sp, #-16]!                          // 25200
	sub x7, x7, #1                               // 25204
	cmp x7, #0                                   // 25208
	b.ne .L25200                                 // 25212
	add sp, sp, #4, lsl #12                      // 25216
	add sp, sp, #576                             // 25220
	cmp x0, #0                                   // 25224
	ret                                          // 25228
	.fill 16, 1, 0

	.globl mldsa_sign
mldsa_sign:
	bti c                                        // 25248
	str x28, [sp, #-16]!                         // 25252
	str x19, [sp, #-16]!                         // 25256
	str x20, [sp, #-16]!                         // 25260
	str x21, [sp, #-16]!                         // 25264
	str x22, [sp, #-16]!                         // 25268
	str x23, [sp, #-16]!                         // 25272
	str x24, [sp, #-16]!                         // 25276
	str x25, [sp, #-16]!                         // 25280
	str x26, [sp, #-16]!                         // 25284
	str x27, [sp, #-16]!                         // 25288
	str x30, [sp, #-16]!                         // 25292
	str x1, [sp, #-16]!                          // 25296
	mov x28, x1                                  // 25300
	str x0, [x28]                                // 25304
	str x2, [x28, #8]                            // 25308
	str x3, [x28, #16]                           // 25312
	str x4, [x28, #24]                           // 25316
	str x5, [x28, #32]                           // 25320
	str x6, [x28, #40]                           // 25324
	str x7, [x28, #48]                           // 25328
	ldr x0, [sp, #192]                           // 25332
	str x0, [x28, #56]                           // 25336
	bl m_sign                                    // 25340
	ldr x6, [sp], #16                            // 25344
	add x7, x6, #29, lsl #12                     // 25348
	add x7, x7, #3440                            // 25352
	eor v0.16b, v0.16b, v0.16b                   // 25356
	cmp x6, x7                                   // 25360
	b.hs .L25384                                 // 25364
.L25368:
	str q0, [x6]                                 // 25368
	add x6, x6, #16                              // 25372
	cmp x6, x7                                   // 25376
	b.lo .L25368                                 // 25380
.L25384:
	ldr x30, [sp], #16                           // 25384
	ldr x27, [sp], #16                           // 25388
	ldr x26, [sp], #16                           // 25392
	ldr x25, [sp], #16                           // 25396
	ldr x24, [sp], #16                           // 25400
	ldr x23, [sp], #16                           // 25404
	ldr x22, [sp], #16                           // 25408
	ldr x21, [sp], #16                           // 25412
	ldr x20, [sp], #16                           // 25416
	ldr x19, [sp], #16                           // 25420
	ldr x28, [sp], #16                           // 25424
	mov x0, #0                                   // 25428
	mov x1, #0                                   // 25432
	mov x2, #0                                   // 25436
	mov x3, #0                                   // 25440
	mov x4, #0                                   // 25444
	mov x5, #0                                   // 25448
	mov x6, #0                                   // 25452
	mov x7, #0                                   // 25456
	mov x8, #0                                   // 25460
	mov x9, #0                                   // 25464
	mov x10, #0                                  // 25468
	mov x11, #0                                  // 25472
	mov x12, #0                                  // 25476
	mov x13, #0                                  // 25480
	mov x14, #0                                  // 25484
	mov x15, #0                                  // 25488
	mov x16, #0                                  // 25492
	mov x17, #0                                  // 25496
	eor v0.16b, v0.16b, v0.16b                   // 25500
	eor v1.16b, v1.16b, v1.16b                   // 25504
	eor v2.16b, v2.16b, v2.16b                   // 25508
	eor v3.16b, v3.16b, v3.16b                   // 25512
	eor v4.16b, v4.16b, v4.16b                   // 25516
	eor v5.16b, v5.16b, v5.16b                   // 25520
	eor v6.16b, v6.16b, v6.16b                   // 25524
	eor v7.16b, v7.16b, v7.16b                   // 25528
	eor v16.16b, v16.16b, v16.16b                // 25532
	eor v17.16b, v17.16b, v17.16b                // 25536
	eor v18.16b, v18.16b, v18.16b                // 25540
	eor v19.16b, v19.16b, v19.16b                // 25544
	eor v20.16b, v20.16b, v20.16b                // 25548
	eor v21.16b, v21.16b, v21.16b                // 25552
	eor v22.16b, v22.16b, v22.16b                // 25556
	eor v23.16b, v23.16b, v23.16b                // 25560
	eor v24.16b, v24.16b, v24.16b                // 25564
	eor v25.16b, v25.16b, v25.16b                // 25568
	eor v26.16b, v26.16b, v26.16b                // 25572
	eor v27.16b, v27.16b, v27.16b                // 25576
	eor v28.16b, v28.16b, v28.16b                // 25580
	eor v29.16b, v29.16b, v29.16b                // 25584
	eor v30.16b, v30.16b, v30.16b                // 25588
	eor v31.16b, v31.16b, v31.16b                // 25592
	mov w7, #1060                                // 25596
.L25600:
	str q0, [sp, #-16]!                          // 25600
	sub x7, x7, #1                               // 25604
	cmp x7, #0                                   // 25608
	b.ne .L25600                                 // 25612
	add sp, sp, #4, lsl #12                      // 25616
	add sp, sp, #576                             // 25620
	cmp x0, #0                                   // 25624
	ret                                          // 25628
	.fill 16, 1, 0

	.globl mldsa_sign_mu
mldsa_sign_mu:
	bti c                                        // 25648
	str x28, [sp, #-16]!                         // 25652
	str x19, [sp, #-16]!                         // 25656
	str x20, [sp, #-16]!                         // 25660
	str x21, [sp, #-16]!                         // 25664
	str x22, [sp, #-16]!                         // 25668
	str x23, [sp, #-16]!                         // 25672
	str x24, [sp, #-16]!                         // 25676
	str x25, [sp, #-16]!                         // 25680
	str x26, [sp, #-16]!                         // 25684
	str x27, [sp, #-16]!                         // 25688
	str x30, [sp, #-16]!                         // 25692
	str x1, [sp, #-16]!                          // 25696
	mov x28, x1                                  // 25700
	str x0, [x28]                                // 25704
	str x2, [x28, #8]                            // 25708
	str x3, [x28, #16]                           // 25712
	str x4, [x28, #24]                           // 25716
	str x5, [x28, #32]                           // 25720
	str x6, [x28, #40]                           // 25724
	str x7, [x28, #48]                           // 25728
	ldr x0, [sp, #192]                           // 25732
	str x0, [x28, #56]                           // 25736
	bl m_sign_mu                                 // 25740
	ldr x6, [sp], #16                            // 25744
	add x7, x6, #29, lsl #12                     // 25748
	add x7, x7, #3440                            // 25752
	eor v0.16b, v0.16b, v0.16b                   // 25756
	cmp x6, x7                                   // 25760
	b.hs .L25784                                 // 25764
.L25768:
	str q0, [x6]                                 // 25768
	add x6, x6, #16                              // 25772
	cmp x6, x7                                   // 25776
	b.lo .L25768                                 // 25780
.L25784:
	ldr x30, [sp], #16                           // 25784
	ldr x27, [sp], #16                           // 25788
	ldr x26, [sp], #16                           // 25792
	ldr x25, [sp], #16                           // 25796
	ldr x24, [sp], #16                           // 25800
	ldr x23, [sp], #16                           // 25804
	ldr x22, [sp], #16                           // 25808
	ldr x21, [sp], #16                           // 25812
	ldr x20, [sp], #16                           // 25816
	ldr x19, [sp], #16                           // 25820
	ldr x28, [sp], #16                           // 25824
	mov x0, #0                                   // 25828
	mov x1, #0                                   // 25832
	mov x2, #0                                   // 25836
	mov x3, #0                                   // 25840
	mov x4, #0                                   // 25844
	mov x5, #0                                   // 25848
	mov x6, #0                                   // 25852
	mov x7, #0                                   // 25856
	mov x8, #0                                   // 25860
	mov x9, #0                                   // 25864
	mov x10, #0                                  // 25868
	mov x11, #0                                  // 25872
	mov x12, #0                                  // 25876
	mov x13, #0                                  // 25880
	mov x14, #0                                  // 25884
	mov x15, #0                                  // 25888
	mov x16, #0                                  // 25892
	mov x17, #0                                  // 25896
	eor v0.16b, v0.16b, v0.16b                   // 25900
	eor v1.16b, v1.16b, v1.16b                   // 25904
	eor v2.16b, v2.16b, v2.16b                   // 25908
	eor v3.16b, v3.16b, v3.16b                   // 25912
	eor v4.16b, v4.16b, v4.16b                   // 25916
	eor v5.16b, v5.16b, v5.16b                   // 25920
	eor v6.16b, v6.16b, v6.16b                   // 25924
	eor v7.16b, v7.16b, v7.16b                   // 25928
	eor v16.16b, v16.16b, v16.16b                // 25932
	eor v17.16b, v17.16b, v17.16b                // 25936
	eor v18.16b, v18.16b, v18.16b                // 25940
	eor v19.16b, v19.16b, v19.16b                // 25944
	eor v20.16b, v20.16b, v20.16b                // 25948
	eor v21.16b, v21.16b, v21.16b                // 25952
	eor v22.16b, v22.16b, v22.16b                // 25956
	eor v23.16b, v23.16b, v23.16b                // 25960
	eor v24.16b, v24.16b, v24.16b                // 25964
	eor v25.16b, v25.16b, v25.16b                // 25968
	eor v26.16b, v26.16b, v26.16b                // 25972
	eor v27.16b, v27.16b, v27.16b                // 25976
	eor v28.16b, v28.16b, v28.16b                // 25980
	eor v29.16b, v29.16b, v29.16b                // 25984
	eor v30.16b, v30.16b, v30.16b                // 25988
	eor v31.16b, v31.16b, v31.16b                // 25992
	mov w7, #1060                                // 25996
.L26000:
	str q0, [sp, #-16]!                          // 26000
	sub x7, x7, #1                               // 26004
	cmp x7, #0                                   // 26008
	b.ne .L26000                                 // 26012
	add sp, sp, #4, lsl #12                      // 26016
	add sp, sp, #576                             // 26020
	cmp x0, #0                                   // 26024
	ret                                          // 26028
	.fill 16, 1, 0

	.globl mldsa_quick
mldsa_quick:
	bti c                                        // 26048
	str x28, [sp, #-16]!                         // 26052
	str x19, [sp, #-16]!                         // 26056
	str x20, [sp, #-16]!                         // 26060
	str x21, [sp, #-16]!                         // 26064
	str x22, [sp, #-16]!                         // 26068
	str x23, [sp, #-16]!                         // 26072
	str x24, [sp, #-16]!                         // 26076
	str x25, [sp, #-16]!                         // 26080
	str x26, [sp, #-16]!                         // 26084
	str x27, [sp, #-16]!                         // 26088
	str x30, [sp, #-16]!                         // 26092
	str x1, [sp, #-16]!                          // 26096
	mov x28, x1                                  // 26100
	str x0, [x28]                                // 26104
	str x2, [x28, #8]                            // 26108
	str x3, [x28, #16]                           // 26112
	str x4, [x28, #24]                           // 26116
	str x5, [x28, #32]                           // 26120
	str x6, [x28, #40]                           // 26124
	str x7, [x28, #48]                           // 26128
	ldr x0, [sp, #192]                           // 26132
	str x0, [x28, #56]                           // 26136
	bl m_quick                                   // 26140
	ldr x6, [sp], #16                            // 26144
	add x7, x6, #29, lsl #12                     // 26148
	add x7, x7, #3440                            // 26152
	eor v0.16b, v0.16b, v0.16b                   // 26156
	cmp x6, x7                                   // 26160
	b.hs .L26184                                 // 26164
.L26168:
	str q0, [x6]                                 // 26168
	add x6, x6, #16                              // 26172
	cmp x6, x7                                   // 26176
	b.lo .L26168                                 // 26180
.L26184:
	ldr x30, [sp], #16                           // 26184
	ldr x27, [sp], #16                           // 26188
	ldr x26, [sp], #16                           // 26192
	ldr x25, [sp], #16                           // 26196
	ldr x24, [sp], #16                           // 26200
	ldr x23, [sp], #16                           // 26204
	ldr x22, [sp], #16                           // 26208
	ldr x21, [sp], #16                           // 26212
	ldr x20, [sp], #16                           // 26216
	ldr x19, [sp], #16                           // 26220
	ldr x28, [sp], #16                           // 26224
	mov x0, #0                                   // 26228
	mov x1, #0                                   // 26232
	mov x2, #0                                   // 26236
	mov x3, #0                                   // 26240
	mov x4, #0                                   // 26244
	mov x5, #0                                   // 26248
	mov x6, #0                                   // 26252
	mov x7, #0                                   // 26256
	mov x8, #0                                   // 26260
	mov x9, #0                                   // 26264
	mov x10, #0                                  // 26268
	mov x11, #0                                  // 26272
	mov x12, #0                                  // 26276
	mov x13, #0                                  // 26280
	mov x14, #0                                  // 26284
	mov x15, #0                                  // 26288
	mov x16, #0                                  // 26292
	mov x17, #0                                  // 26296
	eor v0.16b, v0.16b, v0.16b                   // 26300
	eor v1.16b, v1.16b, v1.16b                   // 26304
	eor v2.16b, v2.16b, v2.16b                   // 26308
	eor v3.16b, v3.16b, v3.16b                   // 26312
	eor v4.16b, v4.16b, v4.16b                   // 26316
	eor v5.16b, v5.16b, v5.16b                   // 26320
	eor v6.16b, v6.16b, v6.16b                   // 26324
	eor v7.16b, v7.16b, v7.16b                   // 26328
	eor v16.16b, v16.16b, v16.16b                // 26332
	eor v17.16b, v17.16b, v17.16b                // 26336
	eor v18.16b, v18.16b, v18.16b                // 26340
	eor v19.16b, v19.16b, v19.16b                // 26344
	eor v20.16b, v20.16b, v20.16b                // 26348
	eor v21.16b, v21.16b, v21.16b                // 26352
	eor v22.16b, v22.16b, v22.16b                // 26356
	eor v23.16b, v23.16b, v23.16b                // 26360
	eor v24.16b, v24.16b, v24.16b                // 26364
	eor v25.16b, v25.16b, v25.16b                // 26368
	eor v26.16b, v26.16b, v26.16b                // 26372
	eor v27.16b, v27.16b, v27.16b                // 26376
	eor v28.16b, v28.16b, v28.16b                // 26380
	eor v29.16b, v29.16b, v29.16b                // 26384
	eor v30.16b, v30.16b, v30.16b                // 26388
	eor v31.16b, v31.16b, v31.16b                // 26392
	mov w7, #1060                                // 26396
.L26400:
	str q0, [sp, #-16]!                          // 26400
	sub x7, x7, #1                               // 26404
	cmp x7, #0                                   // 26408
	b.ne .L26400                                 // 26412
	add sp, sp, #4, lsl #12                      // 26416
	add sp, sp, #576                             // 26420
	cmp x0, #0                                   // 26424
	ret                                          // 26428
	.fill 16, 1, 0

	.globl mldsa_quick_mu
mldsa_quick_mu:
	bti c                                        // 26448
	str x28, [sp, #-16]!                         // 26452
	str x19, [sp, #-16]!                         // 26456
	str x20, [sp, #-16]!                         // 26460
	str x21, [sp, #-16]!                         // 26464
	str x22, [sp, #-16]!                         // 26468
	str x23, [sp, #-16]!                         // 26472
	str x24, [sp, #-16]!                         // 26476
	str x25, [sp, #-16]!                         // 26480
	str x26, [sp, #-16]!                         // 26484
	str x27, [sp, #-16]!                         // 26488
	str x30, [sp, #-16]!                         // 26492
	str x1, [sp, #-16]!                          // 26496
	mov x28, x1                                  // 26500
	str x0, [x28]                                // 26504
	str x2, [x28, #8]                            // 26508
	str x3, [x28, #16]                           // 26512
	str x4, [x28, #24]                           // 26516
	str x5, [x28, #32]                           // 26520
	str x6, [x28, #40]                           // 26524
	str x7, [x28, #48]                           // 26528
	ldr x0, [sp, #192]                           // 26532
	str x0, [x28, #56]                           // 26536
	bl m_quick_mu                                // 26540
	ldr x6, [sp], #16                            // 26544
	add x7, x6, #29, lsl #12                     // 26548
	add x7, x7, #3440                            // 26552
	eor v0.16b, v0.16b, v0.16b                   // 26556
	cmp x6, x7                                   // 26560
	b.hs .L26584                                 // 26564
.L26568:
	str q0, [x6]                                 // 26568
	add x6, x6, #16                              // 26572
	cmp x6, x7                                   // 26576
	b.lo .L26568                                 // 26580
.L26584:
	ldr x30, [sp], #16                           // 26584
	ldr x27, [sp], #16                           // 26588
	ldr x26, [sp], #16                           // 26592
	ldr x25, [sp], #16                           // 26596
	ldr x24, [sp], #16                           // 26600
	ldr x23, [sp], #16                           // 26604
	ldr x22, [sp], #16                           // 26608
	ldr x21, [sp], #16                           // 26612
	ldr x20, [sp], #16                           // 26616
	ldr x19, [sp], #16                           // 26620
	ldr x28, [sp], #16                           // 26624
	mov x0, #0                                   // 26628
	mov x1, #0                                   // 26632
	mov x2, #0                                   // 26636
	mov x3, #0                                   // 26640
	mov x4, #0                                   // 26644
	mov x5, #0                                   // 26648
	mov x6, #0                                   // 26652
	mov x7, #0                                   // 26656
	mov x8, #0                                   // 26660
	mov x9, #0                                   // 26664
	mov x10, #0                                  // 26668
	mov x11, #0                                  // 26672
	mov x12, #0                                  // 26676
	mov x13, #0                                  // 26680
	mov x14, #0                                  // 26684
	mov x15, #0                                  // 26688
	mov x16, #0                                  // 26692
	mov x17, #0                                  // 26696
	eor v0.16b, v0.16b, v0.16b                   // 26700
	eor v1.16b, v1.16b, v1.16b                   // 26704
	eor v2.16b, v2.16b, v2.16b                   // 26708
	eor v3.16b, v3.16b, v3.16b                   // 26712
	eor v4.16b, v4.16b, v4.16b                   // 26716
	eor v5.16b, v5.16b, v5.16b                   // 26720
	eor v6.16b, v6.16b, v6.16b                   // 26724
	eor v7.16b, v7.16b, v7.16b                   // 26728
	eor v16.16b, v16.16b, v16.16b                // 26732
	eor v17.16b, v17.16b, v17.16b                // 26736
	eor v18.16b, v18.16b, v18.16b                // 26740
	eor v19.16b, v19.16b, v19.16b                // 26744
	eor v20.16b, v20.16b, v20.16b                // 26748
	eor v21.16b, v21.16b, v21.16b                // 26752
	eor v22.16b, v22.16b, v22.16b                // 26756
	eor v23.16b, v23.16b, v23.16b                // 26760
	eor v24.16b, v24.16b, v24.16b                // 26764
	eor v25.16b, v25.16b, v25.16b                // 26768
	eor v26.16b, v26.16b, v26.16b                // 26772
	eor v27.16b, v27.16b, v27.16b                // 26776
	eor v28.16b, v28.16b, v28.16b                // 26780
	eor v29.16b, v29.16b, v29.16b                // 26784
	eor v30.16b, v30.16b, v30.16b                // 26788
	eor v31.16b, v31.16b, v31.16b                // 26792
	mov w7, #1060                                // 26796
.L26800:
	str q0, [sp, #-16]!                          // 26800
	sub x7, x7, #1                               // 26804
	cmp x7, #0                                   // 26808
	b.ne .L26800                                 // 26812
	add sp, sp, #4, lsl #12                      // 26816
	add sp, sp, #576                             // 26820
	cmp x0, #0                                   // 26824
	ret                                          // 26828
	.fill 16, 1, 0

	.globl mldsa_verify
mldsa_verify:
	bti c                                        // 26848
	str x28, [sp, #-16]!                         // 26852
	str x19, [sp, #-16]!                         // 26856
	str x20, [sp, #-16]!                         // 26860
	str x21, [sp, #-16]!                         // 26864
	str x22, [sp, #-16]!                         // 26868
	str x23, [sp, #-16]!                         // 26872
	str x24, [sp, #-16]!                         // 26876
	str x25, [sp, #-16]!                         // 26880
	str x26, [sp, #-16]!                         // 26884
	str x27, [sp, #-16]!                         // 26888
	str x30, [sp, #-16]!                         // 26892
	str x1, [sp, #-16]!                          // 26896
	mov x28, x1                                  // 26900
	str x0, [x28]                                // 26904
	str x2, [x28, #8]                            // 26908
	str x3, [x28, #16]                           // 26912
	str x4, [x28, #24]                           // 26916
	str x5, [x28, #32]                           // 26920
	str x6, [x28, #40]                           // 26924
	str x7, [x28, #48]                           // 26928
	ldr x0, [sp, #192]                           // 26932
	str x0, [x28, #56]                           // 26936
	ldr x0, [sp, #200]                           // 26940
	str x0, [x28, #64]                           // 26944
	bl m_verify                                  // 26948
	ldr x6, [sp], #16                            // 26952
	add x7, x6, #24, lsl #12                     // 26956
	add x7, x7, #2720                            // 26960
	eor v0.16b, v0.16b, v0.16b                   // 26964
	cmp x6, x7                                   // 26968
	b.hs .L26992                                 // 26972
.L26976:
	str q0, [x6]                                 // 26976
	add x6, x6, #16                              // 26980
	cmp x6, x7                                   // 26984
	b.lo .L26976                                 // 26988
.L26992:
	ldr x30, [sp], #16                           // 26992
	ldr x27, [sp], #16                           // 26996
	ldr x26, [sp], #16                           // 27000
	ldr x25, [sp], #16                           // 27004
	ldr x24, [sp], #16                           // 27008
	ldr x23, [sp], #16                           // 27012
	ldr x22, [sp], #16                           // 27016
	ldr x21, [sp], #16                           // 27020
	ldr x20, [sp], #16                           // 27024
	ldr x19, [sp], #16                           // 27028
	ldr x28, [sp], #16                           // 27032
	mov x0, #0                                   // 27036
	mov x1, #0                                   // 27040
	mov x2, #0                                   // 27044
	mov x3, #0                                   // 27048
	mov x4, #0                                   // 27052
	mov x5, #0                                   // 27056
	mov x6, #0                                   // 27060
	mov x7, #0                                   // 27064
	mov x8, #0                                   // 27068
	mov x9, #0                                   // 27072
	mov x10, #0                                  // 27076
	mov x11, #0                                  // 27080
	mov x12, #0                                  // 27084
	mov x13, #0                                  // 27088
	mov x14, #0                                  // 27092
	mov x15, #0                                  // 27096
	mov x16, #0                                  // 27100
	mov x17, #0                                  // 27104
	eor v0.16b, v0.16b, v0.16b                   // 27108
	eor v1.16b, v1.16b, v1.16b                   // 27112
	eor v2.16b, v2.16b, v2.16b                   // 27116
	eor v3.16b, v3.16b, v3.16b                   // 27120
	eor v4.16b, v4.16b, v4.16b                   // 27124
	eor v5.16b, v5.16b, v5.16b                   // 27128
	eor v6.16b, v6.16b, v6.16b                   // 27132
	eor v7.16b, v7.16b, v7.16b                   // 27136
	eor v16.16b, v16.16b, v16.16b                // 27140
	eor v17.16b, v17.16b, v17.16b                // 27144
	eor v18.16b, v18.16b, v18.16b                // 27148
	eor v19.16b, v19.16b, v19.16b                // 27152
	eor v20.16b, v20.16b, v20.16b                // 27156
	eor v21.16b, v21.16b, v21.16b                // 27160
	eor v22.16b, v22.16b, v22.16b                // 27164
	eor v23.16b, v23.16b, v23.16b                // 27168
	eor v24.16b, v24.16b, v24.16b                // 27172
	eor v25.16b, v25.16b, v25.16b                // 27176
	eor v26.16b, v26.16b, v26.16b                // 27180
	eor v27.16b, v27.16b, v27.16b                // 27184
	eor v28.16b, v28.16b, v28.16b                // 27188
	eor v29.16b, v29.16b, v29.16b                // 27192
	eor v30.16b, v30.16b, v30.16b                // 27196
	eor v31.16b, v31.16b, v31.16b                // 27200
	mov w7, #1060                                // 27204
.L27208:
	str q0, [sp, #-16]!                          // 27208
	sub x7, x7, #1                               // 27212
	cmp x7, #0                                   // 27216
	b.ne .L27208                                 // 27220
	add sp, sp, #4, lsl #12                      // 27224
	add sp, sp, #576                             // 27228
	cmp x0, #0                                   // 27232
	ret                                          // 27236
	.fill 8, 1, 0
