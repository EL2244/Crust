// reads.h: reads of files. A read takes the places nf, name, leaf, one node a level, glue
// glue rows: 0 words, name, (f, b), index I (lane 22); 1 gap; 2 AND: age (lv = bit 63), one-hot e, its prefix
static void rcross() {
    for (int h = HB + 1; h < BETA; h++)
        for (int a = 0; a < 64; a++) {
            CI.cls[h][a] = cR;
            for (int j = 0; j < RP_; j++) {
                int fi = (64 * (h - HB - 1) + a) % KS, i = (h - HB - 1) / RB,
                    e = (SIGROWS + 9 * (RP_ * (h - HB - 1) + j)) * 64 + a;
                Cell r = {h, a, PR_ * j + RG_, 0};
                for (int t = 0; t < 8; t++)
                    Q("read key", e + 64 * t).w(r, 2 * t).is().w(YB[i], 2 * t).w(HK_[i][t / 4].c, 16 + 2 * t % 8).def();
                Q("read era, birth", e + 512)
                    .w(r, 20)
                    .is()
                    .k(fi)
                    .a(PB0[i], CP(BO, 64, 12))
                    .a(HBt.c, CP(1024 + 64 * (HBt.u + i), 64, 12))
                    .a(HP.c, CP(1024 * i + 64 * HP.u + fi, __builtin_ctz(KS), 1))
                    .def();
            }
        }
    for (int w = 2; w < TN_ + 2; w++)
        for (int h = HB + 1; h < BETA; h++)
            for (int i = RG_; i < RP_ * PR_; i += PR_)
                for (int a = 0; a < 64; a++)
                    CI.P.push_back({(u8)h, (u8)a, (u8)i, 2, u8(i - 1), 13, u16(62 + w),
                                    u32(PN_ * ((64 * (h - HB - 1) + a) % KS) + w), (u16)fam("read root")});
}
static void rclass() {
    int c = cR;
    for (int o = 0; o < RP_ * PR_; o += PR_) {
        int g = o + RG_;
        for (int j = 0; j < RG_; j++) {
            int i = o + j;
            inner(c, i);
            const char *f = !j       ? "read in"
                            : j == 1 ? "name in"
                            : j == 2 ? "window"
                                     : 0,
                       *t = j < 2 ? "read tag" : "file tag";
            entry(c, i, f, j < 2 ? f : 0, t);
            if (j == 1) out8(c, o, i, 10, f);
            Ko(c, i, 12, 0, !j ? PAD(10, 0) : j == 1 ? PAD(12, 0) : PAD(j > 2 ? 25 : 24, j - 2), t);
            if (j > 2)
                Tm(c, i, 0, yIa, i, 10, 0, "read link"), Tm(c, i, 0, yMX, i, 10, 0, "read link"),
                    out8(c, i - 1, i, 10, "read link");
        }
        Lo(c, g, 0, o, 10, {LL(0, 0, 8)}, "read in");
        Lo(c, g, 0, o, 11, {LL(8, 0, 8)}, "read in");
        Lo(c, g, 0, o, 12, {LL(20, 0, 1)}, "read tag");
        out8(c, o + 1, o + 1, 13, "name out", 2);
        Lo(c, g, 0, o + 1, 13, {LL(16, 0, 4)}, "name out");
        Tm(c, o + 2, 0, yMX, o + 2, 10, 0, "window");
        Tm(c, o + 2, 0, yM2, o + 2, 10, 0, "window");
        Tm(c, o + 2, 0, yQ, o + 2, 9, 5, "one gap");
        Lo(c, g, 1, o + 2, 10, {LL(0, 0, 4), LL(12, 4, 4), PRE(1024, 0, 256), PRE(1280, 256, 256)}, "window");
        Ko(c, o + 2, 10, 0, ~0ULL, "window", 4);
        out8(c, g - 1, g - 1, 13, "read root");
        {
            LocC k = {cR, u8(g - 1), 13, (u16)fam("read root")};
            memcpy(k.w, CI.Rs + 10, 64);
            CI.C.push_back(k);
        }
        androw(c, g, 1, "gap and");
        androw(c, g, 2, "age and");
        Lo(c, g, 2, g, 9, {PRE(64, 0, TN_ + 1), CP(576, 0, TN_ + 1)}, "top in");
        Lo(c, g, 2, g, 10, {CP(1088, 0, TN_)}, "top zero");
        Lo(c, g, 2, g, 11, {CP(576 + TN_, 0, 1), CP(63, 0, 1)}, "top parity");
        {
            static_assert(TN_ < 384, "");
            Pat p = {CP(1472, 0, 1)};
            for (int x = 1; x < TN_; x += 2) p.push_back(CP(64 + x, 0, 1));
            Lo(c, g, 2, g, 7, p, "lap tie");
            Lo(c, g, 2, g, 8, {CP(448, 0, 1), CP(960, 1, 1), CP(63, 1, 1)}, "lap in");
            Lo(c, g, 0, g, 8, {CP(1280 + __builtin_ctz(KS), 0, 1)}, "lap in");
        }
        Lo(c, g, 1, g, 4, {LL(8, 0, 4), LL(4, 4, 4), PRE(1024, 0, 256), PRE(1280, 256, 256)}, "gap name");
        Lo(c, g, 0, g, 4, {CP(1025, 1, 255), CP(1025, 0, 1), CP(1025, 257, 255), CP(1025, 256, 1)}, "gap name");
        Ko(c, g, 4, 0, 1, "gap name");
        Ko(c, g, 4, 4, ~1ULL, "gap name");
        Ko(c, g, 4, 5, ~0ULL, "gap name", 3);
        Lo(c, g, 1, g, 5, {CP(767, 0, 1), CP(1279, 0, 1)}, "lo < name");
        Lo(c, g, 0, g, 5, {CP(1279, 0, 1)}, "lo < name");
        Lo(c, g, 0, g, 5, {CP(1279, 64, 1)}, "name < hi");
        Ko(c, g, 5, 0, 1, "lo < name");
        Lo(c, g, 1, g, 5, {CP(511, 64, 1), CP(1535, 64, 1)}, "name < hi");
        Lo(c, g, 2, g, 6, {LL(0, 0, 1), PRE(1024, 0, 64), LL(8, 1, 1), PRE(1024, 64, 64)}, "age in");
        Lo(c, g, 0, g, 6, {LL(20, 0, 2)}, "age in");
        Ko(c, g, 6, 0, ~0ULL, "age in");
    }
}
AI void cmp(const V *x, const V *y, int n, u64 (*r)[64], int a);
static void reads(int h) {
    V ix = _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7) * bc(sizeof(Read) / 8);
    for (int o = 0; o < RP_ * PR_; o += PR_)
        for (int a = 0; a < 64; a += 8) {
            int f0 = (64 * (h - HB - 1) + a) % KS, n = (h - HB - 1) / RB;
            const Read *r = W_->in[n].r + f0;
            auto &cp = RW[GR(h, o + RG_, 0)], &an = RW[GR(h, o + RG_, 2)];
            V A[25], y[4], w[8], z = bc(0), f[2] = {*(V *)&cp[20][a], *(V *)&cp[21][a]};
#define GA(p) _mm512_i64gather_epi64(ix, p, 8)
            for (int l = 0; l < 25; l++) A[l] = l < 16 ? *(V *)&cp[l][a] : z;
            A[16] = bc(PAD(10, 0)) ^ f[0];
            half8(A, h, a, o, z, 255);
            for (int l = 8; l < 25; l++) A[l] = z;
            A[16] = bc(PAD(12, 0));
            half8(A, h, a, o + 1, z, 255);
            for (int l = 0; l < 4; l++) *(V *)&cp[16 + l][a] = y[l] = A[l];
            y[0] = (y[0] | bc(1)) ^ _mm512_srli_epi64(y[0], 1) & bc(1);
            V gp = _mm512_srli_epi64(GA(r), 32), I;
            __mmask8 s2 = _mm512_test_epi64_mask(gp, bc(1)), s1 = _mm512_test_epi64_mask(gp, bc(2));
            for (int l = 0; l < 16; l++) A[l] = GA(r->key + l);
            for (int l = 0; l < 8; l++)
                w[l] = A[l] ^ _mm512_maskz_xor_epi64(s2, A[l], A[4 + l]) ^ _mm512_maskz_xor_epi64(s1, A[l], A[8 + l]);
            cmp(w, y, 4, RW[GR(h, o + RG_, 1)], a);
            cmp(y, w + 4, 4, RW[GR(h, o + RG_, 1)] + 4, a);
            cmp(f, f + 1, 1, an, a);
            for (int u = 0; u < 8; u++) {
                int lv = an[0][a + u] >> 63, x = r[u].pad & 511;
                u64 c = 0;
                an[7][a + u] = cp[20][a + u] / KS & 1;
                an[15][a + u] = lv;
                an[23][a + u] = an[7][a + u] & lv;
                cp[22][a + u] = I[u] = r[u].dir & msk(DB_) | (u64)x << DB_;
                for (int l = 0; l <= TN_ / 64; l++) {
                    u64 e = lv && x < TN_ && x / 64 == l ? 1ULL << x % 64 : 0, p = pxor(e) ^ c;
                    c = -(p >> 63);
                    p = (p ^ e) & msk(TN_ + 1 - 64 * l);
                    an[1 + l][a + u] = e;
                    an[9 + l][a + u] = p;
                    an[17 + l][a + u] = e & p;
                }
            }
            for (int j = 0; j <= FL_; j++) {
                V sp = _mm512_slli_epi64(gp, 62);
                if (j) {
                    s1 = _mm512_test_epi64_mask(I, bc(1ULL << j - 1));
                    sp = _mm512_maskz_set1_epi64(s1, 1ULL << 63);
                    for (int l = 0; l < 8; l++) {
                        V s = GA(r->sib[j - 1] + l), x = A[l];
                        A[l] = _mm512_mask_blend_epi64(s1, x, s);
                        A[8 + l] = _mm512_mask_blend_epi64(s1, s, x);
                    }
                }
                for (int l = 17; l < 25; l++) A[l] = z;
                A[16] = bc(PAD(j ? 25 : 24, j));
                half8(A, h, a, 2 + j, sp, 255);
            }
        }
}
