// oracle_commit.h: commit under the tagged BLAKE3 oracle, eight lanes at a time over 65,536 points (the coefficients of
// a chunk stay in cache); same trees as commit()
#ifndef PORT
// G8(y, m): a linear map of the 64-bit words y, given by two GF2P8 affine matrices m[0], m[1].
// The second matrix acts on y shifted right by 8 bytes within each 128-bit lane.
#define G8(y, m) vx(AF(y, m[0]), AF(_mm512_bsrli_epi128(y, 8), m[1]))
// Returns a plus the image of x under the linear map given by M[0..3].
// M[0] acts on x; M[1..3] act on x with its 64-bit words rotated by 1, 2, 3 within each 256-bit half.
AI V gm4(V a, V x, const V *M) {
  return vx3(vx3(a, AF(x, M[0]), AF(_mm512_permutex_epi64(x, 0x39), M[1])), AF(_mm512_permutex_epi64(x, 0x4e), M[2]),
             AF(_mm512_permutex_epi64(x, 0x93), M[3]));
}
// Fast path of commit(). Evaluates the coefficient rows MP (KE coefficients of MW lanes each) on all npts points.
// Then hashes each column by a chain of tagged BLAKE3 calls, and the lowest levels of the tree nodes.
// Returns 0 without work when KE <= 2048, npts is not a multiple of 65,536, or tid is set; returns 1 when done.
static int comb() {
  if (KE <= 2048 || npts & 65535 || tid) return 0;
  // nq: chunks of 512 coefficients. nb: lane blocks; block 0 holds 4 lanes, later ones 8, the last maybe only 4.
  int nq = KE + 511 >> 9, nb = (MW + 11) / 8;
  // MQ: coefficients per lane block b, with coefficient i + 64 k + 512 q at 8256 b + 129 i + 16 k + q.
  // CB_: per-thread buffer of chaining values during the column hash, 2048 per group G.
  // Mb, Mu, m6: matrices built by mtx for each of the 16 groups G of a chunk of points.
  static V *MQ = (V *)big(64L * 8256 * nb), *CB_ = (V *)big(omp_get_max_threads() * (2L << 20)), Mb[16][9][4],
           Mu[16][8][2], m6[16][7][4];
  V ln = _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7);
  // Precompute the matrices Mu, Mb and m6 for each group G.
  for (int G = 0; G < 16; G++) {
    u64 o[4];
    for (int j = 0; j < 8; j++) {
      int lv = j < 1 ? 3 : j < 2 ? 2 : j < 4;
      mtx(o, (8 * G >> lv) + 2 * (j < 2 ? 0 : j < 4 ? j - 2 : j - 4));
      Mu[G][j][0] = S64(o[0]);
      Mu[G][j][1] = S64(o[1]);
    }
    for (int c = 0; c < 72; c++) {
      mtx(o, 512 * (8 * G + c / 9) >> c % 9);
      for (int i = 0; i < 4; i++) ((u64 *)(Mb[G][c % 9] + i))[c / 9] = o[i];
    }
    for (int j = 0; j < 28; j++) {
      int q = j / 4, lv = q < 1 ? 2 : q < 3;
      m6[G][q][j % 4] = Mb[G][6 + lv][j % 4] ^ S64(MT[2 * (q < 1 ? 0 : q < 3 ? q - 1 : q - 3)][j % 4]);
    }
  }
// Copy coefficients into MQ, zero past KE; block 0 takes lanes 0..3, block b lanes 8b-4..8b+3 (8b-1 if 8b >= MW).
#pragma omp parallel
  {
#pragma omp for
    for (int c = 0; c < 8192; c++)
      for (int b = 0; b < nb; b++)
        MQ[8256 * b + c % 64 * 129 + c / 64 % 8 * 16 + c / 512] = _mm512_maskz_loadu_epi64(
            c >= KE           ? 0
            : b && 8 * b < MW ? 255
                              : 15,
            MP + (long)c * MW + (b ? 8 * b - 4 : 0)); // coefficient i + 64 k + 512 q at (i, k, q)
#pragma omp for schedule(dynamic)
    for (int H = 0; H < npts >> 16; H++) {
      // One task per chunk H of 65,536 points. B0: evaluations; A: transformed coefficients; cv: the 512 column
      // digests. M[j]: matrices for the chunk offset om(H << 16 >> j).
      int th = omp_get_thread_num();
      V *B0 = BUF + 16640L * th, *A = B0 + 4160, (*cv)[4] = (V(*)[4])(B0 + 12416), M[13][4];
      for (int j = 0; j < 13; j++) gmx(M[j], om(H << 16 >> j));
      for (int b = 0; b < nb; b++) {
        int nw = b && 8 * b < MW ? 8 : 4;
        const V *Q = MQ + 8256 * b;
        // For H > 0, run butterfly stages with the chunk's matrices M on the coefficients, writing them to A.
        // Chunk 0 uses MQ directly.
        if (H) {
          for (int i = 0; i < 64; i++) {
            V *a = A + 129 * i;
            const V *s = Q + 129 * i;
            for (int q = 0; q < nq; q++) {
              V x[8];
              U_ for (int k = 0; k < 8; k++)
                x[k] = s[16 * k + q];
              U_ for (int u = 0; u < 12; u++) {
                int e = 1 << u / 4, l = u % 4 / e * 2 * e + u % 4 % e;
                x[l] = gm4(x[l], x[l + e], M[6 + u / 4]);
              }
              U_ for (int k = 0; k < 8; k++)
                a[16 * k + q] = x[k];
            }
            // Further butterfly stages across the chunks q, with M[9..12].
            for (int j = 0; j < 4; j++)
              for (int q = 0; q + (1 << j) < nq; q++)
                if (!(q >> j & 1)) U_
                  for (int k = 0; k < 128; k += 16) a[k + q] = gm4(a[k + q], a[k + q + (1 << j)], M[9 + j]);
          }
          // Butterfly stages across i (strides 1 and 8 within the 64 values of i), with M[0..5].
          for (int k = 0; k < 128; k += 16)
            for (int q0 = 0; q0 < nq; q0 += 4)
              for (int h = 0; h < 2; h++)
                for (int i = 0; i < 8; i++)
                  for (int q = q0; q < q0 + 4 && q < nq; q++) {
                    int t = h ? 1032 : 129;
                    V x[8], *a = A + k + q + i * (1161 - t);
                    U_ for (int u = 0; u < 8; u++)
                      x[u] = a[u * t];
                    U_ for (int u = 0; u < 12; u++) {
                      int e = 1 << u / 4, l = u % 4 / e * 2 * e + u % 4 % e;
                      x[l] = gm4(x[l], x[l + e], M[3 * h + u / 4]);
                    }
                    U_ for (int u = 0; u < 7; u++)
                      a[u * t] = x[u];
                  }
          Q = A;
        }
        // Each group G covers 8 sets of 512 points, one per vector lane. The tag base is (128 H + 8 G + lane) << 9.
        for (int G = 0; G < 16; G++) {
          V(*mu)[2] = Mu[G], (*m)[4] = m6[G], tg = _mm512_slli_epi64(S64(128 * H + 8 * G) + ln, 9);
          OW *cs = (OW *)CB_ + 32768L * th + 2048 * G;
          for (int i = 0; i < 64; i++) {
            V y[8][8];
            // Fold chunk q + 8 into chunk q and run three butterfly stages with Mu.
            // Then transpose the 8x8 block of words with t8.
            for (int k = 0; k < 8; k++) {
              V x[8];
              const V *s = Q + 129 * i + 16 * k;
              U_ for (int q = 0; q < 8; q++) {
                x[q] = q < nq ? s[q] : ZE;
                if (q + 8 < nq) x[q] ^= G8(s[q + 8], mu[0]);
              }
              U_ for (int q = 0; q < 12; q++) {
                int b = 4 >> q / 4, l = q % 4 / b * 2 * b + q % 4 % b;
                x[l + b] ^= x[l] ^= G8(x[l + b], mu[4 / b + l / 2 / b]);
              }
              t8(x);
              U_ for (int q = 0; q < 8; q++)
                y[k][q] = x[q];
            }
            // Last stages with m6 on pairs of words w; store the evaluations in B0.
            for (int w = 0; w < nw; w += 2) {
              V a[8][2];
              U_ for (int q = 0; q < 16; q++)
                a[q / 2][q % 2] = y[q / 2][w + q % 2];
              U_ for (int q = 0; q < 4; q++)
                a[q][0] = vx3(a[q][0], AF(a[q + 4][0], m[0][0]), AF(a[q + 4][1], m[0][1])),
                a[q][1] ^= AF(a[q + 4][1], m[0][0]), a[q + 4][0] ^= a[q][0], a[q + 4][1] ^= a[q][1];
              U_ for (int q = 0; q < 4; q++)
                BF(a[q / 2 * 4 + q % 2], a[q / 2 * 4 + q % 2 + 2], m[1 + q / 2])
              U_ for (int q = 0; q < 4; q++)
                BF(a[2 * q], a[2 * q + 1], m[3 + q]) U_ for (int q = 0; q < 8; q++) {
                  V *o = B0 + (i + 64 * q) * nw + w + 6 * q;
                  o[0] = a[q][0];
                  o[1] = a[q][1];
                }
            }
          }
          // Tag of call j = (b - 1) / 2 in the column's chain, of kind ckd(j, MW). Bit 20 of g[1] is set for even b.
          OW g[2];
          {
            int j = b - 1 >> 1;
            V t = tg | S64(TAG(ckd(j, MW), j & 4095));
            oin(g, t, t + 1);
            g[1] = oth(g[1]) | (~b & 1) << 20;
          }
          // Column hash. Block 0's four lanes become the chaining key in cs.
          // Each later block is hashed by oG under the current chaining value in cs; the last writes the digest to
          // cv[i].
          for (int s = 0; s < 512; s += 64) {
            V *B = B0 + s / 64 * 6;
            r8(B, nw, 3, s, s + 64, Mb[G]);
            for (int i = s; i < s + 64; i += 2, cs += 8, g[0] += 2) {
              V *p = B + i * nw;
              if (i % 8 == 0) r8(B, nw, 0, i, i + 8, Mb[G]);
              OW x[16], h[8];
              U_ for (int w = 0; w < 4; w++)
                oin(x + 2 * w, p[w], p[nw + w]);
              if (!b) {
                U_ for (int w = 0; w < 8; w++)
                  cs[w] = x[w];
                continue;
              }
              U_ for (int w = 0; w < 8; w++)
                _mm_prefetch((char *)(cs + 32 + w), _MM_HINT_T0), x[8 + w] = OW{};
              if (nw > 4) U_
                for (int w = 4; w < 8; w++) oin(x + 2 * w, p[w], p[8 + w]);
              oG<8>(h, cs, x, g[0], g[1]);
              if (b + 1 < nb) U_
                for (int w = 0; w < 8; w++) cs[w] = h[w];
              else
                oout(cv[i], h);
            }
          }
          // After the last block, hash the 512 column digests up nine levels with node calls of kind 3.
          // Levels from SL0 up are scattered into TR.
          if (b + 1 == nb)
            for (int h = 1; h < 10; h++)
              for (int i = 0; i < 512 >> h; i++) {
                V t = _mm512_srli_epi64(tg, h) + S64(i);
                if (~i & 1) on16(cv[i], cv[2 * i], t | S64(TAG(3, h)), t + 1 | S64(TAG(3, h)));
                if (h >= SL0)
                  for (int w = 0; w < 4; w++) _mm512_i64scatter_epi64(TR[h] + w, _mm512_slli_epi64(t, 2), cv[i][w], 8);
              }
        }
      }
    }
  }
  return 1;
}
#undef G8
#else
// Portable build: there is no fast path, and commit() does all the work.
#define comb() 0
#endif
