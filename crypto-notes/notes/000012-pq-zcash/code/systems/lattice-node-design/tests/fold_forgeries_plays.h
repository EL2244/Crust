// The forgeries, by the check that they target.
#pragma once
typedef void* V;
static const char *NEW = "the set holds a value never inserted", *LONG = "a child opens above the norm bound",
                  *HALF = "a child opens with half-integers", *MOVED = "the anchor changes",
                  *UNFIXED = "a child's cells do not determine its pad";
struct Play {
  int check;
  const char *name, *harm;
  std::function<void()> play;
  int places = 7;      // a bit for each place
  bool open_fin2 = 0;  // FIN2 is asked of the top proof only, in both runs
};
const int MODE_P = 1 << FIRST | 1 << SECOND, ONLY_B = 1 << UNDER_B;
static const char* ABSENT = "a root that the child lacks is taken from it";
static Request false_member() {
  Request r(S_UNANC, A);
  auto& w = wv<WGen>(r.p);
  w.y[0] = F1;
  return r.out(from_roots({Hn(G_BD, w.y, 4)}));
}
static Request ranked() {
  Request r = id(A);
  r.p.st = 1;
  return r;
}
static std::vector<Play> PLAYS = {
    {C_REC, "REC", NEW, [] { swapped(), up(); }},
    {C_EVAL, "EVAL", NEW, [] { lie(gV), up(); }},
    {C_NORM, "NORM", LONG,
     [] {
       too_long();
       HOOK = [](At w, V a, V) {
         if (w == AT_NORM) ((u64*)a)[place == SECOND] = 1;
       };
       up();
     }},
    {C_NUR, "range", LONG, [] { too_long(), up(); }},
    {C_PROJ, "I0", HALF, [] { half(0, *R, place); }, MODE_P},
    {C_BOOL, "bits", "an output has the value -1",
     [] {
       // The first range of the rule reads a row of Q as an integer.
       PT.push_back({jQ, 790, 0, -F1});
       HOOK = [](At w, V, V) {
         if (w == AT_WIRES) B.Q[790] = 0, reevaluate(S_FLUSH);
       };
       F v = -F1;
       top(leaf(fu(5), &v));
     },
     MODE_P},
    {C_PRE, "PRE", MOVED,
     [] {
       late_change();
       HOOK = [](At w, V a, V) {
         if (w == AT_BITS && a == Y) memcpy(Y->T, Q->T, 32 * 128), memcpy(Y->Tx, Q->Tx, 32 * 128);
       };
       up();
     }},
    {C_PLINK, "PLINK", MOVED,
     [] {
       late_change();
       HOOK = [](At w, V a, V b) {
         if (w == AT_STAGE && a == Y) memcpy(Y->UG, Q->UG, 32 * 512);
         if (w == AT_BITS && MD == 2) memcpy(Y->Tx, Q->Tx, 32 * 128), memcpy((u64*)b + 2 * NR, Q->UX + 512, 32 * 512);
       };
       up();
     }},
    {C_YLINK, "Y", NEW,
     [] {
       swapped();
       look(*Y);
       memcpy(Q, Y, sizeof *Y);
       F k[64];
       for (int u = 0; u < 64; u++) k[u] = fi(CH[0][64 * jY + u]);
       ntt64(k);
       for (int i = 0; i < 256; i++) Y->Uy[i] += (az[i] - XE(i)) * inv(k[i & 63]);
       HOOK = [](At w, V a, V b) {
         if (w == AT_BITS && a == Y) memcpy(Y->T + 128, Q->T + 128, 32 * 64), memcpy((u64*)b + NR, Q->Uy, 8192);
       };
       up();
     }},
    {C_Z, "Z", HALF,
     [] {
       half(1, *Q);
       HOOK = [](At w, V a, V) {
         if (w == IN_ZETA) memset(a, 0, 32 * 64);
       };
       up(Q);
     },
     MODE_P},
    {C_MSG, "MSG", NEW,
     [] {
       lie(gLambda);
       HOOK = [](At w, V a, V) {
         if (w == AT_G1) ((F*)a)[MO + 64 * (place == SECOND) + M_V] -= dl;
       };
       up();
     }},
    {C_SLINK, "SLINK", NEW, [] { low(seed_a(), *Y), add_root(*Y), up(); }},
    {C_PIN, "rows 1a", UNFIXED, [] { unfixed(0); }},
    {C_PIN, "rows 1b", UNFIXED, [] { unfixed(1); }},
    {C_PIN, "rows 3", UNFIXED, [] { unfixed(2); }},
    {C_OPEN, "OPEN", ABSENT,
     [] {
       Request r = false_member();
       HOOK = [](At w, V a, V b) {
         if (w == AT_OPEN && *(int*)b < 2) *(F*)a = F0;
       };
       top(r);
     }},
    {C_SETY, "values", NEW, [] { lie(-1), present_y(); }},
    {C_APP, "E0, E1", NEW, [] { lie(-1, 0), present_y(); }},
    {C_TAU, "tau", "a value moves from one column to the other",
     [] {
       Request r(R_COLUMNS, A);
       r.out(A->set).set[0] += e, r.set[4096] -= e;
       top(r);
     }},
    {C_UV, "u, v", "a step shows the norm of another set",
     [] {
       // The child's set is T - a, of norm a^2 - T. The prover sends the even part of T - e.
       Request r(R_NORM, A);
       r.free2 = from_roots({});
       r.set[0] = e * e, r.set[1] = -F1, r.set[4096] = F1;
       HOOK = [](At w, V a, V) {
         if (w == AT_SETVAL) ((F*)a)[28] = -e;
       };
       top(r);
     }},
    {C_ONE, "k2", "a low column that should be 1 is not", [] { top(chunk(from_roots({e}), 0)); }},
    {C_REG1, "wiring", NEW, [] { lie(gLambda), up(); }},
    {C_REG2, "m_J,t", NEW,
     [] {
       lie(gLambda);
       int k = 7 + 7 * (place == SECOND);
       for (int t = 0; t < 2; t++) {
         dl = t ? closes(*R, R->sc[k], 1) : F0;
         HOOK = [=](At w, V a, V) {
           if (w == AT_M) ((F*)a)[k] += dl;
           if (w == AT_MASKS)  // no gate mask, so that gx should be 0
             for (int i = 1984; i < 2044; i++) B.E[i * SE + LA] = B.E[i * SE + LA + 1] = F0;
         };
         up();
       }
     }},
    {C_REGB, "key", NEW, [] { lie(gB), up(); }},
    {C_FIN1, "FIN1", ABSENT, [] { top(false_member()); }},
    {C_FIN2, "FIN2", NEW, [] { lie(-1), present_y(); }},
    {C_ZBITS, "zeta", HALF,
     [] {
       half(2, *Q);
       HOOK = [](At w, V a, V) {
         if (w == IN_ZWORDS) memset(a, 0, 32 * NZ);
       };
       up(Q);
     },
     MODE_P},
    {C_CBITS, "c", NEW,
     [] {
       swapped(1);
       HOOK = [](At w, V a, V) {
         if (w != IN_CWORD) return;
         F s = F0;
         for (int i = 0; i < 96; i++) s = s * fu(5) + fu(2);
         *(F*)a = s * raw(1);
       };
       up();
     }},
    {C_LC, "cap", "a challenge above the cap",
     [] {
       wanted = [](const int8_t* c) {
         for (int j = 0; j < K; j++) {
           int s = 0;
           for (int u = 0; u < 64; u++) s += c[64 * j + u] * c[64 * j + u];
           if (s > CCAP) return true;
         }
         return false;
       };
       top(seed_a());
     }},
    {C_FOLDU, "fold U", NEW,
     [] {
       swapped();
       HOOK = [](At w, V a, V) {
         if (w == IN_FOLDU) memcpy(a, az, 8192);
       };
       up();
     }},
    {C_FOLDV, "fold V", NEW,
     [] {
       lie(gV);
       HOOK = [](At w, V a, V) {
         if (w == IN_FOLDV)
           for (int u = 0; u < 64; u++) ((F*)a)[u] -= fi(CH[HOOKED][64 * (jS + 4) + u]) * dl;
       };
       up();
     }},
    {C_OUT, "claims", NEW,
     [] {
       lie(gLambda);
       HOOK = [](At w, V a, V b) {
         if (w == IN_CLAIMS && *(int*)b == 64 * HOOKED + M_V) *(F*)a -= dl;
       };
       up();
     }},
    {C_VK, "VK", "a proof names another key", [] { VK += F1, low(seed_a(), *Y), VK -= F1, present_y(); }},
    {C_U0, "u_0", "a child's challenges come from another digest",
     [] {
       HOOK = [](At w, V a, V) {
         if (w == AT_H1) *(F*)a += F1;
       };
       low(seed_a(), *Y);
       HOOK = [](At w, V a, V b) {
         if (w == IN_U0 && !*(int*)b) *(F*)a = F1;
       };
       up();
     },
     1 << SECOND},
    {C_CANON, "CANON", "a set has a second name",
     [] {
       HOOK = [](At w, V a, V) {
         if (w != AT_NAME) return;
         u64* x = (u64*)a;  // the word x as (x + 2^254 - p) - 2^254
         unsigned char c = _subborrow_u64(0, x[0], P0, x);
         c = _subborrow_u64(c, x[1], P1, x + 1);
         c = _subborrow_u64(c, x[2], 0, x + 2);
         x[3] = (x[3] - c) | 1ULL << 62;
       };
       top(chunk(from_roots({e})));
     }},
    {C_NLINK, "NLINK", "a false name",
     [] {
       HOOK = [](At w, V a, V) {
         if (w == AT_NAME) *(u64*)a ^= 1;
       };
       top(chunk(from_roots({e})));
     }},
    {C_NPRE, "NPRE", "a false name",
     [] {
       HOOK = [](At w, V a, V) {
         if (w == AT_NAMEPRE) *(F*)a += F1;
       };
       top(chunk(from_roots({e})));
     }},
    {C_CNT, "rank", "a proof carries a rank", [] { top(ranked()); }},
    {C_ID, "copy", "mode B changes the anchor",
     [] {
       low(id(A), *Y);
       HOOK = [](At w, V, V) {
         if (w == AT_WIRES) XE(1024 + X_S + 32 + ST_ANC) += F1;
       };
       up();
     },
     ONLY_B},
    {C_ID, "copy", "mode B sets a rank",
     [] {
       low(id(A), *Y);
       HOOK = [](At w, V, V) {
         if (w == AT_WIRES) XE(X_S + M_CNT) += F1;
       };
       up();
     },
     ONLY_B},
    // The next two change mb in a finished child, which then fails FIN2. They show that the check is in the
    // tables, and not that it is needed.
    {C_ID, "copy", "mode B sits on a child in mode B",
     [] {
       HOOK = [](At w, V a, V) {
         if (w == AT_G1) ((F*)a)[MO + M_MB] = F1, ((F*)a)[TO + S_ID] = F0;
       };
       low(id(A), *Y), up();
     },
     ONLY_B, 1},
    {C_MODE, "mb", "a child has mb = -1 and two tables",
     [] {
       HOOK = [](At w, V a, V) {
         if (w == AT_G1) ((F*)a)[MO + M_MB] = -F1, ((F*)a)[TO + R_MARK] = F1;
       };
       low(id(A), *Y), up();
     },
     MODE_P, 1},
    {C_TB, "t bits", "two tables mix into a stamp's header",
     [] {
       static F t[NID];
       t[R_WORDS] = fu(T_MARK - T_STAMP), t[R_MARK] = F1 - t[R_WORDS];
       HOOK = [](At w, V a, V) {
         if (w == AT_WIRES) {
           reevaluate(t);
           for (int i = 0; i < 16; i++) XE(1024 + X_S + 32 + i) = B.xe[XO + i];
           reevaluate(t);
         }
         if (w == AT_G1) memcpy((F*)a + TO, t, sizeof t);
       };
       top(Request(R_WORDS).out(from_roots({e})));
     }},
    {C_TS, "t sum", "a proof runs no table",
     [] {
       HOOK = [](At w, V a, V) {
         if (w == AT_WIRES) clear_outputs(), reevaluate(-1);
         if (w == AT_G1) ((F*)a)[TO + R_NAMED] = F0;
       };
       top(Request(R_NAMED).out(from_roots({e})));
     }},
    {C_T1, "e(0,15)", "an unregistered table is selected",
     [] {
       HOOK = [](At w, V, V) {
         if (w == AT_WIRES) B.E[15] = F0, clear_outputs(), reevaluate(R_NONE);
       };
       top(Request(R_NONE).out(from_roots({e})));
     }},
    {C_TI, "sources", MOVED,
     [] {
       HOOK = [](At w, V, V) {
         if (w != AT_WIRES) return;
         B.E[(1 + ST_ANC) * SE + 15] += F1;  // the rule's copy of its child's word
         XE(1024 + X_S + 32 + ST_ANC) += F1, reevaluate(S_ID);
       };
       top(id(A));
     }},
    {C_TO, "outputs", MOVED,
     [] {
       HOOK = [](At w, V, V) {
         if (w == AT_WIRES) XE(1024 + X_S + 32 + ST_ANC) += F1, reevaluate(S_ID);
       };
       top(id(A));
     }},
};
