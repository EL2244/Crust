/* A scenario of scen.py: the life of a process. Flags of a call: 1 keep the stores, 2 take the kept stores, 4 a side call (NOSIDE leaves these out),
   8 the same call in another run follows. */
static void all(void) {
  u8 *keep[2] = {malloc(pub0.n + 1), malloc(sec0.n + 1)}, *next[2] = {malloc(pub0.n + 1), malloc(sec0.n + 1)};
  ct_args B = {A.work, calloc(pub0.n + 64, 1), pub0.n, calloc(sec0.n + 64, 1), sec0.n};
  for (u64 k = 0; k < count; k++) {
    u64 fl; char name[33] = {0}; if (fread(&fl, 8, 1, f) != 1) die("scenario");
    head(name); inputs();
    if (fl & 1) memcpy(keep[0], pub0.p, pub0.n), memcpy(keep[1], sec0.p, sec0.n);
    if (fl & 2) memcpy(pub0.p, keep[0], pub0.n), memcpy(sec0.p, keep[1], sec0.n);
    alts = 0;
    if ((fl & 4) && getenv("NOSIDE")) { free(inp0.p); free(msg0.p); continue; }
    if (fl & 8) {
      bytes x = get(), y = get(), z = get(), w = get();
      if (!taint) {
        memcpy(alt[0][0].p, B.sec, sec0.n); alt[0][1] = z; alt[0][2] = w; alts = 1; record = 1; tape_n = 0;
        B.inp = x.p; B.inp_len = x.n; B.msg = y.p; B.msg_len = y.n; B.priv = z.p; B.priv_len = z.n; B.coins = w.p; B.coins_len = w.n; ct_call(entry, &B);
      }
      free(x.p); free(y.p);
    }
    first_run(k, name); memcpy(next[0], A.pub, pub0.n); memcpy(next[1], A.sec, sec0.n);
    if (!taint && wanted(k)) { examine(k, name); if (only >= 0) return; }
    memcpy(pub0.p, next[0], pub0.n); memcpy(sec0.p, next[1], sec0.n); free(inp0.p); free(msg0.p);
  }
}
