/* A scenario of scen.py: each call comes with its stores and the secret store of another party, as changed pages. */
static void pages(bytes to) {
  bytes x = get(); u64 h[2];
  for (u64 i = 0; i < x.n; i += 16 + h[1]) { memcpy(h, x.p + i, 16); if (h[0] + h[1] > to.n) die("pages"); memcpy(to.p + h[0], x.p + i + 16, h[1]); }
  free(x.p);
}
static void all(void) {
  for (u64 k = 0; k < count; k++) {
    char name[33] = {0}; head(name); pages(pub0); pages(sec0); pages(alt[0][0]); inputs();
    alt[0][1] = get(); alt[0][2] = get(); alts = 1;
    if (wanted(k)) { first_run(k, name); if (!taint) { examine(k, name); if (only >= 0) return; } }
    free(inp0.p); free(msg0.p);
  }
}
