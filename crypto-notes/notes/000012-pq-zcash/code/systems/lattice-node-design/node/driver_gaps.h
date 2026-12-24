// gap-file sync for the drivers. MODEC: service segment + Init/Bind; else local Ext chain. TWO_: two-read steps
static bool MODEC = getenv("MODEC"), TWO_;
static int wid(const Led& L, u64 a, u64 b) {
  int n = TWO_ ? 2 : 3;
  for (u64 j = a; j < b && j < a + 3; j++)
    if (L.fl[j]->dep() > DA) n = 2;
  return n;
}
static O* segment(const char* l, const Led& L, const VF& nf, u64 a, u64 b, O* s = 0) {
  for (u64 e = a; e < b;) {
    int n = wid(L, e, b);
    Sw& p = S_(n > 2 ? S_SEG3 : S_SEG2);
    auto& w = wv<WExt>(p);
    w.e = fu(e);
    w.T = L.T((i64)e - 1);
    for (int i = 0; i < n; i++)
      if (e < b) L.fl[e]->read(nf[e - a], w.r[i]), e++;
      else idle(w.r[i], i);
    if (twk) twk(p);
    s = go(!l ? 0 : n > 2 ? s ? "service: Seg3" : "service: Seg3 (first)" : "service: Seg2", p, s, 0);
  }
  return s;
}
static O* ext(const char* l, const Led& L, F cm, F mk, u64 a, u64 b, O* s = 0) {
  for (u64 e = a; e < b;) {
    int n = wid(L, e, b);
    Sw& p = S_(n > 2 ? S_EXT3 : S_EXT2);
    auto& w = wv<WExt>(p);
    w.cm = cm;
    w.mk = mk;
    w.e = fu(e);
    w.T = L.T((i64)e - 1);
    for (int i = 0; i < n; i++)
      if (!i && !s) L.fl[e]->read(cm, w.r[0]);
      else if (e < b) L.fl[e]->read(nfat(mk, e), w.r[i]), e++;
      else idle(w.r[i], i);
    if (twk) twk(p);
    s = go(!l      ? 0
           : n > 2 ? s ? "wallet: Ext3" : "wallet: Ext3 (start)"
           : s     ? "wallet: Ext2"
                   : "wallet: Ext2 (start)",
           p, s, 0);
  }
  return s;
}
static Sw& initw(const Led& L, F cm, F mk, u64 e) {
  static F s3[8192];
  const Tick* c = 0;
  size_t n = 0, i = 0;
  for (auto& t : L.tk)
    if (!t.k && t.e == e) {
      if (!c || std::count(t.tg.begin(), t.tg.end(), cm)) c = &t, i = n;
      n++;
    }
  if (!c) throw Err{"sync: absent"};
  Sw& p = S_(S_NINIT);
  p = ninit(cm, mk, L.nm.at(e), i, c->tg, L.fl[e]->rt, L.fl[e]->lf, s3);
  return p;
}
static O* ninit(const char* l, const Led& L, F cm, F mk, O* a) {
  Sw& p = initw(L, cm, mk, lo64(HD(*a)[SG_E0]));
  if (twk) twk(p);
  O* o = go(l ? "wallet: Init + bind" : 0, p, a, 0);
  for (int i = 0; i < 99 && HD(*o)[NO_OK] != F1; i++) o = go(l ? "wallet: bind" : 0, S_(S_BIND), o, 0);
  return o;
}
static O* synced(const char* l, const Led& L, F cm, F mk, u64 e0, u64 e) {
  if (e <= e0 || e > L.Tj.size()) throw Err{"sync: range"};
  if (!MODEC) return ext(l, L, cm, mk, e0, e);
  VF nf;
  for (u64 j = e0; j < e; j++) nf.push_back(nfat(mk, j));
  O* s = go(l ? "service: release" : 0, S_(S_ID), segment(l, L, nf, e0, e), 0, 1);
  return ninit(l, L, cm, mk, recv("wallet: receive segment", *s));
}
