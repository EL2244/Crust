// sync for the drivers: evidence per index (cached by T_j), service segment, wallet note. NOTE.anc = T_{e-1}
typedef Net<O> SNet;
typedef SNet::P SPx;
static bool BYBK = getenv("BYBK");  // old notes by bucket, not by chunk
static SPx spv(const char* l, Sw& p, SPx a, SPx b, int rel = 0) {
  if (p.id < 0) throw Err{"sync: no path"};
  static auto& fr = *new std::vector<O*>;
  O* o;
  if (fr.size()) o = fr.back(), fr.pop_back();
  else o = al<O>(1);
  SPx r(o, [](O* x) {
    fr.push_back(x);
    WIRE.erase(x);
  });
  go(l, p, a.get(), b.get(), *o, rel);
  return r;
}
static std::vector<Chunk> schunks(const Led& L, u64 j) {
  std::vector<Chunk> c;
  for (auto& t : L.tk)
    if (!t.k && t.e == j) c.push_back({t.tg, t.lh});
  return c;
}
static SNet* snet(const Led& L, u64 j) {
  static std::map<Id, SNet*> m;
  auto& n = m[f2id(L.T(j))];
  if (!n) {
    n = new SNet;
    n->pv = [](Sw& p, SPx a, SPx b) {
      return spv(p.id == S_INGEST  ? "builder: ingest"
                 : p.id == S_ROUTE ? "builder: route"
                 : p.id == S_STORE ? "builder: route+store"
                 : p.id == S_TJOIN ? "builder: tree join"
                                   : "builder: pair",
                 p, a, b);
    };
    n->bk = L.bk(j);
    if (n->build(j, L.T((i64)j - 1), Hn(G_X2, {L.T(j), F0}), schunks(L, j)) != L.T(j)) throw Err{"sync: T differs"};
  }
  return n;
}
static SPx segment(const Led& L, const VF& nf, u64 a, u64 b) {
  static auto& pr = *new std::map<SNet*, SPx>;
  SPx s;
  for (u64 e = a; e < b; e++) {
    SNet* n = snet(L, e);
    if (e % 2 == 0 && e + 1 < b) {
      SNet* k = snet(L, e + 1);
      Sw p = n->ext2(*k, nf[e - a], nf[e - a + 1]);
      if (p.id >= 0) {
        auto& q = pr[k];
        if (!q) q = n->pair(*k);
        s = spv("service: extend 2 indices", p, s, q);
        e++;
        continue;
      }
    }
    Sw p = n->ext(nf[e - a]);
    s = spv("service: extend 1 index", p, s, n->top.o);
  }
  Sw d = bindw();
  d.id = S_DROP;
  return spv("service: drop + release", d, s, SPx(), 1);
}
static O* synced(const char* l, const Led& L, F cm, F mk, u64 e0, u64 e) {
  if (e <= e0 || e > L.Tj.size()) throw Err{"sync: range"};
  VF nf;
  for (u64 j = e0; j < e; j++) nf.push_back(nfat(mk, j));
  SPx s = segment(L, nf, e0, e);
  SNet* n = snet(L, e0);
  O *a = recv("wallet: receive segment", *s), *o;
  if (BYBK) {
    O* b = recv("wallet: receive tree", *n->top.o);
    Sw p = n->old(cm, mk);
    if (p.id < 0) throw Err{"sync: no path"};
    o = go(l ? "wallet: old note by bucket + bind" : 0, p, a, b);
  } else {
    static F s3[8192];
    auto c = schunks(L, e0);
    if (c.empty()) throw Err{"sync: absent"};
    size_t i = 0;
    for (size_t k = 0; k < c.size(); k++)
      for (auto& x : c[k].rt)
        if (x == cm) i = k;
    Sw p = ninit(cm, mk, n->cn, i, c[i].rt, n->sc, n->bk, s3);
    o = go(l ? "wallet: old note by chunk + bind" : 0, p, a, 0);
  }
  while (HD(*o)[NO_OK] != F1) {
    Sw q = bindw();
    o = go(l ? "wallet: bind" : 0, q, o, 0);
  }
  return o;
}
