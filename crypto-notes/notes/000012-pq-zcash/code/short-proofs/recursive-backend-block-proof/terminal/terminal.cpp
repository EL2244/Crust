// terminal m img net branch nf (prog par).. sources.. | terminal p img ops out (batch list).. | terminal v img fd list
// proof | terminal n img ops batch list count | also i, e (inspect an image), a, h, t (write programs and formats), s
// (server.h) and the tests of cheats.h
#include "layer.h"
#include <fstream>
#include <malloc.h>
#include <sys/random.h>
#include <sys/resource.h>
typedef vector<u8> BV;
static double cpu() {
  rusage r;
  getrusage(0, &r);
  return r.ru_utime.tv_sec + r.ru_stime.tv_sec + 1e-6 * (r.ru_utime.tv_usec + r.ru_stime.tv_usec);
}
static BV rd(const char *n) {
  FILE *f = fopen(n, "rb");
  if (!f) {
    printf("no %s\n", n);
    exit(3);
  }
  fseek(f, 0, 2);
  BV b(ftell(f));
  rewind(f);
  if (fread(b.data(), 1, b.size(), f) != b.size()) exit(3);
  fclose(f);
  return b;
}
static void wr(string n, const BV &b) {
  FILE *f = fopen(n.c_str(), "wb");
  fwrite(b.data(), 1, b.size(), f);
  fclose(f);
}
// a program of length 0 is the one before; kc = batches, room <= kc 2^b
typedef unsigned short u16;
static BV tb; // anchor table of lifted formats: 1..2^la nonzero words; nodes: the anchor and, for 2 or more runs, 16
              // u16 (cells a run, then zeros); the list is run by run
static int runs(size_t n) {
  if (tb.size() == 32) return 1;
  int r = 0;
  if (tb.size() == 64)
    for (int i = 0; i < 16; i++)
      if (size_t c = ((u16 *)&tb[32])[i]) n -= c, r += r == i ? 1 : 99;
  if (r < 2 || r > 16 || n) throw Reject{"anchor or runs"};
  return r;
}
// image: 64 u64 (magic, net, branch, nf, source length; from 8 on program and parameter lengths), programs and
// parameter texts, sources. FD = G(8; tree 7, length)
struct Img {
  BV b;
  u32 fd[4][8];
  int nf;
  struct Fm {
    const u8 *p;
    size_t n;
    string par;
    u32 lb, np, la, k, kc, room;
    unique_ptr<Pre> q;
    vector<array<double, 4>> er;
  } f[16];
  Img(const char *fn) : b(rd(fn)) {
    BAD(b.size() < 512)
    u64 *h = (u64 *)&b[0], o = 512;
    nf = h[3];
    BAD(h[0] != 0x6567616d692d7062 || h[3] < 1 || h[3] > 16)
    for (int i = 0; i < nf; i++) {
      u64 x = h[8 + 2 * i], y = h[9 + 2 * i];
      BAD(x < 96 && (x || !i) || x > b.size() || y > 4096 || o + x + y > b.size())
      f[i].p = x ? &b[o] : f[i - 1].p;
      f[i].n = x ? x : f[i - 1].n;
      f[i].par.assign(&b[o + x], &b[o + x + y]);
      memcpy(&f[i].lb, f[i].p + 48, 16);
      {
        Params p(f[i].par);
        f[i].kc = p.g.I("kc", 1);
        u32 m = (f[i].p[3] == 51 ? f[i].kc : f[i].k) % 128 << f[i].lb % 16;
        if (f[i].p[3] == 51) m = min(m, (((u32 *)f[i].p)[2] - 1) % 256 * 128);
        f[i].room = p.g.I("room", m);
        BAD(f[i].room > m)
      }
      BAD(f[i].lb > 14 || f[i].np != f[0].np || f[0].np % 4 || f[0].np - 4 > 4 || f[i].k - 1 > 63 ||
          f[i].la != f[0].la || i && f[i].room <= f[i - 1].room)
      o += x + y;
    }
    BAD(o + h[4] != b.size())
    for (int i = 0; i < nf; i++) {
      Params p(f[i].par);
      nl = max(nl, p.ly.size());
      BAD(canon(p) != f[i].par || p.g.I("spg", 0) != SPD || p.ly.size() < 2 || h[5] != p.g.I("R") ||
          h[6] != p.ly[0].I("zk", 0) || h[7] != p.ly.size() || !p.ly[0].I("mp", 0) ||
          !f[i].la && f[i].k != 1 && f[i].p[3] != 54 && f[i].p[3] != 53 ||
          (f[i].p[3] == 53) != (f[0].p[3] == 53)) // words 5-7: Keccak rounds, mask, layers, one value an image
#ifndef TOY
      BAD(!h[4] || h[5] != KR || (f[i].la || f[i].p[3] == 54) && !h[6])
#endif
    }
    BAD(nl > 4)
    for (GL = 0; GL < nl; GL++) {
      Chan c;
      gtree(7, &b[0], b.size(), c.st);
      o = b.size();
      c.one(8, &o, 8);
      memcpy(fd[GL], c.st, 32);
    }
  }
  size_t nl = 0;
  int pick(size_t n, int r = 0) {
    n /= f[0].p[3] == 52 ? 1024 : 8 * f[0].np;
    int nd = f[0].p[3] == 53;
    if (nd && !r) r = runs(n);
    for (int i = 0; i < nf; i++)
      if (int u = n <= f[i].room && (!nd || r <= f[i].k); u || nd && !i) {
        if (!f[i].q) {
          Params p(f[i].par);
          p0 = f[0].p;
          e0 = p0 + f[0].n;
          f[i].er = certify(p);
          jcert(p);
          u32 z = 61 + 3 * f[i].kc;
          for (auto s : {"ai", "ab"})
            for (int a : p.g.V(s)) z += 3 * a - 3;
          f[i].q =
              make_unique<Pre>(f[i].p, f[i].p + f[i].n, z * p.ly[0].I("zk", 0), &b[8], f[i].kc, nd && i ? &*f[0].q : 0);
        }
        if (u) return i;
      }
    throw Reject{"list too long"};
  }
};
// public words from the list: 1, D, halves of the slots (slot i = item i mod p, p the least power of two >= max(128,
// n); spare slots hold the last item)
static F sdP[124];
static UV<F> pubs(const BV &l, Pre &q, const F *sd = sdP, bool P = 1) {
  if (q.cy) {
    UV<F> o(q.npub + 8);
    o[0] = 1;
    if (tb.size()) throw Reject{"table"};
    q.cy->root(l, &o[1]);
    if (sd) memcpy(&o[3], sd, 16 * q.cy->ns), q.cy->tabs(&o[0], P);
    return o;
  }
  size_t w = q.H[13], n = l.size() / 8 / w, N = w << q.H[12], p = 128;
  if (!n || l.size() % (8 * w)) throw Reject{"list"};
  while (p < n) p *= 2;
  const u64 *x = (u64 *)&l[0];
  for (size_t i = 0; i < n * w; i += 4)
    if (!(x[i] | x[i + 1] | x[i + 2] | x[i + 3])) throw Reject{"zero item"};
  UV<F> o(q.H[2] + 8);
  o[0] = 1;
  if (q.top) {
    if (tb.empty() || tb.size() % 32 || tb.size() > 32 << 13) throw Reject{"table"};
    for (size_t i = 0; i < tb.size(); i += 32)
      if (count(&tb[i], &tb[i] + 32, 0) > 31) throw Reject{"zero anchor"};
    u32 a[16], m[16] = {(u32)n, (u32)tb.size() / 32}, nt = m[1];
    memcpy(a, IV, 32);
    a[7] ^= 4 * (1 + n + (nt + 1) / 2);
    for (size_t i = 0; i <= n + (nt + 1) / 2; i++) {
      b3c(a, m, 6 | 2 << 16 | 0x7170ULL << 32, 64, 27, a);
      memset(m, 0, 64);
      if (i < n)
        memcpy(m, x + 8 * i, 64);
      else
        memcpy(m, &tb[0] + 64 * (i - n), 32 * min<long>(2, max<long>(0, nt - 2 * long(i - n))));
    }
    memcpy(&o[13], a, 32);
    if (sd) memcpy(&o[17], sd, 176), nt_tabs(q.ta, &o[0], &l[0], n, q.H[15] << q.H[12], &tb[0], nt);
    return o;
  } // statement of the top: dig(n, nt | list | table) on slice 2, in no row
  if (q.node) {
    int r = runs(n);
    u32 m[16], h[16];
    memset(&o[1], 0, 512);
    for (u32 k = 0; k < q.H[15]; k++) {
      F *d = &o[k ? 41 + 2 * k : 33];
      if (k >= r) {
        memcpy(d, &o[33], 32);
        continue;
      }
      if (q.sg[8] == 3) { // the digest of the child's statement stands in the anchor's place
        memcpy(d, &tb[0], 32);
        continue;
      }
      size_t c = r > 1 ? ((u16 *)&tb[32])[k] : n;
      if (c > 1u << q.H[12]) throw Reject{"run too long"};
      memset(m, 0, 32);
      for (size_t i = c + 1; i--;) {
        if (i) b3c(q.kt, (u32 *)(x + 8 * i - 8), 0, 64, 10, h);
        memcpy(m + 8, i ? (u8 *)h : &tb[0], 32);
        b3c(q.kt, m, 0, 64, 10, h);
        memcpy(m, h, 32);
      }
      x += 8 *
           c; // a run: H(chain of the words H(D, itemS), falling; anchor), for a wrap its digest; spare runs copy run 0
      if (q.sg[8] == 1) {
        memset(m + 8, 0, 32);
        memcpy(h, IV, 32);
        h[7] ^= 2;
        b3c(h, m, 6 | q.rank - 1 << 16 | 0x7170ULL << 32, 64, 27, h);
      }
      memcpy(d, h, 32);
    }
    if (sd) memcpy(&o[35], sd, 128), nx_tabs(q.nv_, &o[0]);
    return o;
  }
  if (!q.H[14] != tb.empty() || tb.size() % 32 || tb.size() > 32u << q.H[14]) throw Reject{"table"};
  for (size_t i = 0; i < tb.size(); i += 32)
    if (count(&tb[i], &tb[i] + 32, 0) > 31) throw Reject{"zero anchor"};
  if (q.H[14]) {
    q.table(&tb[0], tb.size() / 32, &l[0], n);
    memset(&o[1], 0, 16 * q.H[2]);
    for (size_t i = 0; i < n; i++)
      if (q.cut)
        o[1 + i / 128] |= (F)1 << i % 128;
      else
        o[1 + 5 * i] = 1, memcpy(&o[2 + 5 * i], x + 8 * i, 64);
    return o;
  }
  u32 h[16];
  memcpy(h, IV, 32);
  h[7] ^= N / 2;
  for (size_t i = 0; i < N; i += 8) {
    u64 m[8];
    for (int j = 0; j < 8; j++) o[3 + i + j] = m[j] = x[w * min(n - 1, (i + j) / w % p) + j % w];
    b3c(h, (u32 *)m, 6 | 1 << 16 | 0x7170ULL << 32, 64, 27, h);
  }
  memcpy(&o[1], h, 32);
  return o;
}
static int keep_;
static int ctd;
static const F *fT_;
static BV in_;
static u32 sec_[8], try_;
static int lgv;
static const char *why;
static long skip_ = -1, hit_, att;
static bool run(Img &im, const BV &l, BV &pf, bool P, long flip = -1, int c2 = 0, Cheat ct = Cheat()) {
  Chan ch;
  ch.P = P;
  if (P) pf.clear();
  map<string, double> tm;
  double t0 = now();
  why = 0;
  cntG = cntKec = 0;
  int nt = omp_get_max_threads();
  if (!P) omp_set_num_threads(getenv("VT") ? atoi(getenv("VT")) : 1);
  try {
    int i = im.pick(l.size());
    Params pp(im.f[i].par);
    pp.er = im.f[i].er;
    ch.lam = TY ? -9999 : pp.g.I("lam");
    u8 ep[32] = {};
    if (P) {
      ch.skip = skip_;
      auto &d = ch.seg[ch.slot("salt")].d;
      d.put(!!att, 1);
      if (att) memcpy(ep, &att, 8), d.putb(ep, 256);
    } else {
      if (pf.size() >> 16) throw Reject{"length"};
      ch.in.b = pf;
      ch.in.n = 8 * pf.size();
      if (ch.in.get(1)) {
        ch.in.getb(ep, 256);
        if (count(ep, ep + 32, 0) > 31) throw Reject{"zero salt"};
      }
    }
    F sd[124] = {};
    if (Pre &q = *im.f[i].q; q.node)
      for (int j = 0, s = P ? ch.slot("points") : 0; j < (q.cy ? q.cy->ns : 8 + 3 * q.top); j++)
        if (u32 n = (q.cy ? q.cy->sg : q.sg)[j]; P)
          ch.seg[s].d.putb((u8 *)&(sd[j] = sdP[j]), n);
        else
          ch.in.getb((u8 *)&sd[j], n);
    UV<F> pub;
    Io io{&*im.f[i].q, 0, P, flip, c2};
    io.late = [&] {
      double t = now();
      pub = pubs(l, *im.f[i].q, sd, P);
      if (fT_) memcpy(&pub[1], fT_ + 1, im.f[i].q->top ? 256 : 512);
      io.pub = &pub[0];
      tm["tables"] = now() - t;
    };
    if (l.empty() || tb.size() % 32 || tb.size() >> 20) throw Reject{"list"};
    if (P) io.late();
    ch.V = pp.g.I("V");
    FID = i;
    ch.begin = [&](int y) {
      GL = (y + 1) % pp.ly.size();
      ch.start(im.fd[GL], &l[0], l.size(), i, ep);
      if (tb.size()) {
        u32 d[8];
        int h = gtree(6 | 15 << 4, &tb[0], tb.size(), d);
        ch.name(d, 6 | 15 << 4, h, tb.size() / 32);
      }
      Bits o;
      if (P)
        for (auto &s : ch.seg) o.putb(s.d.b.data(), s.d.n);
      else
        o.putb(&pf[0], ch.in.rd);
      u64 n = o.n;
      o.put(0, -n & 7);
      o.put(n, 32);
      ch.absorb(&o.b[0], o.b.size());
    };
    ch.begin(0); // each layer: own part of G over image, list and the raw bits sent so far
    tm["list"] = now() - t0;
    bool jl = pp.ly[0].I("jc", 0);
    pp.je = jcert(pp);
    Xof rg;
    if (pp.ly[0].I("zk", 0)) {
      VI ar = pp.ly[0].V(jl ? "jra" : "ra");
      for (int T = jl ? 128 : pp.ly[0].I("s"), i = 0, h; T > 1; i++, T = h) {
        int a = ar[min<int>(i, ar.size() - 1)];
        h = (T + a - 1) / a;
        io.ny += (T - 1) / h;
      }
      if (P) {
        u32 k[16], m[22] = {};
        memcpy(m, sec_, 32);
        m[8] = att;
        m[9] = try_++;
        if (getrandom(k, 32, 0) != 32) exit(9);
        g1(TG2(10, 0, 0, 1, 0), k, m, 88, k);
        memcpy(rg.key, k, 32);
        memset(rg.m, 0, 96);
        memcpy(rg.m, ch.st, 32);
        gtree(12, &in_[0], in_.size(), rg.m + 8);
        rg.len = 10;
        io.rng = &rg;
      }
    } // masks: G(10; key from OS bytes, secret, attempt; state after image, list, table | digest of all inputs)
    unique_ptr<Circ> C = make_unique<H0>(&io, jl ? 128 : pp.ly[0].I("s"));
    for (size_t y = 0; y < pp.ly.size(); y++) {
      Next nx;
      if (jl && !y) {
        Layer a(ch, pp, 0, *C, ct, tm);
        C = a.john();
        Layer b(ch, pp, 0, *C, ct, tm);
        b.jobs = a.jobs;
        b.mi = a.mi;
        b.jx = a.jx;
        try {
          nx = b.run();
        } catch (vector<Job> &j) {
          // Rank test only: johnson_level.h throws the opened view when FIXC is set, which needs -DTOY.
          pf.clear();
          for (auto &x : j)
            if (x.kind == "msg" || x.kind == "col" || x.kind == "shut")
              pf.insert(pf.end(), x.data.begin(), x.data.end());
          for (auto &s : ch.seg)
            if (s.lab == "L0.jfold") pf.insert(pf.end(), s.d.b.begin(), s.d.b.end());
          return 1;
        }
      } else
        nx = Layer(ch, pp, y, *C, ct, tm).run();
      if (FIXC) {
        // Rank test only (-DTOY): hand back the prover's opened view in place of a proof.
        Bits o;
        for (auto &j : nx.jobs)
          if (j.kind == "msg")
            for (size_t i = 0; i < j.bits; i += 128) o.put(j.data[i / 8], 4);
          else
            o.putb(&j.data[0], j.bits);
        for (auto &s : ch.seg)
          if (s.lab == "L0.ring" || s.lab == "L0.operand") o.putb(&s.d.b[0], s.d.n);
        pf = o.b;
        hit_ = o.n;
        return 1;
      }
      if (y + 1 < pp.ly.size()) {
        C = make_unique<KBatch>(pp.g.I("R"), pp.ly[y + 1].V("sch"), move(nx.jobs), move(nx.extra), P,
                                pp.ly[y + 1].I("ht", 0));
        if (auto &b = (KBatch &)*C; ct.mode == 8 && b.ht)
          b.w[ct.r64() % b.N * b.C * 25 + 24 - ct.dl] ^= 1ULL << ct.r64() % 64, ct.hit = "plane";
        if (ct.mode == 2 && ct.dl % (pp.ly.size() - 1) == y) C->w[ct.r64() % (C->W / 64)] ^= 1ULL << ct.r64() % 64;
      }
    }
    auto r = ch.finish();
    if (P) pf = r;
  } catch (Reject &r) {
    why = r.why;
  }
  omp_set_num_threads(nt);
  hit_ = ch.hit + ct.hit.size();
  if (char *s = getenv("ROUNDS"); s && !P) {
    ofstream g(s);
    for (auto &r : ch.log) g << r.kind << " " << r.lgerr << " " << r.thr << "\n";
  }
  static map<string, double> lo;
  if (!P && getenv("MIN"))
    for (auto &t : tm) t.second = lo.emplace(t).first->second = min(t.second, lo.emplace(t).first->second);
  if (lgv) {
    printf("  %s %s %.3f s, grinding %.3f s 2^%.2f, other G 2^%.2f, Keccak 2^%.2f\n", P ? "P" : "V", why ? why : "ok",
           now() - t0, ch.tgrind, log2(ch.cgrind + 1), log2(cntG + 1), log2(cntKec + 1));
    for (auto &t : tm)
      if (t.second > .0003) printf(" %s %.1f", t.first.c_str(), 1e3 * t.second);
    puts("");
    if (P) {
      map<string, size_t> b;
      ofstream g("last.rounds");
      for (auto &s : ch.seg) b[s.lab] += s.d.n;
      for (auto &s : b) printf(" %s %.1f", s.first.c_str(), s.second / 8.);
      puts("");
      for (auto &r : ch.log) g << r.kind << " " << r.lgerr << " " << r.thr << "\n";
    }
  }
  return !why;
}
#include <sys/mman.h>
#include <unistd.h>
int main(int c, char **v) {
  if (c > 1 && *v[1] == 115) {
    if (c < 6 || strcmp(v[3], "-") && c < 7) return 5;
    clearenv();
    if (c > 6)
      setenv("SECRET", v[6], 1);
    else
      setenv("VT", v[5], 1);
    if (c > 7) setenv("FM", v[7], 1);
  }
  double t0 = now();
  mallopt(M_MMAP_MAX, 0);
  mallopt(M_TRIM_THRESHOLD, -1);
  mallopt(M_ARENA_MAX, 1);
  if (getenv("LG")) lgv = 1;
  if (getenv("TABLE")) tb = rd(getenv("TABLE"));
  if (*v[1] == 'h') return nt_fmt(v[2], atoi(v[3]), v[4], v[5]), 0;
  if (*v[1] == 't') return nt_load(v[2], v[3], 0, atoi(v[4])), 0;
  if (*v[1] == 'a') {
    nx_load(v[2], v[3], v[3]);
    BV O = rd(v[3]), a(O.begin() + 720, O.end());
    O.resize(720);
    auto vi = [&](u64 x) {
      for (; x > 127; x >>= 7) O.push_back(x | 128);
      O.push_back(x);
    };
    long n = a.size(), l0 = 0;
    vi(n);
    a.resize(n + 8);
    vector<int> hd(1 << 22, -1), nx(n);
    auto hs = [&](long i) { return (*(u64 *)&a[i] << 24) * 0x9E3779B97F4A7C15ul >> 42; };
    for (long i = 0; i <= n;) {
      long bl = 0, bd = 0;
      if (i < n)
        for (long j = hd[hs(i)], k = 0; j >= 0 && k < 24; j = nx[j], k++) {
          long l = 0;
          while (i + l < n && a[j + l] == a[i + l]) l++;
          if (l > bl) bl = l, bd = i - j;
        }
      if (bl < 6 && i < n)
        bl = 1;
      else {
        vi(i - l0);
        O.insert(O.end(), &a[l0], &a[i]);
        if (i == n) break;
        vi(bl);
        vi(bd);
        l0 = i + bl;
      }
      for (; bl--; i++) nx[i] = hd[hs(i)], hd[hs(i)] = i;
    }
    wr(v[3], O);
    return 0;
  } // appends the tables, packs the body
  if (*v[1] == 'm') {
    BV o(512, 0);
    u64 h[64] = {0x6567616d692d7062, (u64)atol(v[3]), (u64)atol(v[4]), (u64)atol(v[5])};
    for (int i = 6; i < c; i++) {
      BV b = rd(v[i]);
      if (i - 6 < 2 * h[3] && i & 1) {
        Params p(string(b.begin(), b.end()));
        h[5] = p.g.I("R");
        h[6] = p.ly.at(0).I("zk", 0);
        h[7] = p.ly.size();
        if (!getenv("RAW")) try {
            auto s = canon(p);
            b.assign(s.begin(), s.end());
          } catch (Reject &r) {
            puts(r.why);
            return 4;
          }
      }
      if (i - 6 < 2 * h[3])
        h[2 + i] = b.size();
      else {
        u64 t[4] = {0, 0, 0, b.size()};
        strncpy((char *)t, v[i], 24);
        o.insert(o.end(), (u8 *)t, (u8 *)(t + 4));
        h[4] += 32 + b.size();
      }
      o.insert(o.end(), b.begin(), b.end());
    }
    memcpy(&o[0], h, 512);
    wr(v[2], o);
  }
  unique_ptr<Img> ip;
  try {
    ip = make_unique<Img>(v[2]);
  } catch (Reject &r) {
    puts(r.why);
    return 4;
  }
  Img &im = *ip;
  char fd[65];
  for (int i = 0; i < 32; i++) sprintf(fd + 2 * i, "%02x", ((u8 *)im.fd)[i]);
  if (*v[1] == 'e') {
    long d = 0;
    for (int i = 0; i < im.nf; i++) {
      auto &q = *im.f[im.pick(64 * im.f[i].room, im.f[i].k)].q;
      string s = v[4] + (i ? to_string(1 << i) : "") + ".pg";
      void *a[] = {q.H,     &q.eo[0], &q.en[0], &q.view[0], &q.coef[0],   &q.ro[0], &q.A[0],
                   &q.B[0], &q.rc[0], &q.cl[0], &q.ct[0],   (void *)q.mg, &s[0]};
      d += q.node != 1 || nx_eq(v[3], a);
    }
    printf("formats that differ from the client program: %ld\n", d);
    return d;
  }
  if (*v[1] == 'm' || *v[1] == 'i') {
    try {
      for (int i = 0; i < im.nf; i++) im.pick(8 * im.f[0].np * im.f[i].room, im.f[i].k);
    } catch (Reject &r) {
      puts(r.why);
      return 4;
    }
    printf("%s %zu\n", fd, im.b.size());
    if (*v[1] == 'i')
      for (int i = 0; i < im.nf; i++) {
        auto &y = im.f[i];
        printf("format %d kind %c room %u batches %u lb %u la %u words %u child ", i, y.p[3], y.room,
               y.p[3] == 51 ? y.kc : y.k, y.lb, y.la, y.q->H[2]);
        for (int j = 0; j < 32; j++) printf("%02x", ((u8 *)y.q->cfd)[j]);
        for (auto &e : y.er) printf(" %.3f %.3f %.3f", e[0], e[1], e[2]);
        printf("\n%s", canon(Params(y.par)).c_str());
      }
    return 0;
  } // every format is loaded and certified; the text is printed from the parsed values
  if (*v[1] == 'v') {
    if (strcmp(fd, v[3])) {
      puts("image differs from the pin");
      return 4;
    }
    double t1 = now();
    BV l = rd(v[4]), pf = rd(v[5]);
    if (getenv("TBS")) tb = rd((string(v[4]) + ".tb").c_str());
    int g = lgv;
    lgv = 0;
    bool ok = run(im, l, pf, 0);
    double t2 = now(), w = 1e9, u = 0;
    int n = c > 6 ? atoi(v[6]) : 0;
    for (int i = 0; i < n; i++) {
      lgv = g && i == n - 1;
      double x = now();
      run(im, l, pf, 0);
      x = now() - x;
      w = min(w, x);
      u += x / n;
    }
    printf(
        "%s items %zu bytes %zu | image and FD %.1f ms, first check (decodes the format) %.1f, warm mean %.1f min %.1f\n",
        ok ? "accept" : why, l.size() / 32, pf.size(), 1e3 * (t1 - t0), 1e3 * (t2 - t1), 1e3 * u, 1e3 * w);
    return !ok;
  }
  BV &in = in_, l, pf;
  Pre *q = 0;
  if (getenv("SECRET")) memcpy(sec_, &rd(getenv("SECRET")).at(31) - 31, 32);
  for (int i = 0; i < im.nf; i++)
    if (count(sec_, sec_ + 8, 0) > 7 && (((u64 *)&im.b[0])[6] || im.f[i].p[3] > 52) && strcmp(v[3], "-")) {
      puts("a masked format needs SECRET (32 B file)");
      return 5;
    }
  auto ld = [&](const char *a, const char *b) {
    in = rd(a);
    l = rd(b);
    if (getenv("TBS")) tb = rd((string(b) + ".tb").c_str());
    int i = im.pick(l.size());
    q = &*im.f[i].q;
    if (q->cy && q->ops.empty())
      for (auto y : {&q->ops, &q->cy->mp}) {
        BV o = rd((string(v[3]) + (y == &q->ops ? ".ops" : ".map")).c_str());
        y->assign((u32 *)&o[0], (u32 *)&o[0] + o.size() / 4);
      }
    if (q->cy && in.size() != 666688 + 8 * q->cy->na) throw Reject{"length of the child"};
    if (q->top) {
      static int fm = i;
      if (fm != i) throw runtime_error("the inner-top route closes one format a process");
      if (q->ops.empty()) q->ops = {0}, nt_load(getenv("FM"), (v[3] + to_string(i)).c_str(), (u8 *)q->cfd, 0);
      if (in.size() % nt_len() || in.size() / nt_len() - 1 >= q->H[15]) throw Reject{"length of the batches"};
      return;
    }
    if (q->node) {
      if (q->ops.empty())
        q->ops = {0}, q->np_ = nx_load(getenv("FM"), (v[3] + (i ? to_string(1 << i) : "")).c_str(), 0);
      if (!q->cy)
        for (size_t r = runs(l.size() / 64), z = in.size() / r; r < q->H[15]; r++)
          in.insert(in.end(), z, 0), memcpy(&in[r * z], &in[0], z);
      return;
    }
    if (q->ops.empty()) {
      BV o = rd(im.nf > 1 ? (v[3] + to_string(i)).c_str() : v[3]);
      q->ops.assign((u32 *)&o[0], (u32 *)&o[0] + o.size() / 4);
    }
    if (size_t N = 1 << q->H[12], B = q->H[11] - 2 * N, Z = B - 66 * N, m = in.size() / B;
        q->sh && m * B == in.size() && m - 1 < q->kc) {
      map<string, vector<u16>> li;
      map<string, u16> an;
      for (size_t j = 0; j < l.size() / 64; j++) li[string(&l[64 * j], &l[64 * j] + 64)].push_back(j);
      for (size_t j = 0; j < tb.size() / 32; j++) an[string(&tb[32 * j], &tb[32 * j] + 32)] = j;
      BV o;
      for (size_t y = 0; y < q->kc; y++) {
        u8 *p = &in[y < m ? y * B : 0];
        o.insert(o.end(), p, p + Z);
        for (size_t c = 0; c < N; c++) {
          o.insert(o.end(), p + Z + 66 * c, p + Z + 66 * c + 64);
          if (c % 8) continue;
          u16 x[16] = {};
          for (int e = 0; e < 8 && y < m; e++) {
            u8 *d = p + Z + 66 * (c + e), *s = p + 64 * (c + e) + 32;
            auto a = an.find(string(d + 32, d + 64));
            auto t = li.find(string(d, d + 32) + string(s, s + 32));
            if (a != an.end() && t != li.end() && t->second.size())
              x[e] = a->second | 1 << 15, x[8 + e] = t->second.back(), t->second.pop_back();
          }
          o.insert(o.end(), (u8 *)x, (u8 *)x + 32);
        }
      }
      in = o;
    } // a listed cell takes the last free slot that holds both its words
    if (in.size() != q->kc * q->H[11] + (q->H[14] ? 0 : 8 * q->H[13] << q->H[12])) throw Reject{"length of the child"};
    in.erase(in.begin(), in.begin() + (q->H[14] ? 0 : 8 * q->H[13] << q->H[12]));
  };
  const F *ws;
  auto wit = [&](long cw = -1, F cd = 0, int ct = 0) {
    if (q->node) {
      if (!q->top)
        if (!q->cy && !q->mg && q->sg[8] != 3) {
          auto o = pubs(l, *q, 0);
          for (size_t k = 0, K = q->H[15]; k < K - keep_; k++)
            memcpy(&in.at(in.size() / K * k + 31) - 31, &o[k ? 41 + 2 * k : 33], 32);
        }
      u32 k[16], m[22] = {};
      memcpy(m, sec_, 32);
      m[9] = try_++;
      m[10] = 1;
      if (getrandom(k, 32, 0) != 32) exit(9);
      GL = 1;
      g1(TG2(10, 0, 0, 1, 0), k, m, 88, k);
      Xof x;
      memcpy(x.key, k, 32);
      memset(x.m, 0, 96);
      memcpy(x.m, im.fd[1], 32);
      gtree(12, &in[0], in.size(), x.m + 8);
      if (q->top) memcpy(x.m + 16, &pubs(l, *q, 0)[13], 24);
      x.len = 10;
      F s[2] = {x.get<F>(), x.get<F>()}; // salt of the suffix: same rule as the masks
      if (q->top) {
        BV y = l;
        y.insert(y.end(), tb.begin(), tb.end());
        F h[6];
        memcpy(h, &pubs(l, *q, 0)[13], 32);
        long e;
        do {
          for (int i = 2; i < 6; i++) h[i] = x.get<F>();
          ws = (F *)nt_wit(&y[0], l.size() / 64, tb.size() / 32, &in[0], in.size() / nt_len(), (u8 *)h, &e,
                           ct ? ct : ctd, cw, cd ? cd : x.get<F>());
        } while (!ws && e == -99);
        if (!ws) return printf(e < 0 ? "batch %ld fails\n" : "item %ld is not held\n", e < 0 ? -1 - e : e), 1L;
        memcpy(sdP, ws + 17, 176);
        return q->run(0, &pubs(l, *q)[0], -1, 0, ws);
      }
      if (q->cy) {
        if (!q->npad) s[0] = s[1] = 0;
        BV y = q->cy->wit(in, s, sdP, ct, cd);
        if (getenv("VERB")) printf("decide %d, input %zu of %u\n", q->cy->dec, y.size(), q->H[11]);
        return y.size() != q->H[11] ? 1L : q->run(&y[0], &pubs(l, *q)[0], cw, cd);
      }
      ws = (F *)nx_wit(q->np_, &in[0], in.size(), (u8 *)s, ct, cw, cd);
      if (!ws) return 1L;
      memcpy(sdP, ws + 35, 128);
      return q->run(0, &pubs(l, *q)[0], -1, 0, ws);
    }
    return q->run(&in[0], &pubs(l, *q)[0], cw, cd);
  };
#include "server.h"
  if (*v[1] == 'p') {
    double s[4] = {}, mn = 1e9, mx = 0;
    int n = 0, ok = 0;
    for (int i = 5 - 2 * (getenv("WARM") && *getenv("WARM")); i + 1 < c; i += 2) {
      ld(v[max(i, 5)], v[max(i, 5) + 1]);
      double b = cpu(), e0 = now(), e = 0;
      if (wit()) {
        puts("batch refused");
        return 1;
      }
      double y = cpu() - b;
      int g = lgv;
      lgv = g && i + 3 > c;
      att = !!getenv("SALT");
      double w, b0 = b;
      int k = 0;
      for (int u = 0; !k; att += !q->npad) {
        if (++u > 16) return 9;
        if (!run(im, l, pf, 1)) continue;
        b = cpu() - b0;
        w = now();
        e = w - e0;
        k = run(im, l, pf, 0);
        w = now() - w;
      }
      lgv = g;
      printf("%s items %zu bytes %zu elapsed %.2f s core-s %.1f (rows %.3f) accept %d check %.1f ms%s\n", v[max(i, 5)],
             l.size() / 32, pf.size(), e, b, y, k, 1e3 * w, i < 5 ? " (cold, not in the mean)" : "");
      fflush(stdout);
      if (!k) return 8;
      if (i < 5) continue;
      wr(string(v[4]) + "." + to_string(n++), pf);
      ok += k;
      s[0] += pf.size();
      s[1] += b;
      s[2] += w;
      s[3] += e;
      mn = min(mn, 1. * pf.size());
      mx = max(mx, 1. * pf.size());
    }
    rusage r;
    getrusage(0, &r);
    printf("MEAN n %d G %s bytes %.0f [%.0f %.0f] elapsed %.2f s core-s %.1f check %.1f ms accepted %d peak %.1f GB\n", n,
           RHO, s[0] / n, mn, mx, s[3] / n, s[1] / n, 1e3 * s[2] / n, ok, r.ru_maxrss / 1e6);
    return 0;
  }
#include "cheats.h"
}
