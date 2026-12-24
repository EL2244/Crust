// ranked merge: B on a batch, M on two nodes of one format. H = kh_it. Statement of a node: H(ch(list), anc)
#include "child_pads.h"
#include "item_hashes.h"
static LV SP;
static L2 AN;
// a = anc (bit b0 + SPD of w clear) or a leaf of sp (set)
static void near(const L *a, const L &w, int b0) {
  L2 r = kh_up({a[0], a[1]}, w, b0);
  L p = bit(w, b0 + SPD);
  R(j, 2) CK(31, {{p, r[j] + SP[j]}}, 0);
  R(j, 2) CK(32, {{p + 1, a[j] + AN[j]}}, 0);
}
static void push(L2 &o, const L &t, const L *x) {
  L2 h = kh_it(&o[0], x);
  R(j, 2) o[j] = dot({{t, h[j] + o[j]}}, o[j]);
}
static void ranked(char **v) {
  u32 tg[49];
  if (fread(tg, 4, 49, fopen(v[4], "rb")) < 49) abort();
  kh_init(tg);
  int k = *v[1];
  fm_load(&f1, v[2]);
  TY.k = k;
  ty_of(TY.c + TY.n++, &f1);
  TY.z[0] = DEL + 1;
  L2 o;
  L z;
  if (k == 'm') { // the wrap's program, which is also the check outside circuits
    Vf a(f1);
    a.run();
    out2(a.D);
  } else if (k == 'B') {
    Vk a(f1, f1.sh);
    a.run();
    long n = TY.par = 8 << f1.g, w = f1.ns / n;
    sec = "lift";
    AN = kh_an(SP);
    if (DEL == 30) AN = {in(), in()};
    LV b;
    R(i, n / 128) b.push_back(in());
    sec = "slots";
    R(i, n) {
      if (i % 8 == 0) z = in();
      L d[2], x[2], t = bit(b[i / 128], i % 128);
      d[0] = in();
      d[1] = in();
      x[0] = in();
      x[1] = in();
      near(x, z, 16 * (i % 8));
      L2 y = kh_it(d, x);
      R(j, 2) CK(34, {{t, y[j] + a.S[w * i + j]}}, 0);
      if (w > 2)
        y = kh_it(d, &a.S[w * i + 2]);
      else
        y = {d[0], d[1]};
      if (DEL == 33) y = {in(), in()};
      push(o, t, &y[0]);
    }
    out2(kh_it(&o[0], &AN[0]));
    array<u32, 8> q;
    R(i, 8) q[i] = fac(i, {1, 0});
    defer(0, q);
  } else {
    long n = TY.par = 2 * f1.P[0]->ty->par;
    sec = "lift";
    AN = kh_an(SP);
    if (DEL == 30) AN = {in(), in()};
    L2 s[2];
    R(j, 2) {
      sec = "lift";
      L x[4];
      R(i, 4) x[i] = in();
      z = in();
      near(x + 2, z, 0);
      L2 y = kh_it(x, x + 2);
      if (DEL == 35) y = {in(), in()};
      Vf a(f1);
      long c0 = CL_.size();
      a.run({y[0], y[1]});
      for (long m = CL_.size() - c0; m & m - 1; m++) defer(0, a.FL[2]);
      s[j] = {x[0], x[1]};
    }
    sec = "steps";
    L f = 1;
    R(i, n) {
      if (i % 32 == 0) z = in();
      L x[4], u = bit(z, 4 * (i % 32)), w = bit(z, 4 * (i % 32) + 1), t = bit(z, 4 * (i % 32) + 2), e = u + w;
      R(j, 4) x[j] = in();
      L2 h = kh_it(x, x + 2);
      R(j, 2) CK(36, {{u, h[j] + s[0][j]}}, 0);
      R(j, 2) CK(37, {{w, h[j] + s[1][j]}}, 0);
      if (i) CK(38, {{e, f + 1}}, 0);
      CK(39, {{t, e + 1}}, 0);
      R(j, 2) s[1][j] = cm(s[0][j] + s[1][j] + h[j]);
      s[0] = {x[0], x[1]};
      f = e;
      push(o, t, x + 2);
    }
    out2(kh_it(&o[0], &AN[0]));
  }
  ty_set(&TY);
  pads();
  R(i, TMAX) LOW[i] = f1.low[i];
  memcpy(CFD, f1.fd, 32);
  {
    Pg q = {};
    q.ty = &TY;
    memcpy(q.pad + 4, CFD, 32);
    ty_walk(&q, LOW);
  }
  finish(v[3], 9, k == 'B' ? 33 : f1.rank + 1);
}
