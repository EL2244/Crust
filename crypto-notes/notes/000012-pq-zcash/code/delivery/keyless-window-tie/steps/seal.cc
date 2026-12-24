// seal shapes shape dir programs [check]
// Builds the hints and proves the links, draws the challenges of the product test, and writes the common words into the
// runs' inputs. With "check" it proves nothing: it takes random points for the links, runs B, O, X, TW and TN in the
// interpreter, and makes the tests that M, Z and F make on what they export.
#include <string>
#include <fcntl.h>
#include <unistd.h>
#include "../hash/native.h"
#include "../hash/tables.h"
#include "../hash/clear.h"
#include "../hash/common_words.h"
#include "../hash/challenges.h"
#include <omp.h>
#include "f127.h"
#include "../link/prover.h"
#include "slices.h"
#include "statement.h"
extern "C" {
extern int tr_gx;
#include "programs.h"
long gk_run(const Pg *, const u8 *, F *, F *, long, F *, long);
void *gk_px(const Pg *);
}
static LV eq(const L *r, int n) {
  LV o{1};
  R(b, n) { long m = o.size(); o.resize(2 * m); R(i, m) o[m + i] = o[i] * r[b], o[i] += o[m + i]; }
  return o;
}
static void save(const string &n, const void *p, long z) {
  FILE *f = fopen(n.c_str(), "wb");
  fwrite(p, 1, z, f), fclose(f);
}
int main(int c_, char **v) {
  f_init(), g_init(), gadgets_init(), shape_load(v[1], v[2]);
  string d = v[3], pg = v[4];
  Clear c;
  c.io(fopen((d + "/clear").c_str(), "rb"), 0);
  keys(c);
  long z;
  LV pt[3][2], inner[3][2]; // the points, and those that the runs are given
  auto is = [](const char *s) { return getenv("FAULT") && !strcmp(getenv("FAULT"), s); };
  LV words[3][2], sent, hd;
  u8 *q = mapped(pg + "/record", &z, 0);
  if (q) memcpy(&RECORD, q, 32);
  R(t, 3) R(s, SH.t[t].slices) {
    if (c_ > 5) { R(i, point(SH.t[t])) pt[t][s].push_back(oracle("test point", &i, 8).a + 3 * t + s); inner[t][s] = pt[t][s]; continue; }
    Slice sl = slice_at(c, t, s);
    Layout Y(sl);
    link_fd(t, g_fd), g_rank = 1, tr_gx = 0;
    static u32 hint[8 * 2048];
    static u8 *pf = (u8 *)huge(4 << 20);
    double t0 = cpu_s();
    FAULT = getenv("LINKFAULT") && t == WORDS ? atoi(getenv("LINKFAULT")) : 0; // tests
    u8 *rows = mapped(d + "/" + TABLE[t], &z, 0);
    Y.s.held = z / sl.L;
    vector<u8> other; // tests: a link on another table, or on more rows
    bool moved = t == WORDS && (is("point") || is("inner-point")), changed = moved || t && is(t == WORDS ? "table" : "tags-table");
    if (changed) other.assign(rows, rows + z), other[3 * sl.L] ^= 1;
    if (!t && is("link-rows")) other.assign(rows, rows + z), other.resize(z + 32 * sl.L), Y.s.R += 32;
    LinkProver P(Y);
    long n = P.run(other.size() ? &other[0] : rows, hint, [&](u32 *h, F *o) { W x = linkdigest(c, t, s, h); memcpy(o, &x, 32), memcpy(pf, o, 48); },
                   pf + 48, (4 << 20) - 48, 2);
    string id = to_string(t) + to_string(s);
    save(d + "/link" + id, pf, n + 48), save(d + "/hints" + id, hint, hintbytes(t));
    LV w((L *)&P.points[0], (L *)&P.points[0] + Y.points());
    sent.insert(sent.end(), w.begin(), w.end());
    w.resize(Y.points() + Y.values());
    lb_open(&sl, 0, 1);
    wallet_values(Y, hint, (F *)&w[0], (F *)&w[Y.points()]);
    lb_close();
    L2 h = chain(cFOLD, w);
    words[t][s] = {((L *)pf)[0], ((L *)pf)[1], h[0], h[1]};
    hd.insert(hd.end(), (L *)pf, (L *)pf + 2);
    pt[t][s] = LV((L *)&P.export_point[0], (L *)&P.export_point[0] + point(SH.t[t]));
    inner[t][s] = pt[t][s];
    if (moved) { // the point at which the true table has the link's value
      LV &p = is("point") ? pt[t][s] : inner[t][s];
      L y[2], &x = is("point") ? p.back() : p[0];
      R(j, 2) { x = (int)j; LV e = eq(&p[0], p.size()); R(i, e.size()) y[j] += e[i] * L(((u128 *)rows)[i]); }
      x = (y[0] + fu(P.export_value)) * inv0((y[0] + y[1]).v);
    }
    printf("link %s %ld: %ld bytes, %.1f processor seconds\n", TABLE[t], s, n, cpu_s() - t0);
  }
  Digests p = digests(c, chain(cFOLD, hd));
  W sd = seed(c, p, RECORD);
  u64 nonce = 0;
  while (ground(sd, nonce) == is("no-grind")) nonce++;
  challenges(sd, nonce);
  if (c_ < 6) { // the words that M and F read besides their children, and the start of the tie
    LV aux;
    statement(c, p, words, &aux);
    save(d + "/F.aux", &aux[0], 16 * aux.size());
    R(t, 2) {
      LV x;
      R(s, SH.t[t].slices) x.insert(x.end(), pt[t][s].begin(), pt[t][s].end());
      save(d + "/M.aux" + to_string(t), &x[0], 16 * x.size());
    }
    LV dg((L *)&p, (L *)&p.hints); // for wallets that read only Words
    R(t, 3) R(s, SH.t[t].slices) dg.insert(dg.end(), words[t][s].begin(), words[t][s].end());
    save(d + "/digests", &dg[0], 16 * dg.size());
    sent.insert(sent.begin(), (u128)nonce);
    save(d + "/tie.head", &sent[0], 16 * sent.size());
  }
  const char *N[6] = {"B0", "O", "X", "TW", "TN", "B1"};
  L prod[2] = {ends(c, p, EMIT), ends(c, p, TAKE) * surplusproduct(c)};
  LV lists, other;
  long bad = 0, shares = 1, caps = 1, laps = 1, filter = 1;
  for (int j : {0, 5, 1, 2, 3, 4}) {
    if (j == 5 && SH.parts < 2) continue;
    int t = j == 5 ? -1 : j - 2, g = t < 0 ? SH.g[j == 1] : SH.t[t].lgR - SH.t[t].a, nc = common(t), ne = exports(t);
    LV cw{GA, D1, D2, D3};
    if (t < 0) cw.insert(cw.end(), {KW[0] + (j == 5 && is("keys")), KW[1], KN[0], KN[1], HE});
    else R(s, SH.t[t].slices) cw.insert(cw.end(), &inner[t][s][0], &inner[t][s][0] + inside(SH.t[t]));
    u8 *x = mapped(d + "/" + N[j] + ".in", &z, 1);
    z >>= g;
    R(k, 1 << g) memcpy(x + k * z, &cw[0], 16 * nc);
    if (c_ < 6) continue;
    Pg *P = pg_load((pg + "/" + (j % 5 ? N[j] : "B") + ".pg").c_str());
    if (P->nin != z || P->npub != 1 + nc + ne) return puts("program and inputs differ"), 1;
    gk_px(P);
    LV o(ne << g);
#pragma omp parallel for schedule(dynamic) reduction(+ : bad)
    R(k, 1 << g) {
      F *w = (F *)aligned_alloc(64, 16L * (P->nword + P->nform + 8 & -4));
      bad += gk_run(P, x + k * z, w, w + P->nword, -1, 0, -1);
      R(i, P->nword) if ((P->loc[i] & 4095) > 52 + nc) o[k * ne + (P->loc[i] & 4095) - 53 - nc] = fu(w[i]);
      free(w);
    }
    if (t < 0) { LV &l = j == 1 ? other : lists; R(k, 1 << g) l.insert(l.end(), &o[3 * k], &o[3 * k + 2]), prod[EMIT] = prod[EMIT] * o[3 * k + 2]; continue; }
    const Table &T = SH.t[t];
    int sl = T.slices, sw = slicew(T), lw = lgc(sw), m = max(0, T.d - T.a);
    LV cap, fl;
    u128 *rw = (u128 *)mapped(d + "/" + TABLE[t], &z, 0);
    R(k, 1 << g) {
      L *y = &o[k * ne], live = t == WORDS ? L(1) : y[4 + sl];
      bad += y[0].v != k || live.v != (k << T.a < c.R[t]);
      prod[TAKE] = prod[TAKE] * y[1];
      if (k % (1 << m) == 0) cap.push_back(live * y[2]), cap.push_back(live * y[3]);
      else if (live.v) caps &= y[2].v == cap.end()[-2].v && y[3].v == cap.back().v;
      if (t != WORDS) (t ? fl : lists).insert((t ? fl : lists).end(), y + 5 + sl, y + 7 + sl);
      if (t == TAGS) laps &= y[8 + sl].v == (k + 1 < 1 << g ? y[ne + 7 + sl].v : 0);
    }
    L2 h = chain(cFOLD, cap);
    caps &= h[0].v == p.cap[t][0].v && h[1].v == p.cap[t][1].v;
    if (t == TAGS) h = chain(cFOLD, fl), filter &= h[0].v == p.filter[0].v && h[1].v == p.filter[1].v;
    R(s, sl) { // the export of a true link
      LV e = eq(&pt[t][s][0], lw), r = eq(&pt[t][s][lw], T.lgR);
      L a, b;
      LV u = eq(&pt[t][s][lw + T.a], g);
      R(k, 1 << g) a += u[k] * o[k * ne + 4 + s];
      LV part(c.R[t]);
#pragma omp parallel for
      R(i, c.R[t]) { L y; R(w, sw) y += e[w] * L(rw[i * T.words + s * sw + w]); part[i] = y * r[i]; }
      for (L y : part) b += y;
      shares &= a.v == b.v;
    }
  }
  if (c_ < 6) return 0;
  L2 h = chain(cFOLD, lists), h2 = chain(cFOLD, other);
  h = chain(cFOLD, {h[0], h[1], h2[0], h2[1]});
  int li = h[0].v == c.lists.a && h[1].v == c.lists.b, pr = prod[0].v == prod[1].v, ok = !bad && li && pr && shares && caps && laps && filter;
  printf("%s%s%s%s%s%s%s%s\n", ok ? "accepted" : "refused by", bad ? " constraints" : "", li ? "" : " lists", pr ? "" : " product",
         shares ? "" : " shares", caps ? "" : " caps", laps ? "" : " overlaps", filter ? "" : " filter");
  return !ok;
}
