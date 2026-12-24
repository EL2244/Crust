// anneal SEED STEPS TOP wM wS T0 T1: simulated annealing over plans for the table P, 3P, .., TOP P over one denominator.
// A plan says how each multiple is made (c + j, c - j or 2 c) and in which round. STEPS is in millions of plans tried,
// wM and wS price a multiplication and a squaring, T0 and T1 are the first and last temperature. Prints the best plan.
// The count is an estimate: it takes the factor for a lift over several rounds from the product that makes Z.
#include <bits/stdc++.h>
using namespace std;
mt19937_64 rng;
static inline int R(int n) { return (int)((rng() >> 33) % n); }
static inline double rd() { return (rng() >> 11) * (1.0 / 9007199254740992.0); }
int MAXO = 31, MX = 48;
double wM = 1, wS = 1;
// t: 1 = c + j, 2 = c - j, 3 = 2 c; lv: rounds of delay. w breaks ties in the choice of the operand whose 2y is kept.
struct Der {
  signed char t, c, j, lv;
};
struct Sol {
  Der d[128];
  signed char w[128];
};
struct Res {
  double cost;
  int rounds, m, s;
  string txt;
};
bool eval(const Sol &s, Res &res, bool txt = false) {
  // the multiples that the table needs, and the round of each
  char need[128] = {0};
  int st[256], sp = 0;
  for (int v = 1; v <= MAXO; v += 2) {
    need[v] = 1;
    st[sp++] = v;
  }
  while (sp) {
    int v = st[--sp];
    if (v <= 2) continue;
    const Der &d = s.d[v];
    int ps[2] = {d.c, d.t == 3 ? d.c : d.j};
    for (int p : ps)
      if (!need[p]) {
        need[p] = 1;
        st[sp++] = p;
      }
  }
  need[2] = 1;
  int lev[128];
  memset(lev, -1, sizeof lev);
  lev[1] = lev[2] = 0;
  char mk[128] = {0};
  int stk[256];
  for (int v0 = 1; v0 < 128; v0++)
    if (need[v0] && lev[v0] < 0) {
      sp = 0;
      stk[sp++] = v0;
      while (sp) {
        int v = stk[sp - 1];
        const Der &d = s.d[v];
        int a = d.c, b = d.t == 3 ? d.c : d.j;
        if (lev[a] < 0 || lev[b] < 0) {
          if (mk[v] == 2) return false;
          mk[v]++;
          if (mk[v] > 2) return false;
          if (lev[a] < 0) {
            if (mk[a]) return false;
            stk[sp++] = a;
          } else {
            if (mk[b]) return false;
            stk[sp++] = b;
          }
          if (sp > 200) return false;
          continue;
        }
        lev[v] = max(lev[a], lev[b]) + 1 + d.lv;
        mk[v] = 0;
        sp--;
      }
    }
  int ml = 0;
  for (int v = 1; v < 128; v++)
    if (need[v]) ml = max(ml, lev[v]);
  if (ml > 16) return false;
  int real[20], rounds = 0;
  {
    bool u[20] = {0};
    for (int v = 3; v < 128; v++)
      if (need[v]) u[lev[v]] = 1;
    for (int r = 1; r <= ml; r++) { real[r] = u[r] ? ++rounds : rounds; }
    real[0] = 0;
  }
  for (int v = 1; v < 128; v++)
    if (need[v]) lev[v] = real[lev[v]];
  int last[128] = {0};
  for (int v = 3; v < 128; v++)
    if (need[v]) {
      const Der &d = s.d[v];
      last[d.c] = max(last[d.c], lev[v]);
      if (d.t != 3) last[d.j] = max(last[d.j], lev[v]);
    }
  for (int v = 1; v <= MAXO; v += 2) last[v] = 99;
  // P and 2P at one scale cost 2M + 4S; fx, fn: the round at whose scale X and 2Y of a multiple are held
  int M = 2, S = 4;
  int fx[128], fn[128];
  for (int i = 0; i < 128; i++) fx[i] = fn[i] = lev[i];
  static bool ix[20][20], in_[20][20];
  memset(ix, 0, sizeof ix);
  memset(in_, 0, sizeof in_);
  string out;
  bool single[20] = {0};
  bool cube1[20] = {0};
  auto bX = [&](int v, int f) {
    if (fx[v] < f) {
      M++;
      ix[fx[v]][f] = 1;
      fx[v] = f;
    }
  };
  auto bN = [&](int v, int f) {
    if (fn[v] < f) {
      M++;
      in_[fn[v]][f] = 1;
      fn[v] = f;
    }
  };
  for (int r = 1; r <= rounds; r++) {
    int dn[128][2], nd = 0, db[32], nb = 0, made[128], nm = 0;
    for (int v = 3; v < 128; v++)
      if (need[v] && lev[v] == r) {
        made[nm++] = v;
        const Der &d = s.d[v];
        if (d.t == 3) {
          db[nb++] = d.c;
        } else {
          int a = max(d.c, d.j), b = min(d.c, d.j);
          bool f = false;
          for (int i = 0; i < nd; i++)
            if (dn[i][0] == a && dn[i][1] == b) f = true;
          if (!f) {
            dn[nd][0] = a;
            dn[nd][1] = b;
            nd++;
          }
        }
      }
    // n denominators: 3n - 5 multiplications for their product and cofactors; operands are lifted to the round before
    int n = nd + nb, m = 0, q = 0;
    m += n == 1 ? 0 : n == 2 ? 1 : 3 * n - 5;
    bool Xn[128] = {0}, Nn[128] = {0};
    for (int i = 0; i < nd; i++)
      for (int k = 0; k < 2; k++) {
        int v = dn[i][k];
        bX(v, r - 1);
        bN(v, r - 1);
      }
    for (int i = 0; i < nb; i++) {
      bX(db[i], r - 1);
      bN(db[i], r - 1);
    }
    for (int i = 0; i < nb; i++) { Xn[db[i]] = Nn[db[i]] = 1; }
    bool cov[128] = {0};
    int left = 0;
    for (int i = 0; i < nd; i++) {
      Xn[dn[i][0]] = Xn[dn[i][1]] = 1;
      cov[i] = Nn[dn[i][0]] || Nn[dn[i][1]];
      if (!cov[i]) left++;
    }
    // each pair needs the 2y of one operand at the new scale: greedy cover
    while (left) {
      double c[128] = {0};
      for (int i = 0; i < nd; i++)
        if (!cov[i]) {
          c[dn[i][0]] += 1;
          c[dn[i][1]] += 1;
        }
      int b = -1;
      double bc = -1e9;
      for (int i = 0; i < nd; i++)
        if (!cov[i])
          for (int k = 0; k < 2; k++) {
            int v = dn[i][k];
            double z = c[v] + ((last[v] > r) ? 0.9 : 0) + s.w[v];
            if (z > bc) {
              bc = z;
              b = v;
            }
          }
      Nn[b] = 1;
      for (int i = 0; i < nd; i++)
        if (!cov[i] && (dn[i][0] == b || dn[i][1] == b)) {
          cov[i] = 1;
          left--;
        }
    }
    int nx = 0, nn = 0;
    for (int v = 1; v < 128; v++) {
      if (Xn[v]) {
        nx++;
        fx[v] = r;
      }
      if (Nn[v]) {
        nn++;
        fn[v] = r;
      }
    }
    // a lone doubling, a lone pair, or a wide round; the last multiplication of each is for Z
    if (n == 1 && nb == 1) {
      single[r] = 1;
      int c = db[0];
      q += 2;
      m += 1;
      m += nx - 1 + nn - 1;
      if (nn > 1) cube1[r] = 1;
      m += 1;
      q += 1;
      m += (c > 2 && s.d[c].t == 3 && lev[c] >= 1 && single[lev[c]] && lev[c] == r - 1) || c == 2 ? 1 : 2;
      m += 1;
    } else if (n == 1) {
      q += 1;
      m += nx + nn;
      m += nm;
      q += nm;
      m += 1;
    } else {
      q += 1;
      m += 1;
      m += nx + nn;
      for (int i = 0; i < nm; i++) {
        m += 2;
        q += 1;
        if (s.d[made[i]].t == 3) m += 2;
      }
      m += 1;
    }
    M += m;
    S += q;
    if (txt) {
      out += "round " + to_string(r) + ": ";
      for (int i = 0; i < nm; i++) {
        int v = made[i];
        const Der &d = s.d[v];
        out += to_string(v) +
               (d.t == 3 ? "=2*" + to_string(d.c) : "=" + to_string(d.c) + (d.t == 1 ? "+" : "-") + to_string(d.j)) + " ";
      }
      out += "| N kept ";
      for (int v = 1; v < 128; v++)
        if (Nn[v]) out += to_string(v) + " ";
      out += "| X ";
      for (int v = 1; v < 128; v++)
        if (Xn[v]) out += to_string(v) + " ";
      out += " n " + to_string(n) + " " + to_string(m) + "M+" + to_string(q) + "S\n";
    }
  }
  int m0 = M;
  for (int v = 1; v <= MAXO; v += 2) {
    bX(v, rounds);
    bN(v, rounds);
  }
  int mid = M;
  // a lift over several rounds needs the square of its factor, and the cube if a 2y is lifted; so does the cube of a lone
  // doubling
  {
    for (int a = 0; a < rounds; a++)
      for (int c = a + 1; c <= rounds; c++) {
        if (c == a + 1) {
          if (single[c] && (in_[a][c] || cube1[c])) M++;
          continue;
        }
        if (in_[a][c]) {
          M++;
          ix[a][c] = 1;
        }
      }
    for (int a = 0; a < rounds; a++)
      for (int c = a + 2; c <= rounds; c++)
        if (ix[a][c]) M++;
  }
  if (txt) out += "end " + to_string(mid - m0) + " + " + to_string(M - mid) + "\n";
  res.cost = M * wM + S * wS;
  res.rounds = rounds;
  res.m = M;
  res.s = S;
  res.txt = out;
  return true;
}
Der rder(int v) {
  for (int g = 0; g < 200; g++) {
    int t = 1 + R(3);
    Der d;
    d.t = t;
    d.lv = R(8) == 0 ? 1 : 0;
    if (t == 3) {
      if (v % 2) continue;
      d.c = v / 2;
      d.j = 0;
      return d;
    }
    if (t == 1) {
      int j = 1 + R(v - 1);
      int c = v - j;
      if (c == j) continue;
      d.c = max(c, j);
      d.j = min(c, j);
      return d;
    }
    d.j = 1 + R(30);
    if (v + d.j >= MX || v == 0) continue;
    d.c = v + d.j;
    if (d.c == 2 * d.j) continue;
    return d;
  }
  Der d;
  d.t = 1;
  d.c = v - 1;
  d.j = 1;
  d.lv = 0;
  return d;
}
int main(int c, char **v) {
  rng.seed(atoi(v[1]) * 77 + 1);
  double steps = atof(v[2]);
  MAXO = atoi(v[3]);
  wM = atof(v[4]);
  wS = atof(v[5]);
  double Ta = atof(v[6]), Tb = atof(v[7]);
  MX = min(110, MAXO + 20);
  long evals = 0;
  auto el = [&] { return evals * 1e-6; };
  Sol s0;
  memset(&s0, 0, sizeof s0);
  for (int i = 3; i < 128; i++) {
    if (i % 2)
      s0.d[i] = {1, (signed char)(i / 2 + 1), (signed char)(i / 2), 0};
    else
      s0.d[i] = {3, (signed char)(i / 2), 0, 0};
  }
  Res r;
  if (!eval(s0, r, true)) {
    printf("init bad\n");
    return 1;
  }
  double best = r.cost;
  Sol bs = s0;
  while (el() < steps) {
    Sol s = R(3) ? bs : s0;
    Res q;
    eval(s, q);
    double cur = q.cost;
    double t1 = el(), dur = steps / 12;
    while (el() - t1 < dur && el() < steps) {
      double T = Ta * pow(Tb / Ta, (el() - t1) / dur);
      for (int k = 0; k < 500; k++) {
        Sol n = s;
        int rr = R(30);
        if (rr == 0) {
          int cc = 4 + R(MX - 6);
          int span = 3 + 2 * R(8);
          for (int j = 1; j <= span && cc + j < MX; j++)
            if ((cc + j) & 1) {
              if (cc + j <= MAXO && cc != j && R(4)) n.d[cc + j] = {1, (signed char)max(cc, j), (signed char)min(cc, j), 0};
              if (cc - j > 2 && R(4)) n.d[cc - j] = {2, (signed char)cc, (signed char)j, 0};
            }
        } else if (rr == 1) { // shift a centre: all derivations from c to c+-2, same results
          int cc = 4 + 2 * R(MX / 2 - 4);
          int c2 = cc + (R(2) ? 2 : -2);
          for (int x = 3; x < MX; x++)
            if (n.d[x].t != 3 && n.d[x].c == cc) {
              int jj = x > c2 ? x - c2 : c2 - x;
              if (jj == 0 || jj == c2 || jj > 100) continue;
              if (x > c2)
                n.d[x] = {1, (signed char)max(c2, jj), (signed char)min(c2, jj), n.d[x].lv};
              else
                n.d[x] = {2, (signed char)c2, (signed char)jj, n.d[x].lv};
            }
        }
        int ch = rr < 2 ? R(2) : 1 + R(3);
        for (int z = 0; z < ch; z++) {
          int x = 3 + R(MX - 3);
          int kk = R(12);
          if (kk == 0)
            n.w[1 + R(MX - 1)] = R(4) - 1;
          else if (kk == 1)
            n.d[x].lv = R(3) ? 0 : 1;
          else
            n.d[x] = rder(x);
        }
        Res rn;
        evals++;
        if (!eval(n, rn)) continue;
        if (rn.cost <= cur || rd() < exp((cur - rn.cost) / T)) {
          s = n;
          cur = rn.cost;
          if (cur < best - 1e-9) {
            best = cur;
            bs = n;
          }
        }
      }
    }
  }
  eval(bs, r, true);
  printf("%.1f %dM+%dS=%d rounds %d\n%s", r.cost, r.m, r.s, r.m + r.s, r.rounds, r.txt.c_str());
}
