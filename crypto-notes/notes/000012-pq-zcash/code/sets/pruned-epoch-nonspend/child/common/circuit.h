// circuit.h: writes cx as a circuit file and a witness file; first block = (1, x1..x4, id)
#pragma once
#include "forms.h"
#include <filesystem>
#include <string>
static long alu_n;
struct Alu {
  F x, y, sum, co, an;
};
static Alu alu2(F x, u64 y) {
  u32 k = cx.key(alu_n++, 22);
  u64 a = x.v.a[0], s = a + y, *p = &cx.at(k);
  p[0] = a;
  p[1] = y;
  p[2] = s ^ a ^ y;
  p[3] = s < a;
  p[4] = a & y;
  az(wd(k) + x, "alu");
  return {wd(k), wd(k + 1), wd(k) + wd(k + 1) + wd(k + 2), wd(k + 3), wd(k + 4)};
} // adder and AND of a top block; co = 0 forces no carry in or out
static void emit(std::string out, int app, const VF &pub, u64 id = 8) {
  typedef vector<std::array<u64, 4>> R;
  vector<R> M[2][32];
  u64 zb = 64, tb = 68, hw[NWS] = {}; // first block; first block of the verifier
  hw[wM] = 1;
  hw[wM + 5] = id;
  for (int i = 0; i < 4; i++) hw[wM + 1 + i] = pub[i].v.a[0];
  u64 nt = std::max(cx.nb[0], (cx.na[0] + 26) / 27) + 3 & ~3, nr = 4 * std::max(cx.nb[1], (cx.na[1] + 26) / 27);
  cx.bl[0].resize(nt);
  cx.bl[1].resize(nr);
  std::error_code ec;
  std::filesystem::create_directories(out, ec);
  FILE *f = fopen((out + "/w0.bin").c_str(), app ? "ab" : "wb");
  if (!f) perror(out.c_str()), exit(1);
  for (u64 b = zb; b < tb + nt + nr; b++) {
    u64 w[NWS] = {};
    if (b >= tb + nt) memcpy(w, &cx.bl[1][b - tb - nt], 8 * NWS);
    else if (b >= tb) memcpy(w, &cx.bl[0][b - tb], 8 * NWS);
    else if (b == zb) memcpy(w, hw, 8 * NWS);
    fwrite(w, 8, NWS, f);
  }
  fclose(f);
  if (app) return;
  for (u32 k = 0; k < 2; k++) {
    vector<u8> us(cx.bl[k].size() * 64);
    for (auto &a : cx.rw)
      for (auto &q : a)
        for (auto &x : q.f)
          for (auto &t : x.t)
            if (t.w != ONE && t.w >> 31 == k) us[t.w & ONE] = 1;
    for (u32 b = 0; b < cx.bl[k].size(); b += 1 + 3 * k)
      if (cx.bl[k][b][wLF] >> 63) {
        F y;
        for (int i = 0; i < 4; i++)
          if (!us[b << 6 | wCUR + i]) y += wd(k << 31 | b << 6 | wCUR + i);
        if (y.t.size()) cx.rw[k].push_back({0, {y, F(), F()}});
      }
  } // output words nobody reads stay named
  auto cv = [&](const F &x) {
    R q;
    for (auto &t : x.t)
      q.push_back({t.w == ONE ? zb << 8 | 168 : ((t.w >> 31 ? tb + nt : tb) + ((t.w & ONE) >> 6)) << 8 | 166 + (t.w & 63), t.c.a[0],
                   t.c.a[1], t.c.a[2]});
    return q;
  };
  for (int r = 0; r < 2; r++)
    for (auto &q : cx.rw[r]) {
      auto *a = M[!r];
      if (q.kind == 0)
        for (int i = 0; i < 3; i++) a[i].push_back(cv(q.f[i]));
      else if (q.kind == 1) a[3].push_back(cv(q.f[0]));
      else {
        a[8].push_back(cv(q.f[0]));
        for (int i = 0; i < 16; i++) a[16 + i].push_back(cv(q.f[1 + i]));
      }
    }
  for (int i = 0; i < 4; i++) {
    R q = cv(pub[i]);
    q.push_back({zb << 8 | 169 + i, 1, 0, 0});
    M[1][3].push_back(q);
  }
  vector<u64> v = {0, zb, tb + nt + nr, NWS, 2, tb + nt, 1, tb + nt + nr};
  for (auto &a : M)
    for (auto &s : a) {
      long n = 0;
      for (auto &r : s) n += r.size();
      v.push_back(s.size());
      v.push_back(n);
      n = 0;
      for (auto &r : s) v.push_back(n += r.size());
      for (auto &r : s)
        for (auto &e : r) v.insert(v.end(), e.begin(), e.end());
    }
  f = fopen((out + "/c0.bin").c_str(), "wb");
  fwrite(v.data(), 8, v.size(), f);
  fclose(f);
}
