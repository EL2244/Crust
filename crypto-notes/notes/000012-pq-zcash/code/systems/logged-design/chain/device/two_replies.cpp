// two_replies m g a b : the spending key that two replies on one tape give away, if they open 69 different columns. a and b are files with the chunks that the device sent; PID as for tables.cpp.
#include "approval.h"
#include "chunks.h"
int main(int, char **a) {
  init(); Rel R = relAes(3, 7, 2112); PQ P{64, 4, 37, 5, 26, 4, 60}; u8 pid[64], hm[144], m[32];
  F(i, 64) sscanf(getenv("PID") + 2 * i, "%2hhx", pid + i);
  F(i, 32) sscanf(a[1] + 2 * i, "%2hhx", m + i);
  GO("hm", pid, 32, 3).at(0, hm, 144); P.init(R, pid, hm);
  std::map<int, vector<u16>> column;   // by point; the first reply is the clean one
  F(r, 2) {
    Bytes raw(40000); fread(&raw[0], 1, raw.size(), fopen(a[3 + r], "rb"));
    Bytes b = canon(P, m, atoi(a[2]), &raw[0]); Rec c;
    if (b.empty() || !Derive(P, m, atoi(a[2]), &b[b.size() - 180], c)) return puts("-"), 0;
    int step = 32 + 2 * P.rows + 64 * P.lv; const u8 *p = &b[P.len - 64 * (P.S - P.l) - P.l * step];
    for (int j : posn(P, c)) { column.emplace(j + OFF, vector<u16>((u16 *)(p + 32), (u16 *)(p + 32) + P.rows)); p += step; }
  }
  if ((int)column.size() <= P.d) return puts("-"), 0;
  while ((int)column.size() > P.d + 1) column.erase(column.begin());
  F(i, 16) {   // the key fills 16 symbols after the S-boxes; symbol q is the value of row q / k at point q % k
    int q = R.ng / 2 + i; u16 x = OM[q % P.k], y = 0;
    for (auto &[z, col] : column) { u16 w = 1; for (auto &[t, _] : column) if (t != z) w = sm(w, sm(x ^ OM[t], sinv(OM[z] ^ OM[t]))); y ^= sm(w, col[q / P.k]); }
    printf("%02x%02x", y & 255, y >> 8);
  }
  puts("");
}
