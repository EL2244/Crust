// service_child.cpp: op h of the service. Parts: hr 32 B, then a run: ka 32 B | n x (rec 204 B | u u8 | row), newest file first. Reply:
// port words (St, 54 x u64), child proof. env LR, CS = format; the child's tree key is the service's P
#define main hc_main
#include "child.cpp"
#undef main
extern "C" void tree_key(u64 *), kids(int, const u64 *, u64 *);
int child(const vector<std::string> &p, vector<std::string> &o) {
  if (!sh) {
    tree_key(PK);
    char *v[] = {"child", "4", getenv("LR"), getenv("CS"), "3", "-"};
    hc_main(6, v);
  }
  if (p.empty() || p[0].size() != 32 || p.size() > MR + 1) return 2;
  Ch ch;
  for (int j = 1; j < p.size(); j++) {
    auto &s = p[j];
    if (s.size() < 32) return 2;
    Wd ka;
    memcpy(&ka, &s[0], 32);
    vector<Rw> v;
    for (size_t i = 32; i < s.size();) {
      if (i + 205 > s.size()) return 2;
      u32 e[3];
      u64 y[300], pv[4];
      memcpy(e, &s[i + 192], 12);
      if (e[2] - 1 >= DEP || i + 245 + 96 * e[2] > s.size() || (u8)s[i + 204] > 2) return 2;
      memcpy(y, &s[i + 205], 40 + 96 * e[2]);
      memcpy(pv, &s[i + 32], 32);
      v.push_back({});
      row_tag(v.back(), ka, e[0]);
      kids(e[2], y, v.back().w);
      memcpy(v.back().w + 16 * DEP, &s[i + 64], 128);
      row_fin(v.back(), e[2], y[0], s[i + 204], e[0] | (u64)e[1] << 24 | cC, pv);
      i += 245 + 96 * e[2];
    }
    ch.add(j - 1, (u64 *)&p[0][0], ka, v);
  }
  if (ch.n >= 4 << f.LR) return 1;
  auto pf = prove(ch);
  vector<In> in;
  int bad = gadget(ch.st.hr, 0, in, ch.st, pf, 0);
  fast = 1;
  o = {std::string((char *)&ch.st, 8 * NST), std::string((char *)&pf[0], 8 * pf.size())};
  return !!bad;
}
