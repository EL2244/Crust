// format_digest.h: the constant that starts the transcript, a TurboSHAKE128 chain (D = 0x2e) over shape, terms and adders
#pragma once
#include "commit.h"
#include "relation.h"
static void format_digest(const Fmt &f, const Shape &sh, const char *text, u64 *fd) {
  vector<u64> w(32);
  strncpy((char *)&w[6], text, std::min<int>(200, strcspn(text, ":")));
  w[0] = f.J;
  w[1] = f.LR;
  w[2] = NRD;
  w[3] = DEP;
  w[4] = MR;
  w[5] = sh.wr + 256 * sh.wf;
  for (auto &e : terms())
    w.insert(w.end(),
             {e.t | e.lam << 2 | e.q << 7 | e.ka << 11 | (u64)e.vw << 16 | (u64)e.j << 20 | (u64)e.rf << 28 | (u64)e.w << 32, e.co});
  for (auto &e : blake.n) w.push_back(e.x | e.y << 12 | e.r << 24);
  for (auto &e : blake.a) w.push_back(e.p + 1 | e.q + 1 << 12);
  w.push_back(w.size());
  w.resize(w.size() + 15 & ~15);
  memset(fd, 0, 32);
  for (size_t i = 0; i < w.size(); i += 16) memcpy(fd, Hh(fd, &w[i], i / 16 | 0xaeull << 56).data(), 32);
}
