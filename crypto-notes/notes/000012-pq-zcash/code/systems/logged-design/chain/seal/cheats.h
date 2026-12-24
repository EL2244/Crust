// cheats.h: a block prover that cheats in one place, for tests (g++ -include cheats.h). The variable CHEAT names the kind and the place, as in "message 12".
#pragma once
#include <cstdio>
#include <cstdlib>
#include <map>
#include <string>
#include "field.h"
#define CHEAT(...) __VA_ARGS__
#define need(...) ((__VA_ARGS__) ? void() : throw seal::Refused())
namespace cheat {
using namespace seal;
inline std::string kind; inline int at; inline std::map<std::string, int> count; inline bool done;
inline void start() { char k[16] = ""; at = 0; if (const char* s = getenv("CHEAT")) sscanf(s, "%15s %d", k, &at); kind = k; count.clear(); done = false; }
inline bool now(const char* k) { bool b = count[k]++ == at && kind == k; done |= b; return b; }
/// message: one word is changed before it is sent and hashed. The prover goes on with the true one.
inline const F* message(const F* w, size_t n) { static Vec v; if (!n || !now("message")) return w; v.assign(w, w + n); v[at % n] += 2; return v.data(); }
/// unground: nonce 0, if none of the first 64 grinds. late: a nonce past the limit.
inline long unground(long j) { return j >= 64 && now("unground") ? 0 : j; }
inline void late(u64& first, u64& end) { if (now("late")) first = end, end *= 2; }
/// table: a level hashes and opens the columns of a table that differs in one bit.
inline void table(void* coefficients) { if (now("table")) *(u8*)coefficients ^= 1; }
/// kept: a level's folded row h is changed so that it still meets the claim, whose weights are W.
inline void kept(F* h, const F* W) { if (now("kept")) h[0] += W[1], h[1] += W[0]; }
}
