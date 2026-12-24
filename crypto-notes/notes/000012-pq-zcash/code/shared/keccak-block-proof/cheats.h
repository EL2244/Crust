// cheats.h: hooks that make the prover cheat in one place, and a form of need that records the verifier's checks and can skip one. build.sh includes it if CHEATS=1.
#pragma once
#define CHEATS
#include <set>
#include <string>
#include "field.h"
#define CHEAT(...) __VA_ARGS__
#define need(...) do { if (cheat::fails(__VA_ARGS__, #__VA_ARGS__)) throw seal::Refused(); } while (0)
namespace cheat {
using namespace seal;
enum Kind { NONE, MESSAGE, UNGROUND, LATE, TABLE, CLAIM_KEPT, KINDS };
inline Kind kind; inline int at, count[KINDS]; inline bool done;   // the cheat, at the at-th call of its hook
inline bool now(Kind k) { bool b = count[k]++ == at && kind == k; done |= b; return b; }
inline std::set<std::string> checks; inline std::string skip, refused;
inline bool fails(bool c, const char* text) { checks.insert(text); if (c || skip == text) return false; refused = text; return true; }
/// One word of a message is changed before it is sent and hashed. The prover goes on with the true one.
inline const F* message(const F* w, size_t n) { static Vec v; if (!now(MESSAGE)) return w; v.assign(w, w + n); v[at % n] += F(at + 1); return v.data(); }
/// A nonce whose ground bits do not vanish, and a ground nonce past the limit.
inline long unground(long j) { if (!now(UNGROUND)) return j; done = j; return j ? j - 1 : j; }
inline void late(u64& first, u64& end) { if (now(LATE)) first = end, end *= 2; }
/// The columns that are hashed and opened at one level are those of a table that differs in one bit.
struct OtherTable { u8* p = nullptr; OtherTable(int level, const u8* c) { if (kind == TABLE && level == at) *(p = (u8*)c) ^= 1, done = true; } ~OtherTable() { if (p) *p ^= 1; } };
/// Protocol R's message h is changed so that it still meets the claim.
inline void keepClaim(Vec& h, const Vec& weights) { if (now(CLAIM_KEPT)) h[0] += weights[1], h[1] += weights[0]; }
}
