// The device's signature (instance P5, fast set, suite C) and the link, behind an interface of plain words.
#pragma once
#include <cstdint>
#include <vector>

namespace link {
using u64 = uint64_t;
struct Keys { u64 z[4], tape[4], ak[4]; };
struct Link { u64 s[4], rho[4], g[10], y[20], mu[8], c[10]; };
const u64* nu();                                       // nine field elements, fixed for the chain
Keys keys(const u64* seed);
void mu_of(const u64* y, u64* mu);
void mask(const u64* rho, u64* g);                     // five blocks of AES-256 under rho
void commit_mask(Link& l);                             // y from s and g
void commit_key(Link& l, const u64* ak);               // c from g, mu and ak
Link make(const u64* lk, const u64* ak, const u64* plan);
std::vector<uint8_t> sign(const Keys& k, const Link& l, const u64* request, const u64* m);
bool verify(const u64* c, const u64* mu, const u64* m, const std::vector<uint8_t>& signature);
void request_digest(const u64* lk, const u64* plan, u64* out);
}  // namespace link
