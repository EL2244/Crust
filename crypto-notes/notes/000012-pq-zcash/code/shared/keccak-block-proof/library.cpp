// library.cpp: a C interface for the toy chains, on lists of one type. A payment is given by its statement, form, stub and, for the prover, body.
// The caller makes the statement, with the type's digest, from the form and the chain.
#include "entries.h"
#include "slices.h"
#include "type.h"
#include SET_DERIVE
using namespace block;
static Type* type; static LevelList levels;
/// Derive on every payment; false if one of them fails.
static bool records(int n, const u8* const* stm, const u8* const* form, const long* size, const u8* const* stub, const u8* const* body, Big<Rec>& r, List& list) {
  r.reset(n); list.parts.push_back({type, {}});
  for (int i = 0; i < n; i++) { if (rec_make(stm[i], form[i], size[i], stub[i], &r[i])) return false; list.parts[0].second.push_back({&r[i], body ? body[i] : nullptr}); }
  return n > 0 && entryFor(levels, list);
}
extern "C" {
/// entries: names in entries.txt, with commas
int bp_open(const char* tables, const char* program, const char* entries) {
  pw_init(); if (rec_open(tables)) return 1;
  type = new Type(program); std::istringstream s(entries); for (std::string x; std::getline(s, x, ',');) levels.push_back(entryNamed(x));
  return 0;
}
/// The length of the proof, or 0. Bodies are not checked first, and 8 bytes past each must be readable.
long bp_prove(int n, const u8* const* stm, const u8* const* form, const long* size, const u8* const* stub, const u8* const* body, u8* out, long room) {
  Big<Rec> r; List list; if (!records(n, stm, form, size, stub, body, r, list)) return 0;
  Bytes p = prove(levels, list); if (long(p.size()) > room) return 0;
  memcpy(out, p.data(), p.size()); return p.size();
}
/// 1 if the proof is accepted; last gets the state after the last round
int bp_verify(int n, const u8* const* stm, const u8* const* form, const long* size, const u8* const* stub, const u8* proof, long length, u8* last) {
  Big<Rec> r; List list; return records(n, stm, form, size, stub, nullptr, r, list) && verify(levels, list, proof, length, last);
}
}
