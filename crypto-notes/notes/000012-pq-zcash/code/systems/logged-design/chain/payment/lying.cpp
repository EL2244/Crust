// lying.cpp: a group prover that alters one message before it is hashed, for tests. GROUP_LIE names the lie; all digests fit, and one test of Check fails alone.
// ../forged.sh puts calls of lie() before each round and of after() behind it into a copy of prover.cpp.
static void lie(int round, u8* B) {
  const char* e = getenv("GROUP_LIE"); if (!e) return;
  auto is = [&](const char* name, int at) { return round == at && !strcmp(e, name); };
  auto add = [&](size_t at, K x) { K y; memcpy(&y, B + at, 16); y = kx(x, y); memcpy(B + at, &y, 16); };
  if (is("rk", 0)) B[oG - PCB] ^= 1;
  if (is("g", 1)) B[oG] ^= 1;
  if (is("P1", 2)) add(oP1 + 16 * 5, K1);
  if (is("P2", 3)) add(oP2 + 16 * 5, K1);
  if (is("P3", 4)) add(oP3 + 16 * (NP3 - 1), K1);                           // past the coefficients that the sum weighs
  if (is("v", 5)) psi(), add(oV0, PS[1]), add(oV0 + 16, PS[0]);             // unseen by the test at the last point
  if (is("nonce", 3)) NFR = 1L << 40;                                        // the search finds nothing, and the grinding bits are not zero
  if (is("z", 6)) B[oZ] ^= 1;
}
static void after(int round, const u8* stub) { if (NFR) NFR = 0, ask(&RE, round, stub + WD * round); }
