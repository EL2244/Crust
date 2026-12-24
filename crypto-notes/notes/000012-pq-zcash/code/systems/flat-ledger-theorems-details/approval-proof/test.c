// test: honest proofs, altered bytes, and false tables. test FILE [F]: proves the request in FILE, with the second challenge changed by F, and writes body and stub to standard output.
#include <stdio.h>
#include <stdlib.h>
#include "prover.c"
#include "verify.c"
static u8 req[200], stub[STUB], body[BODY] __attribute__((aligned(8)));
static int check(void) { return verify(req + 32, req + 136, stub, body); }
int main(int ac, char **av) {
  if (ac > 1) { FILE *f = fopen(av[1], "rb"); if (!f || fread(req, 1, 200, f) != 200) return 1; fault_round2 = ac > 2 ? atoi(av[2]) : 0; prove(req, stub, body); fwrite(body, 1, BODY, stdout); fwrite(stub, 1, STUB, stdout); return 0; }
  setup(); printf("body %d bytes, stub %d bytes\n", BODY, STUB);
  int ok = 0; FOR(i, 8) { FOR(j, 200) req[j] = rand(); ok += prove(req, stub, body) && !check(); } printf("honest: %d of 8 accepted\n", ok);
  int n[6] = {0}; FOR(i, 3000) { u8 *p = i % 3 == 0 ? body + (i < 600 ? i / 3 % 104 + (i / 3 % 104 < 96 ? 0 : MSG) : rand() % BODY) : i % 3 == 1 ? stub + rand() % STUB : req + 136 + rand() % 32; int b = 1 << rand() % 8; *p ^= b; n[check()]++; *p ^= b; }
  printf("one bit of body, stub or m flipped: %d of 3000 accepted\n", n[0]);
  const char *name[] = {"", "a round", "input of call 1", "input of call 2", "link", "port"};
  for (fault = 1; fault < 6; fault++) { zero(&force, 16); prove(req, stub, body); int a = check(); force = gap; prove(req, stub, body); printf("false table (%s): verdict %d, and %d with the sum forced\n", name[fault], a, check()); }
}
