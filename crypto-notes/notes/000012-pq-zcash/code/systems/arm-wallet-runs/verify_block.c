// verify_block IMAGE STATEMENT PROOF [RUNS] : the portable verifier of the short tower's block proof, in phases.
// verify_block save IMAGE TABLES : writes what the verifier reads after its start, and prints the digest of that file.
// A light verifier takes that file for IMAGE, with its digest in the environment as TABLES. With TABLES=any it does not hash the file.
#include "verify.c"
u8 *read_file(const char *path, long *n);
int read_statement(const char *path, Statement *s, u8 *salt);
void write_file(const char *path, const void *p, long n), light_tables(const Pg *P, void (*part)(void *, long));
static u8 *file, *at;
static void put(void *pointer, long n) { memcpy(at, *(void **)pointer, n), at += n + 127 & -64; }
static void get(void *pointer, long n) { *(void **)pointer = at, at += n + 127 & -64; }
static void parts(Top **T, void (*part)(void *, long)) {
  part(T, sizeof(Top)), part(&(*T)->P, sizeof(Pg)), part(&(*T)->format, (*T)->formats * sizeof(Format)), part(&(*T)->constants, sizeof(Constants));
  void *a = symbol_basis, *b = &plane_word, *c = byte_symbol;
  part(&a, sizeof symbol_basis), part(&b, sizeof plane_word), part(&c, sizeof byte_symbol);
  memmove(symbol_basis, a, sizeof symbol_basis), memmove(&plane_word, b, sizeof plane_word), memmove(byte_symbol, c, sizeof byte_symbol);
  light_tables((*T)->P, part);
}
static char *digest(long n) {
  static char hex[65];
  u8 d[32];
  g_digest(file, n, d);
  R(i, 32) sprintf(hex + 2 * i, "%02x", d[i]);
  return hex;
}
int main(int c, char **v) {
  Top *T = calloc(1, sizeof(Top));
  Statement s;
  u8 salt[32];
  long n;
  double t = now(), start, best = 1e9;
  int save = !strcmp(v[1], "save");
  const char *pin = getenv("TABLES");
  if (pin) {
    f_init(), tb_init(), at = file = read_file(v[1], &n);
    if (strcmp(pin, "any") && strcmp(pin, digest(n))) return puts("refused: not the pinned tables");
    parts(&T, get);
  } else {
    if (top_open(T, v[1 + save])) return puts("refused at load");
    verify_init(T);
  }
  if (save) {
    at = file = calloc(1, 1 << 26), parts(&T, put);
    memset(&((Top *)file)->P, 0, 16), ((Top *)file)->constants = 0; // addresses are set at load
    return write_file(v[3], file, at - file), !puts(digest(at - file));
  }
  u8 *proof = read_file(v[3], &n);
  if (!read_statement(v[2], &s, salt)) return puts("no statement");
  start = now() - t;
  for (int i = 0; i <= (c > 4 ? atoi(v[4]) : 1); i++) {
    t = now();
    if (top_verify(T, least_format(T, s.n), &s, proof, n)) return puts("refused");
    if ((t = now() - t) < best) best = t;
  }
  printf("%ld items, %ld bytes, accepted\nstart\t%.4f\ncheck\t%.5f\n", s.n, n, start / 1e3, best / 1e3);
}
