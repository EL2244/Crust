// block.cpp: closes and checks a block. The string on chain is the accumulator, followed by the wire without its first
// 32 bytes, the statement, which the validator computes.
//
//   block pack FILES program tables key tag     joins the circuit files into FILES and prints their digest
//   block check FILES digest (list string)..    the validator's three checks
//   block time FILES digest n list string       the median of n warm checks, and the time to load
//   block flip FILES digest list string step    flips a bit in every step-th byte of the string and the list
//   block close FILES digest layout n (list input string)..
//                                               proves each input n times (only in the builds with a prover)
//
// program and program.dec come from the reference verifier, and tables from master-table. An input holds the words of
// the block circuit, the accumulator and the eight public words.
#include <algorithm>
#include <fstream>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <string>
#include <sys/prctl.h>
#include <sys/resource.h>
#include <time.h>
#include "ledger.h"
typedef uint8_t u8;
typedef uint64_t u64;
typedef std::vector<u8> Bytes;
extern "C" void b3(void *out, size_t n, const void *in, size_t len);
int ck_dec(u8 *wire, u8 *record);
#if BARE
long ck_open(const char *, long);
static long open_check(const char *) { return ck_open("p", 0); }
#else
long ck_open(const char *, const char *, long);
static long open_check(const char *pin) { return ck_open("p", pin, 0); }
#endif
long prover_open(const char *layout, const char *shape, long wire);
int prover_run(const u64 *witness, u8 *wire);

struct Header {
  u64 magic, program, decoder, tables, sources[4];
  u8 key_and_tag[96];
};
static const u64 MAGIC = 0x6d696663, SOURCES[4] = {SRCID}; // files are bound to the code that made them
static Bytes files;
static Header header;
static char digest[65], shape[129];
static u64 id, network, rank;
static long wire_bytes;
static u8 wire[1 << 16], record[1 << 17];
static int passed;         // the number of checks that the last string passed
static double spent[3];    // milliseconds in each check

static double now() {
  timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec * 1e3 + t.tv_nsec * 1e-6;
}
static Bytes read(const std::string &path) {
  std::ifstream f(path, std::ios::binary | std::ios::ate);
  Bytes b(f ? std::min<size_t>(f.tellg(), 1 << 26) : 0);
  f.seekg(0);
  f.read((char *)b.data(), b.size());
  return b;
}
static void hex(char *s, const u8 *d) {
  for (int i = 0; i < 32; i++) sprintf(s + 2 * i, "%02x", d[i]);
}
static void refuse(const char *why) { puts(why), exit(4); }
static double median(std::vector<double> t) {
  std::sort(t.begin(), t.end());
  return t[t.size() / 2];
}
static long string_bytes() { return ACC_BYTES + wire_bytes - 32; }

FILE *open_packed(const char *name, const char *) { // "p" or "p.dec"
  bool dec = name[1];
  return fmemopen(&files[sizeof header + dec * header.program], dec ? header.decoder : header.program, "rb");
}

static void pack(char **v) {
  Bytes program = read(v[1]), decoder = read(v[1] + std::string(".dec")), tables = read(v[2]), key = read(v[3]), tag = read(v[4]);
  if (key.size() != 32 || tag.size() != 64) refuse("key or tag");
  Header h = {MAGIC, program.size(), decoder.size(), tables.size()};
  memcpy(h.sources, SOURCES, 32);
  memcpy(h.key_and_tag, &key[0], 32);
  memcpy(h.key_and_tag + 32, &tag[0], 64);
  std::ofstream f(v[0], std::ios::binary);
  f.write((char *)&h, sizeof h);
  for (Bytes *b : {&program, &decoder, &tables}) f.write((char *)b->data(), b->size());
}

static void load(const char *path, const char *expected) {
  files = read(path);
  u8 d[128];
  b3(d + 96, 32, files.data(), files.size());
  hex(digest, d + 96);
  if (expected && strcmp(expected, digest)) refuse("other circuit files");
  if (files.size() < sizeof header) refuse("header");
  memcpy(&header, &files[0], sizeof header);
  auto &h = header;
  if (h.magic != MAGIC || (h.program | h.decoder | h.tables) >> 26 || !h.program || h.decoder < 272 ||
      sizeof h + h.program + h.decoder + h.tables != files.size())
    refuse("header");
  if (memcmp(h.sources, SOURCES, 32)) refuse("other sources");
  const u8 *program = &files[sizeof h], *decoder = program + h.program, *tables = decoder + h.decoder;
  b3(d, 32, program, h.program);
  b3(d + 32, 32, decoder, h.decoder);
  b3(d + 64, 32, d, 64);
  char pin[65];
  hex(pin, d + 64);
  memcpy(shape, decoder, 128);
  wire_bytes = open_check(pin);
  if (sscanf(shape, "%*d,%*d,%*d,%*d,%*d,%*d,%*d,%lu,%*[0-9,]:%lu,%*u,%*u,%*u,%lu", &id, &network, &rank) != 3 ||
      wire_bytes < 1024 || wire_bytes > 60000)
    refuse("shape");
  if (id != 65 || rank != 3) refuse("not the block circuit's id and rank");
  if (!ledger_open(tables, tables + h.tables, h.key_and_tag, network)) exit(4);
  files = Bytes();
}

static bool check(const Bytes &list, const Bytes &s) {
  double t = now();
  auto done = [&] { spent[passed++] += now() - t, t = now(); };
  u64 root[4];
  passed = 0;
  if (s.size() != string_bytes() || list.size() >> 24 || !ledger_root(list, root)) return false;
  ledger_header(id, rank, root, s.data(), (u64 *)wire);
  memcpy(wire + 32, &s[ACC_BYTES], wire_bytes - 32);
  done();
  if (!ck_dec(wire, record)) return false;
  done();
  if (!ledger_decide(s.data())) return false;
  done();
  return true;
}

#ifdef PROVER
static long witness_bytes;
// The string is released only if the root, the statement, the accumulator and the proof all pass.
static int close_block(const Bytes &list, const Bytes &input, Bytes &s) {
  u64 root[4], h[4];
  if (input.size() != witness_bytes + ACC_BYTES + 64) return 2;
  const u8 *acc = &input[witness_bytes];
  if (list.size() >> 24 || !ledger_root(list, root)) return 1;
  ledger_header(id, rank, root, acc, h);
  if (memcmp(h, &input[24], 32) || !ledger_decide(acc)) return 1; // block 0 holds the statement in words 169 to 172
  if (int e = prover_run((u64 *)&input[0], wire)) return e;
  if (memcmp(h, wire, 32)) return 3;
  s.assign(acc, acc + ACC_BYTES);
  s.insert(s.end(), wire + 32, wire + wire_bytes);
  return 0;
}
#endif

int main(int c, char **v) {
  std::string op = c > 3 ? v[1] : "";
  double start = now();
  if (op == "pack" && c == 7) {
    pack(v + 2);
    load(v[2], 0);
    printf("%s string %ld B, files %lu B\n", digest, string_bytes(), sizeof header + header.program + header.decoder + header.tables);
    return 0;
  }
  bool known = op == "check" ? c >= 6 && c % 2 == 0
               : op == "time" ? c == 7 && atoi(v[4]) > 0
                              : op == "flip" && c == 7 && atoi(v[6]) > 0;
#ifdef PROVER
  known |= op == "close" && c >= 9 && c % 3 == 0 && atoi(v[5]) > 0;
#endif
  if (!known) return fputs("usage: see the head of block.cpp; n and step are at least 1\n", stderr), 2;
  load(v[2], v[3]);
  double loaded = now() - start;
  int bad = 0;
  if (op == "check")
    for (int i = 4; i + 1 < c; i += 2) {
      bool ok = check(read(v[i]), read(v[i + 1]));
      bad |= !ok;
      printf("%s after %d of 3 checks\n", ok ? "accept" : "refuse", passed);
    }
  if (op == "time") {
    Bytes list = read(v[5]), s = read(v[6]);
    bad = !check(list, s);
    double cold = now() - start;
    memset(spent, 0, sizeof spent);
    int n = atoi(v[4]);
    std::vector<double> t;
    for (int i = 0; i < n; i++) {
      double a = now();
      bad |= !check(list, s);
      t.push_back(now() - a);
    }
    printf("%s; warm %.1f ms (root and statement %.1f, proof %.1f, accumulator %.1f); cold %.0f ms (load %.0f)\n",
           bad ? "refuse" : "accept", median(t), spent[0] / n, spent[1] / n, spent[2] / n, cold, loaded);
  }
  if (op == "flip") {
    Bytes list = read(v[4]), s = read(v[5]);
    long n = 0, stop[4] = {};
    if (!check(list, s)) refuse("honest string refused");
    for (size_t i = 0; i < s.size() + list.size(); i += atoi(v[6]), n++) {
      u8 &x = i < s.size() ? s[i] : list[i - s.size()], bit = 1 << rand() % 8;
      x ^= bit;
      check(list, s);
      stop[passed]++;
      x ^= bit;
    }
    printf("flips accepted %ld of %ld; refused at the list %ld, the proof %ld, the accumulator %ld\n", stop[3], n, stop[0], stop[1], stop[2]);
    bad = stop[3] > 0;
  }
#ifdef PROVER
  if (op == "close") {
    rlimit none = {};
    if (setrlimit(RLIMIT_CORE, &none) || prctl(PR_SET_DUMPABLE, 0)) exit(5);
    if (!(witness_bytes = prover_open(v[4], shape, wire_bytes))) refuse("other layout");
    std::vector<double> t;
    for (int r = atoi(v[5]); r--;)
      for (int i = 6; i + 2 < c; i += 3) {
        Bytes list = read(v[i]), input = read(v[i + 1]), s;
        double a = now();
        int e = close_block(list, input, s);
        t.push_back(now() - a);
        bad |= e;
        if (e) printf("not closed: %s\n", e == 1 ? "false input" : e == 2 ? "length of the input" : "no proof");
        std::ofstream(v[i + 2], std::ios::binary).write((char *)s.data(), s.size());
      }
    double sum = 0;
    for (double x : t) sum += x;
    if (!bad) printf("closed %zu times: %ld B, median %.0f ms, mean %.0f ms\n", t.size(), string_bytes(), median(t), sum / t.size());
  }
#endif
  return bad;
}
