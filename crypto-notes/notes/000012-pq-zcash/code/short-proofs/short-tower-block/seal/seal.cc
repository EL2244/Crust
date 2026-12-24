// seal formats FILES margin slots:levels .. : writes FILES/seal.fmt, one format for each number of slots
// seal prove FILES salt records list proof [repetitions] : a seal over the records, in the least format with room
// The salt is a number. For tests, NOADM turns admission off, and EXTRA=n lists n more groups than the slots hold.
// The seal is the batch proof under the oracle G. FILES holds union.prog, its schedule, batch.fmt, seal.fmt and image.
#include "stages.h"
extern "C" {
#include "oracle.h"
extern u8 g_sid[32];
void top_stop(const char *) { batch_stop(); }
void top_test(int, int) {}
void g_dig(const F *, long, u32, u8 *) { abort(); }
}

// One record of section 0
struct Format {
  u32 name, one, margin, slots, zero, levels, constants, tiles;
  u64 net, branch;
  struct {
    u32 fold, cosets, queries, query_bits, fold_bits, samples, zero[2];
  } level[6];
};

static vector<u8> file_bytes(const std::string &name) {
  FILE *f = fopen(name.c_str(), "rb");
  if (!f) printf("no %s\n", name.c_str()), exit(1);
  fseek(f, 0, SEEK_END);
  vector<u8> b(ftell(f));
  rewind(f);
  if (fread(b.data(), 1, b.size(), f) != b.size()) exit(1);
  fclose(f);
  return b;
}
static void write_bytes(const std::string &name, const void *a, size_t m, const void *b = 0, size_t n = 0) {
  FILE *f = fopen(name.c_str(), "wb");
  fwrite(a, 1, m, f);
  fwrite(b, 1, n, f);
  fclose(f);
}
static Shape shape_of(const Prog &G, int slots, int tiles, int margin) {
  return {bits_for(slots) - 3, (int)(G.ncall + 63) / 64, tiles, margin, (long)G.npub / 2 * slots};
}

// The session id: circuit digest, root of the list, number of groups, format and salt
static void session(const u8 *digest, u64 format, const u8 *salt, const vector<u8> &list, u64 groups) {
  u64 data[9], o[8];
  g_tree(G_LIST, list.data(), list.size(), (u8 *)data);
  data[4] = groups | format << 32;
  memcpy(data + 5, salt, 32);
  g_hash(G_SESSION, digest, data, 9, o);
  memcpy(g_sid, o, 32);
}

static int write_formats(const std::string &files, int margin, char **text) {
  Prog G;
  G.file((files + "/union.prog").c_str(), 0);
  vector<u8> batch = file_bytes(files + "/batch.fmt");
  vector<u8> image = file_bytes(files + "/image");
  vector<Format> out;
  for (; *text; text++) {
    int h[80], slots = atoi(*text), tiles = ((u32 *)batch.data())[16];
    Shape s = shape_of(G, slots, tiles, margin);
    shape_open(&s, strchr(*text, ':') + 1, 0, h);
    Format f = {0x6c616573, 1, (u32)margin, (u32)slots, 0, (u32)h[4], 130, (u32)tiles};
    memcpy(&f.net, &image[64], 16);
    printf("%d slots", slots);
    for (int l = 0; l < h[4]; l++) {
      int *q = h + 8 + 8 * l;
      f.level[l] = {(u32)q[0], (u32)q[1], (u32)q[3], (u32)q[4], (u32)q[5], (u32)q[6]};
      printf(" | n %ld t %d g %d, %d samples %d", (long)q[1] << q[2], q[3], q[4], q[5] + margin, q[6]);
    }
    printf(" | last %d\n", h[5]);
    out.push_back(f);
  }
  write_bytes(files + "/seal.fmt", out.data(), sizeof(Format) * out.size());
  return 0;
}

int main(int c, char **v) {
  if (c > 4 && *v[1] == 'f') return write_formats(v[2], atoi(v[3]), v + 4);
  if (c < 7) return puts("seal formats|prove .."), 1;
  static Batch seal;
  std::string files = v[2];
  vector<u8> formats = file_bytes(files + "/seal.fmt"), image = file_bytes(files + "/image"), records = file_bytes(v[4]);
  Prog G;
  G.file((files + "/union.prog").c_str(), 0);
  long n = records.size() / G.rec;
  if (!n || records.size() % G.rec) return puts("not a whole number of records"), 1;
  const Format *f = (Format *)formats.data(), *end = f + formats.size() / sizeof(Format);
  int number = 0;
  long listed = n;
  vector<u8> list;
  for (long i = 0; i < n; i++) list.insert(list.end(), &records[G.rec * i], &records[G.rec * i] + 8 * G.npub);
  if (getenv("EXTRA")) n -= atol(getenv("EXTRA"));
  while (f + number < end && f[number].slots < n) number++;
  if ((f += number) == end) return puts("no format has room"), 1;
  std::string levels;
  for (u32 l = 0; l < f->levels; l++) {
    auto &q = f->level[l];
    char s[64];
    sprintf(s, "(%d,%d,%d,%d)", q.fold, l ? __builtin_ctz(q.cosets) - 4 : q.cosets, q.query_bits,
            q.fold_bits + (q.samples ? 0 : 100));
    levels += s;
  }
  int h[80];
  f_init();
  seal.shape = shape_of(G, f->slots, f->tiles, f->margin);
  shape_open(&seal.shape, levels.c_str(), 1, h);
  seal.prepare((files + "/union.prog").c_str(), true);
  seal.list_absorbed = false;
  seal.admission = !getenv("NOADM");
  // Unused slots repeat the last record.
  records.resize((long)G.rec * f->slots + 64);
  for (long i = n; i < f->slots; i++) memcpy(&records[G.rec * i], &records[G.rec * (n - 1)], G.rec);
  seal.records = records.data();
  u8 digest[32], salt[32] = {};
  g_digest(image.data(), image.size(), digest);
  vector<double> seconds;
  vector<u64> lane_salt(f->slots);
  for (int k = c > 7 ? atoi(v[7]) : 1; k--;) {
    u64 t = nanos();
    if (seal.admit(f->slots) < f->slots) return puts("a record was refused"), 1;
    *(u64 *)salt = strtoull(v[3], 0, 0);
    session(digest, number, salt, list, listed);
    if (!seal.prove(lane_salt.data())) return puts("the prover stopped; take another salt"), 1;
    seconds.push_back((nanos() - t) / 1e9);
    write_bytes(v[5], list.data(), list.size());
  }
  write_bytes(v[6], salt, 32, seal.file + seal.item_bytes(), seal.size - seal.item_bytes());
  printf("format %d, groups %ld, seal %zu B\n", number, n, 32 + seal.size - seal.item_bytes());
  std::sort(seconds.begin(), seconds.end());
  fprintf(stderr, "median %.2f s, %.2f ms a group\n", seconds[seconds.size() / 2], seconds[seconds.size() / 2] * 1e3 / n);
}
