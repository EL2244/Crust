// format program g live tiles margin levels out.kf [files-digest [tag-file]]
// Writes the schedule (program.cov) and the batch format. Network and branch come from reg.txt.
// A file program.lane, if there is one, is hashed into FD behind the program's digest.
#include <immintrin.h>
#include <unistd.h>
#include <string>
#include "schedule.h"
extern "C" {
#include "params.h"
}

static vector<u8> file_bytes(const char *name) {
  FILE *f = fopen(name, "rb");
  if (!f) printf("no %s\n", name), exit(1);
  fseek(f, 0, SEEK_END);
  vector<u8> b(ftell(f));
  rewind(f);
  if (fread(b.data(), 1, b.size(), f) != b.size()) exit(1);
  fclose(f);
  return b;
}

int main(int c, char **v) {
  if (c < 8) return puts("format program g live tiles margin levels out.kf [files-digest [tag-file]]"), 1;
  Prog G;
  G.file(v[1], 0);
  Shape s = {atoi(v[2]), atoi(v[3]), atoi(v[4]), atoi(v[5])};
  s.words = 4L * G.npub << s.g;
  strncpy(s.program, v[1], 127);
  if (G.ncall > 64u * s.live || G.ncall + (G.nhint + 11) / 12 > 64u * s.tiles || s.live > s.tiles)
    return puts("the program does not fit"), 1;
  Schedule S = make_schedule(G);
  vector<u32> words = schedule_words(G, S, s.tiles);
  FILE *o = fopen((std::string(v[1]) + ".cov").c_str(), "wb");
  fwrite(words.data(), 4, words.size(), o);
  fclose(o);
  printf("weighted wires %zu, constraint bits %u; stage: products, factors, cross rounds", S.wires.size(), words[2]);
  for (int l = S.stages; l; l--)
    printf(" | %d: %zu, %zu, %d", l, S.stage[l].other.size(), S.stage[l].factor.size(), bits_for(S.stage[l].factor.size()));
  puts("");
  u8 digests[64], files[32] = {}, tag[64] = {};
  vector<u8> p = file_bytes(v[1]);
  b3(digests, 32, p.data(), p.size());
  if (std::string lane = std::string(v[1]) + ".lane"; !access(lane.c_str(), R_OK)) {
    p = file_bytes(lane.c_str());
    p.insert(p.begin(), digests, digests + 32);
    b3(digests, 32, p.data(), p.size());
  }
  b3(digests + 32, 32, words.data(), 4 * words.size());
  for (int i = 0; c > 8 && i < 32; i++) sscanf(v[8] + 2 * i, "%2hhx", files + i);
  if (c > 9) memcpy(tag, file_bytes(v[9]).data(), 64);
  format_write(&s, v[6], digests, files, tag, v[7]);
}
