// codec.h: wire codec. NN: (hop, slot, offset, ground bits) a step; d: offsets of h, columns, h', columns'; step; RD;
// NI; PH: (hop, wire, slot, end in EX) a stop of the program
enum { NPH = 5 };
struct Dec {
  uint32_t d[8], PH[NPH][4];
  std::vector<uint32_t> NN, EX;
  long wl;
  char s[160];
};
extern Dec DC;
void dc_init(FILE *), dc_cod(uint8_t *rec, uint8_t *wire, const uint64_t *enc);
int dc_P(int k, uint8_t *rec, const void *ex, const uint64_t *out), dc_N(uint64_t *x, int g);
