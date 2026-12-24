// format of the top (no mask, no cosets)
#define LA(P) (P)->pad[12] // lift: lg of the anchor table, 0 = none
#define L2(P) (P)->pad[14] // 1: two lanes, even items are V, odd items S (a slot of the batch holds both)
typedef struct {
  int g, h[80];
  char sh[112];
} Tf; // clients 2^g; h as the node's
typedef struct {
  const Tf *f;
  Pg *P;
  u8 fd[32];
  int lb;
} Top; // lb = lg items of a batch
