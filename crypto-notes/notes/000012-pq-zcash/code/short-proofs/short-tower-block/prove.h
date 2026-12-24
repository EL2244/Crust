// What tests see of the prover. All hooks are null in an honest run.
typedef struct {
  int force;                  // prove even if items have no slot or batches do not verify, and skip the last check
  const u8 *table;            // the anchors that the prover uses, in place of the statement's
  void (*inputs)(void);       // after the live slots are chosen: may change prove_input
  void (*masks)(u8 *draws);   // after the draws: salt key | column key | pads | five segments | row P
  void (*table_bits)(V *IN);  // after the table is written
  int (*test)(int n, int ok); // at each test on the challenges
} Hooks;
extern Hooks prove_hooks;
extern u8 *prove_input[64];
extern double prove_ms[8]; // witness, commitment, layers, list and program, opening, own check
extern long prove_sent;    // bytes of the transcript written before a stop
extern void (*pc_watch)(int what, const F *words, long n); // 0, 1: the row before and after the eighth fold; 2: an opened column
extern long (*tr_nonce)(const u64 *call, int bits, long n, long least); // may pick another nonce
extern F *pc_weights, (*pc_samples)[40];                               // weights on the folded row; samples of the table
long prove_record_bytes(void);
extern int prove_began; // the last attempt had valid inputs
