#define CT_SITES (1 << 20)
#define CT_CHUNK 16
#define CT_CHUNKS (1 << 18)
struct ct_shared {
  uint64_t g, out, events, want, done, fault;   /* hash of the trace; hash of what leaves (replies, public part of commits) */
  uint64_t site[CT_SITES], name[CT_SITES], chunk[CT_CHUNKS], log[1 << CT_CHUNK][2];
};
extern struct ct_shared *ct_out;
