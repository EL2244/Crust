/* ECDH and ECDSA on P-384 and P-521, by the formulas of note 000002. README.md says what is claimed and what is not.
 *
 * Integers are big-endian in 48 or 66 bytes (the size of the curve). A point is x followed by y, and is refused unless
 * both are below p and it lies on the curve. A signature is r followed by s. Functions return 0 on success and 1 on
 * failure; then byte outputs are all zeros, and a key or peer is refused by the functions that take it. (If the curve
 * itself or a count is refused, byte outputs stay as they were.) Byte buffers need no alignment and may overlap each
 * other, but not a curve, work area, key or peer.
 *
 * Private keys d and nonces k are secret and have to lie in [1, n - 1]. To draw one, fill it with random bytes, on
 * P-521 clear all but the lowest bit of the first byte, and give up if the call fails: the draw is to blame less than
 * once in 2^190 (examples/sign.c). Points and signatures are public: time depends on them. So is the length of a
 * digest, on P-521 a digest of over 65 bytes, and every digest in verification. */
#ifndef FASTP_H
#define FASTP_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif

/* What the processor offers. fastp_cpu asks it on AArch64 under Linux and macOS, and on x86-64 in builds with assembly
 * (not under NetBSD; less under macOS, OpenBSD); elsewhere it gives 0, and the caller may know better; fastp_init does not
 * check. For the portable code keep only FASTP_DIT and FASTP_SB of the answer; for another field FASTP_SPACED too. */
enum {
  FASTP_IFMA = 1,     /* x86-64: AVX-512 F, DQ, BW, VL, IFMA, VBMI2 (and so PREFETCHW), on top of the next */
  FASTP_MULX = 2,     /* x86-64: BMI1, BMI2, ADX and AVX2; needed by all assembly there */
  FASTP_A64 = 4,      /* AArch64 assembly */
  FASTP_DIT = 8,      /* AArch64: PSTATE.DIT is set while keys and nonces are worked on, in the portable code too */
  FASTP_SB = 16,      /* AArch64: the barrier behind that write is sb, not dsb and isb */
  FASTP_AVX2 = 32,    /* products in AVX2, and with IFMA two inversions in 512 bits, leave the clock alone: AMD (chapter 11) */
  FASTP_PACED = 64,   /* IFMA products are spaced out, for Sapphire Rapids; not on kept tables of P-384 */
  FASTP_WIDE = 128,   /* IFMA units are 512 bits wide where eight elements stand side by side, and without SPACED in long loops: Zen 5.
                       * Apple from M4 on: more routines */
  FASTP_PAIRS = 256,  /* AArch64, set with DIT: P-384, and more of P-521, in general registers; unused with SVE2. Zen 2: P-384 likewise */
  FASTP_SPACED = 512, /* as FASTP_PACED for doublings only, for Intel's cores with IFMA but Ice Lake; bars the routines without IFMA */
  FASTP_SHORT = 1024, /* calls on kept tables of P-521 are wide, and paced under a key: Granite Rapids */
  FASTP_SVE2 = 2048,  /* AArch64: SVE2, of which the low 128 bits of a register are used */
  FASTP_MIXED = 8192, /* calls on kept tables are wide on P-384, and paced under a key; those, [k]G and [k]P are paced on
                       * P-521: Emerald Rapids (4096: Rust's AVX512) */
  FASTP_NARROW = 16384, /* IFMA on 128 bits, for calls that are rare on Ice Lake; never detected, set by the caller */
  FASTP_TUNED = 65536, /* whole multiplications run as routines, for the core that the other bits describe; x86-64: needs FMA */
  FASTP_LANES = 262144 /* AArch64: the routines for Neoverse V1 and V2; with SVE2, calling threads keep vectors of 128 bits */
};
unsigned fastp_cpu(void);

/* fastp_store_bypass allows or disables speculative store bypass for the calling thread, and fails where the system
 * does not let it (all but Linux and Android). No other call touches the setting. Disable it on Granite and Emerald
 * Rapids, best at the start of the process: threads and programs that it starts inherit the setting. */
int fastp_store_bypass(int allowed);

/* A curve holds programs and the tables of the generator. fastp_init takes up to milliseconds and fails unless bits is
 * 384 or 521. After it a curve is only read, by any number of threads. It decides what is done with secrets, so keep it
 * from change: it has no pointers, and can be made read-only (mprotect) or compiled in (tools/dump.c). The caller of a
 * stored curve tests that cpu is what it would give fastp_init on this processor. DIT is set only if cpu says so. Calls
 * refuse a curve, key or peer that another version or build has laid out otherwise. A multiple of 64 is the quicker
 * address. */
typedef struct { uint64_t opaque[41136]; } fastp_curve;

/* The memory of a call, 70 KiB, for one call at a time. It need not be initialised, and holds no key or nonce
 * afterwards; what fastp_ecdh and fastp_multiply made from the seed may stay, after a signal on the stack too. Calls
 * take under 21 KiB of stack besides (a batch 26), 16 of which calls on keys, nonces and seeds clear; with FASTP_TUNED
 * up to 56 KiB, and they clear what they use. */
typedef struct { uint64_t opaque[8928]; } fastp_work;

int fastp_init(fastp_curve *c, fastp_work *w, int bits, unsigned cpu);
/* The same with another method, for comparison. Results do not depend on it. The low byte says how
 * fastp_ecdh multiplies, and the next how the combs that are kept are laid out; 0 is what fastp_init takes. */
enum { /* tables, the doubling and the addition (gen/chains) */
  FASTP_MUL_SEVEN = 1,   /* one table; seven products, second form */
  FASTP_MUL_SEVEN_FIRST, /* one table; seven products, first form */
  FASTP_MUL_EIGHT,       /* one table; eight products */
  FASTP_MUL_SLOPE,       /* one table; two doublings in five products and nine squares */
  FASTP_MUL_SIX,         /* one table; two products and six squares */
  FASTP_MUL_PAIRED,      /* paired windows; as SEVEN */
  FASTP_MUL_TRIPLED,     /* paired windows; the last line is kept, and 3X */
  FASTP_MUL_NINE,        /* paired windows; the addition in nine pairs of products */
  FASTP_MUL_SPLIT,       /* four parts; the last line is kept, and the result selected */
  FASTP_MUL_ROUNDS       /* four parts; a window in thirteen rounds of four products */
};
enum {
  FASTP_COMB = 0xff00,
  FASTP_COMB_START = 0x100, /* sums begin at 2P, and take a double-and-add for each column */
  FASTP_COMB_EIGHT = 0x200, /* eight columns, from the top one: an offset on P-384, spare places on P-521 */
  FASTP_COMB_TOP = 0x300,   /* the same with four or ten columns */
  FASTP_COMB_SUMS = 0x400,  /* doubling as two sums, on sums of many tables */
  FASTP_COMB_FOURS = 0x500  /* doubling as two sums, on four tables */
};
int fastp_init_with(fastp_curve *c, fastp_work *w, int bits, unsigned cpu, unsigned method);
int fastp_public_key(const fastp_curve *c, fastp_work *w, uint8_t *point, const uint8_t *d);
/* x is the x-coordinate of [d]point, a secret. seed is 32 random bytes, fresh for each call and independent of d; a
 * null pointer is refused. The result does not depend on them. They blind the point, so that the peer cannot aim words
 * in memory at the prefetcher of Apple's M2. */
int fastp_ecdh(const fastp_curve *c, fastp_work *w, uint8_t *x, const uint8_t *d, const uint8_t *point,
               const uint8_t *seed);
/* k is uniform, or from RFC 6979, and never serves two digests or two keys. Of a digest of any length, the leftmost
 * bits count, as many as n has. */
int fastp_sign(const fastp_curve *c, fastp_work *w, uint8_t *signature, const uint8_t *d, const uint8_t *k,
               const uint8_t *digest, size_t length);
/* The verifier makes the digest from the message: anyone can make a digest and a signature that pass under any key. */
int fastp_verify(const fastp_curve *c, fastp_work *w, const uint8_t *point, const uint8_t *digest, size_t length,
                 const uint8_t *signature);

/* Per-key tables, for a key that verifies many signatures (220 KiB), and stored peer tables, for a peer that comes back
 * (81 KiB). The calls on them are named prepared. Keep them from change like the curve. They serve under curves made
 * with the same bits, cpu and method. A peer holds its seed (as above) and tables from which the seed follows: keep it secret,
 * and clear all of it after use. A refusal clears only the seed. */
typedef struct { uint64_t opaque[28210]; } fastp_key;
int fastp_prepare_key(const fastp_curve *c, fastp_work *w, fastp_key *key, const uint8_t *point);
int fastp_verify_prepared(const fastp_curve *c, fastp_work *w, const fastp_key *key, const uint8_t *digest,
                          size_t length, const uint8_t *signature);
typedef struct { uint64_t opaque[10373]; } fastp_peer;
int fastp_prepare_peer(const fastp_curve *c, fastp_work *w, fastp_peer *peer, const uint8_t *point,
                       const uint8_t *seed);
int fastp_ecdh_prepared(const fastp_curve *c, fastp_work *w, uint8_t *x, const uint8_t *d, const fastp_peer *peer);

/* Further calls (c/public.h), for protocols that give the verifier more than ECDSA does. A curve's extra holds their
 * programs (68 KiB); make it once, and keep it from change like the curve. */
typedef struct { uint64_t opaque[8704]; } fastp_extra;
int fastp_extend(const fastp_curve *c, fastp_extra *e);
int fastp_check_point(const fastp_curve *c, fastp_work *w, const uint8_t *point);
/* As fastp_ecdh, with both coordinates. */
int fastp_multiply(const fastp_curve *c, const fastp_extra *e, fastp_work *w, uint8_t *product, const uint8_t *d,
                   const uint8_t *point, const uint8_t *seed);
/* Eight calls of fastp_public_key or fastp_sign with inputs and outputs in a row, which share their inversions. All fail
 * if one does. The digests have one length, of at most 65 bytes. */
int fastp_public_keys8(const fastp_curve *c, const fastp_extra *e, fastp_work *w, uint8_t *points, const uint8_t *d);
int fastp_sign8(const fastp_curve *c, const fastp_extra *e, fastp_work *w, uint8_t *signatures, const uint8_t *d,
                const uint8_t *k, const uint8_t *digests, size_t length);
/* count points in the compressed form of SEC 1 (2 or 3, then x) to as many points, which must not overlap them. */
int fastp_decompress(const fastp_curve *c, const fastp_extra *e, fastp_work *w, uint8_t *points, const uint8_t *compressed,
                     size_t count);
/* count (2, 3 or 6) multiples of a key, the key first, save doublings in verification. Make them yourself, and keep
 * them from change like the key: wrong ones let false signatures pass. */
int fastp_multiples(const fastp_curve *c, const fastp_extra *e, fastp_work *w, uint8_t *multiples, const uint8_t *point,
                    int count);
int fastp_verify_multiples(const fastp_curve *c, const fastp_extra *e, fastp_work *w, const uint8_t *multiples, int count,
                           const uint8_t *digest, size_t length, const uint8_t *signature);
/* The result of fastp_verify, by half-size scalars if [k]G has an even y-coordinate, and in twice the time if not. */
int fastp_verify_even(const fastp_curve *c, const fastp_extra *e, fastp_work *w, const uint8_t *point,
                      const uint8_t *digest, size_t length, const uint8_t *signature);
/* A claim says [s]G = R + [h]A, as signatures of Schnorr's kind do. It is A, R, s and h in a row (six integers), with s
 * and h below n. check_claims returns 0 if all count claims hold. It needs 16 random bytes for each, fresh, independent
 * of those for the others and unknown to the senders; then a false claim passes with probability 2^-128 at most. room
 * is memory for the call (282 KiB). */
typedef struct { uint64_t opaque[36096]; } fastp_room;
int fastp_check_claim(const fastp_curve *c, const fastp_extra *e, fastp_work *w, const uint8_t *claim);
int fastp_check_claims(const fastp_curve *c, const fastp_extra *e, fastp_work *w, fastp_room *room, const uint8_t *claims,
                       const uint8_t *random, size_t count);

#ifdef __cplusplus
}
#endif
#endif
