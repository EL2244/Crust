// config.h: the parameter set. The build gives KS (reads an input) and FL_ (file height);
// a list proof (LIST 1) gives QPB (blocks), QPD (groups of 64 rows), QPS (equation strips), and SW1 1 for the one-row switch symbol.
#pragma once
#define SRC "pq group proof" // tag of the parameter digest
#define BLD "pq group proof prover tape      " // 32-byte domain separator for deriving the prover's randomness and keys
#ifndef LIST
#define LIST 0
#define QPB 0
#define QPD 0
#define QPS 544
#endif
#ifndef SW1
#define SW1 0
#endif
#define XPUB 10 // public words after the common ones
#define GB_TYPES
#define GBP "pq group G  " // 12-byte prefix of the oracle roles
#define TNZ 4
#define TWD 0
#define TNB 64
#define TNT 64
#define TNH 0
#define TNR 64
#define TSB 32
#define TNI 0
#define TNK 1
#define FA 1
#define NW_ 32
#define TN_ 342 // subroots a file
#define RTE 0
#define NS_ 1
#define DN_ 12
#define NI_ 2 // inputs a group
#define C6 0 // 1: the proof carries an encrypted witness, as in the logged design's first stage
#define RING 1
#define WR_ 0
#define SD_ 3
#define MS_ 1
#define SG_ 1
#define FK 22
#define ZF 0
#define SV_ 16
#define RT 1
#define WD 60 // bytes of a round digest
#define OM 62
#define SALT 0 // SALT, LK, RT and ZF select a layout; cells.h accepts only these values
#define LK 2
#define KR 0 // 1 (with C6): the encrypted witness's key is laid out so that the extractor can read it
#define TQ 40 // opened columns
#define SWD 1024
#define MD 640 // degree of the random polynomial that names rows (modulus.h)
#define SGT 31
#define DIAL 0
#define CAPB 11
#define GB1 18 // zero bits a round
#define X32 0
#define SC 1
#define TH_ 20
#define STS 1
#define KD 40
#define XS 2
#define PN 1
#define ZS 1
#define TM3 1
#define MU8 4
#define SB_ 16
