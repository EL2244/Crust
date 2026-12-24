// FORM selects the proof: 1 a batch of wallet proofs, 2 a ranked merge, 3 the inner top (unmasked, over batches),
// 4 the block proof (the top with its mask, under BLAKE2b)
#ifndef FORM
#define FORM 1
#endif
#if FORM == 2
#define IF_RANKED(...) __VA_ARGS__
#else
#define IF_RANKED(...)
#endif
#if FORM >= 3
#define IF_TOP(...) __VA_ARGS__
#define NOT_TOP(...)
#else
#define IF_TOP(...)
#define NOT_TOP(...) __VA_ARGS__
#endif
#if FORM == 4
#define IF_BLOCK(...) __VA_ARGS__
#define NOT_BLOCK(...)
#else
#define IF_BLOCK(...)
#define NOT_BLOCK(...) __VA_ARGS__
#endif
#ifndef GB2
#define GB2 (7 + (FORM > 1)) // bits of table group 2
#endif
