/* The sheet and the entries of the tests, as in Caller/Stmt.lean. */
#if defined MOULIN_H && defined __x86_64__
#define CHECKS 0x174cede4955a220fULL      /* of SHA3-512 of the binary x64 */
enum { CHECKS_AT = 45664, CHECKS_STEP = 784 };      /* the places of the entries in x64 */
#elif defined MOULIN_H
#define CHECKS 0x2552df05de9767f5ULL      /* of SHA3-512 of the binary a64 */
enum { CHECKS_AT = 31712, CHECKS_STEP = 1088 };      /* the places of the entries in a64 */
#else
#define CHECKS 0x032c4076f29131f7ULL      /* of SHA-256 of the print */
#endif
enum { ML = 26, TEXT = 32768, DESC = HEAD + 128 * EK, SAID = 138 + EK + FP + 2 * DESC,
       S_NUMBER = 32, S_ME = 40, S_THERE, S_LIVE, S_KIND, S_STATE, S_NOW = 48, S_COUNT = 56, S_TEXT = 64, S_YES = 128, S_CHAIN = 192, S_WHO = 256, S_HEAD = 336, S_TAG = 368, S_NAME = 384,
       S_PK = 448, S_EK = S_PK + PK, S_PERIOD = S_EK + EK, S_BOUND = S_PERIOD + 80, S_BOUND2 = S_BOUND + 136, S_REPORT = S_BOUND2 + 136, S_NAMING = S_REPORT + 264 + PK,
       S_NAMING2 = S_NAMING + 8 + TEXT, S_DESC = S_NAMING2 + 8 + TEXT, S_DESC2 = S_DESC + 8 + DESC, SHEET = S_DESC2 + 8 + DESC,
       C_HASH = 0, C_ENDING, C_PLACE, C_VALID, C_YOUNG, C_NAMING, C_COMMITTEE, C_SHARE, C_START, C_REQUEST, C_FRAME, C_ANSWER, C_NONCE };
extern const u64 checks_room; u64 checks_print(const u8 **p); uintptr_t checks_entry(int e);
void checks(int e, const void *io, void *work, u8 *pub, u64 pn, u8 *sec, u64 sn, const u8 *a, u64 an, const u8 *b, u64 bn, const u8 *c, u64 cn, const u8 *d, u64 dn);
