// Constants of the chain (Appendix A of the recursive design's specification) and of the tie's own hashes
struct W { u128 a, b; };
enum { tANCHOR = 17, tNODE = 18, tTXID = 21, tCHUNK = 22, tCELLS = 37, tMEMO = 38, tSTAMP = 57, tHEAD = 58, tPAIRS = 59, tPROVING = 60,
       tBLOCK = 61, tWTXID = 63, tNONCE = 251 };
enum { LEAFD = 15, START = 16, ENTRY = 57, VERSION = 9, BRANCH = 7, TAGBITS = 27, MARKBITS = 15, WINDOW = 512 };
// the tie's own chains are compressions with these counters
enum { HI = 0x7469, cLIST = 1, cVALUE, cBOUNDS, cFILTER, cFOLD };
static u128 TAGCV[256][2], LISTIV[2], CHAINID[2];
static void chain_init() {
  u32 o[16];
  u64 b[16] = {0x00687361682d7170, 2, 0, 1, 0, 0, 0, 0, 0, 12, 25, 32, 2100000000000000}; // test network 1, pid 0
  b3(CHAINID, 32, b, 128);
  R(t, 256) {
    u64 m[8] = {0x00687361682d7170, 0, (u64)t, 1};
    memcpy(m + 4, CHAINID, 32);
    b3c(B3IV, (u32 *)m, 0, 64, 1, o);
    memcpy(TAGCV[t], o, 32);
  }
  memcpy(LISTIV, B3IV, 32);
}
