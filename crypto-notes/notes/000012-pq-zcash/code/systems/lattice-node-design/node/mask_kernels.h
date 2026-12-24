// masked-column kernels. link: mask_kernels.o kernels.o -lcrypto -lgmpxx -lgmp
#pragma once
#include "kernels.h"
#include "vectors.h"
struct Rng {
  void* c = 0;
  alignas(64) unsigned char b[8192 + 64];
  int o = 8192;
  void seed(const unsigned char k[32], u64 stream);
  void fill();  // ChaCha20
  inline const unsigned char* get(int n) {
    if (o + n > 8192) fill();
    const unsigned char* p = b + o;
    o += n;
    return p;
  }  // n<=8192
  inline u64 u() {
    u64 x;
    memcpy(&x, get(8), 8);
    return x;
  }
  inline unsigned h() {
    unsigned short x;
    memcpy(&x, get(2), 2);
    return x;
  }
  F f() {
    for (;;) {
      F a;
      memcpy(a.l, get(32), 32);
      a.l[3] &= ~0ULL >> 1;
      if (csub(a.l[0], a.l[1], a.l[2], a.l[3]) == a) return a;
    }
  }  // uniform mod p
  double d() { return (u() >> 11) * 0x1p-53; }
};
void sampE(Rng&, const F* e, int stride, double s, int16_t* col);
void sampZ(Rng&, const int32_t* z, double s, int16_t* const* col);
void sampG(Rng&, double s, int16_t* c, int n);
void commit16(const int16_t* const* c, int k, F* U);
void evalV16(const int16_t* const* c, int k, const F* w, F* V);
void fold16(const int16_t* const* c, int k, const int8_t* ch, int32_t* z);
double opn2(const int8_t* c, const int* id, int n, const double* wt);
// exact rejection step: 1 with probability min(1,rho_s0(y+v)/(M rho_s0(y))), v=(cg/G2)*z, cg integers (<2^23), s0 as in
// sampG (6500..10000); o (may be 0) = <y,v>,|v|^2,exponent
bool keepx(Rng&, const int16_t* y, const int32_t* z, const i64* cg, i64 G2, double s0, double lnM, double* o);
void commitM(const Col* c8, int k8, F* U8, const int16_t* const* c16, int k16,
             F* U16);  // byte and int16 columns in ONE key sweep; k8+k16+(wide columns)<=42, k16<=34
extern __int128 mk_padd;
extern std::vector<std::pair<int16_t*, int>>
    mk_ov;  // cells of a wide column beyond int16: (cell, excess), carried exactly by the caller
