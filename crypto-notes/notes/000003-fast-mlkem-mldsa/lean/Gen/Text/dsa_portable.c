#include <stddef.h>
#include <stdint.h>
#include <string.h>
static inline __attribute__((always_inline)) int opaque(int n) {
  __asm__("" : "+r"(n));
  return n;
}
void fastpq_keccak_seed4_72_portable(uint64_t *s, size_t mask, const uint8_t *seed, const uint64_t *tail); void fastpq_keccak_seed4_136_portable(uint64_t *s, size_t mask, const uint8_t *seed, const uint64_t *tail); void fastpq_keccak_seed4_168_portable(uint64_t *s, size_t mask, const uint8_t *seed, const uint64_t *tail); void fastpq_keccak_seed8_72_portable(uint64_t *s, size_t mask, const uint8_t *seed, const uint64_t *tail); void fastpq_keccak_seed8_136_portable(uint64_t *s, size_t mask, const uint8_t *seed, const uint64_t *tail); void fastpq_keccak_clear_portable(uint64_t *s, size_t mask); void fastpq_keccak_run1_portable(uint64_t *s, uint8_t *out, const uint8_t *in0, const uint8_t *in1, size_t count, size_t step); void fastpq_keccak_run2_portable(uint64_t *s, uint8_t *out, const uint8_t *in0, const uint8_t *in1, size_t count, size_t step); void fastpq_keccak_run3_portable(uint64_t *s, uint8_t *out, const uint8_t *in0, const uint8_t *in1, size_t count, size_t step); void fastpq_keccak_run4_portable(uint64_t *s, uint8_t *out, const uint8_t *in0, const uint8_t *in1, size_t count, size_t step); void fastpq_keccak_run8_portable(uint64_t *s, uint8_t *out, const uint8_t *in0, const uint8_t *in1, size_t count, size_t step); void fastpq_keccak_chain1_portable(uint64_t *s, uint8_t *out, const uint8_t *in0, size_t count); void fastpq_keccak_chain2_portable(uint64_t *s, uint8_t *out, const uint8_t *in0, const uint8_t *in1, size_t count); void fastpq_keccak_one_portable(uint64_t s[25]); void fastpq_keccak_one136_portable(uint64_t s[25], const uint8_t *in, size_t count); void fastpq_keccak_one168_portable(uint64_t s[25], const uint8_t *in, size_t count);
typedef struct { __attribute__((aligned(64))) int16_t c[288]; } kem_poly;
typedef struct { __attribute__((aligned(64))) int16_t c[512]; } kem_factor;
size_t fastpq_kem_sample_portable(kem_poly *a, const uint8_t *bytes, size_t blocks, size_t count); void fastpq_kem_prepare_portable(kem_factor *b, const kem_poly *a); void fastpq_kem_pack12_portable(uint8_t bytes[384], const kem_poly *a); size_t fastpq_kem_unpack12_portable(kem_poly *a, const uint8_t bytes[384]); void fastpq_kem_noise_ntt2_portable(kem_poly *a, const uint8_t *bytes, kem_poly *tmp); void fastpq_kem_noise_prepare2_portable(kem_factor *b, const uint8_t *bytes, kem_poly *tmp); void fastpq_kem_noise_ntt3_portable(kem_poly *a, const uint8_t *bytes, kem_poly *tmp); void fastpq_kem_noise_prepare3_portable(kem_factor *b, const uint8_t *bytes, kem_poly *tmp); void fastpq_kem_expand_ntt10_portable(kem_poly *a, const uint8_t *bytes, kem_poly *tmp); void fastpq_kem_expand_prepare10_portable(kem_factor *b, const uint8_t *bytes, kem_poly *tmp); void fastpq_kem_expand_ntt11_portable(kem_poly *a, const uint8_t *bytes, kem_poly *tmp); void fastpq_kem_expand_prepare11_portable(kem_factor *b, const uint8_t *bytes, kem_poly *tmp); void fastpq_kem_key_row2_portable(uint8_t bytes[384], const kem_poly *a, const kem_factor *b, const kem_poly *e); void fastpq_kem_select2_portable(uint8_t out[32], const uint8_t key[32], const uint8_t other[32], const uint8_t *c, const uint8_t *c2); void fastpq_kem_encrypt_u2_portable(uint8_t *bytes, const kem_poly *a, const kem_factor *b, const uint8_t noise[128], kem_poly *tmp); void fastpq_kem_encrypt_v2_portable(uint8_t *bytes, const kem_poly *a, const kem_factor *b, const uint8_t noise[128], const uint8_t m[32], kem_poly *tmp); void fastpq_kem_decrypt2_portable(uint8_t m[32], const kem_poly *a, const kem_factor *b, const uint8_t *v, kem_poly *tmp); void fastpq_kem_key_row3_portable(uint8_t bytes[384], const kem_poly *a, const kem_factor *b, const kem_poly *e); void fastpq_kem_select3_portable(uint8_t out[32], const uint8_t key[32], const uint8_t other[32], const uint8_t *c, const uint8_t *c2); void fastpq_kem_encrypt_u3_portable(uint8_t *bytes, const kem_poly *a, const kem_factor *b, const uint8_t noise[128], kem_poly *tmp); void fastpq_kem_encrypt_v3_portable(uint8_t *bytes, const kem_poly *a, const kem_factor *b, const uint8_t noise[128], const uint8_t m[32], kem_poly *tmp); void fastpq_kem_decrypt3_portable(uint8_t m[32], const kem_poly *a, const kem_factor *b, const uint8_t *v, kem_poly *tmp); void fastpq_kem_key_row4_portable(uint8_t bytes[384], const kem_poly *a, const kem_factor *b, const kem_poly *e); void fastpq_kem_select4_portable(uint8_t out[32], const uint8_t key[32], const uint8_t other[32], const uint8_t *c, const uint8_t *c2); void fastpq_kem_encrypt_u4_portable(uint8_t *bytes, const kem_poly *a, const kem_factor *b, const uint8_t noise[128], kem_poly *tmp); void fastpq_kem_encrypt_v4_portable(uint8_t *bytes, const kem_poly *a, const kem_factor *b, const uint8_t noise[128], const uint8_t m[32], kem_poly *tmp); void fastpq_kem_decrypt4_portable(uint8_t m[32], const kem_poly *a, const kem_factor *b, const uint8_t *v, kem_poly *tmp);

enum { DSA_Q = 8380417, DSA_SCRATCH = 4096 };
typedef struct { __attribute__((aligned(64))) int32_t c[256]; } dsa_poly, dsa_hat, dsa_low;
typedef struct { __attribute__((aligned(64))) uint8_t b[832]; } dsa_window;
typedef struct { __attribute__((aligned(64))) uint8_t b[1600]; } dsa_tail;
typedef struct { __attribute__((aligned(64))) const uint8_t *at[64]; } dsa_aimed;
typedef size_t dsa_sample_f(int32_t *a, const uint8_t *bytes, size_t blocks, size_t count);
typedef size_t dsa_eta_f(int8_t *s, const uint8_t *bytes, size_t count);
typedef size_t dsa_challenge_f(uint16_t *offsets, const uint8_t *bytes, size_t len, size_t tau);
typedef void dsa_pack_eta_f(uint8_t *out, const int8_t *s);
typedef void dsa_ntt_small_f(dsa_hat *out, const int8_t *s, int32_t *scratch);
typedef void dsa_key_row_f(uint8_t *t1, uint8_t *t0, const dsa_poly *a, const dsa_hat *s, const int8_t *s2, int32_t *scratch);
typedef size_t dsa_windows_f(dsa_window *out, const uint8_t *packed, int32_t *scratch);
typedef void dsa_mask_ntt_f(dsa_hat *out, const uint8_t *mask, int32_t *scratch);
typedef void dsa_commit_row_f(uint8_t *w1, dsa_low *low, const dsa_poly *a, const dsa_hat *y, int32_t *scratch);
typedef void dsa_aim_f(dsa_aimed *out, const uint16_t *offsets, const dsa_window *s);
typedef size_t dsa_r0_f(dsa_low *low, const dsa_aimed *c, size_t further, int32_t *scratch);
typedef size_t dsa_z_f(uint8_t *out, const uint8_t *mask, const dsa_aimed *c, size_t further, int32_t *scratch);
typedef void dsa_prepare_f(dsa_tail *out, const uint8_t *packed, int32_t *scratch);
typedef void dsa_ready_c_f(dsa_tail *out, const uint16_t *offsets, const dsa_tail *t, int32_t *scratch);
typedef size_t dsa_hint_f(uint8_t *bits, const dsa_low *low, const uint8_t *w1, size_t further, const dsa_tail *c, int32_t *scratch);
typedef size_t dsa_z_ntt_f(dsa_hat *out, const uint8_t *packed, int32_t *scratch);
typedef void dsa_verify_c_f(dsa_tail *out, const uint16_t *offsets, const dsa_tail *t, int32_t *scratch, const int8_t *terms);
typedef void dsa_verify_row_f(uint8_t *w1, const dsa_poly *a, const dsa_hat *z, size_t further, const dsa_tail *c, int32_t *scratch);
typedef struct { uint64_t *s; const uint8_t *in; uint8_t *out; } dsa_job;
typedef void dsa_mask_ntt_with_f(dsa_hat *out, const uint8_t *mask, int32_t *scratch, uint64_t *s, const uint8_t *in, uint8_t *jout);
typedef void dsa_commit_row_with_f(uint8_t *w1, dsa_low *low, const dsa_poly *a, const dsa_hat *y, int32_t *scratch, uint64_t *s, const uint8_t *in, uint8_t *jout);
static const int32_t roots[256][2] = {
    {16382, 8395782}, {-3572223, -1830765815}, {3765607, 1929875198}, {3761513, 1927777021},
    {-3201494, -1640767044}, {-2883726, -1477910808}, {-3145678, -1612161320}, {-3201430, -1640734244},
    {-601683, -308362795}, {3542485, 1815525077}, {2682288, 1374673747}, {2129892, 1091570561},
    {3764867, 1929495947}, {-1005239, -515185417}, {557458, 285697463}, {-1221177, -625853735},
    {-3370349, -1727305304}, {-4063053, -2082316400}, {2663378, 1364982364}, {-1674615, -858240904},
    {-3524442, -1806278032}, {-434125, -222489248}, {676590, 346752664}, {-1335936, -684667771},
    {-3227876, -1654287830}, {1714295, 878576921}, {2453983, 1257667337}, {1460718, 748618600},
    {-642628, -329347125}, {-3585098, -1837364258}, {2815639, 1443016191}, {2283733, 1170414139},
    {3602218, 1846138265}, {3182878, 1631226336}, {2740543, 1404529459}, {-3586446, -1838055109},
    {-3110818, -1594295555}, {2101410, 1076973524}, {3704823, 1898723372}, {1159875, 594436433},
    {394148, 202001019}, {928749, 475984260}, {1095468, 561427818}, {-3506380, -1797021249},
    {2071829, 1061813248}, {-4018989, -2059733581}, {3241972, 1661512036}, {2156050, 1104976547},
    {3415069, 1750224323}, {1759347, 901666090}, {-817536, -418987550}, {-3574466, -1831915353},
    {3756790, 1925356481}, {-1935799, -992097815}, {-1716988, -879957084}, {-3950053, -2024403852},
    {-2897314, -1484874664}, {3192354, 1636082790}, {556856, 285388938}, {3870317, 1983539117},
    {2917338, 1495136972}, {1853806, 950076368}, {3345963, 1714807468}, {1858416, 952438995},
    {3073009, 1574918427}, {1277625, 654783359}, {-2635473, -1350681039}, {3852015, 1974159335},
    {4183372, 2143979939}, {-3222807, -1651689966}, {-3121440, -1599739335}, {-274060, -140455867},
    {2508980, 1285853323}, {2028118, 1039411342}, {1937570, 993005454}, {-3815725, -1955560694},
    {2811291, 1440787840}, {-2983781, -1529189038}, {-1109516, -568627424}, {4158088, 2131021878},
    {1528066, 783134478}, {482649, 247357819}, {1148858, 588790216}, {-2962264, -1518161567},
    {-565603, -289871779}, {169688, 86965173}, {2462444, 1262003603}, {-3334383, -1708872713},
    {-4166425, -2135294594}, {-3488383, -1787797779}, {1987814, 1018755525}, {-3197248, -1638590967},
    {1736313, 889861155}, {235407, 120646188}, {-3250154, -1665705315}, {3258457, 1669960606},
    {-2579253, -1321868265}, {1787943, 916321552}, {-2391089, -1225434135}, {-2254727, -1155548552},
    {3482206, 1784632064}, {-4182915, -2143745726}, {-1300016, -666258756}, {-2362063, -1210558298},
    {-1317678, -675310538}, {2461387, 1261461890}, {3035980, 1555941048}, {621164, 318346816},
    {3901472, 1999506068}, {-1226661, -628664287}, {2925816, 1499481951}, {3374250, 1729304568},
    {1356448, 695180180}, {-2775755, -1422575624}, {2683270, 1375177022}, {-2778788, -1424130038},
    {-3467665, -1777179795}, {2312838, 1185330464}, {-653275, -334803717}, {-459163, -235321234},
    {348812, 178766299}, {-327848, -168022240}, {1011223, 518252220}, {-2354215, -1206536194},
    {-3818627, -1957047970}, {-1922253, -985155484}, {-2236726, -1146323031}, {1744507, 894060583},
    {1753, 898413}, {-1935420, -991903578}, {-2659525, -1363007700}, {-1455890, -746144248},
    {2660408, 1363460238}, {-1780227, -912367099}, {-59148, -30313375}, {2772600, 1420958686},
    {1182243, 605900043}, {87208, 44694137}, {636927, 326425360}, {-3965306, -2032221021},
    {-3956745, -2027833504}, {-2296397, -1176904444}, {-3284915, -1683520342}, {-3716946, -1904936414},
    {-27812, -14253662}, {822541, 421552614}, {1009365, 517299994}, {-2454145, -1257750362},
    {-1979497, -1014493059}, {1596822, 818371958}, {-3956944, -2027935492}, {-3759465, -1926727420},
    {-1685153, -863641633}, {-3410568, -1747917558}, {2678278, 1372618620}, {-3768948, -1931587462},
    {-3551006, -1819892093}, {635956, 325927722}, {-250446, -128353682}, {-2455377, -1258381762},
    {-4146264, -2124962073}, {-1772588, -908452108}, {2192938, 1123881663}, {-1727088, -885133339},
    {2387513, 1223601433}, {-3611750, -1851023419}, {-268456, -137583815}, {-3180456, -1629985060},
    {3747250, 1920467227}, {2296099, 1176751719}, {1239911, 635454918}, {-3838479, -1967222129},
    {3195676, 1637785316}, {2642980, 1354528380}, {1254190, 642772911}, {-12417, -6363718},
    {2998219, 1536588520}, {141835, 72690498}, {-89301, -45766801}, {2513018, 1287922800},
    {-1354892, -694382729}, {613238, 314284737}, {-1310261, -671509323}, {-2218467, -1136965286},
    {-458740, -235104446}, {-1921994, -985022747}, {4040196, 2070602178}, {-3472069, -1779436847},
    {2039144, 1045062172}, {-1879878, -963438279}, {-818761, -419615363}, {-2178965, -1116720494},
    {-1623354, -831969619}, {2105286, 1078959975}, {-2374402, -1216882040}, {-2033807, -1042326957},
    {586241, 300448763}, {-1179613, -604552167}, {527981, 270590488}, {-2743411, -1405999311},
    {-1476985, -756955444}, {1994046, 1021949428}, {2491325, 1276805128}, {-1393159, -713994583},
    {507927, 260312805}, {-1187885, -608791570}, {-724804, -371462360}, {-1834526, -940195359},
    {-3033742, -1554794072}, {-338420, -173440395}, {2647994, 1357098057}, {3009748, 1542497137},
    {-2612853, -1339088280}, {4148469, 2126092136}, {749577, 384158533}, {-4022750, -2061661095},
    {3980599, 2040058690}, {2569011, 1316619236}, {-1615530, -827959816}, {1723229, 883155599},
    {1665318, 853476187}, {2028038, 1039370342}, {1163598, 596344473}, {-3369273, -1726753853},
    {3994671, 2047270596}, {-11879, -6087993}, {-1370517, -702390549}, {3020393, 1547952704},
    {3363542, 1723816713}, {214880, 110126092}, {545376, 279505433}, {-770441, -394851342},
    {3105558, 1591599803}, {-1103344, -565464272}, {508145, 260424530}, {-553718, -283780712},
    {860144, 440824168}, {3430436, 1758099917}, {140244, 71875110}, {-1514152, -776003547},
    {-2185084, -1119856484}, {3123762, 1600929361}, {2358373, 1208667171}, {-2193087, -1123958025},
    {-3014420, -1544891539}, {-1716814, -879867909}, {2926054, 1499603926}, {-392707, -201262505},
    {-303005, -155290192}, {3531229, 1809756372}, {-3974485, -2036925262}, {-3773731, -1934038751},
    {1900052, 973777462}, {-781875, -400711272}, {1054478, 540420426}, {-731434, -374860238},
};
typedef struct { int16_t c[768]; } halves;
typedef struct { dsa_hat c; const uint8_t *t; } ready;
enum { Q = DSA_Q, GAMMA88 = (Q - 1) / 88, GAMMA32 = (Q - 1) / 32 };
static int32_t negative(int32_t x) { return x >> opaque(31); }
static int32_t canonical(int32_t x) { return x + (Q & negative(x)); }
static uint32_t beyond(int32_t x, int32_t bound) {
  return (uint32_t)(((uint64_t)(2 * bound - 2) - (uint32_t)(x + bound - 1)) >> opaque(63));
}
static int32_t times(int32_t x, const int32_t w[2]) {
  int64_t quotient = ((int64_t)x * w[1] + ((int64_t)1 << 31)) >> 32;
  return (int32_t)((int64_t)x * w[0] - quotient * Q);
}
static int32_t montgomery(int64_t x) {
  int32_t m = (int32_t)((uint32_t)x * 58728449u);
  return (int32_t)((x - (int64_t)m * Q) >> 32);
}
static void ntt(int32_t *f) {
  for (unsigned len = 128, k = 1; len; len /= 2)
    for (unsigned start = 0; start < 256; start += 2 * len, k++)
      for (unsigned j = start; j < start + len; j++) {
        int32_t t = times(f[j + len], roots[k]);
        f[j + len] = f[j] - t;
        f[j] += t;
      }
}
static void row(int32_t *w, const dsa_poly *a, const dsa_hat *b, unsigned n, const dsa_hat *c, const dsa_hat *t) {
  for (unsigned j = 0; j < 256; j++) {
    int64_t sum = c ? (int64_t)c->c[j] * t->c[j] : 0;
    for (unsigned i = 0; i < n; i++) sum += (int64_t)a[i].c[j] * b[i].c[j];
    w[j] = montgomery(sum);
  }
  for (unsigned len = 1, k = 255; len < 256; len *= 2)
    for (unsigned start = 0; start < 256; start += 2 * len, k--)
      for (unsigned j = start; j < start + len; j++) {
        int32_t t = w[j + len] - w[j];
        w[j] += w[j + len];
        w[j + len] = times(t, roots[k]);
      }
  for (unsigned j = 0; j < 256; j++) w[j] = times(w[j], roots[0]);
}
static void pack(uint8_t *out, const int32_t *x, unsigned bits) {
  uint64_t held = 0;
  for (unsigned j = 0, n = 0; j < 256; j++)
    for (held |= (uint64_t)((uint32_t)x[j] & ((1u << bits) - 1)) << n, n += bits; n >= 8; n -= 8, held >>= 8) *out++ = (uint8_t)held;
}
static void unpack(int32_t *x, const uint8_t *in, unsigned bits) {
  uint64_t held = 0;
  for (unsigned j = 0, n = 0; j < 256; j++, n -= bits, held >>= bits) {
    for (; n < bits; n += 8) held |= (uint64_t)*in++ << n;
    x[j] = (int32_t)(held & ((1u << bits) - 1));
  }
}
static int32_t decompose(int32_t *r0, int32_t r, int32_t gamma) {
  uint64_t inverse = ((uint64_t)1 << 48) / (uint64_t)(2 * gamma) + 1;
  int32_t r1 = (int32_t)((uint64_t)(r + gamma - 1) * inverse >> 48);
  int32_t top = negative((Q - 1) / (2 * gamma) - 1 - r1);
  *r0 = r - r1 * 2 * gamma + top;
  return r1 & ~top;
}
static void pack_eta(uint8_t *out, const int8_t *s, int eta) {
  int32_t x[256];
  for (unsigned j = 0; j < 256; j++) x[j] = eta - s[j];
  pack(out, x, eta == 2 ? 3 : 4);
}
void fastpq_dsa_pack_eta2_portable(uint8_t *out, const int8_t *s) { pack_eta(out, s, 2); }
void fastpq_dsa_pack_eta4_portable(uint8_t *out, const int8_t *s) { pack_eta(out, s, 4); }
void fastpq_dsa_ntt_small_portable(dsa_hat *out, const int8_t *s, int32_t *scratch) {
  (void)scratch;
  for (unsigned j = 0; j < 256; j++) out->c[j] = s[j];
  ntt(out->c);
}
static void key_row(uint8_t *t1, uint8_t *t0, const dsa_poly *a, const dsa_hat *s, const int8_t *s2, int32_t *t, unsigned l) {
  int32_t *high = t + 256;
  row(t, a, s, l, 0, 0);
  for (unsigned j = 0; j < 256; j++) {
    int32_t r = canonical(t[j] + s2[j]);
    high[j] = (r + 4095) >> 13;
    t[j] = 4096 - (r - (high[j] << 13));
  }
  pack(t1, high, 10);
  pack(t0, t, 13);
}
static unsigned windows(dsa_window *out, const uint8_t *packed, int32_t *x, int eta) {
  uint32_t bad = 0;
  unpack(x, packed, eta == 2 ? 3 : 4);
  for (unsigned j = 0; j < 256; j++) {
    bad |= (uint32_t)(2 * eta - x[j]) >> opaque(31);
    x[256 + j] = 2 * eta - x[j];
    x[512 + j] = x[j];
  }
  for (unsigned t = 0; t < 640; t++) out->b[t] = (uint8_t)(x[t] + 16 * x[t + 128]);
  return bad;
}
size_t fastpq_dsa_windows2_portable(dsa_window *out, const uint8_t *packed, int32_t *scratch) { return windows(out, packed, scratch, 2); }
size_t fastpq_dsa_windows4_portable(dsa_window *out, const uint8_t *packed, int32_t *scratch) { return windows(out, packed, scratch, 4); }
static void gather(uint8_t *terms, const dsa_aimed *c, size_t further, size_t bytes, size_t tau) {
  for (size_t n = 0; n < tau; n++) memcpy(terms + bytes * n, c->at[n] + further, bytes);
}
static void small_product(int32_t *sum, const uint8_t *terms, unsigned tau) {
  memset(sum, 0, 1024);
  for (unsigned n = 0; n < tau; n++)
    for (unsigned j = 0; j < 128; j++) {
      sum[j] += terms[128 * n + j] & 15;
      sum[128 + j] += terms[128 * n + j] >> 4;
    }
}
static unsigned unpack_ntt(dsa_hat *out, const uint8_t *packed, unsigned log_gamma1, int32_t beta) {
  uint32_t bad = 0;
  unpack(out->c, packed, log_gamma1 + 1);
  for (unsigned j = 0; j < 256; j++) {
    out->c[j] = (1 << log_gamma1) - out->c[j];
    bad |= beyond(out->c[j], (1 << log_gamma1) - beta);
  }
  ntt(out->c);
  return bad;
}
void fastpq_dsa_mask_ntt17_portable(dsa_hat *out, const uint8_t *mask, int32_t *scratch) { (void)scratch, unpack_ntt(out, mask, 17, 0); }
void fastpq_dsa_mask_ntt19_portable(dsa_hat *out, const uint8_t *mask, int32_t *scratch) { (void)scratch, unpack_ntt(out, mask, 19, 0); }
static void commit_row(uint8_t *w1, dsa_low *low, const dsa_poly *a, const dsa_hat *y, int32_t *high, unsigned l, int32_t gamma) {
  row(low->c, a, y, l, 0, 0);
  for (unsigned j = 0; j < 256; j++) high[j] = decompose(&low->c[j], canonical(low->c[j]), gamma);
  pack(w1, high, gamma == GAMMA88 ? 6 : 4);
}
static size_t r0(dsa_low *low, const uint8_t *terms, int32_t *cs, unsigned tau, int32_t beta, int32_t bound) {
  uint32_t bad = 0;
  small_product(cs, terms, tau);
  for (unsigned j = 0; j < 256; j++) {
    low->c[j] -= cs[j] - beta;
    bad |= beyond(low->c[j], bound);
  }
  return bad;
}
static size_t z(uint8_t *out, const uint8_t *mask, const uint8_t *terms, int32_t *x, unsigned tau, unsigned log_gamma1, int32_t beta) {
  int32_t *cs = x + 256;
  uint32_t bad = 0;
  small_product(cs, terms, tau);
  unpack(x, mask, log_gamma1 + 1);
  for (unsigned j = 0; j < 256; j++) {
    x[j] -= cs[j] - beta;
    bad |= beyond(x[j] - (1 << log_gamma1), (1 << log_gamma1) - beta);
  }
  pack(out, x, log_gamma1 + 1);
  return bad;
}
void fastpq_dsa_prepare_t0_portable(dsa_tail *out, const uint8_t *packed, int32_t *scratch) {
  int32_t *x = scratch;
  int16_t *window = ((halves *)out)->c;
  unpack(x, packed, 13);
  for (unsigned j = 0; j < 256; j++) {
    window[256 + j] = (int16_t)(4096 - x[j]);
    window[j] = (int16_t)(x[j] - 4096);
    window[512 + j] = window[j];
  }
}
static size_t hint(uint8_t *bits, const dsa_low *low, const uint8_t *w1, const uint8_t *terms, int32_t *ct, unsigned tau, int32_t gamma) {
  int32_t *high = ct + 256, ones = 0;
  int16_t t;
  uint32_t bad = 0;
  memset(ct, 0, 1024);
  for (unsigned n = 0; n < tau; n++)
    for (unsigned j = 0; j < 256; j++, terms += 2) {
      memcpy(&t, terms, 2);
      ct[j] += t;
    }
  unpack(high, w1, gamma == GAMMA88 ? 6 : 4);
  for (unsigned j = 0; j < 256; j++) {
    int32_t x = low->c[j] + ct[j];
    bad |= beyond(ct[j], gamma);
    high[j] = (uint32_t)((gamma - x) | (x + gamma + negative(-high[j]))) >> opaque(31);
    ones += high[j];
  }
  pack(bits, high, 1);
  return (unsigned)ones + 1024 * bad;
}
void fastpq_dsa_prepare_t1_portable(dsa_tail *out, const uint8_t *packed, int32_t *scratch) {
  (void)scratch;
  int32_t *x = ((dsa_hat *)out)->c;
  unpack(x, packed, 10);
  for (unsigned j = 0; j < 256; j++) x[j] *= -8192;
  ntt(x);
}
static __attribute__((noinline)) void verify_c(dsa_hat *out, int32_t *scratch, const int8_t *terms) {
  (void)scratch;
  for (unsigned j = 0; j < 256; j++) out->c[j] = terms[j];
  ntt(out->c);
}
static void verify_row(uint8_t *w1, const dsa_poly *a, const dsa_hat *z, const dsa_hat *c, const dsa_hat *t, int32_t *w,
                       unsigned l, int32_t gamma) {
  int32_t *h = w + 256, m = (Q - 1) / (2 * gamma);
  uint64_t inverse = ((uint64_t)1 << 48) / (uint64_t)gamma + 1;
  row(w, a, z, l, c, t);
  unpack(h, w1, 1);
  for (unsigned j = 0; j < 256; j++) {
    int32_t half = (int32_t)((uint64_t)(canonical(w[j]) + gamma - 1) * inverse >> 48);
    half &= negative(half - 2 * m);
    int32_t high = half >> 1, moved = 2 * half - 3 * high - 1;
    moved += m & negative(moved);
    moved &= negative(moved - m);
    w[j] = high ^ (-h[j] & (high ^ moved));
  }
  pack(w1, w, gamma == GAMMA88 ? 6 : 4);
}
void fastpq_dsa_key_row44_portable(uint8_t *t1, uint8_t *t0, const dsa_poly *a, const dsa_hat *s, const int8_t *s2, int32_t *scratch) { key_row(t1, t0, a, s, s2, scratch, 4); } void fastpq_dsa_commit_row44_portable(uint8_t *w1, dsa_low *low, const dsa_poly *a, const dsa_hat *y, int32_t *scratch) { commit_row(w1, low, a, y, scratch, 4, GAMMA88); } static __attribute__((noinline)) size_t fastpq_dsa_r0_44_terms_portable (dsa_low *low, const uint8_t *terms, int32_t *scratch) { return r0(low, terms, scratch, 39, 78, GAMMA88 - 78); } size_t fastpq_dsa_r0_44_portable(dsa_low *low, const dsa_aimed *c, size_t further, int32_t *scratch) { uint8_t terms[128 * 39]; gather(terms, c, further, 128, 39); size_t result = fastpq_dsa_r0_44_terms_portable(low, terms, scratch); memset(terms, 0, sizeof terms); __asm__ volatile("" : : "r"(terms) : "memory"); return result; } static __attribute__((noinline)) size_t fastpq_dsa_z_44_terms_portable (uint8_t *out, const uint8_t *mask, const uint8_t *terms, int32_t *scratch) { return z(out, mask, terms, scratch, 39, 17, 78); } size_t fastpq_dsa_z_44_portable(uint8_t *out, const uint8_t *mask, const dsa_aimed *c, size_t further, int32_t *scratch) { uint8_t terms[128 * 39]; gather(terms, c, further, 128, 39); size_t result = fastpq_dsa_z_44_terms_portable(out, mask, terms, scratch); memset(terms, 0, sizeof terms); __asm__ volatile("" : : "r"(terms) : "memory"); return result; } void fastpq_dsa_aim44_portable(dsa_aimed *out, const uint16_t *offsets, const dsa_window *s) { for (size_t n = 0; n < 39; n++) out->at[n] = (const uint8_t *)s + offsets[n]; } void fastpq_dsa_hint_c44_portable(dsa_aimed *out, const uint16_t *offsets, const uint16_t *t, int32_t *scratch) { (void)scratch; for (size_t n = 0; n < 39; n++) ((dsa_aimed *)out)->at[n] = (const uint8_t *)((const uint16_t *)t + offsets[n]); } void fastpq_dsa_verify_c44_portable(ready *out, const uint16_t *offsets, const dsa_tail *t, int32_t *scratch, const int8_t *terms) { (void)offsets; verify_c(&((ready *)out)->c, scratch, terms); ((ready *)out)->t = (const uint8_t *)t; } static __attribute__((noinline)) size_t fastpq_dsa_hint44_terms_portable (uint8_t *bits, const dsa_low *low, const uint8_t *w1, const uint8_t *terms, int32_t *scratch) { return hint(bits, low, w1, terms, scratch, 39, GAMMA88); } size_t fastpq_dsa_hint44_portable(uint8_t *bits, const dsa_low *low, const uint8_t *w1, size_t further, const dsa_aimed *c, int32_t *scratch) { uint8_t terms[512 * 39]; gather(terms, (const dsa_aimed *)c, further, 512, 39); size_t result = fastpq_dsa_hint44_terms_portable(bits, low, w1, terms, scratch); memset(terms, 0, sizeof terms); __asm__ volatile("" : : "r"(terms) : "memory"); return result; } size_t fastpq_dsa_z_ntt44_portable(dsa_hat *out, const uint8_t *packed, int32_t *scratch) { return (void)scratch, unpack_ntt(out, packed, 17, 78); } static __attribute__((noinline)) void fastpq_dsa_verify_row44_terms_portable(uint8_t *w1, const dsa_poly *a, const dsa_hat *z, const dsa_hat *c, const dsa_hat *t, int32_t *scratch) { verify_row(w1, a, z, c, t, scratch, 4, GAMMA88); } void fastpq_dsa_verify_row44_portable(uint8_t *w1, const dsa_poly *a, const dsa_hat *z, size_t further, const ready *c, int32_t *scratch) { dsa_hat t; memcpy(&t, ((const ready *)c)->t + further, sizeof t); fastpq_dsa_verify_row44_terms_portable(w1, a, z, &((const ready *)c)->c, &t, scratch); }
void fastpq_dsa_key_row65_portable(uint8_t *t1, uint8_t *t0, const dsa_poly *a, const dsa_hat *s, const int8_t *s2, int32_t *scratch) { key_row(t1, t0, a, s, s2, scratch, 5); } void fastpq_dsa_commit_row65_portable(uint8_t *w1, dsa_low *low, const dsa_poly *a, const dsa_hat *y, int32_t *scratch) { commit_row(w1, low, a, y, scratch, 5, GAMMA32); } static __attribute__((noinline)) size_t fastpq_dsa_r0_65_terms_portable (dsa_low *low, const uint8_t *terms, int32_t *scratch) { return r0(low, terms, scratch, 49, 196, GAMMA32 - 196); } size_t fastpq_dsa_r0_65_portable(dsa_low *low, const dsa_aimed *c, size_t further, int32_t *scratch) { uint8_t terms[128 * 49]; gather(terms, c, further, 128, 49); size_t result = fastpq_dsa_r0_65_terms_portable(low, terms, scratch); memset(terms, 0, sizeof terms); __asm__ volatile("" : : "r"(terms) : "memory"); return result; } static __attribute__((noinline)) size_t fastpq_dsa_z_65_terms_portable (uint8_t *out, const uint8_t *mask, const uint8_t *terms, int32_t *scratch) { return z(out, mask, terms, scratch, 49, 19, 196); } size_t fastpq_dsa_z_65_portable(uint8_t *out, const uint8_t *mask, const dsa_aimed *c, size_t further, int32_t *scratch) { uint8_t terms[128 * 49]; gather(terms, c, further, 128, 49); size_t result = fastpq_dsa_z_65_terms_portable(out, mask, terms, scratch); memset(terms, 0, sizeof terms); __asm__ volatile("" : : "r"(terms) : "memory"); return result; } void fastpq_dsa_aim65_portable(dsa_aimed *out, const uint16_t *offsets, const dsa_window *s) { for (size_t n = 0; n < 49; n++) out->at[n] = (const uint8_t *)s + offsets[n]; } void fastpq_dsa_hint_c65_portable(dsa_aimed *out, const uint16_t *offsets, const uint16_t *t, int32_t *scratch) { (void)scratch; for (size_t n = 0; n < 49; n++) ((dsa_aimed *)out)->at[n] = (const uint8_t *)((const uint16_t *)t + offsets[n]); } void fastpq_dsa_verify_c65_portable(ready *out, const uint16_t *offsets, const dsa_tail *t, int32_t *scratch, const int8_t *terms) { (void)offsets; verify_c(&((ready *)out)->c, scratch, terms); ((ready *)out)->t = (const uint8_t *)t; } static __attribute__((noinline)) size_t fastpq_dsa_hint65_terms_portable (uint8_t *bits, const dsa_low *low, const uint8_t *w1, const uint8_t *terms, int32_t *scratch) { return hint(bits, low, w1, terms, scratch, 49, GAMMA32); } size_t fastpq_dsa_hint65_portable(uint8_t *bits, const dsa_low *low, const uint8_t *w1, size_t further, const dsa_aimed *c, int32_t *scratch) { uint8_t terms[512 * 49]; gather(terms, (const dsa_aimed *)c, further, 512, 49); size_t result = fastpq_dsa_hint65_terms_portable(bits, low, w1, terms, scratch); memset(terms, 0, sizeof terms); __asm__ volatile("" : : "r"(terms) : "memory"); return result; } size_t fastpq_dsa_z_ntt65_portable(dsa_hat *out, const uint8_t *packed, int32_t *scratch) { return (void)scratch, unpack_ntt(out, packed, 19, 196); } static __attribute__((noinline)) void fastpq_dsa_verify_row65_terms_portable(uint8_t *w1, const dsa_poly *a, const dsa_hat *z, const dsa_hat *c, const dsa_hat *t, int32_t *scratch) { verify_row(w1, a, z, c, t, scratch, 5, GAMMA32); } void fastpq_dsa_verify_row65_portable(uint8_t *w1, const dsa_poly *a, const dsa_hat *z, size_t further, const ready *c, int32_t *scratch) { dsa_hat t; memcpy(&t, ((const ready *)c)->t + further, sizeof t); fastpq_dsa_verify_row65_terms_portable(w1, a, z, &((const ready *)c)->c, &t, scratch); }
void fastpq_dsa_key_row87_portable(uint8_t *t1, uint8_t *t0, const dsa_poly *a, const dsa_hat *s, const int8_t *s2, int32_t *scratch) { key_row(t1, t0, a, s, s2, scratch, 7); } void fastpq_dsa_commit_row87_portable(uint8_t *w1, dsa_low *low, const dsa_poly *a, const dsa_hat *y, int32_t *scratch) { commit_row(w1, low, a, y, scratch, 7, GAMMA32); } static __attribute__((noinline)) size_t fastpq_dsa_r0_87_terms_portable (dsa_low *low, const uint8_t *terms, int32_t *scratch) { return r0(low, terms, scratch, 60, 120, GAMMA32 - 120); } size_t fastpq_dsa_r0_87_portable(dsa_low *low, const dsa_aimed *c, size_t further, int32_t *scratch) { uint8_t terms[128 * 60]; gather(terms, c, further, 128, 60); size_t result = fastpq_dsa_r0_87_terms_portable(low, terms, scratch); memset(terms, 0, sizeof terms); __asm__ volatile("" : : "r"(terms) : "memory"); return result; } static __attribute__((noinline)) size_t fastpq_dsa_z_87_terms_portable (uint8_t *out, const uint8_t *mask, const uint8_t *terms, int32_t *scratch) { return z(out, mask, terms, scratch, 60, 19, 120); } size_t fastpq_dsa_z_87_portable(uint8_t *out, const uint8_t *mask, const dsa_aimed *c, size_t further, int32_t *scratch) { uint8_t terms[128 * 60]; gather(terms, c, further, 128, 60); size_t result = fastpq_dsa_z_87_terms_portable(out, mask, terms, scratch); memset(terms, 0, sizeof terms); __asm__ volatile("" : : "r"(terms) : "memory"); return result; } void fastpq_dsa_aim87_portable(dsa_aimed *out, const uint16_t *offsets, const dsa_window *s) { for (size_t n = 0; n < 60; n++) out->at[n] = (const uint8_t *)s + offsets[n]; } void fastpq_dsa_hint_c87_portable(dsa_aimed *out, const uint16_t *offsets, const uint16_t *t, int32_t *scratch) { (void)scratch; for (size_t n = 0; n < 60; n++) ((dsa_aimed *)out)->at[n] = (const uint8_t *)((const uint16_t *)t + offsets[n]); } void fastpq_dsa_verify_c87_portable(ready *out, const uint16_t *offsets, const dsa_tail *t, int32_t *scratch, const int8_t *terms) { (void)offsets; verify_c(&((ready *)out)->c, scratch, terms); ((ready *)out)->t = (const uint8_t *)t; } static __attribute__((noinline)) size_t fastpq_dsa_hint87_terms_portable (uint8_t *bits, const dsa_low *low, const uint8_t *w1, const uint8_t *terms, int32_t *scratch) { return hint(bits, low, w1, terms, scratch, 60, GAMMA32); } size_t fastpq_dsa_hint87_portable(uint8_t *bits, const dsa_low *low, const uint8_t *w1, size_t further, const dsa_aimed *c, int32_t *scratch) { uint8_t terms[512 * 60]; gather(terms, (const dsa_aimed *)c, further, 512, 60); size_t result = fastpq_dsa_hint87_terms_portable(bits, low, w1, terms, scratch); memset(terms, 0, sizeof terms); __asm__ volatile("" : : "r"(terms) : "memory"); return result; } size_t fastpq_dsa_z_ntt87_portable(dsa_hat *out, const uint8_t *packed, int32_t *scratch) { return (void)scratch, unpack_ntt(out, packed, 19, 120); } static __attribute__((noinline)) void fastpq_dsa_verify_row87_terms_portable(uint8_t *w1, const dsa_poly *a, const dsa_hat *z, const dsa_hat *c, const dsa_hat *t, int32_t *scratch) { verify_row(w1, a, z, c, t, scratch, 7, GAMMA32); } void fastpq_dsa_verify_row87_portable(uint8_t *w1, const dsa_poly *a, const dsa_hat *z, size_t further, const ready *c, int32_t *scratch) { dsa_hat t; memcpy(&t, ((const ready *)c)->t + further, sizeof t); fastpq_dsa_verify_row87_terms_portable(w1, a, z, &((const ready *)c)->c, &t, scratch); }
