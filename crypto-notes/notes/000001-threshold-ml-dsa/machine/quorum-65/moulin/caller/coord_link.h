/* The coordinator's side of the links, and its test of keys. */
/* The state of a link: key; nonces of coordinator and party (32 bytes each), number and index of the party; the hash of all requests and answers. */
typedef struct { u8 key[64], who[73], th[64]; } line;
void sha3_512(u8 out[64], const u8 *a, u64 n), digest(u8 out[64], const u8 *a, u64 n, const u8 *b, u64 m),
     hmac(u8 out[64], const u8 key[64], const u8 *a, u64 n);
static int same(const u8 *a, const u8 *b, size_t n) { volatile u8 d = 0; for (size_t i = 0; i < n; i++) d |= a[i] ^ b[i]; return !d; }
static void nonce(line *k, int place) {                /* no coins leave as they are */
  u8 x[81], t[64]; struct timespec s; if (clock_gettime(CLOCK_REALTIME, &s)) die("clock");
  x[0] = (u8)(2 + place); put(x + 1, 8, (u64)s.tv_sec); put(x + 9, 8, (u64)s.tv_nsec); coins(x + 17, 64);
  hmac(t, k->key, x, 81); memcpy(k->who + 32 * place, t, 32); wipe(x, 81);
}
static void tag_request(const line *k, u64 no, const u8 h[64], u8 tag[64]) {      /* h: the digest of the frame */
  u8 x[sizeof MARK + 145] = "\0" MARK, *y = x + sizeof MARK; memcpy(y, k->who, 73); put(y + 73, 8, no); memcpy(y + 81, h, 64); hmac(tag, k->key, x, sizeof x);
}
static void tag_answer(line *k, const u8 h[64], const u8 g[64], u8 tag[64]) {      /* moves th by the digests of request and answer */
  u8 x[192]; memcpy(x, k->th, 64); memcpy(x + 64, h, 64); memcpy(x + 128, g, 64); sha3_512(k->th, x, 192);
  x[0] = 1; memcpy(x + 1, k->who, 73); memcpy(x + 74, k->th, 64); hmac(tag, k->key, x, 138);
}
/* The modulus check of FIPS 203 (section 7.2) on n encapsulation keys, and a value other than zero in each block of 32 coefficients: anyone reads
   what is encapsulated to a blank key. A key from key generation has a block of zeros with a chance under 2^-369. */
static int valid_keys(const uint8_t *ek, int n) {
  for (; n > 0; n--, ek += EK) for (int b = 0; b < EK - 32; b += 48) { int any = 0;
    for (const uint8_t *x = ek + b; x < ek + b + 48; x += 3) { if ((x[0] | (x[1] & 15) << 8) >= 3329 || (x[1] >> 4 | x[2] << 4) >= 3329) return 0; any |= x[0] | x[1] | x[2]; }
    if (!any) return 0; }
  return 1;
}
