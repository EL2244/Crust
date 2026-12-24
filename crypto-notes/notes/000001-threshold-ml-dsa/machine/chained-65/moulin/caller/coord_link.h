/* The coordinator's test of keys. */
/* The modulus check of FIPS 203 (section 7.2) on n encapsulation keys, and a value other than zero in each block of 32 coefficients: anyone reads
   what is encapsulated to a blank key. A key from key generation has a block of zeros with a chance under 2^-369. */
static int valid_keys(const uint8_t *ek, int n) {
  for (; n > 0; n--, ek += EK) for (int b = 0; b < EK - 32; b += 48) { int any = 0;
    for (const uint8_t *x = ek + b; x < ek + b + 48; x += 3) { if ((x[0] | (x[1] & 15) << 8) >= 3329 || (x[1] >> 4 | x[2] << 4) >= 3329) return 0; any |= x[0] | x[1] | x[2]; }
    if (!any) return 0; }
  return 1;
}
