/* Squarings modulo p = 2^521 − 1 on public values by 52-bit multiply-adds, one element in each lane. The includer defines
 * V, the type of a vector of 64-bit lanes; LO(s, a, b) and HI(s, a, b), which add to s the low and the high 52 bits of the
 * product of the low 52 bits of a and b; NAME(f); and HEAD, the attributes. RARE is as in squarings384.h. */

/* ten takes n steps x → ±2x² on ten limbs of 52 bits, x < 2^520. What lies above the 52 bits of a limb does not count.
 * As 2^520 = 1/2, column k of 2x² is 4 times the halves of products of different limbs at place k, twice those of squares
 * there and of different limbs at place k + 10, and once those of squares there. Each carry moves one limb up, once, and
 * a limb that overflows by it loses the carry. If the bit of weight 2^520 is set, all limbs are complemented, since
 * 2^520 + x = −(2^520 − 1 − x). */
HEAD void NAME(ten)(V *to, long n) {
  V x[10], s[10];
  UNROLL for (int k = 0; k < 10; k++) x[k] = to[k];
  for (; n > 0; n--) {
    UNROLL for (int k = 0; k < 10; k++) s[k] = x[0] ^ x[0];
    UNROLL for (int weight = 4; weight > 0; weight /= 2) {
      UNROLL for (int i = 0; i < 10; i++) UNROLL for (int j = i; j < 10; j++) {
        if (weight == 4 >> (i == j) >> (i + j >= 10)) s[(i + j) % 10] = LO(s[(i + j) % 10], x[i], x[j]);
        if (weight == 4 >> (i == j) >> (i + j + 1 >= 10)) s[(i + j + 1) % 10] = HI(s[(i + j + 1) % 10], x[i], x[j]);
      }
      UNROLL for (int k = 0; k < 10 && weight > 1; k++) s[k] += s[k];
    }
    V flip = -(s[9] >> 52 & 1);
    UNROLL for (int k = 0; k < 10; k++) {
      V carry = k ? s[k - 1] >> 52 : s[9] >> 53;
      RARE(s[k], carry, 52);
      x[k] = (s[k] + carry) ^ flip;
    }
  }
  UNROLL for (int k = 0; k < 10; k++) to[k] = x[k];
}

#ifdef PICK
/* halves takes the steps of ten on x = A + 2^260·B, with limb k of A and of B in two adjacent lanes of vector k. Then
 * 2x² = 2A² + B² + 4AB·2^260. The lanes of u hold A² and B², and those of v add up to 2AB. The columns are those of ten.
 * PICK(x, y, a, b) has lane a of x and lane b of y in each pair of lanes, and PAIR(a, b) the numbers a and b. */
HEAD void NAME(halves)(V *to, long n) {
  V x[5], y[5], u[10], v[10], s[5];
  UNROLL for (int k = 0; k < 5; k++) x[k] = to[k];
  for (; n > 0; n--) {
    UNROLL for (int k = 0; k < 5; k++) y[k] = PICK(x[k], x[k], 1, 0);
    UNROLL for (int k = 0; k < 10; k++) u[k] = v[k] = x[0] ^ x[0];
    UNROLL for (int i = 0; i < 5; i++) UNROLL for (int j = i + 1; j < 5; j++) {
      u[i + j] = LO(u[i + j], x[i], x[j]), u[i + j + 1] = HI(u[i + j + 1], x[i], x[j]);
      v[i + j] = LO(v[i + j], x[i], y[j]), v[i + j + 1] = HI(v[i + j + 1], x[i], y[j]);
    }
    UNROLL for (int k = 0; k < 10; k++) u[k] += u[k], v[k] += v[k];
    UNROLL for (int i = 0; i < 5; i++) {
      u[2 * i] = LO(u[2 * i], x[i], x[i]), u[2 * i + 1] = HI(u[2 * i + 1], x[i], x[i]);
      v[2 * i] = LO(v[2 * i], x[i], y[i]), v[2 * i + 1] = HI(v[2 * i + 1], x[i], y[i]);
    }
    UNROLL for (int k = 0; k < 5; k++) {
      V low = (u[k] << PAIR(1, 0)) + v[k + 5], high = (u[k + 5] << PAIR(1, 0)) + (v[k] + v[k]);
      s[k] = PICK(low, high, 0, 0) + PICK(low, high, 1, 1); /* columns k and k + 5 */
    }
    V flip = -(PICK(s[4], s[4], 1, 1) >> 52 & 1);
    UNROLL for (int k = 0; k < 5; k++) x[k] = (s[k] + (k ? s[k - 1] >> 52 : PICK(s[4], s[4], 1, 0) >> PAIR(53, 52))) ^ flip;
  }
  UNROLL for (int k = 0; k < 5; k++) to[k] = x[k];
}
#endif

/* eleven takes n exact squarings on eleven limbs of 48 bits, each below 2^49. A high half lies 4 bits above its place,
 * and place 11 has the weight 2^528 = 2^7. Columns stay below 2^63. */
HEAD void NAME(eleven)(V *to, long n) {
  V x[11], twice[11], s[11];
  UNROLL for (int k = 0; k < 11; k++) x[k] = to[k];
  for (; n > 0; n--) {
    UNROLL for (int k = 1; k < 11; k++) twice[k] = x[k] + x[k];
    UNROLL for (int k = 0; k < 11; k++) {
      V low[2] = {x[0] ^ x[0], x[0] ^ x[0]}, high[2] = {low[0], low[0]};
      UNROLL for (int i = 0; i < 11; i++) UNROLL for (int j = i; j < 11; j++) {
        if ((i + j) % 11 == k) low[i + j >= 11] = LO(low[i + j >= 11], x[i], i < j ? twice[j] : x[j]);
        if ((i + j + 1) % 11 == k) high[i + j >= 10] = HI(high[i + j >= 10], x[i], i < j ? twice[j] : x[j]);
      }
      s[k] = low[0] + (high[0] << 4) + ((low[1] + (high[1] << 4)) << 7);
    }
    UNROLL for (int k = 0; k < 11; k++) x[k] = (s[k] & 0xffffffffffff) + (k ? s[k - 1] >> 48 : s[10] >> 48 << 7);
  }
  UNROLL for (int k = 0; k < 11; k++) to[k] = x[k];
}
#undef V
#undef LO
#undef HI
#undef NAME
#undef HEAD
#undef PICK
#undef PAIR
