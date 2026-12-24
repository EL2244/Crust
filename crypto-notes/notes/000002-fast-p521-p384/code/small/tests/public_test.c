/* The calls of public.h, on points whose logarithms the test knows, with all programs followed. */
#include "oracle.h"
#include "follow.h"

static fastp_extra more;
static fastp_room space;
static int size, complete; /* complete: runs of ONCE_KEY are counted in parted */
#define ALL &storage, &more, &work

static number any(void) {
  number k = edgy(*slot(N));
  return equal(k, nought) ? unity : k;
}
static number uniform(void) {
  number k = nought;
  for (int i = 0; i < c->bits / 64; i++) k.w[i] = random_word();
  return times(unity, k, *slot(N));
}
static void point_of(uint8_t *point, number k) {
  uint8_t d[66];
  to_bytes(d, k, size);
  if (CALL(1, fastp_public_key(&storage, &work, point, d))) FAIL("public_key");
}

/* claim writes the true claim for A = [a]G, R = [r]G and h. */
static void claim(uint8_t *to, number a, number r, number h) {
  point_of(to, a), point_of(to + 2 * size, r);
  to_bytes(to + 4 * size, plus(r, times(h, a, *slot(N)), *slot(N)), size), to_bytes(to + 5 * size, h, size);
}
static int single(const uint8_t *x) { return CALL(0, fastp_check_claim(ALL, x)); }

/* spoil makes it false: by a bit anywhere, by −R, −A or −s, or by a number out of range. */
static void spoil(uint8_t *x, int how) {
  number v;
  int at = how == 1 ? 3 : how == 2 ? 1 : how == 3 ? 4 : how - 4;
  if (how == 0) {
    x[below(6 * size)] ^= (uint8_t)(1 << below(8));
    return;
  }
  fastp_set_bytes(v.w, x + at * size, size);
  number q = *slot(at < 4 ? P : N);
  to_bytes(x + at * size, how < 4 ? difference(q, v) : c->bits == 521 ? sum(q, v) : q, size);
}

static void test_multiply(void) {
  uint8_t A[132], d[66], seed[32], got[133], want[132];
  number a = any(), k = any();
  point_of(A, a), point_of(want, times(a, k, *slot(N))), to_bytes(d, k, size);
  for (int i = 0; i < 32; i++) seed[i] = (uint8_t)random_word();
  got[2 * size] = 7;
  if (CALL(1, fastp_multiply(ALL, got, d, A, seed)) || memcmp(got, want, 2 * (size_t)size) || got[2 * size] != 7) FAIL("multiply");
  static int turns;
  if (turns++ % 8 == 0) { /* the method of fastp_ecdh does not bear on it */
    static fastp_curve with;
    static fastp_extra its;
    if (fastp_init_with(&with, &work, c->bits, (unsigned)c->constants[CPU], 1 + (unsigned)below(fastp_chains())) || fastp_extend(&with, &its) ||
        fastp_multiply(&with, &its, &work, got, d, A, seed) || memcmp(got, want, 2 * (size_t)size))
      FAIL("multiply under a method");
  }
  if (CALL(0, fastp_check_point(&storage, &work, A))) FAIL("check_point");
  for (int how = 0; how < 4; how++) {
    memset(got, 1, 132), memset(want, 0, 132);
    if (how == 1) to_bytes(d, nought, size);
    if (how == 2) to_bytes(d, *slot(N), size);
    if (how == 3) to_bytes(d, k, size), A[below(2 * size)] ^= 1;
    if (CALL(1, fastp_multiply(ALL, got, d, A, how ? seed : 0)) != 1 || memcmp(got, want, 2 * (size_t)size)) FAIL("multiply %d", how);
  }
  if (CALL(0, fastp_check_point(&storage, &work, A)) != 1) FAIL("check_point takes a point off the curve");
}

/* Against eight single calls, with each input out of range in turn, and with the output on an input. */
static void test_eight(size_t length) {
  static uint8_t d[8 * 132], k[8 * 66], e[8 * 66], got[8 * 132 + 1], want[8 * 132], zeros[8 * 132];
  size_t bytes = 16 * (size_t)size;
  for (int i = 0; i < 8; i++) to_bytes(d + size * i, any(), size), to_bytes(k + size * i, any(), size);
  for (size_t i = 0; i < sizeof e; i++) e[i] = (uint8_t)(below(4) ? random_word() : 255);
  memset(e, 255, length == 64 ? 8 * length : length), got[bytes] = 7;
  for (int signs = 0; signs < 2; signs++) {
    int status = 0;
    for (int i = 0; i < 8; i++)
      status |= signs ? CALL(1, fastp_sign(&storage, &work, want + 2 * size * i, d + size * i, k + size * i, e + length * (size_t)i, length))
                      : CALL(1, fastp_public_key(&storage, &work, want + 2 * size * i, d + size * i));
#define EIGHT(out) CALL(1, signs ? fastp_sign8(ALL, out, d, k, e, length) : fastp_public_keys8(ALL, out, d))
    if (EIGHT(got) != status || memcmp(got, status ? zeros : want, bytes) || got[bytes] != 7) FAIL("eight calls");
    for (int i = 0; i < 8 << signs; i++) {
      uint8_t *x = i < 8 ? d + size * i : k + size * (i - 8), was[66];
      memcpy(was, x, (size_t)size), to_bytes(x, (number[]){nought, *slot(N), sum(*slot(N), unity)}[(i + length) % 3], size);
      if (EIGHT(got) != 1 || memcmp(got, zeros, bytes)) FAIL("input %d of eight is not checked", i);
      memcpy(x, was, (size_t)size);
    }
    if (signs) { /* s = 0 for a digest of −r·d */
      int i = below(8);
      number r, key;
      fastp_set_bytes(r.w, want + 2 * size * i, size), fastp_set_bytes(key.w, d + size * i, size);
      r = minus(nought, times(r, key, *slot(N)), *slot(N));
      to_bytes(e + 48 * i, r, 48);
      if (c->bits == 384 && !status && CALL(1, fastp_sign8(ALL, got, d, k, e, 48)) != 1) FAIL("s = 0 among eight");
      memset(got, 1, bytes);
      if (CALL(0, fastp_sign8(ALL, got, d, k, e, 66)) != 1 || memcmp(got, zeros, bytes) || got[bytes] != 7) FAIL("long digests");
    } else if (memcpy(got, d, bytes), CALL(1, fastp_public_keys8(ALL, got, got)) || memcmp(got, want, bytes)) {
      FAIL("eight keys in place");
    }
  }
}

/* all_zero and EQUAL on chosen elements. */
static void test_equal(void) {
  memory *w = memory_of(c, &work);
  number p = *slot(P), a = any(), square = times(a, a, p), opposite = minus(nought, a, p);
  number pairs[][2] = {{nought, nought}, {a, nought}, {nought, a}, {a, a}, {a, opposite}, {a, square}, {square, a}};
  for (int i = 0; i < 7 * 2; i++) { /* the sum is (x + a)·F², (2y + b)·F³, for F = 3 or 0 */
    number x = any(), y = any(), f2 = {{i < 7 ? 9 : 0}}, f3 = {{i < 7 ? 27 : 0}}, one_third = inverse((number){{3}}, p);
    number v[4] = {times(plus(x, pairs[i % 7][0], p), f2, p), times(plus(plus(y, y, p), times(pairs[i % 7][1], one_third, p), p), f3, p), f2, f3};
    if (i % 7 > 4) v[0] = plus(times(x, f2, p), pairs[i % 7][0], p), v[1] = plus(times(plus(y, y, p), f3, p), pairs[i % 7][1], p);
    program q = {c, w->piece, w->w, 0, 0};
    begins(0), memcpy(w->w, c->constants, sizeof c->constants);
    frame f = begin(&q);
    for (int j = 0; j < 4; j++) memcpy(SLOT_AT(w, T0 + j), v[j].w, 72);
    for (int j = 0; j < 4; j++) fastp_set(f, elem(result, j), T0 + j);
    fastp_flush(&q);
    memcpy(SLOT_AT(w, T0), x.w, 72), memcpy(SLOT_AT(w, T1), y.w, 72);
    if (equal_to(c, &more, w) != (i >= 7 ? UNKNOWN : i > 0)) FAIL("EQUAL, case %d", i);
  }
}

/* Points with n ≤ x < p: as points, and in the place of G, where r is x − n. */
static void test_large(void) {
  static uint8_t d[8 * 66], k[8 * 66], e[8 * 48] = {[50] = 1, [150] = 1, [250] = 1, [350] = 1}, got[8 * 132], want[8 * 132], x[6 * 66], random[16] = {9};
  uint8_t in[67] = {2}, point[132];
  for (int found = 0, i = 0; found < 2; i++) {
    to_bytes(in + 1, found ? difference(*slot(P), (number){{(uint64_t)i}}) : sum(*slot(N), (number){{(uint64_t)i}}), size);
    if (CALL(0, fastp_decompress(ALL, point, in, 1))) {
      if (i > 60) FAIL("no large x");
      continue;
    }
    found++;
    claim(x, unity, any(), nought), memcpy(x, point, 2 * (size_t)size);
    if (single(x) || CALL(0, fastp_check_claims(ALL, &space, x, random, 1))) FAIL("a key with a large x");
    for (int j = 0; j < 8; j++) to_bytes(d + size * j, any(), size), to_bytes(k + size * j, j % 2 ? unity : any(), size);
    begins(0), comb_of_bytes(c, memory_of(c, &work), &c->shapes[SECRET], c->store + c->base[SECRET], point, 0);
    int status = 0; /* on P-384 n itself is an x-coordinate, and r = 0 */
    for (int j = 0; j < 8; j++) status |= CALL(1, fastp_sign(&storage, &work, want + 2 * size * j, d + size * j, k + size * j, e + 48 * j, 48));
    if (status) memset(want, 0, sizeof want);
    if (!routine(c, BASE) && (CALL(1, fastp_sign8(ALL, got, d, k, e, 48)) != status || memcmp(got, want, 16 * (size_t)size)))
      FAIL("r from a large x"); /* routines have their own tables */
    begins(0), fastp_init(&storage, &work, c->bits, (unsigned)c->constants[CPU]);
  }
  number y = difference(*slot(P), unity); /* a point with a large y is not at hand: the range is tested before the curve */
  claim(x, unity, any(), nought), to_bytes(x + size, y, size);
  if (CALL(0, fastp_check_claims(ALL, &space, x, random, 1)) != 1) FAIL("a key off the curve");
}

/* A point off the curve shows in off, and two teeth that meet in met, wherever they stand. Entries are what they should
 * be, and spare claims are true. */
static void test_tables(void) {
  static uint8_t points[28][132];
  room *r = (room *)&space;
  number a[28], n = *slot(N);
  int point[28];
  int count = 7 * side(c);
  for (int i = 0; i < count; i++) point_of(points[i], a[i] = uniform()), point[i] = 132 * i;
  for (int i = -1; i < 2 * count; i++) {
    memory *w = memory_of(c, &work);
    int at = i % count, twin = at / 7 * 7 + (at + 1 + below(6)) % 7;
    begins(0);
    if (i >= count) point[at] = 132 * twin;
    else if (i >= 0) points[i][2 * size - 1] ^= 1;
    run_extra(c, &more, OPEN, w, 0, 0);
    tables(c, &more, w, r, points[0], point, 0, side(c));
    run_extra(c, &more, CLOSE, w, 0, 0);
    if (is_zero(SLOT_AT(w, T0)) != (i < 0 || i >= count)) FAIL("point %d is not checked", i);
    /* equal teeth fail at once if one level adds them, and else give right entries or fail in the row */
    if (i < 0 && is_zero(SLOT_AT(w, T1))) FAIL("teeth meet");
    for (int e = 0; e < ENTRIES * side(c) && !is_zero(SLOT_AT(w, T1)) && (i < 0 || i >= count); e += i < 0 ? 1 : 7) {
      number k = nought, x, y;
      uint8_t want[132];
      for (int v = 0, t = e / ENTRIES * 7; v < 7; v++) {
        number tooth = a[t + v == at && i >= 0 ? twin : t + v];
        k = v == 6 || e >> v & 1 ? plus(k, tooth, n) : minus(k, tooth, n);
      }
      point_of(want, k);
      fastp_set_bytes(x.w, want, size), fastp_set_bytes(y.w, want + size, size);
      w = memory_of(c, &work);
      program q = {c, w->piece, w->w, 0, 0};
      frame f = {&q, FIRST};
      w->w[DIGITS_AT] = 0;
      real->pick(w->w, elem(result, 0), elem(result, 1), r->tables + e * real->entry, 1, 0);
      fastp_get(f, T0, elem(result, 0)), fastp_get(f, T1, elem(result, 1));
      w->piece[2] = END;
      real->run(w->piece, w->w, 0, 0, 0, 0);
      if (memcmp(SLOT_AT(w, T0), x.w, 72) || memcmp(SLOT_AT(w, T1), y.w, 72)) FAIL("entry %d", e);
      memset(SLOT_AT(w, T1), 1, 72);
    }
    if (i >= count) point[at] = 132 * at;
    else if (i >= 0) points[i][2 * size - 1] ^= 1;
  }
  for (int how = 0; how < 3; how++) { /* T6 = T5 meet in HEADS, U = V in a row; off lasts through further tables */
    int t = 7 * below(side(c));
    number u = a[t + 6];
    uint8_t good[132];
    memcpy(good, points[t + 6], 132);
    if (how == 0) u = a[t + 5];
    for (int v = 0; v < 6 && how == 1; v++) u = v ? (v < 3 ? plus : minus)(u, a[t + v], n) : a[t];
    point_of(points[t + 6], u);
    points[t + 6][2 * size - 1] ^= how == 2;
    memory *w = memory_of(c, &work);
    begins(0);
    run_extra(c, &more, OPEN, w, 0, 0);
    tables(c, &more, w, r, points[0], point, 0, side(c));
    memcpy(points[t + 6], good, 132);
    tables(c, &more, w, r, points[0], point, 0, side(c));
    run_extra(c, &more, CLOSE, w, 0, 0);
    if (is_zero(SLOT_AT(w, T0)) != (how < 2) || is_zero(SLOT_AT(w, T1)) != (how < 2)) FAIL("a failure of kind %d is lost", how);
  }
  for (int v = 0; v < 8; v++) {
    uint8_t want[6 * 66] = {0};
    point_of(want + 2 * size, single_bit(41 * v));
    to_bytes(want + 4 * size, single_bit(41 * v), size);
    if (memcmp(want, ((extra *)&more)->spare + SPARE_BYTES * v, 6 * (size_t)size)) FAIL("spare claim %d", v);
  }
}

static void test_decompress(int count) {
  static uint8_t points[70 * 132], in[70 * 67], got[70 * 132 + 1], zeros[70 * 132];
  size_t bytes = 2 * (size_t)(size * count);
  for (int i = 0; i < count; i++) {
    point_of(points + 2 * size * i, any());
    in[(size + 1) * i] = 2 + (points[2 * size * i + 2 * size - 1] & 1);
    memcpy(in + (size + 1) * i + 1, points + 2 * size * i, (size_t)size);
  }
  got[bytes] = 7;
  if (CALL(0, fastp_decompress(ALL, got, in, (size_t)count)) || memcmp(got, points, bytes) || got[bytes] != 7)
    FAIL("decompress %d", count);
  for (int i = 0; i < count; i++) { /* each place is checked */
    uint8_t *x = in + (size + 1) * i, was[67], one[132];
    memcpy(was, x, 67);
    for (int how = 0; how < 3; how++) {
      if (how == 0) x[0] = (uint8_t[]){0, 1, 4, 6}[below(4)];
      if (how == 1) to_bytes(x + 1, *slot(P), size); /* 0 is an x-coordinate on both curves */
      for (int lifts = how == 2; lifts;) {
        number t = edgy(*slot(P)), p = *slot(P), f = times(t, minus(times(t, t, p), (number){{3}}, p), p), y;
        memcpy(y.w, c->b, 72);
        f = plus(times(f, (number){{4}}, p), y, p);
        to_bytes(x + 1, t, size);
        lifts = !CALL(0, fastp_decompress(ALL, one, x, 1));
        fastp_set_bytes(y.w, one + size, size);
        if (lifts && (!equal(times(times(y, y, p), (number){{4}}, p), f) || (y.w[0] ^ x[0]) & 1)) FAIL("a wrong root");
      }
      if (CALL(0, fastp_decompress(ALL, got, in, (size_t)count)) != 1 || memcmp(got, zeros, bytes)) FAIL("decompress takes %d", how);
      memcpy(x, was, (size_t)size + 1);
    }
  }
}

static void test_signatures(void) {
  uint8_t A[132], R[132], d[66], k[66], e[66], rs[132], all[6 * 132 + 1];
  number a = uniform(), nonce = uniform(), s;
  forced = ((extra *)&more)->store + ((extra *)&more)->start[HALVES_SUM];
  point_of(A, a), point_of(R, nonce), to_bytes(d, a, size), to_bytes(k, nonce, size), to_bytes(e, any(), size);
  if (CALL(1, fastp_sign(&storage, &work, rs, d, k, e, 48))) FAIL("sign");
  past = 1;
  for (int turn = 0; turn < 3; turn++) { /* s, n − s, and a false one */
    int even = (R[2 * size - 1] ^ turn ^ 1) & 1;
    again = 0;
    if (CALL(0, fastp_verify_even(ALL, A, e, 48, rs)) != turn / 2) FAIL("verify_even");
    if (turn < 2 && again == even) FAIL("verify_even takes the wrong path");
    for (int count = 1; count < 8; count++) {
      int refused = count < 2 || 6 % count;
      all[2 * size * (refused ? 0 : count)] = 7;
      if (CALL(!refused, fastp_multiples(ALL, all, A, count)) != refused || all[2 * size * (refused ? 0 : count)] != 7) FAIL("multiples");
      if (refused) memcpy(all, A, 2 * (size_t)size);
      for (force = 0; force < 2; force++) {
        parted = again = 0;
        if (CALL(0, fastp_verify_multiples(ALL, all, count, e, 48, rs)) != (refused || turn == 2) || parted != (force && !refused) || again != parted)
          FAIL("verify_multiples %d", count);
      }
      force = 0;
      all[2 * size * (count > 6 ? 1 : count) - 1] ^= 1;
      if (CALL(0, fastp_verify_multiples(ALL, all, count, e, 48, rs)) != 1) FAIL("a multiple off the curve");
    }
    fastp_set_bytes(s.w, rs + size, size);
    to_bytes(rs + size, turn ? plus(s, unity, *slot(N)) : difference(*slot(N), s), size);
  }
  fastp_set_bytes(s.w, rs, size); /* e = −r·d: the sum is the point at infinity */
  s = minus(nought, times(s, a, *slot(N)), *slot(N));
  for (int i = c->bits; i < 8 * size; i++) s = sum(s, s);
  to_bytes(e, s, size);
  CALL(1, fastp_multiples(ALL, all, A, 3));
  if (CALL(0, fastp_verify_multiples(ALL, all, 3, e, (size_t)size, rs)) != 1) FAIL("the point at infinity is accepted");
  for (int i = 0; i < 4; i++) { /* r or s out of range */
    uint8_t out[132];
    memcpy(out, rs, 132), to_bytes(out + size * (i / 2), i % 2 ? *slot(N) : nought, size);
    if (CALL(0, fastp_verify_multiples(ALL, all, 3, e, 48, out)) != 1) FAIL("verify_multiples takes a number out of range");
  }
  A[0] ^= 1;
  if (CALL(1, fastp_multiples(ALL, all, A, 6)) != 1 || memcmp(all, (uint8_t[12 * 66]){0}, 12 * (size_t)size)) FAIL("multiples of a point off the curve");
  memset(rs, 0, (size_t)size);
  if (CALL(0, fastp_verify_even(ALL, R, e, 48, rs)) != 1) FAIL("r = 0");
}

static void test_claims(void) {
  uint8_t x[6 * 66], y[6 * 66];
  number n = *slot(N);
  parted = 0;
  claim(x, uniform(), uniform(), uniform());
  if (single(x)) FAIL("a claim is refused");
  complete += parted;
  for (int kind = 0; kind < 9; kind++) { /* edges, short and long quotients, and teeth that meet */
    number a = any(), r = any(), h = any();
    if (kind == 1) h = nought;
    if (kind == 2) r = a;
    if (kind == 3) r = difference(n, a);
    if (kind == 4) r = minus(nought, times(h, a, n), n); /* s = 0 */
    if (kind == 5) h = difference(n, single_bit(below(c->bits - 1)));
    if (kind == 6) h = inverse(sum(single_bit(1 + below(c->bits - 2)), unity), n);
    if (kind == 7) r = a, h = nought;
    if (kind == 8) r = times(a, single_bit(columns_once(c)), n), h = unity;
    if (equal(r, nought)) continue;
    claim(x, a, r, h);
    if (single(x)) FAIL("a claim of kind %d is refused", kind);
    for (int how = 0; how < 10; how++) {
      memcpy(y, x, sizeof y), spoil(y, how);
      int still = (how == 2 && equal(h, nought)) || (how == 1 && 0);
      if (how == 0 && equal(h, nought)) continue;
      if (how == 3 && kind == 4) still = 0;
      if (single(y) == still) FAIL("a claim of kind %d, spoilt by %d", kind, how);
    }
  }
  number a = uniform(), h = uniform();
  for (int i = 0; i < 4; i++) { /* [s]G − [h]A is the point at infinity */
    claim(x, a, i < 2 ? a : difference(n, a), h);
    to_bytes(x + 4 * size, times(a, h, n), size);
    if (single(x) != 1) FAIL("a sum at infinity");
    a = times(a, inverse(single_bit(2 * columns_once(c)), n), n);
  }
  for (int i = 0; i < 2 && c->bits == 384; i++) { /* a quotient is one too large, and v has 193 bits */
    hex(h.w, "30a59e8af4ca194299bbe16715d94a00d45b77083e0ea25722541f55ca0bc9f29ed0853ed30f70323084e57fb0b6293c");
    claim(x, uniform(), uniform(), i ? difference(n, h) : h);
    parted = 0;
    if (single(x) || !parted) FAIL("a long v");
    x[5 * size - 1] ^= 1;
    if (single(x) != 1) FAIL("a long v lets an error pass");
  }
  claim(x, unity, unity, nought);
  memset(x + 4 * size, 0, (size_t)size);
  if (single(x) != 1) FAIL("s = h = 0");
}

/* What shorten returns is not trusted. */
static int accepted(const curve *c, const uint64_t *u, const uint64_t *v, const uint64_t *k) {
  uint64_t g[9] = {1}, both[9], t[9];
  memcpy(t, k, 72);
  return short_pair(c, g, both, u, v, t) != 3;
}

static void test_pairs(void) {
  int h = 3 * columns_once(c);
  number n = *slot(N), top = single_bit(h), most = difference(top, unity);
  for (int i = 0; i < 16; i++) {
    number u = i & 1 ? most : difference(most, unity), v = i & 2 ? most : difference(most, unity);
    if (i >= 8) *(i & 4 ? &u : &v) = sum(top, unity);
    number k = times(u, inverse(v, n), n);
    if (i & 4) k = minus(nought, k, n), v = difference(nought, v);
    if (accepted(c, u.w, v.w, k.w) != (i % 4 && i < 8)) FAIL("short_pair %d", i);
    k = plus(k, unity, n);
    if (accepted(c, u.w, v.w, k.w)) FAIL("a pair outside the lattice");
  }
  for (int i = 0; i < 200; i++) { /* and finds a pair for ordinary numbers */
    uint64_t u[2][9], v[2][9] = {{0}, {1}};
    number k = uniform();
    for (int j = h + 1 + below(c->bits - h); j < 576 && i % 2; j++) k.w[j / 64] &= ~((uint64_t)1 << j % 64); /* a long quotient */
    memcpy(u[0], n.w, 72), memcpy(u[1], k.w, 72);
    shorten(u, v, h);
    complete += !accepted(c, u[1], v[1], k.w);
  }
}

/* keys is the number of different keys. */
static void test_batch(int count, int keys, int twice_over) {
  static uint8_t x[100 * 6 * 66], random[100 * 16], was[6 * 66];
  number a[100];
  for (int i = 0; i < count; i++) {
    a[i] = i < keys ? uniform() : a[below(keys)];
    claim(x + 6 * size * i, a[i], uniform(), below(4) ? uniform() : edgy(*slot(N)));
  }
  for (int i = 0; i < 16 * count; i++) random[i] = (uint8_t)(below(9) ? random_word() : -(uint64_t)below(2));
  memset(x + 6 * size * count, 0, 6 * (size_t)size);
  if (twice_over) memcpy(x + 6 * size * twice_over, x + 6 * size * (twice_over - 1), 6 * (size_t)size); /* two equal teeth meet: each claim is then checked alone */
  uint64_t *halves_at = ((extra *)&more)->store + ((extra *)&more)->start[BASES], word0 = *halves_at;
  if (!twice_over) *halves_at = 255; /* follow stops at it */
  if (CALL(0, fastp_check_claims(ALL, &space, x, random, (size_t)count))) FAIL("a batch of %d is refused", count);
  if (count && !twice_over) { /* sums do not read b, so the test of the teeth alone refuses */
    ((curve *)&storage)->b[0] ^= 4;
    if (CALL(0, fastp_check_claims(ALL, &space, x, random, (size_t)count)) != 1) FAIL("teeth off the curve pass");
    ((curve *)&storage)->b[0] ^= 4;
  }
  *halves_at = word0;
  if (count > 1 && !twice_over) { /* keys with one x are different keys: A and −A */
    memcpy(was, x, 6 * (size_t)size);
    claim(x, difference(*slot(N), a[1]), uniform(), uniform());
    if (CALL(0, fastp_check_claims(ALL, &space, x, random, (size_t)count))) FAIL("A and its negative are merged");
    memcpy(x, was, 6 * (size_t)size);
  }
  if (count > 1 && !twice_over) { /* nor are keys that differ in the top word alone, nor a key and what the room held */
    memcpy(was, x, 6 * (size_t)size);
    claim(x, a[1], uniform(), uniform());
    memcpy(((room *)&space)->key[0], ((room *)&space)->key[2 - (keys == 1)], 144);
    if (CALL(0, fastp_check_claims(ALL, &space, x, random, (size_t)count))) FAIL("a key is taken for G");
    for (int i = 0; i < 2; i++) {
      x[6 * size + i * size] ^= 1;
      if (CALL(0, fastp_check_claims(ALL, &space, x, random, (size_t)count)) != 1) FAIL("the top of a key does not count");
      x[6 * size + i * size] ^= 1;
    }
    memcpy(x, was, 6 * (size_t)size);
  }
  for (int how = 0; how < 10 && count; how++) {
    uint8_t *y = x + 6 * size * below(count);
    memcpy(was, y, 6 * (size_t)size), spoil(y, how);
    if (single(y) != CALL(0, fastp_check_claims(ALL, &space, x, random, (size_t)count))) FAIL("a batch of %d, spoilt by %d", count, how);
    memcpy(y, was, 6 * (size_t)size);
  }
  for (int at = 4; at < 6 && count; at++) { /* s + n and h + n are refused where they lie below p too */
    number small = {{(uint64_t)below(1000)}}, order = *slot(N), h = at == 5 ? small : uniform();
    memcpy(was, x, 6 * (size_t)size);
    claim(x, a[0], at == 4 ? minus(small, times(h, a[0], order), order) : uniform(), h);
    if (CALL(0, fastp_check_claims(ALL, &space, x, random, (size_t)count))) FAIL("a small number is refused");
    to_bytes(x + at * size, sum(small, order), size);
    if (!CALL(0, fastp_check_claims(ALL, &space, x, random, (size_t)count))) FAIL("a number above n passes");
    memcpy(x, was, 6 * (size_t)size);
  }
  if (count < 2) return;
  /* Errors that cancel under equal weights pass under these alone. The last two claims lie in one group. */
  number s, t;
  uint8_t *y = x + 6 * size * (count - 2), *weight = random + 16 * (count - 2);
  fastp_set_bytes(s.w, y + 4 * size, size), fastp_set_bytes(t.w, y + 10 * size, size);
  to_bytes(y + 4 * size, plus(s, unity, *slot(N)), size), to_bytes(y + 10 * size, minus(t, unity, *slot(N)), size);
  memcpy(weight + 16, weight, 16);
  if (CALL(0, fastp_check_claims(ALL, &space, x, random, (size_t)count)) != !!twice_over) FAIL("equal weights, %d claims", count);
  for (int i = 0; i < 128; i += 1 + below(count * 3)) {
    weight[i / 8] ^= (uint8_t)(1 << i % 8);
    if (CALL(0, fastp_check_claims(ALL, &space, x, random, (size_t)count)) != 1) FAIL("bit %d of a weight does not count", i);
    weight[i / 8] ^= (uint8_t)(1 << i % 8);
  }
}

static void test_refusals(void) {
  static fastp_curve other;
  static fastp_extra none_yet;
  uint8_t x[6 * 132] = {0};
  fastp_init(&other, &work, 0, 0), memset(&none_yet, 0, sizeof none_yet);
  for (int i = 0; i < 2; i++) {
    const fastp_curve *s = i ? &storage : &other;
    const fastp_extra *e = i ? &none_yet : &more;
    if ((fastp_multiply(s, e, &work, x, x, x, x) & fastp_multiples(s, e, &work, x, x, 2) &
        fastp_verify_multiples(s, e, &work, x, 2, x, 1, x) & fastp_verify_even(s, e, &work, x, x, 1, x) &
        fastp_check_claim(s, e, &work, x) & fastp_public_keys8(s, e, &work, x, x) &
        fastp_sign8(s, e, &work, x, x, x, x, 1) & fastp_check_claims(s, e, &work, &space, x, x, 0) &
        fastp_decompress(s, e, &work, x, x, 0)) != 1)
      FAIL("a curve or its extra is not refused");
  }
  none_yet = more;
  if ((fastp_extend(&other, &none_yet) & fastp_check_point(&other, &work, x)) != 1 ||
      ((extra *)&none_yet)->stamp)
    FAIL("a curve is not refused");
}

/* Coordinates in a batch are below p, and s and h below n. */
static void test_range(void) {
  for (int i = 0; i < 12; i++) {
    uint8_t six[6 * APART] = {0};
    to_bytes(six + APART * (i / 2), difference(*slot(i < 8 ? P : N), i % 2 ? unity : nought), size);
    if (CALL(0, run_extra(c, &more, RANGE, memory_of(c, &work), six, 0)) == i % 2) FAIL("the range of number %d of a claim", i / 2);
  }
}

/* The fourth R is the sum of the last three, which the last level of the tables meets. */
static void test_sum_of_teeth(void) {
  static uint8_t x[7 * 6 * 66], random[7 * 16];
  number r[7], order = *slot(N);
  for (int i = 0; i < 7; i++) r[i] = uniform();
  r[3] = plus(plus(r[4], r[5], order), r[6], order);
  for (int i = 0; i < 7; i++) claim(x + 6 * size * i, uniform(), r[i], uniform());
  for (int i = 0; i < 7 * 16; i++) random[i] = (uint8_t)random_word();
  if (CALL(0, fastp_check_claims(ALL, &space, x, random, 7))) FAIL("a sum of teeth is refused");
  x[5 * size - 1] ^= 1;
  if (!CALL(0, fastp_check_claims(ALL, &space, x, random, 7))) FAIL("a sum of teeth lets an error pass");
}

static void test(int steps) {
  if (field_of(c)->entry > 22) FAIL("an entry outgrows the room");
  field followed = *field_of(c);
  real = field_of(c), size = c->size;
  followed.run = follow, followed.pick = followed_pick, followed.table = followed_table;
  memset(&more, 255, sizeof more);
  fastp_extend(&storage, &more);
  if (~more.opaque[sizeof more / 8 - 1]) FAIL("fastp_extra is too small");
  fastp_fields[c->field] = &followed;
  test_refusals();
  complete = 0;
  for (int i = 0; i < steps / 100; i++) test_multiply(), test_claims();
  test_pairs();
  if (complete > 1) FAIL("ordinary claims take the complete path");
  for (int i = 0; i < steps / 500; i++) test_signatures();
  for (int i = 0; i < 6; i++) test_eight((size_t[]){0, 20, 48, 64, 65, 1}[i]);
  test_equal(), test_large(), test_tables();
  for (int i = 0; i < 10; i++) test_decompress((int[]){0, 1, 2, 4, 5, 7, 8, 15, 16, 43}[i]);
  static const int sizes[][2] = {{0, 0}, {1, 1}, {2, 1}, {6, 6}, {7, 7}, {8, 8}, {13, 3}, {14, 14}, {22, 1}, {29, 20}, {57, 57}, {83, 83}, {84, 84}, {99, 60}};
  for (size_t i = 0; i < sizeof sizes / sizeof *sizes; i++) test_batch(sizes[i][0], sizes[i][1], 0);
  test_batch(5, 5, 2);
  test_range(), test_sum_of_teeth();
  fastp_fields[c->field] = real;
}
