// Pointwise products with a polynomial given as three-byte candidates, as RejNTTPoly of FIPS 204 reads them: candidates from q up are skipped. Link mac_asm.s.
// f(sum, v, a, MAC_RANGE(n, count)) adds a[.] v[n] / 2^32 to sum[n], sum[n + 1], ... for count candidates or up to place 256, and returns the next place.
// A name says which operand has three bytes a coefficient (signed). A three-byte sum stays below 0.52 q in size; a 32-bit sum grows by that much.
#pragma once
#define MAC_RANGE(n, count) ((n) | (count) << 16)
unsigned mac_into24(void *sum, const void *v, const unsigned char *a, unsigned range);
unsigned mac_from24(void *sum, const void *v, const unsigned char *a, unsigned range);
unsigned mac_32(void *sum, const void *v, const unsigned char *a, unsigned range);
