// Two models of flash wait states for code: a 1 KB cache with least-recently-used replacement, and 16-byte lines with 2 waits or 8-byte lines with 3.
// A block waits for as long as its missing lines take beyond its own cycles, and for its first line if a branch led to it and it is missing.
static u64 waited[2];
static void fetch_lines(u32 offset, u32 size, u32 cycles, int jumped) {
  static u32 older[2][1 << 18] = {{0, 1}, {0, 1}}, newer[2][1 << 18] = {{0, 1}, {0, 1}}, held[2];   // a ring through entry 1; line l is entry l + 2
  for (int j = 0; j < 2; j++) {
    u32 shift = 4 - j, wait = 2 + j, misses = 0, *old = older[j], *new = newer[j], first = (offset >> shift) + 2, first_missing = !new[first];
    for (u32 l = first; l <= ((offset + size - 1) >> shift) + 2; l++) {
      u32 out = l;   // the entry that leaves the ring
      if (!new[l]) { misses++; if (held[j] < 64u << j) held[j]++, out = 0; else out = new[1]; }
      if (out) new[old[out]] = new[out], old[new[out]] = old[out], new[out] = 0;
      new[l] = 1; old[l] = old[1]; new[old[1]] = l; old[1] = l;
    }
    waited[j] += (misses * (wait + 1) > cycles ? misses * (wait + 1) - cycles : 0) + (first_missing && jumped ? wait : 0);
  }
}
