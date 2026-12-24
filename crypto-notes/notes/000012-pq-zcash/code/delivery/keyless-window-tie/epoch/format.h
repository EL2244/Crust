// K's domain: rank 1, and a digest of the shape in place of a format digest
static Fm epoch_format(const EShape &s) {
  u32 fd[8], b[12] = {0x6569742f, 0x6f70652f, 0x6863, (u32)s.lgR, (u32)s.lgm, (u32)s.hc, (u32)s.words};
  b3(fd, 32, b, sizeof b);
  Fm f = {};
  memcpy(f.fd, fd, 32);
  f.rank = 1;
  return f;
}
