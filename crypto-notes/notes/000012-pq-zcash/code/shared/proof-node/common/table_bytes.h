// the evaluation form of a program table as bytes; the verifier's copy
static u8 *po_;
static const u8 *pi_, *pe_;
static int pb_;
static void pw_(u64 x) {
  for (; x > 127; x >>= 7) *po_++ = x | 128;
  *po_++ = x;
}
static u64 pr_(void) {
  u64 x = 0;
  for (int s = 0; s < 40 && pi_ < pe_; s += 7) {
    x |= (u64)(*pi_ & 127) << s;
    if (*pi_++ < 128) return x;
  }
  pb_ = 1;
  return 0;
}
// n values below mx, each coded against the one d places before (runs of equal steps are counted); d = 0: offsets
static void pa_(u32 **a, long n, u64 mx, int d) {
  int o = !d;
  d += o;
  if (po_) {
    for (long i = o, j; i < n; i = j) {
      u32 *q = *a;
      int x = q[i] - (i < d ? 0 : q[i - d]);
      for (j = i + 1; j < n && j >= d && (int)(q[j] - q[j - d]) == x;) j++;
      if (j - i < 3) j = i + 1;
      pw_((x < 0 ? -2L * x - 1 : 2L * x) << 1 | j - i > 1);
      if (j - i > 1) pw_(j - i);
    }
    return;
  }
  if (pb_ || n >> 24) {
    pb_ = 1;
    return;
  }
  u32 *q = *a = memset(ap_(4 * n + 64), 0, 4 * n + 64);
  for (long i = o; i < n && !pb_;) {
    u64 x = pr_(), m = x & 1 ? pr_() : 1;
    u32 y = x >> 2 ^ -(x >> 1 & 1);
    for (pb_ |= m > n - i || !m || o && x & 2; m-- && !pb_; i++) pb_ |= (q[i] = y + (i < d ? 0 : q[i - d])) >= mx;
  }
}
static void pq_(F **a, long n) {
  if (po_)
    memcpy(po_, *a, 16 * n), po_ += 16 * n;
  else if (!(pb_ |= 16 * n > pe_ - pi_))
    *a = memcpy(memset(ap_(16 * n + 64), 0, 16 * n + 64), pi_, 16 * n), pi_ += 16 * n;
}
static void pt_io(PT *p, long *h, u32 **vi, u32 **pv) {
  R(i, 7)
    if (po_)
      pw_(h[i]);
    else
      pb_ |= (h[i] = pr_()) >> 24;
  long n4 = h[0] + 3 & -4;
  if (pb_ |= n4 + h[3] > 65000 || h[1] > 16384 || h[2] > 16384 || !h[6]) return;
  pa_(pv, h[0], h[1] + 1, 1);
  pa_((u32 **)&p->pl, 4 * h[0], 256, 4);
  pa_(&p->vo, 4 * h[1] + 1, 128 * h[1] + 1, 0);
  if (pb_) return;
  pa_(vi, p->vo[4 * h[1]], 64, 1);
  pq_(&p->vc, p->vo[4 * h[1]]);
  pa_(&p->cp, h[3], h[0], 1);
  pq_(&p->cc, h[3]);
  pa_(&p->ps.o, h[5] + 1, 1 << 24, 0);
  pa_(&p->pt.o, h[6] + 1, 1 << 24, 0);
  pa_(&p->iu.o, h[6] + 1, 1 << 24, 0);
  pa_(&p->ho, h[2] + 1, 1 << 24, 0);
  if (pb_) return;
  pa_(&p->ps.i, p->ps.o[h[5]], n4 + h[3], 1);
  pa_(&p->zp, h[4], 256, 1);
  pa_(&p->zs, h[4], h[5], 1);
  pa_(&p->pt.i, p->pt.o[h[6]], h[4], 1);
  pa_(&p->ip, p->iu.o[h[6]], 256, 1);
  pa_(&p->is, p->iu.o[h[6]], h[5], 1);
  pa_(&p->go, p->ho[h[2]], 32768, 1);
  pa_(&p->gd, p->ho[h[2]], h[6], 1);
}
long pt_save(int id, u8 *o) {
  PT *p = PTB[id];
  long h[7] = {p->P->nphi, p->nvt, p->nhi, p->npc, p->nz, p->ps.n, p->pt.n}, n = p->vo[4 * p->nvt];
  u32 *vi = al_(4 * n), *pv = al_(4 * h[0]);
  R(i, n) vi[i] = p->vi[i];
  R(i, h[0]) pv[i] = p->pv[i] + 1;
  po_ = o;
  pt_io(p, h, &vi, &pv);
  n = po_ - o;
  po_ = 0;
  printf(
      "table %d: phi %ld views %ld blocks %ld coefs %ld shared %ld sums %ld (%d) patterns %ld (%d + %d) cells %d: %ld B\n",
      id, h[0], h[1], h[2], h[3], h[4], h[5], p->ps.o[h[5]], h[6], p->pt.o[h[6]], p->iu.o[h[6]], p->ho[h[2]], n);
  return n;
}
void *pt_load(const u8 **s, const u8 *e) {
  PT *p = al_(sizeof *p);
  Pg *P = al_(sizeof *P);
  long h[7];
  u32 *vi, *pv;
  pi_ = *s;
  pe_ = e;
  pb_ = 0;
  pt_io(p, h, &vi, &pv);
  if (pb_) return 0;
  p->P = P;
  P->nphi = h[0];
  p->nvt = h[1];
  p->nhi = h[2];
  p->npc = h[3];
  p->nz = h[4];
  p->ps.n = h[5];
  p->pt.n = p->iu.n = h[6];
  R(i, h[0]) pv[i]--;
  p->pv = pv;
  R(i, h[2] + 1)
    if (p->ho[i] & 3) return 0;
  p->vp = memset(ap_(2048 * h[1] + 64), 0, 2048 * h[1]);
  p->vi = ap_(128 * h[1] + 64);
  R(c, 4 * h[1])
    for (long e = p->vo[c]; e < p->vo[c + 1]; e++) p->vp[32 * c + vi[e] % 32] = p->vc[e], p->vi[e] = vi[e];
  *s = pi_;
  return p;
}
void *pt_swap(int id, void *p) {
  void *q = PTB[id];
  PTB[id] = p;
  return q;
}
