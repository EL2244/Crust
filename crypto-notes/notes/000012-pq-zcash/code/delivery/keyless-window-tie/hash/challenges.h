// The challenges of the product test: an oracle's hash of the lists and of everything public, with GRIND bits ground
enum { GRIND = 19 };
struct Digests { L2 cap[3], filter, bounds, hints; };
static Digests digests(const Clear &c, const L2 &hints) {
  return {{capdigest(c, 0), capdigest(c, 1), capdigest(c, 2)}, filterdigest(c), boundchain(c), hints};
}
static W seed(const Clear &c, const Digests &p, const W &record) {
  LV x((L *)&p, (L *)(&p + 1));
  W s = oracle("surplus", c.surplus.data(), 16 * c.surplus.size());
  for (W w : {record, s, c.lists, c.x0, c.x, c.last}) x.push_back(w.a), x.push_back(w.b);
  for (L y : {KW[0], KW[1], KN[0], KN[1], HE, L(c.end), L((u128)c.h0)}) x.push_back(y);
  R(i, 3) x.push_back((u128)c.R[i]);
  return oracle("books", x.data(), 16 * x.size());
}
static bool ground(const W &s, u64 nonce) {
  struct { W s; u64 n, j; } q = {s, nonce, 0};
  return !(oracle("grind", &q, 48).a & (1 << GRIND) - 1);
}
static void challenges(const W &s, u64 nonce) {
  struct { W s; u64 n, j; } q = {s, nonce, 0};
  W a = oracle("draw", &q, 48);
  q.j = 1;
  W b = oracle("draw", &q, 48);
  GA = a.a, D1 = a.b, D2 = b.a, D3 = b.b;
}
// the tuples that F emits, over those that it consumes
static L ends(const Clear &c, const Digests &p, int side) {
  u128 par = (u128)(c.h0 >> 12 & 1) << fPAR, end = par ^ (u128)(HE.v != 0) << fPAR,
       k = c.end & ((ONE << 17) - 1 << fROW | ONE << fNONE);
  if (side == EMIT)
    return value(c.x0.a, c.x0.b, cls(cCHAIN, par), 0) * value(0, 1, cls(cTOKEN, ONE << fNONE), 0) * value(0, 0, cls(cBOUND, ONE << fNONE), 0);
  return value(c.x.a, c.x.b, cls(cCHAIN, end | WINDOW), 0) * value(0, 1, cls(cTOKEN, k | WINDOW), 0) *
         value(p.bounds[0], p.bounds[1], cls(cBOUND, k), 0);
}
