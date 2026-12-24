// Gadgets for bundles, memos and boundaries (included by gadgets.h)
static int LGB, UNITS, DEPTH; // lg of the number of buckets in Words; units in a row of Bodies, and the length of its path
struct Head { W id, td, cm, memo, cells, prov; u128 w1a, w1b, cm_, ef, opt; Tok t; u128 c1, lie; };
// opt: level of both trees of groups (fLC), level of the memo (fLM), row of a wide memo (fROW), its lane (bits 0, 1),
// last in its row (bit 2), empty memo (fSKIP)
static void gHEAD(const Head *w) {
  bk->open();
  L2 w1 = {IN(w->w1a), IN(w->w1b)}, id = IN2(w->id), td = IN2(w->td), memo = IN2(w->memo), cells = IN2(w->cells),
     chg = IN2(w->cm), prov = IN2(w->prov);
  L cl = IN(w->cm_), ef = IN(w->ef), o = IN(w->opt);
  L2 d = H(tWTXID, {{ef, 0}, chg, {}, H(tTXID, {w1, {cl, 0}, id, td, memo, cells}), prov});
  bk->list(d), bk->list(o);
  TOKEN(t, w->t);
  L y = t[2], p = t[0], last = b1(o, 2), sk = b1(o, fSKIP), c = fld(cl, 0, 11), m = fld(cl, 64, 16);
  L wa = nz(fld(c, 6, 5) + fld(b1(c, 5) * fld(c, 0, 5), 0, 5, 8)), wm = nz(fld(m, 8, 8) + fld(b1(m, 7) * fld(m, 0, 7), 0, 7, 8));
  MUST(8, {{wa, b1(y, fFRESH) + 1}}, 0);
  MUST(9, {{wa, last + 1}}, 0);
  L gn = gexp(w1[0], 12), gc = gexp(c, 11), gm = gexp(m, 16), g57 = frob(gc, 5) * frob(gc, 4) * (frob(gc, 3) * gc);
  L fit = (wa + 1) * (nz(gm + sc(g57, G(3))) + 1);
  L pg = sc(p, G(6)), after = pg * dot({{wa, gc * frob(gn, 1) + G(288)}}, gc * frob(gn, 1));
  L lane = (sc(b1(o, 0), G(256) ^ 1) + 1) * (sc(b1(o, 1), G(512) ^ 1) + 1), row = fld(y, fROW, 17);
  L pm = dot({{wm, after + sc(lane, G(START))}}, after), free_ = wm * (fld(o, fROW, 17, 32) + fld(o, 0, 2, 26)),
    rm = dot({{wm, row}}, row + fld(free_, 32, 17));
  L next = (last + 1) * (after * dot({{wm, gm + 1}}, gm)), lf = t[1] * gn;
  bk->mul(EMIT, token(next, sc(lf, 2), object(d, t, 0)));
  bk->mul(TAKE, form(chg, cls(cLEAF, fld(y, fH, 10)), lf));
  L u = unitlab(row);
  L2 x[6] = {{cl, fld(place(y), 0, 23, 2) + fld(last, 0, 1, 25) + free_ + 1}, w1, id, td, {ef, 0}, chg};
  R(i, 6) bk->mul(EMIT, unit(sc(p, G(i)), x[i], u));
  L g = fld(y, fH, 24) + fld(y, fROW, 17, fROW) + fld(y, fIDX + 4, 1, fPAR) + fld(ef, 0, 1, fPAR);
  bk->mul(EMIT, form(cells, nodelab(g + fld(o, fLC, 10, fLC) + L(ONE << fKIND + 2)), pg));
  bk->mul(EMIT, form(prov, nodelab(g + fld(o, fLC, 10, fLP) + L(ONE << fKIND + 3)), t[1]));
  R(i, 2) MUST(10, {{sk, memo[i]}}, 0);
  bk->mul(EMIT, sk + 1, form(memo, nodelab(fld(rm, 0, 17, fROW) + fld(o, fLM, 13, fLM) + L(ONE << fKIND + 1)), pm));
  // c - 1 for 1 <= c <= 32: c' with c' + 1 = c
  L c1 = IN(w->c1), ci = inc(fld(c1, 0, 5), 8, w->lie);
  MUST(11, {{fit, ci + c}}, 0);
  bk->mul(EMIT, DELETED(12) ? b1(o, 3) : fit,
          form(pg * gexp(c1, 5, 9), pm,
               cls(cFILE, fld(y, fH, 24) + fld(y, fROW, 17, fROW) + fld(c1, 0, 5, fC1)), rm));
  bk->close(b1(y, fON));
}
struct Group { W a, tg[8]; u128 lab, p, lf; };
// lab: as for a node at level 0; bits 112 to 114 say which of the first three slots hold an action; 115: A is pending
static void gGROUP(const Group *w) {
  bk->open();
  L2 a = IN2(w->a), c = {L(TAGCV[tPAIRS][0]), L(TAGCV[tPAIRS][1])}, x[8];
  R(i, 8) x[i] = IN2(w->tg[i]);
  L y = IN(w->lab), p = IN(w->p), lf = IN(w->lf), m[4] = {b1(y, 112), b1(y, 113), b1(y, 114), 1};
  MUST(13, {{m[1], m[0] + 1}}, 0);
  MUST(13, {{m[2], m[1] + 1}}, 0);
  R(i, 3) c = mux(m[i], c, blk(c, x[2 * i], x[2 * i + 1], 64, 0));
  c = blk(c, x[6], x[7], 64, 10);
  bk->list(a), bk->list(c), bk->list(y), bk->list(p), bk->list(lf);
  L g = fld(y, 0, fKIND), u = unitlab(fld(y, fROW, 17)), s = gexp(fld(y, 112, 1), 1) * gexp(fld(y, 113, 1), 1) * gexp(fld(y, 114, 1), 1);
  bk->mul(TAKE, form(a, nodelab(g + L(ONE << fKIND + 2)), p));
  bk->mul(TAKE, form(c, nodelab(g + L(ONE << fKIND + 3)), lf));
  bk->mul(EMIT, unit(p + sc(b1(y, 115), PENDING), a, u));
  L lv = times2(cls(cLEAF, fld(y, fH, 10))), cw = times2(cls(cWORD, 0)), sel = b1(y, fPAR), pl = fld(place(y), 0, 23, 45);
  R(i, 4) {
    L q = i < 3 ? sc(p, G(1 + 2 * i)) : sc(p * frob(s, 1), 2), l = i < 3 ? sc(lf, G(i)) : lf * s;
    L2 z = DELETED(14) ? x[2 * i] : mux(sel, x[2 * i], x[2 * i + 1]);
    L k[6] = {KW[0], KW[1], z[0], z[1], 0, 0}, pr = call(0, k, 0, 32, 27)[0];
    if (NATIVE) continue;
    L e = unit(q, x[2 * i], u) * unit(sc(q, 2), x[2 * i + 1], u) *
          dot({{D1, fld(pr, LGB, 44) + L(ONE << 44) + pl}}, GA + fld(pr, 0, LGB) + cw),
      t = dot({{D1, x[2 * i][1]}, {D3, l}}, GA + x[2 * i][0] + lv);
    if (i < 3) bk->mul(EMIT, m[i], e), bk->mul(TAKE, m[i], t);
    else bk->mul(EMIT, e), bk->mul(TAKE, t);
  }
  bk->close(b1(y, fON));
}
// a pending unit is consumed and emitted again as an ordinary one
static void settle(const L &p, const L &row, const L2 &x, const L &on = 1) {
  if (NATIVE) return;
  L t = unit(p, x, unitlab(row));
  bk->mul(TAKE, on, t + PENDING);
  bk->mul(EMIT, on, t);
}
// entry a of a memo: its filter item and table entry. y holds height, place and c - 1
static L entry(const L2 &A, const L &a, const L &tag, const L &mark, const L &y, int first) {
  L nu = fld(H(tNONCE, {A, {a, 0}})[0], 0, 64), k[6] = {KN[0], KN[1], nu, 0, 0, 0};
  auto s = call(0, k, 0, 8, 27);
  L item = nu + fld(s[0] * tag, 128 - TAGBITS, TAGBITS, 64) + L(ONE << 107);
  if (first) item += fld(s[1] * mark, 128 - MARKBITS, MARKBITS, 91) + L(ONE << 106);
  return form(0, item, cls(cTAG, place(y) + fld(y, fC1, 5, 23)), tag + fld(mark, 0, 64, 64));
}
struct File { W a, w0, tw; u128 pa, pm, lab, lie; };
static void gFILE(const File *w) {
  bk->open();
  L2 a = IN2(w->a), w0 = IN2(w->w0), tw = IN2(w->tw);
  L pa = IN(w->pa), pm = IN(w->pm), y = IN(w->lab), rm = fld(y, 64, 17);
  bk->list(a), bk->list(w0), bk->list(tw), bk->list(pa), bk->list(pm), bk->list(y);
  L g = fld(y, fH, 24) + fld(y, fC1, 5, fC1), q = nz(fld(w0[0], 0, 64) + VERSION, w->lie) + 1;
  if (DELETED(15)) q = b1(y, 112);
  bk->mul(TAKE, form(pa, pm, cls(cFILE, g + fld(y, fROW, 17, fROW)), rm));
  settle(pa, fld(y, fROW, 17), a);
  settle(pm, rm, w0);
  settle(sc(pm, G(8)), rm, tw, q);
  bk->mul(EMIT, q, entry(a, 0, fld(tw[1], 64, 64), fld(w0[0], 64, 64), y, 1));
  bk->mul(EMIT, q * nz(fld(y, fC1, 5)), form(a, cls(cENTRY, g + fld(rm, 0, 17, fROW) + L(ONE << fHOT + 1)), pm));
  bk->close(b1(y, fON));
}
struct Entry { W a, tw; u128 pm, lab; };
static void gENTRY(const Entry *w) { // a is unary, with odd parity
  bk->open();
  L2 a = IN2(w->a), tw = IN2(w->tw);
  L pm = IN(w->pm), y0 = IN(w->lab), y = fld(y0, fHOT + 1, 31, fHOT + 1) + L(ONE << fHOT);
  R(i, 31) y += fld(y0, fHOT + 1 + i, 1, fHOT);
  bk->list(a), bk->list(tw), bk->list(pm), bk->list(y0);
  L g = fld(y0, 0, 24) + fld(y0, fROW, 22, fROW), n = hotInt(y);
  bk->mul(TAKE, form(a, cls(cENTRY, g + y), pm));
  settle(pm * hotPtr(y), fld(y0, fROW, 17) + hotRow(y), tw);
  bk->mul(EMIT, entry(a, n, fld(tw[1], 64, 64), n, y0, 0));
  L more = nz(n + fld(y0, fC1, 5));
  bk->mul(EMIT, DELETED(16) ? b1(y0, 112) : more, form(a, cls(cENTRY, g + fld(y, fHOT, 31, fHOT + 1)), pm));
  bk->close(b1(y0, fON));
}
static L memolab(const L &y, int lev) { return nodelab(fld(y, fROW, 31, fROW) + L(ONE << fKIND + 1 | ((ONE << lev) - 1) << fLM)); }
template <int N> struct Run { W x[N]; u128 lab, p; };
// a subtree of N words of memo. lab: row and index; bit 64 + i: word i is pending; bit 0: the gadget is in use
template <int N> static void gRUN(const Run<N> *w) {
  bk->open();
  vector<L2> x, c;
  R(i, N) x.push_back(IN2(w->x[i]));
  L y = IN(w->lab), p = IN(w->p), u = unitlab(fld(y, fROW, 17));
  R(i, N) bk->mul(EMIT, unit(sc(p, G(i)) + sc(b1(y, 64 + i), PENDING), x[i], u));
  for (int i = 0; i < N; i += 8) c.push_back(H(tCHUNK, vector<L2>(&x[i], &x[0] + min(N, i + 8))));
  int lev = 0;
  for (int n = c.size() / 2; n; n /= 2, lev++) R(i, n) c[i] = H(tMEMO, {c[2 * i], c[2 * i + 1]});
  bk->list(c[0]), bk->list(y), bk->list(p);
  bk->mul(TAKE, form(c[0], memolab(y, lev), p));
  bk->close(b1(y, 0));
}
// one chunk of any length. Bits 112 to 114: the first three blocks are used; 115: the last block has one word
static void gCHUNK(const Run<8> *w) {
  bk->open();
  L2 c = {L(TAGCV[tCHUNK][0]), L(TAGCV[tCHUNK][1])}, x[8];
  R(i, 8) x[i] = IN2(w->x[i]);
  L y = IN(w->lab), p = IN(w->p), m[3] = {b1(y, 112), b1(y, 113), b1(y, 114)}, odd = b1(y, 115), u = unitlab(fld(y, fROW, 17));
  MUST(17, {{m[1], m[0] + 1}}, 0);
  MUST(17, {{m[2], m[1] + 1}}, 0);
  R(i, 3) c = mux(m[i], c, blk(c, x[2 * i], x[2 * i + 1], 64, 0));
  c = mux(odd, blk(c, x[6], x[7], 64, 10), blk(c, x[6], {}, 32, 10));
  bk->list(c), bk->list(y), bk->list(p);
  bk->mul(TAKE, form(c, memolab(y, 0), p));
  auto un = [&](int i, const L &q) { return unit(q + sc(b1(y, 64 + i), PENDING), x[i], u); };
  R(i, 3) bk->mul(EMIT, m[i], un(2 * i, sc(p, G(2 * i))) * un(2 * i + 1, sc(p, G(2 * i + 1))));
  L q = p * gexp(m[0], 1, 2) * (gexp(m[1], 1, 2) * gexp(m[2], 1, 2));
  bk->mul(EMIT, un(6, q));
  bk->mul(EMIT, odd + 1, un(7, sc(q, 2)));
  bk->close(b1(y, 0));
}
struct Cut { W leaf, sib[LEAFD], y; u128 lf, lab, opt, ctr; };
// lab: the token's label. opt: the leaf's index (bits 0 to 14) and the new row (fROW)
static void gCUT(const Cut *w) {
  bk->open();
  L2 leaf = IN2(w->leaf), yb = IN2(w->y), z = leaf;
  L lf = IN(w->lf), y = IN(w->lab), o = IN(w->opt), ctr = IN(w->ctr), none = b1(y, fNONE), on = b1(y, fON),
    u0 = unitlab(fld(y, fROW, 17)), u1 = unitlab(fld(o, fROW, 17)), back = unit(G(UNITS - DEPTH - LEAFD - 1), leaf, u0);
  bk->mul(EMIT, unit(1, {fld(o, 0, LEAFD), 0}, u1));
  R(i, LEAFD) {
    L2 s = IN2(w->sib[i]), l = mux(b1(o, i), z, s);
    z = H(tNODE, {l, {l[0] + z[0] + s[0], l[1] + z[1] + s[1]}});
    bk->mul(EMIT, unit(G(1 + i), s, u1));
    back = back * unit(G(UNITS - DEPTH - LEAFD + i), s, u0);
  }
  bk->mul(EMIT, none + 1, back);
  bk->list(z), bk->list(yb), bk->list(lf), bk->list(y), bk->list(o), bk->list(ctr);
  MUST(18, {{on, gexp(o, LEAFD) + lf}}, 0);
  L live = nz(ctr);
  MUST(19, {{on, live + 1}}, 0);
  MUST(20, {{none, fld(o, fROW, 17)}}, 0);
  L h = fld(y, fH, 10), k = fld(y, 0, 24) + fld(y, fPHASE + 1, 1, fPHASE + 1), r1 = fld(o, fROW, 17, fROW);
  bk->mul(TAKE, form(z, cls(cROOT, h), ctr));
  bk->mul(EMIT, form(z, cls(cROOT, h), sc(ctr, 2)));
  bk->mul(TAKE, token(0, lf, k + fld(y, fROW, 17, fROW) + fld(y, fNONE, 1, fNONE)));
  bk->mul(EMIT, token(G(START), lf, k + r1 + L(ONE << fFRESH)));
  L a[6] = {yb[0], yb[1], place(y) + fld(o, fROW, 17, 32), 0, 0, 0};
  auto v = call(cBOUNDS, a, HI, 64, 0);
  bk->mul(TAKE, form(yb, cls(cBOUND, fld(y, fROW, 17, fROW) + fld(y, fNONE, 1, fNONE))));
  bk->mul(EMIT, form({v[0], v[1]}, cls(cBOUND, r1)));
  bk->close(on);
}
enum { BLOCK, NODE, LNODE, LRUN, STAMP, MINT, HEAD, GROUP, FILE_, ENTRY_, RUN60, RUN32, CHUNK, CUT, KINDS };
