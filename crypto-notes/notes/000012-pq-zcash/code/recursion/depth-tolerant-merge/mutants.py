#!/usr/bin/env python3
# Deletes or weakens one check, claim or hash input at a time, and runs the tests on the result.
# It needs bin/libblake3.a and the first 32 leaves. Arguments: the number of jobs, and optionally
# a range of mutants such as 0:50.
import os, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

here = os.path.dirname(os.path.abspath(__file__))
L, N, S, P = 'leaf_test 4', 'node_test', 'seal_test', 'program_test probes'
mutants = []
def group(name, tests, *pairs):
    mutants.extend((name, tests, a, b) for a, b in pairs)

group('object.h', [N],
      ('if (c > 250) r.ok = false;', ';'), ('++nodes > MAX_NODES || ', ''), (' || s >> 6', ''),
      (' || (k1 && !k0)', ''), ('(s & 16 && !cut) || ', ''), ('(s & 32 && !repeat) || ', ''),
      ('cut & repeat || ', ''), ('(cut | repeat) & ~used', 'cut & ~used'),
      ('(cut | repeat) & ~used', 'repeat & ~used'), ('k >= all.size() || ', 'k >= all.size() ? (k = 1, false) : '),
      (' || open[k]', ''), (' || all[k]->node != nd', ''),
      ('if (nd && v->child[b]->id.shape != v->id.child[b / 4]) r.ok = false;', ''),
      ('h >> 5 || ', ''), ('leaves + 4 * node > 7 || ', ''), ('leaves + node == 0 || ', ''),
      (' || (o.sealed && leaves)', ''), ('return r.done();', 'return r.ok;'),
      ('!n.work_ok || ', ''), ('o.bodies.size() != o.tops.size()', 'o.bodies.size() < o.tops.size()'),
      ('check_seal(*o.tops[0]->rec, o.bodies[0]) ? 0', 'true ? 0'),
      ('i < o.tops.size(); i++) {\n    Vertex& t', 'i < 1; i++) {\n    Vertex& t'),
      ('decide_node(*t.rec, nb)', '0'), ('decide_leaf(*t.leaf, lb)', '0'),
      ('!st.fold.inputs_bad && ', ''), (' && !st.fold.self_check', ''),
      ('if (a.sealed || b.sealed) return false;', ''), ('o.weight() / 4 - 1) > MAX_NODES', '0) > MAX_NODES'),
      ('count_nodes(o) >= MAX_NODES || ', ''), ('key.append((char*)&c, 4);', ''),
      ('key((char*)v->name, 32);', 'key((char*)&v, 8);'))
group('coder.h', [L, N],
      ('if (acc) ok = false;', ''), ('if (v >= q) ok = false;', ''), ('return ok && p == end;', 'return ok;'),
      ('p != end || ', ''), (' || st[0].state != Coder::L || st[1].state != Coder::L', ''),
      ('code < 16 || code > 16 * 30', 'false'))
group('leaf_code.h', [L], ('if (n > LEAF_CAP) return false;', ''), ('if (!r.done()) return false;', ''),
      ('if (std::abs(v) > 128 * 1024) return false;', ''))
group('node_code.h', [N], ('if (n > NODE_CAP) return false;', ''), ('return r.done();', 'return r.ok;'),
      ('if (std::abs(z[i]) >= 8000) return false;', ''), ('bits < 1 || bits > 48', 'bits < 1'))
group('leaf.h', [L, N],
      ('.add(ID_LEAF, 32)', ''), ('.add(r.x, XBYTES)', ''), ('.add(r.d[0], DG)', ''),
      ('.add(r.chain[0], 32)', ''), ('.add(r.d[1], DG)', ''), ('g.add(r.chain[1], 32)', 'g'),
      ('return nu.z();', 'return false;'), ('.add(&j, 1)', ''), ('45 * 5776', '45 * 76'),
      ('X[X_U] = r.u;', 'X[X_U] = K();'))
group('leaf_check.h', [L],
      ('bad |= BAD_T;', ';'), ('rho < LER; rho++)\n    for (int k = 0; k < D; k++) {\n      Q.t', 'rho < LER - 1; rho++)\n    for (int k = 0; k < D; k++) {\n      Q.t'),
      ('bad |= BAD_U;', ';'), ('rem[k] != rem[D - k] : rem[0] != 0', 'rem[k] != rem[D - k] : false'),
      ('k ? rem[k] != rem[D - k] :', 'k ? false :'), ('bad |= BAD_F;', ';'), (': !rem[0].z()', ': false'),
      ('k ? !(rem[k] == rem[D - k])', 'k ? false'), ('bad |= BAD_L4;', ';'),
      ('a < 21; a++) {\n    i64 v', 'a < 20; a++) {\n    i64 v'), ('x < -(1 << 20) || ', ''), (' || x >= 1 << 20', ''),
      (' || (z[i] && i >= 316 * D && i < 323 * D)', ''), ('i < 323 * D', 'i < 322 * D'),
      ('abs(z[i]) > 128 * 1024 || ', ''),
      ('k = 0; k < 4; k++)\n    if (4', 'k = 1; k < 4; k++)\n    if (4'), ('k < 4; k++)\n    if (4', 'k < 3; k++)\n    if (4'),
      ('4 * s[k] >', 's[k] >'), ('return s[4] <= LEAF_BOUND[8];', 'return true;'), ('a * a + b * b', 'a * a'),
      ('(used ? q : 1)', 'q'), ('(used ? q : 1)', '(used ? ~0ULL : 1)'), ('(a == 0 && (', '(('),
      ('!page_is_canonical(b) || ', ''), (' || kpw(r.kappa, LI) == K(1)', ''),
      ('if (!leaf_planes_fit(b.z)) return BAD_NORM;', ''), ('if (norm2(page.data()) > S0) return BAD_NORM;', ''),
      ('!leaf_digest<Wide>(page.data(), n, g) ||', 'leaf_digest<Wide>(page.data(), n, g),'),
      (' || memcmp(g.g[n].d, r.d[n], DG)', ''), ('r.d[n], DG)', 'r.d[n], DG - 1)'),
      ('memcmp(g.g[n].d', 'n && memcmp(g.g[n].d'), ('memcmp(g.g[n].d', '!n && memcmp(g.g[n].d'),
      ('if (!in_window(b)) bad |= BAD_WINDOW;', ''), (' && word_test_p(g.p[round])', ''), ('g.g[round].ok && ', ''))
group('matrices.h', [L],
      ('i < 3 * D; i++)\n    if (p', 'i < 3 * D - 1; i++)\n    if (p'),
      ('quot < -(1 << (bits - 1)) || ', ''), (' || quot >= 1 << (bits - 1)', ''),
      ('(g.o[w] & 0x55555500) == 0x55555500 || ', ''), (' || (g.o[w] & 0xaaaaaa00) == 0xaaaaaa00', ''),
      ('if (g.e[w] >> 16 == 0xffff) g.ok = false;', ''))
group('node.h', [N],
      ('.add(ID_NODE, 32)', ''), ('.add(&sb_, 1)', ''), ('.add(n.tag_in, sizeof n.tag_in)', ''),
      ('.add(n.d[0], DG)', ''), ('g.add(n.chain[0], 32)', 'g'), ('.add(n.d[1], DG)', ''),
      ('memcpy(in + 1, n.chain[1], 32)', 'memset(in + 1, 0, 32)'), ('&n.fp[i / 3].a[i % 3]', '&n.fp[0].a[i % 3]'),
      ('memcpy(in + 177, n.d[2], DG)', 'memset(in + 177, 0, DG)'), ('g.add(n.chain[2], 32).add(s)', 'g.add(s)'),
      ('.add(s).get', '.get'), ('1 + id.child[z]', '1'),
      ('!(n.c.xi.a[1] | n.c.xi.a[2]) || ', ''), ('in_H(n.c.nu) || ', ''), (' || in_H(n.c.kappa)', ''),
      ('29911889000ULL', '2991188900000ULL'), ('n.r.z() || ', ''), ('in_H(n.r) || ', ''),
      (' || n.r == n.c.kappa', ''), ('return in_H(n.a);', 'return false;'),
      ('n.degenerate = degenerate1(n);', ''), ('n.degenerate |= degenerate2(n);', ''),
      ('n.degenerate |= degenerate3(n);', ''), ('n.u = g.ext()', 'n.u = K()'))
group('decide.h', [N],
      ('b.cf[g][i] >= q || ', ''), (' || (b.cf[g][i] && !used_coef(n.id.shape, g, i % 16, i / 16))', ''),
      ('v < -64 || ', ''), (' || v > 63', ''), ('if (s > S0) bad |= N_NORM;', ''),
      ('!pg.digest<Wide>(k, b0.data()) ||', 'pg.digest<Wide>(k, b0.data()),'),
      (' || memcmp(pg.g[k].d, n.d[k], DG)', ''), ('n.d[k], DG)', 'n.d[k], DG - 1)'),
      ('memcmp(pg.g[k].d', 'k && memcmp(pg.g[k].d'), ('memcmp(pg.g[k].d', 'k != 1 && memcmp(pg.g[k].d'),
      ('memcmp(pg.g[k].d', 'k != 2 && memcmp(pg.g[k].d'), (', ok &= word_test_p(p[j])', ''),
      ('ok && g[k].ok', 'ok'), ('bad |= N_RANGE;', ';'), ('return bad | N_NORM;', ';'),
      ('bad |= nat.bad;', ''), ('bad |= N_T;', ';'), ('r < KA; r++) {\n    fold', 'r < KA - 1; r++) {\n    fold'),
      ('bad |= N_Y;', ';'), ('e < 3; e++) {', 'e < 2; e++) {'), ('bad |= N_V;', ';'),
      ('if (abs(v) >= 8000) return false;', ';'), ('s <= S0 && ', ''), ('norm2(b) <= S1 && ', ''),
      (' && s + pages <= TOP_SUM', ''), ('sum += s;', ''))
group('node_check.h', [N],
      ('if (y.z()) bad |= V_DIVISOR;', ''), ('if (!v.z())', 'if (z.second != 1 && !v.z())'),
      ('if (!v.z())', 'if (z.second != 2 && !v.z())'), ('if (!v.z())', 'if (z.second != 3 && !v.z())'),
      ('if (!v.z())', 'if (z.second != 4 && !v.z())'),
      ('ok &= put_planes(g_col', 'put_planes(g_col'), ('ok &= s >= 0 && s < 1 << 27;', ''),
      ('ok &= put_planes(b1, r0', 'put_planes(b1, r0'))
group('base.h', [N], ('x < 0 || x >> np', 'x < 0'))
group('closure.h', [N, P],
      (', p.wiring.push_back(z.first)', ''), ('if (t.b >= 0) s.wire(wC, 4 * u, c);', 'if (t.first_b) s.wire(wC, 4 * u, c);'),
      ('u < 648; u++', 'u < 512; u++'), ('u < 324; u++', 'u < 283; u++'))
group('hash_lanes.h', [P, N],
      ('if (plan)\n      HL_.eqs.push_back({{{lane[i], 1}},', 'if (plan && i != 15)\n      HL_.eqs.push_back({{{lane[i], 1}},'),
      ('HL_.eqs.push_back({t, carry', 'if (mi != 5) HL_.eqs.push_back({t, carry'))
group('slots.h', [N, P],
      ('b.zero(a - X[COPIED[k + 1]], 1);', ''), ('for (int k : {0, 2})', 'for (int k : {0})'),
      ('b.zero(I + by(horner(m, 4', 'if (0) b.zero(I + by(horner(m, 4'), ('b.zero(horner(f, 6', 'if (n) b.zero(horner(f, 6'),
      ('t = t + by(b.mul(wa, wb) - wc, oROW, z, rGATE + k);', ''))
group('program.h', [N, P],
      ('b.zero(sum - cs, 3);', ''), ('b.zero(horner(f, 3, own(oBASE, -1, bRM)) - tot, 4);', ''))
group('weights.h', [P, N],
      ('s.row(rI, free_place(I_ONE), te[eONE]), s.constant(te[eONE]);', ''),
      ('K w = te[eWP] * p.sg[n];', 'K w;'), ('K w = te[eWP] * p.sg[n];', 'K w = n < 14 ? te[eWP] * p.sg[n] : K();'),
      ('K w = te[eWP] * p.sg[n];', 'K w = te[eWP];'), ('K w = te[eWO] * p.sg[k];', 'K w;'),
      ('K w = te[eWO] * p.sg[k];', 'K w = k ? te[eWO] * p.sg[k] : K();'),
      ('K w = te[eG + g / 2];', 'K w = g / 2 == 3 ? K() : te[eG + g / 2];'), ('w = te[eSL + g];', 'w = K();'),
      ('w = te[eSL + g];', 'w = g == 23 ? K() : te[eSL + g];'), ('K w = te[eVR + 8 * z + n];', 'K w;'),
      ('K w = te[eVR + 8 * z + n];', 'K w = n ? te[eVR + 8 * z + n] : K();'),
      ('s.gate_rows(rGATE + k, k, te[eGATE + k]);', 's.gate_rows(rGATE + k, k, k ? K() : te[eGATE]);'),
      ('s.kappa_rows(lZ, 4 * 316, 28, te[5]);', ''), ('4 * 316, 28,', '4 * 316, 27,'),
      ('K w = te[10 + 21 * col + a];', 'K w;'), ('K w = te[10 + 21 * col + a];', 'K w = a < 20 ? te[10 + 21 * col + a] : K();'),
      ('K w = tk(kWP + k) * p.sg[r];', 'K w;'), ('K w = tk(kWP + k) * p.sg[r];', 'K w = r < 2 ? tk(kWP + k) * p.sg[r] : K();'),
      ('K w = tk(kWO + k);', 'K w;'), ('te[eB2 + k], te[eB3 + k], use', 'te[eB2 + k], te[eB2 + k], use'),
      ('tau(pows(r.tau, ntau)),', 'tau(pows(K(1), ntau)),'), ('shift = kpw(c.tau, SLOT_SHIFT)', 'shift = K(1)'),
      ('hash0 = shift * shift * c.tau', 'hash0 = K()'), ('if (e < 8) link[e] = neg(w * p.c.sigma);', ''),
      ('v = te[kL4] * TT[c];', 'v;'))
for e in 'eT eY eV eTAB eSYM eBIT eWE eOUT eX'.split():  # a whole claim, by a zero in place of its power of tau
    group('weights.h', [N, P], ('xinv = kinv(c.xi),', 'tau[%s] = K(), xinv = kinv(c.xi),' % e))
for e in 'kT kU kF kPRE1 kB2 kB2+1 kB3 kB3+1 kWE'.split():
    group('weights.h', [N, P], ('xinv = kinv(c.xi),', 'tau[leaf_exp(1, %s)] = K(), xinv = kinv(c.xi),' % e))
group('sealed.h', [N],
      ('if (memcmp(d, n.d[k], DG)) return false;', ''), ('n.d[k], DG)', 'n.d[k], DG - 1)'),
      ('if (w >> 16 == 0xffff) return false;', ';'), ('if (clear.norm[k] > g_bound(true, k)) return false;', ';'),
      ('clear.norm[k] > g_bound(true, k)', 'clear.norm[k] > S0'), ('if (!r.done()) return false;', ''),
      ('if (!node_slot(n.id.shape, k / 4) && !clear.base[k].z()) return false;', ';'),
      ('w.bytes(ID_NODE, 32), ', ''), ('w.bytes(&s, 1), ', ''), ('w.bytes(n.chain[2], 32), ', ''),
      (', w.bytes(clear.data(), clear.size())', ''))
group('seal.h', [S],
      *[('check(%s' % c, 'check(true || %s' % c) for c in
        ['!rho.xi', 'evaluate()', 'image()', 'm[v] !=', 'gap()', 'f[0] *', 'g_dot(ev', 'g_dot(w.data(), y',
         'g_dot(w.data(), f', 'g_dot(code_row', 's.t.pos']],
      ('t.absorb(prefix.data(), prefix.size());', ''), ('t.msg(root.data(), TV);', 't.raw(root.data(), TV);'),
      ('t.msg(val.data(), nf);', 't.msg(val.data(), nf), t.pending.clear();'),
      ('t.msg((void*)&x, 12);', 't.raw((void*)&x, 12);'), ('t.msg((void*)m, 16 * D);', 't.raw((void*)m, 16 * D);'),
      ('t.msg(f, 2);', 't.raw(f, 32);'), ('t.msg(s, D);', 't.raw(s, 16 * D);'),
      ('t.msg(y.data(), columns);', 't.raw(y.data(), 16 * columns);'), ('t.msg(&sample);', 't.raw(&sample, 16);'),
      ('t.msg(f.data(), f.size());', 't.raw(f.data(), 16 * f.size());'),
      ('t.msg(h, degree);', 't.msg(h, degree), t.pending.clear();'),
      ('t.msg(h, 2);\n  t.arrow(work)', 't.raw(h, 32);\n  t.arrow(work)'), ('t.msg(h, 2);\n    t.arrow()', 't.raw(h, 32);\n    t.arrow()'),
      ('t.arrow(G_UPSILON)', 't.arrow()'), ('t.arrow(G_COLUMNS)', 't.arrow()'), ('t.arrow(G_QUERY)', 't.arrow()'),
      ('v, G_FOLD)', 'v, 0)'), ('t.arrow(G_QUERY)', 't.arrow(G_FOLD)'), ('at.resize(lv.queries);', 'at.resize(2);'),
      ('G iota = t.binary(), p = iota;', 'G iota = t.binary(), p;'), ('p *= iota;', 'p = G();'),
      ('p *= iota;', ''), ('k++, p *= theta', 'k++'), ('n < at.size(); n++)\n      check', 'n < 1; n++)\n      check'))
group('seal_field.h', [S],
      ('if (w & mask) refuse("work");', ''), ('if (known[0] != root) refuse("root");', ''),
      ('refuse("field value"), ', ''), ('memcpy(call + 33, &nonce, 4);', 'if (prover) memcpy(call + 33, &nonce, 4);'),
      ('memcpy(&in[1], state, 32);', ''), (', memcpy(in + 32, b.data(), TV)', ''))

# mutants that no test can reach
expected = {'!st.fold.inputs_bad && ': "the merger's check of its own node implies it",
            'check(!rho.xi': 'needs a degenerate answer of the oracle',
            'n.degenerate = degenerate1(n);': 'needs a degenerate answer of the oracle',
            'n.degenerate |= degenerate2(n);': 'needs a degenerate answer of the oracle',
            'n.degenerate |= degenerate3(n);': 'needs a degenerate answer of the oracle'}

def run(m):
    name, tests, a, b = m
    d = tempfile.mkdtemp(dir=os.path.dirname(here))  # beside this folder, for the relative includes
    try:
        for f in os.listdir(here):
            if f.endswith(('.h', '.cpp', '.sh')):
                shutil.copy(os.path.join(here, f), d)
        os.mkdir(d + '/bin'), shutil.copy(here + '/bin/libblake3.a', d + '/bin')
        os.symlink(here + '/leaves', d + '/leaves')
        text = open(d + '/' + name).read()
        assert a in text, a
        open(d + '/' + name, 'w').write(text.replace(a, b, 1))
        for t in tests:
            subprocess.run(['sh', 'build.sh', t.split()[0]], cwd=d, check=True)
            p = subprocess.run('STOP=1 timeout 900 bin/' + t, shell=True, cwd=d, capture_output=True)
            if p.returncode:
                return 'dies  ' + t.split()[0]
        return 'lives' if a in expected else 'LIVES'
    finally:
        shutil.rmtree(d)

lo, hi = map(int, sys.argv[2].split(':')) if len(sys.argv) > 2 else (0, len(mutants))
short = lambda s: ' '.join(s.split()) or '(nothing)'
with ThreadPoolExecutor(int(sys.argv[1])) as pool:
    results = []
    for m, r in zip(mutants[lo:hi], pool.map(run, mutants[lo:hi])):
        results.append(r)
        print('%-19s %s: %s -> %s' % (r, m[0], short(m[2]), short(m[3])), flush=True)
        if r == 'lives':
            print(' ' * 20 + '(%s)' % expected[m[2]])
print('%d of %d mutants die' % (sum(r.startswith('dies') for r in results), len(results)))
sys.exit('LIVES' in results)
