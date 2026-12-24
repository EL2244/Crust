#!/usr/bin/env python3
"""Drops the checks of verifiers, hosts and readers one at a time, and names the first test that then fails.

Usage: BLAKE3=... python3 mutate.py [JOBS]. The edits are made in a copy under build/, and are switched at run time.
"""
import os
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

here = os.path.dirname(os.path.abspath(__file__))
work = here + '/build/mutants'


def off(cond):      # a condition that must hold
    return cond, '(@ || (%s))' % cond


def on(cond):       # a condition that refuses
    return cond, '(!@ && (%s))' % cond


def skip(statement):
    return statement, 'if (!@) ' + statement


# The file, the part of the tests, what is dropped, and the edits.
MUTANTS = [
    ('argument.h', 'a', 'words of the argument are canonical', off('x < Q')),
    ('argument.h', 'f', 'the argument is read to its end', off('pos == buf.size() && !acc')),
    ('argument.h', 'f', 'the proof of work', off('good(out[0]) || lazy')),
    ('argument.h', 'f', 'Merkle paths', off('top == root || ch.proving')),
    ('argument.h', 'a', 'field elements enter the transcript', skip('msg.put(e.c, 24);')),
    ('argument.h', 'a', 'roots enter the transcript', skip('msg.put(d);')),
    ('argument.h', 'a', 'a round reads the state', ('hash_many(state, in[0], 64, 1,', 'hash_many(@ ? DOMAIN("start") : state, in[0], 64, 1,')),
    ('hash.h', 'a', 'leaves are keyed by the state', ('"leaf key")).put(state)', '"leaf key")).put(@ ? Digest{} : state)')),
    ('hash.h', 'a', 'nodes are keyed by the state', ('"node key")).put(state)', '"node key")).put(@ ? Digest{} : state)')),
    ('argument.h', 'a', 'histograms enter the transcript', skip('ch.absorb(histogram.data(), 4 * count);')),
    ('argument.h', 'a', 'the total of a histogram', off('total == (u64)1 << depth')),
    ('argument.h', 'f', 'the top of the product trees', ('sum == c || ch.proving', 'sum == c || ch.proving || (@ && !l)')),
    ('argument.h', 'f', 'the lower layers of the product trees', ('E sum = ZERO;', 'E sum = ZERO; bool lower = @ && l;'), ('require(sum', 'require(lower || sum')),
    ('argument.h', 'f', 'the queries of level 1', ('w *= gamma; s.push_back(w);', 'w *= gamma; if (@ && level == 0) w = ZERO; s.push_back(w);')),
    ('argument.h', 'f', 'the queries of level 2', ('c += w * y[i];', 'if (@ && level == 1) s.back() = w = ZERO; c += w * y[i];')),
    ('argument.h', 'f', 'the queries of level 3', ('c += w * y[i];', 'if (@ && level == 2) s.back() = w = ZERO; c += w * y[i];')),
    ('argument.h', 'f', 'the queries of level 4', off('v == y[i] || ch.proving')),
    ('argument.h', 'f', 'the last test of the merged claim', off('weight * dot(last, eq_table(rc.data() + 12, 7)) == c')),
    ('record.h', 'f', 'the size of the batch', off('p.allowed()')),
    ('record.h', 'f', 'fingerprints are canonical', off('canonical(b.f.data(), b.f.size())')),
    ('record.h', 'f', 'the range of the high parts of B_0', off('w < TOPS')),
    ('record.h', '1', 'the public B_0 are canonical', off('canonical(b.B0.data(), b.B0.size())')),
    ('record.h', '1', 'the public products are canonical', off('canonical(b.P.data(), b.P.size())')),
    ('record.h', 's', 'the hash of the early values', off('Oracle(DOMAIN("early values")).put(b.early).digest() == b.early_hash')),
    ('record.h', 's', 'the sum of the early values', off('!with_early || early == sum')),
    ('record.h', 's', 'the stop word of alpha, in Ver', ('salted->stop && !press_on', 'salted->stop && !press_on && !@')),
    ('record.h', '2', 'the stop words of the colors', ('return !joined->stop; }', 'return @ || !joined->stop; }')),
    ('record.h', 'f', 'the stated salt', off('seen.salt == b.salt')),
    ('record.h', 'f', 'the stated state before the salt', off('seen.S0 == b.S0')),
    ('record.h', 'a', 'the scheme enters the transcript', skip('ch.absorb(&p.scheme, 4);')),
    ('record.h', 'a', 'the number of slots enters the transcript', skip('ch.absorb(&p.n, 4);')),
    ('record.h', 'a', 'the number of colors enters the transcript', skip('ch.absorb(&p.colors, 4);')),
    ('record.h', '2', 'the shared element', off('!memcmp(a.joined->top[k].data(), &b.top[k * D], 4 * D)')),
    ('record.h', 'f', 'the end of the sumcheck of products', off('sum == c')),
    ('record.h', 'f', 'the salt enters the transcript', skip('ch.absorb(b.fields.data(), b.fields.size());')),
    ('record.h', 'f', 'U enters the transcript', skip('ch.absorb(b.top.data(), 4 * b.top.size());')),
    ('record.h', 'f', 'fingerprints enter the transcript', skip('ch.absorb(b.f.data(), 4 * b.f.size());')),
    ('record.h', '1', 'B_0 enters the transcript', skip('ch.absorb(b.B0.data(), 4 * b.B0.size());')),
    ('record.h', '1', 'products enter the transcript', skip('ch.absorb(b.P.data(), 4 * b.P.size());')),
    ('record.h', 's', 'the map enters the transcript', skip('ch.absorb(b.listed.data(), n);')),
    ('record.h', 's', 'the digests ld enter the transcript', skip('ch.absorb(b.ld.data(), 32 * b.ld.size());')),
    ('record.h', 's', 'the early hash enters the transcript', skip('ch.absorb(b.early_hash.data(), 32);')),
    ('record.h', 'f', 'the claims of the pin', ('t < p.elements; t++) {       // the pin', 't < p.elements && !@; t++) {')),
] + [('record.h', 'f', 'the claim at the leaves of tree %d' % t, ('Range &x = ranges[t];', 'if (@ && t == %d) continue; Range &x = ranges[t];' % t)) for t in range(5)] + [
    ('record.h', 'f', 'the equations of Pack', skip('{                                            // the equations of Pack')),
    ('record.h', 'f', 'the claims on the keys', ('{ m.claim(left[t]);', '{ if (@ && t < l) continue; m.claim(left[t]);')),
    ('record.h', '2', 'the claims on the color keys', ('m.claim(left[t]);', 'if (@ && t >= l) continue; m.claim(left[t]);')),
    ('record.h', 'f', 'the claims on the digits in z', ('m.claim(right[t]);', 'if (@) continue; m.claim(right[t]);')),
    ('record.h', 'f', 'the split of the products', ('if (p.flow()) {                              // the split', 'if (p.flow() && !@) { //')),
    ('record.h', 'f', 'the forms', skip('{                                            // the forms;')),
    ('record.h', 's', 'the late forms', ('const Forms &f = p.scheme', 'if (@ && !set) continue; const Forms &f = p.scheme')),
    ('record.h', 's', 'the early forms', ('E extra = ZERO;', 'if (@ && set) continue; E extra = ZERO;')),
    ('flows.h', 'f', 'Open: the zero bits', off('!(v >> 51)')),
    ('flows.h', 'f', 'Open: the commitment', off('commitment(key, v, pk, ad) == cm')),
    ('flows.h', 'f', 'Pay: the address is payable', off('a.payable()')),
    ('flows.h', 'f', 'Pay: the hash of the entry', off('e.hash() == a.hs')),
    ('flows.h', 'f', 'Pay: b is canonical', off('canonical(e.b.data(), D)')),
    ('flows.h', 'f', 'Pay: K_1 is canonical', off('canonical(e.K[0].data(), D)')),
    ('flows.h', 'f', 'Pay: K_2 is canonical', off('canonical(e.K[1].data(), D)')),
    ('flows.h', 'f', 'record test: distinctness', ('(u32)i}).second)', '(u32)i}).second && !@)')),
    ('flows.h', 'f', 'Finish: the range of the product', on('!below(bar, 1024)')),
    ('flows.h', 'f', 'Finish: the forms', on('memcmp(f, &r.b.f[20 * i], 80)')),
    ('flows.h', 'f', 'Check: the identifier', on('o.id != r.id')),
    ('flows.h', 'f', 'Check: the range of k', ('|| !in_range(k) || !below(o.y', '|| (!@ && !in_range(k)) || !below(o.y')),
    ('flows.h', 'f', 'Check: the range of y', on('!below(o.y, 1024)')),
    ('flows.h', 'f', 'Check: the stop word', ('return ok & ((o.dx', 'return (@ || ok) & ((o.dx')),
    ('flows.h', 'f', 'Check: the mask of dv', off('(o.dx ^ dv_mask(k, o.ad)) == a.dv')),
    ('flows.h', 'f', 'Check: the forms', off('!memcmp(f, &r.b.f[20 * o.i], 80)')),
    ('flows.h', 'f', 'Dec: the address group', off('(a[pick].dv[0] & 7) == pick')),
    ('flows.h', 'f', 'D5: Pay', ('return pay(a, e) && a.fp == shown_fp && !mined', 'return (@ || pay(a, e)) && a.fp == shown_fp && !mined')),
    ('flows.h', 'f', 'D5: the shown fingerprint', ('== shown_fp && !mined', '== (@ ? a.fp : shown_fp) && !mined')),
    ('flows.h', 's', 'host: the depth of the path', on('r.path.size() != r.fields[0] - 6u')),
    ('flows.h', 's', 'host: canonical words', on('!canonical(r.u.p, r.u.n)')),
    ('flows.h', 's', 'host: the index of the record', on('r.record >> r.path.size()')),
    ('flows.h', 's', 'host: directions follow the pivots', ('for (const Step &s : r.path) at = mine < s.pivot ?', 'u32 level = 0; for (const Step &s : r.path) at = (@ ? !(r.record >> level++ & 1) : mine < s.pivot) ?')),
    ('flows.h', 's', 'host: the digest of the tree', on('memcmp(at.data(), &r.fields[37], 32)')),
    ('flows.h', 's', 'host: its own element', on('memcmp(r.u.p + j * D, x.T.e[0].data(), 4 * D)')),
    ('flows.h', 's', 'host: the stop word of alpha', on('s.stop')),
    ('flows.h', 's', 'batch tests: the size in the root', on('b.fields[0] != p.logn')),
    ('flows.h', 's', 'batch tests: the slot is listed', ('&& b.listed[f.i]', '&& (@ || b.listed[f.i])')),
    ('flows.h', 's', 'batch tests: pointed at once', off('pointed[f.i] == 1')),
    ('flows.h', 's', 'batch tests: the digest ld', off('b.ld[f.i] == listing(c, f)')),
    ('flows.h', 's', 'validators: the range of y', ('&& below(f.y, 1024)', '&& (@ || below(f.y, 1024))')),
    ('flows.h', 's', 'validators: the salt', off('f.salt == b.salt')),
    ('flows.h', 's', 'validators: H(U)', off('f.HU == hash_top(&b.top[f.i / 64 * D])')),
    ('flows.h', 's', 'validators: the early values', off('!memcmp(f.early.data(), &b.early[5 * f.i], 20)')),
    ('flows.h', 's', 'Chk: the range of k', ('if (!in_range(k) ||', 'if ((!@ && !in_range(k)) ||')),
    ('flows.h', 's', 'Chk: the range of y', on('!below(f.y, 1024)')),
    ('flows.h', 's', 'Chk: the stop word', ('return ok & (tag', 'return (@ || ok) & (tag')),
    ('flows.h', 's', 'Chk: the tag', off('tag(a.hs, k, c.ad, f) == f.tg')),
    ('flows.h', 's', 'Chk: Open', off('c.note.open(note_key(k, c.ad, a), a.pk, c.ad)')),
    ('flows.h', 's', 'Chk: the late forms', off('!memcmp(values, &m.b.f[5 * f.i], 20)')),
    ('flows.h', 's', 'D6: Pay', ('return pay(a, e) && a.fp == shown_fp && m.tests', 'return (@ || pay(a, e)) && a.fp == shown_fp && m.tests')),
    ('flows.h', 's', 'D6: the shown fingerprint', ('== shown_fp && m.tests', '== (@ ? a.fp : shown_fp) && m.tests')),
    ('flows.h', 's', 'D6: the batch tests', ('m.tests(c, f) && (c.dx', '(@ || m.tests(c, f)) && (c.dx')),
    ('flows.h', 's', 'D6: the mask of dv', off('(c.dx ^ dv_mask(k, c.ad)) == a.dv')),
    ('flows.h', 's', 'D6: the salt', off('f.salt == m.b.salt')),
    ('flows.h', 's', 'D6: H(U)', off('f.HU == hash_top(&m.b.top[f.i / 64 * D])')),
    ('clue.h', '1', 'Pay: the range of the quotients', on('x == 0 || x >= (Q + 6) / 8')),
    ('clue.h', '1', 'Pay: the fingerprint', off('a.fp == a.fingerprint()')),
    ('clue.h', '1', 'Pay: the root', off('root_of(o.leaves) == a.root')),
    ('clue.h', '1', 'Pay: the base leaf', off('leaf(o.base) == o.leaves[0]')),
    ('clue.h', '1', 'Pay: K is canonical', off('canonical(o.base.K[0].data(), 3 * D)')),
    ('clue.h', '2', 'Pay: the leaf of level 1', off('leaf(1, color & 1, o.one) == o.leaves[1 + (color & 1)]')),
    ('clue.h', '2', 'Pay: level 1 is canonical', off('canonical(o.one.w[0].data(), 4 * D)')),
    ('clue.h', '4', 'Pay: the leaf of level 2', off('leaf(2, color, o.two) == o.leaves[3 + color]')),
    ('clue.h', '4', 'Pay: level 2 is canonical', off('canonical(o.two.w[0].data(), 4 * D)')),
    ('clue.h', '1', 'Ver: the fields of the salt', on('memcmp(fields(m, h, context).data(), b.fields.data(), 32)')),
    ('clue.h', '1', 'Ver: distinctness', on('std::adjacent_find(f.begin(), f.end()) != f.end()')),
    ('clue.h', '1', 'D1: the identifier', on('full_id(first_id(r.salt, m, at), r.tags) != id')),
    ('clue.h', '1', 'D1: the check value', on('check_value(id, r.i, x->T.h, f, r.P) != chi')),
    ('clue.h', '2', 'D1: the color', on('(int)(r.i / N % m) != color')),
    ('clue.h', '1', 'D1: slot 0', on('r.i % N == 0')),
    ('clue.h', '1', 'the stop word of the tag', off('w != Q - 1')),
    ('clue.h', '1', 'Check: slot 0', ('|| i % N == 0', '|| (!@ && i % N == 0)')),
    ('clue.h', '1', 'Check: the check value', off('check_value(r.id, i, x->T.h, f, P) == r.chi[i]')),
    ('clue.h', '1', 'Check: the tag', off('mine == y')),
]

shutil.rmtree(work, ignore_errors=True)
os.makedirs(work)
text = {f: open(here + '/' + f).read() for f in os.listdir(here) if f.endswith(('.h', '.cpp', '.sh'))}
for number, (name, _, what, *edits) in enumerate(MUTANTS):
    for old, new in edits:
        assert text[name].count(old) == 1, (what, old)
        text[name] = text[name].replace(old, new.replace('@', 'dropped(%d)' % number))
assert 'typedef std::vector<u8> Bytes;' in text['hash.h'] and 'failures += !ok;' in text['test.cpp']
text['hash.h'] = text['hash.h'].replace('typedef std::vector<u8> Bytes;', 'typedef std::vector<u8> Bytes;\n'
    'inline bool dropped(int k) { static int m = atoi(getenv("DROP")); return m == k; }')
text['test.cpp'] = text['test.cpp'].replace('failures += !ok;', 'if (!ok) exit(1);')
for f, s in text.items():
    open(work + '/' + f, 'w').write(s)
subprocess.run(['sh', work + '/build.sh', 'test'], check=True, stderr=subprocess.DEVNULL)


def run(number):
    out = subprocess.run([work + '/build/test', MUTANTS[number][1]], env={'DROP': str(number)}, capture_output=True, text=True).stdout
    failed = [x[7:] for x in out.split('\n') if x.startswith('  FAIL')]
    return failed[0] if failed else None


with ThreadPoolExecutor(int(sys.argv[1]) if len(sys.argv) > 1 else 4) as pool:
    results = list(pool.map(run, range(len(MUTANTS))))
for (name, _, what, *_), result in zip(MUTANTS, results):
    print('%s, %s: %s' % (name, what, result or 'NO TEST FAILS'))
print('%d checks dropped, %d not noticed' % (len(results), results.count(None)))
sys.exit(None in results)
