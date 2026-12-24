"""Random histories for the payer's rule, Scan, Sync and recovery, with all rules and with one rule removed."""

import random
from collections import Counter
import model as M
from model import *

BLOCKS, RUNS = 200, 24


class Tx:
    def __init__(s, e, due, outs=(), blob=None):
        s.e, s.due, s.outs, s.blob, s.at = e, due, list(outs), blob, None


class Payer:
    def __init__(s, w, h, K, blob, pk, D, idle):
        s.w, s.h, s.K, s.blob, s.pk, s.D, s.idle = w, h, K, blob, pk, D, idle
        s.next, s.sent, s.wait, s.blob_tx, s.sleep = {}, [], -1, None, 0

    def slot(s, last, drop, inline=False):
        th = epoch(last)
        e = th + REACH
        m = s.next.get(e, 0)
        fin = [(x, y) for x, y, t in s.sent if t.at is not None and t.at <= last]
        if th <= s.wait and drop != 'restore':
            return None
        if not (e < s.D or any(e < x + s.idle for x, _ in fin)) and drop != 'deadline':
            return None
        if not (m < GAP or any(x == e and m <= y + GAP for x, y in fin)) and drop != 'gap':
            return None
        if s.h.mode == 'C' and not inline and not (s.blob_tx.at is not None and s.blob_tx.at <= last):
            return None
        s.next[e] = m + 1
        return e, m


def flip(R, x):
    i = R.randrange(len(x) * 8)
    return x[: i // 8] + bytes([x[i // 8] ^ 1 << i % 8]) + x[i // 8 + 1 :]


def history(seed, drop):
    R = random.Random(seed)
    S = Counter()
    M.chain.cache_clear()
    M.read_stream.cache_clear()
    tried.clear()
    rb = R.randbytes
    wallets = [Wallet(rb(32), drop != 'start') for _ in range(2)]
    streams, lists, blocks, heads, pool, mail = [], [], [], [], [], []
    payers, shared, honest, memos, pairs, irregular, dust = [], [], [], {}, set(), set(), set()

    def submit(t, censor=0.06):
        if R.random() < censor:
            S['censored'] += 1
        else:
            pool.append(t)

    def due(b):
        return b + (R.randrange(12) if R.random() < 0.2 else 0)

    def pay(p, b, last, tx=None):
        x = p.slot(last, drop, tx is not None)
        if not x:
            return
        e, m = x
        S['reuses'] += (p.K, e, m) in pairs
        pairs.add((p.K, e, m))
        cls = R.randrange(4)
        memo = rb(MEMO[cls])
        out, mm = note(p.K, p.pk, e, m, R.randrange(1000, 1 << 51), cls, memo, rb(8))
        t = tx or Tx(e, due(b))
        t.outs.append(out)
        p.sent.append((e, m, t))
        honest.append((p, out, t))
        memos[out[0]] = mm, memo
        if tx:
            return
        if R.random() < 0.05:
            S['abandoned'] += 1
        else:
            submit(t)

    for b in range(BLOCKS):
        last = b - 1 - FINAL
        if last >= 0 and b < BLOCKS - 2 * EPOCH:
            th = epoch(last)
            if R.random() < 0.25:  # a channel opens
                if shared and R.random() < 0.3:
                    w, h = R.choice(shared)
                else:
                    w = R.choice(wallets)
                    h = w.issue(th, R.choice('SPMMCC'))
                    if h and h.mode in 'MC':
                        shared.append((w, h))
                if h:
                    eta, loc, ent = h.seal()
                    S['altered entries'] += 1
                    S['altered entries opened'] += unseal(eta, flip(R, ent)) is not None
                    o = open_handle(eta, ent, last, rb(32), rb(32))
                    if o:
                        p = Payer(w, h, *o)
                        payers.append(p)
                        S['channels'] += 1
                        S['mode ' + h.mode] += 1
                        blob = p.blob
                        if blob:
                            assert accept(h, blob) == p.K
                            # a ciphertext of another length has no shared secret
                            nu, c, beta = blob[1], blob[2][:-1], blob[3]
                            K0 = H('key', h.pk, nu, c, bytes(32))
                            assert accept(h, (blob[0], nu, c, beta, conf(h.s, K0, nu, c, beta))) is None
                            bad = [blob[:i] + (flip(R, blob[i]),) + blob[i + 1 :] for i in range(5) if blob[i]]
                            S['tampered handshakes'] += len(bad)
                            S['tampered handshakes accepted'] += sum(accept(h, x) is not None for x in bad)
                            # a party with box, pk and the encapsulation key, without s
                            forged = make_blob(blob[0], rb(32), h.pk, gen(h.rho), rb(32), rb(32), blob[3])[1]
                            S['handshakes without s'] += 1
                            S['handshakes without s accepted'] += accept(h, forged) is not None
                            for x in (R.choice(bad), forged):
                                if h.mode == 'M':
                                    mail.append((b, x))
                                else:
                                    pool.append(Tx(th + REACH, b, blob=x))
                        if h.mode == 'M':
                            lag = R.choice((0, 0, 0, 1, 2, 3, 14))
                            if R.random() < 0.4:  # a later start block is posted first
                                be = (last + 1 + R.randrange(3, 9)).to_bytes(4, 'big')
                                lag = max(lag, 2)
                                mail.append((b, blob[:3] + (be, conf(h.s, p.K, blob[1], blob[2], be))))
                                S['late-start handshakes'] += 1
                            mail.append((b + lag, blob))
                        if h.mode == 'C':
                            p.blob_tx = Tx(th + REACH, due(b), blob=blob)
                            if R.random() < 0.5:
                                pay(p, b, last, p.blob_tx)
                                S['inline handshakes'] += 1
                            submit(p.blob_tx)
            for p in payers:
                if b >= p.sleep:
                    x = R.random()
                    if x < 0.02:
                        p.sleep = b + R.randrange(8, 60)
                    elif x < 0.035:
                        p.next, p.sent, p.wait = {}, [], th
                        S['lost counters'] += 1
                    elif x < 0.3:
                        for _ in range(R.choice((1, 1, 1, 2, 7))):
                            pay(p, b, last)
                if R.random() < 0.05:  # dust made with K
                    e = th + R.randrange(3)
                    o = note(p.K, p.pk, e, R.randrange(p.next.get(e, 0) + 7), R.randrange(1000), 0, b'', b'')[0]
                    dust.add(o)
                    pool.append(Tx(e, b, [o]))
                # an irregular output made with K, at a counter below the gap
                if R.random() < 0.012:
                    e, m, v, k = th + REACH, R.randrange(GAP), R.randrange(1000, 1 << 40), R.randrange(5)
                    c, _, hdr = note(p.K, p.pk, e, m, v, 0, b'', b'')[0]
                    r = H('rcm', link(p.K, 'view', e, m), hdr)
                    o = (
                        (com(r, p.pk, v - 10), e, hdr),
                        (com(r, rb(32), v), e, hdr),
                        (c, e + 1, hdr),
                        (rb(32), e, hdr),
                        note(p.K, p.pk, e, m, v, 0, b'', b'', low=R.randrange(1, 2048))[0],
                    )[k]
                    irregular.add(o)
                    pool.append(Tx(o[1], b, [o]))
            if blocks and blocks[-1] and R.random() < 0.5:  # a funded copy of a mined output
                o = R.choice(blocks[-1])
                pool.append(Tx(o[1], b, [o]))
                S['copies'] += o[1] >= epoch(b)
        outs = [(rb(32), epoch(b) + R.randrange(2), rb(16)) for _ in range(R.choice((0, 0, 3, 20)))]
        shakes, rest = [], []
        for t in pool:
            if t.e < epoch(b):
                S['expired'] += 1
            elif t.due > b:
                rest.append(t)
            else:
                t.at = b
                outs += t.outs
                if t.blob:
                    shakes.append(t.blob)
        pool = rest
        o, head, st = build_block(b, outs)
        blocks.append(o)
        heads.append(head)
        streams.append(st)
        lists.append(shakes)
        for w in wallets:
            if R.random() < 0.4 or b == BLOCKS - 1:
                w.sync(b - FINAL, streams, lists, [x for t, x in mail if t <= b])
    last = BLOCKS - 1 - FINAL
    mined = [o for bl in blocks[: last + 1] for o in bl]
    S['dust mined'] += len(dust & set(mined))
    S['irregular mined'] += len(irregular & set(mined))
    S['irregular tried'] += len({blocks[b][i] for b, i in tried} & irregular)
    for w in wallets:
        w.seen = {(x[0], x[10]) for x in w.accepted}
        for b, i, K, pk, e, m, v, cls, hdr, r, c in w.accepted:
            salt, root, B = heads[b]
            ok = blocks[b][i] == (com(r, pk, v), e, hdr) and check_path(
                salt, root, B, i, leaf(blocks[b][i]), path(salt, read_stream(streams[b])[4], i)
            )
            S['false credits'] += not ok
            S['irregular accepted'] += blocks[b][i] in irregular
        S['credits'] += len(w.credit)
        S['copies accepted, credited once'] += len({x[:2] for x in w.accepted}) - len(w.credit)
        S['credits not recovered'] += len(set(w.credit) - recover(w.seed, last, streams, lists, w.records))
        for c, x in w.credit.items():
            if c in memos and x[7]:
                (ad, ct, mac), memo = memos[c]
                S['memos'] += 1
                S['memos opened'] += open_memo(x[2], x[4], x[5], c, ad, ct, mac) == memo
                S['altered memos opened'] += open_memo(x[2], x[4], x[5], c, ad, flip(R, ct), mac) is not None
    for p in payers:
        S['channels with a handshake past retention'] += p.h.mode == 'M' and not p.w.polled.get(p.blob)
    for p, out, t in honest:
        if t.at is None or t.at > last:
            continue
        if p.h.mode == 'M' and not p.w.polled.get(p.blob):
            S['final notes behind a handshake past retention'] += 1
            continue
        S['final notes'] += 1
        S['misses'] += (t.at, out[0]) not in p.w.seen
    return S


if __name__ == '__main__':
    for drop in (None, 'gap', 'deadline', 'restore', 'start'):
        T = Counter()
        for seed in range(RUNS):
            T.update(history(seed, drop))
        if drop is None:
            print('all rules,', RUNS, 'histories of', BLOCKS, 'blocks')
            for k in sorted(T):
                print('  %-44s %d' % (k, T[k]))
            assert (
                not any(
                    T[k]
                    for k in (
                        'misses',
                        'reuses',
                        'false credits',
                        'credits not recovered',
                        'irregular accepted',
                        'altered memos opened',
                        'tampered handshakes accepted',
                        'handshakes without s accepted',
                        'altered entries opened',
                    )
                )
                and T['memos'] == T['memos opened']
            )
        else:
            print(
                'without the %s rule: final notes %d, misses %d, reuses %d, false credits %d'
                % (drop, T['final notes'], T['misses'], T['reuses'], T['false credits'])
            )
