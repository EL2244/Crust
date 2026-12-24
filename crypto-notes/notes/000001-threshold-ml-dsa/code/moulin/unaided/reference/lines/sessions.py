"""sessions.txt of moulin-unaided."""
import numpy as np
from moulin import fips204 as fips, online as on, params, party, signing as sg
from moulin.batch import dither_streams, lagrange_hash
from moulin.channel import Field, Run
from moulin.deal import C9, NK, Deal, wide_integers
from moulin.encoding import G, Hash, PRF, join, pack, unpack
from moulin.field import INTT_P, P, Y_POWERS, q
from moulin.rows import Claim, Rows, check_commitment
from .tapes import show, tape

hk, st = bytes([4]) * 64, bytes([5]) * 64
wide16 = lambda v: b"".join(int(x).to_bytes(16, "little", signed=True) for x in v)


def session(i, S):
    run = Run(i, S, hk, lambda n: st, {j: tape("key %d %d" % (min(i, j), max(i, j))).read(32) for j in S if j != i})
    nonces = tape("nonces").read(64 * len(S))
    run.begin(party.task_parts(party.KEYGEN, 0, bytes([1]) * 64, S, b""), [nonces[k:k + 64] for k in range(0, len(nonces), 64)], [nonces])
    return run


def rows_on(s, n, w):
    r = Rows()
    r.key, r.m = s.uniform(3 * n, P).reshape(n, 3), s.uniform(n * w, P).reshape(n, w)
    r.prod, r.tie = s.uniform(3 * n * w, P).reshape(n, w, 3), np.zeros((n, w), dtype=np.int64)
    return r


def lines():
    out = []
    put = lambda n, v: out.append((n, show(v)))
    # Formats
    com, places = {}, {}
    for o in (1, 2):
        com[o], places[o] = party.new_committee(2, o, 0, [tape("identity %d %d" % (o, i)).read(64) for i in (1, 2, 3)], bytes([7]) * 32)
    rho, t = tape("rho").read(32), tape("t").uniform(1536, q).reshape(6, 256)
    img, name = party.image(rho, t), bytes([2]) * 64
    put("committee", com[1].bytes())
    put("committee hash", com[1].hash())
    put("key hash", party.key_hash(rho, t, img))
    kb = tape("keys").read(96)
    share = party.Share(name, com[1], 2, rho, t, img, bytes([3]) * 64, tape("sh").uniform(NK, P), tape("sq").uniform(1280, q), {1: kb[:32], 3: kb[64:]})
    put("public part", share.public())
    put("stored share", share.bytes())
    put("key file", party.key_file(com[1], name, rho, t))
    put("stored mark", party.stored_mark(places[1][1].hk, party.key_file(com[1], name, rho, t), 2))
    put("task batch of 8", join(party.task(party.BATCH, 8, com[1], [1, 3], name)))
    tk = party.task(party.RESHARE, 0, com[1], [1, 3], name, com[2], party.key_hash(rho, t, img))
    put("task resharing", join(tk))
    put("task hash resharing", Hash("task", *tk))
    put("nonce resharing", PRF(hk, "nonce", st, *tk).read(64))

    def echo_bytes(run, f):
        v, tags = run._echo_out(f)
        return v + b"".join(tags[j] for j in sorted(tags))

    # Tools
    S = [1, 2, 3]
    run = session(2, S)
    dg, lw = run.dg, lagrange_hash(S)
    put("sid", run.sid)
    put("dg after round 0", dg)
    put("draw early kem 3", run.draw("early", "kem", 3).read(32))
    put("draw check on value abc", run.draw("check", "check-rnd", 0, dg, b"abc").read(64))
    put("wide integers, 16 bytes each", wide16(wide_integers(run)))
    put("dither of attempt 1 part 1, 16 bytes each", wide16(sg.chain_vector(dither_streams(run, 1, dg)[1], 1536, *params.SMALL.dither[1])))
    put("Echo weights on abc", echo_bytes(run, Field("echo", "weights", S, None, b"abc", S)))
    put("Encrypt 2 to 3, first bytes", PRF(run.keys[3], "encrypt", run.sid, 2, 3).read(32))
    put("stored key with 1", run.stored_key(1))
    rnd = tape("rnd").read(64)
    put("commitment seed-open to abc on tape rnd", run.commit("seed-open", b"abc", rnd) + rnd)
    put("commitments to tosses 1 to 4", run.toss_commit((1, 2, 3, 4), S).value)
    put("toss 4 on total 64 bytes 6, stream 1 0", G("toss", run.sid, 4, bytes([6]) * 64, 1, 0).read(32))
    put("zs prep round 0", pack(run.zs(5, P, "prep", 0, dg), P))
    put("zs load without lw", pack(run.zs(5, P, "load", dg), P))
    put("zs load", pack(run.zs(5, P, "load", dg, lw), P))
    put("zs share", pack(run.zs(5, q, "share", dg, lw), q))
    put("zs nonce", pack(run.zs(5, P, "nonce-pad", dg, lw), P))
    put("zs reveal", pack(run.zs(5, P, "reveal", dg), P))
    put("zs check", pack(run.zs(5, P, "check", dg), P))
    put("zs online round 2", pack(run.zs(5, P, "online", bytes([2]), dg), P))
    claim = Claim(rows_on(tape("mac"), 2, 3), Y_POWERS, np.zeros((2, 3), dtype=np.int64))
    put("Reveal step 1 before the pad", pack(claim.share(run.lead), P))
    c, _ = check_commitment(run, "key", [claim], [tape("y").uniform(6, P).reshape(2, 3)], [])
    put("Reveal step 2, key-commit", echo_bytes(run, Field("echo", "key-commit", S, None, c, S)))
    # Digests
    deal = Deal(run, 2, {j: j for j in S})
    deal.weights(tape("sd").uniform(12, P))
    put("dg after weights on tape sd", run.dg)
    put("dg after picks none and abc", Hash("pick", run.dg, b"", b"abc"))
    # Dealing
    runs = {i: session(i, S) for i in S}
    cts = {i: runs[i].kem_out({j: com[1].eks[j - 1] for j in S if j != i}) for i in S}
    run = runs[2]
    run.kem_in(places[1][1].dk, cts[2], {j: cts[j][2] for j in (1, 3)}, com[1].hash())
    put("ciphertexts of 2", cts[2][1] + cts[2][3])
    put("pair keys of 2 with 1 and 3", run.keys[1] + run.keys[3])
    masks = tape("masks").uniform(NK + C9, P)
    deal = Deal(run, 2, {j: j for j in S})
    f = deal.send(masks[:NK], masks[NK:])
    put("Deal step 2 on tape masks", f.value[1] + f.value[3])
    deal.take({})
    deal.tossed(bytes([6]) * 64)
    put("Deal step 4 on own points", deal.listed.value)
    # Online
    S, ps, A = [1, 2], params.SMALL, sg.matrix(rho)
    D = tape("D").uniform(NK, P)

    def attempt_of(run, i, a, pre, lift_line):
        s, ties = tape(pre + "attempt %d" % i), tape(pre + "ties")
        digit, test, cell, cover = rows_on(s, 256, 3), rows_on(s, 1, 3201), rows_on(s, 1, 120), rows_on(s, 429, 1)
        test.tie[0], cell.tie[0], cover.tie[3:, 0] = ties.uniform(3201, P), ties.uniform(120, P), ties.uniform(426, P)
        x = (INTT_P(test.m[0, :2816].reshape(11, 256)) + tape(pre + "zero %d" % i).uniform(2816, P).reshape(11, 256)) % P
        y, w = sg.Lift(ps, A, x, dither_streams(run, a, run.dg))
        if lift_line:
            put("Lift less mw at %d" % i, pack((w - digit.m.ravel()) % P, P))
        x_pub = INTT_P(test.tie[0, :2816].reshape(11, 256))
        return dict(y=y, dw=tape(pre + "dw").uniform(768, P), y_pub=sg.lift_round(ps, x_pub, np.zeros_like(x_pub)),
                    test=test, cell=cell, digit=digit, cover=cover)

    def online_lines(label, which, msg, lift_line=False):
        Mp, gens = fips.format_message(msg), {}
        for i in S:
            run = session(i, S)
            b = type("Batch", (), {})()
            b.run, b.share, b.ps, b.A, b.D, b.dg, b.s1 = run, share, ps, A, D, run.dg, tape("s1 %d" % i).uniform(1280, q).reshape(5, 256)
            att = {a: attempt_of(run, i, a, "" if a == 0 else "second ", lift_line) for a in which}
            gens[i] = on._rounds(b, att, Mp)
        put(label + "request", join(on.request(run.sid, list(which), Mp)))
        reply = None
        for rno in (1, 2, 3, 4):
            asks = {}
            for i in S:
                try:
                    asks[i] = gens[i].send(reply)
                except StopIteration:
                    pass
            if not asks:
                break
            for i in S:
                put(label + "online round %d, message of %d" % (rno, i), asks[i][3]["online-%d" % rno])
            f = asks[1][2][0]
            reply = {f.name: pack(sum(unpack(asks[i][3][f.name], f.fmt[0][1], P) for i in S) % P, P)}

    online_lines("", [0], b"abc", True)
    # Wider cases
    S3 = [1, 2, 3]
    run = session(2, S3)
    deal = Deal(run, 3, {j: j for j in S3})
    f = deal.send(masks[:NK], masks[NK:])
    put("Deal step 2 at T = 3", f.value[1] + f.value[3])
    for ks, n in ((0, 40), (0, 41), (1, 32), (2, 128), (3, 70), (3, 71)):
        p = params.select(n, ks)
        put("key set %d at %d signers" % (ks, n), " ".join(map(str, [*p.g, *p.lift, *p.caps, p.W_lo, p.W_hi])))
        streams = dither_streams(run, 0, run.dg)
        for part, cnt in ((0, 1280), (1, 1536)):
            put("key set %d at %d signers, dither %d" % (ks, n, part), wide16(sg.chain_vector(streams[part], cnt, *p.dither[part])))
    # More requests
    online_lines("two attempts, ", [0, 1], b"abc")
    online_lines("last pick, ", [0], b"3214492")
    online_lines("no pick, ", [0], b"113734970")
    online_lines("one pick of two, ", [0, 1], b"113734970")
    return out
