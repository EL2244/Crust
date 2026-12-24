"""The checks that no edit of a request reaches: cheating parties, failed draws and replies. Run: python3 -m unittest"""
import unittest
from unittest.mock import patch

import keys
import proof
from check import Script
from group import Group, dec, image, le, np, pad, row, unpack20
from core import Abort


class Lax(keys.Relay):
    def close(s, listed): s.k += 1


def world(*terms, pool=None):
    w = Script("checks")
    w.key(*terms)
    if pool:
        w.pool(*pool, 0, 0)
    return w


class Checks(unittest.TestCase):
    def refused(t, why, call, *x):
        with t.assertRaisesRegex(Abort, why):
            call(*x)

    def test_descriptions(t):
        listed = lambda n, size=2592: [bytes([i]) * size for i in range(n)]
        keys.Description(keys.describe(1, 13, 2, 3, bytes(255), listed(16)))
        t.refused("V1", keys.Description, keys.describe(1, 13, 2, 3, b"", listed(17)))
        for name, x in (b"", listed(4, 2591)), (bytes(256), listed(4)), (b"", listed(256)):
            t.refused("length", keys.describe, 1, 13, 2, 3, name, x)
        seeds = [bytes([i]) * 32 for i in range(3)]
        d = keys.Description(keys.describe(0, 1, 2, 0, b"", [keys.identity(x)[0] for x in seeds]))
        t.assertEqual(d.place(seeds[1]), 2)
        t.refused("zeros", d.place, seeds[0])

    def cheated(t, k, lie):
        """Party 1 forms its message of round k under lie. It gives the run of party 3 with its reply to this round, then to each later one."""
        w = world(0, 1, 2, 3, 0)
        w.keying(0)
        relay, out = Lax(w.description), w.replies
        for at in range(1, 5):
            asks = relay.round(out)
            if at >= k:
                yield w.runs[2], asks[2]
            with lie(w.runs[0]) if at == k - 1 else patch.object(t, "idle", 0, create=True):
                first = w.runs[0].step(asks[0])
            out = [first] + [run.step(x) for run, x in zip(w.runs[1:], asks[1:])]

    def test_a_party_that_lies_in_key_generation(t):
        coin = lambda run, deal=keys.KeyGen.deal: patch.object(run, "deal", lambda name, *x: bytes(32) if name == b"coin" else deal(run, name, *x))
        ek = lambda run: patch("fips.kem_keygen", lambda *x: (b"\xff" * 1568, b""))
        deal = lambda run: patch.object(run, "payload", lambda l: bytes(32 * len(run.d.sent(1, l))))
        for k, lie, why in (2, coin, "V4"), (2, ek, "V4"), (3, deal, "V6"):
            run, x = next(t.cheated(k, lie))
            t.refused(why, run.step, x)
        late = t.cheated(3, lambda run: patch("keys.pack_mod_q", lambda v: b"\xff" * keys.IMAGE))
        next(late)
        run, x = next(late)
        t.refused("V7", run.step, x)
        run, x = next(t.cheated(4, lambda run: patch.object(t, "idle", 0, create=True)))
        run.step(x)

    def test_both_lines_of_the_key_check(t):
        spike, flat = (lambda x, n=n: np.r_[[x] * n, [0] * (2816 - n)] for n in (1, 256))
        t.assertEqual([keys.passes(row(1), x) for x in (spike(2000), spike(2200), flat(20), flat(50))], [True, False, True, False])

    def test_failed_draws(t):
        pad(row(15), bytes(1484 - 332) + b"\xff" * 332)
        t.refused("runs out", pad, row(15), bytes(1484 - 333) + b"\xff" * 333)
        w = world(1, 13, 2, 4, 3, pool=(15, 8, 0))
        with patch.object(Group, "piece", lambda *x: None):
            t.refused("V8", keys.recover, w.seeds[0], w.description, w.data)
            w.keying(0), w.go(2)
            t.refused("V5", w.runs[0].step, w.asks[0])
        w.reach(15, "commit", 1, 1)
        with patch.object(Group, "nonce", lambda *x: None):
            t.refused("draw", w.ks[0].commit, w.asks[0])
        w.ks[1].commit(w.asks[1])
        t.assertEqual([len(k.pools) for k in w.ks], [0, 1, 1, 1])

    def test_the_edges_of_a_grid(t):
        dec(row(15), bytes(384) + le(22**13 - 1, 429))
        t.refused("range", dec, row(15), bytes(384) + le(22**13, 429))
        g = Group(0, 7, 2, 3, 0, bytes(32), None, None)
        for j in range(3):
            y, w = g.nonce((b"", b"", b""), b"", j)
            t.assertTrue((image(g.P, g.rho, y) == w * 16368).all())

    def test_a_refusal_ends_a_run(t):
        w = world(1, 13, 2, 4, 3)
        for start in lambda: w.keying(0), lambda: w.making(15, 0):
            start(), w.go(1)
            t.refused("too short|P2", w.runs[0].step, w.asks[0][1:])
            t.refused("over", w.runs[0].step, w.asks[0])
            w.runs[1].step(w.asks[1])

    def test_a_pool_of_another_key(t):
        w, other = world(1, 13, 2, 4, 3), world(1, 13, 3, 4, 3)
        w.on(15), other.on(15)
        t.refused("not kept", w.ks[0].keep, other.made(1, 0, 0)[0][0])
        w.ks[0].keep(w.made(1, 0, 0)[0][0])

    def test_false_parts_and_the_last_kits(t):
        w = world(0, 1, 2, 3, 0, pool=(7, 16, 16))
        w.pool(7, 48, 48, 1, 0)
        (c, (small, large)), honest, seen = w.sets[7], w.net, []
        w.stock(7, 48)

        def signs(at, bit):
            def net(step, asks):
                seen.append(step)
                r = honest(step, asks)
                if step == "release":
                    r[0] = r[0][:at] + bytes([r[0][at] ^ bit]) + r[0][at + 1:]
                return r
            c.net, seen[:] = net, []
            while "release" not in seen:
                w.lists += 1
                sig = c.list(large, w.approvers, (6, 3, 3, 0), b"c", bytes([w.lists]))
            return sig, seen[-1]
        t.assertEqual(signs(1600, 1), (None, "close"))
        t.assertEqual(signs(0, 1), (b"", "reclaim"))
        while not (sig := signs(0, 0)[0]):
            pass
        small.counter, before, c.net = 14, len(c.free), honest
        w.wanted, w.left = "score", 1
        t.refused("stop", c.list, small, w.approvers, (6, 3, 3, 0), b"c", b"")
        t.assertEqual((before - len(c.free), w.asks[0][16:19]), (2, bytes([2, 14, 0])))

    def test_the_pools_of_a_life(t):
        w = world(1, 13, 2, 4, 3)
        w.ks[0].names, w.ks[1].names = set(range(65536)), set(range(65535))
        t.assertEqual(w.pool(15, 1, 0, 0, 0), "[false, true, true, true]")

    def test_a_false_gate_fails_at_both_verifiers(t):
        w = world(0, 1, 2, 3, 0)
        for lie in 0, 1:
            w.making(7, 0), w.go(27)
            w.runs[0].eta[0][-1] ^= lie
            w.replies = [run.step(x) for run, x in zip(w.runs, w.asks)]
            w.runs[0].eta[0][-1] ^= lie
            w.go(3)
            for run, x in zip(w.runs[1:], w.asks[1:]):
                t.refused("P5", run.step, x) if lie else run.step(x)
        proof.test(proof.write([3, 1, 2**16]), proof.write([5, 14, 2**16]))
        t.refused("P5", proof.test, proof.write([3, 1, 2**16]), proof.write([5, 14, 2**17]))

    def test_a_call_needs_a_flag_and_a_body_that_was_sent(t):
        w, seen = world(2, 13, 2, 4, 3, pool=(15, 64, 0)), set()
        while len(seen) < 3:
            w.reach(15, "flags", 1, 6)
            for k, x in zip(w.ks, w.asks):
                k.flags(x)
                o = k.lists[x[:16]]
                flags = [k.flag(o, y) for y, _, _ in o.bodies.values()]
                kinds = {"late" if sum(flags[:at]) >= 2 else "sent" if b else "miss": at for at, b in enumerate(flags) if b or sum(flags[:at]) < 2}
                kind = min(kinds, key=lambda name: name in seen)
                y, show, _ = list(o.bodies.values())[kinds[kind]]
                ask = x[:16] + bytes([y.k]) + show
                k.call(ask) if kind == "sent" else t.refused("R1, R2", k.call, ask)
                seen.add(kind)

    def test_the_coordinator_tests_replies(t):
        unpack20(bytes(1600))
        for x in b"\xfd\xff\x0f" + bytes(1597), bytes(1595):
            t.refused("range", unpack20, x)
        w = world(1, 13, 2, 4, 3, pool=(15, 64, 0))
        c, honest = w.sets[15][0], w.net
        for at, bit, why in (0, 1, "differ"), (3, 1, "differ"), (1, 128, "unused"):
            def net(step, asks):
                r = honest(step, asks)
                if step == "flags":
                    r[at] = r[at][:64] + bytes([r[at][64] ^ bit]) + r[at][65:]
                return r
            c.net = net
            t.refused(why, w.reach, 15, "call", 1, 1)
        c.net = honest
        w.reach(15, "call", 1, 4)
        w.keying(0)
        t.refused("too long", w.relay.round, [w.replies[0] + b"\0"] + w.replies[1:])
        w.relay.round(w.replies)
