#!/usr/bin/env python3
"""Exhaustive search for ways in which an honest channel party can lose money (Appendix A).

Run: for d in 2 3 4; do python3 model_check.py $d; done   (15 minutes on 4 cores; d is DELTA)

Alice is honest and routes payments. The adversary is Bob, the network and the
miners. It chooses the updates, stalls at any message, publishes any transaction
it can sign, orders each block, and disables ECC leaves at any height. Its one
limit is that a valid transaction from Alice confirms within DELTA blocks unless
a conflicting one does, or one of the options below restarts the wait. Cryptography is ideal; fees and reorgs are not modeled.

Alice starts with 2 coins, and Bob with 0, 1 or 2. One HTLC of 1 coin can be added
in each direction and then settled or failed, so there are up to four updates.
Alice pays 1 coin downstream to learn the incoming HTLC's preimage, and gains
1 coin upstream if the outgoing one's arrives in time. A version is "safe" if
Alice always ends with at least 2 coins and Bob gets nothing from a revoked
commitment. "Theft" and "frozen" always mean that Alice ends with fewer than 2.
"""

import sys
from collections import deque, namedtuple
from multiprocessing import Pool
from leaves import LEAVES

DELTA = int(sys.argv[1]) if sys.argv[1:] else 2
ABSENT, PENDING, SETTLED, FAILED = range(4)
IN, OUT = 0, 1  # a channel state is the status of these two HTLCs
MINED = "replace", "evict"
LATE = "sends ECC spends during the notice"

# A version of the channel, and how ECC leaves are disabled:
#   ecc_only     paths that have only an ECC leaf
#   mirrored     every path has both kinds of leaf, and Alice prefers the ECC one
#   notice       blocks between the announcement and disabling
#   slack        blocks added to each timeout
#   trust_close  Alice discards the commitment once a cooperative close is signed
#   disabling    whether the adversary may disable ECC leaves
#   drop         one (output, leaf, condition) that is not enforced
#   gap          blocks from the incoming HTLC's expiry to the outgoing one's
#   short        one timeout that is a block shorter
#   relay        what nodes do with ECC spends during the notice. They mine them and let PQC versions
#                "replace" them, or mine them and "evict" them at the cutoff, or "drop" them, or
#                "hold" them unmined until the cutoff. Under "evict" and "hold", a commitment's
#                PQC version waits for the cutoff. Alice can give her other spends a new txid.
#   outbid       in the last block before the cutoff, Bob replaces Alice's pending spends by conflicting
#                ones that use an ECC leaf, if only to pay the fee. They die, and Alice starts again.
#                Under "hold" they keep the place until the cutoff.
#   flaw         a clause of the cover condition that the PQC leaves break, or "claim": Bob can complete
#                Alice's HTLC-timeout transaction through either of his claim leaves
#   careless     a rule that Alice breaks
#   leave        Alice closes when disabling is announced, through the ECC leaf while the notice allows
#   strict       whether it counts as a failure that Bob escapes a penalty, whatever the balances
Config = namedtuple(
    "Config",
    "ecc_only mirrored notice slack trust_close disabling drop gap short relay outbid flaw careless leave strict",
    defaults=((), False, 0, 0, False, True, None, 0, None, "replace", False, None, None, False, True),
)
# Before a commitment confirms. "new" is the update in progress, "mine" the state that Alice published.
Open = namedtuple("Open", "cur new sent_sig got_sig got_rev revoked coop closing sent mine")
# After it confirms. "sent" is Alice's pending spend: (leaf, uses ECC, blocks left).
Closed = namedtuple("Closed", "holder revoked outputs presigned", defaults=(True,))
Output = namedtuple("Output", "kind value htlc age sent")
# ecc is None, or the number of blocks, this one included, that still accept ECC leaves.
# bob is Bob's opening balance, and signed counts Alice's PQC spends (for one flaw only).
State = namedtuple("State", "t ecc chan coins forwarded knows upstream bob signed")


def balances(st, bob):
    return (
        2 + (st[IN] == SETTLED) - (st[OUT] in (PENDING, SETTLED)),
        bob + (st[OUT] == SETTLED) - (st[IN] in (PENDING, SETTLED)),
    )


def commitment(holder, st, revoked, bob, presigned=True):
    mine, theirs = balances(st, bob)[:: 1 if holder == "A" else -1]
    outs = [Output("balance", mine, -1, 0, ()), Output("peer balance", theirs, -1, 0, ())]
    outs += [
        Output("offered" if (h == OUT) == (holder == "A") else "received", 1, h, 0, ())
        for h in (IN, OUT)
        if st[h] == PENDING
    ]
    return Closed(holder, revoked, tuple(sorted(o for o in outs if o.value)), presigned)


class Model:
    def __init__(self, cfg):
        self.cfg = cfg
        # With slack 0 these are the tightest timeouts that are safe without disabling.
        slack = lambda name: cfg.slack - (cfg.short == name)
        self.delay = DELTA + 1 + slack("delay")
        self.last_preimage = 2
        first = self.last_preimage + 2 * DELTA + 1 + slack("expiry")
        self.expiry = first, first + cfg.gap  # of the incoming and the outgoing HTLC
        self.upstream_deadline = self.expiry[OUT] + 2 * DELTA + slack("upstream deadline")
        self.horizon = max(self.expiry) + self.delay + 5 * DELTA + 2

    def enforced(self, kind, leaf):
        return [c for c in LEAVES[kind][leaf] if (kind, leaf, c) != self.cfg.drop]

    def enabled(self, s, leaf):
        return s.ecc != 0 or leaf not in self.cfg.ecc_only + ("close",)

    def minable(self, s, sent):
        """Can Alice's pending spend go in the current block?"""
        return bool(sent) and (not sent[1] or s.ecc is None or (s.ecc > 0 and self.cfg.relay in MINED))

    def meets(self, who, conds, s, holder, revoked=False, out=None):
        """Can this party satisfy the conditions in the current block?"""
        forger = who == "B" and s.signed > 1
        for c in conds:
            if c == "holder":
                ok = who == holder or forger
            elif c == "peer":
                ok = who != holder or forger
            elif c == "revocation":
                ok = who == holder or revoked
            elif c == "preimage":
                ok = who == "B" or (out.htlc == IN and s.knows)
            elif c == "delay":
                ok = out.age >= self.delay
            elif c in ("expiry", "locktime"):
                ok = s.t >= self.expiry[out.htlc]
            elif c == "derived":  # limits where the holder can pay
                ok = who != holder or s.chan.presigned
            else:
                ok = True
            if not ok:
                return False
        return True

    def broadcast(self, s, leaf, sent):
        """Alice keeps a pending spend that will confirm, or else makes a new one."""
        cfg, same = self.cfg, sent and sent[0] == leaf
        if same and (
            not sent[1]
            or s.ecc is None
            or (s.ecc >= sent[2] - 1 and cfg.relay in MINED)
            or (s.ecc and cfg.relay == "evict" and leaf == "commit")
            or cfg.careless == "does not resend disabled spends"
        ):
            return leaf, sent[1], max(sent[2] - 1, 1)
        if not self.enabled(s, leaf):
            return ()
        late = s.ecc and (cfg.careless == LATE or (cfg.leave and s.ecc >= DELTA))
        ecc = leaf in cfg.ecc_only + ("close",) or (cfg.mirrored and (s.ecc is None or bool(late)))
        return leaf, ecc, DELTA + (s.ecc if same and cfg.relay == "hold" and leaf == "commit" else 0)

    def next_block(self, s, announce):
        """Alice reacts to the block that has just ended."""
        ecc = self.cfg.notice if announce else s.ecc and s.ecc - 1
        ended, c, s = s.t, s.chan, s._replace(t=s.t + 1, ecc=ecc)
        if isinstance(c, Open):
            live = lambda h: PENDING in (c.cur[h], (c.new or c.cur)[h])
            closing = (
                c.closing
                or (self.cfg.leave and s.ecc is not None)
                or ended > max(self.expiry)
                or (live(OUT) and ended >= self.expiry[OUT])
                or (live(IN) and s.knows and ended >= self.last_preimage)
            )
            leaf = "close" if c.coop and self.cfg.trust_close else "commit" if closing else None
            sent = self.broadcast(s, leaf, c.sent) if leaf else ()
            pairs = [(c.sent, sent)]
            if sent and sent[0] == "commit" and not c.mine:
                stale = self.cfg.careless == "publishes a revoked commitment"
                c = c._replace(mine=c.new if c.got_sig and not stale else c.cur)
            c = c._replace(closing=closing, sent=sent)
        else:
            outs = []
            for o in c.outputs:
                if o.kind == "balance":
                    o = o._replace(age=min(o.age + 1, self.delay))
                usable = [
                    l
                    for l, conds in LEAVES[o.kind].items()
                    if self.enabled(s, l) and self.meets("A", conds, s, c.holder, c.revoked, o)
                ]
                outs.append(o._replace(sent=self.broadcast(s, usable[0], o.sent) if usable else ()))
            pairs = [(o.sent, n.sent) for o, n in zip(c.outputs, outs)]
            c = c._replace(outputs=tuple(sorted(outs)))
        if self.cfg.flaw == "one key":
            s = s._replace(
                signed=min(2, s.signed + sum(bool(n) and not n[1] and n[:2] != o[:2] for o, n in pairs))
            )
        return s._replace(
            chan=c,
            forwarded=s.forwarded and s.t <= self.last_preimage,
            upstream=s.upstream and s.t <= self.upstream_deadline,
        )

    def updates(self, s):
        """Off-chain steps, as (label, next state)."""
        c = s.chan
        put = lambda s=s, **k: s._replace(chan=c._replace(**k))
        if c.new:
            if not c.sent_sig:
                yield "A signs", put(sent_sig=True)
            if not c.got_sig:
                yield "B signs and A revokes", put(got_sig=True)
            if c.sent_sig and not c.got_rev:
                yield "B revokes", put(got_rev=True, revoked=c.revoked | {c.cur})
            if c.got_sig and c.got_rev:
                done = s._replace(
                    forwarded=s.forwarded or (c.cur[IN], c.new[IN]) == (ABSENT, PENDING),
                    upstream=s.upstream and c.new[OUT] != FAILED,
                )
                yield "", put(done, cur=c.new, new=None, sent_sig=False, got_sig=False, got_rev=False)
            return
        i, o = c.cur
        if i == ABSENT and balances(c.cur, s.bob)[1]:
            early = self.cfg.careless == "forwards an HTLC before it is committed"
            yield "add incoming HTLC", put(s._replace(forwarded=early), new=(PENDING, o))
        if i == PENDING and s.knows:
            yield "settle incoming", put(new=(SETTLED, o))
        if i == PENDING and not s.knows:
            yield "fail incoming", put(s._replace(forwarded=False), new=(FAILED, o))
        if o == ABSENT and s.t < self.expiry[OUT]:
            yield "add outgoing HTLC", put(s._replace(upstream=True), new=(i, PENDING))
        if o == PENDING:
            yield "settle outgoing", put(
                s._replace(coins=s.coins + s.upstream, upstream=False), new=(i, SETTLED)
            )
            early = self.cfg.careless == "fails an HTLC upstream before it is removed"
            yield "fail outgoing", put(s._replace(upstream=s.upstream and not early), new=(i, FAILED))
        if PENDING not in c.cur:
            yield "both sign a cooperative close", put(coop=True)

    def funding_spends(self, s):
        c, gone = s.chan, Closed("A", False, ())
        if c.coop and self.enabled(s, "close"):
            yield "cooperative close confirms", s._replace(
                chan=gone, coins=s.coins + balances(c.cur, s.bob)[0]
            )
        if not self.enabled(s, "commit"):
            return
        if self.minable(s, c.sent) and c.sent[0] == "commit":
            flaw = not c.sent[1] and self.cfg.flaw
            old = c.mine != (c.new if c.got_sig else c.cur) or flaw == "leak"
            yield "A's commitment confirms", s._replace(
                chan=commitment("A", c.mine, old, s.bob, flaw != "txid")
            )
        for st in sorted(c.revoked | {c.cur} | ({c.new} if c.sent_sig else set())):
            old = st in c.revoked
            yield f"B's {'revoked ' * old}commitment confirms", s._replace(
                chan=commitment("B", st, old, s.bob)
            )
        conds = self.enforced("funding", "commit")
        if "update" not in conds or self.meets("B", conds, s, "A"):
            yield "B takes the funding output", s._replace(chan=gone)

    def output_spends(self, s):
        c = s.chan
        for i, o in enumerate(c.outputs):
            for leaf in LEAVES[o.kind]:
                conds = self.enforced(o.kind, leaf)
                spenders = "A" * (self.minable(s, o.sent) and o.sent[0] == leaf) + "B" * (
                    self.enabled(s, leaf) and self.meets("B", conds, s, c.holder, c.revoked, o)
                )
                for who in spenders:
                    n, outs = s, c.outputs[:i] + c.outputs[i + 1 :]
                    if "derived" in conds and who == c.holder:
                        outs += (Output("balance", o.value, -1, 0, ()),)
                    elif who == "A":
                        n = n._replace(coins=n.coins + o.value)
                    elif c.revoked and c.holder == "B" and self.cfg.strict:
                        n = n._replace(coins=-9)
                    if "preimage" in conds and o.htlc == OUT:
                        n = n._replace(coins=n.coins + n.upstream, upstream=False)
                    yield f"{who} spends {o.kind}/{leaf}", n._replace(
                        chan=c._replace(outputs=tuple(sorted(outs)))
                    )

    def displaced(self, s, announce):
        """Bob takes the place of what he can among Alice's pending spends, and their wait restarts."""
        cfg, c, mined = self.cfg, s.chan, self.cfg.relay in MINED
        last = not (cfg.notice and mined) if announce else s.ecc == 1 and mined
        last = last or (s.ecc and cfg.relay == "hold")
        if isinstance(c, Open):  # Bob always has a commitment of his own
            return s._replace(chan=c._replace(sent=())) if last and cfg.outbid else s
        outs = []
        for o in c.outputs:
            can = lambda l: self.meets("B", LEAVES[o.kind][l], s, c.holder, c.revoked, o)
            shared = cfg.flaw == "claim" and o.sent and o.sent[0] == "timeout"
            if last and (cfg.outbid and any(map(can, LEAVES[o.kind])) or shared and cfg.relay == "evict"):
                o = o._replace(sent=())
            elif shared and o.sent[1] and (s.ecc or announce) and cfg.relay == "replace":
                o = o._replace(sent=("timeout", False, DELTA + 1))
            outs.append(o)
        return s._replace(chan=c._replace(outputs=tuple(sorted(outs))))

    def moves(self, s):
        c = s.chan
        if s.forwarded and s.t <= self.last_preimage:
            yield "A pays for the preimage", s._replace(forwarded=False, knows=True, coins=s.coins - 1)
        if isinstance(c, Open):
            if not c.closing:
                yield "A decides to close", s._replace(chan=c._replace(closing=True))
            if not c.coop and (not c.closing or self.cfg.careless == "updates after publishing"):
                yield from self.updates(s)
            yield from self.funding_spends(s)
        else:
            yield from self.output_spends(s)
        pending = [c.sent] if isinstance(c, Open) else [o.sent for o in c.outputs]
        if s.t < self.horizon and not any(self.minable(s, p) and p[2] == 1 for p in pending):
            for announce in (False, True)[: 1 + (self.cfg.disabling and s.ecc is None)]:
                yield "DISABLING" * announce, self.next_block(s, announce)
                if (n := self.displaced(s, announce)) != s:
                    yield "B displaces A's spends" + "; DISABLING" * announce, self.next_block(n, announce)

    def verdict(self, s):
        if isinstance(s.chan, Closed) and s.coins + sum(o.value for o in s.chan.outputs) < 2:
            return "theft"
        if s.t == self.horizon and s.coins < 2:
            return "frozen"


def check(cfg):
    """Return (verdict, states explored, shortest trace). Theft takes priority over freezing."""
    m = Model(cfg)
    opened = Open((ABSENT, ABSENT), None, False, False, False, frozenset(), False, False, (), None)
    starts = [State(0, None, opened, 0, False, False, False, bob, 0) for bob in (0, 1, 2)]
    parent, queue, found = dict.fromkeys(starts), deque(starts), {}
    while queue and "theft" not in found:
        s = queue.popleft()
        found.setdefault(m.verdict(s), s)
        moves = list(m.moves(s))
        assert moves or s.t == m.horizon, "deadlock"
        for label, n in moves:
            if n not in parent:
                parent[n] = s, label
                queue.append(n)
    verdict = next((v for v in ("theft", "frozen") if v in found), "safe")
    s, trace = found.get(verdict, starts[0]), []
    while parent[s]:
        s, label = parent[s]
        if label:
            trace.append(f"[{s.t}] {label}")
    return verdict, len(parent), [f"B opens with {s.bob}"] * (verdict != "safe") + trace[::-1]


BOTH, MORE = "Both kinds of leaf, ", "Both kinds of leaf, timeouts longer by DELTA, "
both = lambda **k: Config(mirrored=True, **k)
more = lambda **k: Config(mirrored=True, slack=DELTA, **k)
CASES = [
    ("The channel of Appendix A, no notice", Config(), "safe"),
    ("The channel of Appendix A, DELTA blocks' notice", Config(notice=DELTA), "safe"),
    ("The same, no notice, outgoing HTLC expires 2 DELTA earlier", Config(gap=-2 * DELTA), "safe"),
    ("The same, no notice, outgoing HTLC expires 2 DELTA later", Config(gap=2 * DELTA), "safe"),
    (BOTH + "no notice", both(), "theft"),
    (BOTH + "DELTA blocks' notice", both(notice=DELTA), "safe"),
    (
        BOTH + "DELTA blocks' notice, in which nodes drop ECC spends",
        both(notice=DELTA, relay="drop"),
        "theft",
    ),
    (MORE + "no notice", more(), "safe"),
    (MORE + "no notice, outgoing HTLC expires 2 DELTA earlier", more(gap=-2 * DELTA), "safe"),
    (MORE + "no notice, outgoing HTLC expires 2 DELTA later", more(gap=2 * DELTA), "safe"),
    (MORE + "notice in which nodes drop ECC spends", more(notice=DELTA, relay="drop"), "safe"),
    (MORE + "ECC spends sent until the cutoff", more(notice=DELTA, relay="evict", careless=LATE), "safe"),
    (MORE + "notice in which nodes hold ECC spends", more(notice=DELTA, relay="hold"), "theft"),
    (MORE + "the PQC commitment has another txid", more(notice=DELTA, flaw="txid"), "theft"),
    (MORE + "its witness reveals the revocation secret", more(notice=DELTA, flaw="leak"), "theft"),
    (MORE + "all PQC witnesses use one one-time key", more(notice=DELTA, flaw="one key"), "theft"),
    ("Commitments signed for ECC only", Config(ecc_only=("commit",), notice=DELTA), "frozen"),
    ("Penalty in ECC leaves only", Config(ecc_only=("penalty",), notice=DELTA), "theft"),
    ("HTLC claim in ECC leaves only", Config(ecc_only=("claim", "success"), notice=DELTA), "theft"),
    ("Commitment discarded once an ECC close is signed", Config(trust_close=True), "frozen"),
]
# The three flawed channels and the three with a step in ECC leaves only, for a party who closes at the announcement.
CASES += [
    (name + ", but Alice closes at the announcement", c._replace(leave=True), verdict)
    for (name, c, _), verdict in zip(CASES[13:19], ("safe", "safe", "theft", "safe", "theft", "theft"))
]
CASES += [
    (name + f", outgoing HTLC expires 2 DELTA {when}", c._replace(gap=sign * 2 * DELTA), "safe")
    for name, c, _ in (CASES[1], CASES[5])
    for when, sign in (("earlier", -1), ("later", 1))
]
# Bob completes Alice's HTLC-timeout transaction himself.
CASES += [
    (
        BOTH + f"timeouts longer by DELTA - {j}, DELTA blocks' notice, nodes {relay}, claim leaves without a lock",
        both(notice=DELTA, slack=DELTA - j, relay=relay, flaw="claim"),
        verdict,
    )
    for relay in MINED
    for j, verdict in ((2, "theft"), (1, "safe"))
]
CASES += [
    (
        BOTH + f"timeouts longer by {j} (DELTA - 1), DELTA - 1 blocks' notice, nodes replace, "
        "claim leaves without a lock, ECC spends may outbid",
        both(notice=DELTA - 1, slack=j * (DELTA - 1), flaw="claim", outbid=True),
        verdict,
    )
    for j, verdict in ((1, "theft"), (2, "safe"))
]
CASES += [
    (
        "The channel of Appendix A, timeouts longer by DELTA, notice in which nodes hold ECC spends, which may outbid",
        Config(notice=DELTA, slack=DELTA, relay="hold", outbid=True),
        "theft",
    )
]
RULES = (
    "publishes a revoked commitment",
    "updates after publishing",
    "forwards an HTLC before it is committed",
    "fails an HTLC upstream before it is removed",
)

if __name__ == "__main__":
    print(f"=== DELTA = {DELTA}, ideal signatures ===")
    with Pool(4) as pool:
        runs = [
            c._replace(disabling=d, strict=not d or e == "safe") for _, c, e in CASES for d in (False, True)
        ]
        results = pool.map(check, runs, 1)
        for (name, _, expected), base, (verdict, n, trace) in zip(CASES, results[::2], results[1::2]):
            print(f"{name}\n  never disabled: {base[0]}; disabled at any height: {verdict} ({n:,} states)")
            if trace:
                print("  " + "; ".join(trace))
            assert (base[0], verdict) == ("safe", expected)

        print("\nBoth kinds of leaf: the least slack in the timeouts that is safe, by blocks of notice")
        grid = [(n, k) for n in range(DELTA + 1) for k in range(DELTA + 1)]
        for relay, measure in ("evict", max), ("replace", sum), ("drop", lambda g: g[1]):
            runs = [both(notice=n, slack=k, relay=relay) for n, k in grid]
            safe = [v == "safe" for v, _, _ in pool.map(check, runs, 1)]
            least = [min(k for (m, k), y in zip(grid, safe) if y and m == n) for n in range(DELTA + 1)]
            print(f"  {relay:9}" + ", ".join(f"{n}: {k}" for n, k in enumerate(least)))
            assert safe == [measure(g) >= DELTA - 1 for g in grid]

        print("\nECC spends may outbid PQC ones: timeouts longer by DELTA - 2 and by DELTA - 1, by blocks of notice")
        for name, version in ("PQC only", Config()), ("evict", both(relay="evict")), ("replace", both()):
            runs = [
                version._replace(notice=n, slack=k, outbid=True)
                for n in range(DELTA + 2)
                for k in (DELTA - 2, DELTA - 1)
            ]
            got = [v for v, _, _ in pool.map(check, runs, 1)]
            print(f"  {name:9}" + ", ".join(f"{n}: {got[2 * n]} {got[2 * n + 1]}" for n in range(DELTA + 2)))
            assert got == ["theft", "safe"] * (DELTA + 2)

        print(
            "\nTests of the checker: each change should lose money, and the first three kinds without disabling"
        )
        drops = [(k, l, c) for k in LEAVES for l in LEAVES[k] for c in LEAVES[k][l]]
        never = lambda **k: Config(disabling=False, **k)
        tests = [("{}/{} without '{}'".format(*d), never(drop=d)) for d in drops]
        tests += [
            (f"{x} one block shorter", never(short=x)) for x in ("delay", "expiry", "upstream deadline")
        ]
        tests += [(f"Alice {r}", never(careless=r)) for r in RULES]
        tests += [
            (f"Alice {r}", more(careless=r) if not n else both(notice=n, careless=r))
            for r, n in (
                ("does not resend disabled spends", 0),
                (LATE, DELTA),
            )
        ]
        for (name, _), (verdict, _, _) in zip(
            tests, pool.map(check, [c._replace(strict=False) for _, c in tests], 1)
        ):
            print(f"  {verdict:7}{name}")
            assert verdict == "theft"
        print(len(drops), "spending conditions tested\n")
