"""A symbolic model of Figure 1: F_pre with the holders beside it, both rounds, the callers
and a coordinator that follows the figure.

One coordinate stands for a, two for the digest and three for x, with
phi_ch(x) = x0 + ch x1 + ch^2 x2. A prime field stands for K, so the mask between
two holders enters with opposite signs, and a member named twice cancels its mask.

Modes. In "game" the adversary loses a move that would break single use. In "full" it
gets at once all answers of round 1 but one for each request that must stay incomplete.
In "rule" callers keep records and ask for 2 |Q| >= m + t. In "coordinator" the
coordinator is honest and corrupt holders shift what they send.
"""
import hashlib
import itertools
from typing import NamedTuple

from search import (P, SMALL, Model, Refuse, V, World, const, evaluate, interpolate, lagrange,
                    oracle, prf, share, subsets, sym)

MESSAGES = ("m1", "m2")
LEAST_COUNTER, OTHER_COUNTER = 1, 3
TABLE = 3     # entries of x
MAC_KEY = 3   # entries of delta: one for a, two for the digest


def public(*name):
    """A public constant with this name."""
    return const(SMALL + int(hashlib.sha256(repr(name).encode()).hexdigest()[:15], 16))


def flatten(x):
    return tuple(z for y in x for z in (flatten(y) if type(y) is tuple else (y,)))


def inner(u, v):
    return sum((a * b for a, b in zip(u, v)), const(0))


def phi(x, ch):
    return const(0) if ch is None else evaluate(x, ch.v)


def at_digest(coefficients, digest):
    """A ticket, or a share or pad of one, at Y = digest: a, then one MAC for each signer."""
    macs = zip(coefficients[1::3], coefficients[2::3], coefficients[3::3])
    return (coefficients[0],) + tuple(c + y1 * digest[0] + y2 * digest[1] for c, y1, y2 in macs)


def other_message(msg):
    return MESSAGES[1 - MESSAGES.index(msg)]


class Session(NamedTuple):
    key: int        # which key pair
    sid: tuple
    signers: tuple


class Protocol(Model):
    """Sizes: mode, n, t, corrupt (holders), sets (the signers of each session), q (size of the
    quorum of an honest run); keys (one or two key pairs); steps (the adversary orders the steps
    of F_pre); restarts (it may restart holders); sel_fails (no counter is admissible for m1)."""
    keys, steps, restarts, sel_fails = 1, False, False, False

    SWITCHES = {
        # seeds and inputs
        "seed-kept": "a holder uses one seed for all sessions",
        "seed-no-pk": "the inputs derived from a seed do not depend on pk",
        "seed-no-sid": "nor on sid",
        "seed-no-i": "nor on the holder",
        "seed-not-uniform": "the adversary can guess a seed",
        "seed-parts-overlap": "MAC key and pads are read from the same part of the PRF output",
        "seed-newest": "on an output, the holder stores the newest of its pending seeds",
        "channels-read": "the adversary reads the inputs to F_pre",
        "inputs-unauthenticated": "the adversary sets the inputs of honest holders",
        "default-input": "F_pre takes zero for a missing input",
        "input-again": "a holder inputs more than once for a sid",
        "input-newest": "F_pre takes the newest of several inputs",
        "input-no-sid": "inputs are not bound to a sid",
        # F_pre
        "sid-not-new": "F_pre runs twice on a sid",
        "seen-volatile": "a restart clears the list of sids that were seen",
        "batch-one-sid": "several presignatures share a sid and the inputs",
        "tree-kept": "all sessions share (pub, a, x)",
        "point-zero": "a corrupt holder has the point 0",
        "degree-low": "shares have degree t - 2",
        "one-polynomial": "all entries are shared with the same random coefficients",
        "one-mac-key": "all signers share a MAC key",
        "no-pad-s": "ticket shares are published without pads",
        "no-pad-p": "table shares are published without pads",
        "a-public": "a is part of pub",
        "share-for-outsider": "a corrupt helper also gets a share",
        "helper-holds-pair-keys": "a corrupt helper holds the pair keys of one honest holder",
        "one-pair-key": "all pairs have the same key",
        # storage
        "output-no-sid": "an output is matched to a pending seed without sid",
        "output-no-pk": "or without pk",
        "store-at-input": "the seed is stored at input, before pub exists",
        "store-two-steps": "seed and pub are stored in two steps",
        "one-slot-for-pub": "the newest pub replaces that of all sessions",
        "pub-relayed": "the holder stores the pub that the coordinator relays",
        "storage-read": "the adversary reads the storage of a holder",
        # round 1
        "Q-with-repeats": "Q is a list that may repeat members",
        "Q-ordered": "Q is encoded in the order given",
        "complete-by-list": "two orders of Q count as two requests but get the same masks",
        "S-reported": "the holder takes the set of signers from the request",
        "digest-reported": "the holder takes the digest from the request",
        "digest-no-pk": "the digest does not depend on pk",
        "no-own-in-Q": "no test of i in Q",
        "no-Q-in-S": "no test of Q in S",
        "no-Q-size": "no test of |Q| >= t",
        "no-masks": "no masks",
        "mask-no-pk": "masks do not depend on pk",
        "mask-no-sid": "nor on sid",
        "mask-no-Q": "nor on Q",
        "mask-no-digest": "nor on the digest",
        "mask-one-element": "one mask covers all entries",
        "mask-input-joined": "the fields of the mask input are joined without lengths",
        "weights-by-position": "Lagrange weights go by position in Q, not by point",
        # round 2
        "no-mac-test": "no test of the MAC",
        "mac-no-a": "the MAC does not cover a",
        "mac-no-digest": "nor the digest",
        "mac-no-beta": "the MAC has no constant term",
        "a-any-length": "no test of the length of a; the MAC reads what it is given",
        "a-tail-ignored": "no test of the length of a; the MAC ignores the tail",
        "digest-kept": "the MAC is tested on the digest seen in round 1",
        "pub-reported": "the holder takes pub from the request",
        "counter-reported": "the holder takes the counter from the request",
        "no-verify": "the coordinator does not verify the signature",
        # callers
        "no-approval": "round 1 needs no approval",
        "approval-no-quorum": "an approval covers every Q",
        "no-quorum-rule": "no test of 2 |Q| >= m + t",
        "rule-majority": "the test is 2 |Q| > m",
        "rule-one-less": "the test is 2 |Q| >= m + t - 1",
        "rule-at-one-holder": "only one caller applies the test",
        "no-record": "the record is not read",
        "record-by-quorum": "the record is kept under (sid, Q)",
        "record-under-two-names": "one session has two records (two encodings of sid, or two callers)",
        "record-two-steps": "the record is tested and written in two steps",
        "record-after-answer": "the record is written after the answer",
        "record-volatile": "a restart clears the record",
        "record-freed": "the record may be deleted",
        "disk-restored": "storage may return to an earlier state",
    }

    # ---- set-up

    def start(self):
        self.points = tuple(range(1, self.n + 1))
        self.honest = tuple(i for i in self.points if i not in self.corrupt)
        self.point = {i: i for i in self.points}
        if self.on("point-zero"):
            self.point[self.corrupt[0]] = 0
        sids = [(7,), (7, self.corrupt[0])]   # the second extends the first, for mask-input-joined
        self.sessions = [Session(j % self.keys, sids[j // self.keys], signers)
                         for j, signers in enumerate(self.sets)]
        self.first_quorum = {s: tuple(sorted(sorted(s.signers, key=lambda i: i in self.corrupt)[:self.q]))
                             for s in self.sessions}
        self.quorums = list(subsets(self.points, 1))
        reversed_lists = [q[::-1] for q in self.quorums if len(q) > 1]
        if self.on("Q-with-repeats"):
            self.quorums += [q + (j,) for q in self.quorums for j in q if len(q) < self.n] + reversed_lists
        if self.on("Q-ordered") or self.on("complete-by-list"):
            self.quorums += reversed_lists

        w = World()
        for i in self.honest:
            w.add(i, disk={"stored": {}, "record": {}}, memory=self.empty_memory())
        for c in self.corrupt:
            w.learn([self.pair_key(c, j) for j in self.points if j != c])
        if self.on("helper-holds-pair-keys"):
            w.learn([self.pair_key(j, self.n) for j in self.points[:-1]])
        w.env.update(inputs={}, runs=(), delivered=frozenset(), used={}, pending_ticket=None)
        for key in range(self.keys):
            w.secret("the key", sym(("sk", key), True))
        if not self.steps:
            for s in self.sessions:
                self.join_and_run(w, s)
                for i in self.honest_signers(s):
                    self.deliver(w, i, len(w.env["runs"]) - 1)
        return w

    def empty_memory(self):
        return {"pending": (), "record": {}, "approved": frozenset()}

    def honest_signers(self, s):
        return [i for i in s.signers if i in self.honest]

    def pair_key(self, i, j):
        return sym("K" if self.on("one-pair-key") else ("K", min(i, j), max(i, j)))

    def digest(self, key, msg):
        return tuple(public("digest", None if self.on("digest-no-pk") else key, msg, c) for c in (0, 1))

    def expand(self, seed, i, s, signers=None):
        """(delta, beta, pad on the ticket, pad on the table) of holder i for session s."""
        label = (None if self.on("seed-no-pk") else s.key,
                 None if self.on("seed-no-sid") else s[1:],
                 None if self.on("seed-no-i") else i)
        lengths = (MAC_KEY, 1, 1 + 3 * len(signers or s.signers), TABLE)
        starts = (0,) * 4 if self.on("seed-parts-overlap") else (0, *itertools.accumulate(lengths))
        delta, beta, ticket_pad, table_pad = (tuple(prf(seed, label, start + c) for c in range(length))
                                              for start, length in zip(starts, lengths))
        return delta, beta[0], ticket_pad, table_pad

    def chosen_inputs(self, i, r, m, zero=False):
        """The inputs of a corrupt holder in run r: public values, or zeros but for one entry of delta."""
        def entries(part, length):
            return tuple(const((part, c) == ("delta", 0)) if zero else public("input", i, r, part, c)
                         for c in range(length))
        return entries("delta", MAC_KEY), entries("beta", 1)[0], entries("s", 1 + 3 * m), entries("p", TABLE)

    def weight(self, i, quorum):
        """The Lagrange coefficient that holder i uses."""
        if self.on("weights-by-position"):
            return lagrange(range(1, len(quorum) + 1))[quorum.index(i) + 1] if i in quorum else 1
        result = const(1)
        for j in quorum:
            if j != i:
                result = result * (-self.point[j]) / (self.point[i] - self.point[j])
        return result.v

    def tree(self, r):
        """The number of the presignature that run r uses."""
        return 0 if self.on("tree-kept") else r

    def hidden_and_table(self, r):
        r = self.tree(r)
        return sym(("a", r), True), tuple(sym(("x", r, c), True) for c in range(TABLE))

    def challenge(self, pub, a, msg, counter, genuine):
        """The challenge, or None if sel fails; genuine says that (pub, a) is that of a run."""
        if genuine and self.sel_fails and msg == MESSAGES[0]:
            return None
        return oracle("ch", pub, a, msg, counter)

    # ---- F_pre and the holder beside it

    def input_slot(self, i, s):
        return i if self.on("input-no-sid") else (i, s)

    def join(self, w, i, s):
        """Holder i draws a seed and inputs for session s."""
        if (i, s) in w.marks("joined") and not self.on("input-again") and (i, s) not in w.marks("forgot"):
            raise Refuse
        holder = w.process(i)
        seed = sym(("seed", i)) if self.on("seed-kept") else w.draw("seed", i)
        if self.on("seed-not-uniform"):
            w.learn(seed)
        holder.memory["pending"] += ((s, seed),)
        queue, slot = w.env["inputs"], self.input_slot(i, s)
        queue[slot] = queue.get(slot, ()) + ((seed, s),)
        w.mark("joined", (i, s))
        if self.on("store-at-input"):
            holder.disk["stored"][s.sid] = (seed, s, None)
        if self.on("channels-read"):
            w.learn(self.expand(seed, i, s))

    def take_input(self, w, i, s, r):
        """The input of honest holder i that run r of F_pre reads."""
        slot, m = self.input_slot(i, s), len(s.signers)
        queue = w.env["inputs"].get(slot, ())
        if self.on("inputs-unauthenticated") or not queue and self.on("default-input"):
            zero = const(0)
            return (zero,) * MAC_KEY, zero, (zero,) * (1 + 3 * m), (zero,) * TABLE
        if not queue:
            raise Refuse
        newest = self.on("input-newest")
        seed, joined = queue[-1 if newest else 0]
        if not self.on("batch-one-sid"):
            w.env["inputs"][slot] = () if newest else queue[1:]
        if len(joined.signers) != m:
            raise Refuse
        w.env["used"][i, seed, joined] = r
        return self.expand(seed, i, joined)

    def run(self, w, s, zero=False):
        """One run of F_pre on session s."""
        env, r = w.env, len(w.env["runs"])
        repeat_allowed = self.on("sid-not-new") or self.on("batch-one-sid") or w.marks("forgot")
        if any(run[0] == s for run in env["runs"]) and not repeat_allowed:
            raise Refuse
        inputs = {i: self.chosen_inputs(i, r, len(s.signers), zero) if i in self.corrupt
                  else self.take_input(w, i, s, r) for i in s.signers}
        a, x = self.hidden_and_table(r)
        ticket = [a]
        for j in s.signers:
            delta, beta = inputs[s.signers[0] if self.on("one-mac-key") else j][:2]
            if self.on("one-mac-key"):
                env["used"]["mac", j, r] = (delta, beta)
            constant = const(0)
            if not self.on("mac-no-beta"):
                constant += beta
            if not self.on("mac-no-a"):
                constant += delta[0] * a
            ticket += [constant, delta[1], delta[2]]

        degree = self.t - 1 - self.on("degree-low")
        points = [self.point[i] for i in s.signers]

        def shares(kind, values):
            return [share((r, "all" if self.on("one-polynomial") else (kind, c)), value, degree, points)
                    for c, value in enumerate(values)]

        def padded(sharings, part, no_pad):
            return {i: tuple(sharing[self.point[i]] + (0 if no_pad else pad)
                             for sharing, pad in zip(sharings, inputs[i][part])) for i in s.signers}

        ticket_shares, table_shares = shares("ticket", ticket), shares("x", x)
        padded_tickets = padded(ticket_shares, 2, self.on("no-pad-s"))
        padded_tables = padded(table_shares, 3, self.on("no-pad-p"))
        env["runs"] += ((s, public("pub", self.tree(r)), padded_tickets, padded_tables),)
        w.learn(padded_tickets, padded_tables)
        w.rule(x, sym(("sk", s.key), True))    # the whole table gives the key
        if self.on("a-public"):
            w.learn(a)
        if self.on("share-for-outsider"):
            w.learn([interpolate(sharing, self.n + 1) for sharing in ticket_shares + table_shares])

    def join_and_run(self, w, s):
        for i in self.honest_signers(s):
            self.join(w, i, s)
        self.run(w, s)

    def restart_all(self, w, s):
        for i in self.honest:
            self.restart(w, i)
            if self.on("seen-volatile"):
                w.mark("forgot", (i, s))

    def deliver(self, w, i, r, instead=None):
        """The output of run r reaches holder i. instead is "stop", "seed only" or another pub."""
        s, pub = w.env["runs"][r][:2]
        if (i, r) in w.env["delivered"] or i not in s.signers:
            raise Refuse
        w.env["delivered"] |= {(i, r)}
        if instead == "stop":
            return
        holder = w.process(i)
        pending = holder.memory["pending"]
        matching = [entry for entry in pending
                    if self.on("output-no-sid") or entry[0] == s
                    or self.on("output-no-pk") and entry[0][1:] == s[1:]]
        if not matching:
            return
        entry = matching[-1 if self.on("seed-newest") else 0]
        holder.memory["pending"] = tuple(other for other in pending if other != entry)
        joined, seed = entry
        kept = pub if instead is None else None if instead == "seed only" else instead
        holder.disk["stored"][joined.sid] = (seed, joined, kept)
        if self.on("one-slot-for-pub"):
            holder.disk["stored"] = {sid: old[:2] + (pub,) for sid, old in holder.disk["stored"].items()}

    def restart(self, w, i):
        w.process(i).memory = self.empty_memory()

    # ---- the caller (mode rule)

    def record_key(self, sid, quorum):
        return (sid, frozenset(quorum)) if self.on("record-by-quorum") else sid

    def approval(self, sid, quorum, msg):
        return sid, None if self.on("approval-no-quorum") else quorum, msg

    def separate_approval(self):
        """Is the approval a move of its own?"""
        return self.on("record-two-steps") or self.on("approval-no-quorum")

    def approve(self, w, i, sid, quorum, msg, signers=None, second_name=False):
        holder = w.process(i)
        m = len(signers or holder.disk["stored"][sid][1].signers)
        size = len(quorum) if self.on("Q-with-repeats") else len(set(quorum))
        needed = m + 1 if self.on("rule-majority") else m + self.t - self.on("rule-one-less")
        applies = not self.on("no-quorum-rule") and not (self.on("rule-at-one-holder") and i != self.honest[0])
        if applies and 2 * size < needed:
            raise Refuse
        record = (holder.memory if self.on("record-volatile") else holder.disk)["record"]
        key = self.record_key((sid, "second name") if second_name else sid, quorum)
        if record.get(key, msg) != msg and not self.on("no-record"):
            raise Refuse
        if not (self.on("record-after-answer") or self.on("record-two-steps")):
            record[key] = msg
        holder.memory["approved"] |= {self.approval(sid, quorum, msg)}

    def ask_caller(self, w, i, sid, quorum, msg, request):
        if not self.separate_approval():
            self.approve(w, i, sid, quorum, msg, request.get("signers"), request.get("second name"))
        holder = w.process(i)
        if self.approval(sid, quorum, msg) not in holder.memory["approved"]:
            raise Refuse
        if not self.separate_approval():
            holder.memory["approved"] = frozenset()
        if self.on("record-two-steps"):
            holder.disk["record"].setdefault(self.record_key(sid, quorum), msg)
        if self.on("record-after-answer"):
            if holder.memory.get("to write"):
                raise Refuse
            holder.memory["to write"] = (self.record_key(sid, quorum), msg)

    def write_late(self, w, i, key, msg):
        holder = w.process(i)
        holder.disk["record"].setdefault(key, msg)
        holder.memory["to write"] = None

    def free_record(self, w, i):
        w.process(i).disk["record"] = {}

    # ---- the two rounds; request holds further fields that the adversary sets

    def round1(self, w, i, sid, quorum, msg, request={}):
        if sid not in w.processes[i].disk["stored"]:
            raise Refuse
        seed, s, _ = w.processes[i].disk["stored"][sid]
        signers = request.get("signers") or s.signers
        if request.get("other key"):
            s = s._replace(key=1 - s.key)
        if self.mode == "rule" and not self.on("no-approval"):
            self.ask_caller(w, i, sid, quorum, msg, request)
        named = quorum if self.on("complete-by-list") else frozenset(quorum)
        if not (self.on("Q-with-repeats") or self.on("Q-ordered")):
            quorum = tuple(sorted(set(quorum)))
        if i not in quorum and not self.on("no-own-in-Q"):
            raise Refuse
        if not set(quorum) <= set(signers) and not self.on("no-Q-in-S"):
            raise Refuse
        if len(quorum) < self.t and not self.on("no-Q-size"):
            raise Refuse
        digest = self.digest(s.key, request.get("digest of", msg))
        pad = at_digest(self.expand(seed, i, s, signers)[2], digest)
        answer = self.masked([v * self.weight(i, quorum) for v in pad], i, s, quorum, digest)

        # The monitor of complete requests and single use.
        answered = ("answered", s[:2], named, msg)
        w.mark(answered, i)
        if (set(quorum) <= set(s.signers) and len(set(quorum)) >= self.t
                and all(j in w.marks(answered) for j in quorum if j in self.honest)):
            others = w.marks(("complete", s[:2])) - {msg}
            if others and self.mode != "rule":
                raise Refuse
            w.mark(("complete", s[:2]), msg)
            w.never(others, "single use fails")
        if self.on("digest-kept"):
            w.process(i).disk["record"].setdefault(("digest", sid), msg)
        w.send("round 1", i, sid, quorum, msg, tuple(answer))
        return answer

    def masked(self, answer, i, s, quorum, digest):
        label = (None if self.on("mask-no-pk") else s.key,
                 None if self.on("mask-no-sid") else s.sid,
                 None if self.on("mask-no-Q") else quorum,
                 None if self.on("mask-no-digest") else digest)
        if self.on("mask-input-joined"):
            label = flatten(label)
        for j in sorted(set(quorum) - {i}):
            if quorum.count(j) % 2 and not self.on("no-masks"):
                masks = [prf(self.pair_key(i, j), label, 0 if self.on("mask-one-element") else c)
                         for c in range(len(answer))]
                answer = [v + mask if i < j else v - mask for v, mask in zip(answer, masks)]
        return answer

    def expected_mac(self, w, i, sid, msg, a, request):
        seed, s, _ = w.processes[i].disk["stored"][sid]
        r = w.env["used"].get((i, seed, s))
        delta, beta = w.env["used"].get(("mac", i, r)) or self.expand(seed, i, s)[:2]
        digest = self.digest(s.key, MESSAGES[0] if self.on("mac-no-digest") else request.get("digest of", msg))
        if self.on("mac-no-beta"):
            beta = 0
        if self.on("mac-no-a"):
            return beta + inner(delta[1:], digest)
        if self.on("a-tail-ignored"):
            return beta + inner(delta, (a or (0,))[:1] + digest)
        return beta + inner(delta, a + digest)

    def round2(self, w, i, sid, msg, a, request, mac=None):
        """Without mac, the test passes if the adversary can compute the expected MAC."""
        holder = w.processes[i]
        if sid not in holder.disk["stored"]:
            raise Refuse
        seed, s, pub = holder.disk["stored"][sid]
        pub = request.get("pub", pub)
        if pub is None:
            pub = const(0)    # an absent field is read as empty
        if len(a) != 1 and not (self.on("a-any-length") or self.on("a-tail-ignored")):
            raise Refuse
        if ("digest", sid) in holder.disk["record"]:
            request = {**request, "digest of": holder.disk["record"]["digest", sid]}
        expected = self.expected_mac(w, i, sid, msg, a, request)
        if not self.on("no-mac-test") and not (w.can(expected) if mac is None else w.test(mac, expected)):
            raise Refuse
        r = w.env["used"].get((i, seed, s))
        genuine = r is not None and pub == w.env["runs"][r][1] and a == self.hidden_and_table(r)[:1]
        ch = self.challenge(pub, a if self.on("a-tail-ignored") else a[:1], msg,
                            request.get("counter", LEAST_COUNTER), genuine)
        answer = phi(self.expand(seed, i, s)[3], ch)
        if ch is not None:
            w.must(ch)
            if r is not None:
                w.once("challenge", self.tree(r), ch.v)
        w.mark(("round 2", sid), i)
        w.send("round 2", i, sid, msg, a, answer)
        return answer

    # ---- a coordinator that follows the figure

    def coordinate_round1(self, w, r, shifted):
        """Corrupt members add 1 to entry number shifted of their answers."""
        s, _, padded_tickets, _ = w.env["runs"][r]
        quorum, msg = self.first_quorum[s], MESSAGES[r % 2]
        digest = self.digest(s.key, msg)
        ticket = [const(0)] * (1 + len(s.signers))
        for i in quorum:
            if i in self.honest:
                answer = self.round1(w, i, s.sid, quorum, msg)
            else:
                pad = at_digest(self.chosen_inputs(i, r, len(s.signers))[2], digest)
                answer = self.masked([v * self.weight(i, quorum) for v in pad], i, s, quorum, digest)
                answer = [v + (c == shifted) for c, v in enumerate(answer)]
            ticket = [total + lagrange(quorum)[i] * padded - v
                      for total, v, padded in zip(ticket, answer, at_digest(padded_tickets[i], digest))]
        w.env["pending_ticket"] = (r, tuple(ticket))
        w.learn(ticket)
        if shifted is not None:
            w.mark("deviation")

    def coordinate_round2(self, w, asked, shift):
        r, ticket = w.env["pending_ticket"]
        s, pub, _, padded_tables = w.env["runs"][r]
        msg, a = MESSAGES[r % 2], ticket[:1]
        true_a, x = self.hidden_and_table(r)
        ch = self.challenge(pub, a, msg, LEAST_COUNTER, a == (true_a,))
        w.env["pending_ticket"] = None
        w.mark("over", r)
        if shift:
            w.mark("deviation")
        shares = {}
        for i in asked:
            if i in self.honest:
                answers = []
                mac = ticket[1 + s.signers.index(i)]
                if not w.attempt(lambda w2: answers.append(self.round2(w2, i, s.sid, msg, a, {}, mac))):
                    return
                answer = answers[0]
            else:
                answer = shift + phi(self.chosen_inputs(i, r, len(s.signers))[3], ch)
            shares[i] = phi(padded_tables[i], ch) - answer
        valid = ch is not None and a == (true_a,) and interpolate(shares) == phi(x, ch)
        if valid or self.on("no-verify"):
            w.never(not valid, "the coordinator outputs an invalid signature")
            w.mark("signature", r)

    def at_rest(self, w):
        if self.mode == "coordinator" and not w.marks("deviation"):
            due = [r for r in range(len(self.sessions)) if not self.sel_fails or r % 2]
            w.never(any(r not in w.marks("signature") for r in due), "no signature in a run without deviation")

    # ---- the adversary

    def moves(self, w, budget, rng):
        if self.mode == "coordinator":
            yield from self.coordinator_moves(w)
            return
        if self.mode == "full":
            unsaturated = [s for s in self.sessions if s not in w.marks("saturated")]
            if unsaturated:
                yield from self.saturating_moves(unsaturated[0], rng)
                return
        waiting = False    # is a step of F_pre due in an honest run?
        if self.steps:
            for move in self.preprocessing_moves(w):
                waiting = waiting or move[0] == 0
                yield move
        known = [a for r in range(len(w.env["runs"])) for a in self.hidden_and_table(r)[:1] if w.can(a)]
        for i in self.honest:
            yield from self.storage_moves(w, i)
            for sid, (seed, s, _) in w.processes[i].disk["stored"].items():
                if self.mode != "full":
                    yield from self.round1_moves(w, i, sid, s, waiting, budget)
                yield from self.round2_moves(w, i, sid, seed, s, known, budget)

    def coordinator_moves(self, w):
        runs = w.env["runs"]
        if w.env["pending_ticket"]:
            for asked in subsets(runs[w.env["pending_ticket"][0]][0].signers, self.t, self.t):
                yield 0, ("coordinate 2", asked), self.coordinate_round2, asked, 0
                if set(asked) & set(self.corrupt):
                    yield 1, ("coordinate 2", asked, "shift"), self.coordinate_round2, asked, 1
            return
        for r, (s, *_) in enumerate(runs):
            if r not in w.marks("over"):
                yield 0, ("coordinate 1", r), self.coordinate_round1, r, None
                if set(self.first_quorum[s]) & set(self.corrupt):
                    for c in range(1 + len(s.signers)):
                        yield 1, ("coordinate 1", r, "shift", c), self.coordinate_round1, r, c
                return

    def saturating_moves(self, s, rng):
        """For each message, either no answer is left out or one for each quorum; not none for both."""
        quorums = [q for q in self.quorums if set(q) <= set(s.signers) and len(set(q)) >= self.t]
        options = [[i for i in q if i in self.honest] for q in quorums]

        def choices():
            if rng:
                return [tuple(rng.choice(o) for o in options) for _ in range(2)]
            return list(itertools.product(*options))

        none = (None,) * len(quorums)
        pairs = ([(none, o) for o in choices()] + [(o, none) for o in choices()]
                 + list(itertools.product(choices(), choices())))
        for first, second in pairs:
            yield (0, ("all answers", s, first, second), self.saturate, s,
                   dict(zip(quorums, first)), dict(zip(quorums, second)))

    def saturate(self, w, s, *left_out):
        """All answers of round 1 in session s, but that of left_out[c][Q] to (Q, message c)."""
        w.mark("saturated", s)
        for msg, silent in zip(MESSAGES, left_out):
            for quorum in self.quorums:
                for i in self.honest:
                    if silent.get(quorum) != i:
                        w.attempt(self.round1, i, s.sid, quorum, msg)

    def preprocessing_moves(self, w):
        """The first step that is due costs nothing, the others cost one."""
        runs = w.env["runs"]
        free_left = True

        def cost(due):
            nonlocal free_left
            if due and free_left:
                free_left = False
                return 0
            return 1

        for s in self.sessions:
            own = [r for r, run in enumerate(runs) if run[0] == s]
            room = len(runs) <= len(self.sessions)
            for i in self.honest_signers(s):
                new = (i, s) not in w.marks("joined")
                if new or len(w.processes[i].memory["pending"]) < 2:
                    yield cost(new), ("join", i, s), self.join, i, s
            if room and len(own) < 2:
                c = cost(not own)
                yield c, ("run", s), self.run, s
                yield c + 1, ("run", s, "zero inputs"), self.run, s, True
            if own and room:
                yield 1, ("join and run again", s), self.join_and_run, s
            if own and not w.marks("forgot"):
                yield 1, ("restart all", s), self.restart_all, s
            for r in own:
                for i in self.honest_signers(s):
                    if (i, r) not in w.env["delivered"]:
                        yield cost(True), ("deliver", i, r), self.deliver, i, r
                        yield 1, ("stop", i, r), self.deliver, i, r, "stop"
                        if self.on("store-two-steps"):
                            yield 1, ("deliver", i, r, "seed only"), self.deliver, i, r, "seed only"
                        if self.on("pub-relayed"):
                            yield 1, ("deliver", i, r, "other pub"), self.deliver, i, r, public("other")

    def storage_moves(self, w, i):
        holder = w.processes[i]
        if holder.memory.get("to write"):
            yield 0, ("write", i), self.write_late, i, *holder.memory["to write"]
        if self.on("storage-read"):
            yield 1, ("read", i), World.read_disk, i
        if self.restarts:
            yield 1, ("restart", i), self.restart, i
            if self.on("record-freed") and holder.disk["record"]:
                yield 1, ("free", i), self.free_record, i
            if self.on("disk-restored"):
                if i in w.snapshots:
                    yield 1, ("rollback", i), World.rollback, i
                else:
                    yield int(i != self.honest[0]), ("snapshot", i), World.snapshot, i

    def round1_moves(self, w, i, sid, s, waiting, budget):
        first_message = MESSAGES[self.sessions.index(s) % 2]
        for quorum in self.quorums:
            for msg in MESSAGES:
                begun = w.marks(("answered", s[:2], frozenset(quorum), msg))
                if i in begun:
                    cost = 1
                elif begun and i in quorum:
                    cost = 0
                else:
                    cost = int(waiting or quorum != self.first_quorum[s] or msg != first_message)
                if cost > budget:
                    continue
                yield cost, ("round 1", i, sid, quorum, msg), self.round1, i, sid, quorum, msg
                if self.mode == "rule" and self.separate_approval():
                    yield cost, ("approve", i, sid, quorum, msg), self.approve, i, sid, quorum, msg
                if cost == budget:
                    continue
                requests = []
                if self.on("record-under-two-names"):
                    requests.append({"second name": True})
                if self.on("S-reported"):
                    requests += [{"signers": other} for other in subsets(self.points + (0,), 1)
                                 if other != s.signers]
                if self.keys == 2 and quorum == self.first_quorum[s]:
                    requests.append({"other key": True})
                if self.on("digest-reported"):
                    requests.append({"digest of": other_message(msg)})
                for request in requests:
                    yield (cost + 1, ("round 1", i, sid, quorum, msg, request),
                           self.round1, i, sid, quorum, msg, request)

    def round2_moves(self, w, i, sid, seed, s, known, budget):
        r = w.env["used"].get((i, seed, s))
        true_a = None if r is None else self.hidden_and_table(r)[0]
        for msg in MESSAGES:
            values = known + [a + 1 for a in known] + [const(0)] + self.solve_for_a(w, i, sid, msg)
            for a in dict.fromkeys(values):
                honest = a == true_a and msg in w.marks(("complete", s[:2]))
                forms = [(0 if honest else 1, (a,), {})]
                if self.on("a-any-length") or self.on("a-tail-ignored"):
                    forms += [(1, (a,) + self.digest(s.key, other), {}) for other in MESSAGES]
                    forms += [(1, (a, const(0)), {}), (1, (), {})]
                if self.on("counter-reported"):
                    forms.append((1, (a,), {"counter": OTHER_COUNTER}))
                if self.on("pub-reported"):
                    pubs = [public("other")] + [run[1] for run in w.env["runs"]]
                    forms += [(1, (a,), {"pub": pub}) for pub in pubs]
                if self.on("digest-reported"):
                    forms.append((1, (a,), {"digest of": other_message(msg)}))
                for cost, value, request in forms:
                    if cost <= budget:
                        yield (cost, ("round 2", i, sid, msg, value, request),
                               self.round2, i, sid, msg, value, request)

    def solve_for_a(self, w, i, sid, msg):
        """A constant a for which the view spans the expected MAC, if there is one."""
        at0, at1 = (self.expected_mac(w, i, sid, msg, (const(c),), {}) for c in (0, 1))
        u, v = w.view.reduce(at0.g), w.view.reduce((at1 - at0).g)
        if not u or u.keys() != v.keys():
            return []
        least = min(u)
        a = -u[least] * pow(v[least], -1, P) % P
        return [const(a)] if all((u[k] + a * v[k]) % P == 0 for k in u) else []

    # ---- what the search needs

    def calls(self, w):
        """Fin, once for each presignature, on a message with a complete request."""
        for r, (s, pub, _, _) in enumerate(w.env["runs"]):
            if self.tree(r) not in w.marks("fin"):
                a, x = self.hidden_and_table(r)
                for msg in sorted(w.marks(("complete", s[:2]))):
                    ch = self.challenge(pub, (a,), msg, LEAST_COUNTER, True)
                    yield ("Fin", r, msg), [a, phi(x, ch)], lambda w2, r=r: w2.mark("fin", self.tree(r))

    def done(self, w):
        if self.mode == "coordinator":
            return len(w.marks("over")) == len(self.sessions)
        return all(set(self.honest_signers(s)) <= w.marks(("round 2", s.sid)) for s in self.sessions)

    def features(self, w):
        marks = frozenset(item for item in w.ghost.items() if type(item[1]) is frozenset)
        holders = tuple((tuple(p.disk["stored"]), len(p.memory["pending"]), tuple(p.disk["record"].items()))
                        for p in w.processes.values())
        return marks, len(w.view.leaks), len(w.snapshots), w.env["delivered"], holders
