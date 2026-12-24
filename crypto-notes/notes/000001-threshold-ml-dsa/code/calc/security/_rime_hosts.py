"""Processes, sources of bytes and a lying coordinator for the plays on Rime's sessions."""
import copy
import itertools
from multiprocessing import Pool

from _rime_play import *


class Source:
    """A source of fresh bytes. A sound one lies outside the memory of its process and never repeats. A generator lies in
    this memory, so a snapshot takes its position along. period makes it start again after that many draws."""
    served = itertools.count()

    def __init__(self, name, generator=False, period=0): self.name, self.generator, self.period, self.at = name, generator, period, 0

    def __call__(self, size):
        self.at += 1
        place = (self.at - 1) % self.period if self.period else self.at if self.generator else f"outside/{next(Source.served)}"
        return fresh(f"{self.name}/{place}", size)


class Keeps(sign.Signer):
    """The signer of the reference, but it keeps the nonces in the state, as step 5 says, where the reference forms them
    again. Like the reference it holds one state for each handle, so a new offer replaces a state under an equal handle."""

    def nonce(self, s, k):
        s.nonces = getattr(s, "nonces", {})
        if k not in s.nonces:
            s.nonces[k] = super().nonce(s, k)
        return s.nonces[k]


class BySteps(Keeps):
    """A host that files states under handle and step, so an offer and a later state can wait under one handle."""

    def keep(self, s, step): s.step, self.states[s.hd, step] = step, s

    def take(self, r, step):
        at = r.take(64), step
        core.require(at in self.states, "no state for this step")  # (V11)
        return self.states.pop(at)


class Process:
    """A process of one party, with the advice of section 10 as options: the hedge of the salt, which reads the party's seed, and
    the test on a stuck source. A true clock lies outside the process, and clock says where it is hashed in: into each draw, or into the
    salt at Commit. The application approves the messages in words."""

    def __init__(self, share, source, words=(b"one", b"two"), hedge=False, guard=False, clock="", kind=Keeps, seed=None):
        self.x, self.source, self.words, self.hedge, self.guard, self.clock = kind(share), source, words, hedge, guard, clock
        self.time, self.seed = itertools.count(), seed

    def draw(self, size):
        b = self.source(size)
        return core.HK(b"clock", [b, le(next(self.time), 8)], size) if self.clock == "draws" else b

    def offer(self): return self.x.offer(self.draw(48))

    def commit(self, request):
        if self.hedge:
            request = request[:64] + core.HK(b"hedge", [self.seed, request[64:96], self.draw(32)], 32) + request[96:]
        if self.clock == "salt":
            request = request[:64] + core.HK(b"clock", [request[64:96], le(next(self.time), 8)], 32) + request[96:]
        before = dict(self.x.states)
        out = self.x.commit(request, self.draw(48))
        if self.guard and out[-64:] == request[:64]:
            self.x.states = {at: s for at, s in before.items() if s.hd != request[:64]}
            raise Abort("the next handle is the handle that was served")
        return out

    def approves(self, gid, S, ctx, message): return message in self.words
    def reveal(self, request): return self.x.reveal(request, self.approves)
    def sign(self, request): return self.x.sign(request)
    def respond(self, request): return self.x.respond(request)

    def snapshot(self): return copy.deepcopy(self.x.states), self.source.at

    def restore(self, saved): self.x.states, self.source.at = copy.deepcopy(saved[0]), saved[1]

    def restart(self): self.x.states, self.source.at = {}, 0


def processes(key, S, name, **first):
    """Sound processes for the signers in S. The options are those of the least signer."""
    out = {i: Process(key.shares[i], Source(f"{name}/{i}")) for i in S}
    out[S[0]] = Process(key.shares[S[0]], first.pop("source", out[S[0]].source), seed=key.seeds[S[0]], **first)
    return out


def committed(p, handles=None, salt=bytes(32)):
    """Offer and Commit. The coordinator sends one salt that it has chosen."""
    co = sign.Session(next(iter(p.values())).x.g, handles or {i: x.offer() for i, x in p.items()})
    co.after = co.take_commitments({i: p[i].commit(b) for i, b in co.commit_requests(dict.fromkeys(p, salt)).items()})
    return co


def revealed(p, co, message):
    """Reveal on a copy of the coordinator's own record, which gives the Sign requests."""
    co = copy.deepcopy(co)
    co.asks = co.sign_requests({i: p[i].reveal(b) for i, b in co.reveal_requests(b"", message).items()})
    return co


def answered(p, co, who):
    """Sign at the parties in who. Gives challenge and summed response for each attempt that all of them answered."""
    z = {i: responses(co.P, p[i].sign(co.asks[i])) for i in who}
    return {k: (co.picks[k].c, sum(z[i][k] for i in who) % q) for k in z[who[0]] if all(k in x for x in z.values())}


def bare(key, corrupt, co, i, answers):
    """Answers of party i less the masks that the corrupt parties can form."""
    lb, known = label(co), {l: key.shares[l] for l in corrupt}
    return {k: (c, unmasked(known, i, co.S, lb, k, z)) for k, (c, z) in answers.items()}


def forges(key, known, a, b):
    """Takes each attempt that was answered in both lists as two answers on one nonce, divides, adds the known part of
    the key and tries to sign."""
    for k in sorted(a.keys() & b.keys()):
        s1 = divide(a[k][1] - b[k][1], a[k][0] - b[k][0])
        if s1 is not None and signs_alone(key.g, s1 + known):
            return True
    return False


def outcome(play, *args):
    """The result of a play, or the refusal that ended it."""
    Source.served = itertools.count()
    try:
        return play(*args)
    except Abort as e:
        return f"refused ({e})"


def each(jobs):
    """Runs (play, arguments...) on four processes, in order."""
    with Pool(4) as pool:
        return pool.starmap(outcome, jobs, 1)


def tally(results):
    words = {True: "key", False: "no key"}
    names = [words.get(r, r) for r in results]
    return ", ".join(f"{n} {names.count(n)} of {len(names)}" for n in dict.fromkeys(names))
