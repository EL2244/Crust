"""Tests of rules.py: honest chains, the maps between the two forms, and attacks with each check on and off."""

import random
import rules as R
from rules import C, MAX, MOD, NS, H, copy

rnd = random.Random(1)
word = lambda: rnd.getrandbits(256)
BLANK = dict(nk=0, psi=0, rcm=0, path=[], gaps=[])  # the fields of a spend, in a slot that is not one


class Account:
    def __init__(self, t, members):
        self.t, self.hv = t, word()
        self.pairs = [(word(), word()) for _ in range(members)]
        self.leaves = [H("keyleaf", *p) for p in self.pairs]
        self.root = R.tree("member", R.D_KEY, self.leaves)
        self.avk = H("policy", t, R.ALG, R.D_KEY, self.root, self.hv)

    def note(self, v):
        beta = word()
        return NS(spend=1, v=v, beta=beta, ak=H("ak", self.avk, beta), nk=word(), rcm=word(), owner=self)

    def seat(self, i):
        return NS(key=self.pairs[i][0], tk=self.pairs[i][1], path=R.path_of("member", R.D_KEY, self.leaves, i))


class Plan:
    """The signed data of a bundle, with its secrets. The keyword arguments are the liberties that attacks take."""

    def __init__(
        self,
        acct,
        acts,
        w,
        feemax,
        vbal=0,
        id=0,
        expiry=0,
        emax=MOD - 1,
        rhos=None,
        new=None,
        shown=None,
        grounds=None,
        pads=None,
        restart=False,
    ):
        """acts lists (1, note) for a spend and (0, note) for an output."""
        self.acct, self.w, self.feemax, self.change = acct, w, feemax, acct.note(0)
        c = -(-len(acts) // C)
        spent = [R.cm_of(n, 0) for sp, n in acts if sp]
        g, tau = (H("in", id) if id else spent[0] if spent else word()), word()
        at = 0 if id or not spent else [sp for sp, _ in acts].index(1) // C
        grounds = grounds or [(tau, g)] * c
        rhos = rhos or [H("rho", *x) for x in grounds]
        new = new or [int(j == 0) for j in range(c)]
        shown = shown or [int(j == at) for j in range(c)]
        self.groups, self.outs, mask = [], [], rnd.getrandbits(64)
        prev = NS(rk=0, B=0, rho=0, sigma=mask, p=0, emax=0)
        for j in range(c):
            slots, betas = [], []
            for sp, n in (acts[C * j : C * j + C] + [(0, None)] * C)[:C]:
                beta = n.beta if sp else word()
                ak = n.ak if sp else H("ak", acct.avk, beta)
                if sp:
                    slots.append(copy(n, theta=word(), k=0, s=0))
                elif n:
                    s = pads.pop() if pads else word()
                    slots.append(NS(spend=0, v=n.v, ak=ak, theta=word(), k=R.own(n), s=s, **BLANK))
                    self.outs.append(copy(n, psi=H("pad", rhos[j], s)))
                else:
                    slots.append(NS(spend=0, v=0, ak=ak, theta=0, k=0, s=0, **BLANK))
                betas.append(beta)
            if restart:
                prev = copy(prev, sigma=rnd.getrandbits(64))
            wit = NS(
                gamma=word(),
                rho=rhos[j],
                tau=grounds[j][0],
                g=grounds[j][1],
                emax=emax,
                new=new[j],
                shown=shown[j],
                slots=slots,
                prev=prev,
                kchg=R.own(self.change),
                w=w,
                feemax=feemax,
                betas=betas,
            )
            x = NS(on=[int(C * j + i < len(acts)) for i in range(C)], last=int(j == c - 1), vbal=vbal * (j == 0))
            wit.opening = R.opening(x, wit, shown[j])
            prev = wit.opening
            self.groups.append(wit)
        if not restart:
            self.groups[0].prev = prev
        self.data = NS(
            n=len(acts),
            vbal=vbal,
            branch=R.BRANCH,
            expiry=expiry,
            id=id,
            memo=word(),
            D=[R.descriptor(g.opening) for g in self.groups],
        )
        self.msg = H("msg", R.txid(self.data), 0, c)

    def sign(self, seats=None):
        self.seats = sorted(rnd.sample(range(len(self.acct.pairs)), max(self.acct.t, 1))) if seats is None else seats
        R.SIGNED.update((self.acct.pairs[i][0], self.msg) for i in self.seats)
        return self

    def version(self, chain, length, fee, stamp=None, gaps=True, fake=None):
        """Proved at the anchor of this length, and lifted step by step to the anchor of length stamp."""
        e, rt, hist, span = fake or chain.openings[length]
        lifts, low = [], length
        while stamp is not None and low < stamp:
            high = max(l for l in range(low + 1, stamp + 1) if R.ep(l) <= R.ep(low) + 1)
            lifts, low = [chain.lift(high, low)] + lifts, high
        pairs, wit, a = [], [], self.acct
        for j, g in enumerate(self.groups):
            slots = []
            for i, s in enumerate(g.slots):
                if s.spend:
                    s = copy(s, path=getattr(s, "path", None) or chain.note_path(R.cm_of(s, 0), length))
                    s.gaps = chain.gaps(s, e) if gaps else []
                    pairs.append((R.nf(R.mk_of(s), e), R.nf(R.mk_of(s), e + 1)))
                elif C * j + i < self.data.n:
                    pairs.append((R.cm_of(s, g.rho), H("pad", g.rho, s.s)))
                slots.append(s)
            o = g.opening
            auth = NS(
                avk=a.avk,
                gamma=g.gamma,
                rest=H("link", o.B, o.rho, o.sigma, o.p, o.emax),
                betas=g.betas,
                lo=0,
                hi=len(self.groups),
                t=a.t,
                root=a.root,
                hv=a.hv,
                keys=[a.seat(i) for i in self.seats],
            )
            wit.append((lifts, copy(g, slots=slots, rt=rt, hist=hist, span=span), auth))
        change = copy(self.change, psi=self.data.D[-1], v=(self.w - fee) % MOD)
        return copy(
            self.data,
            e=e,
            fee=fee,
            pairs=pairs,
            chg=R.cm_of(change, 0),
            wit=wit,
            made=self.outs + [change],
            spent=[s for g in self.groups for s in g.slots if s.spend],
        )


def mint(chain, note):
    note.id = word()
    note.psi = H("mint", note.id)
    assert chain.apply([], [(note.id, R.own(note), note.v)])
    chain.minted = getattr(chain, "minted", []) + [note]
    return note


def wait(chain, blocks):
    for _ in range(blocks):
        assert chain.apply([])


def mine(chain, *versions, length=None):
    return chain.apply([(len(chain.leaves) if length is None else length, sorted(versions, key=R.txid))])


def harm(chain):
    """What the theorems exclude, read from the secrets of everything mined."""
    made = getattr(chain, "minted", []) + [n for _, b in chain.mined for n in b.made]
    spent = [s for _, b in chain.mined for s in b.spent]
    cm = lambda n: R.cm_of(n, 0)
    gone = {cm(s) for s in spent}
    found = []
    if sum(n.v for n in made if cm(n) not in gone and n.v > 0) != chain.pool:
        found.append("supply differs from the counter")
    if len(gone) < len(spent):
        found.append("a note spent twice")
    if len({n.psi for n in made}) < len(made):
        found.append("a nonce repeated")
    for h, b in chain.mined:
        for s in b.spent:
            msg = H("msg", R.txid(b), 0, len(b.D))
            if sum((key, msg) in R.SIGNED for key, _ in s.owner.pairs) < max(s.owner.t, 1):
                found.append("a spend without its quorum")
        if any(b.fee > v.feemax or b.e > v.emax for _, v, _ in b.wit) or 0 < b.expiry % 2**256 < h:
            found.append("outside the signed terms")
    return found


# 1. Honest chains


def honest_chain(blocks):
    chain, accounts = R.Chain(), [Account(1, 1), Account(2, 3), Account(4, 4)]
    notes = [mint(chain, a.note(rnd.randint(50, 500))) for a in accounts * 2]
    seen = []
    while len(chain.leaves) < blocks:
        h = len(chain.leaves)
        length = rnd.choice([l for l in chain.held if l <= h])
        low = rnd.choice([l for l in chain.held if l <= length])
        versions = []
        for a in accounts:
            ready = [n for n in notes if n.owner is a and any(R.cm_of(n, 0) in l for l in chain.leaves[:low])]
            if rnd.random() < 0.6 or h > R.end(R.ep(low)):
                continue
            ins = rnd.sample(ready, min(len(ready), rnd.randint(0, 3)))
            coin = word() if not ins or rnd.random() < 0.2 else 0
            deposit = rnd.randint(-10, 40) if coin else 0
            total = sum(n.v for n in ins) + deposit
            if total < 3:
                continue
            chain.coins[coin] = max(deposit, 0)
            cuts = sorted(rnd.randint(0, total - 2) for _ in range(rnd.randint(0 if ins else 1, 5)))
            outs = [rnd.choice(accounts).note(b - a_) for a_, b in zip([0] + cuts, cuts)]
            acts = [(1, n) for n in ins] + [(0, n) for n in outs]
            rnd.shuffle(acts)
            plan = Plan(a, acts, total - sum(n.v for n in outs), 2, vbal=-deposit, id=coin).sign()
            versions.append(plan.version(chain, low, rnd.randint(0, 2), stamp=length))
            notes = [n for n in notes if n not in ins]
        if versions:
            assert mine(chain, *versions, length=length)
            notes += [n for v in versions for n in v.made]
            seen += [(v, chain.anchors[low]) for v in versions]
        else:
            wait(chain, 1)
        assert not harm(chain)
    return chain, seen


# 2. The two forms

K, D = 128, 2


def damage(o):
    """A copy of a witness with one number, bit or word changed, at any depth."""
    if isinstance(o, NS):
        name = rnd.choice([k for k in vars(o) if k not in ("owner", "opening", "beta", "betas", "id")])
        return copy(o, **{name: damage(getattr(o, name))})
    if isinstance(o, (list, tuple)):
        if not o:
            return o
        i = rnd.randrange(len(o))
        return type(o)([*o[:i], damage(o[i]), *o[i + 1 :]])
    return 1 - o if o in (0, 1) else rnd.choice([o + 1, o - 1, 0, word()]) if o > 3 else rnd.randrange(3)


def rewire(chain, x, w):
    """Another witness of the full form: ports renumbered, runs moved apart and made longer, skips placed anywhere."""
    perm = rnd.sample(range(R.PORTS), R.PORTS)
    runs, run = [], []
    for r in (r for r in w.reads if r.live):
        run.append(r)
        if any(r.out):
            runs.append(run)
            run = []
    ports, reads = list(w.ports), []
    rnd.shuffle(runs)
    for run in runs:
        j, last = run[-1].out.index(1), run[-1]
        if last.f > 0 and rnd.random() < 0.5:
            f = last.f - 1
            gap = chain.trees[f].gap(R.nf(last.ka, f))
            extra = D + 2 - len(gap.blocks)
            run = run[:-1] + [
                copy(last, out=[0] * R.PORTS),
                copy(
                    last,
                    prev=chain.hist[f],
                    f=f,
                    lo=f,
                    u=gap.u,
                    go=1,
                    Q=gap.blocks + [gap.blocks[-1]] * extra,
                    q=gap.picks + [0] * extra,
                    skip=[0] * len(gap.picks) + [1] * extra,
                ),
            ]
            ports[j] = copy(ports[j], lo=f)
        reads += [R.idle(D)] * rnd.randint(0, 2)
        for r in run:
            skip = [0] + rnd.sample(r.skip[1:], D)
            kept, Q, q = [l for l in range(D + 1) if not r.skip[l]], [r.Q[0]], []
            for s in skip:
                l = None if s else kept.pop(0)
                Q.append(Q[-1] if s else r.Q[l + 1])
                q.append(0 if s else r.q[l])
            reads.append(copy(r, skip=skip, Q=Q, q=q, out=[r.out[i] for i in perm]))
    return copy(
        w,
        ports=[ports[i] for i in perm],
        reads=reads + [R.idle(D)] * (K - len(reads)),
        slots=[copy(s, picks=[s.picks[i] for i in perm]) for s in w.slots],
    )


def forms(chain, seen, tries):
    count = dict(groups=0, gaps=0, short=0, full=0)
    for b, anchor in seen:
        for j, (_, v, s) in enumerate(b.wit):
            x, y = R.action_instance(b, j, anchor), R.authorization_instance(b, j)
            full, sfull = R.action_to_full(x, v, K, D), R.authorization_to_full(s)
            assert R.action_full(x, full, K, D) and R.authorization_full(y, sfull) and R.authorization_short(y, sfull)
            other = rewire(chain, x, full)
            assert R.action_full(x, other, K, D) and R.action_short(x, R.action_to_short(x, other))
            count["groups"] += 1
            count["gaps"] += sum(r.live for r in full.reads)
            for _ in range(tries):
                d, ds = damage(v), damage(copy(s, keys=s.keys + [rnd.choice(s.keys)] * rnd.randint(0, 5)))
                if R.action_short(x, d):
                    count["short"] += 1
                    assert R.action_full(x, R.action_to_full(x, d, K, D), K, D)
                if R.authorization_short(y, ds):
                    count["short"] += 1
                    assert R.authorization_full(y, R.authorization_to_full(ds))
                d = damage(other)
                if R.action_full(x, d, K, D):
                    count["full"] += 1
                    assert R.action_short(x, R.action_to_short(x, d))
    return count


# 3. Attacks. Each returns True if all its blocks are accepted.


def pay(a, ins, outs, w=0, feemax=0, **kw):
    return Plan(a, [(1, n) for n in ins] + [(0, a.note(v)) for v in outs], w, feemax, **kw)


def now(chain):
    return len(chain.leaves)


def a_ring(ch, a, n, m):
    return mine(ch, pay(a, [n], [n.v, 9], restart=True).sign().version(ch, now(ch), 0))


def a_descriptor(ch, a, n, m):
    p = pay(a, [n], [n.v]).sign()
    p.groups[0].slots[1].v = p.outs[0].v = n.v + 9
    return mine(ch, p.version(ch, now(ch), 0))


def a_wrap(ch, a, n, m):
    return mine(ch, pay(a, [n], [n.v, 5, MOD - 5]).sign().version(ch, now(ch), 0))


def a_signed(ch, a, n, m):
    return mine(ch, pay(a, [n], [n.v, 5, -5]).sign().version(ch, now(ch), 0))


def a_cap(ch, a, n, m):
    return mine(ch, pay(a, [n], [n.v - 5], 5, 1).sign().version(ch, now(ch), 5))


def a_aside(ch, a, n, m):
    return mine(ch, pay(a, [n], [n.v], 0, 3).sign().version(ch, now(ch), 3))


def a_emax(ch, a, n, m):
    p = pay(a, [n], [n.v], emax=0).sign()
    wait(ch, 2 * R.E)
    return mine(ch, p.version(ch, now(ch), 0))


def a_change(ch, a, n, m):
    v = pay(a, [n], [n.v]).sign().version(ch, now(ch), 0)
    v.made[-1].v = 9
    v.chg = R.cm_of(v.made[-1], 0)
    return mine(ch, v)


def a_pairs(ch, a, n, m):
    v, w = [pay(a, [n], [n.v]).sign().version(ch, now(ch), 0) for _ in range(2)]
    w.pairs[0] = (word(), word())
    return mine(ch, v) and mine(ch, w, length=now(ch) - 1)


def a_path(ch, a, n, m):
    ghost = copy(a.note(9), psi=word(), path=[(0, 0)] * (R.D_I + R.D_H))
    return mine(ch, pay(a, [ghost], [9]).sign().version(ch, now(ch), 0))


def own_tree(a):
    ghost = copy(a.note(9), psi=word(), path=[(0, 0)] * (R.D_I + R.D_H))
    return ghost, (0, R.climb("node", R.cm_of(ghost, 0), ghost.path), 0, 0)


def a_anchor(ch, a, n, m):
    ghost, fake = own_tree(a)
    return mine(ch, pay(a, [ghost], [9]).sign().version(ch, now(ch), 0, fake=fake))


def a_lift(opens):
    def attack(ch, a, n, m):
        ghost, fake = own_tree(a)
        v = pay(a, [ghost], [9]).sign().version(ch, now(ch), 0, fake=fake)
        l = copy(ch.lift(now(ch), now(ch) - 1), low=H("anchor", *fake))
        v.wit = [([l if opens else copy(l, span=R.climb("span", l.low, l.path))], *v.wit[0][1:])]
        return mine(ch, v)

    return attack


def gold(ch, a, n, m, plan):
    """Two bundles whose outputs share a nonce."""
    s, source = word(), (word(), word())
    return all(mine(ch, plan(x, s, source).sign().version(ch, now(ch), 0)) for x in (n, m))


def a_ground(ch, a, n, m):
    return gold(ch, a, n, m, lambda x, s, src: pay(a, [x], [x.v], grounds=[src], pads=[s]))


def a_rho(ch, a, n, m):
    return gold(ch, a, n, m, lambda x, s, src: pay(a, [x], [x.v], rhos=[src[0]], pads=[s]))


def a_first(ch, a, n, m):
    return gold(ch, a, n, m, lambda x, s, src: pay(a, [x], [x.v], rhos=[src[0]], new=[0], shown=[0], pads=[s]))


def two_groups(a, x, s, src, order, **kw):
    tau = word()
    true, free = (tau, R.cm_of(x, 0)), src
    acts = [(0, a.note(0)) for _ in range(C)]
    acts = acts + [(1, x), (0, a.note(x.v))] if order else [(1, x), (0, a.note(x.v))] + acts
    pads = [word() for _ in range(C)]
    return Plan(
        a, acts, 0, 0, grounds=[free, true] if order else [true, free], pads=pads + [s] if order else [s] + pads, **kw
    )


def a_owed(ch, a, n, m):
    return gold(ch, a, n, m, lambda x, s, src: two_groups(a, x, s, src, 1, new=[1, 1], shown=[0, 1]))


def a_keep(ch, a, n, m):
    return gold(ch, a, n, m, lambda x, s, src: two_groups(a, x, s, src, 0, new=[1, 0], shown=[1, 0]))


def a_distinct(ch, a, n, m):
    s = word()
    return mine(ch, pay(a, [n], [1, n.v - 1], pads=[s, s]).sign().version(ch, now(ch), 0))


def a_once(ch, a, n, m):
    coin, s, tau = word(), word(), word()
    ch.coins[coin] = 9
    plan = lambda: pay(a, [], [9], vbal=-9, id=coin, grounds=[(tau, H("in", coin))], pads=[s]).sign()
    first = plan().version(ch, now(ch), 0)
    if not mine(ch, first):
        return False
    wait(ch, 2 * R.E)
    return mine(ch, plan().version(ch, now(ch), 0))


def a_same_epoch(ch, a, n, m):
    v, w = [pay(a, [n], [n.v]).sign().version(ch, now(ch), 0) for _ in range(2)]
    return mine(ch, v) and mine(ch, w, length=now(ch) - 1)


def a_next_epoch(ch, a, n, m):
    length = now(ch)
    v, w = [pay(a, [n], [n.v]).sign().version(ch, length, 0) for _ in range(2)]
    wait(ch, R.E - length % R.E)
    return mine(ch, v, length=length) and mine(ch, w, length=length)


def a_history(ch, a, n, m):
    if not mine(ch, pay(a, [n], [n.v]).sign().version(ch, now(ch), 0)):
        return False
    wait(ch, 3 * R.E)
    return mine(ch, pay(a, [n], [n.v]).sign().version(ch, now(ch), 0, gaps="9" not in R.OFF))


def a_wide_word(ch, a, n, m):
    """The leaf that holds the nullifier is opened with 2^256 added to it, which H does not see."""
    if not mine(ch, pay(a, [n], [n.v]).sign().version(ch, now(ch), 0)):
        return False
    wait(ch, 3 * R.E)
    v = pay(a, [n], [n.v]).sign().version(ch, now(ch), 0)
    s = v.wit[0][1].slots[0]
    for i, gap in enumerate(s.gaps):
        gap.blocks[0] = [z + 2**256 * (z == R.nf(R.mk_of(s), v.e - 1 - i)) for z in gap.blocks[0]]
    return mine(ch, v)


def wide_bit(path):
    """The same turns, with the first right turn written as a large number."""
    i = [bit for bit, _ in path].index(1)
    return path[:i] + [(2**40, path[i][1])] + path[i + 1 :]


def a_late_birth(ch, a, n, m):
    if not mine(ch, pay(a, [m], [m.v]).sign().version(ch, now(ch), 0)):
        return False
    wait(ch, 3 * R.E)
    v = pay(a, [m], [m.v]).sign().version(ch, now(ch), 0, gaps=False)
    s = v.wit[0][1].slots[0]
    s.path = wide_bit(s.path)
    return mine(ch, v)


def a_late(ch, a, n, m):
    length = now(ch)
    p, q = [pay(a, [n], [n.v]).sign() for _ in range(2)]
    if not mine(ch, p.version(ch, length, 0)):
        return False
    wait(ch, 3 * R.E)
    return mine(ch, q.version(ch, length, 0, stamp=now(ch)))


def a_expiry(ch, a, n, m):
    p = pay(a, [n], [n.v], expiry=now(ch)).sign()
    wait(ch, 1)
    return mine(ch, p.version(ch, now(ch), 0))


def a_wide_expiry(ch, a, n, m):
    p = pay(a, [n], [n.v], expiry=now(ch)).sign()
    wait(ch, 1)
    v = p.version(ch, now(ch), 0)
    return mine(ch, copy(v, expiry=v.expiry + 2**256))


def thief(ch, a, n, seats, signers):
    p = pay(a, [n], [n.v]).sign(signers)
    p.seats = seats
    return mine(ch, p.version(ch, now(ch), 0))


def a_halves(ch, a, n, m):
    """Notes of 20 and 30 open as 20.5 and 30.5, which H truncates. A small mask keeps the sum exact."""
    draw = rnd.getrandbits
    rnd.getrandbits = lambda k: 1000 if k == 64 else draw(k)
    p = Plan(a, [(1, copy(n, v=n.v + 0.5)), (1, copy(m, v=m.v + 0.5)), (0, a.note(51))], 0, 0).sign()
    rnd.getrandbits = draw
    return mine(ch, p.version(ch, now(ch), 0))


def a_unsigned(ch, a, n, m):
    return thief(ch, a, n, [0, 1], [0])


def a_seat_twice(ch, a, n, m):
    return thief(ch, a, n, [0, 0], [0])


def a_seat_moved(ch, a, n, m):
    p = pay(a, [n], [n.v]).sign([1])
    p.seats = [1, 1]
    v = p.version(ch, now(ch), 0)
    k = v.wit[0][2].keys[1]
    k.path = wide_bit(k.path)
    return mine(ch, v)


def a_too_few(ch, a, n, m):
    return thief(ch, a, n, [0], [0])


def stranger(fields):
    def attack(ch, a, n, m):
        p, z = pay(a, [n], [n.v]), Account(2, 2)
        R.SIGNED.update((key, p.msg) for key, _ in z.pairs)
        p.seats = []
        v = p.version(ch, now(ch), 0)
        lifts, act, auth = v.wit[0]
        v.wit = [(lifts, act, copy(auth, keys=[z.seat(0), z.seat(1)], **{f: getattr(z, f) for f in fields}))]
        return mine(ch, v)

    return attack


def a_range(ch, a, n, m):
    p = pay(a, [n], [n.v])
    p.msg = H("msg", R.txid(p.data), 1, 2)
    v = p.sign().version(ch, now(ch), 0)
    v.wit = [(*v.wit[0][:2], copy(v.wit[0][2], lo=1, hi=2))]
    return mine(ch, v)


ATTACKS = [
    ("1", "spend from a tree of one's own", a_anchor),
    ("2", "restart the running sum", a_ring),
    ("3", "raise an output after signing", a_descriptor),
    ("4 first", "inherit a free source of nonces", a_first),
    ("4 owed", "drop the debt for a new source", a_owed),
    ("4 keep", "swap the source between groups", a_keep),
    ("4 rho", "show an input that the source does not hash", a_rho),
    ("4 ground", "open the source to no input", a_ground),
    ("5 value", "outputs of 5 and 2^64 - 5", a_wrap),
    ("unsigned", "outputs of 5 and -5", a_signed),
    ("5 cap", "a fee above the cap", a_cap),
    ("5 aside", "a fee above the amount set aside", a_aside),
    ("5 emax", "prove past the hidden expiry", a_emax),
    ("6", "inflate the change", a_change),
    ("7", "spend again under other words", a_pairs),
    ("8", "spend a note that is not in the tree", a_path),
    ("9", "spend again after pruning", a_history),
    ("lift open", "lift under a false span", a_lift(0)),
    ("lift path", "lift from a foreign anchor", a_lift(1)),
    ("A1 open", "sign with another account", stranger(["avk", "root", "hv"])),
    ("A1 range", "use a signature for other groups", a_range),
    ("A2", "swap the policy", stranger(["root"])),
    ("A3 member", "sign with outside keys", stranger([])),
    ("A3 signed", "list a seat that did not sign", a_unsigned),
    ("A3 rising", "count one seat twice", a_seat_twice),
    ("A3 count", "one signer of two", a_too_few),
    ("R2 distinct", "repeat a nonce within a bundle", a_distinct),
    ("R2 expiry", "mine past the expiry", a_expiry),
    ("R2 end", "spend again from a lifted old anchor", a_late),
    ("R3 tg0", "spend again in the same epoch", a_same_epoch),
    ("R3 tg1", "spend again in the next epoch", a_next_epoch),
    ("R5 once", "use a transparent input twice", a_once),
    ("words", "add 2^256 to a filed nullifier", a_wide_word),
    ("words", "add 2^256 to the expiry", a_wide_expiry),
    ("bits", "move a note's birth past its spend", a_late_birth),
    ("bits", "move a seat and count it twice", a_seat_moved),
    ("whole", "open two notes with half a unit more", a_halves),
]


def run(attack, off):
    R.OFF.clear()
    chain, a = R.Chain(), Account(2, 3)
    n, m = mint(chain, a.note(20)), mint(chain, a.note(30))
    R.OFF.update(off)
    return ", ".join(harm(chain)) or "no harm" if attack(chain, a, n, m) else "refused"


total = dict(groups=0, gaps=0, short=0, full=0)
bundles = 0
for _ in range(12):
    chain, seen = honest_chain(60)
    bundles += len(seen)
    for key, value in forms(chain, seen, 20).items():
        total[key] += value
print(f"12 honest chains of 60 blocks: {bundles} bundles accepted, no harm")
print(f"{total['groups']} groups with {total['gaps']} gaps map to the full form and, rewired, back")
print(
    f"Of {3 * 20 * total['groups']} damaged witnesses, {total['short']} pass the short form and {total['full']} the full form;"
    " each passes the other form after the map"
)
print("Check, attack: result with the check on / off")
for name, what, attack in ATTACKS:
    on, off = run(attack, []), run(attack, [name])
    assert on == "refused" and off not in ("refused", "no harm"), name
    print(f"  {name:11} {what}: {on} / {off}")
