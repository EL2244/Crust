"""Prove and Answer of section J7, and the four steps of T4."""
import argument
import draws
import sign
from quartets import held, leaves, secret, shape, spread, tree
from rows import J, le, need
from glaze_joined import P, C, cut, get, num, put, string
from glaze_tossed import T, T48, node


def statement(s, i, k, scores, l):
    """What the holder of the state s knows of the proof of party i on attempt k."""
    p, r, a, place = s.pool, s.group.row, s.b * s.group.row.Kb + k, s.pool.set.index(i)
    st = dict(row=r, ctx=J.context(p.sid, i, s.b), a=a, c=C.ball(s.picks[k], r.tau), O=draws.rotation(p.toss, i, s.b), shifts=J.shifts(p.toss, i, a),
              o=scores[place], l=l, t=p.ties[place], upsilon=J.upsilon(p.toss, i))
    st["lambda"], st["binding"] = J.lambdas(p.toss), J.D("statement", s.content, le(i, 2), le(k, 2), s.picks[k], put([st["o"]] + l + st["t"]), r.record)
    return st


def prove(s, request, fresh):
    """Prove, or Fix under the tossed proof."""
    p, block = s.pool, s.pool.blocks[s.b]
    s.k, _, s.packed, s.all = s.called(request)
    a = s.b * s.group.row.Kb + s.k
    s.path = b"".join(level[s.k >> h ^ 1] for h, level in enumerate(tree(block.ctx, leaves(p, s.b))[:-1]))
    block.tested(argument.gamma(block.l, p.early, block.ctx) if p.early else None)
    made = block.prove(statement(s, s.key.i, s.k, s.all, p.l[a // 4]), held(p, a), s.radius[s.k], s.coins(4, request, fresh))
    if p.early:
        s.first, m = made
        return put(p.l[a // 4]) + m
    return put(p.l[a // 4]) + s.path + made


def linked(s, ls):
    s.ls = [get(x, 4) for x in cut(ls, 22)]
    need([sum(x) % P for x in zip(*s.ls)] == s.pool.links[(s.b * s.group.row.Kb + s.k) // 4], "the link")


def call(s, request):
    size = len(s.pool.set)
    need(len(request) == 12 + 70 * size, "head or length")
    ls, ms = request[12:12 + 22 * size], request[12 + 22 * size:]
    linked(s, ls)
    s.view, s.ms = T("view", s.content, le(s.k, 2), s.packed, ls, ms).read(64), cut(ms, 48)
    return secret(s.pool, s.b) + s.pool.halves[s.b]


def opening(s, request):
    p, pairs = s.pool, cut(request[12:], 80)
    need(len(request) == 12 + 80 * len(p.set) and all(node(J.context(p.sid, i, s.b), x[32:], x[:32]) == nodes[s.b] for i, x, nodes in zip(p.set, pairs, p.nodes)), "a kept node")
    s.halves = [x[32:] for x in pairs]
    s.places = [argument.positions(shape(s.r), p.sid, s.b, s.view, b"".join(x[:32] for x in pairs), i) for i in p.set]
    return s.path + s.first + p.blocks[s.b].second(s.places[p.set.index(s.key.i)])


def holds(s, place, sent):
    """The tests of Answer on path and proof of the member at this place."""
    p, depth = s.pool, 48 * (s.group.row.Kb - 1).bit_length()
    st = statement(s, p.set[place], s.k, s.all, s.ls[place])
    top = lambda leaf: J.up(leaf, s.k, cut(sent[:depth], 48), J.leaf_node(st["ctx"]))
    if not p.early:
        block, leaf = argument.verify(argument.PLAIN, st, sent[depth:])
        return need(J.R("block", string(st["ctx"]), block, top(leaf)).read(48) == p.nodes[place][s.b], "the kept node")
    block, leaf, m = argument.verify(shape(s.r), st, sent[depth:], p.roots[place][s.b], argument.gamma(shape(s.r), p.early, st["ctx"]), s.places[place])
    need(m == s.ms[place], "the string m")
    need(T48("half", st["ctx"], block, top(leaf)) == s.halves[place], "the half")


def answer(s, request):
    """All members hold one statement on a proof, so each tests the proof of its nearest neighbour alone."""
    size, rest = len(s.pool.set), request[12:]
    if not s.pool.early:
        linked(s, rest[:22 * size])
        label, rest = J.D("label", s.content, le(s.k, 2), s.packed, rest[:22 * size]), rest[22 * size:]
    else:
        label = T("label", s.view).read(64)
    holds(s, (s.pool.set.index(s.key.i) - 1) % size, rest[2:2 + num(rest[:2])])
    return s.respond(s.k, label)


def step(f, s, *more): return s, f(s, *more)


def round(meter, states, f, requests, fresh=None):
    """One round on some blocks. states[x] holds the members on block x, and requests[x] one request for all or one for each."""
    S = states[0][0].pool.set
    asked = lambda x, a: requests[x][a % len(requests[x])]
    done = iter(spread(step, [(f, s, asked(x, a)) + ((fresh(s),) if fresh else ()) for x, line in enumerate(states) for a, s in enumerate(line)]))
    out = []
    for line in states:
        line[:], replies = zip(*[next(done) for _ in S])
        out.append(replies)
    meter.round(S, [b"".join(asked(x, a) for x in range(len(states))) for a in range(len(S))], lambda a, _: b"".join(x[a] for x in out))
    return out


def called(meter, line, desk, k, fresh, asked):
    """The call of attempt k, up to the signature. asked keeps state and request of the first member by step."""
    def one(f, request, fresh=None):
        out = round(meter, [line], f, [request], fresh)[0]
        asked[f] = line[0], request[0]
        return out
    head = desk.head
    sent = one(prove, [desk.prove_request(k)], fresh)
    if line[0].pool.early:
        opened = one(call, [head + b"".join(x[:22] for x in sent) + b"".join(x[22:] for x in sent)])
        proofs = one(opening, [head + b"".join(opened)])
    else:
        head, proofs = head + b"".join(x[:22] for x in sent), [x[22:] for x in sent]
    before = lambda a: b"".join(le(len(x), 2) + x for x in (proofs[a - e] for e in range(1, desk.group.row.T)))
    return desk.combine(k, one(answer, [head + before(a) for a in range(len(line))]))
