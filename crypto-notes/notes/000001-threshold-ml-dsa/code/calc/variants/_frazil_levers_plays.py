"""Plays for frazil_levers_inputs.py. A play reads messages and the state of corrupt parties, and the ideal part only to judge or to wait for an event."""
from _frazil_levers_parties import *

FIVE, OTHER = (1, 2, 3, 4, 5), (1, 4, 5)
held_by = lambda W, j, P_: Seeds({U: k for U, k in W.p[j].setups[W.su]["seeds"].items() if set(U) <= set(P_)}, None)
row0 = lambda net, **more: Store(net, data=F.true_file(), **dict(dict(opts="R", M=4), **more))
another = lambda n: F.with_v0(F.true_file(), F.v0_of(F.true_file()) + F.turn(F.v0_of(F.true_file()), n))      # another short vector


def two(net, make, other=OTHER):
    """Two signer sets answer one attempt, which gives s1."""
    st = Store(net)
    st.c.strict = False
    ghost(st, 1)

    def once():
        a = (st.batch(1, 1, 0, **make) or [None])[0]
        R = a and st.run(a, short=False)
        R2 = R and R["seen"] == [1] and st.run(a, S=other, short=False)
        return R2 and R2["seen"] == [1] and is_key(divide((R["core"][0][0] - R2["core"][0][0]) % Q, R["core"][0][1] - R2["core"][0][1]))
    return some(12, once)


def past(net, T=3, wider=False, named=True):
    """More attempts get honest messages of Commit under one key than the cap of four allows. The sets share only the cheater, and all restart after each batch."""
    st, made = Store(net, T=T, cap=4), 0
    for P_, S in ((S0, (1, 2, 3, 4)), (OTHER, (1, 3, 4, 5))) * 4:
        made += bool(st.batch(1, 1, 0, S=(S if wider else P_) if named else None, prep=P_))
        [p.restart() for p in st.W.p.values()]
    return made > 4


def no_attempt(net):
    """A key is stored, and no attempt gets all terms of Commit."""
    st = Store(net, corrupt=(), roles="all")
    return st.W.kid and not any(st.batch(1, 1, 1, S=S) for S in combinations(FIVE, 3)) and not net.refused


def short_cut(net):
    """A key is stored with terms of four bits, and ten releases give no signature."""
    st = Store(net, corrupt=(), cut=4)
    Rs = [st.until([1], short=False) for _ in range(10)]
    return all(Rs) and not any(st.c.finish(R, 0) for R in Rs) and not net.refused


def no_garbler(net):
    """Garblers are the preparers that do not sign, so there is none. An honest run releases a response that the test refuses."""
    st = Store(net, corrupt=(), row="2f", roles="others")
    return some(12, lambda: (lambda R: released(st, R) and refused(st, R))(st.run()))


def seeds_known(net):
    """The cheater is outside S and holds all seeds that the mask reads. One response gives s1."""
    st = Store(net, corrupt=(5,))
    R = st.until([1])
    return R and any(is_key(divide((R["core"][0][0] - held_by(st.W, 5, P_).src((st.c.rec[R["pos"][0][0]]["lab"], "mu"), 1280, Q)) % Q, R["core"][0][1])) for P_ in (S0, FIVE))


def opened_x(net, P_, **more):
    """The cheater does not prepare and holds all values that the adders read. The opened numbers give the nonce."""
    st = Store(net, corrupt=(5,), **more)
    a = st.batch(1, 1, 0)[0][0]
    lab = st.c.rec[a]["lab"]
    return any(((st.W.ex[lab[0], 0] - held_by(st.W, 5, x).src((lab, "chi"), 2816, 64)) % 64 - 32 == st.x(a)["x"]).all() for x in (P_, FIVE))


def ranked(net):
    """Commit takes the weights of the set (1, 2, 4) at the ranks 1, 2 and 3, beside the cheater 5. The nonce drops out, the mask has the factor 4/5, and responses show c s1 modulo 5."""
    st, S, rows, sums = Store(net, corrupt=(5,)), (1, 2, 4), [], []
    C, me = st.W.C, st.W.p[5]
    ghost(st, 5)
    beta = sum(gmul(gw(tuple(x for x in S0 if x != r), 0, r, C.n), gw((0,), j, 5, C.n), C.n) for r, j in zip(S0, S)) % 2 ** C.n
    for _ in range(3):
        R = st.until([1], S=S, short=False)
        a, fifth = R["pos"][0][0], pow(5, -1, Q)
        it = me.items[a]
        y = (st.c.held[a]["e"] + (4 * R["core"][0][0] + me.vec(it, (it["lab"], "mu"), 1280, Q)) * fifth - Q * gmul(it["x1"] * C.k1 % 2 ** C.n, beta, C.n)[:, 0] // 2 ** C.n) % Q
        rows.append(rotations(R["core"][0][1]))
        sums.append((Q * np.rint(y * 5 / Q).astype(np.int64) % 5).reshape(5, 256).T)
    got = solve_mod(np.concatenate(rows), np.concatenate(sums), 5)
    return got is not None and (got.T.ravel() == s1 % 5).all()


def late(net, named):
    """A file comes after the coin, in a step or under the name of the listed file. The verifier accepts a signature on a challenge with four bits that the coordinator picked."""
    st = row0(net)
    c = st.c

    def once():
        R = st.start()
        old = c.pick(R, 0)
        data = next(x for n in range(1, 256) for x in [another(n)] for p in [c.pick(dict(R, data=x), 0)] if p and p[2][0] < 16 and (not old or p[2] != old[2]))
        c.hand(data, S0, digest(R["data"]) if named else None)
        R["data"], more = data, {} if named else dict(file=digest(data))
        done = c.step(R, 1, **more) and c.step(R, 0, **more) and c.open(R, 0) == 1 and c.finish(R, 0)
        c.close(R)
        return done
    return some(8, once)


def split(net):
    """The two honest signers are told two files at List, and a response opens."""
    st = row0(net)
    st.c.hand(another(1), S0)
    return some(6, lambda: released(st, st.run(told={3: digest(another(1))})))


def ahead(net, flat):
    """Another file for each list, or one file with a zero vector for all. The play works if each of three signatures has a challenge with four chosen bits."""
    st, got = row0(net), []
    for n in range(1, 13):
        st.data = F.with_v0(F.true_file(), np.zeros(256, np.int64)) if flat else another(n)
        R = st.run()
        got += [st.c.pick(R, 0)[2][0]] if R and R["seen"] == [1] and st.c.finish(R, 0) else []
    return len(got) > 2 and max(got[:3]) < 16
