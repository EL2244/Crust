"""One place of block_joined_inputs.py: its store, its live sessions and its requests. Tests with no name are those of the base, or have their plays in block_rows_inputs.py and block_centred_inputs.py."""
from _block_joined_base import *

BYTES = (0x05, 0x06, 0x14, 0x15, 0x16, 0x34, 0x35, 0x36)
prf = lambda k, *a, size=32: flow(size, "prf", k, a)
vec = lambda x, n, m=P: isinstance(x, np.ndarray) and x.dtype == np.int64 and x.shape == (n,) and bool(((0 <= x) & (x < m)).all())
holder = lambda n, T: np.arange(n) // 2048 % T
lagrange = lambda S, i, m: functools.reduce(lambda a, l: a * l * pow(l - i, -1, m) % m, set(S) - {i}, 1)
keyfile = lambda sh: b"\xff" + H("holds", H(sh["com"]), sh["com"]["order"], sh["name"], sh["rho"], sh["t"])
formed = lambda c: 2 <= c["T"] <= len(c["keys"]) <= LARGE and len(set(c["keys"])) == len(c["keys"]) and c["byte"] in BYTES and (c["byte"] & 15 != 5 or c["T"] <= SMALL)
STAR = dict(upload={"nonces"}, multiply={"opens"}, commit={"sum"}, store={"seeds"})


def commit(sid, j, name, rnd, x): g = flow(64 + len(x), "commit", sid, j, name, rnd); return g[:64] + xor(g[64:], x)
def opened(sid, j, name, rnd, c): g = flow(len(c), "commit", sid, j, name, rnd); return g[:64] == c[:64], xor(g[64:], c[64:])
def lane(sid, total, got): w = words(P, sum(map(len, got.values())), "toss", sid, 2, total); return dict(zip(got, np.split(w, np.cumsum([len(x) for x in got.values()])[:-1])))


class Place(Party):
    def __init__(s, net, name, flag, corrupt=False, lean=False):
        super().__init__(net, name, corrupt)
        dk, ek = net.pair("kem")
        s.disk = dict(dk=dk, ek=ek, hk=net.rng.bytes(64), flag=flag, com=None, key=None, shares={}, marks=set(), files={}, top={}, held=(1, H("held", 1)))
        s.app, s.mem, s.R, s.supply, s.lean = dict(com=None, forms={"u"}, words=[]), {}, {}, None, lean

    def forms(s, rule): return s.keeps(rule) or s.corrupt and rule not in s.net.drop      # a cheater forms values as the honest party does
    def holds(s, x):
        if not x:
            raise Refused("base")

    # Moves from outside the protocol: a copy of the process, a restart on the disk, and a fall.
    def fork(s):
        c = copy.copy(s)
        c.disk, c.app, c.mem, c.R = copy.deepcopy((s.disk, s.app, s.mem, s.R))
        return c

    def restart(s): s.mem, s.R, s.app["words"] = {}, {}, []
    def fall(s): s.corrupt = True; return s

    def install(s, old):
        """A machine that the adversary has released takes this new place. Its public bytes stay on the disk."""
        s.disk |= dict(files=dict(old.disk["files"]), held=old.disk["held"])

    # From the application, and files from anyone.
    @step("com", "forms")
    def told(s, com, forms): s.app |= dict(com=com, forms=forms); return True

    @step("word")
    def consent(s, word): s.app["words"].append(word); return True

    def spend(s, rule, word):
        if word[0] == "sign" and not s.forms("the consent names block and sharing"):
            word = next((w for w in s.app["words"] if w[0] == "sign" and w[3] == word[3]), word)
        s.need(**{rule: word in s.app["words"]})
        word in s.app["words"] and s.app["words"].remove(word)

    @step("file")
    def bring(s, file):
        live = {B["part"] for B in s.mem.values()}
        at = H("basis", file)
        if at not in s.disk["files"] or s.forms("false bytes give way") and H("basis", s.disk["files"][at]) != at:
            s.disk["files"][at] = file
        for k in [k for k in s.disk["files"] if k not in live][:-ROOM]:
            del s.disk["files"][k]
        return True

    @step("sh", "sig")
    def retire(s, sh, sig):
        """Step 3 for old shares. sh holds the public parts of a key file."""
        mine = H("key", sh["rho"], sh["t"]) == s.disk["key"]
        s.holds(mine and public(sh["rho"], sh["t"].tobytes()).valid(keyfile(sh), sig))
        s.disk["top"][s.disk["key"]] = max(sh["com"]["order"], s.disk["top"].get(s.disk["key"], 0))
        if s.disk["com"][1] < sh["com"]["order"]:
            if s.forms("a key file ends blocks"):
                s.restart()
            if s.forms("a key file erases the share"):
                s.disk |= dict(dk=None, hk=None, shares={}, marks=set())
        return True

    # C1 and round 0.
    @step("first", "kind", "na", "com", "S", "name", "new?", "key?", "part?", "file?")
    def task(s, first, kind, na, com, S, name, new=None, key=None, part=None, file=None):
        d, mine = s.disk, s.app["com"]
        s.holds(mine and d["hk"] and formed(mine) and d["ek"] in mine["keys"] and kind in (1, 3, 5) and (kind == 3) == (new is not None) == (key is not None) and rising(S) and S[0] >= 1)
        s.need(form_named_by_the_application=first in s.app["forms"], one_committee_for_these_keys=d["com"] in (None, (H(mine), mine["order"])))
        s.holds(first in "uc" and (kind != 5 or na == NA))
        s.need(no_attempts_in_a_key_session=kind == 5 or na == 0)
        i, joins, sh, old = mine["keys"].index(d["ek"]) + 1, kind == 3 and new == H(mine), None, mine
        if kind == 1:
            s.holds(com == H(mine) and S == list(range(1, len(mine["keys"]) + 1)) and mine["order"] == 0 and name is None)
            s.need(keys_drawn_for_this_use=d["flag"] == "make", one_key_at_C1=not d["shares"])
            word = ("make", com)
        elif joins:
            told = [w for w in s.app["words"] if w[0] == "join" and H(w[1]) == com and w[2] == name]
            s.holds(told)
            word, old = told[0], told[0][1]
            s.need(the_told_key=H("key", word[3], np.frombuffer(word[4], np.int64)) == key and d["key"] in (None, key), keys_drawn_for_this_use=d["flag"] == "join")
        else:
            sh = d["shares"].get(name)
            s.holds(sh)
            s.need(the_share_is_of_this_list=H(sh["com"]) == com)
            s.holds(i in S and (kind == 5 or key == H("key", sh["rho"], sh["t"])))
        low, to = old["byte"] & 15, None
        s.need(at_least_T_in_S=len(S) >= old["T"])
        s.holds(S[-1] <= len(old["keys"]) and d["top"].get(d["key"], 0) <= mine["order"])
        s.holds(kind != 5 or len(S) <= (SMALL if low == 5 else LARGE))
        if kind == 3:
            to = mine if joins else s.app.setdefault("known", {}).get(new)
            s.holds(to and formed(to))
            s.need(**{"one_byte_at_a_new_party" if joins else "one_byte_at_an_old_party": to["byte"] == old["byte"]})
            s.need(the_order_rises=to["order"] > old["order"], no_key_in_both=not set(to["keys"]) & set(old["keys"]), size_of_S_in_a_resharing=len(S) <= (SMALL if low == 5 else LARGE))
            word = word if joins else ("move", name, new)
        s.need(no_file_in_a_key_session=kind == 5 or part is None and file is None)
        s.holds(kind != 5 or (part is not None) == (low == 4) and (file is None or low == 4))
        if kind == 5 and part is not None:
            file = d["files"].get(part) if file is None else file
            s.holds(file is not None and len(file) == LENGTH and H("basis", file) == part)
        if kind != 5:
            s.app["words"].remove(word) if joins else s.spend("consent_to_" + word[0], word)
        d["com"], d["key"] = (H(mine), mine["order"]), key if joins else d["key"]
        what = lambda where: (first if where == "nonce" or s.forms("form in the name") else None, kind, na, com, S, name, new, key, part if s.forms("part in the " + where) else None)
        st, s.supply = s.supply or s.net.rng.bytes(64), None
        steps = ["upload", "joint", "multiply"] + ["program"] * len(Program.ROUNDS[kind]) + ["toss", "check", "load"] + {1: ["seed", "mark"], 3: ["commit", "open", "ready"], 5: ["commit", "open", "ready"]}[kind]
        B = dict(first=first, kind=kind, S=S, i=i + 128 * joins, joins=joins, share=sh, old=old, to=to if kind == 3 else mine, told=joins and (word[3], np.frombuffer(word[4], np.int64)), part=part if kind == 5 else None, copy=file, task=what("name"),
                 all=S + [128 + j for j in range(1, len(to["keys"]) + 1)] if to else S, rank=None if joins else S.index(i), sets=2 - (old["byte"] > 15), st=st, at=0, steps=steps + ["store", "mark"] * joins, got={},
                 pub=dict(row=ROWS[low - 4 if low > 4 else int(len(S) > SMALL)]), nonce=prf(d["hk"], "nonce", st, what("nonce"), size=64), keys=dict(sh["keys"]) if sh else {})
        s.mem[B["nonce"]] = B
        if B["part"]:
            kept = d["files"].get(part, b"")
            B["copy"] = None if s.lean and (len(kept) == LENGTH and H("basis", kept) == part or not s.forms("the copy leaves after the test")) else file
        return B["nonce"]

    def newest(s, B, rule, has): return B if s.forms(rule) else [X for X in s.mem.values() if has in X or has in X["pub"]][-1]

    @step("route", "common", "private", "rest?")
    def reply(s, route, common, private, rest=None):
        """Each reply goes to a live session, at the round that it awaits. A refusal ends the session."""
        B = s.mem.get(route)
        s.holds(B and B["at"] < len(B["steps"]))
        name = B["steps"][B["at"]]
        try:
            s.holds((rest is not None) == B["joins"])
            B["in"] = common, private, rest, STAR.get(name, set())
            f = getattr(s, "new_" + name, s.passive) if B["joins"] and name not in ("upload", "mark") else getattr(s, "on_" + name)
            out = f(B, common, private)
        except Refused:
            s.mem.pop(route, None), s.mem.pop(B.get("sid"), None)
            raise
        B["at"] += 1
        return out

    def take(s, B, fields, handed=(), echo=None):
        """C3 on the names of fields, C2, C4, and then the digest. echo gives name, listed field, senders and the names of the rules."""
        common, private, rest, star = B.pop("in")
        s.holds(set(common) == (set(fields) & star if B["joins"] else set(fields)) and set(private) == set(handed) | ({"tags"} if echo else set()))
        if echo:
            name, field, senders, rule = echo
            values = common[field] if field else dict.fromkeys(senders, b"")
            s.holds(sorted(values) == sorted(senders))
            own = B["i"] not in senders or values[B["i"]] == B["said"]
            s.need(**{"own_entry_of_" + rule: own}) if "check" in rule else s.holds(own)
            s.need(**{"tags_of_" + rule: all(private["tags"].get(l) == s.tag(B, name, l, B["i"], values[l]) for l in senders if l != B["i"])})
        parts = ({k: common[k] for k in star & set(common)}, rest or H("rest", {k: v for k, v in common.items() if k not in star})) if B["kind"] == 3 else common
        B["dg"] = H("view", B.get("dg"), parts)

    def tag(s, B, name, i, j, x): return prf(B["keys"][i + j - B["i"]], "echo", name, i, j, B.get("ahead", B["dg"]) if name == "final" else B["dg"], x)
    def echo(s, B, name, x, to): B["said"] = x; return dict(value=x, tags={l: s.tag(B, name, B["i"], l, x) for l in to if l != B["i"]})

    def pad(s, B, x, label, *on, m=P):
        for l in set(B["S"]) - {B["i"]} if label == "nonce-pad" or s.forms("pad " + label) else ():
            x = x + (1 if l > B["i"] else -1) * words(m, x.size, B["keys"][l], label, min(l, B["i"]), max(l, B["i"]), on).reshape(x.shape)
        return x % m

    def passive(s, B, c, p): s.take(B, ()); return {}

    def on_upload(s, B, c, p):
        s.take(B, ["nonces"])
        s.holds(sorted(c["nonces"]) == B["all"] and c["nonces"][B["i"]] == B["nonce"])
        sid = B["dg"] = B["sid"] = H("sid", B["task"], c["nonces"])
        s.mem[sid] = s.mem.pop(B["nonce"])
        B |= {k: prf(s.disk["hk"], "coins", B["st"], sid, k, size=64) for k in ("early", "dither", "check")}
        ek = lambda l: (B["to"] if l > 128 or B["kind"] == 1 else B["old"])["keys"][l % 128 - 1]
        B["kem"] = {l: s.net.encaps(ek(l), prf(B["early"], "kem", l)) for l in B["all"] if l != B["i"] and l not in B["keys"] or l != B["i"] and l > 128}
        out = dict(sid=sid, kem={l: x[0] for l, x in B["kem"].items()})
        if B["joins"]:
            return out
        cells, made, sq = layout(B["kind"], B["sets"])
        B["cells"], B["mask"] = words(P, size(cells), B["early"], "engine", 1), words(P, size(made), B["early"], "engine", 3)
        B["mask"][size(made) - sq:] *= B["first"] == "c"
        B["rnd"], B["piece"] = ({k: prf(B["early"], name, k, size=64) for k in (1, 2)} for name in ("toss-rnd", "piece"))
        B["coms"] = {k: commit(sid, B["i"], k, B["rnd"][k], B["piece"][k]) for k in (1, 2)}
        matrix, mark = (1, H("held", 1)) if s.forms("no matrix is read from the store") else s.disk["held"]      # 1 stands for the expansion, and the store has a hash with no key
        s.holds(mark == H("held", matrix))
        B["own"] = s.net.upload(B["cells"], B["mask"], not s.corrupt, sid)
        bare = {} if matrix else dict(bare=B["cells"])                          # on a matrix of zeros a sample shows its value
        return out | bare | dict(coms=B["coms"], ct=B["own"]) | ({} if s.forms("toss 2 waits") else dict(early=B["piece"][2]))

    def pairs(s, B, got):
        s.holds(sorted(got) == sorted(B["kem"]))
        for l, (ct, ss) in B.pop("kem").items():
            ctx = H(B["to"]) if B["kind"] == 1 else H("task", B["task"]), [ct, got[l]][::1 if B["i"] < l else -1]
            B["keys"][l] = xor(prf(ss, "pair", B["i"], l, ctx), prf(s.net.decaps(s.disk["dk"], got[l]), "pair", l, B["i"], ctx))

    def lock(s, B, i, j): k = B["keys"][i + j - B["i"]]; return words(P, NK, k, "encrypt", B["sid"], i, j), words(Q, 1280, k, "encrypt q", B["sid"], i, j)

    def on_joint(s, B, c, p):
        s.take(B, ["coms", "ct"], ["kem"])
        s.holds(sorted(c["coms"]) == B["S"] and all(sorted(x) == [1, 2] and {len(y) for y in x.values()} == {128} for x in c["coms"].values()) and c["coms"][B["i"]] == B["coms"] and s.net.fits(B["kind"], B["sets"], c["ct"], B["sid"]))
        s.pairs(B, p["kem"])
        B |= dict(list=c["coms"], ct=c["ct"])
        out = s.echo(B, "toss-1", B["rnd"][1], B["all"])
        if B["kind"] == 5:
            return out
        B["wm"] = np.rint(gen(B["early"], "wide").normal(0, 2**36.865, 1280)).astype(np.int64)
        zero = B["cells"][3:3 + NK] if B["kind"] == 1 else B["cells"][:NK], B["wm"] % Q
        f = lambda j: [(z + sum(mul(words(m, len(z), B["early"], "deal", m, k), j**k) if m == P else words(m, len(z), B["early"], "deal", m, k) * j**k for k in range(1, B["to"]["T"]))) % m for z, m in zip(zero, (P, Q))]
        B["point"] = f(B["i"]) if B["kind"] == 1 else None
        return out | dict(dealt={l: [(x + y) % m for x, y, m in zip(f(l % 128), s.lock(B, B["i"], l), (P, Q))] for l in B["all"] if l != B["i"] and (l > 128 or B["kind"] == 1)})

    def new_joint(s, B, c, p): s.take(B, (), ["kem"]); s.pairs(B, p["kem"]); return s.echo(B, "toss-1", b"", B["all"])

    def points(s, B, dealt):
        s.holds(sorted(dealt) == [l for l in B["S"] if l != B["i"]] and all(vec(x, NK) and vec(y, 1280, Q) for x, y in dealt.values()))
        own = B.get("point") or [0, 0]
        B["point"] = [(own[k] + sum(x[k] - s.lock(B, l, B["i"])[k] for l, x in dealt.items())) % m for k, m in enumerate((P, Q))]

    def new_multiply(s, B, c, p): s.take(B, ["opens"], ["dealt"], ("toss-1", "opens", B["all"], "toss_1")); s.points(B, p["dealt"]); return {}

    def total(s, B, k, opens):
        got = [opened(B["sid"], l, k, opens[l], B["list"][l][k]) for l in B["S"]]
        s.holds(s.corrupt or all(ok for ok, _ in got))
        return sum(int.from_bytes(x, "little") for _, x in got) % 2**512

    def on_multiply(s, B, c, p):
        s.take(B, ["opens"], ["dealt"] * (B["kind"] == 1), ("toss-1", "opens", B["all"], "toss_1"))
        B["coin"] = B["sid"], s.total(B, 1, c["opens"])
        B["kind"] == 1 and s.points(B, p["dealt"])
        if B["first"] == "u":
            s.net.ready.add((B["own"], B["ct"]))
            return {}
        T, X = len(B["S"]), s.net.term(B["kind"], B["sets"], B["ct"], B["rank"], len(B["S"]))
        B["mask"] = (X + B["mask"]) % P
        return dict(cy=T * (X + (B["rank"] == 0) * (Q1 // (2 * T))) // Q1, ps=s.pad(B, B["mask"][len(X) - layout(B["kind"], B["sets"])[2]:], "prep", 3, B["dg"]))

    def sums(s, B, c, p):
        """The reply to round 3, or to a round of the program."""
        if "run" not in B:
            s.take(B, ["sum"], ["handed"])
            n, sq, T = len(B["mask"]), layout(B["kind"], B["sets"])[2], len(B["S"])
            mine = np.flatnonzero(holder(n - sq, T) == B["rank"])
            s.holds(vec(c["sum"], sq) and vec(p["handed"], len(mine), P if B["first"] == "u" else T))
            made = B["mask"].copy()
            made[mine] = (made[mine] + (p["handed"] if B["first"] == "u" else -mul(p["handed"], Q1))) % P
            made[n - sq:] = 0
            B |= dict(run=Program(B["kind"], B["sets"], B["cells"], made, int(B["rank"] == 0)), left=list(Program.ROUNDS[B["kind"]]))
            if sq:
                B["got"][1], B["pub"]["inv"] = c["sum"], roots(c["sum"].tobytes())
                s.holds(B["pub"]["inv"].all())
                B["pub"] |= dict(signs=signs(*s.newest(B, "coin of the own session", "coin")["coin"], s.forms("direction in the stream")), slices=np.arange(NA))
            return
        s.take(B, ["sum"])
        s.holds(vec(c["sum"], sum(B["sent"].values())))
        B["got"] |= dict(zip(B["sent"], np.split(c["sum"], np.cumsum(list(B["sent"].values()))[:-1])))
        if 23 in B["sent"]:
            bits = B["got"][23].reshape(NA, 2)
            s.need(C7_on_bits=bool((bits < 2).all()))
            B["pub"]["use"] = {a: int(bits[a, 0] != 1) for a in range(NA) if bits[a].any() or not s.forms("void attempts are dropped")}

    def on_program(s, B, c, p):
        s.sums(B, c, p)
        out = {e: B["run"].entry(e, B["pub"], B["got"]) for e in B["left"].pop(0)}
        B["sent"] = {e: len(x) for e, x in out.items()}
        return dict(sum=s.pad(B, np.concatenate(list(out.values())), "prep", B["at"] + 1, B["dg"]))

    def ahead(s, B):
        """Without its rule the last echo leaves one round early, on the digest of that round, and all parties test it on this digest."""
        if s.forms("the last echo waits for the check"):
            return {}
        B["ahead"] = B["dg"]
        return dict(last={l: s.tag(B, "final", B["i"], l, b"") for l in B["S"] if l != B["i"]})

    def on_toss(s, B, c, p): s.sums(B, c, p); return s.echo(B, "toss-2", B["rnd"][2], B["S"]) | s.ahead(B)
    def new_toss(s, B, c, p): return s.passive(B, c, p) | s.ahead(B)

    def on_check(s, B, c, p):
        s.take(B, ["opens"], (), ("toss-2", "opens", B["S"], "toss_2"))
        B["seed"] = s.total(B, 2, c["opens"])
        skip = tuple(e for e in B["got"] if e in (9, 13, 17, 19, 20, 23, 25, 27) and not s.forms("entry %d is weighed" % e))
        s.need(the_final_check=s.net.check(B, lane(B["sid"], B["seed"], B["got"]), skip))
        return s.echo(B, "final", b"", B["S"])

    def new_check(s, B, c, p): s.take(B, ()); return s.echo(B, "final", b"", B["S"])

    def on_load(s, B, c, p):
        """C4 on the last echo is the pass."""
        s.take(B, (), (), ("final", None, B["all"], "the_last_echo"))
        B["kept"] = k = copy.deepcopy(B["run"].kept(B["kind"], B["pub"], B["got"]))
        for name in ("cells", "mask", "run", "early", "st", "rnd", "piece"):
            del B[name]
        if B["kind"] == 1:
            return dict(sum=s.pad(B, np.r_[k["s1"] - B.pop("wm"), k["sd"]], "load", B["dg"]))
        sh = B["share"] if s.forms("the share that C1 read") else list(s.disk["shares"].values())[-1]
        out = [mul(lagrange(B["S"], B["i"], P), sh["sh"]) - k["M"]]
        if B["kind"] == 3:
            return dict(sum=s.pad(B, np.r_[out[0], k["s1"] - B.pop("wm")], "load", B["dg"]))
        K, row = public(sh["rho"], sh["t"].tobytes()), s.newest(B, "scales of the own block", "row")["pub"]["row"]
        zero = s.pad(B, np.zeros((len(k["A"]), DIM), np.int64), "nonce-pad", B["dg"])
        for z, (a, A) in zip(zero, k["A"].items()):
            A["y"], w = K.lift((A.pop("x") + z) % P, gen(B["dither"], a, B["dg"]), row)
            A["ypub"], A["wpub"] = K.bare(A.pop("xpub"), row)
            out.append(w - A["mw"])
            s.net.truth[B["sid"], B["i"], a], s.net.truth["scale", B["sid"], B["i"]] = A["y"], row["g1"]
        B["s1"] = s.pad(B, lagrange(B["S"], B["i"], Q) * sh["sq"] % Q, "share", B["dg"], m=Q)
        return dict(sum=s.pad(B, np.concatenate(out), "load", B["dg"]))

    def on_commit(s, B, c, p):
        """AssertZero on the key rows."""
        s.take(B, ["sum"])
        k = B["kept"]
        s.holds(vec(c["sum"], NK + (1280 if B["kind"] == 3 else 768 * len(k["A"]))))
        B["D"] = D = c["sum"][:NK]
        d, dk, dd = D[:2946].reshape(982, 3), D[2946:2949], D[2949:].reshape(982, 3)
        for n, A in enumerate(k["A"].values()):
            A["dw"] = c["sum"][NK + 768 * n:][:768]
        x = sum(fmul(fmul(Y[l], dk), k["Mk"][:, l]) + fmul(fmul(Y[l], d), k["Mk"][:, 3 + l]) + fmul(Y[l], k["Mk"][:, 6 + l]) for l in range(3)) + fmul((fmul(dk, d) - dd) % P, k["kD"])
        B["x"] = s.pad(B, x.sum(0) % P, "check", B["dg"]).tobytes()
        B["r"] = prf(B["check"], B["dg"], B["x"], size=64)
        return s.echo(B, "load-commit", commit(B["sid"], B["i"], "load", B["r"], B["x"]), B["S"]) | ({} if s.forms("the check share waits") else dict(early=B["x"]))

    def on_open(s, B, c, p):
        s.take(B, ["values"], (), ("load-commit", "values", B["S"], "the_committed_check"))
        s.holds({len(x) for x in c["values"].values()} == {88})
        B["list"] = c["values"]
        return s.echo(B, "load-open", B["r"], B["S"])

    def on_ready(s, B, c, p):
        s.take(B, ["values"], (), ("load-open", "values", B["S"], "the_opened_check"))
        got = [opened(B["sid"], l, "load", c["values"][l], B["list"][l]) for l in B["S"]]
        s.need(C5_on_the_check=all(ok for ok, _ in got), C6=not (sum(np.frombuffer(x, np.int64) % P for _, x in got) % P).any())
        if B["kind"] == 3:
            s.mem.pop(B["sid"])
            return s.echo(B, "crs-seed", B["seed"], [l for l in B["all"] if l > 128])
        B |= dict(spent=set(), names=set(), A=B["kept"]["A"])
        return {}

    def store(s, B, rho, t, sh, dq, seed):
        d, key, to = s.disk, H("key", rho, t), B["to"]
        s.need(one_key_at_the_store=not (d["shares"] if B["kind"] == 1 else d["key"] != key))
        s.holds(d["top"].get(key, 0) <= to["order"] and d["dk"])
        mates = [l for l in B["all"] if l > 128 or B["kind"] == 1]
        d["key"] = key
        d["shares"][B["dg"]] = B["wrote"] = dict(name=B["dg"], com=to, rho=rho, t=t, seed=seed, sh=(B["point"][0] + sh) % P, sq=(B["point"][1] + dq) % Q,
                                                 keys={l % 128: prf(B["keys"][l], "stored", min(l, B["i"]), max(l, B["i"]), B["sid"]) for l in mates if l != B["i"]})
        B["mates"] = mates
        return s.echo(B, "stored", b"", mates)

    def on_seed(s, B, c, p):
        """The two calls of Reveal are one ideal test: the seed is true, and the engine gives t and the test bits."""
        s.take(B, ["sum"])
        s.holds(vec(c["sum"], 1284))
        x, z, _, note = s.net.run(1, B["sets"], B["ct"])
        s.holds(s.corrupt or (x[-4:] == c["sum"][-4:]).all())
        rho, key = flow(32, "rho", c["sum"][-4:]), centre(note["s"], P)
        t = (Matrix(expand_a(rho)).times(key[:1280]) + key[1280:DIM]) % Q
        s.holds(key[DIM] <= 181888 and (key[DIM + 1:DIM + 128] ** 2).sum() <= 3184000000)
        s.net.truth["key", H("key", rho, t)] = key
        return s.store(B, rho, t, B["got"][27], centre(c["sum"][:1280], P), B["seed"])

    def new_commit(s, B, c, p):
        s.take(B, ["sum"])
        s.holds(vec(c["sum"], NK + 1280))
        B["D"] = c["sum"]
        return {}

    def new_store(s, B, c, p):
        s.take(B, ["seeds"], (), ("crs-seed", "seeds", B["S"], "the_seed"))
        s.need(equal_seeds=len(set(c["seeds"].values())) == 1)
        D = B["D"]
        return s.store(B, *B["told"], D[:NK], centre((D[NK:] + D[:1280]) % P, P), c["seeds"][B["S"][0]])

    def on_mark(s, B, c, p):
        B["in"] = B["in"][:2] + (b"last", set())
        s.take(B, (), (), ("stored", None, B["mates"], "the_echo_after_storing"))
        s.disk["marks"].add(keyfile(B["wrote"]))
        s.mem.pop(B["sid"])
        return {}

    # A request, named by its sid and least attempt, which no other request has.
    def again(s, B):
        if B["part"] is None or B["copy"] is not None:
            return B["copy"]
        file = s.disk["files"].get(B["part"])
        s.holds(file is not None and len(file) == LENGTH)
        s.need(hash_again=H("basis", file) == B["part"])
        return file

    @step("sid", "attempts", "msg")
    def one(s, sid, attempts, msg):
        B = s.mem.get(sid)
        s.holds(B and "spent" in B and attempts and rising(attempts) and all(a in B["A"] for a in attempts))
        s.need(unspent=not B["spent"] & set(attempts), framed=framed(msg) or msg == keyfile(B["share"]) or msg in s.disk["marks"] and not s.forms("the key file of the block's share"), the_mark=framed(msg) or msg != keyfile(B["share"]) or msg in s.disk["marks"])
        s.holds(s.corrupt or attempts[0] not in B["names"])
        file = s.again(B) if s.forms("read at the request") else None
        s.spend("consent_to_sign", ("sign", keyfile(B["share"]), sid, msg))
        B["spent"] |= set(attempts)
        B["names"].add(attempts[0])
        K = public(B["share"]["rho"], B["share"]["t"].tobytes())
        R = s.R[sid, attempts[0]] = dict(at=2, B=B, file=file, mu=K.mu(msg), dg=H("sign", B["dg"], attempts, msg), A=[dict(B["A"][a], a=a) for a in attempts])
        return s.send(R, 1, [A["mw"] + A["dw"] * (B["rank"] == 0) for A in R["A"]])

    def send(s, R, n, xs): return s.pad(R["B"], np.array(xs, np.int64), "online", n, R["dg"])

    @step("rid", "x")
    def online(s, rid, x):
        """The request is taken out, so that a failed test ends it."""
        R = s.R.pop(rid, None)
        s.holds(R and isinstance(x, np.ndarray) and x.shape == (len(R["A"]), {2: 768, 3: 1, 4: 3}[R["at"]]) and vec(x.ravel(), x.size))
        B, n, out = R["B"], R["at"], []
        K, row = public(B["share"]["rho"], B["share"]["t"].tobytes()), B["pub"]["row"]
        R |= dict(at=n + 1, dg=H("view", R["dg"], x))
        if n == 2:
            file = R["file"] if s.forms("read at the request") else s.again(B)
            for A, w in zip(R["A"], x):
                A["W"], A["x"] = w, K.pick(R["mu"], w, A["wpub"], file)
            R["dg"] = H("pick", R["dg"], [A["x"] and (A["x"]["k"], A["x"]["ct"]) for A in R["A"]])
            R["A"] = [A for A in R["A"] if A["x"]]
            for A in R["A"]:
                A["f"], A["y0"] = factors(K, A["x"], row, B["D"])
                out.append([(dot(A["f"], A["test"]) + A["y0"] * (B["rank"] == 0)) % P])
        for A, y in zip(R["A"], x) if n == 3 else ():
            d = A["Mc"][K.admitted(int(y[0]), row)].sum(0) - A["Dc"] - A["phi"]
            if s.forms("digit rows in the check"):
                d += (fmul(Y, A["Mw"].reshape(-1, 3, 3)).sum(1) - fmul((A["W"] - A["dw"]).reshape(-1, 3) % P, A["Dw"])).sum(0)
            if s.forms("the test row in the check"):
                d += mul(A["f"][:, None], A["Mt"]).sum(0) - mul(int(y[0]) - A["y0"], A["D"])
            out.append(d % P)
        for A, y in zip(R["A"], x) if n == 4 else ():
            out.append(((A["y"] + K.times(A["x"]["c"], B["s1"])) % Q + cover((A["Mr"] + mul(ext(y)[:, None], A["Dr"])) % P)).astype(np.int64) % P)
        if n == 4 and s.forms("round 4 erases the attempt"):                    # the attempts go from the block, and so does each other request that holds one
            gone = {A["a"] for A in R["A"]}
            [B["A"].pop(a, None) for a in gone]
            s.R = {k: X for k, X in s.R.items() if X["B"] is not B or not gone & {A["a"] for A in X["A"]}}
        if out and n < 4:
            s.R[rid] = R
        return s.send(R, n, out) if out else []
