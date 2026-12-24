"""Plays of rime_earned_inputs.py on the credit. Unless a play names another key or set, party 0 is honest, the four others cheat, a session opens K = 8 attempts, and a response costs D = 8."""
from _inputs_kit import H
from _rime_earned_lead import Run, approve, signed
from _rime_earned_public import key

A, B = key(11), key(11, 1)


def group(n, k, more=(), honest=(0,), S=None, msg=b"m", **how):
    P = [n.start(i, [k, *more], i not in honest, **(how if i in honest else {})) for i in S or range(k.row.T)]
    approve(P, k, msg)
    return P


def session(n, P, k, msg=b"m", **who):
    x = Run(n, P, k, **who)
    x.ahead() and x.reveal(msg) and x.sign()
    return x


def take(x, most=9, size=1, at=0, **more):
    """Asks the process at this place for its flagged attempts, and gives the last reply."""
    p, out, x.n.caller = x.P[at], None, x.who
    left = [j for j in x.flags.get(p.i, []) if (p.i, j) not in x.got]
    for a in range(0, min(len(left), most * size), size):
        out = p.respond(cm=x.cms[at][0], js=left[a:a + size], **more)
        x.got.update({(p.i, j): out for j in left[a:a + size] if isinstance(out, dict)})
    return out


def earn(n, p, k, good=True, who="lead", **more):
    """Commit and Open at one party, on a list that the coordinator makes up."""
    x = Run(n, [p], k, who=who)
    return x.commit() and p.open(cm=x.cms[0][0], list=[x.cms[0] if good else (b"", b"")] * k.row.T, total=x.total, fd=x.fd, **more)


def plain(before=lambda n, P: None, size=1, how=(), k=A, count=1, **more):
    def play(n):
        P = group(n, k, [B], **dict(how))
        before(n, P)
        for _ in range(count):
            take(session(n, P, k), size=size, **more)
        return n.over(0, k)
    return play


def opened(times=1, **more):
    def play(n):
        x = Run(n, group(n, A), A)
        x.commit() and all(x.open({0: more}) for _ in range(times)) and x.steer() and x.refine() and x.reveal(b"m") and x.sign()
        take(x)
        return n.over(0, A)
    return play


def second(parent):
    def play(n):
        P = group(n, A)
        x = session(n, P, A)
        y = session(n, [n.start(0, [A], parent=P[0] if parent else None)] + P[1:], A)
        take(x), take(y)
        return n.over(0, A)
    return play


def race(at_open):
    def play(n):
        P = group(n, A)
        x, y = session(n, P, A), Run(n, P, A)
        y.commit()
        n.between = (lambda: take(x, 1)) if at_open else None
        y.open(), y.steer(), y.refine(), y.reveal(b"m"), y.sign()
        if not at_open:
            take(x, 1)
            n.between = lambda: take(x, 1)
        take(y), take(x)
        return n.over(0, A)
    return play


def copied(n):
    """The credit is read at its height, spent, and set to the value read."""
    P = group(n, A)
    xs = [session(n, P, A) for _ in range(6)]
    saved = P[0].credit[A.gid, "lead"]
    [take(x) for x in xs]
    P[0].credit[A.gid, "lead"], n.copies = saved, 1
    [take(x) for x in xs]
    return n.over(0, A)


def back(expire):
    def play(n):
        P = group(n, A)
        x = session(n, P, A)
        take(x, 1)
        y = session(n, P, A)
        P[0].expire(cm=x.cms[0][0]) if expire else P[0].respond(cm=x.cms[0][0], js=[])
        take(y)
        return n.over(0, A)
    return play


def five(n):
    k = key(16)
    P = group(n, k)
    for _ in range(4):
        take(session(n, P, k))
    return max(sum(x[0] == tk for x in n.given(0, k)) for tk in n.log) > 4


def other_row(named):
    """The recovery data hold a description that names a row with D = 1, under the true identifier or under its own."""
    def play(n):
        desc = dict(A.desc, row=12)
        k = A.under(desc, A.gid if named else H("gid", desc, A.pk))
        change = dict(desc=desc, **(dict(gid=A.gid) if named else {}))
        P = [n.start(i, [A], i > 0, change=change) for i in range(5)]
        approve(P, A, b"m")
        take(session(n, P, k))
        return n.over(0, A)
    return play


def foreign():
    """A key on a row of the counted form, whose description carries the byte of this form."""
    k = key(13, 1)
    desc = dict(k.desc, form="earned")
    return k.under(desc, H("gid", desc, k.pk))


def waited(reply):
    """After a wait the coordinator opens a session and sends the same request again. The reply to it is the event."""
    def play(n):
        P = group(n, A)
        x = session(n, P, A)
        first = take(x, 2)
        earn(n, P[0], A)
        return first == "wait" and take(x, 1) == reply
    return play


def tally(): return dict.fromkeys(("attempts", "bytes", "live", "waits", "asked"), 0)


def tried(n, P, k, other=lambda: None, before=lambda: None):
    """An honest coordinator runs up to 24 sessions for one signature. The move other follows each session that it opens, and the move before comes ahead of each session that it reveals.
    Gives the signature or None, and the number of its requests to which the first process replied wait twice, which ends a session."""
    waits, reply, aside, spare = [], P[0].respond, [], []

    def respond(**msg):
        out = reply(**msg)
        if isinstance(out, str) and not aside:
            waits.append(H(msg))
        return out

    def apart(move): aside.append(1), move(), aside.clear()
    P[0].respond = respond
    for _ in range(24):
        apart(before)
        if sig := signed(n, P, k, b"new", tally(), spare, 1, lambda: apart(other)):
            break
    return sig, len(waits) - len(set(waits))


def stalled(n, P, k, *moves):
    """No signature in 24 sessions, with a session ended at a second wait, and no count over its bound."""
    sig, twice = tried(n, P, k, *moves)
    return sig is None and twice > 0 and not n.over(P[0].i, k)


def hindered(move, **world):
    """Three honest parties sign at 3 of 5 (K = 2, D = 3), and this move reaches party 2 after each session that they open."""
    def play(n):
        k = key(2)
        n.__dict__.update(world)
        P = [n.start(i, [k]) for i in (2, 3, 4)]
        return stalled(n, P, k, lambda: move(n, P[0], k))
    return play


def turns(n):
    """An honest coordinator serves two jobs in turn on one account, at 3 of 5 (K = 2, D = 3): a signature of parties 0, 1 and 2, of which 0 and 1 cheat, and one session of three honest parties.
    The cheaters count the credit of party 2 from its replies. They flag no more attempts than it can pay, and spoil each sum of responses until its next response leaves the credit at 0."""
    k = key(2)
    P = [n.start(i, [k]) for i in (2, 3, 4)]
    C, r, credit, spare, jobs = [n.start(i, [k], True) for i in (0, 1)] + P[:1], k.row, [0], [], []
    opens, pays, flags, answers = P[0].open, P[0].respond, C[0].sign, C[0].respond

    def counted(step, change):
        def run(**msg):
            out = step(**msg)
            if out is not None and not isinstance(out, str):
                credit[0] = min(r.cap, credit[0] + change)
            return out
        return run
    P[0].open, P[0].respond = counted(opens, r.K), counted(pays, -r.D)
    C[0].sign = lambda **msg: flags(**msg)[:credit[0] // r.D]
    C[0].respond = lambda **msg: {j: (z + 2 ** 17 * (credit[0] != r.D)) % 2 ** 20 for j, z in answers(**msg).items()}
    return stalled(n, P, k, lambda: None, lambda: jobs.append(signed(n, C, k, b"job %d" % len(jobs), tally(), spare, 400))) and all(jobs)


def again(n, p, k): return p.recover(**n.data(p.i, k))
def names(n, p, k): return [earn(n, p, k, who="name %d" % a, S=(2, 3, 4)) for a in range(4)]


def false_wait(stock):
    """A cheater always replies wait. In one session the honest party opens more than the rule allows, or over many its states pile up."""
    def play(n):
        k = key(2) if stock else A
        P = group(n, k, [], (2,), (0, 1, 2)) if stock else group(n, k)
        P[1].respond = lambda **msg: "wait"
        signed(n, P, k, b"m", tally(), [], 12 if stock else 1, stock=3)
        return len(P[2].states) > 3 if stock else n.opened(0, k) > 2 * k.row.K
    return play


def erased(n):
    """Another account sends Expire on a state that waits."""
    P = group(n, A)
    x = session(n, P, A)
    first, n.caller = take(x, 2), "thief"
    P[0].expire(cm=x.cms[0][0])
    earn(n, P[0], A)
    return first == "wait" and take(x, 1) is None


def on_sets(sets, asked, event, number=17, **world):
    """Sessions of party 2 on these sets, under a description with this list. Parties 0 and 1 cheat, and the event reads the sets on which party 2 tested."""
    def play(n):
        k = key(number, 0, sets)
        n.__dict__.update(world)
        P = {i: n.start(i, [k], i < 2) for i in range(5)}
        approve(P.values(), k, b"m")
        if k.gid in P[2].keys:
            for S in asked:
                session(n, [P[i] for i in S], k)
        return event(n, {x[3] for x in n.tests if n.log[x[0]]["i"] == 2})
    return play


def starved(claim=None, **more):
    """Three honest parties sign at 3 of 5 (K = 2, D = 3). After each session that they open, two cheaters ask party 2 for responses on a message that it once approved, until it replies wait."""
    def play(n):
        k = key(2)
        P, C = [n.start(i, [k]) for i in (2, 3, 4)], [n.start(i, [k], True) for i in (0, 1)]
        C, stock = C + P[:1], []
        approve(C, k, b"old")

        def spend():
            while not stock or take(stock[-1], 1, at=2, **more) != "wait":
                if not stock or len(stock[-1].got) == len(stock[-1].flags[2]):
                    stock.append(session(n, C, k, b"old", who="thief", claim=claim))
        return stalled(n, P, k, spend)
    return play


def stocked(n):
    """An honest coordinator keeps twelve spare sessions past Refine with a cheater, and turns to three honest parties. The cheater has read the replies to Refine, and sends Reveal, Sign and Respond itself.
    The event: a session ends at a second wait, and no signature comes before the cheater has taken each flagged attempt of the stock."""
    k = key(2)
    P = [n.start(i, [k]) for i in (2, 3, 4)]
    C = [n.start(0, [k], True)] + P[:2]
    approve(C, k, b"new")
    stock = [Run(n, C, k) for _ in range(12)]
    for x in stock:
        x.ahead()
    for x in stock:
        x.who = "thief"
        x.reveal(b"new") and x.sign()
    sig, twice = tried(n, P, k, lambda: [take(x, at=1) for x in stock])
    return twice > 0 and (sig is None or all(len(x.got) == len(x.flags[2]) for x in stock)) and not n.over(2, k)


def accounts(n):
    """Sessions under three accounts, and requests that name each of them."""
    P = group(n, A)
    xs = [session(n, P, A, who=a, claim=b) for a, b in ("ab", "bc", "ca")]
    [take(x, account=a) for a in "abc" for x in xs]
    return n.over(0, A)


def cost(n, step, reply, k=A, most=1):
    """Party 1 changes its replies to this step, in sessions of an honest coordinator among the first T parties. Gives the signature, the attempts that party 0 opened and the responses that it paid for."""
    P = group(n, k)
    true = getattr(P[1], step)
    setattr(P[1], step, lambda **msg: reply(true(**msg)))
    return signed(n, P, k, b"m", tally(), [], most), n.opened(0, k), len(n.given(0, k))


def limits():
    """Moves that no rule stops. Each play must work under all rules."""
    spoilt = lambda step, reply, k: lambda n: cost(n, step, reply, k, 12)[0] is None and cost(type(n)(), step, lambda out: out, k, 12)[0] is not None
    return [("a false wait makes the coordinator open one more session (D / K = 1), and a second one ends the session", lambda n: cost(n, "respond", lambda out: "wait") == (None, 2 * A.row.K, 1)),
            ("a signer that flags and stays silent costs the honest party one paid response, and no signature comes", lambda n: cost(n, "respond", lambda out: None) == (None, A.row.K, 1)),
            ("flags of zero spoil twelve sessions at 5 of 5, where true flags sign", spoilt("sign", lambda out: [], A)),
            ("false responses under masks spoil twelve sessions at 3 of 5, where true ones sign", spoilt("respond", lambda out: {j: (z + 2 ** 17) % 2 ** 20 for j, z in out.items()}, key(14)))]


def rows():
    three = ((0, 1, 2), (0, 2, 3), (1, 2, 4))
    many = lambda f: lambda n, P: [f(n, P[0]) for _ in range(3)]
    table = [("credit", "(E1) the test of the credit: a count over its bound", [plain()]),
             ("pay", "the act takes nD off: the same", [plain()]),
             ("zero at start", "the credit is 0 at Recover: the same", [plain()]),
             ("K from the row", "K is read from the row: the same", [opened(k=32)]),
             ("D from the row", "D is read from the row: the same", [plain(d=1)]),
             ("form n", "n is the length of the list: the same", [plain(size=2, n=1)]),
             ("rise at Open only", "Commit gives no credit: the same", [plain(many(lambda n, p: p.commit(gid=A.gid)))]),
             ("rise last", "a refused Open gives no credit: the same", [plain(many(lambda n, p: earn(n, p, A, False)))]),
             ("open once", "(V11) Open comes once: the same", [opened(3)]),
             ("per key", "one credit for each key: the same", [plain(many(lambda n, p: earn(n, p, B)))]),
             ("credit of the state", "Respond reads the credit of the state's gid: the same", [plain(many(lambda n, p: earn(n, p, B)), gid=B.gid)]),
             ("credit of the state", "Open raises the credit of the state's gid: the same", [plain(many(lambda n, p: earn(n, p, B, gid=A.gid)))]),
             ("per process", "a new process takes no credit from a running one: the same", [second(True)]),
             ("never loaded", "the credit is not written or loaded: the same", [second(False)]),
             ("one act at Respond", "test and change are one act at Respond: the same", [race(False)]),
             ("one act at Open", "the rise is one act: the same", [race(True)]),
             ("cap", "the ceiling C: a count over the bound for one copied credit", [copied]),
             ("expire", "Expire gives nothing back: a count over its bound", [back(True)]),
             ("failed check", "a failed check gives nothing back: the same", [back(False)]),
             ("form, list of rows", "the suite byte and the list of rows, together, on a key of the counted form under this form: a count over Q", [plain(k=key(13), count=2)]),
             ("form, list of rows", "the same, on a key of this form under the counted form: a count over its bound", [plain(how=dict(form="counts"))]),
             ("list of rows", "the list of rows, on a row of the counted form under the byte of this form: a count over Q", [plain(k=foreign(), count=2)]),
             ("stored description, form gid", "the data hold the stored description, and gid is formed from it, together: the same, on another row", [other_row(True)]),
             ("stored description, certs, mac, approval names gid", "the stored description, certifications, the mac and the gid of an approval, together: the same", [other_row(False)]),
             ("four", "four responses for a state: a fifth leaves", [five]),
             ("wait is not stored", "a wait is not a stored reply: three honest signers stall, beside a second job on the account", [turns]),
             ("wait keeps the state", "a wait leaves the state: flagged attempts are lost", [waited(None)]),
             ("per account", "one credit for each account: three honest signers stall", [starved()]),
             ("kept account", "Respond reads the account of the state: the same", [starved(account="lead")]),
             ("account from the transport", "the transport names the account: the same", [starved("lead")]),
             ("account at each step", "a request on a state comes from its account: they wait while a stock of spare sessions lasts", [stocked]),
             ("recover once", "a process recovers a key once (a host that recovers again): three honest signers stall", [hindered(again)]),
             ("accounts in use", "no credit is forgotten (a host that keeps four, beside four other accounts): the same", [hindered(names, room=4)]),
             ("account at Expire", "Expire comes from the account of the state: flagged attempts are lost", [erased]),
             ("one wait", "a second wait ends the session: sessions open at each wait (cut at ten)", [false_wait(False)]),
             ("bounded stock", "the coordinator bounds its stock: states pile up (cut at twelve sessions)", [false_wait(True)]),
             ("list of sets", "the list of sets is tested: tests on more rests than the row bears", [on_sets(three, three, lambda n, met: len(met) > 2)]),
             ("listed", "the set is listed: a test on a rest that no check read", [on_sets(three[:2], three[2:], lambda n, met: met)]),
             ("set approval", "the application approves the set: draws for another set", [on_sets(None, three[:1], lambda n, met: n.unasked, 14, denied={three[0]})])]
    idle = [("form", "the suite byte alone", [plain(k=key(13), count=2), plain(how=dict(form="counts"))]), ("certs", "certifications alone", [other_row(False)]),
            ("form gid", "a formed gid alone", [other_row(True)]), ("certs, approval names gid", "certifications and the gid of an approval, beside the stored description and the mac", [other_row(False)]),
            ("stored description, certs, approval names gid", "these two and the stored description, beside the mac", [other_row(False)]), ("certs, mac, approval names gid", "these two and the mac, beside the stored description", [other_row(False)]),
            ("stored description, certs, mac", "the stored description, certifications and the mac, beside the gid of an approval", [other_row(False)]), ("stored description, mac, approval names gid", "the other three, beside certifications", [other_row(False)]),
            ("stored description", "the stored description alone", [other_row(True), other_row(False)]),
            ("list of sets", "the test of the list, for a test on a set that is not listed", [on_sets(None, three[:1], lambda n, met: met), on_sets(three[:2] + ((1, 2, 3),), three[2:], lambda n, met: met), on_sets(((0, 2, 2), (2, 1, 0)), ((0, 1, 2),), lambda n, met: met)]),
            ("per account, kept account, account from the transport, account at each step", "the four rules on accounts, for counts", [accounts]),
            ("credit first", "(E1) before the other tests", [plain(), waited("wait"), waited(None)])]
    return table, idle
