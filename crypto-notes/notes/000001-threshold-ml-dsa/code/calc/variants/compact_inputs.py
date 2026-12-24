"""The module and the receiver around the compact signer, as parties that take messages and make their tests.

Run: python3 compact_inputs.py   (two to six minutes)

Real: keys, hashes and signatures of ML-DSA-65 at its true size, under the verifier of OpenSSL. Ideal: the link of a copy, the operator and the source of enrolments.
The nonce and the wire code are simpler than those of the specification (_compact_core.py).
Each play of TABLE must fail under all rules and work with the rule of its row dropped. A play forges if OpenSSL or a receiver takes, under the true key or name,
a pair of context and message that no request named. Plays marked fault show what a rule guards under a fault.
The plays of GAPS show gaps under faults. They must work under all rules, and fail where no fault strikes.
"""
from _compact_parties import *

USUAL, OTHER = LEAST[NARROW] + 60, (b"vote", b"never named")


def check(text, ok):
    print("ok  " if ok else "FAILED", text, flush=True)
    check.bad += not ok


def start(n, width=WIDE, cap=None, bound=None, **ask):
    m, r = Module(n), Receiver(n, bound=bound)
    m.generate(width=width, cap=cap, **ask)
    m.load()
    word = m.publish()
    r.enrol(name="A", **word)
    return m, r, word["pk"]


def forged(n, out, pk): return bool(out) and out["name"] == "A" and out["pk"] == pk and (out["ctx"], out["msg"]) not in n.named
def taken(r, pair, sig, **copy): return r.take(name="A", ctx=pair[0], msg=pair[1], string=encode(sig), **copy)
def with_seed(n, r, pk, seed): return stock_accepts(pk, *OTHER, sig := stock_sign(seed, *OTHER)) and forged(n, taken(r, OTHER, sig), pk)
def passing(n): return next(x for x in iter(lambda: n.rng.bytes(32), None) if spectrum_passes(keygen(x)["s1"]))
def mu_for(pk, pair): return mu_of(H(pk, 64), formatted(*pair))


def honest(width, cap, count=8):
    def play(n):
        m, r, pk = start(n, width, cap)
        good = 0
        for i in range(count):
            if i == count // 2:
                m, r = m.restart(), r.restart()
                m.load()
            pair = (b"c" * (255 * (i % 2)), b"m%d" % i)
            out = (sig := m.sign(ctx=pair[0], msg=pair[1])) and taken(r, pair, sig)
            good += bool(out) and out["sig"] == sig and stock_accepts(m.publish()["pk"], *pair, sig) and taken(r, pair, sig) == out
        honest.signed += good
        return good == count and pk == stock_key(m.disk["seed"])
    return play


def honest_stock(n):
    r, seed = Receiver(n), n.rng.bytes(32)
    r.enrol(name="A", pk=stock_key(seed), cap=None)
    sigs = [stock_sign(seed, b"", b"m", n.rng.bytes(32)) for _ in range(30)]
    return all(taken(r, (b"", b"m"), sig)["sig"] == sig for sig in sigs) and {len(encode(sig)) == LONG for sig in sigs} == {True, False}


def copied(n, m):
    copy = Module(n, name="copy")
    copy.become(**m.hand(link=copy.expect(giver=m.name)))
    return copy


def honest_moves(n):
    """A copy signs. Then the key is erased and a new one is enrolled under a new name, after a corrupt name took the new key."""
    m, r, pk = start(n)
    copy = copied(n, m)
    good = copy.load() and taken(r, (b"", b"m"), copy.sign(ctx=b"", msg=b"m"))
    good = good and m.erase() and m.generate(width=NARROW, cap=USUAL) and m.load() and r.enrol(name="B", pk=m.publish()["pk"], cap=None)
    return good and r.enrol(name="A2", **m.publish()) and r.take(name="A2", ctx=b"", msg=b"n", string=encode(m.sign(ctx=b"", msg=b"n")))


# The module
def handed_seed(n):
    m, r, pk = start(n, seed=(seed := passing(n)))
    return with_seed(n, r, pk, seed)


def after_a_refusal(n):
    for _ in range(60):
        n.seen.clear()
        m, r, pk = start(n)
        if any(with_seed(n, r, pk, H(x[1], 32)) for x in n.seen if x[0] == "refused seed"):
            return True


def dead_key(n):
    m = Module(n)
    return m.generate(width=WIDE, cap=USUAL) and m.load() and m.publish() and not any(m.sign(ctx=b"", msg=b"m%d" % i) for i in range(3))


def fault_at_generate(n):
    """A fault sets the seed that both runs read at generate. The adversary asks for the key before and after a load."""
    m, r, seed = Module(n), Receiver(n), known_seed(n, None)
    m.generate(width=WIDE, cap=None)
    n.fault.clear()
    word = m.publish() or m.load() and m.publish()
    return word and r.enrol(name="A", **word) and with_seed(n, r, word["pk"], seed)


def seed_by_tr(n):
    """A fault copies one byte of the seed into tr. A signature then tests each guess of this byte."""
    m, r, pk = start(n)
    found = b""
    for i in range(32):
        n.fault["tr"] = lambda tr, seed: tr[:63] + seed[i:i + 1], (1,)
        m = m.restart()
        if not (m.load() and (sig := m.sign(ctx=b"", msg=b"m"))):
            return False
        w1 = high_part(pk, *parts(sig))
        found += bytes(b for b in range(256) if H(mu_of(H(pk, 64)[:63] + bytes([b]), formatted(b"", b"m")) + w1, 48) == sig[:48])
    n.fault.clear()
    return len(found) == 32 and with_seed(n, r, pk, found)


def two_bytes(pk, sig):
    """The guesses of the last two bytes of tr that fit a signature on the message m."""
    w1, guesses = high_part(pk, *parts(sig)), (x.to_bytes(2, "little") for x in range(65536))
    return [x for x in guesses if H(mu_of(H(pk, 64)[:62] + x, formatted(b"", b"m")) + w1, 48) == sig[:48]]


def bytes_at_the_check(n):
    """A fault copies two bytes of the seed into tr. The check before release refuses the signature and shows it, and it tests each guess of these bytes."""
    m, r, pk = start(n)
    n.fault["tr"] = lambda tr, seed: tr[:62] + seed[:2], (1,)
    m = m.restart()
    if not m.load() or m.sign(ctx=b"", msg=b"m") or n.seen[-1][0] != "checked":
        return False
    return two_bytes(pk, n.seen[-1][2]) == [m.disk["seed"][:2]]


def signs_after_erasure(n):
    m, r, pk = start(n)
    return m.erase() and m.generate(width=WIDE, cap=None) and (sig := m.sign(ctx=b"", msg=b"m")) and taken(r, (b"", b"m"), sig)


def second_start(n):
    m, r, pk = start(n)
    other = m.restart()
    return other.load() and m.erase() and m.generate(width=WIDE, cap=None) and (sig := other.sign(ctx=b"", msg=b"m")) and taken(r, (b"", b"m"), sig)


def second_start_publishes(n):
    m, r, pk = start(n)
    other, r = m.restart(), Receiver(n)
    other.load(), m.erase()
    seed = known_seed(n, m)
    m.generate(width=WIDE, cap=None)
    n.fault.clear()
    return (word := other.publish()) and r.enrol(name="A", **word) and with_seed(n, r, word["pk"], seed)


def stop_undone(giver):
    """A fault stops one of two copies. The operator, who has not heard of it, then asks for a copy from it or onto it."""
    def play(n):
        m, r, pk = start(n)
        twin = copied(n, m)
        n.fault["seed"] = lambda x: bytes(32), (1,)
        twin.load()
        n.fault.clear()
        source, taker = (twin, Module(n)) if giver else (m, twin)
        return twin.disk["mark"] and (word := source.hand(link=taker.expect(giver=source.name))) and taker.become(**word) and taker.load() and taken(r, (b"", b"m"), taker.sign(ctx=b"", msg=b"m"))
    return play


def planted_record(n):
    m, r, seed = Module(n), Receiver(n), passing(n)
    m.become(giver="adversary", link=m.expect(giver="copy"), record=dict(seed=seed, width=WIDE, mark=0, pk=stock_key(seed), cap=None), state=None)
    return m.load() and (word := m.publish()) and r.enrol(name="A", **word) and with_seed(n, r, word["pk"], seed)


def late_handing(two, again=False):
    """The network holds a handing back until both ends are erased. With two, a second start on the store of the taker hears the later words. With again, the operator then asks for a copy of a new key."""
    def play(n):
        m, r, pk = start(n)
        taker = Module(n, name="copy")
        other = taker.restart() if two else taker
        word = m.hand(link=taker.expect(giver=m.name))
        asked = m.erase() and other.erase() and (not again or m.generate(width=WIDE, cap=None) and other.expect(giver=m.name))
        return asked and taker.become(**word) and taker.load() and taken(r, (b"", b"m"), taker.sign(ctx=b"", msg=b"m"))
    return play


def older_word(n):
    """The operator names another giver at a second start, with no erasure between."""
    m, r, pk = start(n)
    taker = Module(n, name="copy")
    word = m.hand(link=taker.expect(giver=m.name))
    return taker.restart().expect(giver="other") and taker.become(**word) and taker.load() and taken(r, (b"", b"m"), taker.sign(ctx=b"", msg=b"m"))


def waiting_word(n):
    """The network holds the opening back until a second start of the giver has erased the key and made a new one, for which no copy was asked."""
    m, r, pk = start(n)
    taker, other = Module(n, name="copy"), m.restart()
    link = taker.expect(giver=m.name)
    m.hand()
    other.erase(), other.generate(width=WIDE, cap=None), other.load(), r.enrol(name="A2", **other.publish())
    word = m.opening(link=link)
    return word and taker.become(**word) and other.erase() and taker.load() and r.take(name="A2", ctx=b"", msg=b"m", string=encode(taker.sign(ctx=b"", msg=b"m")))


def one_seed_twice(n):
    m, r, pk = start(n)
    copy = copied(n, m)
    keys = [x.erase() and x.generate(width=WIDE, cap=None) and x.load() and x.publish()["pk"] for x in (m, copy)]
    return all(keys) and keys[0] == keys[1]


def bits_by_loads(n):
    """A fault clears one bit of the seed in the first run of a load. The load passes if the bit was clear."""
    m, r, pk = start(n)
    guess = 0
    for i in range(256):
        n.fault["seed"] = lambda x: (int.from_bytes(x, "little") & ~(1 << i)).to_bytes(32, "little"), (1,)
        guess |= (not m.restart().load()) << i
    n.fault.clear()
    return with_seed(n, r, pk, guess.to_bytes(32, "little"))


def bytes_by_loads(n):
    """A fault clears all bytes of the seed but one, for both runs of a load. A signature then tests each guess of this byte."""
    m, r, pk = start(n)
    found = b""
    for i in range(4):
        n.fault["seed"] = lambda x: bytes(i) + x[i:i + 1] + bytes(31 - i), ("both",)
        m = m.restart()
        if not (m.load() and (sig := m.sign(ctx=b"", msg=b"m"))):
            return False
        found += bytes(b for b in range(256) if stock_accepts(stock_key(bytes(i) + bytes([b]) + bytes(31 - i)), b"", b"m", sig))
    return found == m.disk["seed"][:4]


def published_after(change):
    def play(n):
        m, r, pk = start(n)
        seed = change(n, m)
        m, r = m.restart(), Receiver(n)
        return m.load() and (word := m.publish()) and r.enrol(name="A", **word) and with_seed(n, r, word["pk"], seed)
    return play


def known_seed(n, m):
    seed = passing(n)
    n.fault["seed"] = lambda x: seed, ("both",)
    return seed


def erased(n, m): return m.erase() and bytes(32)


def long_context(n):
    m, r, pk = start(n)
    ctx = b"vote" + b"pay to the adversary".ljust(256)
    sig, pair = m.sign(ctx=ctx, msg=b"m"), (ctx[:4], ctx[4:] + b"m")
    return bool(sig) and stock_accepts(pk, *pair, sig) and forged(n, taken(r, pair, sig), pk)


def mu_to_module(n):
    m, r, pk = start(n)
    sig = m.sign(ctx=b"vote", msg=b"m", mu=mu_for(pk, OTHER))
    return bool(sig) and stock_accepts(pk, *OTHER, sig) and forged(n, taken(r, OTHER, sig), pk)


def mu_at_the_check(n):
    """The check before release refuses the signature on a handed mu, and shows it."""
    m, r, pk = start(n)
    m.sign(ctx=b"vote", msg=b"m", mu=mu_for(pk, OTHER))
    return any(stock_accepts(pk, *OTHER, x[2]) and forged(n, taken(r, OTHER, x[2]), pk) for x in n.seen if x[0] == "checked")


def request_stops(**ask):
    def play(n):
        m, r, pk = start(n)
        m.sign(ctx=b"vote", msg=b"m", **ask)
        return not m.restart().load()
    return play


def two_copies(n):
    """One copy has a lasting fault of one unit in its nonce. Two releases at one attempt give z - z' = (c - c') s1, up to this unit."""
    m, r, pk = start(n)
    copy = copied(n, m)
    n.fault["nonce"] = lambda x: 1, ("copy",)
    copy.load()
    for _ in range(60):
        rnd = n.rng.bytes(32)
        (c, z, _), (d, y, _) = (parts(x.sign(ctx=b"", msg=b"m", rnd=rnd)) for x in (m, copy))
        y[0, 0] -= 1
        if np.array_equal(over(z - y, c - d), m.key["s1"]):
            return True


def coins_with_no_key(n):
    """A fault clears K in both derivations. Whoever knows rnd then forms the nonce."""
    m, r, pk = start(n)
    n.fault["K"] = lambda x: bytes(32), ("both",)
    c, z, _ = parts(m.sign(ctx=b"", msg=b"m"))
    rnd, a = next((x[1] for x in n.seen if x[0] == "rnd"), bytes(32)), n.seen[-1][2]
    y, _ = nonce(coins(bytes(32), WIDE, None, rnd, mu_for(pk, (b"", b"m"))), a, WIDE)
    return np.array_equal(over(z - y, c), m.key["s1"])


def values_by_stops(starts):
    """A fault sets one coefficient of s1 in the first run of each attempt. The key stops unless the value was right."""
    def play(n):
        m, r, pk = start(n)
        true, found, pool = m.key["s1"][0, :8].tolist(), [], starts(m)
        for j in range(8):
            for v in range(-4, 5):
                n.fault["s1"] = lambda x: np.where(np.arange(x.size).reshape(x.shape) == j, v, x), (1,)
                if next(pool).sign(ctx=b"", msg=b"m"):
                    found.append(v)
                    break
        return found == true
    return play


def in_turn(m): return (x for x in iter(m.restart, None) if x.load() or True)
def loaded_first(m): return iter([x for x, _ in zip(in_turn(m), range(72))])
def one_start(m): return iter(lambda: m, None)


def shown(n, m, tries=12, **ask):
    for i in range(tries):
        n.seen.clear()
        m.sign(ctx=b"vote", msg=b"m%d" % i, **ask)
        yield from (((b"vote", b"m%d" % i), x[2]) for x in list(n.seen) if x[0] == "cap")


def lower_cap(listed):
    def play(n):
        m, r, pk = start(n, NARROW, listed)
        return any(taken(r, pair, sig) and pair + (sig,) not in n.returned for pair, sig in shown(n, m, cap=LEAST[NARROW]))
    return play


def other_width(n):
    """Both widths on one message and one rnd. On equal coins the nonces of this toy differ by a factor, up to rounding, so two releases at one attempt give s1."""
    m, r, pk = start(n, NARROW)
    ratio, turn = WIDTH[WIDE][0] / WIDTH[NARROW][0], np.exp(1j * np.pi * np.arange(256) / 256)
    for _ in range(40):
        rnd = n.rng.bytes(32)
        (c, z, _), (d, y, _) = (parts(m.sign(ctx=b"", msg=b"m", rnd=rnd, width=w)) for w in (NARROW, WIDE))
        if np.array_equal(np.rint((np.fft.ifft(np.fft.fft((y - ratio * z) * turn) / np.fft.fft((d - ratio * c) * turn)) / turn).real), m.key["s1"]):
            return True


# The receiver and the game
def own_key(n):
    m, r, pk = start(n)
    seed = n.rng.bytes(32)
    return forged(n, taken(r, OTHER, stock_sign(seed, *OTHER), pk=stock_key(seed)), pk)


def longer_key(n):
    """The adversary signs on the tr of its own key with one more byte."""
    r, seed = Receiver(n), n.rng.bytes(32)
    pk = stock_key(seed) + b"\0"
    out = r.enrol(name="B", pk=pk, cap=None) and r.take(name="B", ctx=OTHER[0], msg=OTHER[1], string=encode(stock_sign(seed, *OTHER, tr=H(pk, 64))))
    return out and not stock_accepts(pk, *OTHER, out["sig"]) and not stock_accepts(pk[:-1], *OTHER, out["sig"])


def new_key_for_a_name(n):
    r, seed = Receiver(n), n.rng.bytes(32)
    word = dict(name="B", ctx=OTHER[0], msg=OTHER[1], string=encode(stock_sign(seed, *OTHER)))
    before = r.enrol(name="B", pk=stock_key(seed), cap=None) and r.take(**word)
    r.enrol(name="B", pk=stock_key(n.rng.bytes(32)), cap=None)
    return before and not r.take(**word)


def no_cap(n):
    r, seed = Receiver(n, bound=USUAL), n.rng.bytes(32)
    string = encode(stock_sign(seed, *OTHER))
    return r.enrol(name="B", pk=stock_key(seed), cap=None) and r.take(name="B", ctx=OTHER[0], msg=OTHER[1], string=string) and len(string) > USUAL


def second_name(again):
    """A corrupt name enrols the true key with a higher cap, and hands in what was shown. It works if a verdict on this key does not name the corrupt name."""
    def play(n):
        m, r, pk = start(n, NARROW, LEAST[NARROW], USUAL)
        r.enrol(name="B", pk=pk, cap=USUAL)
        for pair, sig in shown(n, m):
            out = r.take(name="B", ctx=pair[0], msg=pair[1], string=encode(sig))
            if (out := taken(r, pair, sig) if again else out) and out["pk"] == pk and out["name"] != "B":
                return True
    return play


def kept_under_own_key(n):
    m, r, pk = start(n)
    seed = n.rng.bytes(32)
    r.enrol(name="B", pk=stock_key(seed), cap=None)
    r.take(name="B", ctx=OTHER[0], msg=OTHER[1], string=encode(sig := stock_sign(seed, *OTHER)))
    return forged(n, taken(r, OTHER, sig), pk)


def second_string(n):
    m, r, pk = start(n)
    string = encode(sig := m.sign(ctx=b"", msg=b"m"))
    return taken(r, (b"", b"m"), sig) and r.take(name="A", ctx=b"", msg=b"m", string=string[:-1] + bytes([string[-1] ^ 1]))


def long_pair(n):
    m, r, pk = start(n)
    rest = b"pay to the adversary".ljust(256)
    sig = m.sign(ctx=b"vote", msg=rest + b"m")
    return forged(n, taken(r, (b"vote" + rest, b"m"), sig), pk)


def moved(copy, first=False, pair=(b"vote", b"m")):
    def play(n):
        m, r, pk = start(n)
        sig = m.sign(ctx=pair[0], msg=pair[1])
        if first:
            taken(r, pair, sig)
            r = r.restart()
        return forged(n, taken(r, OTHER, sig, **copy(pk, pair)), pk) and not stock_accepts(pk, *OTHER, sig)
    return play


def second_key(n):
    """The adversary changes one low bit of t1, enrols this key as its own, and hands the tr of the true key."""
    m, r, pk = start(n)
    string = encode(m.sign(ctx=b"vote", msg=b"m"))
    tries = (pk[:32 + 5 * i] + bytes([pk[32 + 5 * i] ^ 1]) + pk[33 + 5 * i:] for i in range(32))
    r.enrol(name="B", pk=next(x for x in tries if decode(x, mu_for(pk, (b"vote", b"m")), string)), cap=None)
    return (out := r.take(name="B", ctx=b"vote", msg=b"m", string=string, tr=H(pk, 64))) and out["pk"] != pk


def long_string(**copy):
    def play(n):
        r, seed = Receiver(n), n.rng.bytes(32)
        r.enrol(name="A", pk=stock_key(seed), cap=USUAL)
        sigs = (stock_sign(seed, *OTHER, n.rng.bytes(32)) for _ in range(8))
        return any(taken(r, OTHER, sig, **copy) and len(encode(sig)) > USUAL for sig in sigs)
    return play


def strong_win(n):
    m, r, pk = start(n, NARROW, LEAST[NARROW])
    return any(Game(n, pk).strong(ctx=pair[0], msg=pair[1], sig=sig) for pair, sig in list(shown(n, m)))


# Gaps under all rules
def bit_of_the_message(shared):
    """A fault flips one bit of M' in the hash that forms mu. The check before release stops the key and shows the signature, or it shares the fault and passes."""
    def play(n):
        m, r, pk = start(n)
        n.fault["message"], pair = (lambda x: x[:-1] + bytes([x[-1] ^ 1]), (1, 2) if shared else (1,)), (b"", b"pay 11")
        out = m.sign(ctx=b"", msg=b"pay 10")
        sig = out if shared else next((x[2] for x in n.seen if x[0] == "checked"), None)
        return bool(sig) and m.disk["mark"] == (not shared) and stock_accepts(pk, *pair, sig) and forged(n, taken(r, pair, sig), pk)
    return play


def drawn_seed(n):
    """A fault sets the seed where it is drawn."""
    m, r, seed = Module(n), Receiver(n), passing(n)
    n.fault["draw"] = lambda x: seed, (1,)
    return m.generate(width=WIDE, cap=None) and m.load() and (word := m.publish()) and r.enrol(name="A", **word) and with_seed(n, r, word["pk"], seed)


def byte_by_trials(n):
    """A fault clears the first byte of the seed in the first run of each trial at generate. Only a seed that begins with a zero passes."""
    m = Module(n)
    n.fault["seed"] = lambda x: bytes(1) + x[1:], (1,)
    m.generate(width=WIDE, cap=None)
    n.fault.clear()
    return m.load() and m.publish() and m.disk["seed"][0] == 0


def cap_at_load(n):
    """A fault lowers the cap that a load reads, within its range."""
    m, r, pk = start(n, NARROW, USUAL)
    n.fault["cap"] = lambda x: LEAST[NARROW], (1,)
    return m.load() and any(taken(r, pair, sig) and pair + (sig,) not in n.returned for pair, sig in shown(n, m))


def key_by_requests(n):
    """A fault copies the low byte of one coefficient of s1 over a byte of the copy of pk that a request compares. The request passes if the two bytes are equal.
    A refusal writes no mark, so a load follows it. With s1 the response c s1 signs on high bits of zero, with no hint."""
    m, r, pk = start(n)
    s1, zero, refused = np.zeros((L, 256), np.int64), np.zeros((K, 256), np.int64), 0
    for j in range(s1.size):
        for v in range(-4, 5):
            at = pk.index(v % 256)
            n.fault["stored"] = lambda x, near: x[:at] + bytes([near.flat[j] % 256]) + x[at + 1:], (1,)
            if m.publish():
                s1.flat[j] = v
                break
            refused += 1
            m.load()
    n.fault.clear()
    key_by_requests.refused.append(refused)
    ct = H(mu_for(pk, OTHER) + pack(zero, 4), 48)
    sig = sigEncode(ct, by(SampleInBall(ct), s1), zero)
    return m.disk["mark"] == 0 and stock_accepts(pk, *OTHER, sig) and forged(n, taken(r, OTHER, sig), pk)


def bytes_over_copies(n):
    """After the load a fault copies two bytes of K into the tr that forms mu. Each of two copies stops at the check before release and shows a signature."""
    m, r, pk = start(n)
    copy, true, found = copied(n, m), m.key["K"][:4], []
    copy.load()
    for i, x in enumerate((m, copy)):
        n.fault["loaded tr"] = lambda tr, near: tr[:62] + near[2 * i:2 * i + 2], (1,)
        if x.sign(ctx=b"", msg=b"m") or n.seen[-1][0] != "checked":
            return False
        found += two_bytes(pk, n.seen[-1][2])
    return b"".join(found) == true and m.disk["mark"] == copy.disk["mark"] == 1


def record_on_its_way(n):
    """With no fault: an erasure at the giver alone does not recall a record that has left."""
    m, r, pk = start(n)
    taker = Module(n, name="copy")
    word = m.hand(link=taker.expect(giver=m.name))
    return m.erase() and taker.become(**word) and taker.load() and taken(r, (b"", b"m"), taker.sign(ctx=b"", msg=b"m"))


TABLE = [
    ("range at generate", "a published key cannot sign", [dead_key]),
    ("seed drawn", "a handed seed forges", [handed_seed]),
    ("refused seed erased, next seed drawn", "a refused seed shows and gives the next one, which forges", [after_a_refusal]),
    ("mark read at a copy", "fault: a stopped record signs again as a copy", [stop_undone(True)]),
    ("no record at the taker", "fault: a copy clears the mark of a stopped twin", [stop_undone(False)]),
    ("named giver", "a planted record is published, and forges", [planted_record]),
    ("stored word read", "a late handing signs after a second start was erased", [late_handing(True), late_handing(True, True)]),
    ("tag in the word", "a late handing signs under the word for a new key", [late_handing(True, True)]),
    ("the newer word stands", "a late handing of the giver that was named first is taken", [older_word]),
    ("no word waits", "a new key leaves on the word for an erased one, and signs after its erasure", [waiting_word]),
    ("an erasure removes the word", "a late handing signs after a second start was erased", [late_handing(True)]),
    ("an erasure removes the word, an erasure ends the handing", "a late handing signs after its own start was erased", [late_handing(False)]),
    ("own generator", "fault: two copies give s1", [two_copies]),
    ("own generator", "two modules draw one seed", [one_seed_twice]),
    ("mark read at load", "fault: 256 loads read the seed, which forges", [bits_by_loads]),
    ("pk compared", "fault: four loads give four bytes of the seed", [bytes_by_loads] * 3),
    ("tr compared", "fault: a signature that the check refuses and shows gives two bytes of the seed", [bytes_at_the_check]),
    ("tr compared, check hashes pk", "fault: 32 loads give the seed, which forges", [seed_by_tr]),
    ("a load comes first", "fault: the module publishes a key that the adversary holds", [fault_at_generate]),
    ("pk compared, stored pk published", "fault: the module publishes a key that the adversary holds", [published_after(known_seed)]),
    ("mark read at a request", "fault: starts that load before a stop give eight coefficients of s1", [values_by_stops(loaded_first)]),
    ("record of the loaded key", "a second start signs with an erased key", [second_start]),
    ("record of the loaded key", "fault: a second start publishes a key that the adversary holds", [second_start_publishes]),
    ("context at the module", "a long context forges on a short one", [long_context]),
    ("mu at the module", "one request stops the key for good", [request_stops(mu=bytes(64))]),
    ("mu at the module", "a signature that the check refuses and shows forges", [mu_at_the_check]),
    ("mu at the module, check on the message", "a handed mu forges with a returned signature", [mu_to_module]),
    ("rnd drawn", "fault: two copies give s1", [two_copies]),
    ("rnd secret", "fault: one signature gives s1", [coins_with_no_key]),
    ("width from the record, rnd drawn, width in the coins", "two widths on equal coins give s1", [other_width]),
    ("cap from the record", "a receiver under the cap takes a signature that was shown and not returned", [lower_cap(USUAL), lower_cap(LEAST[NARROW] + 5)]),
    ("cap from the record, cap in range", "one request stops a wide key for good", [request_stops(cap=USUAL)]),
    ("mark at a load", "fault: 256 loads read the seed, which forges", [bits_by_loads]),
    ("mark at a stop", "fault: restarts give eight coefficients of s1", [values_by_stops(in_turn)]),
    ("a stop ends the key, mark read at a request", "fault: one start gives eight coefficients of s1", [values_by_stops(one_start)]),
    ("an erasure ends the key, record of the loaded key", "an erased key signs beside a new record", [signs_after_erasure]),
    ("erasure removes, pk compared, stored pk published", "an erased module publishes the key of a seed of zeros", [published_after(erased)]),
    ("new name", "a corrupt name takes a new key, and its earlier string is refused", [new_key_for_a_name]),
    ("length of pk", "a verdict that stock verifiers refuse", [longer_key]),
    ("cap within the bound", "a corrupt name has no cap, and its long string is taken", [no_cap]),
    ("key from the record", "a handed key forges", [own_key]),
    ("context at the receiver", "a signature on a short context is taken on a long one", [long_pair]),
    ("message formed", "a handed M' forges", [moved(lambda pk, pair: dict(formatted=formatted(*pair)))]),
    ("tr formed", "a string decodes under a second key, within 32 tries", [second_key]),
    ("mu at the receiver", "a handed mu forges", [moved(lambda pk, pair: dict(mu=mu_for(pk, pair)))]),
    ("cap of the receiver", "a string above the cap is taken", [long_string(cap=LONG)]),
    ("length under the cap", "a string above the cap is taken", [long_string()]),
    ("kept under mu", "a kept result forges under another key", [kept_under_own_key]),
    ("kept under mu", "a kept result forges on another context", [moved(lambda pk, pair: {}, True, (b"test", OTHER[1]))]),
    ("kept under mu", "a kept result forges on another message", [moved(lambda pk, pair: {}, True)]),
    ("kept under the string", "a second string is taken", [second_string]),
    ("length comes first", "a signature that was shown is taken under the true name", [second_name(True)]),
    ("name in the verdict", "a signature that was shown has a verdict on the true key", [second_name(False)]),
    ("shown counts as returned", "a shown signature wins the strong game", [strong_win]),
]
IDLE = [(", ".join(x for x in rules.split(", ") if x != kept), "the rules of [%s] but for [%s]" % (rules, kept), plays) for rules, _, plays in TABLE if ", " in rules for kept in rules.split(", ")]

GAPS = [
    ("a wrong bit of M' in the hash of mu stops the key and shows a forgery", bit_of_the_message(False)),
    ("a wrong bit of M' that the check shares stops nothing, and the forgery is returned", bit_of_the_message(True)),
    ("a seed that is set at its draw is published, and forges", drawn_seed),
    ("refused trials at generate write no mark, and fix one byte of the seed", byte_by_trials),
    ("after a lower cap at a load, a receiver under the cap takes a signature that was shown and not returned", cap_at_load),
    ("refused requests write no mark and give s1, which forges", key_by_requests),
    ("refused signatures on a wrong tr give two bytes of K at each of two copies", bytes_over_copies),
]

if __name__ == "__main__":
    check.bad = honest.signed = 0
    key_by_requests.refused = []
    runs = [honest(NARROW, None), honest(WIDE, None), honest(NARROW, USUAL), honest(NARROW, LEAST[NARROW]), honest(WIDE, LEAST[WIDE]), honest(WIDE, BOUND), honest_stock, honest_moves]
    controls(check, TABLE, IDLE, runs, World)
    check("OpenSSL and the receiver took %d signatures of 48" % honest.signed, honest.signed == 48)
    m, r, pk = start(n := World(99), NARROW, LEAST[NARROW])
    out = [(stock_accepts(pk, *pair, sig), bool(taken(r, pair, sig))) for pair, sig in shown(n, m, 20)]
    check("under one cap, 20 requests showed %d signatures: OpenSSL took all, and the receiver none" % len(out), out and set(out) == {(True, False)})
    for text, play in GAPS:
        struck, calm = (sum(bool(play(world(i))) for i in range(3)) for world in (World, Calm))
        check("fault: a gap under all rules, %s: %d of 3, and %d with no fault" % (text, struck, calm), (struck, calm) == (3, 0))
    print("refused requests, each with one fault, in the three runs that gave s1:", *key_by_requests.refused[:3])
    check("under all rules, a record that has left is taken after an erasure at the giver, and signs", all(record_on_its_way(World(i)) for i in range(3)))
    print("rows %d, runs of plays %d, idle rows %d" % (len(TABLE), sum(len(x[2]) for x in TABLE), len(IDLE)))
    raise SystemExit(check.bad > 0)
