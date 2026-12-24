"""The module, the receiver and the game, as parties that take messages."""
from _compact_core import *
from _inputs_kit import Net, Party, Refused, controls, step, wire


class World(Net):
    """fault holds the faults that the adversary sets, and seen what an observer of the running time and of logs sees. The other lists are those of the game."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.fault, n.seen, n.named, n.returned, n.shown = {}, [], set(), set(), set()

    def hit(n, place, run, value, *near):
        """A fault is a function of the value, and of values that lie near it, for the runs that it names."""
        f, runs = n.fault.get(place, (None, ()))
        return f(value, *near) if run in runs else value


class Calm(World):
    """The same world, in which no fault strikes."""

    def hit(n, place, run, value, *near): return value


class Module(Party):
    """The store outlives a restart: the record on disk, and beside it the word to copy. The key, the generator and an open handing live in memory."""

    def __init__(s, net, store=None, name="module"):
        super().__init__(net, name)
        (s.disk, s.word), s.key, s.open, s.waits, s.gen = store or ({}, {}), None, None, False, np.random.default_rng(list(net.rng.bytes(32)))

    def restart(s): return Module(s.net, (s.disk, s.word), s.name)
    def fresh(s): return s.gen.bytes(32)

    def make(s, seed):
        """Algorithm 1, but for the test on t0. A fault strikes tr after the two runs are compared, and load compares tr with a second hash. The crate makes this comparison in make, with a hash from before the second run."""
        read = s.net.hit("seed", "both", seed)
        key = keygen(s.net.hit("seed", 1, read))
        return dict(key, tr=s.net.hit("tr", 1, key["tr"], seed)) if same(key, keygen(read)) and spectrum_passes(key["s1"]) else None

    def stop(s, rule):
        if s.keeps("a stop ends the key"):
            s.key = None
        if s.keeps(rule):
            s.disk["mark"] = 1
        raise Refused("stop")

    @step("width", "cap", "seed?")
    def generate(s, width, cap, seed=None):
        if s.disk or width not in WIDTH:
            raise Refused("record")
        s.need(range_at_generate=cap is None or LEAST[width] <= cap <= BOUND)
        if s.keeps("seed drawn") or seed is None:
            seed = s.net.hit("draw", 1, s.fresh())
        while not (key := s.make(seed)):
            s.keeps("refused seed erased") or s.net.seen.append(("refused seed", seed))
            seed = s.fresh() if s.keeps("next seed drawn") else H(seed, 32)
        s.disk.update(seed=seed, width=width, mark=0, pk=key["pk"], cap=cap)
        return True

    @step("link?")
    def hand(s, link=None):
        """The word to copy at the giver, with the opening of the taker if it has come."""
        if not s.disk:
            raise Refused("record")
        s.need(no_word_waits=link is not None, mark_read_at_a_copy=s.disk["mark"] == 0)
        s.waits = link is None
        if s.waits:
            return True
        s.gen = np.random.default_rng(list(state := s.fresh()))
        return dict(giver=s.name, link=link, record=s.disk, state=None if s.keeps("own generator") else state)

    @step("link")
    def opening(s, link):
        """An opening that comes after the word."""
        if not s.waits:
            raise Refused("no word")
        return s.hand(link=link)

    @step("giver")
    def expect(s, giver):
        """The operator names the giver to the taker, which opens a handing. The reply stands for the fresh keys of this handing, and is public."""
        s.open = dict(link=s.net.rng.bytes(32), word=dict(giver=giver, tag=s.fresh() if s.keeps("tag in the word") else None))
        if s.keeps("the newer word stands") or not s.word:
            s.word.update(s.open["word"])
        return s.open["link"]

    @step("giver", "link", "record", "state")
    def become(s, giver, link, record, state):
        """The link fixes the name of the giver and the handing. The handing ends when the record is stored, or is refused on the stored word or a held record."""
        if not s.open or link != s.open["link"]:
            raise Refused("link")
        s.need(named_giver=giver == s.open["word"]["giver"])
        own, s.open = s.open["word"], None
        s.need(stored_word_read=s.word == own, no_record_at_the_taker=not s.disk)
        s.disk.update(record, mark=0)
        s.gen = np.random.default_rng(list(state)) if state else s.gen
        return True

    @step()
    def load(s):
        s.key = None
        if not s.disk:
            raise Refused("record")
        s.need(mark_read_at_load=s.disk["mark"] == 0)
        key = s.disk["width"] in WIDTH and s.make(s.disk["seed"])
        if not key or s.keeps("pk compared") and key["pk"] != s.disk["pk"] or s.keeps("tr compared") and key["tr"] != H(key["pk"], 64):
            s.stop("mark at a load")
        s.key = dict(key, width=s.disk["width"], cap=s.net.hit("cap", 1, s.disk["cap"]), stored=s.disk["pk"])
        return True

    def current(s):
        """The record is read at each request. A failure erases the loaded key."""
        key, s.key = s.key, None
        if not s.disk:
            raise Refused("record")
        s.need(mark_read_at_a_request=s.disk["mark"] == 0, record_of_the_loaded_key=not key or s.net.hit("stored", 1, key["stored"], key["s1"]) == s.disk["pk"])
        s.key = key

    @step()
    def publish(s):
        s.current()
        s.need(a_load_comes_first=s.key is not None)
        return dict(pk=s.disk["pk"] if s.keeps("stored pk published") or not s.key else s.key["pk"], cap=s.disk["cap"])

    @step()
    def erase(s):
        if s.keeps("an erasure ends the key"):
            s.key = None
        if s.keeps("an erasure ends the handing"):
            s.open, s.waits = None, False
        if s.keeps("an erasure removes the word"):
            s.word.clear()
        s.disk.clear() if s.keeps("erasure removes") else s.disk.update(seed=bytes(32))
        return True

    @step("ctx", "msg", "mu?", "rnd?", "width?", "cap?")
    def sign(s, ctx, msg, **copy):
        s.current()
        n, key = s.net, s.key
        if not key:
            raise Refused("no key")
        def formed(rule, field, own): return own if s.keeps(rule) or field not in copy else copy[field]
        w, cap = formed("width from the record", "width", key["width"]), formed("cap from the record", "cap", key["cap"])
        s.need(context_at_the_module=len(ctx) <= 255, cap_in_range=cap is None or LEAST[w] <= cap <= BOUND)
        n.named.add((ctx, msg))
        mu, rnd = formed("mu at the module", "mu", mu_of(n.hit("loaded tr", 1, key["tr"], key["K"]), n.hit("message", 1, formatted(ctx, msg)))), formed("rnd drawn", "rnd", s.fresh())
        own = mu_of(H(key["pk"], 64) if s.keeps("check hashes pk") else key["tr"], n.hit("message", 2, formatted(ctx, msg)))
        s.keeps("rnd secret") or n.seen.append(("rnd", rnd))
        seed = coins(n.hit("K", "both", key["K"]), w if s.keeps("width in the coins") else 0, cap, rnd, mu)
        first, shift, last = dict(key, s1=n.hit("s1", 1, key["s1"])), n.hit("nonce", s.name, 0), own if s.keeps("check on the message") else mu
        for a in range(WIDTH[w][2]):
            kind, ct, sig = attempt(first, w, seed, a, mu, shift)
            if kind == "guard" or sig and attempt(key, w, seed, a, mu, shift)[2] != sig:
                break
            if sig and not verifies(key["pk"], last, sig):
                n.seen.append(("checked", ct, sig))  # the time of the check depends on the signature
                break
            if sig and cap is not None and len(encode(sig)) > cap:
                n.seen.append(("cap", ct, sig))
                n.shown.add((ctx, msg, sig))
            elif sig:
                n.seen.append(("release", ct, a))
                n.returned.add((ctx, msg, sig))
                return sig
            else:
                n.seen.append((kind, ct))
        s.stop("mark at a stop")


class Receiver(Party):
    """It holds no secret. Its store keeps a bound on caps, keys and caps by name, and results of the decoder."""

    def __init__(s, net, store=None, bound=None):
        super().__init__(net, "receiver")
        s.store = dict(keys={}, kept={}, bound=bound) if store is None else store

    def restart(s): return Receiver(s.net, s.store)

    @step("name", "pk", "cap")
    def enrol(s, name, pk, cap):
        bound = s.store["bound"]
        s.need(new_name=name not in s.store["keys"], length_of_pk=len(pk) == 1952, cap_within_the_bound=bound is None or cap is not None and cap <= bound)
        s.store["keys"][name] = pk, cap
        return True

    @step("name", "ctx", "msg", "string", "pk?", "cap?", "formatted?", "tr?", "mu?")
    def take(s, name, ctx, msg, string, **copy):
        def formed(rule, field, own): return own if s.keeps(rule) or field not in copy else copy[field]
        if name not in s.store["keys"]:
            raise Refused("name")
        pk, cap = s.store["keys"][name]
        key, cap = formed("key from the record", "pk", pk), formed("cap of the receiver", "cap", cap)
        s.need(context_at_the_receiver=len(ctx) <= 255)
        m, tr = formed("message formed", "formatted", formatted(ctx, msg)), formed("tr formed", "tr", H(key, 64))
        mu = formed("mu at the receiver", "mu", mu_of(tr, m))
        under = (mu if s.keeps("kept under mu") else b"") + (string if s.keeps("kept under the string") else b"")
        if s.keeps("length comes first") or under not in s.store["kept"]:
            s.need(length_under_the_cap=cap is None or len(string) <= cap)
        sig = s.store["kept"].get(under) or decode(key, mu, string)
        if not sig:
            raise Refused("decode")
        s.store["kept"][under] = sig
        return dict(name=name if s.keeps("name in the verdict") else None, pk=pk, ctx=ctx, msg=msg, sig=sig)


class Game(Party):
    """The strong game, under a cap. It holds the key, and World keeps its lists."""

    def __init__(s, net, pk):
        super().__init__(net, "game")
        s.pk = pk

    @step("ctx", "msg", "sig")
    def strong(s, ctx, msg, sig):
        s.need(shown_counts_as_returned=(ctx, msg, sig) not in s.net.shown)
        return stock_accepts(s.pk, ctx, msg, sig) and (ctx, msg, sig) not in s.net.returned
