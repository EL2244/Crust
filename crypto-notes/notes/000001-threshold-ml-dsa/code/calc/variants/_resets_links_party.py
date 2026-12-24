"""A process of resets_links_inputs.py: runs of links and periods (Table C), and keys under a link (Table D)."""
from _resets_links_world import *

PERIOD, ZERO = 2, bytes(32)


def closes(slot):
    """A refusal of this step drops what lies in the slot."""
    def mark(f):
        @functools.wraps(f)
        def run(s, **msg):
            try:
                return f(s, **msg)
            except Refused:
                s.mem[slot] = None
                raise
        return run
    return mark


class Links(Party):
    def __init__(s, net, store, profile, ticks=0):
        super().__init__(net, store["j"], store["j"] in net.fallen)
        s.store, s.pro, s.pid, s.ticks = store, profile, net.fresh_pid(), ticks
        s.mem = s.empty()
        if not s.forms("keys off the disk"):
            s.mem["links"] = wire(store["disk"])
        net.procs.setdefault(s.name, []).append(s)

    def empty(s): return dict(z=0, pend=None, links={}, seen=set(), left=[], age=s.ticks % PERIOD, layer={}, salt=None, batch=None, items={}, run=None, approved=set(), kept=None)

    def load(s):
        """The host loads the keys again and counts anew. Under the rule the process ends, and a new one starts on the same clock."""
        if s.keeps("load starts"):
            s.net.stop(s)
            s.__init__(s.net, s.store, s.pro, s.ticks)
        else:
            s.mem["z"] = 0

    def base(s, ok):
        """A test of the base, or a value that the step does not hold. No play drops it."""
        if not ok:
            raise Refused("base")

    def forms(s, rule):
        """False if a rule on how a value is formed is dropped. It holds for corrupt parties too."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def part(s, rule, x): return x if s.forms(rule) else None
    def mark(s): return H("print", s.store["name"], s.store["pair"], s.store["seeds"], s.store["holders"], "build")
    def whole(s, kid): return H("print", s.mark(), s.store["shares"].get(kid) or kid)
    def lasting(s, l):
        s.base((min(s.name, l), max(s.name, l)) in s.store["pair"])
        return s.store["pair"][min(s.name, l), max(s.name, l)]
    def count(s):
        s.mem["z"] += 1
        return s.mem["z"]

    def hashed(s, label, secrets, *rest):
        """A value that the adversary knows once it knows all secrets in it."""
        secrets = [x for x in secrets if x is not None]
        out = H(label, secrets, rest)
        s.net.rule(secrets, out)
        return out

    def link_mac(s, k, lid, a, b, ct): return s.net.F(k, "link-mac", s.part("mac lid", lid), s.part("mac ends", (a, b)), s.part("mac ct", ct))

    @step("setup", "members", "draw")
    def link_salt(s, setup, members, draw):
        s.base(setup == s.store["name"])
        s.need(list_once=rising(members), list_holders=all(0 <= l < s.store["size"] for l in members), list_self=s.name in members, list_size=len(members) > 2 * s.store["f"])
        z = s.count()
        salt = s.net.F(s.store["kappa"], "link-salt", s.name, s.mark(), s.part("z in link salt", z), members, draw, s.ticks // PERIOD if s.pro["clocked"] else None)
        s.mem["pend"] = dict(draw=draw, salt=salt, members=members, mark=s.mark(), setup=setup, sent=None, secret=draw in s.net.secret)
        return salt

    @step("salts", "ek?")
    @closes("pend")
    def link_send(s, salts, ek=None):
        p, m = s.mem["pend"], s.mem
        s.base(p and p["sent"] is None and set(salts) == set(p["members"]))
        s.need(own_link_salt=salts.get(s.name) == p["salt"], print_at_send=s.mark() == p["mark"])
        if ek is None or s.keeps("ek digest"):
            ek = s.store["ek"]
        lid, draw, out = H("lid", p["setup"], p["members"], salts), p.pop("draw"), {}
        p.update(lid=lid, sent={}, mine={})
        for l in set(p["members"]) - {s.name}:
            k = s.lasting(l)
            coins = s.hashed("link-coins", [s.part("coins kappa", s.store["kappa"]), s.part("coins bytes", draw)], s.name, s.part("coins lid", lid), s.part("coins peer", l))
            p["sent"][l], p["mine"][l] = s.net.encaps(ek[l], coins)
            out[l] = p["sent"][l], s.link_mac(k, lid, s.name, l, p["sent"][l])
            inner = s.net.F(coins, "inner")                      # stands for what ML-KEM forms from the coins, which opens the ciphertext
            s.net.rule((inner, p["sent"][l]), coins)
            if not s.keeps("erase inner"):
                m["left"].append(inner)
            if not s.keeps("erase coins"):
                m["left"].append(coins)
        if not s.keeps("erase bytes"):
            m["left"].append(draw)
        return out

    @step("parts")
    @closes("pend")
    def link_form(s, parts):
        p, m = s.mem["pend"], s.mem
        s.base(p and p["sent"] is not None and set(parts) <= set(p["sent"]))
        s.need(print_at_form=s.mark() == p["mark"], once=p["lid"] not in m["seen"], whole_reply=set(parts) == set(p["sent"]),
               mac=all(t == s.link_mac(s.lasting(l), p["lid"], l, s.name, ct) for l, (ct, t) in parts.items()))
        keys = {}
        for l, (ct, _) in parts.items():
            mine, theirs = (p["mine"][l], p["sent"][l]), (s.net.decaps(s.store["dk"], ct), ct)
            keys[l] = s.link_key(p["lid"], l, s.lasting(l), *((mine, theirs) if s.name < l else (theirs, mine)))
            if not s.keeps("erase secrets"):
                m["left"] += [mine[0], theirs[0]]
        m["links"][p["lid"]] = dict(setup=p["setup"], members=p["members"], keys=keys, sent=p["sent"], got={l: ct for l, (ct, _) in parts.items()}, secret=p["secret"])
        m["seen"].add(p["lid"])
        if not s.forms("keys off the disk"):
            s.store["disk"][p["lid"]] = wire(m["links"][p["lid"]])
        if not s.keeps("timer fixed"):
            m["age"] = 0
        if s.forms("erase secrets"):
            m["pend"] = None
        return p["lid"]

    def link_key(s, lid, l, k, up, down):
        return s.hashed("link-key", [s.part("key pair key", k), up[0], s.part("key both secrets", down[0])], s.part("key lid", lid), min(s.name, l), max(s.name, l), s.part("key cts", (up[1], down[1])))

    def tick(s):
        """The own clock. It is no message."""
        s.ticks, m = s.ticks + 1, s.mem
        m["age"] += 1
        if s.ticks % PERIOD == 0:
            s.net.ended.update((s.pid, lid) for lid in m["seen"] | {None})
        if m["age"] >= PERIOD and s.keeps("timer own"):
            s.erase()

    def erase(s):
        m = s.mem
        m["age"] = 0
        if not s.keeps("shares last"):
            s.store["shares"].clear()
        for rule, slots in (("erase keys", ["links"]), ("erase layer", ["layer"]), ("erase run", ["pend"]), ("erase items", ["salt", "batch", "items", "run"])):
            if s.keeps(rule):
                for x in slots:
                    m[x] = {} if x in ("links", "layer", "items") else None

    def key(s, use, lid, l):
        """The key toward l for this use."""
        if lid is None or not s.forms(use + " link"):
            return s.lasting(l)
        keys = s.mem["links"].get(lid, {}).get("keys", {})
        if l in keys:
            return keys[l]
        if not s.forms("no lasting"):
            return s.lasting(l)
        if s.forms("no fixed"):
            raise Refused("no fixed")
        s.net.tell(ZERO)
        return ZERO

    def ends(s, lid, l): return s.store["name"], min(s.name, l), max(s.name, l), s.part("labels lid", lid)
    def mac(s, use, lid, l, *label): return s.net.F(s.key(use, lid, l), use, s.ends(lid, l), *label)
    def pad(s, use, lid, others, *label): return sum((1 if s.name < l else -1) * s.net.one(s.key(use, lid, l), use, s.ends(lid, l), *label) for l in others if l != s.name)

    def layer(s, lid, kid, l):
        if (lid, kid, l) not in s.mem["layer"]:
            s.mem["layer"][lid, kid, l] = s.mac("layer", lid, l, kid)
        return s.mem["layer"][lid, kid, l]

    def listed(s, lid, who): s.need(on_list=lid is None or set(who) <= set(s.mem["links"].get(lid, {}).get("members", ())))

    def link_print(s, lid):
        r = s.mem["links"].get(lid) or (s.mem["pend"] if (s.mem["pend"] or {}).get("lid") == lid else {})
        out = []
        for rule, side in (("print sent", "sent"), ("print received", "got")):
            x = s.part(rule, r.get(side, {})) or {}
            out.append(x if s.forms("print ends") else set(x.values()))
        return s.part("print lid", lid), out
