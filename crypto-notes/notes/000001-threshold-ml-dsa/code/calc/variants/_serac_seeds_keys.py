"""Table A for serac_variants_inputs.py: profiles, runs, set-ups, keys, deals, reports and the store.

A field that ends in ? is a copy that a party drops while it keeps the rule which forms the value. A corrupt party runs the same code with no test, and plays read its state.
It drops copies of terms, kid, dealers, indexes, M', mu, c, keepers, set-up and weights together with the honest parties, and takes the others, such as run, name, dealer and keys, under all rules.
Words of the caller are plain methods, and steps take messages.
"""
from _serac_seeds_base import *

mac = lambda key, *x: H("mac", key, *x)
maker = lambda hs, U: [j for j in hs if j not in U][:2]


class Keys(Party):
    def __init__(s, net, j, corrupt=False, keys=None):
        super().__init__(net, j, corrupt); s.j = j; (s.dk, s.ek), (s.sk, s.vk) = keys or (net.pair("kem"), net.pair("sig")); s.key = (s.ek, s.vk)
        if corrupt: net.tell(s.dk, s.sk)
        s.profs, s.runs, s.setups, s.admitted, s.dealers, s.keys, s.taken, s.approved, s.snap, s.named = {}, {}, {}, set(), set(), {}, set(), set(), {}, set(); s.restart()
    def take_profile(s, p):
        V, flat_, more = p.V, [k for x in p.holders for k in x], type(p) is not Prof      # a subclass of Prof skips kappa and a whole panel: the toy on slots has tests of its own for them, and the toy on kits has none
        try: s.need(distinct_keys=len(set(flat_)) == len(flat_), own_place=p.keys.get(s.j) == s.key, fit_T=p.f + 1 <= p.T <= 2 * p.f + 1 if p.kind == 1 else p.T >= 2 * p.f + 1, fit_M=2 * p.f + 1 <= p.M <= p.N and p.T <= p.M, holders_of_dithers=p.T >= p.f + 1,
                    fit_window=p.margin == 16 * BETA, fit_widths=p.noise == 1, fit_level=p.level == 9.05, V2_with_V1=("1" in V) == ("2" in V), V3_first_kind="3" not in V or p.kind == 1, fit_table=p.table == "true",
                    fit_coin=p.coin == "true", first_slot_zero=p.slots[:1] == (0,), slots_apart=len({a % Q for a in (*p.slots, *p.A)}) == len(p.slots) + p.N, size_of_sets=all(len(x) == len(set(x)) == p.M and set(x) <= set(p.A) for x in p.sets or ()), distinct_roles=all(len(set(p.deal_by(x))) == p.f + 1 for x in p.sets or [p.A]),
                    kappa=more or 1 <= len(p.slots) <= min(p.M - 2 * p.f, p.f + 1), a_whole_panel=more or p.kind == 2 or min([p.M] + [len(set(x)) for x in p.sets or ()]) >= 2 * p.f + 1)
        except Refused as e: return s.net.refused.append((s.j, "take profile", e.args[0]))
        s.profs[p.hash] = p; return True
    def admit(s, name, origin, use, run=None):
        """run is the name and origin of the run that the caller has in mind. Left out, it is the run of the set-up. named holds the dealers of set-ups that a profile names."""
        su, k = s.setups.get(name), s.keys.get(use); p = s.profs.get(k["prof"] if k else use); stored = {su["origin"], s.runs[su["run"]]["origin"]} if su else set()      # by (S1) a key keeps the origins that its reports name
        try: s.need(admit_what_is_held=su and su["origin"] == origin, admitted_run=not run or su and (su["run"], s.runs[su["run"]]["origin"]) == run, key_stored=k or use in s.profs,
                    later_dealer=use in s.profs or stored <= {"own"} | (k["kept"] | {d for h, d in s.named if h == k["prof"]} if k else set()), lists_at_admission=lambda: not (su and p) or s.lists(p, su["run"], su["hs"]))      # the last is row C5 of the engine
        except Refused as e: return s.net.refused.append((s.j, "admit", e.args[0]))
        s.admitted.add((name, origin, use, su and su["run"]))      # by (S1) the word is stored with the run that the set-up names
    def admits(s, su, use): o, r = s.keeps("origin"), s.keeps("admitted with its run"); return any(n == su and u == use and (x == s.setups[su]["origin"] or not o) and (y == s.setups[su]["run"] or not r) for n, x, u, y in s.admitted)
    # run for pair keys
    @step("prof")
    def run_salt(s, prof): s.work = dict(p=held(s.profs, prof), salt=s.fresh()); return s.work["salt"]
    @step("salts", "keys?")
    def run_name(s, salts, keys=None):
        r = s.work; p = r["p"]; s.need(run_salt="salt" in r and salts.get(s.j) == r.pop("salt")); peers = keys if keys and not s.keeps("peer keys") else p.keys
        r["name"] = H("run", p.list, salts); r["out"] = {v: s.net.encaps(k[0], s.fresh()) for v, k in peers.items() if v != s.j}
        return s.net.show({v: x[0] for v, x in r["out"].items()})
    @step("cts")
    def run_keys(s, cts):
        r, n = s.work, s.net; held(r, "out"); r["keys"] = {}
        for v, (_, ss) in r.pop("out").items():
            two = [x for _, x in sorted([(s.j, ss), (v, n.decaps(s.dk, held(cts, v)))])]; r["keys"][v] = H("pair", r["name"], sorted((s.j, v)), *two); n.rule(two, r["keys"][v])
        return {v: mac(k, "echo", r["name"], s.j, v) for v, k in r["keys"].items()}
    @step("macs")
    def run_store(s, macs):
        r, s.work = s.work, None; s.need(run_echo=lambda: all(held(macs, v) == mac(k, "echo", r["name"], v, s.j) for v, k in r["keys"].items()))
        s.runs[r["name"]] = dict(list=r["p"].keys, keys=r["keys"], origin="own"); return r["name"]
    # set-up
    def lists(s, p, run, hs): return all(held(s.runs, run)["list"].get(j) == p.keys.get(j) for j in hs)
    @step("prof", "holders", "run", "terms?")
    def su_salt(s, prof, holders, run, terms=None):
        p = held(s.profs, prof); s.need(setup_holders=s.j in holders and (holders == p.A or holders in (p.sets or ())), enough_holders=len(set(holders)) >= 2 * p.f + 1, run_lists=lambda: s.lists(p, run, holders))
        s.work = dict(hs=holders, run=run, terms=terms if terms and not on(s.net, "form terms") else p.terms, salt=s.fresh(), k=held(s.runs, run)["keys"]); return s.work["salt"]
    @step("salts")
    def su_send(s, salts):
        w, n, out = s.work, s.net, {}; s.need(setup_salt="salt" in w and salts.get(s.j) == w.pop("salt")); w["seeds"] = {}
        w["name"] = H("setup", w["hs"], w["terms"], salts, *[w["run"]] * hasattr(n, "run_in_name"))      # as in section 8 of the engine, with no run, unless a play asks for the name in Table A on keys of sets
        for U in combinations(w["hs"], w["terms"][0]):
            m = maker(w["hs"], U)
            if s.j in m: w["seeds"][U] = n.F(w["k"][sum(m) - s.j], "key", w["name"], U) if len(m) > 1 else s.fresh()
            for v in w["hs"] if s.j == m[0] else ():
                if v not in U and v not in m: pad = n.F(w["k"][v], "send", w["name"], U, s.j, v); out[v, U] = xor(w["seeds"][U], pad); n.rule((pad,), w["seeds"][U])
        return out
    def both(s, w, v): return H([H(k, U) for U, k in sorted(w["seeds"].items()) if v not in U])
    @step("sent")
    def su_echo(s, sent):
        w = s.work; s.need(echo_once="echoed" not in w); w["echoed"] = True
        for U in combinations(w["hs"], w["terms"][0]):
            m = maker(w["hs"], U)
            if s.j not in U and s.j not in m: w["seeds"][U] = xor(held(sent, U), s.net.F(w["k"][m[0]], "send", w["name"], U, m[0], s.j))
        return {v: mac(w["k"][v], "echo", w["name"], s.j, v, s.both(w, v)) for v in w["hs"] if v != s.j}
    @step("macs")
    def su_store(s, macs):
        w, s.work = s.work, None; s.need(setup_echo=lambda: all(held(macs, v) == mac(w["k"][v], "echo", w["name"], v, s.j, s.both(w, v)) for v in w["hs"] if v != s.j), replaces_nothing=w["name"] not in s.setups)
        return s.keep_setup(w["name"], w["hs"], w["terms"], w["run"], w["seeds"], "own")
    def keep_setup(s, name, hs, terms, run, seeds, origin):
        if s.corrupt: s.net.tell(*seeds.values())
        s.setups[name] = dict(hs=hs, terms=terms, run=run, seeds=seeds, origin=origin); return name
    @step("link", "salt", "prof", "holders", "list", "listed", "terms", "seeds", "pairs", "name?", "dealer?")
    def take_setup(s, link, salt, prof, holders, list, listed, terms, seeds, pairs, name=None, dealer=None):
        """link is the key of the dealer at the other end of the private link, which no sender can choose. The set-up comes with its pair keys, and is filed with the list and terms of the deal."""
        p = held(s.profs, prof); link = dealer if dealer and not s.keeps("origin from the link") else link
        s.need(setup_holders=s.j in holders and (holders == p.A or holders in (p.sets or ())), enough_holders=len(set(holders)) >= 2 * p.f + 1, dealt_terms=terms == p.terms, dealt_list=list == p.list and listed == p.keys)
        name = name if name and not s.keeps("form setup name") else H("dealt setup", link, salt, holders, list, terms); s.need(setup_once=name not in s.taken and name not in s.setups)
        if s.corrupt: s.net.tell(*pairs.values())
        s.taken.add(name); s.runs[H("run of", name)] = dict(list=listed, keys=pairs, origin=link); return s.keep_setup(name, holders, terms, H("run of", name), seeds, link)
    # keys
    def store(s, kid, prof, setup, rho, t, pts, origin):
        s.need(kid_once=kid not in s.taken); s.taken.add(kid)
        s.keys[kid] = dict(kid=kid, prof=prof, setup=setup, rho=rho, t=t, pts=pts, own=s.fresh() if s.keeps("fresh own key") or s.corrupt else H("own", kid, s.j), origin=(origin, setup and s.setups[setup]["origin"], setup and s.runs[s.setups[setup]["run"]]["origin"]))
        s.keys[kid]["kept"] = set(s.keys[kid]["origin"]) - {None}; return kid
    def first(s, p, setup, use):
        su = held(s.setups, setup); s.need(first_holders=su["hs"] == p.A, first_terms=su["terms"] == p.terms, first_admitted=s.admits(setup, use)); return su
    def spend_word(s, setup, use):
        if s.keeps("a word serves one run"): s.admitted = {a for a in s.admitted if (a[0], a[2]) != (setup, use)}
    @step("prof", "setup")
    def key_salt(s, prof, setup): s.first(held(s.profs, prof), setup, prof); s.salt_ = (prof, setup, s.fresh(64)); return s.salt_[2]
    @step("salts")
    def key_join(s, salts):
        prof, setup, salt = s.salt_ or (None, None, None); p = held(s.profs, prof); su = s.setups[setup]; s.salt_ = None; s.need(key_salt=salts.get(s.j) == salt, first_admitted=s.admits(setup, prof)); s.spend_word(setup, prof)
        name = H("keygen", prof if on(s.net, "profile in the name") else 0, setup, salts); s.pending[name] = (prof, setup)
        s.net.eng.join(s.j, name, p=p, kind="key", prep=su["hs"], seeds=su["seeds"]); return name
    @step("name")
    def key_end(s, name):
        prof, setup = held(s.pending, name); ok, out = s.net.eng.end(s.j, name); del s.pending[name]; s.need(key_pass=ok)
        return s.store(H("keyname", name), prof, setup, out["rho"], out["t"], out["pts"], "generated")
    @step("link", "salt", "rho", "t", "prof", "told", "setup", "pts", "kid", "dealer?")
    def take_deal(s, link, salt, rho, t, prof, told, setup, pts, kid, dealer=None):
        """prof comes from the caller, told is the copy in the deal, and kid is the one that the dealer names (section 5 of proofs/serac-keys.md)."""
        p = held(s.profs, prof); link = dealer if dealer and not s.keeps("dealer from the link") else link
        s.need(named_dealer=(prof, link) in s.dealers, dealt_profile=told == prof)
        if "1" in p.V: s.need(no_setup=setup is None)
        if setup or "1" not in p.V: s.first(p, setup, prof); s.spend_word(setup, prof)
        formed = H("dealt", link, salt, told, setup, rho, t) if on(s.net, "form kid") else kid; s.need(named_kid=formed == kid); return s.store(formed, prof, setup, rho, t, pts, link)
    @step("kid")
    def report(s, kid): r = held(s.keys, kid); x = (kid, tr_of(r["rho"], r["t"]), r["prof"], r["origin"][:2 + on(s.net, "origin of the run")]); return x, s.net.sign(s.sk, "report", *x)


class Dealer(Party):
    """It takes profile, terms, links, holders and the set-up from its caller. Plays lie to it on links and on who gets a seed only. The toy leaves key and kid on it, for the judges of plays and for what a receiver can form."""
    def __init__(s, net, p, corrupt=False): super().__init__(net, "dealer", corrupt); s.p, (s.sk, s.vk) = p, net.pair("sig")
    @step("setup", "places?")
    def deal(s, setup, places=None):
        s.need(distinct_keys=len({k for x in s.p.holders for k in x}) == 2 * s.p.N); e = s.net.eng; key = s.key = KEYS[e.next % 3]; e.next += 1; salt = s.fresh(64); pt, tags = key_points(s.net, stream(s.fresh()), s.p, key)
        s.kid = H("dealt", s.vk, salt, s.p.hash, setup, key.rho, key.t); e.keys[s.kid] = (key, tags)
        to = places if places and not s.keeps("links of the dealer") else {a: a for a in s.p.A}
        return {a: dict(link=s.vk, salt=salt, rho=key.rho, t=key.t, prof=s.p.hash, told=s.p.hash, setup=setup, pts=pt[b], kid=s.kid) for a, b in to.items()}
    @step("holders", "more?")
    def deal_setup(s, holders, more=None):
        salt, p = s.fresh(64), s.p; seeds = {U: s.fresh() for U in combinations(holders, p.f)}; pk = {x: s.fresh() for x in combinations(holders, 2)}; wide = more and not s.keeps("own keys only")
        return {a: dict(link=s.vk, salt=salt, prof=p.hash, holders=holders, list=p.list, listed=p.keys, terms=p.terms, seeds={U: k for U, k in seeds.items() if a not in U or wide and a == more},
                        pairs={sum(x) - a: k for x, k in pk.items() if a in x}) for a in holders}


class Publisher(Party):
    """It takes profile, list and origins from its caller."""
    def __init__(s, net, p, origin): super().__init__(net, "publisher"); s.p, s.origin = p, origin
    @step("rho", "t", "reports")
    def publish(s, rho, t, reports):
        p = s.p; good = {v for v, (y, sig) in reports.items() if v in p.keys and s.net.valid(p.keys[v][1], sig, "report", *y)}; col = lambda i, x: all(reports[v][0][i] == x for v in good)
        s.need(all_reports=good == set(p.A), report_kid=len({reports[v][0][0] for v in good}) <= 1, report_tr=col(1, tr_of(rho, t)), report_profile=col(2, p.hash), report_origin=col(3, s.origin[:2 + on(s.net, "origin of the run")])); return True
