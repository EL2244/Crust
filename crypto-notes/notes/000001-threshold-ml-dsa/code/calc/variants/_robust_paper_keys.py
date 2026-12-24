"""Profiles, set-ups, deals, requests, stores, repairs and reports (Tables A and B), and the requests that the levers change (Table C)."""
from _robust_paper_holder import *


def setup_name(prof, origin, salt): return H("set-up", origin, salt, prof["N"], prof["f"], prof["claims"])
def dealt_name(vk, salt, prof, su, rho, t): return H("dealt", vk, salt, prof, su, rho, t)
def tr(rho, t): return H("tr", rho, t[0])      # t is a pair, and the public key fixes its first part only


class Holder(Base):
    def caller(s, prof, dealer=None):
        """Words of the caller: the profile, and the dealer at the end of the link."""
        s.prof, s.dealer = prof, dealer

    @step("claims")
    def offer(s, claims):
        s.need(keys_for_claims_from_the_caller=False)
        if claims[s.j - 1] != s.vk or len(set(claims)) < s.prof["N"]: raise Refused("own key")
        s.prof = s.prof | dict(claims=claims)

    def ideal_setup(s, su, seeds): s.disk["setups"][su] = dict(seeds=seeds, origin="own", claims=s.prof["claims"])

    @step("link", "salt", "terms", "seeds", "name?")
    def take_seeds(s, link, salt, terms, seeds, name=None):
        if set(seeds) != {U for U in combinations(range(1, s.prof["N"] + 1), s.prof["f"]) if s.j not in U}: raise Refused("form")
        s.need(link_of_the_dealer=link == s.dealer, copies_in_a_deal=terms == (s.j, s.prof["N"], s.prof["f"], s.prof["claims"]))
        su = setup_name(s.prof, s.dealer, salt) if s.keeps("name of a dealt set-up") or name is None else name
        s.need(seeds_once=su not in s.disk["setups"])
        s.disk["setups"][su] = dict(seeds=seeds, origin=s.dealer, claims=s.prof["claims"]); s.seeds.pop(su, None)
        return su

    @step("link", "su", "salt", "rho", "t", "points", "name?")
    def take_key(s, link, su, salt, rho, t, points, name=None):
        if su not in s.disk["setups"] or set(points) != {(i, u) for i in range(3) for u in range(1, s.prof["f"] + 2)}: raise Refused("form")
        s.need(origin_in_the_profile=s.prof["origin"] == "dealer", link_of_the_key=link == s.dealer, admitted_for_a_deal=lambda: s.admits(su), keys_for_claims_at_a_deal=s.tied(su))
        kid = dealt_name(s.dealer if s.keeps("dealer in a dealt name") or name is None else name, salt, s.prof, su, rho, t)
        s.need(key_once=kid not in s.disk["keys"])
        s.disk["keys"][kid] = dict(su=su, prof=s.prof, rho=rho, t=t, points=points, by="deal", origin=(s.dealer, s.disk["setups"][su]["origin"]))
        return kid

    @step("su", "to")
    def stored(s, su, to):
        """A word on an ideal link, for which a signature stands."""
        if su not in s.disk["setups"] or not s.tied(su): raise Refused("set-up")
        s.need(admitted_for_a_report=lambda: s.admits(su))
        x = s.disk["setups"][su]; x["told"] = True; keeps = "result" in x
        return s.lie(("stored", to), (keeps, s.sign("link", "stored", s.j, to, kid0(s.prof, su), keeps)))

    @step("su", "words")
    def gather(s, su, words):
        if su not in s.disk["setups"]: raise Refused("set-up")
        s.need(keys_for_claims_before_a_run=s.tied(su), admitted_for_a_run=lambda: s.admits(su))
        good = {j: k for j, (k, g) in words.items() if 1 <= j <= s.prof["N"] and s.n.valid(s.prof["claims"][j - 1], g, "link", "stored", j, s.j, kid0(s.prof, su), k)}
        s.need(reports_on_the_set_up=len(good) == s.prof["N"] or s.forms("holders that keep the result") and sum(good.values()) > s.prof["f"])
        s.disk["setups"][su]["result"] = True

    def drop(s, su):
        """A word of the caller."""
        if not (s.keeps("no drop after the report") and "told" in s.disk["setups"][su]): del s.disk["setups"][su]

    @step("kid", "su")
    def draw(s, kid, su):
        if kid not in s.disk["keys"] and kid != kid0(s.prof, su): raise Refused("kid0")
        if su not in s.disk["setups"] or kid in s.disk["keys"] and not s.held(kid): raise Refused("set-up")
        if kid in s.disk["keys"]: s.need(kid_fixes_the_set_up=s.held(kid)["su"] == su)
        elif s.prof["origin"] == "base":
            if not s.tied(su): raise Refused("set-up")
            s.need(admitted_in_the_base=lambda: s.admits(su))
        else: s.need(keys_for_claims_before_a_run=s.tied(su), admitted_for_a_run=lambda: s.admits(su), origin_in_the_profile=s.prof["origin"] != "dealer", reports_on_the_set_up=s.prof["origin"] != "names" or "result" in s.disk["setups"][su])
        s.salt = (kid, su, s.fresh())
        return s.salt[2]

    def listed(s, req):
        Q, f = req["prep"], s.prof["f"]
        if not set(Q) <= set(range(1, s.prof["N"] + 1)): raise Refused("form")
        s.need(preparers_in_order=list(Q) == sorted(Q), each_preparer_once=len(set(Q)) == len(Q), enough_preparers=len(set(Q)) > 2 * f)
        if req["kind"] == "keygen":
            s.need(name_for_kid=req["kid"] == kid0(s.prof, req["su"]), form_from_the_profile=req["lock"] == (s.prof["origin"] == "names") and (req["lock"] or len(Q) == s.prof["N"]))
            if set(req) != {"kind", "kid", "su", "prep", "salts", "lock", "fam", "carried"} or req["fam"] != ("all",) or req["carried"]: raise Refused("form")

    @step("req", "certs")
    def join(s, req, certs):
        salt, s.salt = s.salt, None
        if salt is None or s.j not in req["prep"] or salt != (req["kid"], req["su"], req["salts"][req["prep"].index(s.j)]): raise Refused("salt")
        s.listed(req); fam, lever = req["fam"], s.prof["lever"]
        if req["kind"] == "keygen":
            if s.forms("count at Join"): s.count()
            return s.begin(req, req["kid"], req["su"])
        if set(req) != {"kind", "kid", "su", "prep", "salts", "lock", "fam", "carried", "count"} or req["kind"] != "nonces" or not req["lock"] or not s.held(req["kid"]): raise Refused("form")
        s.need(kid_fixes_the_set_up=s.held(req["kid"])["su"] == req["su"], family_from_the_lever=fam[0] == "batch" if lever == 6 else fam[0] in ("all", {2: "derived", 5: "low"}.get(lever)))
        if fam[0] == "batch": s.need(batch_keys_under_the_own_name=len(fam) == 1)
        if fam[0] == "derived": s.need(list_of_a_derived_family=fam[1:] == (req["kid"], req["prep"]))
        if fam[0] == "low": s.need(certificates_in_a_request=lambda: s.certified(req["kid"], fam[1], certs), preparers_outside_E=not set(fam[1]) & set(req["prep"]))
        if fam[0] == "low" and (not 0 < len(fam[1]) <= s.prof["f"] or not rising(fam[1])): raise Refused("form")
        for x in req["carried"]:
            y = s.items.get(x["addr"])
            if y is None or y["item"] != x or x["addr"][1] != "part" or y["state"] != "free" or x["prep"] != req["prep"] or y["kid"] != req["kid"]: raise Refused("carried")
            s.need(family_of_a_carried_part=lever == 6 or atoms([((), x["w"])]).pop()[1] == fam)
        s.need(a_part_is_carried_once=len({x["addr"] for x in req["carried"]}) == len(req["carried"]))
        for x in req["carried"]: s.items.pop(x["addr"], None)
        return s.begin(req, req["kid"], req["su"])

    def count(s):
        s.need(cap_on_runs=s.disk["count"] < s.prof["cap"])
        s.disk["count"] += 1

    def message(s, B, pl):
        if pl.name == "rho" and not s.forms("count at Join"): s.count()
        return super().message(B, pl)

    def store(s, v, su, by):
        kid = H("keyname", v.g)
        if v.void and (s.prof["origin"] == "base" or s.keeps("void outputs" if by == "own" else "void view")) or by == "own" and s.keeps("keys for claims at the store") and not s.tied(su): return
        if kid in s.disk["keys"] and s.keeps("repair once"): return kid
        s.disk["keys"][kid] = dict(su=su, prof=s.prof, rho=v.out["rho"], t=(v.out["t"] // 8, v.out["t"] % 8), points={(i, u): s.point(su, to(w, u)) for i, w in enumerate(v.out["key"]) for u in range(1, v.f + 2)},
                                   by=by, origin=(s.prof["origin"], s.disk["setups"][su]["origin"]), g=v.g)
        return kid

    @step("kid")
    def sign_ready(s, kid):
        k = s.held(kid)
        if kid in getattr(s, "early", {}): return s.lie("ready", s.sign(s.early[kid][0], "ready", s.j, s.early[kid][1]))
        if k is None or s.prof["origin"] != "names": raise Refused("kid")
        s.need(signs_for_its_own_batch=k["by"] == "own")
        return s.lie("ready", s.sign(kid0(s.prof, k["su"]), "ready", s.j, k["g"]))

    def vouched(s, req, g, sigs):
        name, tag = kid0(s.prof, req["su"]), lambda j, x: s.n.valid(s.prof["claims"][j - 1], x, name, "ready", j, g)
        s.need(signatures_on_the_digest=lambda: all(tag(j, x) for j, x in sigs), distinct_signers=len({j for j, _ in sigs}) == len(sigs), signers_prepared={j for j, _ in sigs} <= set(req["prep"]), enough_signers=len(sigs) > s.prof["f"])

    @step("req", "replies", "sigs", "g?")
    def repair(s, req, replies, sigs, g=None):
        if req["kind"] != "keygen" or req["su"] not in s.disk["setups"] or s.prof["origin"] != "names": raise Refused("form")
        s.need(keys_for_claims_at_a_repair=s.tied(req["su"]), admitted_for_a_repair=lambda: s.admits(req["su"])); s.listed(req)
        v, rest = View(s.prof, req, s.forms), list(replies)
        for stage, _ in v.stages:
            if stage == "round":
                if not rest or set(rest[0]) != {pl.name for pl in v.now}: raise Refused("form")
                v.take(rest.pop(0))
        if not s.keeps("digest from the view"): v.g = g or v.g
        s.vouched(req, v.g, sigs)
        if not s.keeps("a repair keeps no batch"): s.live.setdefault(v.name, Box(v=v, kid=req["kid"], su=req["su"], joined=False, locked=False, dead=False, over="end", sent={}, claimed={}, said=set()))      # a record in memory stays, and a new one holds no pass of Join
        if (kid := s.store(v, req["su"], "repair")): s.disk["keys"][kid]["view"] = dict(req=req, replies=replies, sigs=sigs)
        return kid

    @step("kid")
    def report(s, kid):
        k = s.held(kid)
        s.need(report_after_the_store=k is not None)
        s.need(report_with_the_view=s.prof["origin"] != "names" or "view" in (k or ()))
        if k is None: return dict(kid=kid, **s.live_key(kid))
        return s.lie("report", dict(kid=kid, tr=tr(k["rho"], k["t"]), prof=H(s.prof), origin=k["origin"], su=k["su"], rho=k["rho"], t=k["t"]))

    def live_key(s, kid):
        v = next(B.v for B in s.live.values() if H("keyname", B.v.g) == kid); t = (v.out["t"] // 8, v.out["t"] % 8)
        return dict(tr=tr(v.out["rho"], t), prof=H(s.prof), origin=(s.prof["origin"], "own"), su=v.req["su"], rho=v.out["rho"], t=t)

    @step("kid")
    def show_view(s, kid):
        k = s.disk["keys"].get(kid)
        if k is None or "view" not in k: raise Refused("no view")
        return k["view"]

    @step("req")
    def start(s, req):
        if set(req) != {"kind", "kid", "msg", "prep", "attempt", "gate", "fam", "mode"} or req["kind"] != "signing": raise Refused("form")
        kid, O, f = req["kid"], req["prep"], s.prof["f"]
        a, g = s.items.get(req["attempt"]["addr"]), s.items.get(req["gate"]["addr"])
        if not s.held(kid) or (kid, req["msg"]) not in s.approved or not rising(O) or s.j not in O: raise Refused("request")
        if not (a and g and a["item"] == req["attempt"] and g["item"] == req["gate"] and a["state"] == g["state"] == "free" and a["kid"] == g["kid"] == kid and set(O) <= set(a["item"]["prep"]) & set(g["item"]["prep"])): raise Refused("items")
        s.need(kinds_of_items=(a["item"]["addr"][1], g["item"]["addr"][1]) == ("attempt", "gate"), once_in_a_run=a is not g)
        fa, fg = masks(fam_of(a["item"])), masks(fam_of(g["item"]))
        s.need(enough_signers_online=len(O) > 2 * f, one_family_in_a_run=fa == fg, family_from_memory=req["fam"] == fa)
        s.need(mode_from_the_lever=req["mode"] == "tally" or s.prof["lever"] == 4, Verdict_among_all=req["mode"] == "tally" or len(O) == s.prof["N"])
        g["state"] = ("locked", H("name", req)); a["state"] = "spent"      # an attempt starts one run, also if it stands as the gate
        return s.begin(req, kid, s.disk["keys"][kid]["su"], gate=g, part=a.get("part"))


class Dealer(Party):
    """It deals seeds and a key on private links. A link is named by the key of its dealer."""

    def __init__(s, n, prof, corrupt=False):
        super().__init__(n, "dealer", corrupt); s.n, s.prof, s.vk, s.count = n, prof, n.pair("sig")[1], 0

    @step("claims")
    def offer(s, claims):
        s.need(keys_for_claims_from_the_caller=False)
        s.prof = s.prof | dict(claims=claims)

    def seeds(s):
        salt, k = s.fresh(), {U: s.fresh() for U in combinations(range(1, s.prof["N"] + 1), s.prof["f"])}
        return k, {j: dict(link=s.vk, salt=salt, terms=(j, s.prof["N"], s.prof["f"], s.prof["claims"]), seeds={U: x for U, x in k.items() if j not in U}) for j in range(1, s.prof["N"] + 1)}

    def key(s, su, old=None):
        n, f = s.n, s.prof["f"]; s.count += 1
        src_, salt, rho = s.fresh() if s.keeps("fresh bytes for a deal") or old is None else old, s.fresh(), num(s.fresh())
        val, coef = s.fresh(), lambda i, u, t: n.x(src_, ("poly", i if s.keeps("sharings apart") else 0, u), t)
        key = [n.x(val, "key", i) for i in range(3)]; A = matrix(rho); t = A[0] * key[0] + A[1] * key[1] + key[2]; n.show(t)
        pts = lambda j: {(i, u): key[i] + lsum((coef(i, u, t) * pow(j - slot(u), t, P) for t in range(1, f + 1)), Lin(0)) for i in range(3) for u in range(1, f + 2)}
        s.last = src_
        return key, {j: dict(link=s.vk, su=su, salt=salt, rho=rho, t=(n.val(t) // 8, n.val(t) % 8), points=pts(j)) for j in range(1, s.prof["N"] + 1)}


class Taker(Party):
    """A publisher, or a coordinator or judge that takes a key. Reports come as pairs of a link number and a report."""

    def __init__(s, n, prof, origin): super().__init__(n, "taker"); s.prof, s.origin = prof, origin

    def agree(s, reports, fields):
        s.need(distinct_reporters=len({j for j, _ in reports}) == len(reports), reports_on_one_key=len({repr([r[k] for k in fields]) for _, r in reports}) == 1)
        s.need(profile_in_reports=all(r["prof"] == H(s.prof) for _, r in reports), origin_in_reports=all(r["origin"] == s.origin for _, r in reports))

    @step("rho", "t", "reports")
    def publish(s, rho, t, reports):
        s.agree(reports, ("kid", "tr"))
        if any(r["tr"] != tr(rho, t) for _, r in reports): raise Refused("tr")
        few = s.prof["origin"] == "names" or not s.keeps("count follows the profile")
        s.need(count_of_reports=len(reports) >= (2 * s.prof["f"] + 1 if few else s.prof["N"]))
        return reports[0][1]["kid"]

    @step("reports")
    def take(s, reports):
        s.agree(reports, ("kid", "tr", "su", "rho") + ("t",) * s.keeps("all of t in reports"))
        s.need(reports_to_a_coordinator=len(reports) > s.prof["f"])
        return reports[0][1]
