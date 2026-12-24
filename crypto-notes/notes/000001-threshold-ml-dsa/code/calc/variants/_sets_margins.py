"""The entries of code/calc/margins for Yedoma, Serac and Frazil, carried to another parameter set and profile of sizes.

carry(entry, set, profile, links, core) rewrites the sizes in each term. links names the source of pair keys and seeds.
"""
import ast
import copy
import importlib
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "margins"))
from _sets_profile import Q  # noqa: E402

mg, _model = importlib.import_module("_margins"), importlib.import_module("_model")

FILES = [os.path.join(HERE, "..", "margins", "_data", f + ".json") for f in
         ("yardstick", "hidden", "rime-gyre", "short-keys", "aggregates-seeds", "explored", "further")]
INSTANCES, DESIGNS = mg.load(FILES)
for s in (44, 65, 87):
    for part, inst in _model.STANDARD[f"ML-DSA-{s}"].items():
        INSTANCES.setdefault(f"{part}-{s}", dict(inst, self_target=part == "stmsis"))
    INSTANCES.setdefault(f"mldsa-{s}", {"kind": "STD", "name": f"ML-DSA-{s}"})
for b in (255, *range(128, 1025, 8)):
    INSTANCES.setdefault(f"key-{b}", {"kind": "SYM", "bits": b, "type": "key"})
    INSTANCES.setdefault(f"collision-{b}", {"kind": "SYM", "bits": b, "type": "collision"})
PRICERS = {name: mg.Pricer(INSTANCES, DESIGNS, m) for name, m in mg.models().items()}
MODELS = ("core", "rough", "gates", "q40", "q64")
KEM = {1568: ("mlkem-1024", 174.8), 1088: ("mlkem-768", 164.8)}
CLAIM = {4627: "mldsa-87", 3309: "mldsa-65"}
CHALLENGE_DIGEST = {44: 256, 65: 384, 87: 512}


def stock(s, model):
    """The level of one stock key of the set s: the terms of the yardstick. Its other terms lie far below on all sets."""
    terms = [{"instance": i, "role": "core"} for i in (f"mlwe-{s}", f"stmsis-{s}", "key-256", "collision-512")]
    return PRICERS[model].level({"terms": terms})[0]


def entry(name, model, **cell):
    hits = [d for d in DESIGNS if d["id"] == name and d["model"] == model and all(d["setting"].get(k) == v for k, v in cell.items())]
    return hits[0]


# How many ciphertexts the proof pays for, with h = N (all honest approvals count) or h = N - f (the basic notion).
# Lasting ciphertexts count once for all set-ups.
# Each value gives the count for classical queries (Lemma 3'), for quantum ones (Lemma 3), and for classical queries under falls.
LINKS = {"as specified": ("h*(h - 1)",) * 3, "relays": ("h", "2*(h - 1)", "N*(N - 1)/(N - f - 1)"),
         "signed relays": ("h", "(h - 1)", "N*(N - 1)/(N - f - 1)"),
         "signed relays, all keys": ("h/2", "(h - 1)", "N*(N - 1)/(N - f - 1)/2"),
         "lasting relays": ("h/2*2**-S", "(h - 1)*2**-S", "N*(N - 1)/(N - f - 1)/2*2**-S"), "by hand": None}


def _one_list(x):
    """An entry also prices lists of holders that the adversary holds, under the switch H. This keeps the text for H = 0."""
    on = lambda t: isinstance(t, ast.Name) and t.id == "H" or isinstance(t, ast.BoolOp) and isinstance(t.op, ast.And) and on(t.values[0])
    while isinstance(x, str):
        x = x.replace(" or H and Ad == 2", "")
        top = ast.parse(x, mode="eval").body
        hit = next((n for n in ast.walk(top) if isinstance(n, ast.IfExp) and on(n.test)), None)
        if hit is None:
            return x.replace("2**sh", "2**-255").replace("nh + sh", "nh - 255")
        rest = ast.get_source_segment(x, hit.orelse)
        x = rest if hit is top else x[:hit.col_offset] + rest + x[hit.end_col_offset:]
    return x


def one_list(d):
    d["let"] = {k: _one_list(x) for k, x in d["let"].items()}
    for part in ("hash", "stat"):
        d[part] = [h for h in ({**h, "log2": _one_list(h["log2"])} for h in d[part]) if h["log2"] != "-999"]
    for t in d["terms"]:
        t["loss"] = {k: _one_list(x) for k, x in t.get("loss", {}).items()}
    d["terms"] = [t for t in d["terms"] if t["loss"].get("hybrid") != "-999"]
    return d


def _sub(text, pairs):
    for a, b in pairs:
        text = text.replace(a, b)
    return text


def carry(d, s, p, links="as specified", basic=False, core=None, prime=1021, sponge=True, white=False, standard=False,
          kem_as=None, claim_as=None, hybrid=False, named=False, honest_in_level=True):
    """basic: the notion of Lemma 2. named: the input of a pair key also holds both ciphertexts, as with relays. core: replaced numbers of the signer's
    own theorem. white: streams from the whitened cipher (with the count aes = 1). standard: key-only forgery is carried on to the
    standard's own game. hybrid: the counts of Lemma 3 for classical queries too. honest_in_level: honest calls stay in the quantum terms that set the level. kem_as, claim_as: the instance that prices the KEM or the signature on claims."""
    d, both = one_list(copy.deepcopy(d)), named or links != "as specified"
    L, LR, KB, SB, MB, DG, FB = p.ell, p.ell_ring, 8 * p.key, 8 * p.secret, 8 * p.mac, 8 * p.digest, 8 * p.fresh
    P = 60392640 * Q + 1
    dq, dp, dP, nq, np_ = p.degree(Q), p.degree(prime), p.degree(P), p.sums(Q), p.sums(prime)
    lock, kem, fail = min(L, SB), *KEM[p.kem_ct]
    drawn = 379 if s == 65 else 2 * L - 1  # Frazil's step at the challenge: on the other sets only the late coin is left
    honest = "(N - f)" if basic else "N"
    quantum, count = d["model"] == "QROM", None
    if LINKS[links]:
        count = LINKS[links][quantum and not hybrid or hybrid].replace("h", honest)
        if "Ad" in d["counts"] and "relays" in links:  # under falls with no guess of the set
            lasting = "*2**-S" if links == "lasting relays" else ""
            count = f"({'N*(N - 1)' + lasting if quantum or hybrid else LINKS[links][2]} if Ad and Ad != 2 else {count})"
    kem, claim = kem_as or kem, claim_as or CLAIM[p.claim_sig]
    fields = [("11*lq", f"{dq}*lq"), ("26*lp", f"{dp}*lp"), ("6*lP", f"{dP}*lP"), ("9*lq", f"{nq}*lq"), ("20*lp", f"{np_}*lp")]

    def field_sub(x):  # one pass, so that no replaced text is replaced again
        table = dict(fields)
        return re.sub(r"(?<![0-9])(11\*lq|26\*lp|6\*lP|9\*lq|20\*lp)", lambda m: table[m.group(1)], x)

    # bits of the term for a shut value: 8 over two fields on ML-DSA-65, and 4 over the least of four on the other sets
    opened = f"(min({L}, {dq}*lq) - 3)" if s == 65 else f"(min({L}, {LR}, {dq}*lq, {dP}*lP) - 2)"
    digest = lambda x: _sub(x, [("- 512", f"- {DG}"), ("**-512", f"**-{DG}"), ("**-513", f"**-{DG + 1}")])
    let = {}
    for k, x in d["let"].items():
        x = field_sub(x)
        if k == "lp":
            x = f"log2({prime})"
        if k == "call":
            x = _sub(x, [("3*2**-256", f"3*2**-{LR}"), ("(2**-256", f"(2**-{L}")])
        if k == "link":
            x = x.replace("66 - 256", f"{46 + p.numbers} - {L}")
        if k == "km":
            x = f"{p.verdict_bits} if sv else min({L}, {dp}*lp, {dq}*lq)"
        if k == "l":
            x = str(L)
        if k in ("hcT", "hcW"):
            x = _sub(x, [("1 - 256", f"1 - {L}"), ("2**-256", f"2**-{L}")])
        if k == "Col":
            let["Col512"] = x
        if k == "u2":
            let["u2k"] = x.replace("256", str(KB))
        if k in ("nct", "kem"):
            x = f"S + log2({count})" if count else "-999"
            if not sponge:  # the control keeps the count of the entry
                x = d["let"][k]
        if k in ("Col", "hcC", "hcT", "hcW", "hcR", "sw", "salt", "known"):
            x = digest(x)
        let[k] = x
    d["let"] = let
    terms, streams = [], "Nb + log2(6)"
    for t in d["terms"]:
        i = t["instance"]
        if standard and i in ("mlwe-65", "stmsis-65"):  # the stock scheme, and the search for its seed once more (Lemma 5)
            t["instance"] = f"mldsa-{s}" if i == "mlwe-65" else "key-256"
        elif i in ("mldsa-65", "mlwe-65", "stmsis-65"):
            t["instance"] = i.replace("65", str(s))
        elif i == "key-256" and t["role"] == "core" and sponge:  # two of the four steps to derived values have keys of 32 bytes
            t["loss"]["constant"] = "1"
        elif i == "aes-256" and white:
            streams = t["loss"]["hybrid"].split(" if aes")[0]
            continue
        elif i == "key-256" and t["role"] == "machinery":
            t["instance"] = f"key-{KB}"
            t["loss"] = {k: x.replace("else kem", "else S + log2(N*(N - 1))") for k, x in t["loss"].items()}
        elif i == "collision-512":
            t["instance"] = f"collision-{DG}"
        elif i == "mldsa-87":
            t["instance"], t["loss"] = claim, {"keys": f"S + log2({honest})"}
        elif i == "mlkem-1024":
            if not count:
                continue
            t["instance"] = kem
            t["loss"]["hybrid"] = t["loss"]["hybrid"].replace("N*(N - 1)", count)
        terms.append(t)
    if links.startswith("signed") and (quantum or hybrid):  # Lemma 3 reads one key, Lemma 3' none or all
        terms.append({"instance": CLAIM[p.claim_sig], "role": "machinery", "loss": {}})
    elif links == "signed relays, all keys":
        terms.append({"instance": CLAIM[p.claim_sig], "role": "machinery", "loss": {"keys": f"log2({honest})"}})
    if sponge:
        terms.append({"instance": "collision-512", "role": "machinery", "loss": {}})
    d["terms"] = terms
    out = []
    for h in d["hash"]:
        x, short, why = field_sub(h["log2"]), h.get("short", ""), h.get("why", "")
        secret_of_kem = short == "search on link secrets" or "secret of an encapsulation" in why
        if secret_of_kem:
            if not count:
                continue
            if both and quantum and x.startswith(("4 + u2", "(4 + u2)")):  # Lemma 4 on quantum queries, last sentence
                h.pop("root")
                x = "(1 + Th - 256) if not " + ("late" if "late" in let else "0") + " else -999"
            elif both and quantum and "2*nct + Qh" in x:
                continue
            elif not quantum and "relays" in links and not hybrid:  # the solver of Lemma 3' meets a random secret by chance
                x = f"Qh + S + log2({count}) - 256"
        elif "keys or messages" in why:
            x = x.replace("2**Col ", "2**Col512 ")
        elif short in ("search on 32-byte keys", "search on pair keys", "search on seeds", "search on own keys"):
            x = x.replace("256", str(KB)).replace("u2", "u2k")
        elif short in ("search on unsent values", "search on 32-byte salts"):
            x = x.replace("256", str(SB))
        elif short == "search on opened coins":
            x = x.replace("256", str(L))
        elif short == "search on private seeds":
            x = digest(x.replace("384", str(FB)))
        elif short == "search on locks":
            x = digest(_sub(x, [("Qx - 254", f"Qx + 2 - {lock}"), ("2**-255", f"2**(1 - {lock})"),
                                ("Qx - 250", f"Qx - {opened}"), (f"Qh - {dq}*lq", f"Qh - min({L}, {LR}, {dq}*lq, {dP}*lP)")]))
        elif short == "search on set challenges":
            x = _sub(x, [("379", str(drawn)), ("2**-512", f"2**-{2 * L}")])
        elif short != "search on known roundings":
            x = digest(x)
        h["log2"] = x
        out.append(h)
    if sponge:  # a call meets the inner state of a keyed sponge
        out.append({"log2": ("2 + D + " if quantum else "") + "Qh + own - 512", "short": "state of a sponge"})
    if "relays" in links:  # link keys under F, and the values of the relay in the input of a pair key
        terms.append({"instance": f"key-{KB}", "role": "machinery", "loss": {"hybrid": f"S + log2(2*({honest} - 1))"}})
        out.append({"log2": ("3 + D + " if quantum else "1 + log2(3) + ") + f"Qh - {KB}", "short": "search on relayed values"})
    if links == "by hand":  # a call holds the string of its pair
        out.append({"log2": ("2 + D + " if quantum else "") + f"Qh - {KB}", "short": "search on strings"})
    if white:  # 2^31 possible blocks for each stream; a call of the cipher costs an eighth of a call of the hash in gates
        out.append({"log2": ("2 + D + " if quantum else "3 + ") + f"Qh + 1 + {streams} + 31 - 384", "short": "search on whitened streams", "root": quantum})
    d["hash"] = out
    out = []
    for h in d["stat"]:
        x, why = field_sub(h["log2"]), h.get("why", "")
        if white and ("no repeated block" in why or "The same for accounts" in why):  # a factor under 1 + 2^-23 (Lemma 4)
            continue
        if "fails to decapsulate" in why and "Honest calls meet" not in why:
            if not count:
                continue
            x = x.replace("174.8", str(fail)).replace("N*(N - 1)", count)
            if not quantum and not hybrid and links in ("lasting relays", "signed relays, all keys"):  # Lemma 3' doubles the failure rate
                x += " + 1"
        elif "secrets of encapsulations" in why:
            if both or not count:
                continue
        elif "MAC of a set-up" in why:  # kept whole beside the new term for MACs, which is up to two bits loose with relays and more by hand, on the safe side
            x = x.replace("- 256", f"- {min(KB, 256)}")
            out.append({"log2": f"S + log2(3*N*(N - 1)) - {MB}"})
        elif "hedged signer" in why or "low part of t" in why or "own draws" in why or "2%" in why or "matrix does not" in why:
            pass
        elif "MAC" in why or "approvals" in why or "test" in why.lower() and "passes by chance" in why or "tally passes" in why:
            x = x.replace("256", str(MB))
        elif "false tie" in why:
            x = x.replace("- 189.9", f"+ log2(2**(-{nq}*lq) + 2**({46 + p.numbers} - {L}))")
        elif "Mask or Release" in why:
            x = x.replace("- 250", f"- {opened}")
        elif "key of a wrap or lock that has not opened" in why:  # the least field that holds such a key
            x = x.replace(f"- {dq}*lq", f"- min({L}, {LR}, {dq}*lq, {dP}*lP)")
        elif "passes a tag" in why:
            x = x.replace("2**256", f"2**{L}")
        elif "keys and messages" in why:
            x = "Col512"
        else:
            keys = any(w in why for w in ("searches for keys", "search on keys", "hidden key or seed", "roots for keys"))
            bits = KB if keys else 256 if "fails to decapsulate" in why or "two secrets are equal" in why else min(KB, SB)
            x = digest(_sub(x, [("174.8", str(fail)), ("2**-254", f"2**(2 - {lock})"), ("2**-250", f"2**-{opened}"),
                                ("nh - 255", f"nh + 1 - {lock}"), ("384", str(FB)), ("- 379", f"- {drawn}"),
                                ("- 370", f"- {CHALLENGE_DIGEST[s] - 14}"), ("256", str(bits))]))
        h["log2"] = x
        out.append(h)
    if sponge and not quantum and links == "as specified":  # honest calls meet a secret of ML-KEM; with relays they read tables
        out.append({"log2": "own + 1 - 256"})
    if standard and "renyi_fn" in d:  # the step on the low bits of t
        out.append({"log2": str(-127 if s == 44 else -254), "under": d["terms"][0]["loss"], "under_renyi": True})
    d["stat"] = out
    for k, v in (core or {}).items():
        if k in ("let", "counts", "setting"):
            d[k].update(v)
        elif k == "stat":
            for h in d["stat"]:
                for a, b in v.items():
                    if a in h.get("why", ""):
                        h["log2"] = b
        elif k == "numbers":  # (old, new) in all terms
            for a, b in v:
                d["let"] = {name: x.replace(a, b) for name, x in d["let"].items()}
                for h in d["hash"] + d["stat"]:
                    h["log2"] = h["log2"].replace(a, b)
        else:
            d[k] = v
    if quantum and not honest_in_level:
        names = [k for k in ("s", "Th", "Col512", "Col", "hcC", "hcT", "hcW", "hcR", "sw", "salt", "known") if k in d["let"]]
        bare = lambda x: re.sub(r"\b(" + "|".join(names) + r")\b", r"\1_", x)
        for k in names:
            x = bare(d["let"][k])
            d["let"][k + "_"] = re.sub(r"2\*\*\((n|nh)/2\)|2\*\*(n|nh)\b", "0", re.sub(r"\((n|nh) \+ \((call|1 - [0-9]+|-[0-9]+|log2\(2\*\*\(-[^()]*\) \+ 2\*\*-[0-9]+\))\)\)", "(-999)", x))
        for h in d["hash"]:
            h["log2"] = bare(h["log2"])
    return d


def margins(name, s, p, cell, over=None, drop=(), **kw):
    """{model: (margin, the term that binds, online error)}; drop lists terms that are left out."""
    out = {}
    for kind, names in (("ROM", MODELS[:3]), ("QROM", MODELS[3:])):
        try:
            e = entry(name, kind, **cell)
        except IndexError:
            continue
        if (over or {}).get("aes") and not kw.get("white") and "aes" not in e["counts"]:
            continue  # this theorem has no term for streams from plain AES, so it gives no cell
        d = carry(e, s, p, **kw)
        for m in names:
            level, _, binds, _ = PRICERS[m].level(d, over, tuple(drop) or None)
            out[m] = (level - stock(s, m), binds, PRICERS[m].online(d, over))
    return out
