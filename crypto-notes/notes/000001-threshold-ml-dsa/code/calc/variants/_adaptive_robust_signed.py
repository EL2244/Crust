"""Signed messages and judges, for adaptive_robust_inputs.py. A record holds the digest, f and the identity keys of a committee."""
from _inputs_kit import *

FIRST, LACK = ("hello", "life", "channel"), ("refusal", "lack")


def forms(p, rule):
    """A rule on how a value is formed. Corrupt parties follow it too, unless a play says otherwise."""
    p.net.met.add(rule)
    return rule not in p.net.drop


def bare(x):
    """A body with the signatures inside it left out."""
    if isinstance(x, dict):
        return {k: bare(v) for k, v in x.items() if k != "sig"}
    return [bare(y) for y in x] if isinstance(x, (list, tuple)) else x


def line(p, digest, kind, view, request, body): return ("message", digest, kind, view, request, H(bare(body) if forms(p, "bare body") else body))


class Signer(Party):
    """Needs s.rec, s.me and s.sk."""

    def seal(s, kind, view, request, body):
        """The signed message. request is the request field."""
        if kind in FIRST and forms(s, "first messages") or kind in LACK and forms(s, "words of lack") or kind == "mark" and forms(s, "messages of a move"):
            return dict(by=s.me, kind=kind, body=body)
        return dict(by=s.me, kind=kind, view=view, request=request, body=body, sig=s.net.sign(s.sk, *line(s, s.rec["digest"], kind, view, request, body)))

    def verdict(s, accused):
        return dict(by=s.me, accused=accused, sig=s.net.sign(s.sk, "verdict", s.rec["digest"] if forms(s, "digest in a verdict") else 0, accused if forms(s, "accused in a verdict") else 0))


class Reader(Party):
    """The test on a signed message, which verifiers and judges share. Needs s.rec."""

    def form(s, ok):
        if not ok:
            raise Refused("form")

    def read(s, m, by, rule="message_signed"):
        s.form(isinstance(m, dict) and {"by", "kind", "view", "request", "body", "sig"} == set(m) and m["by"] == by and by in s.rec["vk"])
        s.need(**{rule: s.net.valid(s.rec["vk"][by], m["sig"], *line(s, s.rec["digest"], m["kind"], m["view"], m["request"], m["body"]))})
        return m["body"]


class Judge(Reader):
    def __init__(s, net, rec):
        Party.__init__(s, net, "judge")
        s.own = rec

    def record(s, told): s.rec = s.own if told is None or s.keeps("record of the judge") else told

    @step("accused", "one", "two", "rec?")
    def two_bodies(s, accused, one, two, rec=None):
        s.record(rec)
        a, b = s.read(one, accused), s.read(two, accused)
        s.need(one_kind=one["kind"] == two["kind"], one_view=one["view"] == two["view"], one_request=one["request"] == two["request"])
        strip = bare if forms(s, "bare body") else lambda x: x
        s.need(bodies_differ=H(strip(a)) != H(strip(b)))
        return dict(named=accused)

    @step("accused", "verdicts", "rec?")
    def count(s, accused, verdicts, rec=None):
        s.record(rec)
        text = ("verdict", s.rec["digest"] if forms(s, "digest in a verdict") else 0, accused if forms(s, "accused in a verdict") else 0)
        ok = [v["by"] for v in verdicts if v["by"] in s.rec["vk"] and (not s.keeps("verdict signed") or s.net.valid(s.rec["vk"][v["by"]], v["sig"], *text))]
        s.need(verdict_count=len(set(ok) if s.keeps("distinct verdicts") else ok) > s.rec["f"])
        s.form(ok)
        return dict(named=accused)
