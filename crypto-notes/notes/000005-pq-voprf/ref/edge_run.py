"""Runs one case of edge.json on the reference."""
import json
import os
from edge_tools import *
from sylv.core import digest
from test_ref import apply

DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "vectors")
ERRORS = {pr.InvalidKey: "InvalidKey", pr.InvalidInput: "InvalidInput", pr.InvalidRequest: "InvalidRequest", pr.VerifyError: "VerifyError",
          pr.BlindError: "BlindError", pr.KeyGenError: "KeyGenError", DeserializeError: "DeserializeError"}
blob = lambda b: {"len": len(b), "sha256": digest(b)}
data = lambda x: bytes.fromhex(x) if isinstance(x, str) else bytes.fromhex(x["byte"]) * x["len"]
BASE = {}  # per suite: key and session 0, made without overrides
FILES = {}  # crafted requests by their path in vectors/


class Base:
    def __init__(self, name, J):
        self.J, self.P = J, params.load(name)
        self.sk = bytes.fromhex(J["key"]["sk"])
        self.kt = {}
        self.pk = pr.KeyGen(self.P, self.sk[2:2 + NH], self.kt)[0]
        self.key = pr.load_sk(self.P, self.sk)
        s = self.s0 = {k: J["sessions"][0][k] for k in ("tag", "inputs", "rnd")}
        self.tag, self.inputs, self.bt = data(s["tag"]), [data(i) for i in s["inputs"]], {}
        self.req, self.state = pr.Blind(self.P, self.key, self.tag, self.inputs, data(s["rnd"]), self.bt)
        self.resp = pr.BlindEvaluate(self.P, self.key, self.tag, self.req)
        assert blob(self.pk) == J["key"]["pk"] and blob(self.req) == J["sessions"][0]["request"]


def outcome(f, *a):
    """(value, None) or (None, {"error", "why"}), without "why" if the error has no text."""
    try:
        return f(*a), None
    except tuple(ERRORS) as ex:
        return None, {"error": ERRORS[type(ex)], **({"why": str(ex)} if str(ex) else {})}


def run(c):
    B = BASE[c["suite"]]
    P, op = suite(c["suite"], c.get("params", {})), c["op"]
    with oracle(c.get("oracle", [])):
        if op == "session":
            t, tag = {}, data(c["tag"])
            r, err = outcome(pr.Blind, P, B.key, tag, [data(i) for i in c["inputs"]], data(c["rnd"]), t)
            out = {"restarts": [a["restart"] for a in t["attempts"] if "restart" in a]} if t.get("attempts") else {}
            if err:
                return {**out, **err}
            resp = pr.BlindEvaluate(P, B.key, tag, r[0])
            fin, err = outcome(pr.Finalize, P, r[1], resp)
            return {**out, "request": blob(r[0]), "response": blob(resp),
                    **({"finalize_error": err.pop("error"), **err} if err else {"outputs": blob(b"".join(fin))})}
        if op == "blind_evaluate":
            req = FILES[c["file"]] if "file" in c else B.req
            if "offset" in c:
                req = apply(req, c["offset"], data(c["xor"]))
            r, err = outcome(pr.BlindEvaluate, P, B.key, data(c["tag"]), req)
            return err or {"response": blob(r)}
        if op == "finalize":
            r, err = outcome(pr.Finalize, P, B.state, data(c["response"]))
            return err or {"outputs": blob(b"".join(r))}
        if op == "evaluate":
            k, err = outcome(pr.load_ek, P, data(c["ek"])) if "ek" in c else (B.key, None)
            if err:
                return err
            r, err = outcome(pr.Evaluate, P, k, data(c["tag"]), data(c["input"]))
            return err or {"output": r.hex()}
        if op == "verify":
            return {"valid": pr.Verify(P, B.key, data(c["tag"]), data(c["input"]), data(c["output"]))}
        if op == "derive":
            r, err = outcome(pr.derive_seed, P, data(c["master"]), data(c["label"]))
            return err or {"seed": r.hex()}
        if op == "load_short":
            short = pr.shorten(P, B.pk)
            short = apply(short, c["offset"], data(c["xor"])) if "offset" in c else short
            short = (short + bytes(8))[:len(short) + c.get("grow", 0)]
            r, err = outcome(pr.load_short, P, short, data(c["kid"]))
            return err or {"kid": r.kid.hex()}
        if op == "tag_lift":
            t = {}
            r, err = outcome(pr.TagLift, P, B.key.kid, data(c["tag"]), t)
            return err or {"try": t["tag_try"], "h": t["tag_h"]}
        if op == "keygen":
            t = {}
            r, err = outcome(pr.KeyGen, P, data(c["seed"]), t)
            rs = t["restarts"]
            out = {"restarts": rs if len(rs) < 20 else {x: rs.count(x) for x in sorted(set(rs))}, "all": rs}
            if err:
                return {**out, **err}
            assert pr.ValidateKey(P, r[0]).kid == pr.load_sk(P, r[1]).kid
            return {**out, "pk": blob(r[0]), "sk": r[1].hex()}
        if op == "validate":
            pk = apply(B.pk, c["offset"], data(c["xor"])) if "offset" in c else B.pk
            r, err = outcome(pr.ValidateKey, P, pk)
            return err or {"kid": r.kid.hex()}
        if op == "load_sk":
            r, err = outcome(pr.load_sk, P, data(c["sk"]))
            return err or {"kid": r.kid.hex()}
    raise ValueError(op)
