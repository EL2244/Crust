#!/usr/bin/env python3
"""False blame and silence in sessions of Rime, caused by a network or a stranger with no key.
Run: python3 attacks-rime-blame.py      (it imports code/rime/reference)

Signers and coordinator are honest and run the reference at 2 of 3, in the suites 1 (masked), 2 (accept bits first),
9 (open) and 14 (clear). The specification leaves the link and the host to the caller, so they are written here. A reply
travels with a tag under a key that its party shares with the coordinator. Two rules concern this tag: the coordinator
tests it (authentic), and it covers step and request (tied). A reply whose tag fails counts as silence. The network
reads, changes, holds and replays bytes, and has no link key. A party is blamed if a test of the coordinator fails on
its value, which in the suites 9 and 14 convicts it. There a silent party is a suspect, and the tables show this too."""
from _rime_play import *

S, VICTIM = (1, 2), 2


class Silence(Exception): pass


def watched(co, *a, read=sign.Session.read, **k):
    """Keeps the coordinator in sight, so that its suspects can be read after it stops."""
    Wire.co = co
    return read(co, *a, **k)


sign.Session.read = watched


class Wire(honest.World):
    """The honest runs of the reference, with each reply sent over a link."""

    def __init__(self, name, network, drop=(), lie=None):
        super().__init__(fresh(name))
        self.network, self.drop, self.lie = network, drop, lie

    def tag(self, i, step, request, reply):
        covered = [step.encode(), request] * ("tied" not in self.drop)
        return core.HK(b"link", [fresh(f"link key/{i}"), *covered, reply], 32)

    def carry(self, g, label, requests, call):
        step, judged, heard = label.split("/")[-1], g.P.form in ("open", "clear"), {}
        for i, request in requests.items():
            try:
                reply = call(i, request)
            except Abort:
                heard[i] = b""
                continue
            if judged:
                reply = open_form.frame(g, i, honest.STEPS[step], request, reply)
            if self.lie and i == VICTIM:
                reply = self.lie(step, reply)
            packet = self.network(i, step, reply + self.tag(i, step, request, reply))
            reply = packet[:-32]
            if "authentic" not in self.drop and packet[-32:] != self.tag(i, step, request, reply):
                reply = b""
            heard[i] = open_form.heard(g, i, honest.STEPS[step], request, reply) if judged else reply
        if not judged and b"" in heard.values():
            raise Silence
        return heard

    def outcome(self, key):
        shares = {i: key.shares[i] for i in S}
        try:
            if key.P.form == "clear":
                sig = self.sign_clear(key.seeds, shares, b"", b"m", 0, sessions=1)
            else:
                sig = self.sign(shares, b"", b"m", sessions=1)
        except Silence:
            return "silence"
        except Abort as e:
            return f"blames {e.party}" if e.party else "silence, suspects %d" % tuple(self.co.suspects()) if "silence" in str(e) else "fails"
        return "signs" if sig and verifies(key.g, b"m", sig) else "fails"


def quiet(i, step, packet): return packet
def flipped(b, at): return b[:at] + bytes([b[at] ^ 1]) + b[at + 1:]


print("One bit of a reply of the honest party 2 is changed. The last column is a control: party 2 is corrupt and sends")
print("these bytes itself, under a true tag.")
print("suite | step and field | no change | network, link not authentic | network, authentic link | the party itself")
for byte, places in ((1, [("reveal", "seed of the pad", 0), ("sign", "accept bit", 0)]),
                     (2, [("reveal", "seed of the pad", 0)]),
                     (9, [("commit", "digest of a seed", -65), ("reveal", "audited seed", 48), ("sign", "last byte", -1)]),
                     (14, [("commit", "digest of a seed", -65), ("reveal", "seed of the pad", 0), ("sign", "last byte", -1)])):
    key = born(byte, 2, 3)
    head = 64 * (key.P.form in ("open", "clear"))
    for step, field, at in places:
        def change(s, reply): return flipped(reply, at + head if at >= 0 else len(reply) + at) if s == step else reply
        def network(i, s, packet): return change(s, packet[:-32]) + packet[-32:] if i == VICTIM else packet
        row = [Wire(f"flip/{byte}", quiet).outcome(key), Wire(f"flip/{byte}", network, ["authentic"]).outcome(key),
               Wire(f"flip/{byte}", network).outcome(key), Wire(f"flip/{byte}", quiet, lie=change).outcome(key)]
        print(byte, "|", step + ",", field, "|", " | ".join(row))
        assert row == ["signs", "blames 2", "silence, suspects 2" if head else "silence", "blames 2"]


def late(byte, step, drop):
    """The network holds a reply of party 2 back, and delivers it in the next session in place of the new one."""
    held = []

    def network(i, s, packet):
        if (i, s) != (VICTIM, step):
            return packet
        held.append(packet)
        return held[0] if len(held) > 1 else bytes(32)
    key = born(byte, 2, 3)
    assert Wire(f"late/{byte}/first", network, drop).outcome(key) == "silence"
    return Wire(f"late/{byte}/second", network, drop).outcome(key)


print("\nA true reply of party 2, with its true tag, comes late and meets the request of another session.")
print("suite | step | tag on the reply alone | tag on step, request and reply")
for byte, step in ((1, "reveal"), (2, "reveal")):
    row = late(byte, step, ["tied"]), late(byte, step, [])
    print(byte, "|", step, "|", " | ".join(row))
    assert row == ("blames 2", "silence")


class Host:
    """It serves a signer to requesters. Under the rule known a request needs the word of a listed coordinator, which
    stands for an authenticated transport. Under the rule bounded it holds at most 64 states. Offer and Commit each add one."""

    def __init__(self, share, drop): self.signer, self.drop, self.draws = sign.Signer(share), drop, 0

    def ask(self, requester, step, request=b""):
        if "known" not in self.drop and requester != "coordinator":
            return None
        self.draws += 1
        draw = fresh(f"host/{self.signer.i}/{self.draws}", 48)
        if step in ("offer", "commit") and "bounded" not in self.drop and len(self.signer.states) >= 64:
            return None
        try:
            return {"offer": lambda: self.signer.offer(draw), "commit": lambda: self.signer.commit(request, draw), "reveal": lambda: self.signer.reveal(request, yes),
                    "sign": lambda: self.signer.sign(request)}[step]()
        except Abort:
            return None


def served(drop, move, sessions=3):
    """Sessions under an honest coordinator. A stranger reads the requests to party 2 on the way and is faster."""
    key, signed = born(1, 2, 3), 0
    hosts = {i: Host(key.shares[i], drop) for i in S}
    if move == "offers":
        for _ in range(1000):
            hosts[VICTIM].ask("stranger", "offer")
    if move == "commits":      # Each reply to Commit ends with the next handle.
        reply = hosts[VICTIM].ask("stranger", "offer")
        for _ in range(80):
            reply = reply and hosts[VICTIM].ask("stranger", "commit", reply[-64:] + bytes(32))
    for n in range(sessions):
        def round_(step, requests):
            if step == move:
                hosts[VICTIM].ask("stranger", step, requests[VICTIM][:64])      # the handle alone, which is no whole request
            replies = {i: hosts[i].ask("coordinator", step, b) for i, b in requests.items()}
            if None in replies.values():
                raise Silence
            return replies
        try:
            co = sign.Session(key.g, round_("offer", dict.fromkeys(S, b"")))
            co.take_commitments(round_("commit", co.commit_requests({i: fresh(f"salt/{n}/{i}") for i in S})))
            sig = co.finish(round_("sign", co.sign_requests(round_("reveal", co.reveal_requests(b"", b"m")))))
            signed += bool(sig) and verifies(key.g, b"m", sig)
        except Silence:
            pass
    return signed, len(hosts[VICTIM].signer.states)


print("\nA stranger with no key reaches the host of party 2. Suite 1, three sessions, nobody is blamed.")
print("move | rule dropped | sessions that sign | states that party 2 holds at the end")
for move, words in (("commit", "a handle alone at Commit"), ("reveal", "at Reveal"), ("sign", "at Sign"), ("offers", "1,000 offers"),
                    ("commits", "an offer and 80 commits")):
    for drop in (["known"], ["known", "bounded"], []) if move in ("offers", "commits") else (["known"], []):
        signed, states = served(drop, move)
        print(words, "|", " and ".join(drop) or "none (control)", "|", signed, "of 3 |", states)
        assert signed == (0 if drop == ["known"] else 3) and (states > 64) == ("bounded" in drop)
