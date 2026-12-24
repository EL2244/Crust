"""Bytes and small libraries behind the carriers of proofs/gyre-async.md, section 11.1. Used by log_carrier_inputs.py."""
import hashlib

from _inputs_kit import *

DEAL, ECHO, GIVE, VECTOR, PROOF = 2, 8, 9, 15, 16
PRIVATE, ZERO, NAME, LARGEST = (DEAL, GIVE, VECTOR), bytes(8), 28, 400
OPEN, ENTRY_DEAL, MSG, CLOSE = 1, 2, 3, 7
KINDS = {1: b"entry", 2: b"output", 3: b"committee", 4: b"state"}
u32, num = lambda v: v.to_bytes(4, "little"), lambda b: int.from_bytes(b, "little")
message = lambda cls, b: bytes([cls]) + u32(len(b)) + b
digest = lambda use, b: hashlib.shake_256(bytes([len(use)]) + use + b).digest(32)
sid_of = lambda ns, data: hashlib.shake_256(b"sid" + ns + data).digest(8)
name = lambda sid, ty, st, a, la, b, lb: sid + bytes([ty, st, a]) + la + bytes([b]) + lb
frame = lambda nm, body: nm + u32(len(body)) + body
entry = lambda place, sid, kind, data=b"": bytes([20, place]) + sid + bytes([kind]) + data


def bundle(frames): return frames[0][:8] + frames[0][10:NAME] + b"".join(f[8:10] + f[NAME:] for f in frames)


def unbundle(b):
    """A12: refused whole if it is empty, holds another type or is not filled."""
    out, i = [], 26
    while i < len(b):
        if len(b) - i < 6 or b[i] != ECHO or i + 6 + num(b[i + 2:i + 6]) > len(b):
            return None
        j = i + 6 + num(b[i + 2:i + 6])
        out.append(b[:8] + b[i:i + 2] + b[8:26] + b[i + 2:j])
        i = j
    return out or None


class Wire(Net):
    """The network sees all bytes. It opens a record only with keys that follow from what it knows."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.recs, n.clear, n.made, n.written, n.deals, n.offers = [], [], set(), set(), set(), []

    def both(n, a, b, *label):
        out = flow(32, "coin", a, b, label)
        n.rule((a, b), out)
        return out

    def frames(n):
        """All frames that the adversary reads, as name and body."""
        known, out = n.close(), []
        for m, x in [(m, x) for k, x, m in n.recs if k in known] + [(m, None) for m in n.clear]:
            if m[0] == 1 and len(m) >= 5 + NAME + 4 and (x is None or x in known or m[13] not in PRIVATE):
                out.append((m[5:5 + NAME], m[9 + NAME:] if x is None else pad(x, m)[9 + NAME:]))
        return out


def pad(x, m):
    """The inner pad of item 4, on frames with private content."""
    if m[0] != 1 or len(m) < 9 + NAME or m[13] not in PRIVATE:
        return m
    return m[:9 + NAME] + xor(m[9 + NAME:], flow(len(m) - 9 - NAME, "link-pad", x, m[5:5 + NAME]))


class Library:
    """What the crate does, in small. Verdicts are words, and "ok" means taken or kept."""

    def start(s):
        s.lives, s.ses, s.taken, s.entries, s.early, s.held, s.gone, s.span = [s.net.rng.bytes(8)], {}, {}, {}, [], {}, set(), -1
        s.answers, s.now, s.notes, s.objects, s.results, s.public, s.other = {}, 0, {}, {}, [], {}, {}

    def pos(s, S): return S["com"].index(s.vk) + 1 if s.vk in S["com"] else 0
    def member(s, S): return s.vk in S["com"] and S["lives"][s.pos(S) - 1] in s.lives
    def names(s, S, vk): return vk in S["target"] or vk in S["com"] and S["lives"][S["com"].index(vk)] != ZERO

    def on_frame(s, frm, b):
        S = s.ses.get(b[:8])
        if s.role != "process" or len(b) < NAME or S is None or b[:8] in s.gone or not S["open"]:
            return "session"
        ty, a, la, r, lr = b[8], b[10], b[11:19], b[19], b[20:28]
        if not (1 <= a <= len(S["com"]) and S["com"][a - 1] == frm != s.vk and S["lives"][a - 1] == la != ZERO):
            return "R4"
        if not (ty == GIVE and lr == ZERO and S["target"][r - 1:r] == (s.vk,) or ty != GIVE and s.member(S) and r == s.pos(S) and S["lives"][r - 1] == lr):
            return "R4"
        if b[:NAME] in s.taken:
            return "repeat"
        s.taken[b[:NAME]] = frm, b[NAME + 4:]
        s.count(b[:8])
        return "ok" if len(b) >= NAME + 4 and num(b[NAME:NAME + 4]) == len(b) - NAME - 4 else "body"

    def count(s, sid):
        own = s.entries.get((sid, ENTRY_DEAL))
        if own and 1 + sum(k[:8] == sid and k[8] == ECHO and k[9] == 1 and v[1] == digest(b"entry", own) for k, v in s.taken.items()) >= s.ses[sid]["T"]:
            s.held[sid] = own

    def give(s, sid, ty, st, r, body):
        S = s.ses[sid]
        nm = name(sid, ty, st, s.pos(S), S["lives"][s.pos(S) - 1], r, ZERO if ty == GIVE else S["lives"][r - 1])
        to = (S["target"] if ty == GIVE else S["com"])[r - 1]
        s.corrupt or s.net.made.add((s.vk, nm, body))
        s.hand(to, message(1, frame(nm, body)), sid)

    def on_entry(s, sid, kind, data):
        """An entry of the own log."""
        if kind == OPEN:
            com, T, target = s.approved[data[0]], data[1], s.approved[data[2]] if data[2] < 255 else ()
            if sid != sid_of(s.ns, data) or sid in s.ses or len(data) != 3 + 8 * len(com):
                return "open"
            s.ses[sid] = dict(com=com, T=T, target=target, lives=[data[3 + 8 * i:11 + 8 * i] for i in range(len(com))], open=True)
            early, s.early = s.early, []
            [s.on_entry(*e) for e in early]
        elif sid not in s.ses:
            s.early.append((sid, kind, data))
        elif kind == CLOSE:
            S = s.ses[sid]
            was, S["open"] = S["open"], False      # a repeat of the entry closes nothing
            s.taken = {k: v for k, v in s.taken.items() if k[:8] != sid}
            if sid not in s.gone and s.member(S):      # J6: the library erases a session that it joined, and the next case holds all others
                s.gone.add(sid)
                s.erase(sid)
            elif was and s.names(S, s.vk) and s.keeps("close read"):      # also after a lapse, where it had joined
                s.erase(sid, sid in s.gone)
        elif (sid, kind) in s.entries or not s.ses[sid]["open"] or kind == ENTRY_DEAL and (sid, data) not in s.net.deals:
            return "entry"
        else:
            s.entries[sid, kind] = data
            S = s.ses[sid]
            if kind == ENTRY_DEAL and s.member(S):
                [s.give(sid, ECHO, 1, r + 1, digest(b"entry", data)) for r, l in enumerate(S["lives"]) if l != ZERO and r + 1 != s.pos(S)]
                s.count(sid)
        return "ok"

    def on_class2(s, frm, b, c):
        ty, body = b[0], b[1:]
        if ty in (20, 32, 33):
            if not (len(body) > 1 and s.seqs[body[0] - 1:body[0]] == (frm,)):
                return "R18"
            if ty == 20:
                return s.on_entry(body[1:9], body[9], body[10:]) if len(body) >= 10 else "shape"
            if ty == 32 and body[1] > s.span:
                s.span = body[1]
                text = s.vk + body[1:2] + s.lives[-1]
                s.hand(frm, message(2, bytes([21]) + text + s.net.sign(s.sk, "answer", s.ns + text)))
        elif ty == 21:
            if len(body) != 73 or body[32] != s.now or frm not in s.parties or (frm, s.now) in s.answers:
                return "W1"
            s.answers[frm, s.now] = body[:32] == frm and s.net.valid(frm, body[41:], "answer", s.ns + body[:41])
        elif ty == 1:
            if len(body) != 72 or body[:32] != frm or not s.net.valid(frm, body[40:], "note", s.ns + body[:40]):
                return "B4"
            s.notes[frm] = body[32:40]
        elif ty == 26:
            s.hand(frm, message(2, bytes([29]) + body), role=2)
        elif ty == 29:
            s.results.append(body)
        return "ok"
