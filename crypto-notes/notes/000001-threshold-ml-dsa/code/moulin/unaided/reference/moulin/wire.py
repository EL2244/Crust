"""Messages and replies as bytes, by the appendix of moulin-unaided.md."""
from .channel import common_bytes


def message_bytes(fields, sent):
    out = []
    for f in fields:
        if f.name in sent:
            v = sent[f.name]
            if f.kind == "echo":
                out += [v[0]] + [v[1][j] for j in sorted(v[1])]
            elif f.kind == "hand":
                out += [v[j] for j in sorted(v)]
            else:
                out.append(v)
    return b"".join(out)


def reply_bytes(fields, reply):
    seen = [f for f in fields if f.name in reply]
    out = b"".join(common_bytes(f.kind, reply[f.name]) for f in seen if f.kind != "hand") + reply.get("other", b"")
    for f in seen:
        if f.kind == "decode":
            out += reply[f.name][1]
        elif f.kind in ("hand", "echo"):
            x = reply[f.name] if f.kind == "hand" else reply[f.name][1]
            out += b"".join(x[j] for j in sorted(x))
    return out
