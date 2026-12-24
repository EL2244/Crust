"""The coordinator as a router, and the loop that drives a session."""
from .channel import other_hash
from .encoding import Abort, pack, unpack
from .wire import message_bytes, reply_bytes


class Result:
    def __init__(self):
        self.out, self.aborts, self.wire = {}, {}, []       # wire: [round, all messages, all replies]


def reply_to(fields, sent, to, new, sums):
    rep = {}
    for f in fields:
        if f.kind == "list":
            x = [sent[j][f.name] for j in f.senders]
            if hasattr(f, "unwrap"):            # the coordinator opens the entries before it lists them
                x = f.unwrap(x)
        elif hasattr(f, "combine"):             # a sum of the lattice engine
            if f.name not in sums:
                sums[f.name] = f.combine([sent[j][f.name] for j in f.senders])
            x = sums[f.name]
        elif f.kind == "sum":
            m, n = f.fmt[0]
            if f.name not in sums:
                sums[f.name] = pack(sum(unpack(sent[j][f.name], n, m) for j in f.senders) % m, m)
            x = sums[f.name]
        elif f.kind == "decode":
            if f.name not in sums:
                sums[f.name] = f.decode([sent[j][f.name] for j in f.senders])
            x = f.answer(sums[f.name], to)
        elif f.kind == "hand":
            x = {j: sent[j][f.name][to] for j in f.senders if to in sent[j][f.name]}
        else:
            x = ([sent[j][f.name][0] for j in f.senders],
                 {j: sent[j][f.name][1][to] for j in f.senders if to in sent[j][f.name][1]})
        rep[f.name] = x
    read = {f.name: rep[f.name] for f in fields if f.read_by(to)}
    return read | {"other": other_hash(fields, rep)} if new else read


def drive(gens, new=(), keep=bytes):
    """gens maps an index to its generator. Index 0 is the coordinator's own run. keep gives what stays of each message and reply."""
    res, wait = Result(), {}

    def step(i, val):
        try:
            wait[i] = gens[i].send(val)
        except StopIteration as stop:
            wait.pop(i, None)
            res.out[i] = stop.value
        except Abort as e:
            wait.pop(i, None)
            res.aborts[i] = e.check

    for i in gens:
        step(i, None)
    while wait and not res.aborts:
        kind, rno, fields, _ = wait[0]
        sent, sums = {i: w[3] for i, w in wait.items()}, {}
        res.wire.append([rno, {i: keep(message_bytes(fields, sent[i])) for i in sorted(sent) if i}, None])
        # The coordinator takes the reply in first, and sends none once its own run fails a check.
        step(0, reply_to(fields, sent, 0, False, sums))
        if kind == "last":                      # no reply follows
            for i in list(wait):
                step(i, None)
        if kind == "last" or res.aborts:
            break
        res.wire[-1][2] = {}
        for i in sorted(sent):
            if i:
                rep = reply_to(fields, sent, i, i in new, sums)
                res.wire[-1][2][i] = keep(reply_bytes(fields, rep))
                step(i, rep)
    return res
