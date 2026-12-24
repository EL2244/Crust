"""Whole runs among honest parties, with fresh bytes from one seed and a log of every message."""
import fips
import keygen
import repair
import two_signers
from clear_form import ClearSession, ClearSigner
from core import Abort, le
from open_form import OpenSession, OpenSigner, frame, heard
from plain import PlainSession, PlainSigner
from shaped import ShapedSigner
from sign import Session, Signer
from stamped import StampedSession, StampedSigner

KINDS = {"masked": (Signer, Session), "flags": (Signer, Session), "open": (OpenSigner, OpenSession),
         "stamped": (StampedSigner, StampedSession), "plain": (PlainSigner, PlainSession)}


STEPS = {"offer": 1, "commit": 2, "reveal": 3, "sign": 4, "respond": 5, "again": 5, "both": 6, "attest": 7}


def yes(*_): return True


class World:
    def __init__(self, seed):
        self.seed, self.log, self.handles_made, self.description = seed, [], {}, None

    def fresh(self, label, size=32): return fips.shake256(self.seed + label.encode()).read(size)

    def note(self, step, messages):
        self.log += [(f"{step}/{i}", b) for i, b in messages.items()]
        return messages

    def carry(self, g, label, requests, call):
        """One round. In the forms with a judge each value travels in its frame."""
        values = {i: call(i, b) for i, b in self.note(f"{label}/request", requests).items()}
        if g.P.form not in ("open", "clear"):
            return self.note(f"{label}/value", values)
        step = STEPS[label.split("/")[-1]]
        framed = self.note(f"{label}/value", {i: frame(g, i, step, requests[i], v) for i, v in values.items()})
        return {i: heard(g, i, step, requests[i], b) for i, b in framed.items()}

    def make_key(self, P):
        """The parties' seeds and the recovery data, under a description that the world keeps. The key check fails in one or two runs of a hundred."""
        seeds = {i: self.fresh(f"identity/{i}") for i in range(1, P.N + 1)}
        description = self.description = keygen.describe(P, b"test", [keygen.identity(seed)[0] for seed in seeds.values()])
        parties = {i: keygen.Party(seed, description, self.fresh(f"run/{i}")) for i, seed in seeds.items()}
        coordinator, messages = keygen.Coordinator(description), {i: p.message() for i, p in parties.items()}
        for k in range(1, 5):
            replies = self.note(f"keygen/{k}/reply", coordinator.replies(self.note(f"keygen/{k}/party", messages)))
            messages = {i: p.step(replies[i]) for i, p in parties.items()}
        data = coordinator.recovery_data(self.note("keygen/certify", messages))
        self.log.append(("recovery-data", data))
        return seeds, data

    def confirm(self, seeds, data):
        gid = keygen.check(data).gid
        acks = self.note("ack", {i: keygen.acknowledge(seed, self.description, gid, data, self.fresh(f"ack/{i}")) for i, seed in seeds.items()})
        self.log.append(("confirmed-record", record := keygen.confirm(data, list(acks.values()))))
        return record

    def repair(self, seeds, record, p, helpers):
        """A share for party p on a new device."""
        pid, seed = keygen.check(record[15:-keygen.SIG * len(seeds)]).d.pid, self.fresh(f"repair/{p}")
        g = keygen.confirmed(pid, record)
        data, ek = g.data, repair.device_key(seed, pid, record, p, g.gid)[1]
        self.log.append(("repair/key", ek))
        parcels = self.note("repair/parcel", {j: repair.assist(seeds[j], keygen.recover(seeds[j], self.description, data), p, ek, yes) for j in helpers})
        self.log.append(("repair/box", box := repair.rebuild(seed, g.gid, data, p, list(parcels.values()))))
        return keygen.recover(seed, self.description, data, p, box)

    def handle_bytes(self, i):
        m = self.handles_made[i] = self.handles_made.get(i, -1) + 1
        return self.fresh(f"handle/{i}/{m}", 48)

    def sign(self, shares, ctx, message, host=0, sessions=256):
        """Runs sessions until one signs. host names the signer beside the coordinator, for two signers in one round or
        for the option of wanted attempts."""
        g = next(iter(shares.values())).g
        signer, session = KINDS[g.P.form]
        signer = ShapedSigner if g.P.shape else signer
        signers = {i: signer(a) for i, a in shares.items()}
        if g.P.form == "open":
            handles = self.carry(g, "offer", {i: self.fresh(f"name/{i}") for i in signers}, lambda i, _: signers[i].offer(self.handle_bytes(i)))
        else:
            handles = self.note("offer", {i: x.offer(self.handle_bytes(i)) for i, x in signers.items()})
        for s in range(sessions):
            co = session(g, handles)

            def round_(name, requests, call): return self.carry(g, f"{s}/{name}", requests, lambda i, b: call(signers[i], b))

            requests = co.commit_requests({i: self.fresh(f"salt/{i}/{s}") for i in signers})
            handles = co.take_commitments(round_("commit", requests, lambda x, b: x.commit(b, self.handle_bytes(x.i))))
            if g.P.form == "stamped":
                co.take_bindings(round_("bind", co.bind_requests(), lambda x, b: x.bind(b)))
                values = round_("sign", co.sign_requests(ctx, message), lambda x, b: x.sign(b, yes))
            elif g.P.form == "plain":
                values = round_("sign", co.sign_requests(ctx, message, self.fresh(f"search/{s}")), lambda x, b: x.sign(b, yes))
            else:
                requests = co.reveal_requests(ctx, message, *[self.fresh(f"pick/{s}")] * (g.P.form == "open"))
                try:
                    if host and not g.P.wanted:
                        values = self.two(s, co, signers, requests, host)
                    else:
                        requests, values = co.sign_requests(round_("reveal", requests, lambda x, b: x.reveal(b, yes))), {}
                        if g.P.wanted:
                            values = round_("sign", {host: requests.pop(host) + co.want()}, lambda x, b: x.sign(b))
                            want = co.want(values[host])
                            if not any(want):
                                continue
                            requests = {i: b + want for i, b in requests.items()}
                        values |= round_("sign", requests, lambda x, b: x.sign(b))
                except Abort as e:
                    if e.party or "no attempt" not in str(e):
                        raise
                    continue
                if g.P.form == "flags":
                    requests = co.respond_requests(values)
                    if not requests:
                        continue
                    values = round_("respond", requests, lambda x, b: x.respond(b))
            sig = co.finish(values)
            if sig:
                return sig

    def sign_clear(self, seeds, shares, ctx, message, mode, attest=(), sessions=64):
        """The clear form: sessions in one mode until one signs. The first sessions end after Reveal, one for each cell in attest."""
        signers = {i: ClearSigner(a, seeds[i]) for i, a in shares.items()}
        g, names = next(iter(shares.values())).g, {i: self.fresh(f"name/{i}") + le(mode, 1) for i in signers}
        handles = self.carry(g, "offer", names, lambda i, b: signers[i].offer(self.handle_bytes(i), b[32]))
        for s in range(sessions):
            co = ClearSession(g, handles, mode)

            def round_(name, requests, call): return self.carry(g, f"{s}/{name}", requests, lambda i, b: call(signers[i], b))

            requests = co.commit_requests({i: self.fresh(f"salt/{i}/{s}") for i in signers}, mode)
            handles = co.take_commitments(round_("commit", requests, lambda x, b: x.commit(b, self.handle_bytes(x.i))))
            values = round_("reveal", co.reveal_requests(ctx, message, self.fresh(f"pick/{s}")), lambda x, b: x.reveal(b, yes))
            if s < len(attest):
                requests = {i: co.m[i].hd + le(j, 2) + le(attest[s], 1) for i, j in (co.S[:2], co.S[1::-1])}
                round_("attest", requests, lambda x, b: x.attest(b, self.fresh(f"attest/{x.i}/{s}")))
                continue
            co.take_outcomes(round_("sign", co.sign_requests(values), lambda x, b: x.sign(b)))
            if mode == 0 and (sig := co.signature()):
                return sig
            for name in ("respond", "again") * mode:
                if requests := co.respond_requests(name == "respond"):
                    co.take_wanted(round_(name, requests, lambda x, b: x.respond(b)))
                    if sig := co.signature():
                        return sig

    def two(self, s, co, signers, requests, host):
        remote = next(i for i in signers if i != host)
        early = signers[host].reveal(requests[host], yes)
        request = {remote: two_signers.remote_request(co, host, requests, early)}
        reply = self.carry(co.g, f"{s}/both", request, lambda i, b: two_signers.reveal_and_sign(signers[i], host, b, yes))[remote]
        revealed, signed = two_signers.split_reply(co.P, reply)
        return {host: signers[host].sign(co.sign_requests({host: early, remote: revealed})[host]), remote: signed}
