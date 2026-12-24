"""Parts of the plays on the open and the clear form of Rime (specs/rime-variants.md section 6), and
runs of key generation with corrupt dealers. Honest parties and the honest coordinator run the reference unchanged."""
import copy

from _rime_play import *

OPEN, CLEAR = 9, 14


def skips(*tests):
    """Inside the block the tests of the reference that refuse with these words are not made."""
    return changed("require", lambda require, holds, why, party=0: require(holds or why in tests, why, party))


def lenient():
    """Inside the block only lengths are tested. A lying coordinator runs the code of the reference in this way."""
    return changed("require", lambda require, holds, why, party=0: require(holds or why not in ("too short", "too long"), why, party))


def signer(key, i, share=None):
    share = share or key.shares[i]
    return clear_form.ClearSigner(share, key.seeds[i]) if key.P.form == "clear" else open_form.OpenSigner(share)


def offers(signers, name, mode=0): return {i: x.offer(fresh(f"{name}/offer/{i}", 48), *[mode] * (x.P.form == "clear")) for i, x in signers.items()}
def coordinator(g, handles, mode=0): return clear_form.ClearSession(g, handles, mode) if g.P.form == "clear" else open_form.OpenSession(g, handles)
def salts(S, name): return {i: fresh(f"{name}/salt/{i}") for i in S}


def quiet(step, *a):
    """A refusal travels as an empty reply."""
    try:
        return step(*a)
    except Abort:
        return b""


def judged(signers, message, name, handles=None, aud=None, mode=0, approves=yes, carry=None, next_mode=0):
    """One session under the honest coordinator, in two rounds. carry(step, i, request, call) is the transport.
    Gives the coordinator and the end: signed, convicted with the parties, or failed with the suspects. A signer that gives
    no handle is a suspect by section 6, which this function applies."""
    g = next(iter(signers.values())).g
    carry = carry or (lambda step, i, request, call: call(request))
    co = None
    try:
        co = coordinator(g, handles or offers(signers, name, mode), mode)

        def turn(step, requests, call): return {i: carry(step, i, b, lambda b, i=i: quiet(call, signers[i], b)) for i, b in requests.items()}

        asks = co.commit_requests(salts(co.S, name), *[next_mode] * (g.P.form == "clear"))
        co.next = co.take_commitments(turn(2, asks, lambda x, b: x.commit(b, fresh(f"{name}/next/{x.i}", 48))))
        opened = turn(3, co.reveal_requests(b"", message, aud or fresh(f"{name}/aud")), lambda x, b: x.reveal(b, approves))
        values = turn(4, co.sign_requests(opened), lambda x, b: x.sign(b))
        if g.P.form == "clear":
            co.take_outcomes(values)
            co.sig = co.signature()
        else:
            co.sig = co.finish(values)
    except clear_form.Dispute as d:
        bad, silent = clear_form.settle(co, d, lambda i, b: carry(7, i, b, lambda b: quiet(signers[i].attest, b, fresh(f"{name}/attest/{i}"))),
                                        lambda i, b: carry(8, i, b, lambda b: quiet(signers[i].accuse, b)))
        return co, ("convicted", bad) if bad else ("failed", silent)
    except Abort as e:
        return co, ("convicted", [e.party]) if e.party else ("failed", list(co.quiet) if co else [i for i, hd in handles.items() if not hd])
    return co, ("signed", []) if co.sig and verifies(g, message, co.sig) else ("failed", co.suspects())


def aud_for(P, wanted, name):
    """A string aud whose audits meet one of the wanted attempts. A lying coordinator picks it."""
    return next(a for n in range(10**4) for a in [fresh(f"{name}/aud/{n}")] if set(open_form.audited(P, a)) & set(wanted))


def hidden(P, j):
    """The place of the hidden images in a message of round 3."""
    return slice(64 * (P.N - j) + keygen.ids_size(P, j), keygen.entry_size(P, 3, j))


def crooked(byte, T, N, corrupt, label, hit=(), change=None):
    """A key generation with corrupt parties, on the first bytes with which the honest parties certify. The runs in hit
    are copied before they take the reply to round 3, and the copies take it on a side branch with the corrupt parties.
    change(P, rho, pieces, read) gets the pieces of the corrupt parties and the images that showed on the side branch.
    It gives the images that corrupt dealers list in place of their own, and may change the pieces."""
    P = suites.params(suites.suite_of(byte), T, N)
    seeds = {i: fresh(f"{label}/identity/{i}") for i in range(1, N + 1)}
    description = keygen.describe(P, b"play", [keygen.identity(seed)[0] for seed in seeds.values()])
    for again in range(20):
        parties, co = {i: keygen.Party(seeds[i], description, fresh(f"{label}/run/{again}/{i}")) for i in seeds}, keygen.Coordinator(description)
        messages = {i: p.message() for i, p in parties.items()}
        for _ in range(2):
            messages = {i: parties[i].step(reply) for i, reply in co.replies(messages).items()}
        twins = {i: copy.deepcopy(parties[i]) for i in {*corrupt, *hit}}
        side = {i: twins[i].step(reply) for i, reply in copy.deepcopy(co).replies(messages).items() if i in twins}
        read = {}
        for j in filter(lambda j: core.dealt(P, j), hit):
            padded = messages[j][hidden(P, j)]
            clear = xor(padded, co.image_pad(j, side[j][:48], len(padded)))
            read.update(zip(core.dealt(P, j), (core.unpack(x, 23) for x in split(clear[64:], keygen.image_size(P)))))
        own = {U: core.piece(P, seed, co.sid, U) for i in corrupt for U, seed in twins[i].seeds.items()}
        listed = change(P, co.rho, own, read) if change else {}
        for c in (parties[i] for i in corrupt if core.dealt(P, i)):
            clear = bytes(64) + b"".join(core.pack_mod_q(listed.get(U, core.image(P, co.rho, own[U])) % q) for U in core.dealt(P, c.i))
            at = hidden(P, c.i)
            messages[c.i] = messages[c.i][:at.start] + xor(clear, c.image_pad(c.i, c.opening, len(clear))) + messages[c.i][at.stop:]
            c.mine = messages[c.i][:at.stop], b""
        size = keygen.secret_size(P) + 64
        for i in corrupt:  # A corrupt party certifies an empty box, with no test.
            parties[i].certify = lambda p=parties[i]: bytes(size) + keygen.identity_sign(
                p.seed, b"certify", keygen.certified(keygen.group(p.d, p.views[4], p.public), p.i, bytes(size)), bytes(32))
        try:
            for _ in range(2):
                messages = {i: parties[i].step(reply) for i, reply in co.replies(messages).items()}
        except Abort as e:
            if str(e) == "key check":
                continue
            raise
        data = co.recovery_data(messages)
        shares = {i: keygen.recover(seeds[i], description, data) for i in seeds if i not in corrupt}
        g = keygen.check(data)
        for i in corrupt:
            key, session_seed = keygen.root_keys(P, parties[i].deal(b"root"))
            pair = {j: parties[i].pair_key(j) for j in parties[i].ps if P.form != "open"}
            shares[i] = Record(g=g, i=i, key=key, session_seed=session_seed, pair=pair, estimates={}, pieces={U: own[U] for U in core.held(P, i)})
        return Record(P=P, seeds=seeds, description=description, data=data, shares=shares, g=g, own=own)
