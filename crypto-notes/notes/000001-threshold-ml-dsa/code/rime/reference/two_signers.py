"""Two signers in one round after the message. The coordinator runs beside one signer, the host.

The host reveals first, on the same request, and its value rides behind the request to the remote party, which then
forms its own Sign request. No step of a signer changes. In the flags forms Respond follows as a second round.
"""
from core import Reader, require, xor
from keygen import SIG


def early_size(P): return 48 + SIG * (P.form == "open") + 32 * (P.form == "clear") + 80 * P.bound


def remote_request(session, host, requests, host_value):
    """The Reveal request of the remote party, then the host's Reveal value less its audited seeds. The value is judged first."""
    session.read({host: host_value}, session.read_reveal, [host])
    require(session.P.form != "clear" or session.local in ({}, {host: host_value}), "another local value")
    session.local = {host: host_value}
    remote = next(i for i in session.S if i != host)
    return requests[remote] + host_value[:48] + host_value[len(host_value) - early_size(session.P) + 48:]


def reveal_and_sign(signer, host, request, approves):
    """The remote party's Reveal value, then its Sign value."""
    r = Reader(request)
    reveal, early = r.take(max(len(request) - early_size(signer.P), 0)), r.take(early_size(signer.P))
    value = signer.reveal(reveal, approves)
    s, theirs, more = signer.states[reveal[:64]], early[:48], early[48:]
    mine = s.sd
    if signer.P.bound:  # Each seed lies under the gate that ends the other value.
        mine, theirs, more = xor(value[:48], more[32:]), xor(theirs, value[-48:]), more[:32]
    return value + signer.sign(s.hd + (theirs + mine if host < signer.i else mine + theirs) + more)


def split_reply(P, reply):
    size = early_size(P) + 4 * 48 * {"open": 1, "clear": P.L}.get(P.form, 0)
    return reply[:size], reply[size:]
