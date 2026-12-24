#!/usr/bin/env python3
"""Sizes and counts for the notes on a chain, computed from the formats of commonware/.

    python3 sizes.py              the check below, then all rows: name, value, unit, how it is formed
    python3 sizes.py list flood   the rows whose names begin with these words
    python3 sizes.py --json       the same as JSON
    python3 sizes.py --check      holds the constants equal to the Rust source

N validators, f = floor((N - 1) / 3), quorum T = N - f. A kB is 1,000 bytes. What light clients read
over lists is in clients.py.
"""
import json
import math
import pathlib
import sys

# ML-DSA (FIPS 204, Table 2), FN-DSA padded (Falcon 1.2, Table 3.3), Ed25519, BLS12-381 points.
SIG, KEY = 3309, 1952
SIG87, KEY87 = 4627, 2592
FALCON512, FALCON1024 = 666, 1280
ED_SIG, ED_KEY = 64, 32
G1, G2 = 48, 96
# commonware/core: digests, headers, members.
DIGEST = 48
HEADER = 8 + 4 * DIGEST
MEMBER = DIGEST + KEY
# commonware/handshake: the composite of ML-KEM-1024 and P-521 (points uncompressed), and key confirmation.
POINT = 1 + 2 * 66
EK, CT, CONFIRM = 1568 + POINT, 1568 + POINT, 32
# Commonware's own fields. Epoch, view, height and index are varints; these widths are typical.
EPOCH, VIEW, HEIGHT, INDEX, TAG = 2, 2, 4, 1, 1
SIZES = [4, 10, 25, 37, 64, 100]
MSS = 1448  # payload of a TCP segment with timestamps on a link of 1,500 bytes

rows = []


def row(name, value, unit, how):
    rows.append({"name": name, "value": value, "unit": unit, "how": how})


def faults(n):
    return (n - 1) // 3


def quorum(n):
    return n - faults(n)


def listed(n, count, sig=SIG):
    """A list of count signatures over n validators (core/src/list.rs, size)."""
    return 2 + (n + 7) // 8 + count * sig


def proposal(digest):
    return EPOCH + 2 * VIEW + digest


def vote_message(sig, digest):
    return TAG + proposal(digest) + INDEX + sig


def cert_message(cert, digest):
    return TAG + proposal(digest) + cert


def upstream_list(n, sig):
    """Commonware's own lists: a bitmap with its length in 8 bytes, a count, the signatures."""
    return 8 + (n + 7) // 8 + 1 + quorum(n) * sig


def announcement(n):
    """The relay's tag and digest of 32 bytes, the subject and the bitmap (relay/src/wire.rs)."""
    return 1 + 32 + TAG + proposal(DIGEST) + listed(n, 0)


def view_bytes(form, n):
    """Votes and certificates that one validator sends in a view that finalizes a block."""
    t = quorum(n)
    vote, cert = {
        "lists": (vote_message(SIG, DIGEST), cert_message(listed(n, t), DIGEST)),
        "announced": (vote_message(SIG, DIGEST), announcement(n)),
        "falcon": (vote_message(FALCON512, DIGEST), cert_message(listed(n, t, FALCON512), DIGEST)),
        "ed25519": (vote_message(ED_SIG, 32), cert_message(upstream_list(n, ED_SIG), 32)),
        "bls": (vote_message(2 * G1, 32), cert_message(2 * G1, 32)),
    }[form]
    return 2 * (n - 1) * (vote + cert)


def votes_and_lists():
    row("vote", SIG, "B", "one ML-DSA-65 signature")
    row("vote-bls", G1, "B", "a partial signature in G1")
    row("vote-bls-seed", 2 * G1, "B", "partials on the block and on the view")
    row("vote-packets", math.ceil(vote_message(SIG, DIGEST) / MSS), "count", "TCP segments of 1,448 bytes for one vote")
    for n in SIZES + [50, 1024]:
        t = quorum(n)
        row(f"quorum-{n}", t, "count", f"N - f with f = {faults(n)}")
        row(f"overlap-{n}", n - 2 * faults(n), "count", "N - 2f = 2T - N, the signers that two lists share")
        row(f"list-{n}", listed(n, t), "B", "2 + ceil(N/8) + 3,309 T")
        row(f"list-falcon512-{n}", listed(n, t, FALCON512), "B", "the same list of 666-byte signatures")
        row(f"list-falcon1024-{n}", listed(n, t, FALCON1024), "B", "the same list of 1,280-byte signatures")
        row(f"list-mldsa87-{n}", listed(n, t, SIG87), "B", "the same list of 4,627-byte signatures")
        row(f"list-packets-{n}", math.ceil(cert_message(listed(n, t), DIGEST) / MSS), "count", "TCP segments for one list")
        row(f"list-over-bls-{n}", round(listed(n, t) / G1), "ratio", "list over 48 bytes")
        row(f"committee-{n}", 2 + n * MEMBER, "B", "2 + 2,000 N")
        row(f"loss-keys-{n}", round(math.log2(n), 1), "bits", "log2 of the count of honest keys, one key each")
    row("list-falcon-share", round(FALCON512 / SIG, 3), "ratio", "666 over 3,309")
    row("list-thinned-16-25", round(listed(25, 17) / 16), "B", "one list kept for 16 blocks, for each block")
    row("list-thinned-64-100", round(listed(100, 67) / 64), "B", "one list kept for 64 blocks, for each block")
    row("expanded-key", (6 * 5 + 6) * 256 * 4 + 64, "B", "A and the transform of t1 in 32-bit words, and tr")


def bls():
    row("bls-key", G2, "B", "the group key, in G2")
    row("bls-certificate", G1, "B", "one signature in G1")
    row("bls-certificate-seed", 2 * G1, "B", "signature and seed")
    row("bls-finalization", proposal(32) + 2 * G1, "B", "proposal with a 32-byte digest, signature and seed")
    row("bls-finalization-header", HEADER + 2 * VIEW + 2 * G1, "B", "the same beside a header of 200 bytes")
    row("bls-timelock", G2 + 32 + 32, "B", "U in G2 and two blocks of 32 bytes")
    for n in SIZES:
        row(f"bls-multisig-{n}", 8 + (n + 7) // 8 + G1, "B", "bitmap and one signature in G1")
        log = ED_KEY + (1 + quorum(n) * G2) + 1 + (1 + n * ED_KEY) + (1 + n * (1 + ED_SIG)) + ED_SIG
        row(f"bls-dealer-log-{n}", log, "B", "dealer, T commitments in G2, N keys, N acknowledgements, signature")
        row(f"bls-dealer-logs-{n}", quorum(n) * log, "B", "the T logs that a resharing needs")
        row(f"bls-dealer-logs-all-{n}", n * log, "B", "the logs of all N dealers")


def flood():
    for n in SIZES + [50]:
        votes, lists = 2 * (n - 1) * SIG, 2 * (n - 1) * listed(n, quorum(n))
        row(f"flood-votes-{n}", votes, "B", "2(N - 1) signatures that a validator sends in a view")
        row(f"flood-lists-{n}", lists, "B", "2(N - 1) lists that a validator sends in a view")
        row(f"flood-share-{n}", round(100 * lists / (votes + lists), 1), "%", "lists among these bytes")
        row(f"flood-forced-{n}", 2 * faults(n) * listed(n, quorum(n)), "B", "2f lists, if f peers draw each list whole")
        row(f"flood-priced-{n}", 2 * min(2, faults(n)) * listed(n, quorum(n)), "B", "two lists for each certificate, under the relay's price")
        row(f"announcement-{n}", announcement(n), "B", "tag, digest, subject, N and bitmap")
        row(f"ask-{n}", 1 + 32 + 16 + (quorum(n) + 7) // 8 + 8 * quorum(n), "B", "tag, digest, salt, bitmap and T fingerprints")
        row(f"relay-memory-{n}", 64 * cert_message(listed(n, quorum(n)), DIGEST) + 32 * n * vote_message(SIG, DIGEST) + 32 * n * (announcement(n) + 4 * quorum(n)), "B", "64 lists, 32 N votes and 32 N announcements")
        for form in ["lists", "announced", "falcon", "ed25519", "bls"]:
            row(f"view-{form}-{n}", view_bytes(form, n), "B", "two votes and two certificates to N - 1 peers, with Commonware's fields")
        ack = HEIGHT + HEIGHT + EPOCH + INDEX
        row(f"state-roots-{n}", (n - 1) * (ack + DIGEST + SIG), "B", "one acknowledgement to N - 1 peers")
        row(f"state-roots-bls-{n}", (n - 1) * (ack + 32 + G1), "B", "the same with a partial in G1")
    for block in [1000, 100000]:
        for n in SIZES:
            share = block * (n - 1) / n  # a leader sends its block to N - 1 peers, once in N views
            for form in ["lists", "announced"]:
                ratio = (view_bytes(form, n) + share) / (view_bytes("bls", n) + share)
                row(f"ratio-{form}-{block // 1000}kB-{n}", round(ratio, 2), "ratio", "bytes for a block over threshold BLS, blocks included")


def links():
    def shake(name, sig):
        return name + EK + (CT + sig + CONFIRM) + (sig + CONFIRM)

    row("handshake", shake(KEY, SIG), "B", "name and key; ciphertext, signature, tag; signature, tag")
    row("handshake-1", KEY + EK, "B", "first message")
    row("handshake-2", CT + SIG + CONFIRM, "B", "second message")
    row("handshake-3", SIG + CONFIRM, "B", "third message")
    row("handshake-87", shake(KEY87, SIG87), "B", "with ML-DSA-87 identities")
    row("handshake-named", shake(DIGEST, KEY + SIG), "B", "peers named by digests, each signature with its key")
    row("handshake-classical", ED_KEY + (8 + 32 + ED_SIG) + (8 + 32 + ED_SIG + 32) + 32, "B", "name; Syn; SynAck; Ack")
    address = 1 + 1 + 16 + 2  # kind of ingress, kind of address, IPv6, port
    row("peer-record", address + 6 + KEY + SIG, "B", "address, time, key and signature")
    row("peer-record-classical", address + 6 + ED_KEY + ED_SIG, "B", "the same with Ed25519")
    row("handshake-mesh-100", 99 * shake(KEY, SIG), "B", "both ways, for one validator to join a full mesh of 100")


def ceilings():
    """The largest N at which the votes and whole lists that a validator sends in a view leave its link within
    100 ms, the two delays of 50 ms that a view takes at least. Blocks and the transport's framing are left out."""
    for mbit in [100, 1000, 10000]:
        room = mbit * 1e6 / 8 * 0.1
        n = 4
        while view_bytes("lists", n + 1) <= room:
            n += 1
        row(f"ceiling-lists-{mbit}", n, "count", "largest N whose bytes for a view leave a link of this many Mbit/s in 100 ms")


def group_key():
    read = HEADER + SIG
    row("group-read", read, "B", "a header and one signature under a key in hand")
    for n in SIZES:
        f, t = faults(n), quorum(n)
        row(f"group-threshold-{n}", f + 1, "count", "f + 1 points of degree f")
        later = HEADER + 2 * 8 + listed(n, t)
        row(f"group-saving-{n}", later - read, "B", "a header on a list, less a header on one signature")
        row(f"group-newest-{n}", read + 2 + n * MEMBER + later, "B", "a signed last block, the committee and one list")
        card = DIGEST + 4 + 8 + (n + 7) // 8 + KEY
        path = 3 + DIGEST * math.ceil(math.log2(n))
        start = HEADER + 2 + n * MEMBER
        row(f"card-vouched-{n}", card + listed(n, max(f + 1, 2)), "B", "a short-lived key with f + 1 vouches")
        row(f"card-vouched-first-{n}", start + card + listed(n, max(f + 1, 2)) + read, "B", "the same, the committee and one signed header")
        row(f"card-endorsed-first-{n}", start + card + path + listed(n, t) + read, "B", "with a path and T endorsements of the batch")
        row(f"card-rooted-first-{n}", card + path + SIG + read, "B", "with a path and the root's signature, and no committee")
        row(f"card-further-{n}", card + path, "B", "a further key of a batch whose certificate is in hand")


def check():
    """The constants above are those of the Rust source. A changed constant must fail here."""
    root = pathlib.Path(__file__).resolve().parents[3] / "commonware"
    core, steps, kem = "core/src/lib.rs", "handshake/src/steps.rs", "handshake/src/composite.rs"
    forms = [(core, f"DIGEST: usize = {DIGEST};"), (core, f"KEY: usize = {KEY};"), (core, f"SIGNATURE: usize = {SIG};"),
             (steps, f"KEY: usize = {CONFIRM};"), (steps, "CT + signature_len + KEY"),
             (kem, f"MLKEM_EK: usize = {EK - POINT};"), (kem, f"MLKEM_CT: usize = {CT - POINT};"),
             (kem, f"EK: usize = MLKEM_EK + {POINT};"), (kem, f"CT: usize = MLKEM_CT + {POINT};"),
             ("core/src/header.rs", "HEADER: usize = 8 + 4 * DIGEST;"), ("core/src/committee.rs", "MEMBER: usize = DIGEST + KEY;"),
             ("core/src/list.rs", "2 + (n + 7) / 8"), ("core/src/list.rs", "head(n) + count * SIGNATURE")]
    for name, form in forms:
        assert form in (root / name).read_text(), form
    print(f"{len(forms)} constants and forms agree with the source")


def main():
    args = sys.argv[1:]
    if "--check" in args:
        return check()
    if not args:
        check()
    for part in [votes_and_lists, bls, flood, links, ceilings, group_key]:
        part()
    names = [a for a in args if not a.startswith("--")]
    shown = [r for r in rows if not names or any(r["name"].startswith(a) for a in names)]
    if "--json" in args:
        return print(json.dumps(shown, indent=1))
    for r in shown:
        print(f"{r['name']:<28} {r['value']:>12,} {r['unit']:<6} {r['how']}")


if __name__ == "__main__":
    main()
