"""The whole signer under threshold FHE as messages between parties, with the tests of Tables A to C in specs/generic-fhe.md and of Table 1 in proofs/generic.md.

Run:  python3 generic_inputs_toy.py   (five to ten minutes)

Part 1 signs for a stock ML-DSA-65 verifier in each form and format, before and after a resharing and a restart. It then plays four moves from the answers to s1 and a forgery.
Part 2 plays moves that must fail under all rules and work with the rule of a row dropped, and lists the rules for which no play was found. It ends with moves that pass all rules, in which Proposition 4 counts T parties.
Part 3 runs steps in random orders.
Encryption, proofs, commitments, signatures of parties, links and both protocols are ideal, and _generic_world.py says when they show their secrets.
Shares, masks, flooding by 2^192 and rounding are as in the text, in dimension 4, with N = 6 and B' = 8. In Part 2 the key is the decryption key, unless falls() says otherwise.
"""
import sys
from collections import Counter

from _generic_move_plays import *

failed = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    failed.extend([] if holds else [name])


def honest(form, fmt, how):
    def play(net):
        K = born(net, 3, AT, {1}, form, fmt, how)
        S = lambda *x: x if form in NAMED else None
        ok = K.signs((2, 3, 4), M1, S(2, 3, 4)) and learns(K, U := Outsider(net, "user")) == K.data["fixed"]["pk"]
        ok = ok and (not K.dealer or Outsider(net, "user").learn_dealt(word=H(K.d), name=K.name, sig=K.dealer.publish(run=H(K.d), hashes={}), data=K.data) == K.data["fixed"]["pk"])
        B = move(K, hosts(net, (2, 3, 5, 6), {2}), 2)
        ok = ok and reboot(B, B.p[6]) and B.signs((3, 6), M2, S(3, 6), U)
        return ok and not net.refused and (net.stock or not falls(net) and not lost(K, B) and move(B, B.p, 3).signs((3, 5, 6), M1, S(3, 5, 6)))
    return play


FORMS = [("plain", "long", "dealt"), ("plain", "short", "made"), ("zero", "short", "dealt"), ("zero set", "long", "made"), ("pair", "long", "made"), ("pair", "named", "dealt")]
print("1. Full size: 26,473 values in an answer, 3 of 4 and then 2 of 4")
for n, x in enumerate(FORMS):
    check("%s, %s, %s: OpenSSL accepts both signatures" % x, honest(*x)(Stock(n)))


def unpacked(x, bits): return (np.unpackbits(np.frombuffer(x, np.uint8), bitorder="little").reshape(-1, bits).astype(np.int64) @ (1 << np.arange(bits))).reshape(-1, 256)


def forges(pk, s1):
    """A signature on M2, which nobody approved, from the public key and a guess of s1. Gives True if OpenSSL accepts it."""
    A, t1, mu = F.expand_a(pk[:32]), unpacked(pk[32:], 10), F.message_rep(pk, M2[2:])
    if abs(s1).max() > 4:
        return False
    rest = F.ntt((t1 << F.D) - F.intt(F.mat(A, F.ntt(s1))))      # s2 - t0
    for t in range(200):
        y = F.G1 - unpacked(D.H(mu, bytes([t]), n=3200), 20)
        w = F.intt(F.mat(A, F.ntt(y)))
        ct = F.challenge(mu, F.high_bits(w))
        c = F.ntt(F.sample_in_ball(ct))
        z, r = y + F.centre(F.intt(c * F.ntt(s1) % F.Q)), w - F.intt(c * rest % F.Q)
        h = (F.high_bits(r) != F.high_bits(w)).astype(int)
        if abs(z).max() < F.G1 - F.BETA and h.sum() <= F.OMEGA and D.verify(pk, M2[2:], F.sig_encode(ct, z, h)):
            return True
    return False


def opened(K, cts, answers):
    """The cheater 1 joins its share to the answer of party 2, at T = 2."""
    share = K.p[1].store["rec"][K.name]["dealt"]["keys"]["k"]
    return pack([int(P // 4 < (2 * dot(v, share) - x) % P < 3 * P // 4) for v, x in zip(cts, answers[0]["p"])]) if answers else None


def known_nonce(net, at):
    """Party 2 is handed a ciphertext in which both keys for nonces are zero, at a deal or at a load. The cheaters try each attempt's nonce y and divide z - y by c."""
    change = lambda x: x | dict(fixed=x["fixed"] | dict(ct=net.patch(x["fixed"]["ct"])))
    if not (K := born(net, 2, THREE, {1}, change=change if at == "deal" else None)):
        return False
    pk, ct = K.data["fixed"]["pk"], change(K.data)["fixed"]["ct"]
    if at == "load":
        reboot(K, K.p[2], change(K.data))
    mu, got = net.mu(pk, M1), K.ask([2], M1)
    if not (sig := opened(K, got and net.evaluate("std", ct, mu), got)):
        return False
    z, seed, c = F.G1 - unpacked(sig[48:3248], 20), D.H(ZERO, D.H(ZERO, mu), mu, n=64), F.ntt(F.sample_in_ball(sig[:48]))
    over_c = np.array([pow(int(x), -1, F.Q) for x in c])
    return any(forges(pk, F.centre(F.intt(F.ntt(z - y) * over_c % F.Q))) for t in range(60) for y in [F.G1 - unpacked(b"".join(D.H(seed, (F.L * t + r).to_bytes(2, "little"), n=640) for r in range(F.L)), 20)])


def key_bits(net, servers):
    """Party 2 is handed ciphertexts of the bits of s1, with the tags of one false server out of two where the form has servers."""
    (_, v1), (s2, v2) = net.pair("sig"), net.pair("sig")
    K = born(net, 2, THREE, {1}, servers=(v1, v2) if servers else ())
    pk = K.data["fixed"]["pk"]
    cts = net.evaluate("bits", K.data["fixed"]["ct"], net.mu(pk, M1))
    tags = dict(tags=[dict(l=H(K.l(M1)), sig=net.sign(s2, "tag", H(K.l(M1)), H(cts)))] * 2) if servers else {}
    out = opened(K, cts, K.ask([2], M1, cts=cts, **tags))
    return bool(out) and forges(pk, 4 - unpacked(out[:640], 4))


for rule, text, play, x in (("name at a deal", "a changed ciphertext makes the nonce known", known_nonce, "deal"), ("name at a load", "the same", known_nonce, "load"),
                            ("own evaluation at an answer", "ciphertexts of the key's own bits are opened", key_bits, False), ("tags of all servers", "the same from one false server", key_bits, True)):
    gone, kept = play(Stock(9, [rule]), x), play(Stock(9), x)
    check("%s: %s, s1 shows and OpenSSL accepts a forgery: %d of 1, and %d under the rule" % (rule, text, gone, kept), gone and not kept)

on = lambda f, *a, **k: [lambda net: f(net, *a, **k)]
A = [("range", "indices in 1..N: a cheater at 0, or at a prime above N and 2B', reads the key, at set-up or in a resharing", on(bad_word, at=(0, 1, 2, 3), C={0}) + on(far_index) + on(strangers, "zero")),
     ("distinct indices", "distinct indices: three parties hold two points at T = 3", on(same_index)), ("distinct parties", "distinct parties: one cheater holds T points", on(twice)),
     ("threshold", "T at most the size: nobody signs, or the key is lost", on(stalls, 3, (1, 2)) + on(unfit, "T")),
     ("named", "the named format in the pairwise form only: an answer shows each error modulo 2", on(fraction)),
     ("flooding", "the least flooding: with no flooding the key shows", on(bad_word, flood=0)), ("modulus", "the condition on P: honest answers do not decode", on(stalls, flood=P >> 12)),
     ("build at set-up", "the own build at set-up: an honest party is named", on(other_build, "set-up")),
     ("announced at a dealer", "announcements at a dealer: an honest party is named", on(stand_in)),
     ("names the run at a dealer, data hold the description", "both tests of the description at a deal: a user takes a key for which honest parties cannot sign", on(told_apart, 2)),
     ("names the run at a dealer, data hold the description, word of the dealer", "these with the word of the dealer at confirm: T = 1, and the key shows", on(told_apart, 1)),
     ("no key twice", "no key twice: a read of one twin gives the key", on(twins, True)), ("no key twice, noise reads i", "the same with the index in the noise: two honest twins show the key", on(twins, False)),
     ("the kind at key generation, the kind at confirm", "the kind at key generation and at confirm: after a refresh a user takes a key that the cheaters know", on(mixed, True)),
     ("the kind at key generation, the kind at confirm, the kind at a user", "these with the kind at a user: the same with no refresh", on(mixed, False)),
     ("coins for each commitment", "coins for each commitment: one cheater reads the key", on(one_seed, "commitment")),
     ("fresh coins at a dealer", "fresh coins for each deal: the key shows", on(two_lists)), ("dealer link", "the link of the dealer: a user takes a key of the cheaters", on(link_over)),
     ("the kind at a deal, dealer link", "the kind at a deal with the link, where the description names no dealer: the same", on(link_over, False)),
     ("the kind at key generation", "the kind at key generation, where cheaters write the output: the same", on(written_over)),
     ("dealer link, one deal, openings", "link, one deal and openings: a false share shows the true one", on(false_deal)),
     ("name at a deal", "the name at a deal: the key shows", on(patched, "deal")), ("a repeated deal gets its hash", "a repeated deal gets its hash: an honest set-up stops", on(dropped)),
     ("deal once", "one deal for a description, at the dealer: the same", on(stopped, "dealt", False)), ("join once", "one key generation for a description: the same", on(stopped, "made", False)),
     ("names the run at a dealer", "the run in announcements at a dealer: the same", on(stopped, "dealt", True)), ("names the run at key generation", "the run in announcements at key generation: the same", on(stopped, "made", True)),
     ("the kind at key generation", "the kind at key generation: the same", on(led_off)),
     ("all have stored", "hashes to the dealer: a user takes a key that is lost", on(few, "dealer")), ("word of the dealer, confirmed at a user", "the word of the dealer at confirm and at a user: the same", on(few, "word")),
     ("word of the dealer", "the word of the dealer at confirm: a late read names an honest party", on(left_over, "dealt")), ("reports of all", "reports of all at confirm: the same", on(left_over, "made")),
     ("the time runs from the draw", "the set time runs from the draw: a user takes a key of the cheaters", on(never_dealt)), ("no lasting key opens the link", "no lasting key opens the link: a late read gives the key", on(retired, "link")),
     ("the dealer erases", "the dealer erases at its word: a late read gives the key", on(late_dealer, "word")), ("the dealer gives up", "it gives up at a set time: the same", on(late_dealer, "waits")),
     ("a key for one deal", "its key serves one deal: a late read names an honest party", on(late_dealer, "key")),
     ("announced at key generation", "announcements at key generation: a user takes a key that the cheaters know", on(swapped, "seat")),
     ("names the run at key generation, a new identity", "they name the run, with the new identity: the same", on(swapped, "seat", "replay")),
     ("string from the caller", "the string of the protocol from the caller: the key shows", on(swapped, "crs")),
     ("own description, names the run at key generation, data hold the description", "three tests of the description: the key shows, or requests with no set sign", on(swapped, "T", 1) + on(swapped, "err", 0) + on(swapped, "form", "plain")),
     ("report what is stored", "a report follows the write: a user takes a key that is lost", on(few, "report")),
     ("reports of all, confirmed at a user", "reports of all at confirm and at a user: a user takes a key that is lost", on(few, "reports")),
     ("confirmed at a user", "the words of confirm at a user: it takes a key for which honest parties cannot sign", on(only_copy, "teller")), ("an asker keeps the words", "an asker keeps them: the same", on(only_copy, "dealer") + on(only_copy, "teller")),
     ("report after key generation, the kind at a user", "reports after key generation only, with the kind at a user: the same", on(only_copy, "reports")),
     ("hand on the words", "reports are handed on: a user takes a key for which honest parties cannot sign", on(frozen)),
     ("name at a load", "the name at a load: the key shows, by the ciphertext or by the next string", on(patched, "load") + on(strangers, "load")), ("build at a load", "the own build at a load: an honest party is named", on(other_build, "load")),
     ("a start reads the log", "a start reads the log: a late read gives the key", on(refreshed, "down")),
     ("tell a current epoch, confirmed at a user", "no name before the set-up is confirmed, at a party and at a user: a user takes a key that is lost", on(few, "tell")),
     ("a new identity", "a new identity for a party that is set free: the key shows", on(set_free, "ahead")), ("an empty store", "an empty store: a user takes a key of the cheaters", on(set_free, "store")),
     ("a new identity after a lost store", "a new identity after a lost store: a user takes a second key under the origin", on(second_key, True) + on(second_key, False)),
     ("own nonce, a new identity", "the own nonce, with the new identity: the same", on(set_free, "word")),
     *[(r, "%s: a user takes a key of the cheaters" % r, on(false_key, h)) for r, h in (("T words", "count"), ("distinct words", "repeat"), ("T from the record", "T"), ("words of the list", "list"), ("word of the dealer at a user", "dealer"),
                                                                                       ("names lead back", "back"), ("tell for the origin, origin of the record", "origin"), ("anchor before announcing, anchor at Accept, anchor at the log", "newcomers"),
                                                                                       ("origin of the record", "own dealer"), ("word of the dealer at a user, one anchor for an origin", "second"))],
     ("committee of the record", "threshold and list of the record: a user takes another threshold", on(false_key, "committee")),
     ("tell for the origin", "the origin at a word: with no cheater, a user gets no name", on(shadowed))]
B = [("approval", "approval: a forgery", on(unasked, "none")), ("approval names the epoch", "it names the epoch: a forgery by an approval for another key", on(unasked, "other key")),
     ("approval names S", "it names S: a signature that TS-UF-4 bars", on(sets, "pair", "asked")),
     *[(r, "%s: the same" % r, on(level, h)) for r, h in (("size of S at an answer", "short"), ("S rises at an answer", "repeat"), ("form from the data", "form"))],
     ("own index", "the own index: the same", on(index, 2) + on(index, 3)), ("format from the data", "the format from the data: two proofs on one set of coins show the key", on(noise, "format")),
     ("own mu", "the own mu: a forgery", on(unasked, "mu")), ("own evaluation at an answer", "the own evaluation: the key shows", on(unasked, "bits")),
     ("noise reads l", "noise that reads l: a share of zero shows, and answers for two sets combine", on(unmasked)),
     ("noise reads l", "the same rule beside T - 1 cheaters: two proofs on one set of coins show the key", on(two_sets, "zero set") + on(two_sets, "pair")),
     ("noise reads l, noise reads h", "noise that reads neither l nor h: the key shows", on(noise, "request")), ("noise reads h, build at a load", "noise without h under two builds: the key shows", on(noise, "build")),
     ("noise for each position", "noise for each position: the key shows", on(noise, "same")),
     ("mask reads l", "masks read l: answers for two sets combine", on(sets, "zero set", "answered") + on(sets, "pair", "answered")), ("mask for each position", "masks for each position: too few answers sign", on(sets, "zero set", "answered") + on(positions)),
     *[(r, "%s: an honest party is named" % r, on(framed, h)) for r, h in (("anchor at a judge", "anchor"), ("T signatures at a judge", "signers"), ("data of the name", "twin"), ("build at a judge", "build"), ("signature", "unsigned"), ("key from the data", "key"),
                                                                          ("signature covers l", "request"), ("signature covers the values", "values"), ("signature covers the proof", "proof"), ("own evaluation at a judge", "vectors"), ("format at a judge", "format"))],
     ("a verdict is read for its origin", "a verdict is read for its origin: the same", on(elsewhere, False)),
     ("a verdict names the origin of the anchor, fixed data in a chain", "it names the origin of the anchor, with the fixed data in a chain: the same", on(elsewhere, True)),
     *[(r, "%s: the same" % r, on(rounding)) for r in ("round to the nearest", "the range of a rounded value")],
     *[(r, "%s: an honest coordinator gets no signature" % r, on(spoiled, h)) for r, h in (("passed answers", "false"), ("one request", "request"), ("distinct answers", "twice"), ("all of S", "part"))],
     ("passed answers, Algorithm 8", "with no proofs, the last test: a false signature comes out", on(spoiled, "out")), ("failure flag, Algorithm 8", "flag and last test: zero bytes come out", on(flagged))]
C = [*[(r, "%s: the key is lost" % r, on(orphans, h)) for r, h in (("old data of the name", "other"), ("old names lead back, fixed data at announcing", "spliced"), ("anchor before announcing", "none"))],
     ("build at announcing", "build at announcing: no T honest parties hold a share while the new parties run this build", on(orphans, "build")),
     ("draw once", "one announcement for a description: the key is lost", on(forgot, "again")), ("write keys first", "keys are written first: the same", on(forgot, "restart")),
     ("approved description", "the approved description: the key goes to cheaters", on(strangers, "description")), ("announced at a resharing", "announcements: the same", on(strangers, "announced")),
     ("names the run at a resharing", "they name the run: the key shows", on(borrowed, "key") + on(borrowed, "closed")),
     ("the word covers the epoch key", "the word covers the epoch key: the key shows with no cheater", on(own_keys)),
     ("join in the current epoch", "runs out of the current epoch only: a late read gives the key, or names an honest party", on(stale) + on(left_over, "dealt")),
     ("a reading at join erases", "a reading of the log at join erases: a late read gives the key", on(refreshed, "join")),
     ("run is open", "the test that a run is open: parties that fell after they erased get the key", on(behind, "close", "all") + on(behind, "successor", "all")),
     *[(r, "%s: the same" % r, on(behind, "close", h) + on(behind, "successor", h)) for r, h in (("a fresh view", "empty"), ("a drawn nonce", "guessed"), ("the nonce follows the announcements", "early"), ("anchor at the log", "other"))],
     ("one run for a number, a run is its description", "one run for a number, with the erasure at a rival description: at 2 of 2 a late read gives the key", on(rerun, False)),
     ("write the number first, a run is its description", "the number is written first, with this erasure: the same after a restart", on(rerun, True)),
     ("N from the data", "N from the data: the new committee cannot sign", on(unfit, "N")), ("T seats", "T old parties: runs toward lists of cheaters show the key with no T approvals in a run", on(seats, "short")), ("distinct seats", "distinct old parties: the same", on(seats, "repeat")),
     ("string from the data", "the string from the data: the key shows", on(strangers, "string")), ("old data from the record", "commitments from the record: the key is lost", on(false_share, "data")),
     ("fresh coins", "fresh coins for each run: the key shows", on(coins)), ("one common input", "one common input: the key goes to cheaters", on(strangers, "common")), ("inputs open", "inputs open their commitments: the key is lost", on(false_share, "input")),
     ("the commitment to the share", "the commitment to the share: the same", on(false_share, "zero")), ("coins for each encryption", "coins for each encryption: one cheater reads the key", on(one_seed, "encryption")),
     ("own output", "the output of the own run: refusals show epoch keys, and then the key", on(false_output, "handed")),
     ("contexts, a tag for the kind, the fields of a message", "context strings, with tag and fields of a message in a protocol: the same, or an honest party is named", on(false_output, "echo") + on(framed, "echo")),
     ("T signatures at Accept", "T signatures at Accept: the same", on(false_output, "one")),
     *[(r, "%s: the same, or an honest party is named" % r, on(false_output, h) + on(framed, h)) for r, h in (("distinct signers", "repeat"), ("T from the epoch before", "T"), ("keys from the epoch before", "keys"))],
     ("anchor at Accept", "the anchor at Accept: the key shows", on(false_output, "bare")), ("link names the epoch before", "the name of the epoch before in a link: the same", on(foreign, "true")),
     ("output has the description", "the description at Accept: the same", on(foreign, "theirs")), ("output has the description, own keys", "description and own keys, on an output of this key: the same", on(crossed)),
     ("a number goes with its old name", "a number goes with its old name: the key is lost", on(numbered)),
     ("the named log", "the named log: the key is lost", on(refreshed, "log")), ("keep keys of other descriptions", "a party that leaves keeps keys of other descriptions: the same", on(refreshed, "early")),
     ("erase what another output opened, erase keys of a retired run", "erase what another output opened, with the erasure at a successor: a late read gives the key", on(refreshed, "two")),
     ("erase the epoch key, erase keys of a retired run", "erase the epoch key, with this erasure: the same", on(retired, "epoch key")),
     ("build at Accept", "the own build at Accept: an honest party is named", on(other_build, "Accept")),
     *[(r, "%s: the key is lost" % r, on(logged, h)) for r, h in (("leave at a count only", "withheld"), ("whole output in the log", "hash"), ("no close after a count", "late close"), ("no count after a close", "late count"), ("one successor", "two"), ("exactly T signatures", "padded"))],
     ("fixed data in a chain, fixed data in the log, the origin stands beside the keys, a reading serves its origin", "fixed data in a chain and in the log, with the origin beside the keys and at a reading: a user gets no name", on(copied)),
     ("the origin stands beside the keys", "the origin stands beside the keys: a start does not read the log, and a late read gives the key", on(replayed, "down")),
     ("T signatures in the log", "T signatures in the log: the key is lost", on(false_output, "log")),
     *[(r, "%s: an honest run is stopped" % r, on(logged, h)) for r, h in (("T signatures on a close", "one close"), ("a close names the number", "old close"))],
     ("own seat", "the own index among the old ones: the same", on(spent)),
     *[("erase " + r, "erase %s: one late read gives the key or a forgery, or names an honest party" % r, on(retired, h)) for r, h in (("the share", "share"), ("mask keys", "masks"), ("the PRF key", "prf"), ("the signing key", "signing key"), ("inputs", "inputs"), ("the state of runs", "state"), ("the key of the link", "link"))],
     ("erase the signing key", "erase the signing key, where new parties accept late: refusals show epoch keys, and then the key", on(latecomer)),
     ("erase keys of a dead run", "erase keys of a closed run, or of a run whose retry counts: the key shows", on(replayed, "kept") + on(rival, 2)),
     ("a run is its description", "erase keys of a rival description with the same number: the same", on(rival)),
     ("erase keys of a retired run", "erase keys of an output that has a successor: the same", on(left_over, "slow"))]
E = [("tags of all servers", "tags of all servers: the key shows", on(served, "one")), ("servers from the data", "servers from the data: the same", on(served, "own")), ("tag names the request", "a tag names the request: a forgery", on(served, "message"))]
IDLE = [("one deal", "one deal for a set of keys, alone", on(false_deal)),
        ("build at a dealer", "the build at a dealer", on(other_build, "dealer")), ("openings", "the openings alone", on(false_deal)), ("own keys", "the own keys alone", on(stand_in) + on(crossed)),
        ("own description", "the own description alone", on(swapped, "T", 1)), ("data hold the description", "the test of the data on it alone", on(swapped, "T", 1) + on(told_apart, 1) + on(told_apart, 2)),
        ("the kind at a deal", "the kind at a deal alone", on(link_over, False)), ("the kind at confirm", "the kind at confirm alone", on(mixed, True) + on(mixed, False) + on(only_copy, "reports")),
        ("the kind at a user", "the kind at a user alone", on(mixed, False) + on(only_copy, "reports")), ("report after key generation", "reports after key generation only, alone", on(only_copy, "reports")),
        ("own nonce", "the own nonce alone", on(set_free, "word")),
        ("tell a current epoch", "words on current epochs alone", on(few, "tell")), ("one anchor for an origin", "one anchor for an origin alone", on(false_key, "second")),
        ("one run for a number", "one run for a number alone", on(rerun, False, True)), ("write the number first", "the number written first alone", on(rerun, True, True)),
        ("current epoch", "answers in the current epoch only", on(early)), ("format of M at an answer", "the format of M'", on(unasked, "raw")), ("i in S", "i in S", on(level, "stranger") + on(loose, (2, 3, 4))),
        ("S in the committee at an answer", "S in the committee at an answer", on(level, "outside") + on(loose, (1, 2, 6))), ("a set as the form asks at an answer", "a set as the form asks at an answer", on(level, "none") + on(loose, None)),
        ("noise reads h", "h alone", on(noise, "request")), ("noise reads i", "i alone", on(twins, False)),
        *[(r + " at a judge", r + " at a judge", on(ill, h)) for r, h in (("format of M", "M"), ("a set as the form asks", "none"), ("S rises", "S"), ("S in the committee", "out"), ("size of S", "size"), ("i in S", "i"))],
        ("count and range at a judge", "count and range at a judge", on(wide)), ("a verdict names the origin of the anchor", "the origin of the anchor in a verdict alone", on(elsewhere, True)),
        ("old names lead back", "names that lead back before an announcement alone", on(orphans, "spliced")), ("fixed data at announcing", "fixed data there alone", on(orphans, "spliced") + on(copied, True)), ("fixed data in a chain", "fixed data in a chain alone", on(copied) + on(elsewhere, True)), ("fixed data in the log", "fixed data in the log alone", on(copied)),
        ("a reading serves its origin", "the origin at a reading alone", on(copied) + on(copied, True)), ("serve no output with a successor", "the bar on serving an output with a successor", on(twice_moved, True) + on(twice_moved, False)),
        ("the description of a run", "the description of a run at Accept", on(older, "accept")), ("leave ends the current epoch", "leave ends the current epoch", on(older, "told")),
        ("erase the epoch key", "the erasure of the epoch key alone", on(retired, "epoch key") + on(accepted_twice)), ("erase what another output opened", "the erasure of what another output opened alone", on(refreshed, "two")),
        ("failure flag", "the failure flag alone", on(flagged)), ("Algorithm 8", "the last test beside proofs", on(spoiled, "out")),
        ("a description serves once", "the refusal of a second draw after an erasure", on(left_over, "again")), ("seats in the committee", "old parties of the committee", on(seats, "outside")),
        *[(r, r + " alone", on(false_output, "echo") + on(framed, "echo")) for r in ("contexts", "a tag for the kind", "the fields of a message")]]
LESS = [*[(r, r + ", toward lists with one cheater", on(seats, h, {1})) for r, h in (("T seats", "short"), ("distinct seats", "repeat"))],
        *[(r, r + ", if the honest holder of the words is asked", x) for r, x in (("confirmed at a user", on(only_copy, "teller", True)), ("an asker keeps the words", on(only_copy, "dealer", True) + on(only_copy, "teller", True)),
                                                                                  ("report after key generation, the kind at a user", on(only_copy, "reports", True)))]]
MORE = [(r, r + ", beyond a stop", x) for r, x in (("deal once", on(again, "dealt")), ("join once", on(again, "made")), ("names the run at a dealer", on(told_apart, 1) + on(told_apart, 2)),
                                                  ("names the run at key generation", on(swapped, "seat", "replay") + on(other_word)), ("own seat", on(seats, "absent")),
                                                  ("tell for the origin", on(false_key, "origin")), ("build at announcing", on(orphans, "rebuilt")))]
print("\n2. Small size: 17 values in an answer, and an ideal signature")
controls(check, A + B + C + E, IDLE + LESS + MORE, [honest(*x) for x in FORMS] + on(served, "honest"), World)
World.wide = True
plays = [p for _, _, row in A + B + C + E + IDLE + LESS + MORE for p in row]
check("under all rules the wider test of a win counts %d of %d plays" % (n := sum(bool(p(World(i))) for i, p in enumerate(plays)), len(plays)), n == 0)
World.wide = False
for text, play, control in (("a load, a start or a join is shown an old view of the log", on(refreshed, "down", 0) + on(replayed, "down", 0) + on(refreshed, "join", 0), on(refreshed, "down") + on(replayed, "down") + on(refreshed, "join")),
                            ("a run that is given up is not closed", on(replayed, "open"), on(replayed, "kept")), ("a cheater stays on through a resharing", on(stays_on, True), on(stays_on, False))):
    won, lost_ = (sum(bool(p(World(i))) for i, p in enumerate(x)) for x in (play, control))
    check("under all rules, %s, and one more read gives the key: %d of %d, and %d in the control" % (text, won, len(play), lost_), won == len(play) and not lost_)
print("\n3. Random orders of steps under all rules")
World.seen = Counter()
ends = [walk(World(n)) for n in range(400)]
check("400 walks with %(epochs)d epochs, %(counts)d that count and %(answers)d evaluations: no key shows or is lost, no forgery, no honest party named" % World.seen, all(ends))
for rule in ("keep keys of other descriptions", "leave at a count only", "noise reads l"):
    check("control: without %s, %d of 40 walks fail" % (rule, n := sum(not walk(World(n, [rule])) for n in range(40))), n > 0)
World.seen = Counter()
ends = [roam(World(n)) for n in range(300)]
check("300 walks with %(runs)d runs, in which %(falls)d parties fall: no key shows" % World.seen, all(ends))
check("control: without a fresh view, %d of 300 walks fail" % (n := sum(not roam(World(n, ["a fresh view"])) for n in range(300))), n > 0)
print("\nrows with a play: %d, %d, %d and %d; rules with no play found: %d, none with less help: %d, and none beyond a stop: %d; %d checks failed" % (len(A), len(B), len(C), len(E), len(IDLE), len(LESS), len(MORE), len(failed)))
sys.exit(1 if failed else 0)
