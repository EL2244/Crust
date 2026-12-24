"""Rime with bound sessions under chosen bytes, copies and falls. Its parties run the Python reference on bytes and make the tests of Tables A to C in section 9 of proofs/rime.md.

Run: python3 rime_copies_inputs.py   (five to eight minutes)
Honest runs sign for a stock verifier. Each play must fail under all rules and work with the rule of its row dropped. Such a play has two seeds, and a play of an idle row has one.
No party tests a premise. There the move works in both cases, and the game counts it only with the premise dropped.
Hashes, ML-KEM, ML-DSA and all sizes are real. Steering tries 512 offsets and not 4,096, unless honest parties must sign.
"""
import subprocess

from _inputs_kit import controls
from _rime_copies_sessions import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


LOG = """
import hashlib, honest, keygen, suites
w = honest.World(b"same")
seeds, data = w.make_key(suites.params(suites.suite_of(129), 2, 3))
w.sign({i: keygen.recover(seeds[i], w.description, data) for i in (1, 3)}, b"c", b"m")
digest = hashlib.sha256(b"".join(x for _, x in w.log)).hexdigest()
"""
Game(full=True)
importlib.import_module("honest").KINDS["masked"] = Signer, sign.Session
exec(LOG)
check("under all rules the parties send the bytes of the reference", digest == subprocess.run([sys.executable, "-B", "-c", LOG + "print(digest)"], cwd=sys.path[0], capture_output=True, text=True).stdout.strip())


def life(n, T, N, byte, fewer, count, stuck=False):
    """Honest parties and an honest coordinator, with a restart before each message. If stuck is set, the source of party 1 starts again on the same bytes at each restart."""
    g, ok = group(n, T, N, (), byte, fewer), np.zeros(2, int)
    n.full, NOW.who = True, None
    g.r, g.desk = load(g, end(g, begin(g))), Desk(n, g.pid)
    g.g, g.desk.word = g.r.g, g.r.g.gid
    for h in g.h.values():
        h.in_use = g.desk.published or must(publish(g, g.r))
    for m in range(count):
        S, msg = core.subsets(N, T)[m], b"message %d" % m
        if stuck:
            g.h[1].fresh = np.random.default_rng(1).bytes
            n.hits.add((1, "commit"))
        for h in g.h.values():
            h.restart()
            must(h.recover(data=h.data[h.in_use]))
            h.say(h.in_use, S, b"c", msg, times=40)
        sig = next(x for _ in range(40) for x in [session(n, g, S, b"c", msg)] if x)
        ok += [bool(Reader(n, g.pid, g.desk.published).accepts(data=g.r.data, ctx=b"c", msg=x, sig=sig)) for x in (msg, msg + b"!")]
    return ok


for T, N, byte, fewer, count in ((2, 3, 129, 0, 3), (2, 4, 130, 0, 3), (3, 4, 193, 16, 2), (3, 5, 130, 0, 2)):
    n = Game(T + N)
    ok, changed = life(n, T, N, byte, fewer, count)
    check("%d of %d, suite byte %d: %d of %d verify, %d on a changed message" % (T, N, byte + 32 * bool(fewer), ok, count, changed), ok == count and not changed and not n.refused)

two = lambda f, *a: [play(f, *a)] * 2
KEY, TWICE, FLAGS, NAMED, RETRY, SIGNED = ("the key", "one nonce is released on two challenges", "one nonce is tested on two challenges", "challenges are named before the session is bound",
                                           "a refused attempt is released", "a signature")
BITS, STALL = "nearly all of the hidden piece modulo 2", "an honest run stalls"
TABLE = (
    ("seed in run", "the seed in the run string: " + KEY, two(chosen_bytes)), ("signed entry", "signatures of round 2: " + KEY, two(false_key)), ("entry in round", "the entry under this signature: " + KEY, two(false_key)),
    ("coin opens", "a coin opens its digest: 16 chosen bits of rho", two(late_coin)), ("own entry", "the own entry: the same", two(own_coin)),
    ("place in coins, key in coins", "place and key in the coins of ML-KEM: " + KEY, two(one_coin)),
    ("sid in piece key, sid in piece label", "sid in key and label of a piece: " + KEY, two(two_matrices)), ("view in op", "view_2 in op: " + KEY, two(old_opening)),
    ("digest of a deal", "digests of deals: both verdicts of (V9) on new shares", two(new_seeds)), ("tag of a deal, pair identifiers", "the tag and the identifiers of pair keys: the hidden piece modulo 2", two(false_pair)),
    ("locks", "locks: " + KEY, two(plant, 3, 4, {3, 4}, {1})), ("zeros", "64 zero bytes: 10 chosen bits of t", two(late_image)), ("own entry, images", "the own entry and images in Load: " + KEY, two(changed_entry)),
    ("images, one sound run", "images in Load, with all honest runs copied at 2 of 3: " + KEY, two(plant, 2, 3, {1}, {2, 3})),
    ("images", "images in Load alone: the group publishes a key under which an honest set signs in none of twelve sessions", two(false_image)),
    ("all certify", "N certifications, and not N - 1: " + KEY, two(stand_in, "none")), ("gid in certify", "gid in a certification: " + KEY, two(stand_in, "main")), ("public in gid", "public in gid: " + KEY, two(changed_data, "image")),
    ("box in certify", "the box in a certification: the group publishes data from which a party cannot recover", two(other_box)),
    ("one sound run", "premise, one run is not copied: " + KEY, two(plant, 3, 4, {3, 4}, {1, 2})), ("one sound run", "premise, its bytes are not served again: " + KEY, two(plant, 3, 4, {3, 4}, {1, 2}, "again")),
    ("final set in runs", "premise, its party never falls: " + KEY, two(plant, 3, 3, {2}, {3}, "copy", (1,))),
    ("key of nonces", "nonces under kappa_i: " + KEY, two(known_nonce, "nonce")), ("key of sd", "sd under kappa_i: " + NAMED, two(known_nonce, "sd")),
    ("bytes in token", "the bytes of Commit in tk: " + KEY, two(lone, "offer")), ("handles in token", "hds in tk: " + KEY, two(lone, "list")), ("set in token", "S in tk: " + TWICE, two(other_set, "bytes")),
    ("gid in token", "gid in tk: " + TWICE, two(two_keys, "bytes")), ("gid of a state, gid in commit", "the gid of a state, and gid in cm: " + TWICE, two(two_keys, "move")),
    ("gid of a state", "the gid of a state at Respond: the difference of two hidden pieces", two(moved)), ("place in commit", "the place in cm: a copied digest passes Sign", two(copied_digest)),
    ("lb in mask", "lb in masks: " + BITS, two(masks, 2)), ("j in mask", "j in masks: " + BITS, two(masks, 1)), ("ssid in lb, picks in lb", "ssid and the picks in lb: " + BITS, two(masks, 2)),
    ("own source", "bytes from the own source, with no corrupt party: " + KEY, two(told, 129)), ("own source", "the same in suite 1 with no option: " + KEY, two(told, 1)),
    ("own source", "the own source at a start, in suite 1 with no option, beside two cheaters at 3 of 4: " + KEY, two(told_run)), ("rule of loss", "premise, no copy in suite 1 with no option: " + KEY, two(lone, "copy", 1)),
    ("seed in box", "the seed in the pad of the box: " + KEY, two(open_boxes)), ("key of masks", "masks under the pair key: the hidden piece modulo 2", two(public_mask)),
    ("round of a reply", "the round of a reply: " + STALL, two(reply_again)), ("words add", "a word that comes again adds its uses: " + STALL, two(second_word)),
    ("stored last", "a reply is stored after its count: the cap is passed", two(many_sessions, "again")),
    ("names", "names of starts: " + STALL, two(second_start)), ("names", "names of Offers: " + STALL, two(second_offer)),
    ("refusals count nothing", "a refused reply raises no count: " + STALL, two(junk_replies)), ("refusals count nothing", "a refused Reveal raises no count: " + STALL, two(many_sessions, "junk")),
    ("uses counted", "uses of a word are counted: more sessions than the word allows", two(many_sessions, "", 9, 2)), ("uses on disk", "and kept on disk: the same", two(many_sessions, "restart", 9, 2)),
    ("word of the group", "the word of the group on a gid: " + KEY, two(second_key, "group")),
    ("own handle", "the own handle in hds: " + TWICE, two(new_handles, "kept list")), ("kept set", "the kept S: " + TWICE, two(other_set, "copy")), ("own digest", "the own cm: " + KEY, two(lone, "digest")),
    ("handles in ssid", "hds in ssid: " + TWICE, two(new_handles, "new list")), ("mu in ssid", "mu in ssid: " + FLAGS, two(beside, "message")), ("sum in ssid", "the sum in ssid: " + FLAGS, two(beside, "sum")),
    ("digests in ssid", "the digests in ssid: " + FLAGS, two(beside, "digest")), ("gates", "gates: " + NAMED, two(early, "none")), ("ssid in tags", "ssid in tags: " + FLAGS, two(beside, "message")),
    ("ssid in gates", "ssid in gates: " + NAMED, two(early, "other")), ("maker in tags", "the maker in tags: " + FLAGS, two(beside, "own tag")), ("maker in gates", "the maker in gates: " + NAMED, two(early, "own")),
    ("seeds open", "each sd opens its digest: " + KEY, two(lone, "seeds")), ("tags", "tags: " + FLAGS, two(beside, "message")), ("coins formed", "coins from tk and lb: " + RETRY, two(again, "same")),
    ("all picks", "lb reads all picks: " + RETRY, two(again, "want")), ("rule of loss", "premise, no token on two complete sessions: " + KEY, two(lone, "copy")),
    ("final set in sessions", "premise, read with the final set: " + KEY, two(beside, "fall")),
    ("approved", "an approval: " + SIGNED, two(unapproved, "")), *((x + " approved", x + " in an approval: " + SIGNED, two(unapproved, x)) for x in ("gid", "set", "context", "message")),
    ("gid in use", "the published gid at a signer: a signature under another key", two(unapproved, "old key")), ("gid at reader", "the published gid at a relying party: " + KEY, two(second_key, "reader")),
    ("pid at reader, gid at reader", "pid and gid there: " + KEY, two(changed_data, "own")),
    *((w + r, w + t + ": the cap is passed", two(f, h)) for w, f in (("runs", many_runs), ("sessions", many_sessions)) for r, t, h in ((" capped", " are capped", ""), (" on disk", " are counted on disk", "restart"), (" raised first", " are counted first", "crash"))),
    ("one count", "one count of runs for all processes: the cap is passed", two(many_runs, "two")), ("one count", "one count of sessions for all processes: the cap is passed", two(many_sessions, "two")))
runs = [play(other_view), play(old_opening), play(plant, 3, 4, {3, 4}, {1}), play(stand_in, "main"), play(false_key)]
some = [play(two_keys, "bytes"), play(other_set, "copy"), play(beside, "sum"), play(again, "same")]
IDLE = (*((x, x + " alone", runs) for x in ("view in draw", "view in round", "view in pair", "view in lock", "view in gid")),
        ("view in draw, view in pair, view in lock", "the views in draws, ps and locks together", runs), *((x, x + " alone", [play(one_coin)]) for x in ("place in coins", "key in coins")),
        *((x, x + " alone", [play(two_matrices)]) for x in ("sid in piece key", "sid in piece label")), *((x, x + " alone", [play(false_pair)]) for x in ("tag of a deal", "pair identifiers")),
        ("images", "images alone, in plays for the key", [play(changed_entry)] + runs), ("one sound run", "a sound run alone, at 2 of 3", [play(plant, 2, 3, {1}, {2, 3})]), ("pid at reader", "pid at reader alone", [play(changed_data, "own")]),
        ("gid in commit", "gid in commit alone", [play(two_keys, "move"), play(moved)]), *((x, x + " alone", some) for x in ("party in token", "gid in ssid", "set in ssid")),
        *((x, x + " alone", some + [play(masks, 2)]) for x in ("ssid in lb", "picks in lb")), ("own description", "the own description at Recover", [play(strangers)]), ("filed by request", "the request in the name of a stored reply", [play(other_request)]))
controls(check, TABLE, IDLE, [play(parts, 193), play(parts, 130), play(repeats), play(false_image, False), lambda n: (life(n, 2, 3, 129, 0, 2, True) == [2, 0]).all() and n.four()], make=Game)
print("rows with plays: %d, idle rows: %d; tests of the base with no play:" % (len(TABLE), len(IDLE)), "; ".join(sorted(BASE)))
sys.exit(1 if bad else 0)
