#!/usr/bin/env python3
"""Prints the timing tables of the lattice-node design's page from the *_times.out files.
An argument names another folder of such files."""
import sys
from statistics import median

import measured
from measured import (Times, hash_roots_us, payment, record_chunk, slim, validate_us)


def table(title, heads, rows):
    print("\n" + title)
    print("  %-58s" % "" + "".join("%16s" % h for h in heads))
    for name, cells in rows:
        print("  %-58s" % name + "".join("%16s" % c for c in cells))


def ms(x):
    return "%.0f" % x if x >= 10 else "%.1f" % x if x >= 1 else "%.2f" % x


def span(values):
    low, high = ms(min(values)), ms(max(values))
    return low if low == high else low + "-" + high


def labels(*names):
    """A cell that spans the medians of these labels, or is empty if the run has none of them."""
    def cell(t):
        found = [t[n] for n in names if n in t]
        return span(found) if found else ""
    return cell


def both(name):
    """A cell for a job that the scenario does twice, on different inputs."""
    return lambda t: span([t.least(name), t[name]])


def other_roots(t):
    return t["WALLET c=1 new notes, before the signature"] + t["prover: Flush + release"]


def cutting(t):
    """The step, and for the large set the product of the roots that stay."""
    return span([t["aggregator: Unmerge"],
                 t["aggregator: Unmerge 5 of 7,685"] + t["validator: roots to coefficients 7,685"]])


def builder(t):
    """These labels cover steps with different numbers of children, so the span starts at the least."""
    names = ["builder: ingest", "builder: route+store", "builder: pair"]
    if names[0] not in t:
        return ""
    return span([t.least(n) for n in names] + [t[n] for n in names])


def seal_check(t):
    return span([median(t.find(r"proof ([\d.]+) window")), t["validator: seal check 7,685 roots"]])


JOBS = [
    ("New notes: before approval", labels("WALLET c=1 new notes, before the signature")),
    ("New notes: after approval", labels("WALLET after the signature")),
    ("New notes: the slim form", lambda t: ms(slim(t))),
    ("New notes: in all", lambda t: ms(payment(t))),
    ("Old notes, already synced +", labels("WALLET c=1 old notes, synced, total")),
    ("A 2-of-3 account, after approval +", labels("WALLET 2-of-3, after the signatures")),
    ("A payment of two cells +", labels("WALLET c=2 old notes, total")),
    ("Changing the fee +", labels("HOST fee change")),
    ("Renewing +", labels("HOST re-prove, old notes")),
    ("The root b alone +", labels("host: Sig+Join (authority only) + release")),
    ("The other roots alone +",
     lambda t: "" if "wallet: Kec" in t else ms(other_roots(t))),
    ("A co-payer, who sends two objects ++", both("CO-PAYER, own half")),
    ("Receiving and checking a slim form",
     labels("mempool: check a payment", "receive (unslim, decide, admit)", "r",
            "wallet: receive segment", "aggregator: receive 7,685 roots")),
    ("Joining b to the other roots +", labels("STRANGER joins proof and authority")),
    ("Joining two co-payers +", labels("JOINER of two co-payers")),
    ("Rerandomizing +", labels("anyone: rerandomise")),
    ("Merging, from small sets to large",
     labels("aggregator: Merge", "aggregator: Merge 2,560+2,560 roots",
            "aggregator: Merge 7,680+5 roots")),
    ("Cutting, from small sets to large", cutting),
    ("Lifting", labels("aggregator: Lift")),
    ("Builder: Ingest, RouteStore or Pair", builder),
    ("Service: one epoch of a note", labels("service: extend 1 index")),
    ("Service: two epochs of a note, first step", labels("service: extend 2 indices")),
    ("Service: releasing its segment +", labels("service: drop + release")),
    ("Wallet: binding the segment to its note", labels("wallet: old note by chunk + bind")),
    ("A note's first sync, proved locally", labels("wallet: Ext3 (start)")),
    ("The last merge, and the release", labels("aggregator: last Merge + release, 7,685 roots")),
    ("Making the final proof", labels("miner: seal", "miner: seal 7,685 roots")),
    ("Checking the final proof", seal_check),
    ("Recording 3,600 values", lambda t: ms(record_chunk(t))),
    ("Hashing roots, us per payment", lambda t: ms(hash_roots_us(t))),
    ("Multiplying out 7,685 roots", labels("validator: roots to coefficients 7,685")),
    ("Validating full blocks, us per payment", lambda t: ms(validate_us(t))),
    ("Setup", lambda t: ms(median(t.find(r"setup (\d+) ms")))),
]


def scenario(name):
    return Times("scenario_" + name)


def appendix_h():
    names = ["nocap", "stock", "nplus", "cap", "nplus_stock", "noifma"]
    heads = ["P, no cap", "S", "N+, P, cap", "P, cap", "N+, S", "cap, no IFMA"]
    runs = [scenario(n) for n in names]
    table("Appendix H, Section 3 (ms; + before the slim form; residue evidence unless N+)",
          heads, [(name, [cell(t) for t in runs]) for name, cell in JOBS])
    chains = [Times("chain_" + n) for n in ["nocap", "cap", "nplus", "nopad"]]
    table("16 distinct payments (ms)", ["P, no cap", "P, cap", "N+, P, cap", "no pads or cap"], [
        (name, [ms(t[label]) for t in chains]) for name, label in [
            ("Wallet, warm", "wallet time, warm"),
            ("Wallet, first payment", "wallet time, first payment"),
            ("Checking and merging", "aggregator: pool test + Merge, a payment")]] + [
        ("A relay's check", [ms(t["unslim"] + t["decide"] + t["admit"]) for t in chains])])
    cap, slow = scenario("cap"), scenario("noifma")
    ratios = [slow[k] / cap[k] for k in cap.rows if k in slow and cap[k] > 10]
    print("\nWithout IFMA, jobs over 10 ms take %.2f to %.2f times as long" %
          (min(ratios), max(ratios)))


def appendix_c():
    none, capped = scenario("nopad"), scenario("cap")
    chains = [Times("chain_nopad"), Times("chain_cap")]
    both_runs = [none, capped]
    table("Appendix C (lattice instance), Section 3 (ms)", ["no pads or cap", "capped"], [
        ("Reference payment with its slim form, new notes", [ms(payment(t)) for t in both_runs]),
        ("The same, from old notes",
         [ms(t["WALLET c=1 old notes, synced, total"] + slim(t)) for t in both_runs]),
        ("Two cells, old notes, without the slim form",
         [ms(t["WALLET c=2 old notes, total"]) for t in both_runs]),
        ("A segment's first step, over two epochs", [ms(t["service: extend 2 indices"]) for t in both_runs]),
        ("Checking and merging a proof",
         [ms(t["aggregator: pool test + Merge, a payment"]) for t in chains]),
        ("Final proof", [ms(t["miner: seal 7,685 roots"]) for t in both_runs])])
    names = ["nopad", "zeropad", "nocap", "cap"]
    steps = [Times("steps_" + n) for n in names]
    rows = [(name, [ms(t[label]) for t in steps]) for name, label in [
        ("Two spends (Act2)", "wallet: Act2 (new, new)"),
        ("A signature (Sig)", "Sig, no child"),
        ("Merge of received proofs, which needs no pads", "Merge, two received children"),
        ("Merge of the wallet's own steps", "Merge, two private children"),
        ("Rerandomize", "rerandomize")]]
    rows.append(("A whole payment, with its slim form", [ms(payment(scenario(n))) for n in names]))
    rows.append(("Room for a rule, constraints",
                 ["%d" % t.find(r"room for a rule: (\d+)")[0] for t in steps]))
    rows.append(("A release, bytes",
                 ["%d" % median(t.find(r"loose form (\d+) B")) for t in steps]))
    rows.append(("Its slim form, bytes",
                 ["%d" % median(t.find(r"slim form (\d+) B")) for t in steps]))
    table("Appendix C (column pads), Section 4 (ms)",
          ["no pads", "zero pads", "random pads", "pads and cap"], rows)
    ranked = scenario("ranked")
    jobs = ["wallet: Act2 (new, new)", "wallet: Sig+Join + release", "anyone: rerandomise",
            "aggregator: Merge", "aggregator: Lift", "miner: seal"]
    table("Appendix C (ranked profile): least times (ms)", ["default", "ranked", "ratio"], [
        (j, [ms(capped.least(j)), ms(ranked.least(j)), "%.2f" % (ranked.least(j) / capped.least(j))])
        for j in jobs])
    print("  A kept proof of {b}: %s ms" %
          ms(ranked["host: Sig+Join (authority only) + release"] + slim(ranked)))


def appendix_d():
    steps = [Times("steps_" + n) for n in ["nopad", "nocap", "cap"]]
    table("Appendix D (Poseidon variant), Section 4 (ms)", ["no pads or cap", "pads", "pads and cap"], [
        (label, [ms(t[label]) for t in steps]) for label in [
            "StretchExt, no child", "identity step, one child", "Merge, two received children",
            "rerandomize", "Sig, no child", "Sig, one child", "Sig, no child, released",
            "Sig, one child, released"]])
    runs = [scenario(n) for n in ["stock", "nocap", "cap"]]
    table("Appendix D (standard variant), Section 4 (ms, without the slim form)",
          ["S", "P, no cap", "P, cap"],
          [(name, [labels(label)(t) for t in runs]) for name, label in [
              ("New notes: before the signature", "WALLET c=1 new notes, before the signature"),
              ("The same: after the signature", "WALLET after the signature"),
              ("A 2-of-3 account: after the signatures", "WALLET 2-of-3, after the signatures"),
              ("Kec", "wallet: Kec"), ("Alg", "wallet: SigAlg"),
              ("Signer join", "wallet: join signers"), ("Merge", "aggregator: Merge")]])


def appendix_e():
    years = [Times("year_nopad"), Times("year_cap")]
    rows = []
    for job in ["mode W, the Pair steps that all notes share", "mode W, a year at once", "mode W, epoch by epoch",
                "mode C, a year at once: wallet, with its check", "mode C, a year at once: service",
                "mode C, epoch by epoch: wallet, with its checks", "mode C, epoch by epoch: service"]:
        rows.append((job + " (s)", ["%.2f" % median(t.find(job + r" +\d+ steps +([\d.]+) s")) for t in years]))
    for name, label in [
            ("Ingest", "builder: ingest"), ("Route", "builder: route"),
            ("RouteStore", "builder: route+store"), ("TJoin", "builder: tree join"),
            ("Pair", "builder: pair"), ("Seg on a TREE", "W: local Seg, 1 index"),
            ("Seg on a PAIR", "W: local Seg, 2 indices"), ("NoteInit", "NoteInit"),
            ("Bind, continuing", "Bind, continuing"), ("Bind, new segment", "Bind, new segment"),
            ("Drop, released", "service: drop + release"), ("Slim form", "slim (node + pack)"),
            ("Witness of one read", "mode W: witness of one read"),
            ("Test of an evidence file of one chunk", "mode W: test of a one-chunk file")]:
        rows.append((name + " (ms)", [ms(t[label]) for t in years]))
    rows.append(("The same, for each further value (us)",
                 ["%.2f" % median(t.find(r"test ([\d.]+) us a value")) for t in years]))
    table("Appendix E (residue evidence; windows and sync): one note over 103 epochs",
          ["no pads or cap", "pads and cap"], rows)

    trees = [Times("trees_" + n) for n in ["nopad", "cap", "noifma"]]
    rows = [(name + " (us per value)", ["%.2f" % median(t.find(p + r" ([\d.]+)")) for t in trees])
            for name, p in [("Sorting", "sort"), ("Hashing the list", "list hash"),
                            ("Hashing the tree", " tree"), ("The same, batched", "batched")]]
    for name, label in [("Ext3, start", "wallet: Ext3 (start)"), ("Ext3", "wallet: Ext3"),
                        ("Ext2, start", "wallet: Ext2 (start)"), ("Ext2", "wallet: Ext2"),
                        ("Seg3, first", "service: Seg3 (first)"), ("Seg3", "service: Seg3"),
                        ("Seg2", "service: Seg2"), ("Init", "wallet: Init + bind")]:
        rows.append((name + " (ms)", [ms(t[label]) for t in trees]))
    for mode in "WC":
        rows.append(("103 epochs in mode %s (s, wall clock)" % mode,
                     ["%.2f" % median(t.find(r"mode %s: \d+ nodes ([\d.]+) s" % mode)) for t in trees]))
    table("Appendix E (profile N), Section 4", ["no pads or cap", "pads and cap", "no IFMA"], rows)

    steps = [Times("steps_cap"), Times("steps_noifma")]
    table("Hashing and naming (us)", ["IFMA", "no IFMA"], [
        (name, ["%.3g" % (1e3 * sum(t[k] for k in keys) / n) for t in steps])
        for name, keys, n in [
            ("A Poseidon permutation", ["Poseidon: 4,096 permutations, one by one"], 4096),
            ("The same, batched", ["Poseidon: 4,096 permutations, batched"], 4096),
            ("Naming a chunk, per value",
             ["chunk of 3,600: coefficients", "chunk of 3,600: test CI", "chunk of 3,600: name"], 3600),
            ("A chunk's coefficients (ms)", ["chunk of 3,600: coefficients"], 1000),
            ("Test CI on a chunk (ms)", ["chunk of 3,600: test CI"], 1000),
            ("A hash tree of depth 6 over a chunk (ms)", ["chunk of 3,600: hash tree of depth 6"], 1000),
            ("The same, per value", ["chunk of 3,600: hash tree of depth 6"], 3600),
            ("A hash tree of depth 5, per value", ["chunk of 1,024: hash tree of depth 5"], 1024)]])


def appendix_f():
    devices = [Times("device_" + n) for n in ["l34", "mk", "iv", "l34_noifma"]]
    table("Appendix F (wallet prototype), Section 2 (ms, lowest median of 14 runs)",
          ["L34", "MK", "IV", "L34, no IFMA"],
          [(name, ["%.2f" % t.lowest_median(label) for t in devices]) for name, label in [
              ("Scanning someone else's cell", "scan, foreign cell"),
              ("Scanning a cell that pays the account", "scan, cell that pays us"),
              ("Build on the host", "Build")]])
    scan = devices[0].lowest_median("scan, foreign cell")
    print("  Scanning 100 transactions a second with L34: %.0f core-minutes a day" %
          (scan * 1e-3 * 100 * 86400 / 60))
    joints = [Times("joint_3"), Times("joint_7")]
    table("Appendix F (keys and delivery), Section 5: co-payers (ms)", ["3 parties", "7 parties"], [
        (label, [ms(t[label]) for t in joints]) for label in [
            "PARTY after the press", "PARTY 0 (makes com) after the press", "wallet: Act1",
            "party: Flush + release", "joiner: receive", "joiner: Merge", "joiner: PartMerge",
            "joiner: PartClose + release", "slim (node + pack)"]])
    attest = [Times("attest"), Times("attest_noifma")]
    table("Appendix F (keys and delivery), Section 6: ATTEST (ms)", ["IFMA", "no IFMA"], [
        (label, [ms(t[label]) for t in attest]) for label in [
            "PAYER: all steps", "PAYER: final proof", "PAYER: check",
            "ADDR: all steps", "ADDR: final proof", "ADDR: check"]])


def appendix_g():
    steps = [Times("steps_" + n) for n in ["nopad", "nocap", "cap"]]
    runs = [scenario(n) for n in ["nopad", "nocap", "cap"]]
    rows = [(label, [ms(t[label]) for t in steps]) for label in [
        "StretchExt, no child", "identity step, one child", "Merge, two received children",
        "identity step, child not cached", "Merge, children not cached"]]
    rows += [(name, [ms(t[label]) for t in runs]) for name, label in [
        ("A payment from new notes, loose form", "WALLET c=1 new notes, total"),
        ("A payment from old notes, loose form", "WALLET c=1 old notes, synced, total"),
        ("A payment of two cells, loose form", "WALLET c=2 old notes, total"),
        ("Joining two co-payers, loose form", "JOINER of two co-payers")]]
    rows.append(("The slim form", [ms(slim(t)) for t in runs]))
    rows += [(label, [ms(t[label]) for t in steps]) for label in [
        "loose form: in all", "loose form: Dec", "slim form: in all", "slim form: Dec", "test Adm",
        "test SI, 7,685 roots", "Merge after a loose receipt", "Merge after a slim receipt"]]
    table("Appendix G (slim form), Section 4 (ms)",
          ["no pads or cap", "pads", "pads and cap"], rows)


def comparisons():
    """Sums that the comparison tables quote. Each counts the slim form of what is sent."""
    runs = [scenario(n) for n in ["nocap", "cap", "stock"]]
    chains = [Times("chain_nocap"), Times("chain_cap")]
    sums = [
        ("A payment from new notes", payment),
        ("Of that, after approval", lambda t: t["WALLET after the signature"] + slim(t)),
        ("A payment from old notes", lambda t: t["WALLET c=1 old notes, synced, total"] + slim(t)),
        ("A 2-of-3 payment", lambda t: t["WALLET c=1 new notes, before the signature"]
         + t["WALLET 2-of-3, after the signatures"] + slim(t)),
        ("Each further signer", lambda t: t["WALLET 2-of-3, after the signatures"]
         - t["WALLET after the signature"]),
        ("Two cells", lambda t: t["WALLET c=2 old notes, total"] + slim(t)),
        ("A stranger checks and joins b and the other roots",
         lambda t: t["STRANGER joins proof and authority"] + slim(t)),
        ("The same without the two checks",
         lambda t: t["stranger: Merge proof, authority + release"] + slim(t)),
        ("One co-payer's two proofs", lambda t: t["CO-PAYER, own half"] + 2 * slim(t)),
        ("A stranger joins two co-payers", lambda t: t["JOINER of two co-payers"] + slim(t)),
        ("Changing the fee", lambda t: t["HOST fee change"] + slim(t)),
        ("Renewing", lambda t: t["HOST re-prove, old notes"] + slim(t)),
        ("Rerandomizing, without the check", lambda t: t["anyone: rerandomise"] + slim(t)),
        ("A cut, released", lambda t: t["aggregator: Unmerge"] + t["aggregator: release"] + slim(t)),
        ("A lift, released", lambda t: t["aggregator: Lift"] + t["aggregator: release"] + slim(t)),
        ("Merging and lifting two small aggregates", lambda t: t["aggregator: Merge"]
         + t["aggregator: Lift"] + t["aggregator: release"] + slim(t)),
        ("Block proof for a lone payment",
         lambda t: t["miner: release before the seal"] + t["miner: seal"]),
        ("Block proof from the last merge on", lambda t:
         t["aggregator: last Merge + release, 7,685 roots"] + t["miner: seal 7,685 roots"]),
        ("Checking a block of 1,537, before recording", lambda t:
         t["validator: seal check 7,685 roots"] + t["validator: the same, batched"]
         + t["validator: roots to coefficients 7,685"]),
    ]
    table("Comparison tables (ms)", ["P, no cap", "P, cap", "S"],
          [(name, [ms(f(t)) for t in runs]) for name, f in sums])
    rows = []
    for n in (75, 128, 512, 910):
        rows.append(("Checking, merging and the block proof, per payment of %d" % n, [
            ms(c["aggregator: pool test + Merge, a payment"]
               + (t["miner: release before the seal"] + t["miner: seal"]) / n)
            for c, t in zip(chains, runs)]))
    table("Blocks, as sums of steps (ms)", ["P, no cap", "P, cap"], rows)


if len(sys.argv) > 1:
    measured.FOLDER = sys.argv[1]
print(scenario("cap").machine)
for section in (appendix_h, appendix_c, appendix_d, appendix_e, appendix_f, appendix_g, comparisons):
    section()
