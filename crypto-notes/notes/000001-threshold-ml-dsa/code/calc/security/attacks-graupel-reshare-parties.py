"""The parties of _graupel_reshare.py, on which the plays against Graupel's resharing run, against the vectors of the crate.

Run: python3 attacks-graupel-reshare-parties.py
Under all rules they form each line of graupel/reshare/vectors/run.txt. The new committee signs its key file and a
message for the stock verifier, and the file erases the old shares.
"""
from _graupel_reshare import *
from _graupel_ring import CODE

GIVEN = dict(x.split(" = ") for x in (CODE / "graupel/reshare/vectors/run.txt").read_text().splitlines() if x[:1] not in ("", "#"))
short = lambda b: hashlib.shake_256(b).digest(32).hex()
deal = Deal(2, 3, "run dealer")
move = Move(deal, 3, 4, "reshare")
move.label = "vectors"


def lines(drop=()):
    relay, olds, news = move.start([1, 3], drop=drop)
    out = {"old committee": move.old.hash.hex(), "new committee": move.new.hash.hex()}

    def note(n, hosts, sent):
        out.update({f"round {n}, host {k}": short(x) for k, x in zip(hosts, sent)})
        return sent

    every, old, new = olds + news, [0, 2], [3, 4, 5, 6]
    replies = relay.after1(note(1, old + new, [p.step1() for p in every]))
    replies = relay.after2(note(2, old + new, [p.step2(r) for p, r in zip(every, replies)]))
    replies = relay.after3(note(3, old, [p.step3(r) for p, r in zip(olds, replies)]))
    fresh = b"".join(note(4, new, [p.step4(r) for p, r in zip(news, replies)]))
    replies = relay.after5(note(5, new, [p.step5(fresh) for p in news]))
    lists = b"".join(note(6, new, [p.step6(r) for p, r in zip(news, replies)]))
    for p, r in zip(news, relay.after5(note(7, new, [p.step7(lists) for p in news]))):
        p.finish(r)
    out.update({f"stored share of new party {p.index}": short(record_bytes(p.record)) for p in news})
    out["new group key"], out["report"] = short(news[0].record["group"]), short(report_of(news[0].record))
    return out, [p.record for p in news]


formed, records = lines()
equal = sum(GIVEN[k] == v for k, v in formed.items())
print(f"lines of run.txt: {len(GIVEN)}, formed {len(formed)}, equal {equal}")
assert equal == len(formed) == len(GIVEN)
for rule in ("stored handle", "record"):
    print(f"with the rule '{RESHARE_RULES[rule]}' dropped: {sum(GIVEN[k] != v for k, v in lines([rule])[0].items())} lines change")
file, hosts = sign_file(records[1:], deal.loaded, "file"), {"old": deal.records[1], "new": records[0]}
take_file(hosts, file)
print("the key file passes the stock verifier:", file_holds(deal.pk, file), "| places left at a host of both committees:", list(hosts))
print("new parties 1, 2 and 4 sign for the stock verifier:", signs([records[k] for k in (0, 1, 3)], deal.loaded, "sign"))
assert file_holds(deal.pk, file) and list(hosts) == ["new"]
