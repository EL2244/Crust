#!/usr/bin/env python3
"""subset.py FILE.llbc: refuses what lies outside the subset of Rust to which the crate keeps."""
import json, re, sys
crate = json.load(open(sys.argv[1]))["translated"]
types, consts, own, bad = {}, {}, set(), set()

def walk(x):
    yield x
    for y in x.values() if isinstance(x, dict) else x if isinstance(x, list) else []:
        yield from walk(y)

for x in walk(crate):  # shared values, numbered for each sort
    if isinstance(x, dict) and list(x) == ["Value"] and isinstance(x["Value"], list) and isinstance(x["Value"][0], int):
        n, v = x["Value"]
        (consts if isinstance(v, list) else types if len(v) == 1 else {})[n] = v
known = lambda x, table: table[x["Deduplicated"]] if "Deduplicated" in x else x["Value"][1]

def parts(t):
    """A type, the types in it and its constants."""
    t = known(t, types)
    (form, v), = t.items()
    yield t
    inner, sizes = {"Ref": ([v[1]], []), "Slice": ([v[0]], []), "Array": ([v[0]], [v[1]])}[form] if form in ("Ref", "Slice", "Array") else ([], [])
    if form == "Adt":
        inner, sizes = v["generics"]["types"], v["generics"]["const_generics"]
    yield from (known(c, consts)[0] for c in sizes)
    for u in inner:
        yield from parts(u)

name = lambda d: "::".join(p["Ident"][0] for p in d["item_meta"]["name"] if "Ident" in p)
local = lambda kind: [d for d in crate[kind] if d and d["item_meta"]["is_local"]]
for d in local("type_decls"):
    if name(d) != "fastp::system::Secret":  # keys and seeds differ in length
        own.add(d["def_id"])
for d in local("fun_decls"):
    seen = {json.dumps([p["Adt"]["id"], [known(c, consts)[0] for c in p["Adt"]["generics"]["const_generics"]]])
            for x in walk(d["body"]) if isinstance(x, dict) and "locals" in x and "arg_count" in x for v in x["locals"]
            for p in parts(v["ty"]) if isinstance(p, dict) and "generics" in p.get("Adt", "") and p["Adt"]["id"] in own}
    if len({json.loads(x)[0] for x in seen}) < len(seen):
        bad.add(f"{name(d)}: outside the subset")
    for x in walk(d["body"]):
        if not isinstance(x, dict):
            continue
        if "Regular" in x and "Fun" in x["Regular"]["kind"]:
            if any(known(t, types).get("Ref", [0])[-1] == "Mut" for t in x["Regular"]["generics"]["types"]):
                bad.add(f"{name(d)}: outside the subset")
        if "Assign" in x and re.match(r"..BinaryOp.: ...(Div|Rem)", json.dumps(x["Assign"][1])) and "Signed" in json.dumps(known(x["Assign"][0]["ty"], types)):
            bad.add(f"{name(d)}: outside the subset")
for c in consts.values():
    if not re.fullmatch(r"[\w ,.:]*", c[0].get("Str", "") if isinstance(c[0], dict) else ""):
        bad.add("constant outside the subset")
for f in crate["files"]:
    if f["crate_name"] not in ("core", crate["crate_name"]) or not re.fullmatch(r"[a-z0-9_/.]+", *f["name"].values()):
        bad.add("source outside the subset")
sys.exit("\n".join(sorted(bad)) or None)
