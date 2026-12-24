"""overheard.py SPEC HEARD OUT: from the folders HEARD/0 to HEARD/8 of overhear.c, one file in the form of record.py for each entry
that gets a secret: of the lengths that occur in all nine lives, the longest secret with the shortest public input."""
import glob, os, struct, sys
spec, heard, out = sys.argv[1:]
names, lives = [x.split()[1] for x in open(spec) if x[:5] == "entry"], []
for life in range(9):
    lives.append({})
    for f in sorted(glob.glob(f"{heard}/{life}/*")):
        b, at = open(f, "rb").read(), 0
        while at < len(b):
            head, parts = struct.unpack_from("<6Q", b, at), []
            at += 48
            for n in head[1:]:
                parts.append(b[at:at + n]); at += n
            lives[-1].setdefault(head, parts)
blob = lambda x: struct.pack("<Q", len(x)) + x + bytes(-len(x) % 8)
os.makedirs(out, exist_ok=True)
for e in sorted({h[0] for h in lives[0]}):
    h = min((h for h in lives[0] if h[0] == e and all(h in l for l in lives)), key=lambda h: (-h[4] - h[5], h[2] + h[3]))
    pub, inp, msg = lives[0][h][:3]; pages = -(-len(pub) // 4096)
    open(f"{out}/{names[e]}.call", "wb").write(struct.pack("<32s5Q", names[e].encode(), len(pub), 0, h[4], h[5], 9) + blob(struct.pack(f"<{pages}Q", *range(pages))) + blob(b"")
        + b"".join(map(blob, [pub.ljust(4096 * pages, b"\0"), inp, msg] + [l[h][3] + l[h][4] for l in lives])))
    print(names[e], *h[1:])
