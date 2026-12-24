# same.py OUT KIND:N:FILE ...: writes the modules KF* for the kernel's test that the bytes of KB* and the placements of KD* are those of the
# modules Disk*, which dump.sh writes from the same arguments. It reads the sizes of the files alone. ../aggregate-kernel.sh says what a reader trusts.
import sys, os
LINE = 2048  # bytes, as in dump.sh
def module(out, name, imports, c, doc, body):
    ns = "Aggregate.Iop.Fidelity.Kernel.MF%d" % c
    open("%s/%s.lean" % (out, name), "w").write("".join("import %s\n" % i for i in ["Aggregate.Kernel.Proof.Dump"] + imports) + "\n/-! %s, written by same.py. -/\n\n" % doc
        + "set_option Elab.async false\nset_option maxRecDepth 100000\n\nnamespace %s\n\nopen Files\n\n%s\n\nend %s\n" % (ns, "\n".join(body), ns))
holds = lambda name, test, value="true": "theorem %s : %s = %s := by decide +kernel" % (name, test, value)
flip = lambda lines, i, bit: "(List.set %s %d (List.getD %s %d 0 ^^^ 1 <<< %d))" % (lines, i, lines, i, bit)
def trw(out, c, size):
    n = -(-size // LINE); disk = "Disk.trw%d" % c
    test = lambda lines, r=size - (n - 1) * LINE: "Files.sameK (Files.chunks MB%d.src) 13 %s %d %d 9" % (c, lines, LINE, r)
    module(out, "KF%dL" % c, ["Disk", "KB%d" % c], c, "The list of system %d is the file of the dump" % c,
        [holds("lines", test("(Disk.dump.trw %d)" % c)), "theorem list : MB%d.file = Disk.dump.list %d := list_eq lines" % (c, c)])
    # A changed bit in the first byte, within and in the last byte, a lost first digit, lines lost, doubled and exchanged, and a zero byte more.
    faults = [flip(disk, 0, 8 * LINE - 1), flip(disk, n // 2, 8 * LINE // 2), flip(disk, n - 1, 0), flip(disk, 1, 8 * LINE),
        "(List.eraseIdx %s %d)" % (disk, n // 3), "(List.dropLast %s)" % disk, "(List.headD %s 0 :: %s)" % (disk, disk),
        "(List.getD %s 1 0 :: List.eraseIdx %s 1)" % (disk, disk)]
    more = test("(List.set %s %d (List.getD %s %d 0 <<< 8))" % (disk, n - 1, disk, n - 1), size - (n - 1) * LINE + 1)
    module(out, "KF%dLCtl" % c, ["Disktrw%d" % c, "KB%d" % c], c, "Faults that the kernel refuses",
        [holds("list_fault%d" % k, t, "false") for k, t in enumerate([test(f) for f in faults] + [more])])
def place(out, c, size, piece=24, most=24):
    w = LINE // 8; full, r = divmod(size // 8, w); disk = "Disk.place%d" % c; f = "(word MD%d.dat)" % c
    test = lambda a, k, width, lines=disk: "linesK %s %d %d (List.drop %d %s) %d" % (f, width, k, a, lines, a * w)
    steps = [(a, min(piece, full - a), w) for a in range(0, full, piece)] + [(full, 1, r)] * (r > 0)
    mods = []
    for j in range(0, len(steps), most):
        mods.append("KF%dP%d" % (c, len(mods)))
        module(out, mods[-1], ["Diskplace%d" % c, "KD%d" % c], c, "Lines of the placement of system %d" % c, [holds("t%d" % s[0], test(*s)) for s in steps[j:j + most]])
    end = full + (r > 0); body = ["theorem r%d : Tail %s %s %d %d 0 := .nil (by decide +kernel)" % (end, f, disk, end, size // 8)]
    for (a, k, _), b in reversed(list(zip(steps, [s[0] for s in steps[1:]] + [end]))):
        body.append("theorem r%d : Tail %s %s %d %d %d := .step _ t%d r%d" % (a, f, disk, a, a * w, size // 8 - a * w, a, b))
    body += ["theorem named : Disk.dump.place %d = %s := rfl" % (c, disk),
        "theorem placement : MD%d.dat.cert = Disk.dump.placement %d := placement_eq (named ▸ r0)" % (c, c)]
    module(out, "KF%dP" % c, ["Disk"] + mods, c, "The placement of system %d is the file of the dump" % c, body)
    # A changed bit in each word of the first line, in a high place of a word, in the first digit and in the last line, and a line at the wrong place.
    last = steps[-1][0] + steps[-1][1] - 1
    module(out, "KF%dPCtl" % c, ["Diskplace%d" % c, "KD%d" % c], c, "Faults that the kernel refuses", [
        *[holds("place_word%d" % j, "(List.range' %d 32).all (fun i => !lineK %s 0 %d (List.headD %s 0 ^^^ 1 <<< (64 * i)))" % (j, f, w, disk)) for j in range(0, w, 32)],
        holds("place_high", test(1, 1, w, flip(disk, 1, 63)), "false"), holds("place_first", test(1, 1, w, flip(disk, 1, 64 * w)), "false"),
        holds("place_last", test(last, 1, r or w, flip(disk, last, 0)), "false"),
        holds("place_moved", test(0, 1, w, "(List.tail %s)" % disk), "false"), holds("place_short", test(0, 1, w - 1), "false"),
        holds("place_none", test(end, 1, w), "false")])
if __name__ == "__main__":
    for x in sys.argv[2:]:
        kind, c, file = x.split(":"); {"trw": trw, "place": place}[kind](sys.argv[1], int(c), os.path.getsize(file))
