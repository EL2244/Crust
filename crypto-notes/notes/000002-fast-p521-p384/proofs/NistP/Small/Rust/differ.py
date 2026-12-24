"""The difference between two lowered texts, for the injected faults: "~a b" replaces the lines from a up to b by those that follow.  Not trusted.
Groups of attributes and the metadata that Check/Llvm reads keep the numbers of the first text; the numbers of other metadata do not count."""
import difflib, re
def differ(old, new):
    told = lambda t: dict(re.findall(r"(?m)^(?:attributes )?([#!]\d+) = (.*)$", t))
    a, b = told(old), told(new)
    back, more = {(k[0], v): k for k, v in a.items()}, []
    def place(k):
        if (k[0], b[k]) not in back:
            n = k[0] + str(10 ** 6 + len(more)); back[k[0], b[k]] = n; more.append("attributes " * (k[0] == "#") + f"{n} = {b[k]}")
        return back[k[0], b[k]]
    read, named = r"(!(?:range|align|nonnull|noundef) )(!\d+)|()(?<= )(#\d+)\b", r"(attributes )?[#!]\d+ = |!llvm"
    lines = lambda t: [l for l in t.split("\n") if not re.match(named, l)]
    x, at = lines(old), [i for i, l in enumerate(old.split("\n")) if not re.match(named, l)]
    y = [l if l.startswith("@") else re.sub(read, lambda m: (m[1] or "") + place(m[2] or m[4]), l) for l in lines(new)]
    bare = lambda l: l if l.startswith("@") else re.sub(r"(!(?:alias\.scope|noalias|prof|srcloc|llvm\.loop)|metadata) !\d+", r"\1 !0", l)
    at.append(at[-1] + 1)
    out = "".join(f"~{at[i]} {at[j - 1] + 1 if j > i else at[i]}\n" + "".join(bare(l) + "\n" for l in y[k:m])
        for o, i, j, k, m in difflib.SequenceMatcher(None, [bare(l) for l in x], [bare(l) for l in y], autojunk=False).get_opcodes() if o != "equal")
    return out + (f"~{at[-2]} {at[-2]}\n" + "".join(l + "\n" for l in more) if more else "")
