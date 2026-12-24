"""Mutants of a Lean file: (line, kind, start, end, new text).  Comments, theorems and imports are left alone."""
import re
TOK = re.compile(r'''(?P<c>--[^\n]*|/-.*?-/)|(?P<s>"(?:\\.|[^"\\])*")|(?P<h>'(?:\\.|[^'\\\n])'(?![\w']))|(?P<n>0x[0-9a-fA-F]+|\d+)|(?P<i>\.?[A-Za-z_α-ωℕ][\w'?!α-ω₀-₉]*(?:\.[A-Za-z_][\w'?!]*)*)|(?P<w>\s+)|(?P<o>>>>|<<<|&&&|\|\|\||\^\^\^|<\|>|:=|=>|==|!=|&&|\|\||\+\+|::|<\||\|>\.?|\.\.|#\[|.)''', re.S)
OPS = {".add": ".sub", ".sub": ".add", ".mul": ".add", ".div": ".mod", ".mod": ".div", ".and": ".or", ".or": ".and .xor", ".xor": ".or", ".shl": ".shr", ".shr": ".shl", ".lt": ".le", ".le": ".lt",
    ".gt": ".ge", ".ge": ".gt", ".eq": ".ne", ".ne": ".eq", ".brk": ".cont", ".cont": ".brk", ".ctz": ".clz", ".stop": ".unset (k~0)", "Code.stop": "Code.unset", "Op.add": "Op.sub",
    "+": "-", "-": "+", "*": "+", "/": "*", "%": "/", "<": "≤", "≤": "<", ">": "≥", "≥": ">", "==": "!=", "!=": "==", "&&": "||", "||": "&&", "∧": "∨", "∨": "∧", "&&&": "|||", "|||": "&&& ^^^", "^^^": "|||",
    ">>>": "<<<", "<<<": ">>>", "true": "false", "false": "true", "min": "max", "max": "min", "u": "sg", "sg": "u", "W": "B", "B": "W", "stuck": "(pure~.unset)", "must": "(fun~_~=>~Code.unset)", "must'": "(fun~_~=>~Code.unset)",
    "!": "", "¬": "", "sure": "(fun~_~=>~Code.unset)", "sure'": "(fun~_~=>~Code.unset)", "both": "(fun~a~_~=>~a) (fun~_~b~=>~b)", "andThen": "(fun~a~_~=>~a) (fun~_~b~=>~b)", "provided": "(fun~_~_~=>~Code.unset)",
    "within": "(fun~_~_~=>~Code.unset)", "second": "id", "aliases": "true false", "M.aliases": "true false", "M.strict": "true false", "M.loud": "true false", "low": "id", "up": "(fun~n~_~=>~n)", "broken": "Code.unset", "undefined": "Code.unset", "need": "(fun~(_~:~Mem~→~Bool)~=>~(pure~()~:~M~Unit))", "see": "(fun~(_~:~List~Event)~=>~(pure~()~:~M~Unit))"}
METHODS = [("all", "any"), ("any", "all"), ("take", "drop"), ("drop", "take"), ("takeWhile", "dropWhile"), ("tdiv", "fdiv"), ("tmod", "fmod"), ("head?", "getLast?"), ("getLast?", "head?"), ("headD", "getLastD"), ("getLastD", "headD"),
    ("lo", "hi"), ("hi", "lo"), ("off", "lo"), ("size", "align"), ("align", "size"), ("val", "pat"), ("isSome", "isNone"), ("isInt", "isNat"), ("startsWith", "endsWith"), ("foldr", "foldl"), ("slots", "size"), ("bits", "size")]
DROP = {"reverse", "tail", "eraseDups", "outlive"}
OPEN, CLOSE = {"(": ")", "[": "]", "{": "}", "⟨": "⟩", "#[": "]"}, set(")]}⟩")
SWAP = {"b64": 1, ".bin": 2, "Code.bin": 2, ".ite": 1, "Code.ite": 1, ".copy": 1, ".seq": 0, "at'": 0, ".store": 1, ".narrow": 0, ".cast": 0, ".loop": 0, "arith": 2, "compare": 2, ".fill": 1, "up": 0}

def tokens(text):
    return [(m.lastgroup, m.group(), m.start(), m.end()) for m in TOK.finditer(text)]

def inside(text, at):
    """In a string of C or IR: numbers, operators, statements, and the operands of commas."""
    for m in re.finditer(r"(?<![\w.\\{])\d+(?![\w}])", text): yield "c-number", at + m.start(), at + m.end(), str(int(m[0]) + 1)
    for m in re.finditer(r"\{[^{}\\]*\}", text):
        if text[m.start() - 1] != "\\":
            for k in re.finditer(r"(?<![\w.])\d+\b", m[0]): yield "number", at + m.start() + k.start(), at + m.start() + k.end(), str(int(k[0]) + 1)
    for m in re.finditer(r" (\+|-|<|>|==|&&|\|\||<<|>>|\||\*|/|%) ", text): yield "c-operator", at + m.start(1), at + m.end(1), {"+": "-", "-": "+", "<": "<=", ">": ">=", "==": "!=", "&&": "||", "||": "&&", "<<": ">>", ">>": "<<", "|": "&", "*": "+", "/": "*", "%": "/"}[m[1]]
    for m in re.finditer(r"\b(copy|unpack|__builtin_mem\w+|show|fastp_show\w*|alike)\((?:[^()]|\((?:[^()]|\([^()]*\))*\))*\)|\b\w+\[[^\]]*\] [|&+]?= [^,;]*", text): yield "c-dropped", at + m.start(), at + m.end(), "(void)0"

def mutants(text, c_strings=False):
    t = tokens(text)
    live, skip, depth = [], False, 0
    for x in t:      # what is mutated: definitions
        if x[0] == "i" and (x[2] == 0 or text[x[2] - 1] == "\n"):
            skip = x[1] in ("theorem", "lemma", "import", "namespace", "open", "end", "section", "variable", "inductive", "structure", "set_option", "mutual", "instance", "macro", "termination_by", "partial_fixpoint", "example")
        if x[0] == "o" and x[1] in "@#" and text[x[2] - 1] == "\n": skip = True
        if not skip and x[0] not in "cw": live.append(x)
    out, match, stack = [], {}, []
    for i, x in enumerate(live):
        if x[0] == "o" and x[1] in OPEN: stack.append(i)
        elif x[0] == "o" and x[1] in CLOSE and stack: match[stack.pop()] = i
    def atom(i):      # the last token of the argument that begins at i
        if i >= len(live): return None
        j = match.get(i, i) if live[i][1] in OPEN else i if live[i][0] in "insh" else None
        while j is not None and j + 2 < len(live) and live[j + 1][2] == live[j][3] and (live[j + 1][0] == "i" and live[j + 1][1][0] == "." or live[j + 1][1] == "." and live[j + 2][0] == "n"): j += 1 + (live[j + 1][1] == ".")
        return j if j is None or live[i][1] not in ("then", "else", "fun", "with", "do", "if") else None
    header = False
    for i, (kind, s, a, b) in enumerate(live):
        prev, nxt = live[i - 1][1] if i else "", live[i + 1][1] if i + 1 < len(live) else ""
        if s in ("def", "abbrev"): header = True
        if header and (s == ":=" and not any(p < i < q for p, q in match.items()) or s == "|"): header = False
        if header: continue
        line = text[text.rfind("\n", 0, a) + 1:text.find("\n", a)]
        if s in OPS and prev not in ("def", "fun", "let") and not (prev == "|" and s[0] == ".") and not (s == "must" and "M " in text[:0] + ("M " if "def eval" in text else "")) and not (s in ("u", "W", "B", "up", "low") and nxt in (":=", ":", "=>")) and not (s in ("both", "provided", "aliases") and (prev == "let" or nxt in (":=", ":"))):
            for n in OPS[s].split(" "): out.append(("operator" if kind == "o" else "word", a, b, n.replace("~", " ")))
        if kind == "i":
            last = s.rsplit(".", 1)[-1]
            if "." in s:
                for p, q in METHODS:
                    if last == p: out.append(("method", b - len(p), b, q))
                if last in DROP and s[0] != "." and last != "outlive": out.append(("method", b - len(last) - 1, b, ""))
            if s == "if":
                d, j = 0, i + 1
                while j < len(live) and not (live[j][1] == "then" and d == 0): d += (live[j][1] == "if") - (live[j][1] == "then"); j += 1
                if j < len(live) and nxt != "let":
                    for n in ("true", "false"): out.append(("condition", live[i + 1][2], live[j - 1][3], n))
            if s in SWAP:
                j = i + 1
                for _ in range(SWAP[s]): j = (atom(j) or len(live)) + 1
                p = atom(j); q = atom(p + 1) if p is not None else None
                if q is not None and "=>" not in text[b:text.find("\n", b)].split("|")[0][:0]:
                    u, v = text[live[j][2]:live[p][3]], text[live[p + 1][2]:live[q][3]]
                    if u != v and not (s in ("b64", ".bin", "Code.bin") and nxt in (".add", ".mul", ".and", ".or", ".xor", ".eq", ".ne")): out.append(("swap", live[j][2], live[q][3], v + " " + u))
        if kind == "n" and prev != ".":
            v = int(s, 0)
            out.append(("number", a, b, str(v + 1)))
            if v and prev not in ("v", ".set", ".get", "a", "nth"): out.append(("number", a, b, str(v - 1)))
        if kind == "n" and prev == "." and s in "12": out.append(("field", a, b, "21"[int(s) - 1]))
        if kind == "h": out.append(("char", a, b, "'~'"))
        if kind == "s":
            if c_strings and len(s) > 24: out += list(inside(s, a))
            elif len(s) > 2 and not (prev in ("[", ",") and nxt in ("]", ",") and not line.lstrip().startswith("|")): out.append(("string", a, b, s[:-1] + '~"'))
        if s == "[" and i in match:      # entries of lists
            cuts, j = [i], i + 1
            while j < match[i]:
                if live[j][1] == ",": cuts.append(j)
                j = match.get(j, j) + 1
            cuts.append(match[i])
            if len(cuts) > 2:
                for p, q in zip(cuts, cuts[1:]):
                    out.append(("entry", live[p][2], live[q - 1][3], "") if p != i else ("entry", live[p + 1][2], live[q][3], ""))
        if s == "|" and kind == "o":      # arms of a match
            j = i + 1
            while j < len(live) and live[j][1] not in ("|", ")", "def") and (live[j][2] < text.find("\n", a) or len(text[text.rfind("\n", 0, live[j][2]) + 1:live[j][2]]) > len(line) - len(line.lstrip()) or not text[text.rfind("\n", 0, live[j][2]) + 1:live[j][2]].isspace()): j = match.get(j, j) + 1
            if any(x[1] == "=>" for x in live[i:j]): out.append(("arm", a, live[j - 1][3], ""))
        if s in ("&&", "∧", "||", "∨", "++"):      # an operand dropped
            j = i + 1
            while j < len(live) and live[j][1] not in ("&&", "∧", "||", "∨", "++", "then", ")", "]", ",", "do", "|", "else", "⟩", "def", "let") and "\n" not in text[live[j - 1][3]:live[j][2]]: j = match.get(j, j) + 1
            if j > i + 1: out.append(("operand", a, live[j - 1][3], ""))
    seen = set()
    for m in out:
        if m[1:] not in seen and text[m[1]:m[2]] != m[3]:
            seen.add(m[1:]); yield (text.count("\n", 0, m[1]) + 1,) + m

def keys(text, l):
    """Names that outlast changes elsewhere: the definition (or helper of the runtime), the change with the words before it, and a count."""
    import collections, hashlib
    seen, out = collections.Counter(), []
    for line, kind, a, b, new in l:
        name = (re.findall(r'(?m)^(?:noncomputable )?def (\S+)|^ +\[?\("([.\w\']+)", ⟨', text[:a]) or [("none", "")])[-1]
        k = (name[0] or name[1]) + ":" + hashlib.sha1(" ".join((text[max(text.rfind("\n", 0, a), a - 24):b] + "|" + new).split()).encode()).hexdigest()[:5]
        seen[k] += 1; out.append(k + "'" * (seen[k] - 1))
    return out

if __name__ == "__main__":
    import collections, sys
    l = list(mutants(open(sys.argv[1]).read(), len(sys.argv) > 2))
    print(len(l), collections.Counter(m[1] for m in l))
