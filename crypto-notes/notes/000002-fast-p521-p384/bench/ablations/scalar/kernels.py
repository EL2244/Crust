"""The kernels that are timed.  A window is: repeat 6 (head, skipped in the first turn; body), then add."""
from formulas import *

KERNELS = {}
def kernel(name, state, check, rows, rounds, wide="", repeat=6, consts=None, **parts):
    """A part may be a list of texts that compute the same: the one with the fewest operations is taken.  wide: unreduced values that pass between parts."""
    KERNELS[name] = dict(state=state.split(), check=check.split(), rows=rows.split(), rounds=rounds, wide=wide.split(), repeat=repeat, parts=parts, consts=consts or (lambda F: {}))

for n, body in (("product", "a ? a*b; c ? c*d"), ("product-chain", "a ? a*b"), ("square", "a ? a**2; c ? c**2"), ("square-chain", "a ? a**2"), ("two-products", "a ? a*b + c*d; c ? c*b + e*d")):
    kernel(n, "a c b d e f", "a c", "", 40, body=body)

# ---- P-384.  U = 2Y, g = -U^2, S = X g; every doubling gives minus the double, so that sums of products only add.
CORE = "S ? X*g; Z ? Z*U; X ? L**2 + 2*S; S ? X + S; U ? 2*L*S + g**2"
TANGENT = "L ? S**2 + L*U; g ? -U**2"
CHORD = "zz ? Z**2; h ? x*zz - X; zzz ? Z*zz; r ? u*zzz - U; R = half(r); hh ? h**2; S ? -X*hh; J ? h*hh; X ? R**2 + 2*S; X ? X - J; w ? X + S; Z ? Z*h; U ? r*w + U*J"
CHORD_J = "zz ? Z**2; h ? x*zz - X; zzz ? Z*zz; r ? U - u*zzz; R = half(r); hh ? h**2; S ? -X*hh; J ? -h*hh; X ? R**2 + 2*S + J; w ? X + S; Z ? Z*h; U ? r*w + U*J"
CHORD_11 = """zz ? Z**2; h ? x*zz - X; zzz ? Z*zz; r ? u*zzz - U; R = half(r); hh ? h**2; S ? X*hh; J ? -h*hh; X ? R**2 - 2*S + J; w ? S - X; Z ? Z*h
m : w*(J + R); U ? 2*m + J*(U - w - w)"""
TEXTBOOK = "d ? Z**2; L ? 3*(X - d)*(X + d); g ? -U**2; " + CORE
SQUARE_Z = "d ? Z**2; L ? 3*(X - d)*(X + d); g ? -U**2; Z ? (U + Z)**2 + g - d; Z = half(Z); " + CORE.replace("Z ? Z*U; ", "")
MODIFIED = "L ? 3*X**2 + w; g ? -U**2; " + CORE.replace("U ? 2*L*S + g**2", "k ? g**2; U ? 2*L*S + k")
SCALED = "L ? 3*(X - V)*(X + V); g ? -U**2; V ? -V*g; " + CORE
SEVEN = ["g ? U**2; v ? X*g; Z ? Z*U; X ? L**2 - 2*v; D ? X - v; E : D**2; t ? D - L; U ? E + (g + t)*(g - t) + X + 2*v",
         "g ? -U**2; v ? X*g; Z ? Z*U; A : L**2; X ? A + 2*v; D ? X + v; E : D**2; t ? D - L; U ? A + E + (g + t)*(g - t)",
         "g ? U**2; v ? X*g; Z ? Z*U; A : L**2; X ? A - 2*v; D ? X - v; E : D**2; t ? D - L; U ? A + E + (g + t)*(g - t)"]
SECOND = "S ? X*g; Z ? Z*U; X ? L**2 + 2*S; S ? X + S; m : L*S; U ? 2*m + g**2"
step = lambda y, h, k: f"s ? U**2; t ? U + n; {y} ? 2*(t + 2*{k})*(2*{k} - t) + 2*m + 2*s; {h} ? {y}**2; n ? ({y} + n)**2 - 2*s - m - {h}; t ? m + U; m ? n**2; U ? 2*m - 8*{h}*t"
kernel("dbl-tangent", "X U Z L g", "X U Z L g", "", 12, body=CORE + "; " + TANGENT)
kernel("dbl-textbook", "X U Z", "X U Z", "", 12, body=TEXTBOOK)
kernel("dbl-textbook-3m5s", "X U Z", "X U Z", "", 12, body=SQUARE_Z)
kernel("dbl-modified", "X U Z w", "X U Z w", "", 12, body=MODIFIED + "; w ? w*k")
kernel("dbl-scaled", "X U Z V", "X U Z V", "", 12, body=SCALED)
kernel("dbl-seven", "X U Z L", "X U Z L", "", 12, body=[t + "; L ? E + L*U" for t in SEVEN])
kernel("dbl-second", "X U Z L g", "X U Z L g", "", 12, body=[SECOND + "; g ? -U**2; L ? -(S + U)*(U - S - L) - m - g", SECOND.replace("m :", "m ?") + "; g ? -U**2; L ? (S + U)*(S - U + L) - m - g",
       SECOND.replace("m :", "m ?") + "; g ? -U**2; L ? -(S + U)*(U - S - L) - m - g"])
kernel("dbl-slope", "n m U k Y Z", "n m U k Y Z", "", 12, body="Z ? 2*Y*Z; " + step("Y", "h", "k") + "; k ~ h")
kernel("dbl-pair", "n m U k Y Z", "n m U k Y Z", "", 6, body=step("y", "h", "k") + "; W ? (Y + y)**2 - k - h; Z ? 2*W*Z; " + step("Y", "k", "h"))
kernel("window-tangent", "X U Z L g S", "X U Z L g", "x u", 2, head=TANGENT, body=CORE, add=CHORD + "; k ? w - J; L ? w*k + R*U; g ? -U**2")
kernel("window-tangent-j", "X U Z L g S", "X U Z L g", "x u", 2, head=TANGENT, body=CORE, add=CHORD_J + "; k ? w + J; L ? w*k + R*U; g ? -U**2")
kernel("window-tangent-11", "X U Z L g S", "X U Z L g", "x u", 2, head=TANGENT, body=CORE, add=CHORD_11 + "; g ? -U**2; L ? -(U - w)*(w + U + R) - m - g")
kernel("window-textbook", "X U Z", "X U Z", "x u", 2, body=TEXTBOOK, add=CHORD_J)
kernel("window-textbook-3m5s", "X U Z", "X U Z", "x u", 2, body=SQUARE_Z, add=CHORD_J)
kernel("window-scaled", "X U Z V", "X U Z V", "x u", 2, body=SCALED, add=CHORD_J + "; V ? V*hh")
kernel("window-modified", "X U Z w a k", "X U Z w", "x u", 2, head="w ? w*k", body=MODIFIED, add=CHORD_J + "; zz ? Z**2; zz ? zz**2; w ? a*zz")
kernel("window-seven", "X U Z L", "X U Z L", "x u", 2, wide="E", head="L ? E + L*U", body=SEVEN, add=CHORD_J + "; k ? w + J; L ? w*k + R*U")
kernel("window-second", "X U Z L g S", "X U Z L g", "x u", 2, wide="m", head="g ? -U**2; L ? -(S + U)*(U - S - L) - m - g", body=SECOND, add=CHORD_J + "; k ? w + J; L ? w*k + R*U; g ? -U**2")
kernel("window-second-11", "X U Z L g S", "X U Z L g", "x u", 2, wide="m", head="g ? -U**2; L ? -(S + U)*(U - S - L) - m - g", body=SECOND, add=CHORD_11 + "; g ? -U**2; L ? -(U - w)*(w + U + R) - m - g")
# controls: the tangent doubling written twice (a loop as long as the pair's), the textbook with the tangent form's addition
kernel("dbl-tangent-twice", "X U Z L g", "X U Z L g", "", 6, body=CORE + "; " + TANGENT + "; " + CORE + "; " + TANGENT)
kernel("window-textbook-c", "X U Z", "X U Z", "x u", 2, body=TEXTBOOK, add=CHORD)
# complete formulas of Renes, Costello and Batina for a = -3; v and w carry a minus sign
RCB_END = "t ? 3*t; m ? yy + t; n ? yy - t; v ? 3*v; w ? z3 - 3*xx; X ? xy*n + yz*v; Y ? n*m + w*v"
RCB_DBL = "xx ? X**2; yy ? Y**2; zz ? Z**2; y2 ? 2*Y; xy ? X*y2; xz ? 2*X*Z; yz ? y2*Z; t ? b*zz - xz; z3 ? 3*zz; v ? z3 + xx - b*xz; " + RCB_END + "; Z ? 2*yz*(yy + yy)"
RCB_SUM = "; t ? b*zz - xz; z3 ? 3*zz; v ? z3 + xx - b*xz; " + RCB_END + "; w ? -w; Z ? yz*m + xy*w"
RCB_MADD = "xx ? X*x; yy ? Y*y; xy ? (X + Y)*(x + y) - xx - yy; yz ? y*Z + Y; xz ? x*Z + X" + RCB_SUM.replace("zz", "Z")
RCB_ADD = "xx ? X*x; yy ? Y*y; zz ? Z*z; xy ? (X + Y)*(x + y) - xx - yy; yz ? (Y + Z)*(y + z) - yy - zz; xz ? (X + Z)*(x + z) - xx - zz" + RCB_SUM
kernel("dbl-complete", "X Y Z b", "X Y Z", "", 8, body=RCB_DBL)
for w in (4, 5, 6):
    kernel(f"window{w}-complete-mixed", "X Y Z b", "X Y Z", "x y", 2, repeat=w, body=RCB_DBL, add=RCB_MADD)
    kernel(f"window{w}-complete", "X Y Z b", "X Y Z", "x y z", 2, repeat=w, body=RCB_DBL, add=RCB_ADD)
# sequential additions of affine points
kernel("run-jacobian", "X U Z", "X U Z", "x u", 8, body=CHORD_J)
kernel("run-xyzz", "X Y A B", "X Y A B", "x y", 8, body="h ? x*A - X; r ? Y - y*B; hh ? h**2; J ? -h*hh; S ? -X*hh; X ? r**2 + 2*S + J; w ? X + S; Y ? r*w + Y*J; A ? A*hh; B ? B*J")
kernel("run-nine", "X H A B l", "X H A B l", "x y", 8, body="u ? x*A; r ? (y + l)*B - H; h ? u - X; hh ? h**2; J ? h*hh; V ? -u*hh; X ? r**2 + 2*V + J; H ? -r*(V + X); A ? A*hh; B ? B*J; l ~ y")
kernel("run-nine-open", "X r q A B l", "X r q A B l", "x y", 8, body="r ? (y + l)*B + r*q; h ? x*A - X; hh ? h**2; J ? -h*hh; V ? -X*hh; X ? r**2 + 2*V + J; q ? X + V + J; A ? A*hh; B ? -B*J; l ~ y")
kernel("run-complete", "X Y Z b", "X Y Z", "x y", 6, body=RCB_MADD)


def build(K, F, name, shape, choice):
    """shape: inl (all in line), mix (the addition calls), call (every multiplication is a call); mixt, callt: the routines share their reductions;
    a string of digits: one for each line with multiplications (formulas.py, call); capN: the digits that run the fewest operations in about N decoded ones;
    part: as callt, but a line whose shape occurs once stands in line up to its reduction."""
    parts = K["chosen"]; assigned = lambda t: {d for d, _, _ in lines_of(t)}
    state = {n: F.T for n in K["state"]} | {n: F.L + 1 for n in K["wide"]}; before = None
    for _ in range(6):                                  # bounds at the loop's head: grow them until they hold
        B = Builder(F, name, K["state"], F.scratch, K["wide"]); B.consts = K["consts"](F); B.before = before or {}; ch = iter(choice); digits = iter(shape); blocks = {}; now = dict(state); grown = dict(state)
        rows = {n: (B.W * i, F.T) for i, n in enumerate(K["rows"])}; size = 8 if K["rows"] == ["bit"] else B.W * len(rows)
        for part, text in parts.items():
            weight = {"head": K.get("repeat", 6) - 1, "body": K.get("repeat", 6) if "add" in parts else 1}.get(part, 1)
            called = (lambda i, d: int(next(digits))) if shape.isdigit() else lambda i, d: {"inl": 0, "call": 1, "callt": 2, "part": 3}.get(shape, (part not in ("head", "body")) * (1 + (shape == "mixt")))
            mine = [next(ch) for _, how, _ in lines_of(text) if how == "?"]
            blocks[part], after = B.block(part, text, state, weight, called, [n for n in state if n in assigned(text)], rows if part not in ("head", "body") or "add" not in parts else None, mine)
            for n, t in after.items(): grown[n] = getattr(F, "join", max)(grown[n], t)
        if grown == state and (before == B.seen or shape != "part"): break
        state, before = grown, B.seen
    else: assert 0, "bounds grow"
    step = [("advance", size)] if rows else []
    rest = [blocks[p] for p in parts if p not in ("head", "body")]
    if "add" in parts: main = [("rounds", [("repeat", K.get("repeat", 6), B.inner, [blocks["head"]] if "head" in blocks else [], [blocks["body"]])] + rest + step)]
    else: main = [("rounds", [blocks["body"]] + step)]
    p = B.program(main, F.W * len(K["check"])); p.state, p.rows, p.parts = state, rows, parts
    body = [blocks[n] for n in ("head", "body") if n in blocks]
    p.regions = [(K.get("repeat", 6) - 0.5, 1, body[-1:] + body), (1, 0, rest)] if "add" in parts else [(1, 2, body * 3)]
    every = list(blocks.values()) + list({id(l): l for r in B.routines.values() for l in r}.values())
    for b in every: b.prune()
    size = lambda b: b.count() + sum(2 + len(n.s) for n in b.nodes if n.op == "call")
    p.cost = sum(b.weight * size(b) for b in every); decoded = lambda b: 1.1 * size(b) + sum(n.op == "mul" for n in b.nodes); p.size = sum(decoded(b) for b in every if b.weight)
    p.pieces = {k: decoded(v[0][0]) for k, v in B.leaves.items()} | {k: decoded(v[0]) for k, v in B.tails.items()}
    return p


def model_run(K, F, env, rows, rounds):
    parts = K["chosen"]; env.update({n: v * F.unit % F.p for n, v in K["consts"](F).items()})
    for r in range(rounds):
        if "add" in parts:
            for i in range(K.get("repeat", 6)):
                if i and "head" in parts: model(F, parts["head"], env)
                model(F, parts["body"], env)
        env.update(rows[r])
        for p in parts:
            if p not in ("head", "body") or "add" not in parts: model(F, parts[p], env)
