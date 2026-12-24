from kit import *
# Ice Lake server core: which execution port takes which operation, and a short stream of operations poured into the ports.
B, G, O, K, SUB = P['blue'], P['g3'], P['orange'], P['ink'], P['sub']
CAN = {"scalar": {0: "ac", 1: "am", 5: "ah", 6: "ac"},          # m multiply, h second half of mulx, c add with carry, a add
       "narrow": {0: "ma", 1: "ma", 5: "a"}, "wide": {0: "ma", 1: "", 5: "ma"}}
def pour(can, ops):
    """greedy: the operation with the fewest ports first, each to its least loaded port"""
    q = {p: [] for p in can}
    for o in sorted(ops, key=lambda o: sum(o in c for c in can.values())):
        q[min((p for p in can if o in can[p]), key=lambda p: len(q[p]))].append(o)
    return q
tint = lambda c, w: '{' + c + '|"' + w + '"}'
bands = [("scalar", '"Scalar: "' + tint(B, "6 multiplications") + '", "' + tint("#B87D00", "12 additions with carry"), "mhcc"*6, 6,
          {0: "add with carry", 1: "multiply", 5: "multiply, second micro-op", 6: "add with carry"}),
         ("narrow", '"128, 256 bits: "' + tint(B, "12 multiply-adds") + '", "' + tint(P['g2'], "6 additions"), "mma"*6, 6,
          {0: "multiply, add, shift", 1: "multiply, add, shift", 5: "add, permute"}),
         ("wide", '"512 bits: same operations"', "mma"*6, 9,
          {0: "multiply, add, shift", 1: "no vector operations", 5: "multiply, add, permute"})]
col = dict(m=B, h=P['sky'], c=O, a=G)
s = SVG(540, 600, "Execution ports of an Ice Lake core for scalar, 128- and 256-bit, and 512-bit code.")
s.title("Execution port occupancy on Ice Lake\nby register width", "Cell: one operation. Row: one port. Column: one cycle.")
x0, cw, rh = 82, 24, 27; xt = x0 + 9*cw + 20; y = 108
for key, name, ops, cyc, words in bands:
    q = pour(CAN[key], ops); assert max(map(len, q.values())) == cyc and sum(map(len, q.values())) == len(ops)
    y += 30; s.math(24, y, name, size=16/.86, bold=True); y += 12; top = y
    for p, row in q.items():
        s.text(70, y + 18, f"port {p}" if p == 0 else str(p), size=15.5, color=SUB, anchor="end")
        for i, o in enumerate(row): s.rect(x0 + i*cw, y + 3, cw - 3, rh - 6, fill=col[o])
        if not CAN[key][p]: s.rect(x0 + .6, y + 3.6, cyc*cw - 4.2, rh - 7.2, stroke=P['vermil'], sw=1.3, dash="4 3")
        s.text(xt, y + 18, words[p], size=15.5, color=P['vermil'] if not CAN[key][p] else K); y += rh
    s.bracket(x0, x0 + cyc*cw - 3, y + 3, f"{cyc} cycles", color=K, size=15.5); y += 34
s.h = int(y + 14)
s.save("01-ports")
