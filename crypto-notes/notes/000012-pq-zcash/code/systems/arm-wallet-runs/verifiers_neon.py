#!/usr/bin/env python3
"""verifiers_neon.py: run in a copy of short-proofs/recursive-backend-block-proof, beside copies of the shared folders. Takes out the x86
assembly, and keeps as lookup tables the bit matrices that the shortened proof's verifier uses many times."""
import re
def edit(path, *pairs):
    s = open(path).read()
    for a, b in pairs:
        s, n = re.subn(a, lambda m: b, s); assert n, (path, a)
    open(path, "w").write(s)
S = "../../shared/"
for f in ("terminal-layers/keccak_wide.h", "terminal-common/blake2b_wide.h"): edit(S + f, (r'(?ms)^asm\(.*?"\s*\);', ""))
edit(S + "proof-node/common/plain_layers.h", (r'asm\("vgf2p8affineqb.*', "r = _mm512_gf2p8affine_epi64_epi8(x, *m, 0);"))
edit(S + "terminal-layers/pin.h", (r"_mm512_gf2p8affine_epi64_epi8\(x,_mm512_set1_epi64\(m\),0\)", "neon_affine_all(x, m)"))
edit("terminal/weights.h",
     (r"void tmv\(const Z \*t,", "void tmv(const neon_eight *t,"), (r"AF\(I > 1 \? x\[0\] \^ x\[1\] : x\[0\], t\[0\]\)", "neon_lookup_eight(I > 1 ? x[0] ^ x[1] : x[0], t)"),
     (r"AF\(x\[0\], t\[2\]\)", "neon_lookup_eight(x[0], t + 2)"), (r"AF\(x\[1\], t\[1\]\)", "neon_lookup_eight(x[1], t + 1)"),
     (r"Z t\[tsz\(16\) \+ 16\], c\[64\];", "Z t[tsz(16) + 16], c[64];\n    neon_eight e[tsz(16)];"),
     (r"tmv<16, min\(16, n \+ 1\), n, 0>\(t, x, y\)", "tmv<16, min(16, n + 1), n, 0>(((const Gr *)t)->e, x, y)"),
     (r"grp\(c.d, w.id\[h\] = c.g, w.g\[h\]\);", "{ grp(c.d, w.id[h] = c.g, w.g[h]); for (int k = 0; k < tsz(16); k++) neon_eight_tables(w.g[h].e + k, w.g[h].t[k]); }"),
     (r"UV<u64> PM, RM, acc;", "UV<u64> PM, RM, acc;\n  vector<uint8x16x2_t> PT;"), (r"    RM.assign\(", "    for (u64 m : PM) PT.push_back(neon_tables(m));\n    RM.assign("),
     (r"const u64 \*M\[3\];", "const uint8x16x2_t *M[3];"), (r"M\[u\] = &PM\[", "M[u] = &PT["), (r"const Z \*c, const u64 \*m, const Z \*t", "const Z *c, const uint8x16x2_t *m, const Z *t"),
     (r"const u64 \*p = m \+ 16 \* j;", "const uint8x16x2_t *p = m + 16 * j;"),
     (r"  static AI Z ga\(", "  static AI Z ga(Z x, const uint8x16x2_t &t) { return neon_lookup(x, t); }\n  static AI Z ga("),
     (r"_mm512_gf2p8affine_epi64_epi8\(x, _mm512_set1_epi64\(m\), 0\)", "neon_affine_all(x, m)"))
edit("terminal/terminal.cpp", (r'getenv\("TABLE"\)', 'getenv("ANCHORS")'))
edit(S + "masked-seal/encode.c", (r"AI V afb\(V x, const u64 \*m\) \{.*return r; \}", "AI V afb(V x, const u64 *m) { return neon_affine_all(x, *m); }"))
edit(S + "masked-seal/kernels.h", (r"#define AFM\(x, m\) .*", "#define AFM(x, m) neon_affine_all(x, m)"))
