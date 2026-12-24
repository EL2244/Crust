#!/usr/bin/env python3
# python3 vote_bound.py [--plant]
# Sizes used by proofs/lower-bounds/checked-votes.md. Control: the indexed hash VRF of ePrint 2022/993 (Tables 1 and 2)
# has a 608-byte proof at N = 2^18 leaves with 32-byte digests (18 path digests + 1 chain value).
# The control checks the path formula only; the published constants below are copied from their sources.
import sys, math
plant = "--plant" in sys.argv
def path_bytes(views, digest):
    return math.ceil(math.log2(views)) * digest
digest_ctrl = 33 if plant else 32
ctrl = path_bytes(2**18, digest_ctrl) + digest_ctrl
print(f"control: indexed VRF proof at 2^18 leaves = {ctrl} B (published 608 B)")
assert ctrl == 608, "control failed"
for v in (20, 26):
    print(f"path at 2^{v} views: {path_bytes(2**v, 64)} B with 64-byte digests, {path_bytes(2**v, 32)} B with 32-byte digests")
# LaV: the current version of ePrint 2022/141 prints 10.27 KB in units of 1,024 bytes (Table 1), 10,516 B.
lav_own = round(10.27 * 1024)
rows = [("BLS partial signature (classical)", 48),
        ("indexed hash VRF, 2^18 leaves", 608), ("X-VRF, bounded", 2600), ("LB-VRF, few-time (4.94 KB of 1,024 bytes)", round(4.94 * 1024)), ("LaV", lav_own), ("SL-VRF", 40000)]
for name, b in rows: print(f"{name}: {b} B")
print(f"a 1 kB vote against LaV: {lav_own/1000:.1f} times shorter; against LB-VRF: {round(4.94 * 1024)/1000:.1f}; against SL-VRF: {40000/1000:.0f}")
# With a chain under each leaf that serves t indices, as in the indexed VRF (section 3.1), fewer digests serve the same number of indices.
for v, t in ((20, 64),):
    leaves = 2**v // t
    print(f"2^{v} indices as {leaves} leaves with chains of {t} indices: {path_bytes(leaves, 64) + 64} B with 64-byte digests, up to {t} hash calls to verify")
