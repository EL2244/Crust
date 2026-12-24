"""Sealed attempts with one number on outside helpers: bytes per signature, on the
message model of majority Moulin. Route A opens the check value under a mask and then the locks. Route L has a one-time
MAC key for each token. A prime marks the padded response asked together with the locks.

The chance p counts a void attempt (0.4% of all) as a loss, although no later step runs on one. So the counts that
take 1/p attempts after the batch are 0.4% high, as in majority-costs.py.

Run: python3 sealed-helpers.py
"""
import sys

import _majority_model as m
HELD = 2 * 2944 + 3 * m.E
p, B = m.STANDARD, 32
REL = 0.591 * (1 - 0.0041) / p      # released responses per signature
TOK = m.vp(5)                       # token: five values modulo P (219 bits)
LEFT_OUT = set()                    # parts that a failing control leaves out of the count

def base(f, n, T, attempts, more_p, more_q):
    holders = 2 * f + 1
    kappa, size = m.packing(f, n, holders)
    more = (more_p + HELD - 2816 + 7 * m.E, more_q)
    rounds = m.packed_batch(f, kappa, size, holders, attempts, "rounder", more) if kappa > 1 else m.plain_batch(f, size, attempts, True, more)
    tags = m.TAG * (holders - 1)
    entry = sum(m.key_entry(f, holders)) + m.seal(holders, 2)
    after = m.vp(HELD + 2 * m.E) + 4 * tags + m.vp(5 * m.E) + m.seal(holders, 5) + m.seal(holders, 1, True)
    ready = m.TAG * T * ("ready tags" not in LEFT_OUT)
    return m.total(rounds) - entry + after + ready, kappa

def plan(route, seal, h, T, K):
    """dealt (P, q), products (P, q) from all 2h+1, linear (P, q) and plain bytes from h+1 in turn; signer per attempt, per release; rounds per attempt, per release; received per attempt"""
    R = h + 1
    if route == "four rounds":
        cover = 1280 * ("cover" not in LEFT_OUT)
        return dict(dealt=m.mac_values(K, T), prod=(512 + (1508 + cover) * K, (8 + 8 * T) * K), lin=(132 + 1541 * K, 1536 + (2816 + 8 + 8 * T) * K), plain=0,
                    att=m.four_rounds(T, 1), rel=0, r_att=4, r_rel=0, ahead=0, recv=None)
    two = route[0] == "A"           # A: open delta - phi, then h+1 short locks. L: h+1 one-time MAC keys, one round.
    masked = route.endswith("'")    # the response goes with the locks, under streams of the tokens
    if two:
        dealt, prod, lin = [4 + (4 + 8 * R) * K, 0], [512 + (1508 + 5 * R) * K, 0], [132 + (257 + 8 * R) * K, 2816 * K]
        att, r_att = m.vp(1) + m.vp(4) + R * TOK, 4
    else:
        dealt, prod, lin = [5 * R * K, 0], [505 * 5 * R * K, 0], [128 + (257 + 5 * R) * K, 2816 * K]
        att, r_att = m.vp(1) + R * TOK, 3
    plain = 32 * K                        # the digest of the token for the coordinator
    recv, ahead = m.vp(1) + two * m.vp(4), 0
    if seal == "seeds":                   # (iv) signers send their parts of h+1 seeds, each bound by a 64-byte tag for each signer
        att += 32 * R; plain += 64 * T * K; recv += 2688 + (32 + 64) * R
    elif seal == "full":                  # (i) full shares of W, MAC over F_q^8, a second part of each lock
        dealt[1] += 1536 + (8 + 8 * R) * K; prod[1] += (8 + 8 * R) * K; lin[1] += 1536 + (8 + 8 * R) * K
        att += m.vq(1536) + m.vq(8) + R * m.vq(8); recv += m.vq(1536) + m.vq(8)
        assert not masked                 # the W locks must then open before the response; no row takes this case
    elif seal == "rounded":               # (ii) 14-bit shares, bound by digests sent at loading
        att += 2688; ahead = 32; recv += T * (2688 + 32)
    if masked:
        att += m.vq(1280); rel, r_rel = 0, 0
    else:
        rel, r_rel = m.vq(1280), 1
    return dict(dealt=dealt, prod=prod, lin=lin, plain=plain, att=att, rel=rel, r_att=r_att, r_rel=r_rel, ahead=ahead, recv=recv)

def cost(route, seal, h, n, T, K=B, spread=True):
    d = plan(route, seal, h, T, K)
    part = (h + 1) / (2 * h + 1) if spread else 1
    hand = m.vp(d["prod"][0]) + m.vq(d["prod"][1]) + part * (m.vp(d["lin"][0]) + m.vq(d["lin"][1]) + d["plain"])
    b, kappa = base(h, n, T, K, *d["dealt"])
    online = d["att"] / p + d["rel"] * REL
    names = 64 * (2 * h + 1) * ("names of cross keys" not in LEFT_OUT)
    load = (m.NONCE + names + m.vp(HELD) + d["ahead"] * K) / (K * p)
    store = (m.vp(d["prod"][0]) + m.vq(d["prod"][1]) + m.vp(d["lin"][0]) + m.vq(d["lin"][1]) + (h + 1) * d["plain"]) / K
    return dict(helper=(b + hand) / (K * p), hand=hand / K, online=online, signer=online + load, rounds=d["r_att"] / p + d["r_rel"] * REL,
                kappa=kappa, store=store, recv=None if d["recv"] is None else d["recv"] / p)

def control():
    """Helped Moulin's four rounds: kB and the bytes of a batch of 4, as majority-outside.py prints them."""
    got = [round(cost("four rounds", "", h, n, T, spread=s)["helper"] / 1e3) for s in (False, True) for h, n, T in ((1, 3, 3), (8, 25, 17), (12, 25, 17))]
    sg = [round(cost("four rounds", "", h, n, T)["signer"] / 1e3, 1) for h, n, T in ((1, 3, 3), (8, 25, 17), (12, 25, 17))]
    c = cost("four rounds", "", 1, 3, 3, K=4, spread=False)
    sent = [round((c["signer"] - c["online"]) * 4 * p), round(c["helper"] * 4 * p)]
    return got, sg, sent

WANT = ([765, 411, 1402, 756, 397, 1388], [21.7, 22.3, 22.4], [32772, 1875685])
print("control: helped Moulin's four rounds must give 765 / 411 / 1402 (all send) and 756 / 397 / 1388 (in turn), signer 21.7 / 22.3 / 22.4,")
print("and for a batch of 4 at T = 3, h = 1 the 32772 B of a signer's loading and 1875685 B of a helper")
good = control() == WANT
print("  ", *control(), "PASS" if good else "FAIL")
for part in ("cover", "names of cross keys", "ready tags"):
    LEFT_OUT.add(part)
    seen = control() != WANT
    print(f"failing control ({part} left out) must differ:", *control(), "differs" if seen else "FAIL")
    LEFT_OUT.clear()
    good = good and seen
if not good:
    sys.exit(1)
print()
print("kB per later signature, T = 17, batches of 32, p = 0.58; linear values from h+1 senders in turn")
for route, seal in (("four rounds", ""), ("A", "seeds"), ("L", "seeds"), ("A'", "seeds"), ("L'", "seeds"), ("A", "full"), ("A", "rounded")):
    print(route, seal)
    for h, n in ((1, 3), (1, 4), (2, 5), (3, 7), (4, 13), (8, 25), (12, 25)):
        c = cost(route, seal, h, n, 17)
        r = "" if c["recv"] is None else f", receives {c['recv'] / 1e3:.1f}"
        print(f"   {n};{h} pack {c['kappa']}: signer {c['signer'] / 1e3:.2f} ({c['online'] / 1e3:.2f} after the message{r}), rounds {c['rounds']:.1f},"
              f" helper {c['helper'] / 1e3:.0f}, hand-off per attempt {c['hand'] / 1e3:.1f}, coordinator keeps {c['store'] / 1e3:.1f} per attempt")
print()
print("T and batch size, route A with seeds, 25;8")
for T in (3, 17, 67):
    for K in (32, 128):
        c = cost("A", "seeds", 8, 25, T, K)
        print(f"   T = {T}, batch {K}: signer {c['signer'] / 1e3:.2f} ({c['online'] / 1e3:.2f}), helper {c['helper'] / 1e3:.0f}")
sbox = 276 * 224 + 52
print(f"(iii) AES-256 in counter mode for 4,416 B: {sbox} S-boxes an attempt, beside {m.PRODUCTS} products of the whole attempt; at 4 one-byte products each, {4 * sbox / p / 1e3:.0f} kB a signature opened, before dealing, checks and the move from bits to F_q")
