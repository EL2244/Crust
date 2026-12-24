#!/usr/bin/env python3
"""Recomputes the figures of tab:related that the paper derives from published ones, and two estimates of sec:eval."""
from common import POTLUCK, SETS, blocks, check_row


def two_digits(x):
    return f"{float(f'{x:.2g}'):g}"


def mithril():
    """Table 3 of Mithril (Celi et al.): 15.8 kB for a 2-of-3 attempt of 1 + 2 rounds that succeeds with probability 1/2."""
    attempts = 2
    return ["ML-DSA-44", "$t-1$", "1.3", "2.4", str(2 * attempts), two_digits(15.8 * attempts), str(attempts), "2 hashes"]


def quorus(parallel):
    """Online rounds, online kB and offline MB per signature, with this many attempts at a time.

    Tables 2 to 4 of Quorus: 4.25 attempts on average, each with 16 rounds, 0.15 MB online and 6 MB offline.
    """
    batches = 1 / (1 - (1 - 1 / 4.25) ** parallel)
    return 16 * batches, 150 * parallel * batches, 6 * parallel * batches


def kelsey(n=24, height=15, w=4, signers=2):
    """Bytes of an LMS key and signature (RFC 8554, with w-bit digits), and of what a signer sends.

    A signer sends its shares of the randomiser, of one check value per signer, of the chains and of the path.
    """
    digits = 8 * n // w
    chains = digits + -(-(digits * (2**w - 1)).bit_length() // w)
    return 24 + n, 12 + n * (1 + chains + height), n * (1 + signers + chains + height)


def sboxes_under_one_key(s, *streams):
    """S-boxes to expand one key into streams of these many bits, as in tf-circuit/src/aes.rs.

    Blocks differ in one byte of the counter and streams in four bytes of the tweak, so most S-boxes
    of the first two rounds are shared. A short last block needs only part of the last two rounds.
    """
    rounds, schedule = {128: (10, 40), 192: (12, 32), 256: (14, 52)}[s.lam]
    count = schedule + 11 + max(map(blocks, streams))
    for bits in streams:
        last = bits // 8 - 16 * (blocks(bits) - 1)
        count += 4 + 12 + 4 * blocks(bits) + 16 * (rounds - 3) * blocks(bits) - (16 - 4 * min(last, 4)) + bits // 8
    return count


def sboxes(s):
    """S-boxes in the tree and the leaves of one presignature."""
    if s.even_mansour:
        leaf = sboxes_under_one_key(s, 2 * s.lam, s.stream_bits)
    else:
        leaf = sboxes_under_one_key(s, 4 * s.lam) + sboxes_under_one_key(s, s.stream_bits)
    return (s.leaves - 1) * sboxes_under_one_key(s, 2 * s.lam) + s.leaves * leaf


def sboxes_high():
    """How many times as many S-boxes EM-256f has as EM-128f."""
    count = {s.name: sboxes(s) for s in SETS}
    return count["EM-256f"] / count["EM-128f"]


def main():
    print("tab:related")
    check_row("sec-related.tex", r"Mithril~\cite{ep:2026/013}$^a$", "Mithril", mithril())
    rounds, online, offline = map(two_digits, quorus(4))
    check_row("sec-related.tex", r"Quorus~\cite{ep:2025/1163}$^{a,b}$", "Quorus",
              ["ML-DSA-44", "minority", "1.3", "2.4", rounds, online, r"$\ge86$", rf"{offline}\,MB"])
    print("  Quorus, one attempt at a time: {:.1f} rounds, {:.1f} kB, {:.1f} MB".format(*quorus(1)))
    key, signature, sent = kelsey()
    check_row("sec-related.tex", r"Kelsey et al.~\cite{ep:2022/241}$^e$", "Kelsey et al.",
              ["LMS (stateful)", "$t-1$", f"{key / 1e3:.2f}", f"{signature / 1e3:.1f}", "2", f"{sent / 1e3:.1f}", "--", "dealer"])
    print(f"  LMS with w = 4: key {key} B, signature {signature} B, sent {sent} B")
    # The numbers of chains in Table 1 of RFC 8554.
    assert [(kelsey(32, 0, w)[1] - 12) // 32 - 1 for w in (1, 2, 4, 8)] == [265, 133, 67, 34]
    count = {s.name: sboxes(s) for s in SETS}
    print("S-boxes per presignature: " + ", ".join(f"{name} {c:,}" for name, c in count.items()))
    ratio = sboxes_high()
    print(f"EM-256f has {ratio:.1f} times as many S-boxes as EM-128f.")
    assert rf"\numSboxesHigh}}{{{ratio:.0f}}}" in (POTLUCK / "tex" / "numbers.tex").read_text(encoding="utf-8")
    # 32 AND gates per S-box (Boyar and Peralta) and two 16-byte ciphertexts per gate (half gates).
    print(f"Garbled with half gates, the S-boxes of EM-128f take {count['EM-128f'] * 32 * 32 / 1e9:.1f} GB.")
    print("The rows match the paper.")


if __name__ == "__main__":
    main()
