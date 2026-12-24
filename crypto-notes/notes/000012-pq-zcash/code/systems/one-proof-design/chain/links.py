"""Block sizes and links in Appendix F, and what a joining node reads in Appendix G."""
BLOCK, TEN_YEARS = 75, 10 * 365.25 * 86400
CELL = (2300, 3200)               # bytes on chain, by KEM (Appendix D)
CAP = 8.25e6                      # cells in a full block at 50,000 payments per second
STRIPPED = 7 * 32 + 46            # two nullifiers, two commitments, link, nonce, envelope digest; a transaction's own fields
HEADER = 1487 + 4 * 32            # Zcash's header, and four more digests

full = CAP * CELL[1]
print(f"a full block: {full / 1e9:.0f} GB; the cap is {CAP / (50_000 * BLOCK):.1f} times the load")
for rate in (100, 5000):
    print(f"x = 3 s at {rate} payments per second, a third for applying: {full * rate / 50_000 / 2 / 1e6:.0f} MB per second")
for n in (10, 30):
    print(f"{n} full blocks per block time: {8 * 26e9 / (BLOCK / n * 2 / 3) / 1e9:.0f} Gbit per second")
print(f"stripped transactions at 50,000 per second: {50_000 * STRIPPED / 1e6:.1f} MB per second")
print(f"headers after ten years: {TEN_YEARS / BLOCK * HEADER / 1e9:.1f} GB")
for rate, depths in ((1, (128,)), (100, (128,)), (50_000, (512, 1152))):
    # from a state proof: the window of nullifiers, and the stripped blocks of the two groups not yet tested
    state = [(d + 256) * BLOCK * rate * 64 + 128 * BLOCK * rate * STRIPPED for d in depths]
    print(f"joining at {rate} per second: replay {TEN_YEARS * rate * STRIPPED / 1e9:,.0f} GB; "
          f"from state proofs {' to '.join(f'{s / 1e9:.3g}' for s in state)} GB")
