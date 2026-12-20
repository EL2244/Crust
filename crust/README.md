# Percolator in Crust

This branch ports the Percolator AnTT model into Crust in slices. The existing
AnTT and ABI fixtures remain the reference and are not removed.

## Implemented: Vault Op 9 accounting with a remaining position

The Crust source computes maturity and lockup guards, capped payout using wide
arithmetic, saturating accrual, share burns and queue clearing. The Python
adapter only decodes/encodes fixture bytes and compares both Crust execution
paths against the recorded bytes. It does not send CPI or modify accounts.

From a separate Crust checkout, pin the compiler to
`2345bcda58620082a3b9cd96cdd43a7cbfd4ac36`. Then, from this branch:

```sh
python3 crust/replay_op9.py --crust-home /path/to/pinned/Crust > receipt.json
```

The receipt records interpreter vs generated Python agreement, 2,051 arithmetic
cases, five out-of-scope refusals and a saturating-accrual case. On the shared
fixture both post-state byte arrays match; 2,500 shares burn, payout is 1,800,
and the expected Core Op 7 instruction payload matches. The replay's compiler
pin is enforced by default, and developer runs against source snapshots are
explicitly marked unpinned.

## Implemented: synthetic zero-remainder accounting

On a full burn, the model credits the receipt lamports to the owner, zeros
the receipt lamports, and encodes the 152-byte receipt with a four-byte
little-endian tombstone (0x44454144) followed by zeroes. Combined balances
are conserved, vault shares are reduced, and lamport overflow is refused.
The replay checks 1,027 synthetic close accounting cases and seven refusals
against separate integer/byte expectations. The original positive fixture
remains unchanged. No upstream executable was run for the new close vectors.

Reference: [Vault settle effects](https://github.com/aeyakovenko/percolator-antt/blob/1c1f9414541822e4005f729cf5f044ca0394d94e/src/Vault/Module.antt#L179-L205)
and the upstream [close effects model](https://github.com/aeyakovenko/svm-antt/blob/main/src/Contract.antt).
Account validation, ordered errors, NAV resolution and CPI are out of scope.

## Implemented: ordered checks after NAV resolution

The Crust model reports the first failed guard and its upstream numeric error
after NAV is supplied. The replay compares interpreter and generated Python
against a literal, big-integer transcription of all seven
[AnTT post-NAV guards](https://github.com/aeyakovenko/percolator-antt/blob/1c1f9414541822e4005f729cf5f044ca0394d94e/src/Vault/Module.antt#L179-L189).
The 18,144 scalar combinations include overlapping failures, with 1,440
accepts and 16,704 rejects. Three guard positions cannot fail after the
earlier guards pass for u64 inputs; the oracle retains them.

This is model agreement, not a run of the upstream AnTT executable. Some
combinations exercise the post-NAV helper in isolation and would never reach
it through the full instruction. The original positive fixture must also
pass this guard. The pre-NAV account checks and CPI tail are not covered.

## Port checklist

| Area | Status and next acceptance gate |
| --- | --- |
| Vault Op 9 | Nonzero-remainder accounting and fixture byte comparison done. Close effects covered by synthetic vectors. Post-NAV failure order covered. Pre-NAV account checks, NAV and actual CPI are next. |
| Vault Ops 5 and 6 | Port request/cancel state transitions and replay both positive and rejection fixtures. |
| Insurance dispatcher | Port both pool kinds and verify byte layouts, request/cancel, deposit/withdraw and close, then cover initialization CPI separately. |
| Core Ops 7, 9, 25 | Port account/state transitions and the token CPI interface; pin error codes and rejection atomicity. |
| Other Core models | Inventory remaining AnTT declarations and match the executable model behavior lane by lane. |
| Native sBPF and proofs | Require Crust account-layout, bounds and CPI support, stock Agave replay, and scoped Lean correspondence against each exact ELF. |

Not modeled here: account ownership and signing rules, PDA derivation, NAV
freshness/portfolio scanning, fee and mint checks, closing paths, effect ordering
under CPI or production settlement. No native sBPF was generated or executed.
This is an offline model port, not a production deployment or an AnTT/Lean proof.
