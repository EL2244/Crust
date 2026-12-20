# Percolator Vault Op 9 in Crust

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

| Shared fixture output | Crust result |
| --- | --- |
| Shares burned | 2,500 |
| Capped payout | 1,800 |
| Vault and receipt post-state | Both byte-for-byte matches |
| Core Op 7 | Expected payload matches; CPI not invoked |

The [included receipt](op9-model-receipt.json) came from a local compiler
source snapshot and is labeled unpinned. The GitHub workflow checks out the
full pinned revision; its result is a separate reproducibility check.

The receipt records interpreter vs generated Python agreement, 2,051 arithmetic
cases, five out-of-scope refusals and a saturating-accrual case. On the shared
fixture both post-state byte arrays match; 2,500 shares burn, payout is 1,800,
and the expected Core Op 7 instruction payload matches. The replay's compiler
pin is enforced by default, and developer runs against source snapshots are
explicitly marked unpinned.

## Port checklist

| Area | Status and next acceptance gate |
| --- | --- |
| Vault Op 9 | Nonzero-remainder accounting and fixture byte comparison done. Port the close path, guard/error ordering, validated account views, NAV and actual CPI next. |
| Vault Ops 5 and 6 | Port request/cancel state transitions and replay both positive and rejection fixtures. |
| Insurance dispatcher | Port both pool kinds and verify byte layouts, request/cancel, deposit/withdraw and close, then cover initialization CPI separately. |
| Core Ops 7, 9, 25 | Port account/state transitions and the token CPI interface; pin error codes and rejection atomicity. |
| Other Core models | Inventory remaining AnTT declarations and match the executable model behavior lane by lane. |
| Native sBPF and proofs | Require Crust account-layout, bounds and CPI support, stock Agave replay, and scoped Lean correspondence against each exact ELF. |

Not modeled here: account ownership and signing rules, PDA derivation, NAV
freshness/portfolio scanning, fee and mint checks, closing paths, effect ordering
under CPI or production settlement. No native sBPF was generated or executed.
This is an offline model port, not a production deployment or an AnTT/Lean proof.
