# Lean ↔ AnTT comparison (slice 1)

Lean sources: percolator-lean `origin/main` = `f216be7`, lean-svm `ce3aca1`. AnTT: this repo and
[svm-antt](https://github.com/aeyakovenko/svm-antt).

## Two different levels: read this first

* **Lean "Compiled"** theorems are about the handler code itself (`SolanaM` over the serialized
  input and a pointer memory model), which lean-svm compiles to SBF with certificates. **Lean
  "Model"** theorems are pure arithmetic over `Nat`.
* **Every AnTT theorem here is about an executable functional model** of the handler at the exact
  byte layout, transcribed by hand from the Lean source in the Lean `require` order. Nothing links
  that model to the Lean code or to SBF; the transcription is trusted, and checked only by the ABI
  fixtures (`src/Abi.antt`). So against a Compiled row an AnTT theorem has a **weaker trust chain**
  whatever its statement says. The verdict column judges the **statement** (what is promised, and
  under which premises); the level column says what it is about.
* Lean premises that only exist because Lean models memory (`StackRoom`, `hSpLo/hSpHi`, `inAccMem`,
  `spansDisjoint`, `InsDepositLayoutOk`, `LiquidityLayout`) are **not modeled** here. They are not
  counted as discharged and do not make a row STRONGER.

Verdicts: **STRONGER** = the AnTT statement implies the Lean one's user-facing content and either
says more or needs fewer non-memory premises; **SAME**; **WEAKER** = the AnTT statement says less
or assumes more; **NEW** = no Lean theorem states it; **NOT PORTED**.

## Theorem table

### InsuranceModule (`Percolator/InsuranceModule.lean`, ops 1–5)

| Lean theorem (file) | Lean level | AnTT theorem (`src/…`) | Verdict | Notes |
|---|---|---|---|---|
| `firstDeposit_locks_dead_shares` (InsuranceModule.lean) | Model | `deposit-promise` (Ins/Promises) | STRONGER | Stated of the handler's post state: `S = 0 ⇒ minted + DEAD_INS_SHARES = amount` and new supply `= nav + amount`. |
| `subsequent_deposit_zero_dilution` (InsuranceModule.lean) | Model | `deposit-promise`; `mint-no-dilution` (SharePool) | STRONGER | At the NAV the handler actually read; `mint-no-dilution` also gives NAV/share non-decrease `nav·(S+m) ≤ (nav+amt)·S`. |
| `withdraw_cash_only_le_I_and_liveness` (InsuranceModule.lean) | Model | `withdraw-promise` | SAME (payout half) / NOT PORTED (liveness half) | `payout ≤ I` and `payout ≤ ⌊burn·I/S⌋` of the handler's payout. The "S − burn ≥ DEAD" half is a premise in Lean, not a handler check; not restated. |
| `staying_lp_cash_per_share_non_decreasing` (InsuranceModule.lean) | Model | `exit-keeps-cash-per-share` (SharePool), `withdraw-staying` | STRONGER | Holds for any capped payout `p ≤ ⌊b·I/S⌋`, and as a handler corollary. |
| `compiled_deposit_minShares_and_latest_startSlot` (AbstractInsuranceSpecs) | Compiled | `deposit-promise` | SAME content, fewer premises; WEAKER on one field | Slippage floor, receipt shares `= prior + minted`, `startSlot = slot`, plus pool supply. Lean needs kind 0, `linkedCalleeProgs = []`, `CoreInsDepositCpiContract`; AnTT needs only `percProg ≠ this program`, any kind, **any Core** (the CPI boundary lemma replaces the Core contract). The post value of `minShares` is not restated. |
| `compiled_deposit_binds_marketId` (AbstractInsuranceSpecs) | Compiled | `deposit-promise` | SAME | `pool.marketId = market.marketId`. |
| `ins_deposit_requires_active_and_front_cap`, `ins_blocks_overfronted_or_winddown_deposit` (PromiseInsuranceLp) | Compiled | `deposit-promise` | SAME | `status = ACTIVE`, `insFronted ≤ ⌊nav·maxFrontBps/10000⌋` (insurance pool). |
| `compiled_deposit_pricing_and_cpi`, `compiled_insDeposit_refines_insPoolStep`, `depositSpec_of_run` (AbstractInsuranceSpecs) | Compiled | `deposit-promise` (pricing part) | WEAKER | AnTT does not state the CPI's arguments nor a refinement to `InsPoolStep`. |
| `compiled_withdraw_exact_payout` / `compiled_insWithdraw_refines_gen` (AbstractInsuranceSpecs) | Compiled | `withdraw-promise`, `withdraw-queue`, `withdraw-delivers` | SAME | `payout = min(⌊burn·I/S⌋, ⌊burn·cap/pending⌋)` is the model's `payout`; the theorems bound it and show it is what reaches the LP. |
| `compiled_withdraw_timer_gate` (AbstractInsuranceSpecs) | Compiled | `withdraw-queue` | SAME | delay > 0 ⇒ matured (`0 < pending`, `unlock ≤ slot`) and `burn ≤ pending`. |
| `compiled_withdraw_consumes_pending` (AbstractInsuranceSpecs) | Compiled | `withdraw-queue` | SAME | post queue = `Queue.consume`. |
| `ins_capped_payout_le_cap`, `ins_delayed_withdraw_pays_at_most_cap_compiled` (PromiseInsuranceLp) | Model / Compiled | `withdraw-queue` + `paid-le-cap` (svm-antt Queue) | STRONGER | Also over any sequence of settles from one request: total paid ≤ request-time cap. |
| `insuranceModule_withdrawK_mismatched_marketId_zero_payout_no_cpi` (AbstractInsuranceSpecs) | Compiled | `withdraw-dead-market` | SAME | Payout 0 and the handler is exactly its local step (no CPI). |
| `insuranceModule_withdrawK_payout_requires_live_matching_marketId`, `compiled_withdraw_live_binds_marketId` | Compiled | `withdraw-dead-market` (contrapositive) | SAME | |
| `insuranceModule_requestWithdraw_mismatched_marketId_zero_cap` | Compiled | `request-dead-market` | SAME | |
| `paying_withdraw`, `linked_withdraw`, `delayed_settlement` (PromiseInsBufWithdrawFwd) | Compiled | `withdraw-delivers` + `coreRef-pays` | WEAKER | AnTT assumes `CorePays` of Core (credit to the destination); Lean proves the debit and SPL credit from the linked Core code, and that the paying path is reachable. `coreRef-pays` only shows the assumption is satisfiable. |
| `compiled_requestWithdraw_locks_timer`, `compiled_requestWithdraw_requires_delay`, `ins_request_locks_cap_compiled` | Compiled | `request-promise` | STRONGER | Owner signed, delay > 0, no pending request, `pending = req`, `unlock = slot + delay`, cap snapshot, **and frame** (no other account changes). Lean: kind 0 only. |
| `compiled_cancelWithdraw_resets_start_slot` | Compiled | `cancel-promise` | STRONGER | Adds owner-signed and frame. |
| `compiled_closeReceipt_auth` (AbstractInsuranceSpecsModel) | Compiled | `close-promise` | STRONGER | Adds the committed outcome: the receipt is **deleted** at commit and the owner is credited with **all** its lamports. |
| `ins_lp_claims_le_nav` (PromiseInsuranceLp) | Model | `claims-le-nav` (SharePool) | SAME | |
| `deposit_at_combined_nav_preserves_both`, `withdraw_cash_only_preserves_both`, `withdraw_capped_preserves_both` (AbstractInsuranceSpecsModel) | Model | `mint-no-dilution`, `exit-keeps-cash-per-share` | SAME | |
| `ins_lp_share_conservation` (PromiseInsuranceLp), `core_mktInsStepLaw_refines_insPoolTrace`, `InsPoolTrace` (AbstractInsuranceSpecs*) | Model + Compiled | — | NOT PORTED | Needs Core's fronting / repay / resolve steps (Core is not modeled). The module-side steps are covered by the two SharePool lemmas. |
| `ins_buf_cancel_exists`, `ins_buf_request_withdraw_exists`, `ins_buf_request_matures_after_delay`, `ins_buf_cancel_and_rerequest_exists` (PromiseInsBufDelayedExitFwd) | Compiled (forward) | fixtures `fx-ins-cancel`, `fx-ins-request` (Abi) | WEAKER | Only concrete successful runs, no ∀-state existence theorem. |
| `insuranceModule_initPool_*` | Compiled | — | NOT PORTED | Op 0 needs System-program CPIs and PDA derivation; the dispatcher takes it as a parameter. |

### PercolatorVault queue (`Percolator/PercolatorVault.lean`, ops 5, 6, 9)

| Lean theorem (file) | Lean level | AnTT theorem | Verdict | Notes |
|---|---|---|---|---|
| — (no Lean theorem for Op 9 `SettleMaturedWithdrawVault`) | — | `settle-promise` (Vault/Promises) | NEW | Permissionless, but: only a matured request; burns exactly the queued shares; payout ≤ request cap and ≤ live pro rata; paid into a token account of the vault's quote mint **whose owner field is the receipt's owner**; queue cleared; vault supply and pending counter drop by exactly the burn; exit gate holds after the payout. For **any** NAV environment and **any** Core. |
| — | — | `no-double-settle` | NEW | Right after a settle the same receipt cannot be settled again, by anyone. |
| `pvCancel_requires_owner_signer` (PromiseCompBackwardSafety) | Compiled | `cancel-promise` (Vault) | STRONGER | Adds: queue cleared, pending counter drops by exactly the cancelled shares, `startSlot = slot`, frame. |
| — | — | `request-promise` (Vault) | NEW | Owner only, no pending request, `0 < req ≤ shares`, dead-share floor kept, `pending = req`, `unlock = slot + delay`, pending counter `+ req`, frame. |
| `vault_request_withdraw_exists`, `vault_cancel_withdraw_exists`, `vault_request_matures_after_delay`, `vault_cancel_and_rerequest_exists` (PromiseVaultDelayedExitFwd) | Compiled (forward) | fixtures `fx-pv-*` | WEAKER | Concrete runs only. |
| `pv_withdraw_le_capital`, `pv_sum_withdrawals_solvent` (PercolatorVault.lean) | Model | `muldiv-le` (svm-antt Queue), `claims-le-nav` | SAME | |
| `loadFreshPvNav` / spot alignment facts (`fwd_nav`, `reqFresh_of_ready`, …) | Compiled | — | NOT PORTED | Taken as the abstract read-only environment `VaultEnv`; every vault theorem is ∀ env. |
| other vault ops (Init, SetVaultMatcher, Deposit, Withdraw Op 3, Takeover, AMM exit) and their theorems | | — | NOT PORTED | Out of slice 1. |

### Generic (lean-svm → svm-antt)

| Lean (lean-svm) | AnTT (svm-antt) | Verdict | Notes |
|---|---|---|---|
| `commitTx_readOnly_eq` (Verify/World) | `commit-readonly` (Account) | SAME | |
| `commitTx_single_writable_reaped` / `_live` (Verify/World) | `commit-reaped`, `commit-live`, `commit-lamports` | SAME | Any number of accounts, not just one. |
| byte read/write lemmas (`byteArrayReadU64_readByteArray`, …) | `rd-wr_same`, `rd-wr_other`, `byte-wr_out`, `rd-wr`, `rd-lt` (Bytes) | SAME | One lemma set for every width. |
| account frame / footprint automation (`AccountFrameAuto`, `HandlerFootprint`, `Footprint`) | `apply-frame`, `apply-byte`, `fld-apply-miss`, `stepContract`, `runTx-frame` (Contract) | SAME (model level) | Proved once for every requires+effects handler. |
| `CpiCallerFrame` / Agave CPI rules (`sysInvokeSignedC`) | `invoke-caller-owned`, `invoke-unpassed`, `tail-fld` (Cpi) | SAME (model level) | Lets every promise above hold for any Core. |
| SPL transfer specs (`SplTokenSpecs`, `SplTransferAuto`) | `transfer-conserves` (Spl) | WEAKER | Owner authority only (no delegates, no Token-2022 extensions). |

### The receipt rules (owner's design rules; no Lean theorem states them as such)

| rule (our reading) | AnTT | Verdict |
|---|---|---|
| (a) no double claim: a request pays at most once and at most its cap | `no-double-settle`; `withdraw-queue` + `paid-le-cap`; `idle-not-matured`, `drain-idle` | NEW |
| (b) claim without exit: a matured request is paid without the owner acting (Op 9, no signature, paid to the owner's token account); a partial insurance withdrawal keeps the receipt | `settle-promise`; `withdraw-promise` (exact burn) | NEW |
| (c) rent reclaimable | `close-promise` (Ins: deleted at commit, all lamports to the owner); Op 9 / vault withdraw auto-close via `closeEffs` + `close-lamports` | STRONGER than `compiled_closeReceipt_auth` |

## Coverage

* 14 handler-level promise theorems (Ins 10: `cancel-promise`, `withdraw-promise`, `withdraw-queue`,
  `withdraw-dead-market`, `withdraw-staying`, `withdraw-delivers`, `request-promise`,
  `request-dead-market`, `close-promise`, `deposit-promise`, and `coreRef-pays` for non-vacuity; Vault 4:
  `settle-promise`, `no-double-settle`, `request-promise`, `cancel-promise`) bundling about 70
  individual conjuncts, plus 3 share-pool and ~30 generic svm-antt theorems.
* Premises assumed: `percProg ≠ this program` (Ins Deposit/Withdraw, Vault Op 9: the Core program
  is not the caller); `CorePays core` (only `withdraw-delivers`). The vault NAV scan is an arbitrary
  `VaultEnv` (∀-quantified, not assumed correct). Op 0 `InitPool` is a parameter of the dispatcher.
* ABI evidence (`src/Abi.antt`, generated by `tools/gen_abi.py`): 23 `refl` fixtures run the AnTT
  handlers on instructions built **by the percolator TypeScript client** (`tools/ts_ix.ts` →
  `tools/ts_ix.json`: account order, signer/writable flags, data encoding, the client-derived pool
  PDA and token program id) against accounts laid out **with Python `struct` at the Lean offsets**,
  and compare post-state bytes, lamports and error codes with what the script computes by following
  the Lean handler code: Ins Deposit (through a no-op Core), Withdraw (dead market: no CPI; live
  market: paid through the reference Core, destination credited), RequestWithdraw, CancelWithdraw,
  CloseReceipt, error codes 509/514/515; Vault Request, Cancel, Settle (paying, through Core), error
  codes 512/514/515. A wrong expected value is refused (checked by mutation).
* Found while porting: the TS client's error-name tables (`INS_MODULE_ERRORS`, `LEAN_ERRORS`) stop at
  514 and have no entry for the module's 515 `minPayoutNotMet` (the client's own doc comment mentions
  515).

## Lines

Raw line counts (`wc -l`), comments included on both sides.

| | Lean | AnTT |
|---|---|---|
| handler code ported (Ins ops 1–5 + dispatch; Vault ops 5/6/9 + helpers, offsets, error codes) | `InsuranceModule.lean` 872 (incl. ~80 lines of share-pool theorems and InitPool, not ported) + ≈453 of `PercolatorVault.lean` (of 1905) ≈ **1325** | `Ins/Module` 358 + `Ins/Layout` 106 + `Vault/Module` 230 + `Vault/Layout` 92 + `Core` 55 + `Errors` 49 + module stubs = **898** |
| user-promise proofs for the slice | `AbstractInsuranceSpecs` 1107 + `AbstractInsuranceSpecsModel` 687 + `AbstractInsuranceSpecsTrace` 104 + `PromiseInsBufWithdrawFwd` 767 + `PromiseInsBufDelayedExitFwd` 474 + `PromiseInsuranceLp` 277 + `PromiseVaultDelayedExitFwd` 1013 + `PromiseVaultLp` 280 + `PromiseDelayedExitFwdKit` 12 = **4721**, plus ≈400 lines of share-pool theorems inside the two handler files | `Ins/Promises` 297 + `Vault/Promises` 173 + `SharePool` 46 = **516** |
| generic runtime library | lean-svm: not attributable line by line (333k lines in all; `Verify/World.lean` alone 1997, `SplTokenSpecs` 5219, `TxCommitFrame` 852) | svm-antt: **920** in all |
| ABI fixtures | — | `Abi.antt` 304 (generated) |

So for the slice: about **10× fewer proof lines** (516 vs ≈5100), and **2.3k lines in all** (2.6k with
the generated fixtures) against ≈6.4k Lean lines before counting anything of lean-svm, for more stated promises (the NEW and STRONGER rows) — but at the model level
only: most of the Lean proof text is symbolic execution of the compiled handler over memory, which
the AnTT model does not have to do because it starts from a hand-transcribed functional model.
