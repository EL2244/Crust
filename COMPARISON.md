# Lean ↔ AnTT comparison (slice 1)

Lean sources: percolator-lean `origin/main` = `f216be7`, lean-svm `ce3aca1`. AnTT: this repo and
[svm-antt](https://github.com/aeyakovenko/svm-antt).

## Two different levels: read this first

* **Lean "Compiled"** theorems are about the handler code itself (`SolanaM` over the serialized
  input and a pointer memory model), which lean-svm compiles to SBF with certificates. **Lean
  "Model"** theorems are pure arithmetic over `Nat`.
* **Most AnTT theorems here are about an executable functional model** (an account database `Db`) of
  the handler at the exact byte layout, transcribed by hand from the Lean source in the Lean `require` order. Nothing links
  that model to the Lean code or to SBF; the transcription is trusted, and checked only by the ABI
  fixtures (`src/Abi.antt`). So against a Compiled row an AnTT theorem has a **weaker trust chain**
  whatever its statement says. **Exception (slice 2, see "Byte level" below):** for the CPI-free
  handlers (Ins Cancel/Request/Close, Vault Cancel) the model's committed transaction is proved equal
  to the run on the Agave serialized input bytes, so their promises hold at byte level; the gap to the
  Lean side is then only SBF code + compiler certificate, which AnTT/Rattle lacks for SBF. The verdict column judges the **statement** (what is promised, and
  under which premises); the level column says what it is about.
* Lean premises that only exist because Lean models memory (`StackRoom`, `hSpLo/hSpHi`, `inAccMem`,
  `spansDisjoint`, `InsDepositLayoutOk`, `LiquidityLayout`) are **not modeled** here. They are not
  counted as discharged and do not make a row STRONGER.

Verdicts: **STRONGER** = the AnTT statement implies the Lean one's user-facing content and either
says more or needs fewer non-memory premises; **SAME**; **WEAKER** = the AnTT statement says less
or assumes more; **NEW** = no Lean theorem states it; **NOT PORTED**.

## Cold check time

`ANTT_CACHE_DIR=$(mktemp -d) antt check src`, aarch64 host:

| repo | cold | contents checked |
|---|---|---|
| svm-antt | 1.16 s | 8 modules (Bytes, Account, Contract, Cpi, Spl, Queue, Serial, Lib) + the AnTT std/native libraries |
| percolator-rattle | 1.55 s | 17 modules incl. ABI fixtures, ByteLevel, CoreOps, Linked, + svm-antt + std/native |

## Theorem table

### InsuranceModule (`Percolator/InsuranceModule.lean`, ops 1–5)

| Lean theorem (file) | Lean level | AnTT theorem (`src/…`) | Verdict | Notes |
|---|---|---|---|---|
| `firstDeposit_locks_dead_shares` (InsuranceModule.lean) | Model | `deposit-promise` (Ins/Promises) | STRONGER | Stated of the handler's post state: `S = 0 ⇒ minted > 0`, `minted + DEAD_INS_SHARES = amount`, new supply `= nav + amount`. |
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
| `ins_capped_payout_le_cap`, `ins_delayed_withdraw_pays_at_most_cap_compiled` (PromiseInsuranceLp) | Model / Compiled | `withdraw-queue`, `request-then-withdraw` | SAME | `request-then-withdraw` composes the two handlers: paid ≤ the cap snapshotted at request time, and not before `slot + delay`. The multi-settle bound `paid-le-cap` (svm-antt Queue) is proved on the abstract queue only, not yet connected to handler traces. |
| `insuranceModule_withdrawK_mismatched_marketId_zero_payout_no_cpi` (AbstractInsuranceSpecs) | Compiled | `withdraw-dead-market` | SAME | Payout 0 and the handler is exactly its local step (no CPI). |
| `insuranceModule_withdrawK_payout_requires_live_matching_marketId`, `compiled_withdraw_live_binds_marketId` | Compiled | `withdraw-dead-market` (contrapositive) | SAME | |
| `insuranceModule_requestWithdraw_mismatched_marketId_zero_cap` | Compiled | `request-dead-market` | SAME | |
| `paying_withdraw`, `linked_withdraw`, `delayed_settlement` (PromiseInsBufWithdrawFwd) | Compiled | **slice 3:** `withdraw-linked`, `withdraw-succeeds`, `core-succeeds`, `core-moves`, `core-frame` (src/Linked.antt) over the ported Core ops 9/25 (src/CoreOps.antt) and SPL TransferChecked (svm-antt Spl) — no `CorePays` | STRONGER statement, model level | **Backward** (`withdraw-linked`): a paying withdrawal debits the market's cash bucket, the Dex total and the Dex vault balance by exactly the payout, the Dex vault token account loses it and the LP's destination gains it — no assumption about Core. **Forward** (`withdraw-succeeds`, with `core-succeeds` = the #228 bridging lemma): the paying withdrawal *succeeds*, through Core's nested vault-PDA-signed token CPI and both CPI boundaries, from **pre-state facts only**: the module's requires, its paying requires, Core's requires and the transfer's requires, all evaluated on the pre state, plus the three program ids being distinct. Lean's `linked_withdraw`/`delayed_settlement` take `AtCore v`, `CoreCaller`, `DebitInputs` and `Settlement` facts about the *mid-run* state `v`/`u.mem` (#228/#230: nothing derives them from the pre state). Model-level caveats: only ops 9/25 of Core's dispatcher are modeled; the token program is classic SPL `TransferChecked` (no Token-2022 extensions; SPL error order not checked); fixing `core = coreProgram tokenProgram` plays the role of Lean's `Registered` registry. The old `withdraw-delivers` (with `CorePays`) stays as the Core-agnostic version. |
| — | — | `withdraw-frame`, `deposit-frame` | NEW | Through the Core CPI, no other account this program owns (other pools, other receipts) changes. |
| — | — | `ins-no-double-claim` | NEW | A withdrawal that drains a request leaves the receipt unable to withdraw from that delay pool again until it requests anew. |
| `compiled_requestWithdraw_locks_timer`, `compiled_requestWithdraw_requires_delay`, `ins_request_locks_cap_compiled` | Compiled | `request-promise`, `request-tx-frame`, `request-then-withdraw` — committed tx **lifted to byte level** (`ins-request-bytes`, `-frame`) | STRONGER | Owner signed, delay > 0, no pending request, `pending = req`, `unlock = slot + delay`, cap snapshot, **frame** (also of the committed transaction, through the generic `stepContract`/`runTx-frame`), and the two-step request→withdraw promise. Lean: kind 0 only. |
| `compiled_cancelWithdraw_resets_start_slot` | Compiled | `cancel-promise`, `cancel-tx-frame` — **lifted to byte level** (`ins-cancel-bytes`, `-frame`, `-queue`) | STRONGER | Adds owner-signed and frame (handler and committed transaction). |
| `compiled_closeReceipt_auth` (AbstractInsuranceSpecsModel) | Compiled | `close-promise` — rent reclaim **lifted to byte level** (`ins-close-bytes-rent`) | STRONGER | Adds the committed outcome: the receipt is **deleted** at commit and the owner is credited with **all** its lamports. |
| `ins_lp_claims_le_nav` (PromiseInsuranceLp) | Model | `claims-le-nav` (SharePool) | SAME | |
| `deposit_at_combined_nav_preserves_both`, `withdraw_cash_only_preserves_both`, `withdraw_capped_preserves_both` (AbstractInsuranceSpecsModel) | Model | `mint-no-dilution`, `exit-keeps-cash-per-share` | SAME | |
| `ins_lp_share_conservation` (PromiseInsuranceLp), `core_mktInsStepLaw_refines_insPoolTrace`, `InsPoolTrace` (AbstractInsuranceSpecs*) | Model + Compiled | — | NOT PORTED | Needs Core's fronting / repay / resolve steps (Core is not modeled). The module-side steps are covered by the two SharePool lemmas. |
| `ins_buf_cancel_exists`, `ins_buf_request_withdraw_exists`, `ins_buf_request_matures_after_delay`, `ins_buf_cancel_and_rerequest_exists` (PromiseInsBufDelayedExitFwd) | Compiled (forward) | fixtures `fx-ins-cancel`, `fx-ins-request` (Abi) | WEAKER | Only concrete successful runs, no ∀-state existence theorem. |
| `insuranceModule_initPool_*` | Compiled | — | NOT PORTED | Op 0 needs System-program CPIs and PDA derivation; the dispatcher takes it as a parameter. |

### PercolatorVault queue (`Percolator/PercolatorVault.lean`, ops 5, 6, 9)

| Lean theorem (file) | Lean level | AnTT theorem | Verdict | Notes |
|---|---|---|---|---|
| — (no Lean theorem for Op 9 `SettleMaturedWithdrawVault`) | — | `settle-promise` (Vault/Promises) | NEW | Permissionless, but: only a matured request; burns exactly the queued shares; payout ≤ request cap and ≤ live pro rata; paid into a token account of the quote mint of the vault's own dex (`key 4 = vault.dex`) **whose owner field is the receipt's owner**; queue cleared; vault supply and pending counter drop by exactly the burn; exit gate holds after the payout. For **any** NAV environment and **any** Core. |
| — | — | `no-double-settle` | NEW | Right after a settle the same receipt cannot be settled again, by anyone. |
| — | — | `settle-frame` | NEW | No other vault or receipt changes, through the Core CPI. |
| `pvCancel_requires_owner_signer` (PromiseCompBackwardSafety) | Compiled | `cancel-promise` (Vault) — committed tx **lifted to byte level** (`pv-cancel-bytes`) | STRONGER | Adds: queue cleared, pending counter drops by exactly the cancelled shares, `startSlot = slot`, frame. |
| — | — | `request-promise` (Vault) | NEW | Owner only, no pending request, `0 < req ≤ shares`, dead-share floor kept, `pending = req`, `unlock = slot + delay`, pending counter `+ req`, frame. |
| `linked_withdraw` (PromiseVaultPayFwd.lean:856, for vault Op 3 WithdrawVault; its Core success is a hypothesis `ok` of the returned `Settlement`) | Compiled | `settle-linked` (Linked.antt:390) for **Op 9** through the ported Core op 7 `WithdrawCollateral` (CoreOps.antt) and SPL `TransferChecked` | analogous op, model level; no Core assumption | A paying Op 9 settle debits the vault portfolio's capital, the Dex total capital and the Dex vault balance by exactly the payout; the Dex vault token account loses it and the receipt owner's token account (pinned by `settle-promise`) gains it — for ANY NAV environment and ANY leg-freshness requires (Core op 7's `checkAllLegsFreshLoop` is not ported: it is a read-only requires list `fresh`). Vault Op 3 itself is not ported. |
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
| account frame / footprint automation (`AccountFrameAuto`, `HandlerFootprint`, `Footprint`) | `apply-frame`, `apply-byte`, `fld-apply-miss`, `stepContract`, `runTx-frame` (Contract) | SAME (model level) | Proved once for every requires+effects handler; used by every frame row above (`cancelC`, `requestC` instantiate `stepContract`). |
| `CpiCallerFrame` / Agave CPI rules (`sysInvokeSignedC`) | `invoke-caller-owned`, `invoke-unpassed`, `tail-fld` (Cpi) | SAME (model level) | Lets every promise above hold for any Core. |
| SPL transfer specs (`SplTokenSpecs`, `SplTransferAuto`) | `transfer-conserves` (Spl) | WEAKER | Owner authority only (no delegates, no Token-2022 extensions). |

### The receipt rules (owner's design rules; no Lean theorem states them as such)

| rule (our reading) | AnTT | Verdict |
|---|---|---|
| (a) no double claim: a request pays at most once and at most its cap | `no-double-settle` (vault Op 9), `ins-no-double-claim`, `request-then-withdraw`; generic `idle-not-matured`, `drain-idle` | NEW |
| (b) claim without exit — **owner's rule**: users must not have to exit (withdraw their principal / give up the position) to claim what the receipt entitles them to; a receipt's entitlement (reward share, matured payout) is claimable while the LP stays in | Covered for the queue payouts of this slice: `withdraw-promise` (a withdrawal burns exactly the requested `burn`, any `0 < burn ≤ shares`, and the receipt keeps `shares − burn` — no full exit needed), `withdraw-queue` (a matured request can be consumed in part; the rest stays queued), `settle-promise` (Op 9 pays a matured request with no owner action, into the owner's token account; when shares remain the receipt stays open with them). **Not covered:** reward entitlements (RewardModule / IncentivesModule are not ported in this slice), so "reward share claimable without exit" has no theorem here yet. By design and not flagged: instant / zero-delay queued exits, permissionless closes whose rent goes to the owner, queued receipts earning 0 incentive. | NEW (payout part); NOT PORTED (reward part) |
| (c) rent reclaimable | `close-promise` (Ins: deleted at commit, all lamports to the owner) | STRONGER than `compiled_closeReceipt_auth`. The vault's auto-close on a full Op 9 uses the same `closeEffs`, but no handler-level theorem restates it, and vault Withdraw (Op 3) is not ported. |

## Coverage

* 22 handler-level promise theorems — Ins 16: `deposit-promise`, `deposit-frame`, `withdraw-promise`,
  `withdraw-queue`, `withdraw-dead-market`, `withdraw-staying`, `withdraw-delivers`, `withdraw-frame`,
  `ins-no-double-claim`, `request-promise`, `request-dead-market`, `request-tx-frame`,
  `request-then-withdraw`, `cancel-promise`, `cancel-tx-frame`, `close-promise` (and `coreRef-pays`
  for non-vacuity); Vault 5: `settle-promise`, `settle-frame`, `no-double-settle`, `request-promise`,
  `cancel-promise` — bundling about 90 individual conjuncts; plus 3 share-pool theorems and ~30
  generic svm-antt theorems.
* Verdicts by row: Ins — STRONGER 6, SAME 13 (two of them partial: one half not ported, one field
  not restated), WEAKER 3, NEW 2, NOT PORTED 2; Vault —
  STRONGER 1, SAME 1, WEAKER 1, NEW 4, NOT PORTED 2; generic — SAME 5, WEAKER 1; receipt rules NEW 2,
  STRONGER 1. Every AnTT row is model level; of the Lean rows it is compared with, most are compiled.
* Premises assumed: `percProg ≠ this program` (Ins Deposit/Withdraw, Vault Op 9: the Core program
  is not the caller); `CorePays core` (only `withdraw-delivers`; the linked `withdraw-linked` /
  `withdraw-succeeds` need no assumption about Core, only distinct program ids); `Clean db` (no live 0-lamport
  account, for the committed frames). The vault NAV scan is an arbitrary `VaultEnv`
  (∀-quantified, not assumed correct). Op 0 `InitPool` is a parameter of the dispatcher.
* ABI evidence (`src/Abi.antt`, generated by `tools/gen_abi.py`): 31 `refl` fixtures run the AnTT
  handlers on instructions built **by the percolator TypeScript client** (`tools/ts_ix.ts` →
  `tools/ts_ix.json`: account order, signer/writable flags, data encoding, the client-derived pool
  PDA and token program id) against accounts laid out **with Python `struct` at the Lean offsets**,
  and compare post-state bytes, lamports and error codes with what the script computes by following
  the Lean handler code: Ins Deposit into an existing and into a fresh receipt (zero-init, 32-byte
  key writes; unsigned fresh receipt refused), Withdraw (dead market: no CPI; live market: paid
  through the reference Core, destination credited), RequestWithdraw, CancelWithdraw, CloseReceipt,
  error codes 509/514/515 and missingRequiredSignature; Vault Request, Cancel, Settle (paying,
  through Core), error codes 512/514/515; and the three CPIs the handlers build (program, account
  order, writable/signer metas, `[op, amount u64]`, op 8/9/25/7) against the Lean call sites. A wrong
  expected value is refused (checked by mutation).
* Found while porting: the TS client's error-name tables (`INS_MODULE_ERRORS`, `LEAN_ERRORS`) stop at
  514 and have no entry for the module's 515 `minPayoutNotMet` (the client's own doc comment mentions
  515).

## Gaps (slice 1)

* SBF: nothing reaches bytecode (see README).
* Not ported: Ins Op 0 `InitPool` (System CPIs, PDA derivation); vault ops 0–4, 7, 8 (incl. Withdraw
  Op 3); the vault NAV scan; Core; `ins_lp_share_conservation` over Core's fronting/repay/resolve
  steps; all forward (existence/liveness) theorems (only concrete fixtures).
* PDA seeds (`ins_pool` / `buf_pool`, 4- and 5-seed forms, `pvlt`) are neither modeled nor
  fixtured: the model takes the pool / vault-authority keys as given and "signs" for them.
* No theorem yet that a fresh receipt is bound to the signing depositor (keys are unbounded ℕ; a
  `< 2^256` invariant on `Ix` keys is needed first); the fresh-deposit fixture shows it on one run.
* `paid-le-cap` (all payouts from one request ≤ its cap, over any number of settles) is proved on the
  abstract queue, not over handler traces.
* No i64 codec yet (none of the ported handlers reads one).

## Matched pairs: lines and check time

For each AnTT promise: the Lean theorem it is matched with (percolator-lean `origin/main`, file:line),
the verdict, lines on both sides, and check time.

* **AnTT lines** — *own*: the theorem's own declaration; *+proof helpers*: plus the
  `Promises`/`SharePool` lemmas it uses, transitively; *svm-antt share*: the svm-antt declarations
  it uses, transitively (lemmas and the runtime definitions they mention). Computed by `tools/antt_loc.py`, a name scan
  over the AnTT sources.
* **Lean lines** — *own*: the theorem's declaration (several compiled ones are 2–5-line projections
  of a long `withdrawalRun`/`depositRun` lemma); *Verify closure*: the `Percolator/Verify`
  declarations it names, transitively, by a heuristic name scan, `tools/lean_loc.py` (only names that are unique and at
  least 6 characters long are followed). **lean-svm is not charged**: its tactics (`svm_symexec`,
  `svm_peel_*`) and Verify library are invisible to a name scan, so the Lean column is a lower bound
  on the generic share and not like-for-like with the svm-antt column.
* **Check time, cold.** AnTT: `ANTT_CACHE_DIR=$(mktemp -d) antt check src` takes **2.1 s for the
  whole of percolator-rattle** (slice 2 included), svm-antt and the AnTT std/native libraries included
  (svm-antt alone: 1.7 s), on this aarch64 host. Lean: the build time of the theorem's *module* (not of the theorem)
  from the `proofs-*.log` build logs, mean and range over the logs that rebuilt it. The handler
  modules themselves build in 2.1 s (`InsuranceModule`) and 4.0 s (`PercolatorVault`).
* **Level.** Every Lean row is a theorem about the byte-level handler (`SvmState` memory, the code
  lean-svm compiles to a certified ELF), except the pure-arithmetic `*_preserves_both` and
  `ins_lp_claims_le_nav`. Every AnTT row is about the functional `Db` model, except that the CancelWithdraw / Request / Close /
  vault Cancel results are lifted to the serialized input by `src/ByteLevel.antt` (see Byte level).

| AnTT promise (file:line) | Lean theorem (file:line) | verdict | AnTT lines own / +helpers / svm-antt share | Lean lines own / Verify closure | Lean module build |
|---|---|---|---|---|---|
| `cancel-promise` (Ins/Promises.antt:390) | `compiled_cancelWithdraw_resets_start_slot` (Verify/AbstractInsuranceSpecs.lean:919) | STRONGER (adds owner-signed, frame) | 16 / 16 / 196 | 19 / 627 | 122 s (65–181) |
| `cancel-tx-frame` (Ins/Promises.antt:376) | `compiled_cancelWithdraw_resets_start_slot` (Verify/AbstractInsuranceSpecs.lean:919) | NEW (committed-tx frame) | 5 / 7 / 132 | 19 / 627 | 122 s (65–181) |
| `request-promise` (Ins/Promises.antt:131) | `compiled_requestWithdraw_locks_timer` (Verify/AbstractInsuranceSpecs.lean:868) | STRONGER (frame; both pool kinds) | 22 / 22 / 175 | 42 / 656 | 122 s (65–181) |
| `request-dead-market` (Ins/Promises.antt:303) | `insuranceModule_requestWithdraw_mismatched_marketId_zero_cap` (Verify/AbstractInsuranceSpecs.lean:1093) | SAME | 3 / 3 / 27 | 16 / 650 | 122 s (65–181) |
| `withdraw-promise` (Ins/Promises.antt:61) | `compiled_withdraw_exact_payout (+ withdraw_cash_only_le_I_and_liveness, InsuranceModule.lean:174, 15 lines)` (Verify/AbstractInsuranceSpecs.lean:838) | SAME | 27 / 52 / 286 | 5 / 1500 | 122 s (65–181) |
| `withdraw-queue` (Ins/Promises.antt:97) | `compiled_withdraw_timer_gate / compiled_withdraw_consumes_pending` (Verify/AbstractInsuranceSpecs.lean:833/835) | SAME | 22 / 51 / 283 | 5 / 1484 | 122 s (65–181) |
| `withdraw-dead-market` (Ins/Promises.antt:122) | `insuranceModule_withdrawK_mismatched_marketId_zero_payout_no_cpi` (Verify/AbstractInsuranceSpecs.lean:1080) | SAME | 6 / 6 / 111 | 6 / 1475 | 122 s (65–181) |
| `request-then-withdraw` (Ins/Promises.antt:350) | `ins_delayed_withdraw_pays_at_most_cap_compiled` (Verify/PromiseInsuranceLp.lean:179) | SAME (two-step composition) | 15 / 118 / 364 | 27 / 1675 | 3.8 s (2.5–4.8) |
| `withdraw-delivers` (Ins/Promises.antt:253) | `linked_withdraw` (Verify/PromiseInsBufWithdrawFwd.lean:765) | WEAKER (Core assumed: CorePays) | 33 / 94 / 311 | 57 / 1582 | 30 s (21–36) |
| `withdraw-linked` (Linked.antt:135) | `linked_withdraw` (Verify/PromiseInsBufWithdrawFwd.lean:765) | STRONGER (no Core assumption; pre-state premises) | 46 / 147 / 347 | 57 / 1582 | 30 s (21–36) |
| `withdraw-succeeds` (Linked.antt:262) | `delayed_settlement` / `paying_withdraw` (PromiseInsBufWithdrawFwd.lean:845 / :454) | STRONGER (forward success from pre-state facts) | 53 / 150 / 303 | 33 / 1152, 32 / 1416 | 30 s (21–36) |
| `core-succeeds` → `debit-succeeds` (Linked.antt:207) | the missing #228 lemma (Ready ∧ funded ∧ keys ∧ registered → Core succeeds) | NEW | 32 / 43 / 193 | — | — |
| `settle-linked` (Linked.antt:390) | vault `linked_withdraw` (Verify/PromiseVaultPayFwd.lean:856, Op 3) | analogous (Op 9), no Core assumption | 55 / 155 / 335 | 72 / — | — |
| `close-promise` (Ins/Promises.antt:156) | `compiled_closeReceipt_auth` (Verify/AbstractInsuranceSpecsModel.lean:196) | STRONGER (deletion + full refund at commit) | 15 / 15 / 130 | 16 / 18 | 11 s (3–17) |
| `deposit-promise` (Ins/Promises.antt:192) | `compiled_deposit_minShares_and_latest_startSlot (+ compiled_deposit_binds_marketId :488, ins_deposit_requires_active_and_front_cap PromiseInsuranceLp:117)` (Verify/AbstractInsuranceSpecs.lean:356) | SAME content, fewer premises (any Core) | 32 / 46 / 246 | 56 / 1340 | 122 s (65–181) |
| `claims-le-nav` (SharePool.antt:45) | `ins_lp_claims_le_nav` (Verify/PromiseInsuranceLp.lean:61) | SAME | 2 / 18 / 3 | 17 / 532 | 3.8 s (2.5–4.8) |
| `mint-no-dilution` (SharePool.antt:13) | `deposit_at_combined_nav_preserves_both` (Verify/AbstractInsuranceSpecsModel.lean:137) | SAME | 2 / 2 / 0 | 4 / 4 | 11 s (3–17) |
| `exit-keeps-cash-per-share` (SharePool.antt:18) | `withdraw_cash_only_preserves_both` (Verify/AbstractInsuranceSpecsModel.lean:141) | SAME | 3 / 3 / 3 | 10 / 10 | 11 s (3–17) |
| `cancel-promise` (Vault/Promises.antt:148) | `pvCancel_requires_owner_signer` (Verify/PromiseCompBackwardSafety.lean:269) | STRONGER (queue, counter, frame) | 28 / 28 / 210 | 15 / 17 | 33 s (25–47) |
| `settle-promise` (Vault/Promises.antt:69) | `— (no Lean theorem for Op 9)` (—) | NEW | 32 / 64 / 312 | — / — | — |
| `no-double-settle` (Vault/Promises.antt:108) | `—` (—) | NEW | 6 / 73 / 312 | — / — | — |

## Byte level (slice 2)

svm-antt `Serial` models the bytes a program actually receives — the Agave sBPF v1 serialized input
(lean-svm `LeanSVM/Verify/World.lean` `serializeMem`, `slotByte`; `LeanSVM/Types.lean` `ABI` offsets
`accIsSignerOffset` 1, `accOwnerOffset` 40, `accLamportsOffset` 72, `accDataLenOffset` 80,
`accDataOffset` 88, 10240 realloc bytes, 8-byte duplicate stubs) — and proves ONCE, for every handler
built from the `svm.Contract` combinators:

* R1 reads: data fields, lamports, owner, data length, signer and executable flags read at their
  serialized addresses equal the model's (`rd-data`, `rd-lamports`, `rd-owner`, `rd-datalen`,
  `rd-signer`, `rd-exec`);
* R2 writes: the handler's effects lowered to byte writes at their addresses, run on the serialized
  input, give the serialization of the model's post state (`execB-apply`);
* R3 commit: the runtime's commit read back from the serialized post state is the model's commit
  (`readAcc-image`, `commitB-image`);
* `runB-refines`: the byte-level run (requires; byte writes; commit from bytes) **equals the model's
  committed transaction, account by account**.

Generic refinement: **619 lines** (`Serial.antt` 550 + 69 lines of list-codec lemmas in `Bytes.antt`).
`src/ByteLevel.antt` (126 lines) instantiates it; 6 fixtures in `src/Abi.antt` check `image` against a
Python serializer that follows lean-svm's layout (total length 20857 bytes for the CancelWithdraw
input, slot headers, trailer, duplicate stub).

| promise | byte-level form | status |
|---|---|---|
| Ins CancelWithdraw: committed frame; queue zeroed, start slot = Clock slot | `ins-cancel-bytes` (byte run = `runTx cancel`), `ins-cancel-bytes-frame`, `ins-cancel-bytes-queue` (the zero bytes and the slot, read at the receipt's serialized addresses after the byte writes) | **byte level** |
| Ins RequestWithdraw: committed frame (and all of `request-promise` via R1) | `ins-request-bytes`, `ins-request-bytes-frame` | **byte level** |
| Ins CloseReceipt: receipt deleted, owner credited in full | `ins-close-bytes`, `ins-close-bytes-rent` | **byte level** |
| Vault CancelWithdrawVault | `pv-cancel-bytes` | **byte level** |
| Ins Deposit / Withdraw: the local step (requires + pool/receipt writes) | `ins-deposit-local-bytes`, `ins-withdraw-local-bytes`: whenever the requires hold, the byte writes on the serialized input give the serialization of the model's local post state (so every pool/receipt field promise of `deposit-promise` / `withdraw-promise` reads the same at the serialized addresses, by R1) | **local step byte level**; the Core CPI is model level |
| Core ops 9/25: the local step (market + Dex debits) | `core-local-bytes` | **local step byte level**; the nested token CPI is model level |
| Vault Op 9 / Request | their NAV environment is abstract | model level |

Premise of the byte-level theorems: every account of the pre state fits its serialized widths
(`Fits`: lamports < 2^64, owner < 2^256, data length < 2^64), which any real account does.

What still separates these from the Lean "Compiled" theorems: the step from the serialized-input
reads/writes to SBF machine code (SBF instruction semantics + compiler certificate: lean-svm has
both, Rattle/AnTT has no SBF backend). Also, the requires are evaluated as model Booleans — R1 shows
each primitive read they use is the byte read at its address, but the requires are not re-expressed
as a byte-level program — and the addresses come from `dataAddr` (the theorem says which bytes
change, not that some machine code computes those addresses).

Cold check times: see the table at the top. (At the time of slice 2: percolator-rattle 2.1 s (everything
included), svm-antt 1.7 s.

## Slice 3: the ported Core debit path

`src/CoreOps.antt` (142 lines) ports Core's Op 9 `WithdrawInsurance` / Op 25 `WithdrawBuffer`
(`Percolator/Core/VaultOps.lean:140,208`) and Op 7 `WithdrawCollateral` (`VaultOps.lean:60`, leg
freshness loop abstract) with `checkOwnedMagic`, `checkDexVaultAndMint` and the
vault-PDA-signed `tokenTransferCheckedSigned` (lean-svm `LeanSVM/CPI.lean:95`) as a byte-exact
guarded handler plus a CPI into svm-antt's SPL `TransferChecked`; the three ops share one debit shape
(`coreDebit`), so `debit-moves` / `debit-succeeds` / `debit-frame` are proved once and ops 9/25 and
7 are instances. `src/Linked.antt` (444 lines) proves the linked theorems above (insurance/buffer
withdraw: backward and forward; vault Op 9: backward). `src/ByteLevel.antt` also lifts the local
steps of Deposit, Withdraw and Core ops 9/25 to the serialized input. Concrete evidence: `fx-linked-*` in `src/Abi.antt` run the
TS-built Withdraw through the ported Core and token program on struct-laid-out accounts and check
the destination, Dex vault, market and Dex bytes; `fx-pv-linked-*` do the same for the TS-built
vault Op 9 through Core op 7 (owner's token account, Dex vault, portfolio, Dex).

## Lines

Raw line counts (`wc -l`), comments included on both sides.

**Like for like** — only Lean files that hold a row judged SAME or STRONGER, against everything the
AnTT proofs rest on (svm-antt included in full):

| | Lean | AnTT |
|---|---|---|
| promise proofs | `AbstractInsuranceSpecs` 1107 + `AbstractInsuranceSpecsModel` 687 + `PromiseInsuranceLp` 277 + the share-pool theorems of `InsuranceModule.lean` 81 + `pvCancel_requires_owner_signer` 16 = **2168** | `Ins/Promises` 386 + `Vault/Promises` 182 + `SharePool` 46 = **614** |
| generic library the proofs rest on | lean-svm: not counted (333k lines in all; `Verify/World.lean` alone 1997, `SplTokenSpecs` 5219, `TxCommitFrame` 852) | svm-antt **920** (all of it, runtime model included) |
| **total** | **2168** (+ lean-svm) | **1534** |

So ≈1.4× fewer lines like for like *before* lean-svm is counted, for more stated promises (the NEW
and STRONGER rows) — but at the model level only. Most of the Lean text is symbolic execution of the
compiled handler over memory, which the AnTT proofs skip because they start from a hand-transcribed
functional model. Lean files whose rows are WEAKER or NOT PORTED here are left out above:
`PromiseInsBufWithdrawFwd` 767, `PromiseInsBufDelayedExitFwd` 474, `PromiseVaultDelayedExitFwd` 1013,
`PromiseVaultLp` 280, `AbstractInsuranceSpecsTrace` 104, `PromiseDelayedExitFwdKit` 12, and the vault
share-pool theorems 323 (2 of 11 ported) — 2973 lines.

**Models**:

| | Lean | AnTT |
|---|---|---|
| handler code ported (Ins ops 1–5 + dispatch; Vault ops 5/6/9 + helpers, offsets, error codes) | `InsuranceModule.lean` 872 (incl. ~80 lines of theorems and InitPool, not ported) + ≈453 of `PercolatorVault.lean` ≈ **1325** | `Ins/Module` 358 + `Ins/Layout` 106 + `Vault/Module` 230 + `Vault/Layout` 92 + `Core` 55 + `Errors` 49 + stubs = **898** |
| ABI fixtures | — | `Abi.antt` 349 (generated) |
