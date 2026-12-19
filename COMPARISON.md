Written in **AnTT** (the proof assistant from [anthropics/rattle](https://github.com/anthropics/rattle)); no Rattle-language code; sBPF compiler track: [svm-antt](https://github.com/aeyakovenko/svm-antt) `src/Sbf`.

**Upstream tracked (2026-12-19):** percolator-lean origin/main `e0db2ac` (lean-svm `122d89f`). Ported from
`f216be7`; the handler changes since then, all ABI-compatible, are checked: `dae6a4c` (#234 Ins market-header
guard: ported), and the Query/RecordAction refactor of op 14, Ins RequestWithdraw and CancelWithdraw (same
requires in the same order, same writes: nothing to port). ABI fixtures: `tools/ts_ix.json` regenerated from
percolator-cli `019a590`, unchanged; error codes 510-517 (Ins and Vault tables) match.

**Runtime divergences (svm-antt docs/RUNTIME.md, antt-rt):** D1 (rent minimum, live Rent sysvar 2575/byte) and
D10 (p-token error codes) applied in svm-antt 055cf48; D2/D3 (rent_epoch, SIMD-0449 input tail) pending with
antt-sbf (they change `Serial.image`). D4: every `loads` guard here reads an account the reading program cannot
change, so `AccountDataTooSmall` is the mainnet code at each. D5 (end-of-transaction rent check, not modeled by
`Trace.Step`): the liveness theorems' transactions never lower a writable account's lamports except
CloseReceipt (to 0) and never resize one, so mainnet's rent-state rule (SIMD-0392) admits them (argued, not
proved); a liveness proof that creates or funds an account will use `Runtime.Tx.run`.

# Lean ↔ AnTT comparison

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
  Lean side is then only SBF code + compiler certificate, which this AnTT port does not have yet (the sBPF compiler track is in svm-antt `src/Sbf`). The verdict column judges the **statement** (what is promised, and
  under which premises); the level column says what it is about.
* Lean premises that only exist because Lean models memory (`StackRoom`, `hSpLo/hSpHi`, `inAccMem`,
  `spansDisjoint`, `InsDepositLayoutOk`, `LiquidityLayout`) are **not modeled** here. They are not
  counted as discharged and do not make a row STRONGER.

Verdicts: **STRONGER** = the AnTT statement implies the Lean one's user-facing content and either
says more or needs fewer non-memory premises; **SAME**; **WEAKER** = the AnTT statement says less
or assumes more; **NEW** = no Lean theorem states it; **NOT PORTED**.

## Scope: TRACE vs STEP (slice 4) — read this second

**Owner's rule:** every user promise is a TRACE theorem: it holds at every state reachable from genesis
by **any finite sequence of any transactions of any programs**, sent by any signers (adversaries
included), at any slots. A theorem about one handler run is a STEP lemma and **counts as not done**
for a user promise. The `Scope` column in the tables below marks each row. All rows from slices 1–3 are STEP.

**The trace model** (svm-antt `src/Trace.antt`, proved once for every app):

* `St = {db, slot}`. A `Step` is one **transaction**: a list of instructions run in order on
  uncommitted state, then committed once with the Agave reaping of zero-lamport writable accounts. The
  slot never goes back.
* An instruction of a **registry** program (here: InsuranceModule, PercolatorVault, Core) runs its
  modeled handler. Any other instruction — System, SPL Token, any adversarial program, including chains of
  CPIs among them and CPIs into registry programs, which appear as separate registry instructions in the
  same transaction — is **foreign**. A foreign instruction may do anything the runtime allows (`ForeignOk`):
  an account owned by a registry program keeps its data and owner and loses no lamports, and an account that
  becomes owned by a registry program arrives with zeroed data.
* Every instruction changes only accounts it received as writable (`Frame`, Agave's check).
* Top-level signers are anyone except a PDA of a registry program (`signersOk`).
* `Reach w g d`: `d` is reachable from `g` by finitely many steps.

**Named trust assumptions** (inside the model, never theorem premises):

1. The runtime is the svm-antt model: the Agave account rules (`ForeignOk`, `Frame`, CPI rules),
   reaping, and "PDAs are off-curve" (`signersOk`).
2. `SplSpec`, on every foreign instruction. An **initialized 165-byte token account** (state ≠ 0) may lose
   tokens or lamports, change its owner, delegate or close authority, be resized, be de-initialized, or
   leave the token program only with the authority of its owner, its delegate or its close authority. Each
   of these may be a signer, the PDA of a foreign program, or a token multisig (whose signer set is
   arbitrary). A freeze (state 1 to 2, by the mint's freeze authority) is allowed without them. No
   instruction changes an initialized account's mint field (`tokSafe` pins `T_mint`).

   Mints, multisigs and uninitialized accounts are not covered. Earlier versions were false for real SPL in
   two ways, both caught in review and fixed:
   * `MintTo` changes a mint's supply under the mint authority, at bytes the token-account layout reads as
     its owner field.
   * `InitializeAccount` writes an uninitialized account's owner field with no signature.

   The INV-2 vault is an initialized 165-byte account (`VaultFacts` pins state ≠ 0).
3. Not used yet: the oracle push is the Pyth value; keeper and user liveness.
4. **Loads past `data_len` fault** (mainnet SIMD-0460 + account-data direct mapping; percolator-lean
   #234). `rd` / `fld` are total (0 past the end), so each handler model lists every load the program makes
   before any size require on that account as an svm-antt `Account.loads` guard
   (`ACCOUNT_DATA_TOO_SMALL`). The model then fails exactly where the program faults. Which loads need a
   guard is a modelling obligation, checked by hand against the Lean source. The TCB track will check it
   against the binary. Guards today:
   * Ins Withdraw / RequestWithdraw: the market's magic and marketId, read only once the market's owner
     and size test passed (`mktLoads`).
   * Vault Op 9: the Dex's quoteMint and the vault portfolio's totalIm.
   * Every other ported handler requires the size of each account before it reads it.

   **#234 (closed market faulted Ins Withdraw / RequestWithdraw): fixed upstream in percolator-lean
   dae6a4c (`marketCash` tests the header before any load) and ported here.** `closed-market-no-load`:
   against a market shorter than its size (closed, reaped) the test makes no load, the market reads as
   dead, the withdrawal pays 0 and burns (`withdraw-dead-market`) so the receipt can close, and a request
   snapshots a zero cap (`request-dead-market`). The earlier fault theorems (against f216be7) are retired.
   * Their NAV is 0 at that point, since the close requires insurance = fronted = buffer = 0. The loss is
     the receipt rent, not principal.
   * `ins-exit-trace` is unaffected: its exit (`LpExit.mkt`) is from a live market.
   * Op 19 is not ported yet, so no ported op shrinks a market in this world today.

**Proved once, generic (svm-antt Trace):**

* `inv-trace` — an inductive invariant holds along every trace.
* `guarded-trace` — a per-account invariant guarded by a registry program, kept by that program's steps,
  holds along every trace. Foreign instructions, reaping and other programs' own-data steps keep it for free.
* `rel-trace` — the same for whole-database (relational) invariants.

Supporting lemmas:

* `step-keeps-own` / `step-others` — a handler step that writes only its own data and lowers only its own
  lamports leaves every other account as it was.
* `invoke-keeps`, `invoke-tc-shape`, `tc-shape` — the token transfer's effect at every account.
* `pda-token-safe` — a token account whose authority is a registry PDA, with no delegate, is never debited,
  re-owned or delegated by any foreign instruction.

| Promise | AnTT TRACE theorem | Statement | Premises (slop audit) | Scope |
|---|---|---|---|---|
| Core conservation (Lean `core_five_bucket_conservation`, PromiseCoreConservation; Lean: Dex-local, per handler) | `dex-conservation-trace` (src/Global.antt) | INV-1: for every Dex at every reachable state, `vaultBalance = totalCapital + totalInsurance + totalResidual + totalRewards + totalBuffer` | Inv at genesis; `Reach` | **TRACE** (from any Inv state, partial registry; non-vacuity in NonVacuity.antt) |
| Vault backing (no Lean counterpart) | `backing-trace` (src/Solvency.antt) | INV-2: for every Dex at every reachable state, `vaultBalance ≤` the SPL balance of its vault. The vault is a classic 165-byte SPL account whose authority is itself, a PDA of a deployed program, with no delegate and no close authority, and it stays funded. No two Dexes share a vault | Inv at genesis; `Reach` | **TRACE** (from any Inv state, partial registry; non-vacuity in NonVacuity.antt) |

| Dex totals bound their parts (no Lean counterpart as a trace invariant; Lean: per-handler bucket updates) | `buckets-trace` (src/Buckets.antt) | INV-3: for every Dex at every reachable state, and every duplicate-free set of its markets (portfolios), the set's insurance / buffer sum is ≤ the Dex's `totalInsurance` / `totalBuffer`, and its capital **plus locked margin** sum (`capVal`: `F_cap + F_lockedMm`, what Core's `totalCapital` tracks once margin locking is ported) is ≤ `totalCapital`. Each bucket is a value of the state's bytes (`InvB … fv`), so multi-field buckets need no new machinery. So a market's or portfolio's cash never exceeds its Dex total, and a Core debit of it is never refused for the total. This is the base of TRACE liveness. | Inv at genesis; `Reach` | **TRACE** (from any Inv state, partial registry; non-vacuity in NonVacuity.antt) |
| Insurance / buffer LP receipt is the owner's alone (owner rule F4/F5 SAFE, **receipt bytes**; Lean: per-handler signer requires only) | `ins-receipt-trace` (src/Receipts.antt; per step: ins-receipt-safe, STEP) | From **any** state `g`, along **any** trace to **any** later `d`: a live InsuranceModule receipt is byte-for-byte what it was at `g` (shares, queue, pool and owner binding) and has no fewer lamports, unless **some** instruction of the trace was an InsuranceModule instruction **on that receipt** (its account 0 or 1) signed by the owner the receipt records (`reachHas`). No other program, signer or third-party CPI can change it. Generic piece: svm-antt `watch-reach` (any preorder `R` that never lowers lamports, lifted over `Reach`). The value behind the receipt is `market-cash-trace` (below): the market's cash falls only by its auth's Core op 9 / 25. | pre-state facts at `g` (the receipt is live and funded); the `Reach` | **TRACE** (partial registry; non-vacuity `nv-rec-trace`) |
| **Queued exit is bounded by the request's snapshot** (owner rule F4/F5 SAFE; Lean: the named interleavings — others' deposits between request and settle, re-created market keys, same-slot bundling — have no theorem, #134/#200 S01) | `ins-queue-trace` (src/Queue.antt) | From **any** state `g` with a live receipt `r`, along **any** trace to **any** `d` (other users' deposits, withdrawals, NAV moves, market re-creation, third-party CPIs, any slots, **any position inside a transaction**): `r` is unchanged at `d`, or the **first** instruction that changed it was an InsuranceModule instruction on `r` signed by its owner, run while `r` was still as at `g` (`QFirst`). If that instruction is a delay-pool withdrawal of `r`, it is matured, burns at most the pending shares, and pays at most `capLimit` of the queue **snapshotted in `r` at `g`**. Generic piece: svm-antt `WatchR` now records each instruction with the state it ran on and its result, so the bound is stated per instruction, not per committed state. | pre-state facts at `g` (the receipt is live and funded); the `Reach` | **TRACE** (non-vacuity `nv-queue` on `reachG1`; `nv-queue-bound` computes the bound for the LP's withdrawal one transaction later) |

| Vault LP receipt is the owner's alone (owner rule F3 SAFE, **receipt bytes, and exactly what a settle does to them**; Lean: per-handler requires only) | `vault-receipt-trace` (src/Queue.antt; per step: vault-receipt-safe, STEP) | From **any** state `g`, along **any** trace to **any** `d`: a live PercolatorVault receipt `r` is byte-for-byte as at `g` with no fewer lamports, or the **first** instruction that changed it was a PercolatorVault instruction on `r`, run while `r` was still as at `g` (`VFirst`), that is either signed by the owner `r` records or the permissionless Op 9 settle. **That settle** (when its Core account is not the vault program itself, `key ix 10 ≢ ix.prog`) was matured against `g`'s queue, paid at most `g`'s snapshotted cap (for the NAV the scan returned) into a token account whose owner field is `r`'s owner, and cleared the queue. It also states what that settle **left in the receipt** (`settle-residual`): if shares remain, exactly `g`'s queued burn is gone and the owner and vault bindings are kept (so the theorem re-applies from the post-settle state); if none remain, the receipt is closed (tombstone magic); account 2 of that settle is the recorded owner (the rent destination; the lamports fact itself is not yet stated). | pre-state facts (the receipt is live and funded); the `Reach` | **TRACE** (partial registry; non-vacuity `nv-vrec-trace`; `nv-settle-first` computes the settle branch through the world at the `fx-pv-linked` state) |
| **Portfolio capital is the owner's alone** (owner rule F1 SAFE, cross portfolio; Lean: per-handler signer requires only) | `capital-trace` (src/Capital.antt) | From **any** state `g`, along **any** trace to **any** `d` (any programs, signers, slots, third-party CPIs): a Core portfolio `r` keeps its owner program, size, magic, recorded owner and pinned matcher context, and its **capital + locked margin** (`capVal`, what the Dex's totalCapital counts) and lamports never fall (`CapR`). Exceptions (`CapX`, the first one to happen; until then all of the above held, `CapFirst`): (a) a Core op 7 (WithdrawCollateral) of `r`, itself or through a module CPI, by an instruction its recorded owner signed or run by the program whose PDA that owner is (`OwnerAct`); (a') a Core op 12 Liquidate whose takeover goes into `r` (its account 7), by an instruction `r`'s recorded owner signed (the liquidator's own settle may realize its loss); (a'') a Core op 11 Trade with `r` as one of its two sides, which both sides' recorded owners sign (settled losses, the spread and the trade fee may lower it), or a Core op 23 TradeWithMatcher with `r` as the taker, which its recorded owner signs; (a''') a Core op 23 with `r` as the LP (its account 3), only when `r`'s pinned matcher context (offset 112, nonzero) is the instruction's account 5 (`Op23L`, on the instruction's own pre-state when the instruction is the op 23; through a module CPI on the CPI-time state, which the escape quantifies, and no ported module issues an op 23 CPI): the LP's standing consent to that matcher's quotes. `CapR` now also keeps the pinned field (offset 112; every chain step's `keep` states it), and the op-23 LP escape through a module CPI carries the field's link to `g` — so (corollary `unpinned-not-lp`) a portfolio whose field is 0 at `g` (it never pinned a matcher) is never first lowered as an op-23 LP; (b) a Core op 10 RefreshLeg or op 13 ClearDeadLeg of one of `r`'s legs (permissionless; it settles that leg's realized loss into the market); (b') a Core op 12 Liquidate of `r` as the victim (its account 2; permissionless), and only under the protocol's rule (`LiqOk`, carried by the escape; checked on the instruction's own pre-state when the instruction is the liquidation; through a module CPI only on the CPI-time state, which the escape quantifies, and no ported module issues an op 12 CPI): once the leg is settled to the current k index, it was bankrupt or free capital + the leg's lock + its PnL was below the leg's maintenance margin; and the fee is ≤ liqFeeBps of the closed notional at the mark and ≤ capital + lock. Weakness: the two fee bounds hold by the fee's definition (`min(maxFee, avail)`); the escape does not yet bound how far `capVal` fell by the settled loss + fee. (b) and (b') are protocol rules; (b)'s bound by the leg's k-index loss is still to do. Corollary `cap-pda-only`: for a portfolio owned by a registry program's PDA, the lowering instruction is that program's, or a refresh or a liquidation of it. **Scope:** the ported Core ops (6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 23, 24, 25). | pre-state facts at `g` (Core owns `r`, it is portfolio-sized, it is funded); the `Reach` | **TRACE** (ported Core ops; non-vacuity `nv-capital`, `nv-capital-owner`) |
| **Market insurance is its auth's alone** (owner rule F4 SAFE, insurance on its own) | `market-ins-trace` (src/MarketIns.antt) | From **any** state `g`, along **any** trace to **any** `d`: a Core market `r` keeps its owner program, size, magic and insurance auth, and its **insurance + fronted** and lamports never fall (`MktI`). Exceptions (`MkiX`): a Core op 9 on `r`, itself or through a module CPI, that the insurance auth recorded at `g` signed or is the PDA of the instruction's program; or a resolve of / claim on `r` (op 16 / 17). A buffer withdrawal (op 25), a bankruptcy liquidation (op 12 mode 0, which charges only the buffer) and a dead-leg clear (op 13, likewise) are **not** escapes: the liquidation chain carries "insurance + fronted kept" for every step. Corollary `mki-ins-only`: when the insurance auth is an InsuranceModule PDA, the lowering instruction is an InsuranceModule instruction or a resolve / claim. | pre-state facts at `g`; the `Reach` | **TRACE** (non-vacuity `nv-market-ins`) |
| **Market bookkeeping: OI ≤ raw basis and notional ≤ MAX_MKT_NOTIONAL on each side, and both sides' OI equal while ACTIVE** (needed for F1 EXIT: a close's `oi − qty ≤ raw − red` require, and the sync's margin rows; Lean: the handler requires only) | `market-oi-trace` (src/MarketOi.antt) | From **any** state `g`, along **any** trace to **any** `d`: a funded Core market `r` keeps its owner program, size and magic, and if each side had OI ≤ raw basis and OI·mark ≤ 1e23 at `g`, each side still has (`MktO`). **No escapes.** The notional half: op 4's oiLimitExceeded row bounds max(OI)·newMark (`oracle-oir`), the open's bounds the new OI at the mark (`openv-oir`), every other write keeps the mark and only lowers OI (`oir-dn`); fixture `MargOvFx` shows a state outside it (`mov-out`) where a refresh overflows. Every chain step carries it (`SP.oiR`): the open and the close check it, the liquidation's wind-down close keeps it by `wd-room` (⌊rc·oi/r⌋ ≥ oi + rc − r, `floor-room`) and the ADL haircut by its own require (`adl-oir`); resolve, claims, refreshes, syncs, fees and the cash ops do not write it. With `red-room`, a close of qty ≤ cap never fails the `oi − qty ≤ raw − red` require. Leg raw ≤ market raw (the other half) is `leg-trace` (next row). | pre-state facts at `g` (Core owns `r`, it is market-sized, it is funded); the `Reach` | **TRACE** (non-vacuity `nv-market-oi`) |
| **Market-wide leg accounting: Σ legs' raw basis ≤ market raw per side; open legs ≤ activeLegs** (the market totals a close / ADL / wind-down debits are never short of what the legs hold; Lean at ef1d4c6 takes `L.rawBasis ≤ rawOf L M` as a premise of its forward lemmas, PromiseCoreKernelFwd.lean:517, :621) | `leg-trace` (src/LegTrace.antt) | From **any** state where `LegW` holds, along **any** trace (any programs, signers, slots, third-party CPIs, reaping): at every Core market M (Core-owned, sized, magic), for **any** duplicate-free set of Core portfolios, the raw basis of their long legs on M ≤ M's raw long (224), of their short legs ≤ raw short (232), and their open legs (side ≠ 0) ≤ activeLegs (288); for **covering** lists (every Core portfolio holding raw on M is in the list) the raw sums are **equal** to 224 / 232 (`leg-exact-trace`, src/LegRev.antt, the reverse direction through every op); every Core portfolio stays funded (`LamInv`, so no reap removes one); no flat slot holds raw basis, no open slot is empty (raw 0 → side 0: every credit adds positive raw — the open's close-cap require, the hand-off's `redOf` ≥ 1, the takeover's `rawClose` > 0), and every side byte is 0/1/2 (`Flat`); every market key fits 32 bytes (`KB`); every Core portfolio's header lock (offset 16) is the sum of its in-use slots' locks (`LockInv`, src/LockSum.antt: the settle, the sync and the liquidation fee move a slot's lock and the header lock together, an alloc opens a slot with lock 0, every free needs lock 0) — what the settle's `lockDeb ≤ tl` and the sync's `rel ≤ tl` requires rely on. **No escapes.** Per op: the close / open / hand-off / netted trade (`close-op2`, `open-op2`, `hand-op2`, `net-all`), op 23's legs (`match-w`), the liquidation's takeover or ADL / wind-down close (`liq-all`) net out per market (`Op2` / `Op1`: what the legs gain the total gains first, what the total loses the legs lose); refresh, claim, resolve, wind-down, oracle update and the cash ops move no counted field (`Same`); foreign code, token CPIs and the other programs' handlers keep every Core account's bytes (`ck-w`). No op creates a market or portfolio in the ported world, so every step makes none (`Back`); when a creation op is ported, `Back` becomes "a new market / portfolio enters zeroed". | `LegW` at `g` (the global invariant); the `Reach` | **TRACE** (non-vacuity `nv-leg-trace`: a long leg holding all of its market's raw long and its one open leg = activeLegs, along op 4 then op 10) |
| **Fronted debt is bounded: (tp + fronted)·D + kL·rawL + kS·rawS ≤ (rp + U)·D + Σ raw·entry while not RESOLVED** (Lean's FrontedDebtInv over the legs, S08; U = U0 + the history's uncovered op-12 / op-13 shortfalls + its u64 loss saturation) | `frontedDebtInv-unc-trace` (src/Showcase/DebtTrace.antt; non-vacuity: nv-fdi-trace in src/Showcase/DebtFx.antt) | From **any** state `g` with the bundle (LegW, r a funded Core market with OiR, the gated FDI at U), along **any** trace to **any** `d`: the bundle holds with allowance U + reachUnc + reachSat. Every Core op (23/10/11/12 raise U on their own market from their own pre-state; every other op, module CPI, foreign program and reap keeps it). Disclosed: op 13 is outside the world's dispatch; non-vacuity witnesses: a flat genesis through op 4, and an op-23 open that leaves a long / short pair (nv-fdi-open). Companion: every resolve runs with fronted ≤ the allowance (`resolve-fronted-trace`, src/Showcase/DebtTrace.antt). | **TRACE** |
| **Market insurance / buffer cash is its auths' alone** (owner rule F4/F5 SAFE, the value behind LP receipts; Lean: per-handler auth requires only) | `market-cash-trace` (src/MarketCash.antt) | From **any** state `g`, along **any** trace to **any** `d`: a Core market `r` keeps its owner program, size, magic, insurance auth and buffer auth, and its **insurance + fronted** (`insFronted`: what a refresh's fronting moves out of insurance and a loser's repay moves back), buffer cash and lamports never fall (`MktR`). Exceptions (`MktX`): (a) an instruction that made a Core op 9 / 25 on `r`, itself or through a module CPI, whose bucket auth (as recorded in `r` at `g`) signed that instruction or is the PDA of its program (`AuthAct`); (b) a Core op 16 ResolveMarket of `r` or op 17 ClaimResolved on it (permissionless; `ResOn`), whose sweep writes off `insFronted` and moves the balances of a bucket that has no auth; or a mode-0 (bankruptcy) Core op 12 Liquidate or a Core op 13 ClearDeadLeg on `r`, whose shortfall is charged to `r`'s buffer. That escape covers the whole relation; the insurance-only promise `market-ins-trace` (row above) has no liquidation escape. Until then, all of the above held (`MktFirst`). Corollary `mkt-ins-only`: when both auths recorded at `g` are InsuranceModule PDAs (as for an LP's pool), the escaping instruction **is** an InsuranceModule instruction, or a resolve of / claim on that market. The escape carries the instruction's `signersOk`, so an auth that is a registry PDA cannot have signed it at top level. Generic pieces: `core-elim` now carries ops 9/25's auth signature and opcode (`msig`); the same `WatchR` / `sigOk-mem` pattern as `capital-trace`. | pre-state facts at `g` (Core owns `r`, it is market-sized, it is funded); the `Reach` | **TRACE** (ported Core ops incl. op 10; non-vacuity `nv-market` across the Op 8 deposit trace) |
| **Insurance / buffer LP can always exit** (owner rule F4/F5 EXIT; Lean S01/S02: forward existence LOST in #200) | `ins-exit-trace` (src/Exit.antt) | From **every reachable state**, i.e. after any transactions of any programs, signers and third-party callees, starting from a genesis satisfying INV-1/2/3. An LP whose own facts hold on the current state has a transaction it signs that **succeeds through the world** and pays **exactly** the module's payout into its destination. Core's and the token program's requires are **derived**, not assumed: payout ≤ market cash (module rule) ≤ Dex bucket total (INV-3) ≤ vaultBalance (INV-1) ≤ vault SPL balance (INV-2), and the vault's owner, size, authority and init come from INV-2. | Inv at genesis; `Reach`; `LpExit` (pinned record of the LP's pre-state facts, see below) | **TRACE** (liveness; partial registry) |
| **A flat portfolio's owner can always withdraw** (owner rules F1/F6 EXIT, after the positions are closed; Lean: `flat_cash_unconditional_exit` (PromiseCoreFlatExit) is a FULL exit at the abstract CoreWorld level; `withdraw_runs` (PromiseCoreFlatWithdrawFwd) is one compiled handler run, not a trace theorem) | `collateral-exit-trace` (src/CoreExit.antt) | From **every reachable state** (after any transactions of any programs, signers and third-party callees), a portfolio owner whose own facts hold on the current state (`CollExit`: the instruction, the portfolio flat, bound to the Dex and recording the signer as owner, free capital ≥ amount and initial margin after it, the quote mint, the destination) has a transaction they sign that **succeeds through the world** and pays **exactly** the amount into their destination. This pays a requested amount up to free capital, not the full entitlement (capital + locked margin + pending PnL): the margin fact (`CollExit.margin`) stays a premise until an invariant ties the header totals to the leg sums. Core's Dex requires (amount ≤ capital ≤ totalCapital ≤ vaultBalance) come from INV-3 and INV-1; the vault's token requires (owner, authority, size, mint, amount ≥ vaultBalance) come from INV-2. The ported leg loop (`legsFresh`) runs no checks on a flat portfolio, so the unported per-leg market check never runs. | `CollExit` (classified field by field in slop_check; IRREDUCIBLE: vault and destination not frozen); Inv at genesis; `Reach` | **TRACE** liveness (non-vacuity `nv-coll-exit`: a funded genesis with a user portfolio, withdrawing 40) |
| Insurance / buffer LP exit, forward success (owner rule F4/F5 EXIT; Lean `paying_withdraw` / `linked_withdraw` need mid-run `AtCore`/`CoreCaller`/`DebitInputs`, #228/#230) | `ins-withdraw-live` (src/Liveness.antt) | From **any** state, if the withdrawal's requires hold on it, the LP's signed transaction **succeeds through the world** (any third-party programs, any PDA classification) as a real `Step`. It pays **exactly** the module's payout into the destination token account. | pre-state requires: the module's, plus **Core's and SPL's**. Those last two amount to "the simulation succeeds", so this is **not yet** the owner's liveness. | STEP (forward success lifted to one `Step`) |
| Vault LP exit, forward success (owner rule F3 EXIT; no Lean counterpart for Op 9 forward existence) | `settle-succeeds-any` (src/VaultLive.antt) | **Handler level** (no `world.run`, `Step` or `Frame`; the conclusion states success, and the payment follows from `settle-linked`). The paying Op 9 settle **succeeds** from pre-state facts only: the vault's own requires (both halves), the trail bound, Core's op-7 requires and the token transfer's requires on the **pre** state, the exit gate on the pre state with the payout debited (`exitGateP`), and distinct program ids. Any Core callee that acts as the ported Core op 7 on this CPI. `settle-linked` gives its exact effects. Generic pieces: svm-antt `okAll-intro` (the CPI account check from per-account facts); `debit-moves` now also states that a debit leaves every other 8-byte field of the state account. | pre-state facts, plus three **named unported parts**: the NAV scan's result (`env.settleNav ix db ≡ ok nav`), Core's leg-freshness requires passing on the pre state (inside `wcChecks fresh`), and `FreshLocal` (those requires read only the accounts passed to Core); trail accounts are not the vault, receipt or owner | STEP (non-vacuity `nv-settle` at the generated `fx-pv-linked` state) |

Together: **every token the Dex books (`V = C+I+R+Rew+B`) is in its vault, on every reachable state.**

`ins-withdraw-live` builds the transaction and its `Step` from:

* `withdraw-succeeds-any`: STEP success for any Core callee that acts as the ported Core on the CPI.
* `callee-W`: the world's callee is the ported Core on that CPI.
* `withdraw-eq`: a withdrawal depends on its callee only through that CPI.
* `ins-withdraw-frame`: Agave's writable frame, since every changed account is required writable.
* `withdraw-lam`: no lamports move, so the destination is not reaped.

`ins-exit-trace`'s premise `LpExit` is a record of facts on the current state, pinned by `slop_check`.

* **The LP's own:**
  * the instruction it builds (program, Core id, token program, opcode, slot, signers; the pool signs only as
    its own PDA);
  * its receipt's and pool's requires (`withdrawChecks`, `payChecks`, payout > 0);
  * its pool's binding: the market is a Core market of the Dex, and the market's auth is the pool;
  * the quote mint and Dex vault keys, the mint account, and its destination token account.
* **IRREDUCIBLE** (outside the LP's control, guarded by no deployed program):
  * `vaultState` and `dstState` (the Dex vault and the LP's destination are not frozen: the USDC freeze
    authority can freeze either). These are the only ones, and both come from the same freeze authority.

  An earlier `vaultMint` premise ("the vault holds the quote mint") was a model gap, not a real
  irreducible: `tokSafe` now pins `T_mint`, and INV-2 (`Backed`) carries "the vault's mint = the Dex's
  `quoteMint`" across every step, so the exit derives it.

`ins-withdraw-live` (below) is the STEP lemma it rests on.

**Non-vacuity** (`nv-exit`, all computed). The generated `fx-linked` state now conserves: `gen_abi.py` sets
`totalCapital` so that V = C + I. On it:

* INV-1/2/3 hold (`G-inv1/2/3`);
* every `LpExit` field holds for the LP's withdrawal (`G-lp`), including the irreducible one;
* `ins-exit-trace` applies and yields a `Step` that pays exactly `wPay` (`nv-exit` at `stG`; `nv-exit1` one
  transaction later, along `reachG1`, so INV-1/2/3 are carried by the trace theorems). The transaction in
  `reachG1` is an empty one. A fixture with another user's deposit before the exit is still to do.

**Earlier plan for TRACE liveness (done as above):** `Reach` + Inv + receipt-level facts ⊢ ∃ ix. The premises split three
ways:

* **Keep as the LP's facts:** the module's requires, the instruction shape, and the destination account.
* **Discharge from the `Ids` / `tokProgOk` facts:** the key distinctness premises.
* **Derive from the invariant:**
  * `amount ≤ vaultBalance` from INV-1;
  * `amount ≤` vault SPL, plus the vault's owner, size and authority, from INV-2;
  * a new pool clause: dex and market are Core's, `M_dex` matches, the market's auth is the pool key, and
    the pool key is an Ins PDA (this also gives `sigOk`);
  * a new clause: market cash ≤ the Dex bucket total.
* **Report as irreducible:** the token accounts' `T_state` (a freeze breaks the transfer requires; `tokSafe`
  does not pin it) and the mint's initialized/decimals fields (`SplSpec` says nothing about mints).

Non-vacuity: the `fx-linked-*` fixtures satisfy these requires at STEP level, but they run `coreProgram`
directly, not `world.run`. **To do:** a world-level fixture with a pool in the NonVacuity genesis.

**Irreducible premises reported (for the EXIT theorems still to come):**

* The vault Op 9 settle (`settle-succeeds-any`, STEP) also depends on the unported NAV scan (`VaultEnv.settleNav`) and on Core op 7's
  leg-freshness requires, now fully ported: the leg loop (`legsFresh`: refresh slot, lock and bankrupt mark of
  every open leg) and the per-leg live-market check (`verifyLegMktFresh` as `CoreLiq.legMktFresh`, against the
  trailing accounts; op 7 uses `Global.legMktC`). A flat portfolio passes with no requires.
* The quote mint's freeze authority (USDC has one) can freeze the Dex vault or a user's token account and
  block every exit. It is not on the owner's trust list.

`ins-receipt-safe` rests on these generic pieces:

* svm-antt `watch-step`: watches one account across any transaction. Either every instruction kept it, or
  some instruction satisfied `A`, and reaping cannot take a funded account.
* `core-others`: every ported Core op changes only Core- and token-owned accounts.
* `callee-own` / `callee-other`: module CPIs, to Core or to any third party, keep other programs' accounts.
* Per-op `touch-*` lemmas: an InsuranceModule op writes a live receipt only with its owner's signature.
  This holds for deposit, withdraw, request, cancel and close. A fresh all-zero receipt is not live.

Its non-vacuity is shown in `nv-rec`/`nv-rec-safe`: a live user receipt in the funded genesis, and the theorem
applied to the deposit step.

**FINDING (conservation line).** `V == SPL` is **not** a trace invariant, and Lean's five-bucket
conservation is Dex-local too. Anyone can SPL-transfer tokens **into** a Dex vault (a donation), which
gives `SPL > V` with nothing lost. The monitor's `conservation()` (`ok = V === SPL && SPL === sum`) would
then report FAIL. The invariant that holds over all sequences is `V == C+I+R+Rew+B ≤ SPL`, i.e. INV-1 + INV-2.

**Partial registry (why "from any Inv state, partial registry").** Core is ported for its cash ops:

* 6 DepositCollateral, 7 WithdrawCollateral;
* 8 DepositInsurance, 9 WithdrawInsurance;
* 24 DepositBuffer, 25 WithdrawBuffer.

So deposits credit a Dex and its vault (INV-1 `credit-keeps`; INV-2 `Credits` / `credit-move`), withdrawals
debit them (`Moves` / `debit-move`), and Ins Deposit now reaches Core op 8/24. Not modeled, so the theorems
say nothing about traces that use them:

* the other Core ops: InitDex/CreateMarket/InitPortfolio, trade, refresh/settle, liquidation, ADL, resolve
  and the rest, which are rejected in the model.
* Ins InitPool.
* Vault ops other than 5/6/9.
* Token-2022 transfers: Core's transfer CPI runs the classic model; INV-2 pins the vault to classic SPL.

Because InitDex/InitPool are not ported, the genesis state is any state that satisfies the invariant
(premise class (b)).

**Non-vacuity** (`src/NonVacuity.antt`, all computed):

* A concrete genesis with a funded Dex (V = I = 100), its market, a user token account and the vault
  satisfies both premises (`nv-inv1`, `nv-inv2`).
* A real one-transaction trace runs **through the world**: a user-signed Core op 8 deposit of 30
  (`nv-reach`, using `nv-run` and the Agave writable frame `nv-frame`).
* That trace moves the user's tokens to the vault and books them to the market, the Dex total and
  vaultBalance (`nv-moved`).
* Both TRACE theorems apply to it (`nv-trace-inv1/2`).
* Mutation check: a deposit of 60, more than the user holds, makes `nv-err`/`nv-run` fail.
* InsuranceModule ops through `world.run`, on the generated `fx-linked` state (Ins id 100, Core id 102):
  * an LP **Withdraw** succeeds and pays exactly `wPay` (`nv-ins-withdraw`). This exercises `coreCallee`,
    `sigOk`, Core op 9 through `coreRun`, and the token CPI; it is the owner-signed branch of
    `ins-receipt-safe` and the liveness witness.
  * the same withdrawal **without the owner's signature** is refused with `missingRequiredSignature`
    (`nv-ins-withdraw-unsigned`).
  * an Ins **Deposit** of 100 succeeds through the module's CPI into Core op 8, and the vault gains exactly
    100 (`nv-ins-deposit`). So the Deposit row is no longer vacuous.

**Third-party CPI callees are modeled, as leaves.** A CPI from Ins/Vault goes to Core when addressed to Core.
Otherwise it goes to **any** program `P.fc` (∀-quantified in `Params`), via svm-antt `foreignCallee`. **Not
modeled:** a third-party callee that itself calls back into a registry program (Ins → fake percProg → Core,
with the pool PDA's signature forwarded). `fChk` rejects any callee result that changes a registry-owned
account, so such nested paths are excluded from the traces, though Agave allows them. **The same holds for
Core op 23's matcher:** a matcher that CPIs into the InsuranceModule or the PercolatorVault (neither is on
the call stack) and runs one of their own-data ops with its own PDA's signature is excluded; "ANY
third-party matcher" means any matcher whose whole call tree leaves registry-owned accounts unchanged.
Its result stands only if the runtime's checks pass:

* Agave's signer rule: a program signs a CPI only with keys that signed its own instruction or with its
  own PDAs (`sigOk w me outer ss`; the module's instruction signers are threaded into `coreCallee`).
  Until 12-18 the model let a module sign with any key that was not another registry program's PDA. That
  over-approximation was sound for the safety rows but too weak for owner-signature promises. Two
  fixtures relied on it and now use PDAs: the pool in `P1` and the vault portfolio owner in `P3`.
* The Agave account rules and the SPL spec, at every account it was passed (`fChk`).

`foreign-callee-ok` proves such a callee obeys exactly what a top-level foreign instruction obeys, with the
CPI's signers. These traces are real: Lean `InitPool` (InsuranceModule.lean:436-473) accepts any
`percProg` that owns the given market and dex, and the CPI carries the pool PDA's signature.

**Slop audit (tools/slop_check.py, run on every TRACE row; exit 0).** The script also:

* Pins (sha256) the text of every trust-carrying declaration of the svm-antt trace model:
  `World`, `ForeignOk`, `SplSpec`, `tokSafe`, `authBy`, `Frame`, `Tx`, `Step`, `Reach`, `sigOk`, `fChk`,
  `foreignCallee`, and the rest. A change to what a foreign program, the SPL program, a signer, a
  transaction or a third-party callee may do fails the check until it is re-audited and re-pinned.
* Fails on any `axiom` / `postulate` or `?hole` in either repo.
* Fails on any TRACE row of this file that names a theorem not listed in `tools/promises.txt`.

* Every premise is (a) a pre-state fact at the trace's start or at the LP's own state, (b) the invariant
  at genesis, or (c) the trace premise `Reach`. Per-instruction facts (such as "this withdrawal
  succeeded") appear only inside conclusions (`QFirst`), never as premises. No mid-run or post-state
  premise, no "callee succeeds", no restated conclusion, no axioms or holes.
* The `∀` parameters are data, and the theorems hold for all of them:
  * `Ids`: the three program ids, with the checkable facts that Ins/Vault are not Core and none of
    them is a token program;
  * `Params`:
    * `env`: the vault NAV scan (any);
    * `isPda`/`pdaOf`: any PDA classification;
    * `fc`: any third-party CPI callee.
* STEP rows with a premise outside the allow-list:
  * `withdraw-delivers` (Ins/Promises) assumes `CorePays` ("the callee pays"). It is superseded by
    `withdraw-linked` / `withdraw-succeeds` (pre-state facts only) and is kept only as a Core-agnostic STEP
    lemma. It is not a promise.
  * The `Clean db` premise of the committed-frame STEP lemmas is a pre-state fact (class (a)).

## Core op 11 Trade, all modes (ported, in the world)

* **Model** (`src/CoreTrade.antt`): stages as for op 12. Mode 0 (open): allocs, both settles, the spread
  (clamped to imBps − mmBps of the mark, a UInt64-wrapping difference as in the source), OI / raw / notional
  limits, each side's trade fee to the market's rewards, the premium EWMA, OI / raw / ADL, credits + syncs,
  `requirePortfolioIm` on both. Mode 1 (bilateral close): settles, close caps and raw reductions, the market
  reduce, debits + syncs, the spread (unclamped for a signed close), the payer's IM check, frees. Modes 2/3
  (hand-off): the seller's leg passes to the buyer (OI untouched), the buyer pays the fee, IM on the buyer and
  on a seller who paid a spread. Mode 4 (netted): a close, then a hand-off of what is left, then an open of
  the rest, each sub-trade the same kernel.
* **Fixtures:** `tools/gen_trade.py` (a sequential port reusing gen_liq's kernels): open at mark / with spread, full close, partial wide close, LONG and SHORT hand-offs, a netted trade (close + hand-off + open); each also through `coreRun`.
* **Post** (`src/CoreTradePost.antt`): every successful trade is a chain of `SP` steps (settles, the market,
  credits / debits, syncs, fees, frees) and one `XP` transfer (the spread, from its payer); the two sides'
  owners signed. Folded into INV-1/2/3, receipts, capital (escape (a'')) and market cash / insurance (no
  escape: a trade keeps every market's insurance + fronted and buffer).

## Core op 23 TradeWithMatcher (ported, in the world)

* **Model** (`src/CoreMatch.antt`): the head (prefix accounts, the taker's owner signs, the LP's pinned
  `matcherCtx` = account 5 and nonzero, `matcherProg` executable and ≠ Core and the context's owner, the
  context ≥ 16 + 16k bytes), `prepMatcherOffersLoop`'s requires on the k ∈ [1, 8] markets (distinct accounts
  and market ids, owned / sized / magic, this Dex, modes 0 / 1 / 4 only, maxQty > 0), the request bytes
  exactly as `reqBuf` (32 + 48k; flags: stale / wind-down, ADL active, same-slot oracle; `imBps − mmBps`
  UInt64-wrapping; padding the handler does not write is 0), ONE zero-signer CPI (context writable; extraAcc
  and the LP portfolio read-only when an extraAcc is given), the header check (magic "MRET", status 0,
  seq = pre-CPI seq + 1 mod 2^64), and per leg `validateMatcherLeg` (0 < exec ≤ MAX_PRICE, 0 < fill ≤
  maxQty, the taker's limit by its buying direction) then the trade kernel of its mode (op 11's), the
  taker long when `takerIsLong ≠ 0`, the spread clamped unless a limit was given. The IM freshness list is
  the k markets then the trailing accounts from 6 + k. **SIMD-0460:** the matcher may shrink its context
  during the CPI, so the header and each leg's read are `loads` guards on the post-CPI state.
* **The matcher callee** (`perc.Global.matcherOf`): what the runtime runs for `matcherProg` with zero
  signers. Any non-deployed program is ANY third-party program (`P.fc`), its result standing only if the
  runtime's checks pass (the same `foreignCallee` as the modules' third-party CPIs). A deployed module runs
  its handler, and both fail on the request (`ins-req-fails`, `vault-req-fails`: tag 2 with 1 or 3 accounts; the
  InsuranceModule's Withdraw needs ≥ 10 accounts; the PercolatorVault model rejects op 2, and its source
  op 2 DepositVault needs ≥ 10 accounts too); Core itself is not re-entered (Agave refuses reentrancy).
  `matcher-facts`: a successful matcher CPI is a third-party step (`ForeignOk`, `SplSpec`) with no signers.
* **Fixtures:** `tools/gen_match.py` (sequential port; the fixture matchers quote mark + bump for maxQty,
  do nothing, or shrink their context): single open, open within a limit, limit missed (130), two-market
  cross (long one, short the other), clamped close (130), wide close (limit given), netted, the `noop.so`
  replay (131: stale seq), a shrunk context (fault), an LP that did not pin the context (131), netted with
  exec off the mark (no limit: the sub-close is clamped, 130; with a limit: wide, as `tradeNettedCore`
  passes `allowWideClose` to its close and the hand-offs always clamp), `takerIsLong = 5`, an extraAcc
  (a 3-account CPI); the successes also through `coreRun`. Through the WORLD (`nv-match-post`): the
  single open succeeds via `matcherOf` with the fixture matcher as `P.fc` (the runtime's checks pass), so
  `MPost (matcherOf I P)` is inhabited, and the LP carries the escape `Op23L` (`nv-op23-lp`).
* **Post** (`src/CoreMatchPost.antt`, `MPost`): the head's facts, the CPI (`kinds-cpi`: it cannot change a
  Core account's owner or bytes), then the legs' trade chain (`legs-seg`, op 11's segments with the escape
  `MCE`: a portfolio step lowers only the taker, whose owner signed, or the LP, whose pinned context is
  account 5). Folded into INV-1/2/3 (the CPI through `matcher-facts`), receipts (a receipt is
  registry-owned: `ForeignOk.others`), capital (escapes (a'') taker and (a''') LP), market cash /
  insurance (no market escape). Op 23 under a module CPI stands as is (`match-invoke`).
* **Not yet:** a concrete matcher (the OracleAmm), so no liveness through op 23; F1 EXIT (a) needs it.

## Core op 12 Liquidate (ported, in the world)

* **Model** (`src/CoreLiq.antt`): a chain of stages, each a `step` on the state the previous left.
  * the victim leg's settle (`settleAndRefreshLeg`; bankruptcy allowed in mode 0: the shortfall is charged
    to the market's buffer, which moves an ACTIVE market whose buffer empties to WINDDOWN);
  * freshness of every open victim leg (`verifyLegMktFresh`, now ported concretely as `freshAt`), the
    health test, and the fee;
  * mode 1: takeover into the liquidator's portfolio (`requirePortfolioIm` after the credit);
  * mode 0: proportional OI reduction with derived ADL, or the single-side wind-down close;
  * the victim's debit, re-sync and free;
  * the fee's vault-PDA-signed TransferChecked. The handler makes it mid-way; the model makes it last. It
    writes only the two token accounts, which no later stage reads, and a failure reverts everything.
* **Fixtures:** 48 (`tools/gen_liq.py`, a sequential port of the Lean handler and the SPL transfer), 7 of
  them through `coreRun`: LONG takeover full / partial, LONG bankrupt ADL, bankrupt wind-down, below-ADL-floor
  close, SHORT takeover, SHORT bankrupt ADL, healthy refused. Not yet: a victim with a second open leg checked
  against a trailing market.
* **Post** (`src/CoreLiqPost.antt`): every successful run is a `CoreStage.Chain` of `CoreOwn.SP` steps on
  the Dex, the market and one portfolio each, then the transfer. `SP` is the same generic step record the
  refresh and claim produce, so INV-1/3, receipts, capital and market cash fold over the chain with the
  lemmas already proved for `SP`.
* **INV-2:** `MovesG` (a debit whose two halves happen in different steps): the chain lowers the Dex's
  vaultBalance by the fee; the transfer then moves exactly the fee out of the vault.
* **Source facts reported to the lead:** op 12 requires ACTIVE and a fresh oracle on entry; mode 0 is
  bankruptcy-only (`mode == 1 || shortfall > 0`); on a WINDDOWN market legs leave only by a counterparty's
  close (tradeCore mode 1/2/3) or op 13 for dead legs.
* **Op 13 (ClearDeadLeg) is in the world's dispatch** (`perc.CoreAll.ownRun`, success = `CPost13`), and every
  TRACE row in this file covers it. Before commit db6fe7d it was not dispatched, and those rows held only for
  traces without op 13.

## Core's own-data ops: op 10 RefreshLeg, op 17 ClaimResolved, op 16 ResolveMarket, op 14 StartWindDown (ported, in the world)

`src/CoreRefresh.antt` ports `handleRefreshLeg` with `settleAndRefreshLeg` (allowBankrupt = false),
`settleFirewallLoss`, `creditMarketFromLoser`, `realizeWinnerPnl` (from realizedPool, then fronting from
insurance up to `maxFrontBps`), `syncLegMargins` with the ADL-floored margin kernels, the lock rebalance
and `freeLegIfEmpty`, and the bankrupt probe (`optFlag 2`). It is a final-values model in three stages, with
the requires listed in Lean's execution order.

* **Validation:** 12 fixtures in `RefreshFx.antt`. Their expected post bytes come from
  `tools/gen_refresh.py`, which follows the Lean handler with sequential writes, independently of the model.
* **Conservation, proved from the requires alone** (`settle-sums`, `realize-sums`, `sync-sums`, `RFacts`):
  * C+I+R on the Dex is kept;
  * the portfolio's capital + header lock and the Dex's totalCapital move together;
  * insurance + fronted is kept, and insurance moves as the Dex's totalInsurance does;
  * every written total fits its field.
* **In the world:** `coreRun` = op 10 ⊎ the cash ops. Every TRACE row re-proves with refresh included:
  * INV-1, INV-2 (`refresh-move`) and INV-3 (`refresh-inv3`);
  * the receipt watches;
  * `capital-trace` and `market-cash-trace`, both restated as above;
  * the exits.
* **Non-vacuity in the world:** `R-step` is a refresh transaction through the world from the `RefreshFx`
  gain state, with the runtime frame. `nv-capital-refresh` applies `capital-trace` across it.
* **Op 17 ClaimResolved** (`src/CoreClaim.antt`): pays the flat leg's posPnl at the resolution ratio
  from realizedPool into capital, then `sweepResolvedDust`. The sweep sends dust to insurance or rewards,
  writes off fronted, and moves orphan insurance and buffer to rewards or insurance.
  * 6 fixtures from `tools/gen_claim.py`.
  * Conservation over all five Dex totals (`claim-sum5`), capital (`claim-cap`), and insurance and buffer
    (`claim-ins`).
* **Op 16 ResolveMarket / op 14 StartWindDown** (`src/CoreLife.antt`): wind-down writes only the status byte
  (stale oracle); resolve sets the resolution ratio, writes off fronted and runs the same sweep (`sweepV`,
  conservation `sweep-sums`). 7 fixtures from `tools/gen_life.py`, 2 through `coreRun`.
  `MPost` / `SPost` record what they did; `CoreOwn.Own = OPost ⊎ MPost ⊎ SPost`.
* **One record for portfolio ops (`CoreOwn.OPost`):**
  * `coreRun` = own-data ops ⊎ cash ops.
  * INV-1/2/3 and the receipt watches are proved once from `OPost` (`own-keeps`, `own-move`, `own-inv3`).
  * Op-specific facts stay in the record: only a refresh may lower a portfolio (`dnOp`); only a claim may
    lower a market's insurance + fronted or buffer (`mkt`).
* **Still to do:**
  * the k-index bound on a refresh's loss in F1 SAFE;
  * a fixture whose expected bytes come from the CLI (`unsettledPnl`).

## Owner acceptance checklist: F1–F6 × {EXIT, SAFE}

This is the owner's bar: from every reachable state, (EXIT) a sequence of transactions we sign returns
our exact entitlement, and (SAFE) nobody else extracts value except by protocol rules. LVR, oracle and
keeper assumptions are excluded.

| position | EXIT | SAFE |
|---|---|---|
| F1 cross portfolio (long BTC + short ETH vs AMM) | partial (target: proved modulo **AMM-QUOTE**, a TEMPORARY premise until the OracleAmm port; slop_check category `TEMP AMM-QUOTE`): `collateral-exit-trace` (TRACE) once flat; refresh, trade (all modes), op 23 against any matcher, liquidation, wind-down / resolve / claim ported; the closing path's liveness (the OracleAmm port, then path (a)) still to do | **partial**: `capital-trace` (TRACE; capital + lock falls only by the owner's op 7, signed takeover or signed trade (op 11, or op 23 as taker), an op 23 as an LP that pinned that matcher, or a refresh / liquidation of it, over ops 6/7/8/9/10/11/12/14/16/17/23/24/25; the liquidation escape carries its health and fee bounds) |
| F2 canary | not started | not started |
| F3 vault LP shares | partial: `settle-succeeds-any` (STEP, handler level; NAV scan and freshness named unported) | partial: `vault-receipt-trace` (TRACE; receipt bytes, and exactly what a settle does: burn = queued shares, bindings kept or closed to the owner); vault share ledger vs NAV not stated |
| F4 insurance receipts | **`ins-exit-trace`** (TRACE liveness; irreducible: vault/destination freeze) | partial: `ins-receipt-trace`, `ins-queue-trace` (receipt bytes, queue bound), `market-cash-trace` (the market's cash falls only by its auth's op 9/25). Still to compose: an Ins-PDA auth drains cash only through a withdrawal of some receipt, so each LP's share is preserved |
| F5 buffer receipts | **`ins-exit-trace`** (same theorem, buffer kind) | partial: as F4 |
| F6 liquidator collateral | partial: `collateral-exit-trace` (TRACE) for a flat liquidator portfolio; liquidation ported (op 12, both modes), the exit after a takeover still needs the trade close | partial: `capital-trace` covers its portfolio over the ported ops; a takeover into it needs its owner's signature |

## F1 EXIT (a): what Core requires of a voluntary close (in progress)

Path (a) for the cross portfolio is ONE transaction we sign: op 10 on our legs and the AMM's, one op 23 per leg (the
OracleAmm takes k = 1; a reducing fill, mode 1, priced off mark/feed with `reduceSpreadBps`, size capped at the AMM's
inventory), then op 7. What discharges each of `tradeClose`'s requires (src/CloseFwd.antt, src/LegUse.antt):

**Composed (src/CloseRun.antt):** `close-run` — from `CloseAt` (facts observable at the state the close starts from:
kinds, legs found / keyed / open on their sides, pointwise bounds `PB` and pair facts `PB2` (from the invariants by
`pb-of` / `pb2-of`), no shortfall once settled, every Core portfolio's margin bookkeeping `MO` (a TRACE invariant, `MargTrace.marg-trace`; `marg-room` gives each header 2^60 of room), lock bookkeeping, OI / notional,
activeLegs ≥ 2, qty within both close caps, `ResCap`), `tradeClose`'s steps 1-7 (both refreshes, the reduce, both
debits and syncs) all pass. `close-at-mark`: a close at the mark (no spread, no IM row) succeeds outright. Non-vacuity:
`CloseRunFx` (the generated close fixture satisfies every `CloseAt` fact; `crx-mark`). **Off the mark**
(`close-off-mark`, every AMM fill): from `CloseAt` and `SpreadAt` the whole close succeeds. `SpreadAt` names the
premises: at the starting state the quote band (AMM-QUOTE: |exec − mark| within Core's clamp when clamped, ≤ mark when
wide) and mmBps ≤ imBps under the clamp (config); at the settled state `closeD7` (Core's own steps 1-7 from d0, an
explicit function of d0) the payer funds the spread and the payee has room (SPREAD), and the payer's IM row (IM-GATE).
The clamp's overflow row and the spread's mulDiv row are derived (`spread-ok`: mark < 2^64, slip ≤ 10000, qty·|exec −
mark| ≤ OI·mark ≤ 1e23). Non-vacuity: `crxo-close` (the fixture's full close filled 1% above the mark). **Op 23**
(`MatchClose.match-close`): a one-leg op 23 whose leg is a close runs the header checks, the matcher CPI, the returned
header and leg checks, then `tradeClose` on the leg's TradeArgs; from those checks (the LP's reply: AMM-QUOTE) and
`CloseAt` / `SpreadAt` at the post-CPI state, the instruction succeeds. Non-vacuity: `MatchCloseFx.mcx-close` (the
generated `CloseWide` op 23: the fixture matcher quotes mark + 3.0, wide; spread 9.0 paid by the LP; only the context
moved in the CPI, `mcx-frame`). **One op-23 close is a world step** (`ExitTrace.exit-a-trace`, listed as STEP in
tools/promises.txt: it is NOT yet F1 EXIT (a)): from ANY state reachable from a genesis with INV-1, INV-3, INV-W and
`MargW`, our one-leg op-23 close of a whole leg is a step of the world, and the fully closed leg's raw basis is 0 in
the step's post-state (`close-rawA` / `close-rawB`: the snap takes the whole leg and no auto-clear changes that; the
spread and frees keep it; a reaped account reads 0). Not proved: the op 10s / op 7 of the exit transaction, the second
leg of the cross and the top-up route. Premises:
`CloseObs` (what we observe about the two legs), AMM-QUOTE (the LP's matcher replies with its header, fill and price,
touching only its context) and `SpreadAt`. Everything else (`CloseInv`: PB / PB2, MO, locks, OI ≤ raw, config,
activeLegs ≥ 2, residual rows) is derived from the trace invariants, carried across the matcher CPI (`ck-foreign`:
it keeps Core's accounts); the step's `Frame` from `match-close-frame` (the close writes only D, M, A, B:
`close-frame`). `CloseObs` is now stated at the PRE-state and carried across the CPI (`closeobs-tr`: the matcher moves only its
context, which `head-nd` shows is none of the Dex, market or portfolios). Open (why it is not a TRACE promise yet):
AMM-QUOTE is stated about the CPI's result and `SpreadAt`'s
pay / room / IM at the settled state (Core's own rows mid-instruction, not the approved pre-state premise "equity ≥ IM
left + spread"); slop_check refuses such premises. Also open: the full exit transaction, a world-level fixture.

| require | discharged by | status |
|---|---|---|
| qty > 0, status ∈ {active, wind-down}, both legs found / keyed / on their sides (`closePre`) | our leg: ours; the LP's opposite leg: AMM-QUOTE | premise |
| the settles' rows: `burned ≤ tp`, `lockDeb ≤ tl`, `bc ≤ B`, `capDeb ≤ C`, ins / I / rp / R + repay < 2^64 | `settle-core` from the pointwise bounds `PB` (`pb-of`: INV-W `LS` and `BR`, INV-3 buckets, `LockInv` (in `leg-trace`), `dex-sum` (INV-1)) | **proved** (STEP, from invariants) |
| the settle's `sf = 0` (no bankruptcy in op 10 / op 11 / op 23) | our leg not bankrupt once settled: ours; the LP's: AMM-QUOTE. Inside a close the second leg's shortfall is the one at the pre-state (`sf-eq`: A's refresh leaves B and the K indices) | premise (pre-state) |
| the second refresh inside a close (B after A) | `second-refresh` (src/CloseRun.antt): B's pointwise bounds carried across A's refresh (`pb-sp`), pair facts `PB2` from LS / Inv3 for [A, B] (`pb2-of`) | **proved** (STEP, from pre-state facts) |
| the realize's rows | `realize-pass` (after `settle-after`): INV-W, INV-3, `dex-sum`; `mdOk nav maxFrontBps` needs **maxFrontBps ≤ 10000** (market config: a genesis clause `MarketCfg`, kept at every later state by `market-cfg-trace`; upstream init requires only minMm > 0) | **proved** (STEP); one config premise |
| the sync's `effQOk`, `rel ≤ tl`, `cap + rel`, `tl + topUp` < 2^64 | `sync-pass` / `effq-pass`: leg raw ≤ market raw (`leg-trace`), `LockInv` (`settle-lock-le`), INV-3 + realize sums | **proved** (STEP); `refresh-pass` composes settle + realize + sync for one leg |
| the sync's `margOk` (MM / IM) and `tMm` / `tIm` < 2^64 | per leg: eff ≤ OI and OI·mark ≤ 1e23 (`market-oi-trace`) keep `mreq` ≤ 1e17 (`marg-pass`); totals: each leg's new margin ≤ 2^60 (`marg-le`, with minMm ≤ 1e17: **upstream init only requires minMm > 0**, so this is a config premise), so a header total with 2^60 of room fits (`tot-pass`; the room from `MO`, kept by `marg-trace`: header ≤ Σ in-use slot margins, flat slots 0, each slot ≤ 2^60). Fixture `MargOvFx`: outside the notional invariant a refresh overflows. | per-leg **proved**; totals from the TEMP premise HDR-ROOM (`Room`, observable at the pre-state), to be discharged by a margin-sum invariant (header ≤ Σ in-use slot margins; flat slots 0 at op boundaries, as every debit is followed by its sync) |
| reduce: `redOk` both sides, `reduceCs` on the APPLIED reductions (incl. 5803a0d's new leg raw ≤ side raw row and the final OI ≤ raw row after an auto-clear) | `reduce-pass`: qty within both close caps, OI ≤ raw (`market-oi-trace`), leg raw ≤ market raw (`leg-trace`, `leg-le-raw`); the pre-sweep `oi − qty ≤ raw − red` (upstream's hInv) is **derived** from OI ≤ raw at the op boundary and qty ≤ cap (`red-room`), where upstream's `bilateralReduceCore_full_close_fwd` (5803a0d) takes it as a premise; the post-sweep OI ≤ raw after a 0-cap auto-clear is proved in both (`clr-facts` via `cap0-room` / `dust-room`; upstream `sweep_preserves_oi_le_raw`) | **proved** (STEP) |
| `capCs` (5803a0d residual close caps: a 0-cap residual refused only while both legs keep raw) | `ResCap`; for a FULL close of either leg it holds outright (`rescap-full`, `rc-fullA` / `rc-fullB`): no full close is refused for dust | **proved** for full closes; premise for partial ones |
| debits: activeLegs ≥ 1 when a leg empties | `two-open` (two distinct open legs ⇒ activeLegs ≥ 2, from `leg-trace`), `debit-pass` | **proved** (STEP) |
| spread: the payer's capital ≥ spread; the payee's capital + spread < 2^64 | `SpreadAt.pay` / `.room` at the settled state `closeD7`; the clamp rows (`mdOk` mark·slip, diff ≤ band) from AMM-QUOTE + mm ≤ im; `mdcOk` qty·diff derived (`spread-ok`) | **assumed** at the settled state `closeD7` (`SpreadAt.pay` / `.room`: Core's own rows, a mid-instruction state, not the approved pre-state premise); only the clamp-overflow and mulDiv rows are derived |
| the payer's IM when exec ≠ mark (`imCs`: every leg fresh, capital + lock ≥ totalIm after the reduce) | fixtures `CloseBelowIm` 107 / `CloseAllBelowIm` ok (one market); **cross portfolio** (`CrossFx`, tools/gen_cross.py, model = Python port on all six): equity between MM and IM, a full close 1% off the mark passes only if equity ≥ the IM left + the spread: big leg first ok, small leg first 107, boundary pair `CrossSmallFirst` / `CrossSmallEdge`; **equal legs: refused in both orders** (`CrossEqualLong` / `CrossEqualShort` 107, `CrossEqualEdge` ok). So F1 EXIT (a) at max risk needs outside funds (a top-up) or a fill at the mark when no order has equity ≥ IM left + spread. In `close-off-mark` the row is `SpreadAt.im` (`imRow`, Core's own check at the post-spread state) | named premise IM-GATE "equity ≥ IM left + spread for some leg order, else a top-up" |

**Proved (src/CoreRed.antt, src/MarketOi.antt):** `market-oi-trace` (OI ≤ raw on each side, TRACE, no escapes) and `red-room` — reducing any `qty ≤ cap` of a leg keeps OI ≤ raw on its side
(`oi − qty ≤ raw − red`, via `floor-room` / `ceil-room`), so that require of `bilateralReduceCore` never
blocks a close once OI ≤ raw holds.

**FINDING (liveness, reported 12-19): a close can be refused by the counterparty's dust.**
`bilateralReduceCore` (Kernels.lean:925-927, `requirePosRemEff = true` from mode 1 at :1048) requires each
side's nonzero remainder to have `legCloseCap > 0`. After an ADL (oi < raw) the counterparty's reduction is
a ceiling and its close cap a floor, so its remainder can have raw > 0 and cap 0: long side oi 4 raw 4, the
taker long raw 1 (full close qty 1); short side oi 4 raw 6, the LP short raw 3 → the LP keeps raw 1 on oi 3
raw 4, cap ⌊3/4⌋ = 0 → 103. Reproduced by the sequential Python port of the source (tools/gen_trade.py
`core`), not a run of the deployed program. A two-sided search (values < 14; the taker can close, the LP
can absorb the taker's size; stuck = no sequence of mode-1 quantities gets the taker flat) finds 233 stuck
states and none where the LP holds its whole side: it needs an ADL'd LP side with another holder on it.
Op 23 offers only modes 0/1/4, so the taker cannot hand off instead. F1 EXIT (a) must
carry "the AMM's remainder keeps a positive close cap" until this is fixed upstream.
**Fixed upstream in 5803a0d (#237) and followed here:** the model's `tradeClose` now auto-clears the counterparty's
0-cap residual when the other leg closes in full (`redClr`, Op 13's ACTIVE accounting) and refuses 0-cap dust only on
partial closes (`capCs`); the Python port follows it (tools/gen_trade.py), and fixtures `CloseAutoClear` (exactly the
case above: oiShort 3, rawShort 3, the LP leg flat and freed) and `CloseDustRefused` (103) check the model against
it. F1 EXIT (a) closes our legs in full, so it carries no dust premise (`rc-fullA` / `rc-fullB`).

The market-aggregate column needs new TRACE invariants (per market and side: the open legs' raw basis sums
to the market's, OI ≤ raw, activeLegs = the number of open legs), or premises listed as not derived.

## Ledger coverage (#200: 546 WEAKER rows at percolator-lean `8d2d566`)

`proof-ledger/replacements.tsv` WEAKER rows by story, and what the AnTT TRACE theorems address (model level,
partial registry; "partly" means the AnTT statement covers part of the LOST list, never the compiled level):

| story (WEAKER rows) | LOST items the AnTT port addresses | AnTT theorem(s) | status |
|---|---|---|---|
| S03 vault LP (90) | queue non-interference (#134), on the receipt side only: a vault receipt's bytes change only by its owner's op or by the settle bound to its owner. Owner-signer checks for vault Ops 5/6. **Not addressed:** #198 share-ledger traces, since no theorem relates receipt shares to `totalShares`. | `vault-receipt-trace` (TRACE: every change is an owner op or a settle that pays the owner against the snapshot), `settle-promise`, `settle-linked` (STEP) | partly (receipt bytes; Ops 2/3/7/8, NAV and no-dilution not ported) |
| S01 insurance LP exit (45) / S02 buffer pool LP exit (13) | Forward existence of the withdraw dispatch through Core, from **every reachable state** with other users' arbitrary activity in between, with no mid-run premises (#228/#230). Receipt-side non-interference. | `ins-exit-trace` (TRACE liveness), `ins-receipt-trace`, `ins-queue-trace` (TRACE: payout ≤ the request's snapshot whatever others do in between), `ins-withdraw-live` / `withdraw-succeeds` (STEP) | partly (request/cancel/close forward existence, resolved exits, minPayout, share-ledger vs pool totals not stated) |
| S07 exact Core rules / PnL solvency / market sums (18) | market sums: every Dex total bounds any set of its markets' / portfolios' cash; five-bucket conservation over traces | `buckets-trace` (INV-3), `dex-conservation-trace` (INV-1) | partly (cash buckets only; PnL/trade not ported) |
| S10 flat exit / genesis / owner NI / multi-DEX (20) | multi-DEX: per-Dex conservation and backing with distinct vaults; owner non-interference for LP receipts and for portfolio capital (ported Core ops) | INV-1, `backing-trace` (INV-2), the receipt SAFE theorems, `capital-trace` | partly |
| S12 Token-2022 (68) | — | — | NOT PORTED (classic SPL only; INV-2 pins the vault to classic) |
| S04, S05, S06, S08, S09, S11, S13–S16 | — | — | NOT PORTED (trade, liquidation, buffer charges, resolve/claim, wind-down, oracle, governance/incentives/rewards, matchers, ELF) |

## Cold check time

`ANTT_CACHE_DIR=$(mktemp -d) antt check src`, aarch64 host:

| repo | cold | contents checked |
|---|---|---|
| svm-antt | 1.58 s | 9 modules (Bytes, Account, Contract, Cpi, Spl, Queue, Serial, Trace, Lib), 2711 lines, + the AnTT std/native libraries |
| percolator-antt | 2.9 s | 28 modules, ~7000 lines (incl. ABI fixtures, ByteLevel, CoreOps, Linked, Global, Solvency, Buckets, Receipts, Liveness, Exit, Queue, VaultLive, Capital, MarketCash, CoreExit, NonVacuity), + svm-antt + std/native |

## Theorem table

### InsuranceModule (`Percolator/InsuranceModule.lean`, ops 1–5)

| Lean theorem (file) | Lean level | AnTT theorem (`src/…`) | Verdict | Notes | Scope |
|---|---|---|---|---|---|
| `firstDeposit_locks_dead_shares` (InsuranceModule.lean) | Model | `deposit-promise` (Ins/Promises) | STRONGER | Stated of the handler's post state: `S = 0 ⇒ minted > 0`, `minted + DEAD_INS_SHARES = amount`, new supply `= nav + amount`. | STEP |
| `subsequent_deposit_zero_dilution` (InsuranceModule.lean) | Model | `deposit-promise`; `mint-no-dilution` (SharePool) | STRONGER | At the NAV the handler actually read; `mint-no-dilution` also gives NAV/share non-decrease `nav·(S+m) ≤ (nav+amt)·S`. | STEP |
| `withdraw_cash_only_le_I_and_liveness` (InsuranceModule.lean) | Model | `withdraw-promise` | SAME (payout half) / NOT PORTED (liveness half) | `payout ≤ I` and `payout ≤ ⌊burn·I/S⌋` of the handler's payout. The "S − burn ≥ DEAD" half is a premise in Lean, not a handler check; not restated. | STEP |
| `staying_lp_cash_per_share_non_decreasing` (InsuranceModule.lean) | Model | `exit-keeps-cash-per-share` (SharePool), `withdraw-staying` | STRONGER | Holds for any capped payout `p ≤ ⌊b·I/S⌋`, and as a handler corollary. | STEP |
| `compiled_deposit_minShares_and_latest_startSlot` (AbstractInsuranceSpecs) | Compiled | `deposit-promise` | SAME content, fewer premises; WEAKER on one field | Slippage floor, receipt shares `= prior + minted`, `startSlot = slot`, plus pool supply. Lean needs kind 0, `linkedCalleeProgs = []`, `CoreInsDepositCpiContract`; AnTT needs only `percProg ≠ this program`, any kind, **any Core** (the CPI boundary lemma replaces the Core contract). The post value of `minShares` is not restated. | STEP |
| `compiled_deposit_binds_marketId` (AbstractInsuranceSpecs) | Compiled | `deposit-promise` | SAME | `pool.marketId = market.marketId`. | STEP |
| `ins_deposit_requires_active_and_front_cap`, `ins_blocks_overfronted_or_winddown_deposit` (PromiseInsuranceLp) | Compiled | `deposit-promise` | SAME | `status = ACTIVE`, `insFronted ≤ ⌊nav·maxFrontBps/10000⌋` (insurance pool). | STEP |
| `compiled_deposit_pricing_and_cpi`, `compiled_insDeposit_refines_insPoolStep`, `depositSpec_of_run` (AbstractInsuranceSpecs) | Compiled | `deposit-promise` (pricing part) | WEAKER | AnTT does not state the CPI's arguments nor a refinement to `InsPoolStep`. | STEP |
| `compiled_withdraw_exact_payout` / `compiled_insWithdraw_refines_gen` (AbstractInsuranceSpecs) | Compiled | `withdraw-promise`, `withdraw-queue`, `withdraw-delivers` | SAME | `payout = min(⌊burn·I/S⌋, ⌊burn·cap/pending⌋)` is the model's `payout`; the theorems bound it and show it is what reaches the LP. | STEP |
| `compiled_withdraw_timer_gate` (AbstractInsuranceSpecs) | Compiled | `withdraw-queue` | SAME | delay > 0 ⇒ matured (`0 < pending`, `unlock ≤ slot`) and `burn ≤ pending`. | STEP |
| `compiled_withdraw_consumes_pending` (AbstractInsuranceSpecs) | Compiled | `withdraw-queue` | SAME | post queue = `Queue.consume`. | STEP |
| `ins_capped_payout_le_cap`, `ins_delayed_withdraw_pays_at_most_cap_compiled` (PromiseInsuranceLp) | Model / Compiled | `withdraw-queue`, `request-then-withdraw` | SAME | `request-then-withdraw` composes the two handlers: paid ≤ the cap snapshotted at request time, and not before `slot + delay`. The multi-settle bound `paid-le-cap` (svm-antt Queue) is proved on the abstract queue only, not yet connected to handler traces. | STEP |
| `insuranceModule_withdrawK_mismatched_marketId_zero_payout_no_cpi` (AbstractInsuranceSpecs) | Compiled | `withdraw-dead-market` | SAME | Payout 0 and the handler is exactly its local step (no CPI). | STEP |
| `insuranceModule_withdrawK_payout_requires_live_matching_marketId`, `compiled_withdraw_live_binds_marketId` | Compiled | `withdraw-dead-market` (contrapositive) | SAME | | STEP |
| `insuranceModule_requestWithdraw_mismatched_marketId_zero_cap` | Compiled | `request-dead-market` | SAME | | STEP |
| `paying_withdraw`, `linked_withdraw`, `delayed_settlement` (PromiseInsBufWithdrawFwd) | Compiled | **slice 3:** `withdraw-linked`, `withdraw-succeeds`, `core-succeeds`, `core-moves`, `core-frame` (src/Linked.antt) over the ported Core ops 9/25 (src/CoreOps.antt) and SPL TransferChecked (svm-antt Spl) — no `CorePays` | STRONGER statement, model level | **Backward** (`withdraw-linked`): a paying withdrawal debits the market's cash bucket, the Dex total and the Dex vault balance by exactly the payout, the Dex vault token account loses it and the LP's destination gains it — no assumption about Core. **Forward** (`withdraw-succeeds`, with `core-succeeds` = the #228 bridging lemma): the paying withdrawal *succeeds*, through Core's nested vault-PDA-signed token CPI and both CPI boundaries, from **pre-state facts only**: the module's requires, its paying requires, Core's requires and the transfer's requires, all evaluated on the pre state, plus the three program ids being distinct. Lean's `linked_withdraw`/`delayed_settlement` take `AtCore v`, `CoreCaller`, `DebitInputs` and `Settlement` facts about the *mid-run* state `v`/`u.mem` (#228/#230: nothing derives them from the pre state). Model-level caveats: only ops 9/25 of Core's dispatcher are modeled; the token program is classic SPL `TransferChecked` (no Token-2022 extensions; SPL error order not checked); fixing `core = coreProgram tokenProgram` plays the role of Lean's `Registered` registry. The old `withdraw-delivers` (with `CorePays`) stays as the Core-agnostic version. | STEP |
| — | — | `withdraw-frame`, `deposit-frame` | NEW | Through the Core CPI, no other account this program owns (other pools, other receipts) changes. | STEP |
| — | — | `ins-no-double-claim` | NEW | A withdrawal that drains a request leaves the receipt unable to withdraw from that delay pool again until it requests anew. | STEP |
| `compiled_requestWithdraw_locks_timer`, `compiled_requestWithdraw_requires_delay`, `ins_request_locks_cap_compiled` | Compiled | `request-promise`, `request-tx-frame`, `request-then-withdraw` — committed tx **lifted to byte level** (`ins-request-bytes`, `-frame`) | STRONGER | Owner signed, delay > 0, no pending request, `pending = req`, `unlock = slot + delay`, cap snapshot, **frame** (also of the committed transaction, through the generic `stepContract`/`runTx-frame`), and the two-step request→withdraw promise. Lean: kind 0 only. | STEP |
| `compiled_cancelWithdraw_resets_start_slot` | Compiled | `cancel-promise`, `cancel-tx-frame` — **lifted to byte level** (`ins-cancel-bytes`, `-frame`, `-queue`) | STRONGER | Adds owner-signed and frame (handler and committed transaction). | STEP |
| `compiled_closeReceipt_auth` (AbstractInsuranceSpecsModel) | Compiled | `close-promise` — rent reclaim **lifted to byte level** (`ins-close-bytes-rent`) | STRONGER | Adds the committed outcome: the receipt is **deleted** at commit and the owner is credited with **all** its lamports. | STEP |
| `ins_lp_claims_le_nav` (PromiseInsuranceLp) | Model | `claims-le-nav` (SharePool) | SAME | | STEP |
| `deposit_at_combined_nav_preserves_both`, `withdraw_cash_only_preserves_both`, `withdraw_capped_preserves_both` (AbstractInsuranceSpecsModel) | Model | `mint-no-dilution`, `exit-keeps-cash-per-share` | SAME | | STEP |
| `ins_lp_share_conservation` (PromiseInsuranceLp), `core_mktInsStepLaw_refines_insPoolTrace`, `InsPoolTrace` (AbstractInsuranceSpecs*) | Model + Compiled | — | NOT PORTED | Needs Core's fronting / repay / resolve steps (Core is not modeled). The module-side steps are covered by the two SharePool lemmas. | STEP |
| `ins_buf_cancel_exists`, `ins_buf_request_withdraw_exists`, `ins_buf_request_matures_after_delay`, `ins_buf_cancel_and_rerequest_exists` (PromiseInsBufDelayedExitFwd) | Compiled (forward) | fixtures `fx-ins-cancel`, `fx-ins-request` (Abi) | WEAKER | Only concrete successful runs, no ∀-state existence theorem. | STEP |
| `insuranceModule_initPool_*` | Compiled | — | NOT PORTED | Op 0 needs System-program CPIs and PDA derivation; the dispatcher takes it as a parameter. | STEP |

### PercolatorVault queue (`Percolator/PercolatorVault.lean`, ops 5, 6, 9)

| Lean theorem (file) | Lean level | AnTT theorem | Verdict | Notes | Scope |
|---|---|---|---|---|---|
| — (no Lean theorem for Op 9 `SettleMaturedWithdrawVault`) | — | `settle-promise` (Vault/Promises) | NEW | Permissionless, but: only a matured request; burns exactly the queued shares; payout ≤ request cap and ≤ live pro rata; paid into a token account of the quote mint of the vault's own dex (`key 4 = vault.dex`) **whose owner field is the receipt's owner**; queue cleared; vault supply and pending counter drop by exactly the burn; exit gate holds after the payout. For **any** NAV environment and **any** Core. | STEP |
| — | — | `no-double-settle` | NEW | Right after a settle the same receipt cannot be settled again, by anyone. | STEP |
| — | — | `settle-frame` | NEW | No other vault or receipt changes, through the Core CPI. | STEP |
| `pvCancel_requires_owner_signer` (PromiseCompBackwardSafety) | Compiled | `cancel-promise` (Vault) — committed tx **lifted to byte level** (`pv-cancel-bytes`) | STRONGER | Adds: queue cleared, pending counter drops by exactly the cancelled shares, `startSlot = slot`, frame. | STEP |
| — | — | `request-promise` (Vault) | NEW | Owner only, no pending request, `0 < req ≤ shares`, dead-share floor kept, `pending = req`, `unlock = slot + delay`, pending counter `+ req`, frame. | STEP |
| `linked_withdraw` (PromiseVaultPayFwd.lean:856, for vault Op 3 WithdrawVault; its Core success is a hypothesis `ok` of the returned `Settlement`) | Compiled | `settle-linked` (Linked.antt:390) for **Op 9** through the ported Core op 7 `WithdrawCollateral` (CoreOps.antt) and SPL `TransferChecked` | analogous op, model level; no Core assumption | A paying Op 9 settle debits the vault portfolio's capital, the Dex total capital and the Dex vault balance by exactly the payout; the Dex vault token account loses it and the receipt owner's token account (pinned by `settle-promise`) gains it — for ANY NAV environment and ANY leg-freshness requires (Core op 7's `checkAllLegsFreshLoop` is not ported: it is a read-only requires list `fresh`). Vault Op 3 itself is not ported. | STEP |
| `vault_request_withdraw_exists`, `vault_cancel_withdraw_exists`, `vault_request_matures_after_delay`, `vault_cancel_and_rerequest_exists` (PromiseVaultDelayedExitFwd) | Compiled (forward) | fixtures `fx-pv-*` | WEAKER | Concrete runs only. | STEP |
| `pv_withdraw_le_capital`, `pv_sum_withdrawals_solvent` (PercolatorVault.lean) | Model | `muldiv-le` (svm-antt Queue), `claims-le-nav` | SAME | | STEP |
| `loadFreshPvNav` / spot alignment facts (`fwd_nav`, `reqFresh_of_ready`, …) | Compiled | — | NOT PORTED | Taken as the abstract read-only environment `VaultEnv`; every vault theorem is ∀ env. | STEP |
| other vault ops (Init, SetVaultMatcher, Deposit, Withdraw Op 3, Takeover, AMM exit) and their theorems | | — | NOT PORTED | Out of slice 1. | STEP |

### Generic (lean-svm → svm-antt)

| Lean (lean-svm) | AnTT (svm-antt) | Verdict | Notes | Scope |
|---|---|---|---|---|
| `commitTx_readOnly_eq` (Verify/World) | `commit-readonly` (Account) | SAME | | lemma |
| `commitTx_single_writable_reaped` / `_live` (Verify/World) | `commit-reaped`, `commit-live`, `commit-lamports` | SAME | Any number of accounts, not just one. | lemma |
| byte read/write lemmas (`byteArrayReadU64_readByteArray`, …) | `rd-wr_same`, `rd-wr_other`, `byte-wr_out`, `rd-wr`, `rd-lt` (Bytes) | SAME | One lemma set for every width. | lemma |
| account frame / footprint automation (`AccountFrameAuto`, `HandlerFootprint`, `Footprint`) | `apply-frame`, `apply-byte`, `fld-apply-miss`, `stepContract`, `runTx-frame` (Contract) | SAME (model level) | Proved once for every requires+effects handler; used by every frame row above (`cancelC`, `requestC` instantiate `stepContract`). | lemma |
| `CpiCallerFrame` / Agave CPI rules (`sysInvokeSignedC`) | `invoke-caller-owned`, `invoke-unpassed`, `tail-fld` (Cpi) | SAME (model level) | Lets every promise above hold for any Core. | lemma |
| SPL transfer specs (`SplTokenSpecs`, `SplTransferAuto`) | `transfer-conserves` (Spl) | WEAKER | Owner authority only (no delegates, no Token-2022 extensions). | lemma |

### The receipt rules (owner's design rules; no Lean theorem states them as such)

| rule (our reading) | AnTT | Verdict | Scope |
|---|---|---|---|
| (a) no double claim: a request pays at most once and at most its cap | `no-double-settle` (vault Op 9), `ins-no-double-claim`, `request-then-withdraw`; generic `idle-not-matured`, `drain-idle` | NEW | STEP |
| (b) claim without exit — **owner's rule**: users must not have to exit (withdraw their principal / give up the position) to claim what the receipt entitles them to; a receipt's entitlement (reward share, matured payout) is claimable while the LP stays in | Covered for the queue payouts of this slice: `withdraw-promise` (a withdrawal burns exactly the requested `burn`, any `0 < burn ≤ shares`, and the receipt keeps `shares − burn` — no full exit needed), `withdraw-queue` (a matured request can be consumed in part; the rest stays queued), `settle-promise` (Op 9 pays a matured request with no owner action, into the owner's token account; when shares remain the receipt stays open with them). **Not covered:** reward entitlements (RewardModule / IncentivesModule are not ported in this slice), so "reward share claimable without exit" has no theorem here yet. By design and not flagged: instant / zero-delay queued exits, permissionless closes whose rent goes to the owner, queued receipts earning 0 incentive. | NEW (payout part); NOT PORTED (reward part) | STEP |
| (c) rent reclaimable | `close-promise` (Ins: deleted at commit, all lamports to the owner) | STRONGER than `compiled_closeReceipt_auth`. The vault's auto-close on a full Op 9 uses the same `closeEffs`, but no handler-level theorem restates it, and vault Withdraw (Op 3) is not ported. | STEP |

## Coverage (slices 1–3; slice 4: five TRACE theorems, see the scope section)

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

## Gaps (slice 1; see the slice-4 section for the current registry and trace gaps)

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
  whole of percolator-antt** (slice 2 included), svm-antt and the AnTT std/native libraries included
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
both; this AnTT port has no sBPF backend yet). Also, the requires are evaluated as model Booleans — R1 shows
each primitive read they use is the byte read at its address, but the requires are not re-expressed
as a byte-level program — and the addresses come from `dataAddr` (the theorem says which bytes
change, not that some machine code computes those addresses).

Cold check times: see the table at the top. (At the time of slice 2: percolator-antt 2.1 s (everything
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

**Slice 4 snapshot.** The slice-4 TRACE machinery and its five TRACE theorems (plus the STEP liveness lemma)
add the following:

* svm-antt `Trace.antt`: 1009 lines, all generic. It holds the trace model, the invariant lifters,
  `watch-step`, the third-party callee, frames, sums, and the SPL shape lemmas.
* perc:
  * `Global` 617 (INV-1, plus the generic Ins/Vault preservation `ins-keepsI`/`vault-keepsI`);
  * `Solvency` 591 (INV-2 with debit/credit moves);
  * `Buckets` 631 (INV-3);
  * `Receipts` 524 (two receipt SAFE theorems);
  * `Liveness` 208;
  * `NonVacuity` 241.

That is ≈2800 lines of app proof for five TRACE theorems over Core 6/7/8/9/24/25 + Ins + Vault + any
foreign programs. Lean has no trace-level counterpart to compare against (#200: the corresponding
stories are WEAKER or MODEL in Lean). Widening Core is now cheaper because of two eliminators:

* `core-elim`: every ported Core op is a debit or a credit of one bucket, with its facts.
* `callee-elim`: every module CPI went to Core or to the third-party callee, under the signer rule.

Each invariant cases on these once, instead of five per-opcode and five per-callee splits. A new Core cash
op is one more `core-elim` case. Still to merge: INV-1 and the Dex half of INV-2 should follow from
`CoreCash`.

**Slice 1–3 tables (below).** Raw line counts (`wc -l`), comments included on both sides.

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
