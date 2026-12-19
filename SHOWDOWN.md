# Showdown: what AnTT proves that percolator-lean lost

This file lists results proved in AnTT at **TRACE scope** that the percolator-lean ledger marks as lost
(`proof-ledger/replacements.tsv`: WEAKER rows of stories S06/S07/S08, removed in `ca1d7ab`). Each entry gives:

* the exact statement and its full premise list, classified by `tools/slop_check.py`;
* lines and cold check time;
* the Lean rows it does and does not cover.

Fairness rules for every entry:

* **Level.** Every AnTT theorem here is about a hand-transcribed functional model of the handlers (`Db` model; see
  COMPARISON.md "Two different levels"). Nothing links it to the deployed SBF or to the Lean code. The Lean rows it is
  compared with were mostly *compiled*-level (SvmState over the handler code, which lean-svm compiles to a certified
  ELF). So against a Compiled row, an AnTT theorem has a **weaker trust chain**, whatever its statement says. Lean's
  surviving theorems still link to certified ELFs. The AnTT application proofs do not.
* **World.** "Any reachable state" means reachable in the svm-antt world. In that world:
  * Core runs only its ported ops: 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 23, 24, 25.
  * Every other Core opcode is rejected. That includes **op 4 UpdateOracle**, so the k indices never move and prices
    are frozen in every trace these theorems cover. It also includes InitDex / CreateMarket / InitPortfolio, op 13
    and op 19.
  * The InsuranceModule and PercolatorVault run their ported handlers.
  * Every other program, including third-party CPI callees, is arbitrary within the Agave and SPL rules
    (svm-antt `ForeignOk` / `SplSpec` / `Frame`).
  * The genesis is any state satisfying the stated invariants.
* **Verdicts.**
  * "covered" means equal or stronger **at model level**.
  * "partial" names the half that is covered.
  * "not covered" is said plainly.

---

## Entry #1: PnL solvency, market sums, resolved-winner payout (S07 / S08)

Pushed to origin `main` (percolator-antt), commits 5cd1efc … 1dada43. Files:

* `src/Showcase/PnlStep.antt`: the per-step PnL record `PnlS` and its producers.
* `src/Showcase/PnlOps.antt`: refresh and claim from their runs.
* `src/Showcase/PnlInv.antt`: INV-W and the per-kind preservation lemmas.
* `src/Showcase/PnlTrace.antt`: the world fold and the TRACE theorem.
* `src/Showcase/Winner.antt`: the resolved-winner theorems.
* `src/Showcase/WinnerFx.antt`: non-vacuity.

The integration into the shared chain records is one field each: `SP.pn` and `XP.pn`. Every chain producer fills
it, and the settle-stage callers thread two facts:
* the settled slot is keyed to the market;
* the market is not RESOLVED.

That cost about 140 changed lines in CoreOwn / CoreStage / CoreLiqPost / CoreTradePost.

### W1: `perc.Showcase.PnlTrace.pnl-trace` (TRACE)

```
pnl-trace : (I : Ids) (P : Params) → (g d : St) → InvW I.core g.db → Reach (world I P) g d → InvW I.core d.db

InvW core db = LS × RIa × MXa × BR × BW × KB, where for every Core market M of db:
  LS : for every duplicate-free list S of Core portfolios,
       Σ_{F ∈ S} lsum db F M ≤ totalPosPnl(M)                       -- lsum: posPnl (+64) of F's in-use slots keyed to M
  RI : status(M) = RESOLVED → num(M) ≤ den(M) ∧ ⌊totalPosPnl·num/den⌋ ≤ realizedPool(M)
  MX : realizedPool(M) = 0 ∨ insFronted(M) = 0                       -- the pot mutex
  BR : every Dex's totalResidual ≥ Σ realizedPool of any duplicate-free set of its markets
  BW : every Dex's totalRewards  ≥ Σ rewardAccrued of any duplicate-free set of its markets
  KB : M < 2^256                                                      -- see "model artifacts"
```

**Premises** (slop_check output):

| premise | class |
|---|---|
| `I : Ids`, `P : Params`, `g d : St` | parameter (∀; any third-party callee `P.fc`, any PDA classification) |
| `InvW I.core g.db` | invariant at genesis |
| `Reach (world I P) g d` | trace |

**Proof shape.**
* Every step kind keeps INV-W:
  * each `SP` step through `SP.pn` (`w-step`);
  * each `XP` step (`w-xp`);
  * the cash ops through `CoreWrite`'s field frames (`same-cash`);
  * resolve and wind-down from their runs (`w-resolve`, `w-wind`);
  * op 23's matcher CPI, the fee transfer, every other program and every module CPI, as Core-kept steps (`w-ck`,
    `callee-w`);
  * reaping (`reaps-w`).
* `svm.Trace.rel-trace` lifts it.
* The per-step arithmetic is proved once per stage producer:
  * settle + realize + sync (`pnl-sar`);
  * refresh, including the bankrupt probe (`pnl-refreshOp`);
  * claim and its dust sweep (`pnl-claim`): RI is kept by Σ⌊pᵢn/d⌋ ≤ ⌊(Σpᵢ)n/d⌋ (`fl-add`);
  * alloc, credit, debit, free, sync, both fees, the ADL close, the market-book steps and the spreads.

### W2a: `perc.Showcase.Winner.resolved-cover-trace` (TRACE): claim order does not matter

```
resolved-cover-trace : (I) (P) (g d : St) → InvW I.core g.db → Reach (world I P) g d → ResCover I.core d.db
ResCover core db = for every Core market M of db with status RESOLVED and every duplicate-free list S of Core portfolios:
  num ≤ den  ∧  Σ_{F ∈ S} ⌊lsum db F M · num / den⌋ ≤ realizedPool(M)
```

Premises: the same three classes as W1. A claim pays its leg's ⌊posPnl·num/den⌋ from realizedPool and lowers
totalPosPnl by the posPnl, and both RI and LS hold at every reachable state. So whichever claims run first, every
remaining one is covered.

### W2b: `perc.Showcase.Winner.winner-exit-trace` (TRACE liveness): a resolved winner is paid, exactly

```
winner-exit-trace : (I) (P) (g s : St) → AllP (DexCons I.core) g.db → Inv2 I.core (world I P) g.db → Inv3 I.core g.db
  → InvW I.core g.db → Reach (world I P) g s → (ixC ix : Ix) → WinExit I P s ixC ix
  → (s1 s2 : St) × Step s s1 × Step s1 s2 × amount s2.db (key ix 3) ≡ amount s.db (key ix 3) + payOf s.db M F
payOf db M F = ⌊posPnl(F's leg on M) · num(M) / den(M)⌋
```

From **every** reachable state:
* the claim (op 17, permissionless) succeeds through the world;
* then the owner's withdrawal (op 7) succeeds and pays **exactly** the resolved payout into the owner's token
  account.

**Every Core require of the claim is derived from the invariants, none assumed:**
* the payout is at most realizedPool: RI + LS;
* the payout is at most totalResidual: BR;
* capital + payout and totalCapital + payout fit in a u64: INV-3 and INV-1;
* posPnl is at most totalPosPnl: LS;
* the last claim's dust sweep fits: INV-3 for insurance and buffer, BR, BW, INV-1;
* `mdOk`: num ≤ den.

The withdrawal reuses `collateral-exit-trace` at the post-claim state. The proof shows that state is still flat; the
claimed slot is either kept or zeroed.

**Premises:**

| premise | class |
|---|---|
| `AllP (DexCons I.core) g.db`, `Inv2 …`, `Inv3 …`, `InvW …` | invariants at genesis |
| `Reach (world I P) g s` | trace |
| `ixC ix : Ix` | parameter |
| `WinExit I P s ixC ix` | pre-state facts on the current state, a pinned record, every field classified by slop_check |

`WinExit` covers:
* the claim instruction: program, opcode, slot, signers, 3 accounts with no duplicates, all writable;
* the Dex, the RESOLVED market and the portfolio are Core accounts of their kinds, linked and funded;
* the own leg: found, keyed to the market, flat;
* the withdrawal instruction, with amount = `payOf`, and all of `CollExit`'s facts on the current state: flat
  portfolio, owner, mint, destination, margin with no capital change.

**Irreducible** (same as every exit): the Dex vault and the destination are not frozen.

### Non-vacuity (`src/Showcase/WinnerFx.antt`, all computed)

The genesis `gW` is concrete and funded:
* the Dex: vaultBalance 1300 = capital 1000 + residual 300;
* a RESOLVED market: realizedPool 300, totalPosPnl 500, num/den 300/500;
* a winner portfolio with capital 1000 and a flat leg with posPnl 200.

On it, INV-1/2/3 and INV-W hold (`gW-inv1/2/3`, `gW-invW`), and every `WinExit` field holds (`LW`). Then:
* `nv-winner`: the claim and the withdrawal run **through the world** and pay exactly **120 = ⌊200·300/500⌋**. The
  haircut is real: 200 owed, 120 paid.
* `nv-cover`: resolved-cover-trace applies.
* `nv-trace-w`: INV-W still holds after the two transactions.

### Lines and cold check time

These are raw `wc -l` lines, comments included, from `tools/showcase_loc.py`. It computes the module-level import
closure, so the "rest" column is an upper bound. It includes every handler model and the INV-1/2/3 machinery.

| entry module | Showcase proof files | rest of percolator-antt (models, posts, INV-1/2/3, exits) | svm-antt share | cold check (64 cores) |
|---|---:|---:|---:|---:|
| `PnlTrace` (W1) | 1874 (PnlStep 1016, PnlInv 414, PnlTrace 337, PnlOps 107) | 9765 (28 modules) | 2778 (8 modules) | 28.9 s |
| `Winner` (W2a, W2b) | 2276 (+ Winner 402) | 10463 (31 modules) | 2778 | 35.0 s |
| `WinnerFx` (non-vacuity) | 2425 (+ WinnerFx 149) | 14139 (43 modules) | 2778 | 37.9 s |
| whole repo | | | | 33.0 s wall (`ANTT_CACHE_DIR=$(mktemp -d) antt check src`) |

The Lean side was measured at percolator-lean `1fe22d9`, the last commit before the S08 files were collapsed or
removed. Files whose rows this entry is compared with:
* `TypedWinnerPayout*` (11 files): 2687 lines;
* `TypedResolveFrontedDebt`: 1252;
* the `TypedResolveDebt*` tower (86 files): 19459;
* `TypedPnlSolvent`: 744;
* `TypedMarketSumsTrace`: 163;
* `TypedLiveWinnerSeq`: 212;
* `TypedLiveRefresh`: 644;
* `TypedWinnerFronted*` (10 files): 2355;
* `TypedResolved*` (6 files): 1445;
* `TypedResolveWinner*`: collapsed into Abstract* leaves at `0d8db03`; the old 4994-line group per the commit message.

lean-svm is not counted, and neither is its share. Lean module build times are not re-measured here.

### Model artifacts and honest gaps

* **KB (keys < 2^256)** is a genesis clause that only the model needs. svm-antt account keys are unbounded ℕ.
  Without the bound, an alloc writes a market key mod 2^256, and a settle on that slot would move another market's
  posPnl sum. Real keys are 32 bytes.
* **Prices are frozen** (op 4 is not ported). "PnL solvency" in the sense of Lean's `FrontedDebtInv`, (rp + U)·D +
  unrealized ≥ (tp + fronted)·D, needs unrealized-PnL terms and a history ghost U. U is not on chain, so it is
  **not ported**.
* The literal claim "Σ winners' posPnl ≤ realizedPool + insurance cover at every state" is **false by design**, so no
  theorem states it. A winner's settle raises totalPosPnl before the losers' settles fill realizedPool. Lean's
  invariant also carries the unrealized loser debt.
* `insFronted ≤ uncovered winner debt` is **not covered**: it needs U. The pot mutex (MX) is proved; that is the
  half Lean took from `MktGlobalInv`.
* W3 (an active-market winner realizes via op 10, then withdraws) is **not yet proved**.
* S06's "the buffer is charged by at most the bankrupt shortfall" is **not yet proved**. The provenance half
  ("only a mode-0 bankrupt liquidation, the auth's op 25, or a resolve / claim sweep lowers a market's buffer") is
  antt-port's `market-cash-trace`, not this entry.

### Lean rows covered (model level, equal or stronger in statement)

Of the 113 WEAKER rows of S06/S07/S08:

| Lean row (ledger name) | verdict | by |
|---|---|---|
| `TypedPnlSolvent.winddown_shortfall_proRata_exit_solvent` | covered, stronger in scope. It states Σ resolved payouts ≤ realizedPool and each payout ≤ realizedPool given `claims.sum ≤ tp`. AnTT derives the sum bound from LS at every reachable state. It does not restate the resolve's `num = rp, den = tp`; `w-resolve` proves those inside. | `resolved-cover-trace` |
| `TypedResolveWinnerClaimStep.compiled_claimResolved_payout_effect` | covered at model level (the payout ⌊pos·num/den⌋, capital += pay, tp −= pos, num/den/status kept) and lifted to a world trace | `claim-vals`, `CoreClaim.claim-cap`, `winner-exit-trace` |
| `TypedResolveWinnerMath.single_winner_haircut_le` | partial: ⌊c·n/d⌋ ≤ c for n ≤ d (`claim-cs`, via `muldiv-le`); the haircut form `c − ⌊c·n/d⌋ ≤ d − n` is not restated | `claim-cs` |
| `TypedResolveWinnerMath.multi_winner_haircut_sum_bound` | partial: the payout side (Σ⌊cᵢn/d⌋ ≤ ⌊(Σcᵢ)n/d⌋ ≤ n); the haircut-sum form is not restated | `fl-add`, `payouts-le` |
| `TypedResolveWinnerClaim.claimResolvedTrace_summary` | partial: each claim's payout and capital effect, and coverage across any order; the multi-claim telescoping identity Σ posPnl + tp_N = tp_0 is not stated | `resolved-cover-trace`, `pnl-claim` |
| `TypedResolveWinnerHaircut.resolve_winner_haircut_bound` | partial: `resolvedNum ≤ totalPosPnl` (RI at every resolved state). The U bound is not covered. | `pnl-trace` (RI) |
| `TypedResolveDebtTrace.genesis_agaveTrace_establishes_marketDebtHistory`, `genesis_debtChainTrace_establishes_marketDebtHistory` | partial: of MarketDebtHistory = FrontedDebtInv ∧ PotMutex ∧ raw-basis sums, the PotMutex conjunct at TRACE scope. FrontedDebtInv (U) and the raw-basis sums are not covered (antt-port's LegSum targets raw basis). | `pnl-trace` (MX) |
| `TypedPnlSolvent.typed_bounty_not_claimable_maxFront5000`, `typed_chain_…` | partial: the `insFronted > 0 → realizedPool = 0` conjunct (MX). The NAV bound and the unrealized terms are not covered. | `pnl-trace` (MX) |
| `TypedMarketSumsTrace.programAgaveTrace_preserves_fullInv` | partial: the posPnl ↔ totalPosPnl market sum and the residual / rewards Dex buckets, over every trace. Lean's full invariant has more clauses (raw basis / OI sums …). | `pnl-trace` (LS, BR, BW) |
| `TypedWinnerPayoutChain.winner_open_close_realise_withdraw_exact_payout` | partial: the resolved half (claim → withdraw, exact, from any reachable state). The open / close / realize chain is not covered (W3 pending; the op-23 OracleAmm path is not ported). | `winner-exit-trace` |
| `TypedResolveWinnerWitness.concrete_nonzero_debt_haircut_witness` | analog: a concrete through-the-world haircut payout (200 → 120) | `nv-winner` |

Not covered by this entry:
* S08: every U / uncovered-debt row (`dispatch_resolveMarket_fronted_le_uncovered_debt`,
  `*_winner_haircut_le_*debt`, `frontedDebtInv_trace`, `compiled_settleAndRefreshLeg_preserves_debt`,
  `genesis_resolve_insLp_queued_payout_loss_bound`, `genesis_resolveMarket_claimResolved_zero_debt_full_payout`,
  `genesis_resolveMarket_claimTrace_winner_haircut_bound`, `concrete_zero_debt_full_payout_witness`,
  `concrete_genesis_zero_debt_resolve_witness`).
* S08: the live-refresh / realize rows (`TypedLiveRefresh.*`, `TypedLiveWinnerSeq.*`): W3 is pending.
* S08: the fronted op-23 chains (`TypedWinnerFronted*`).
* S07: every `TypedCoreExactRules.*` row and `liquidation_dust_snap`.
* S06: all 60 rows (counter frames, provenance per transaction, the waterfall bound).

**Count:**
* 1 row covered: `winddown_shortfall_proRata_exit_solvent`.
* 1 row covered at model level: `compiled_claimResolved_payout_effect`.
* 10 rows partial.
* 1 row analog: the concrete witness.
* The other 100 rows are not covered.

### Where the Lean side stands on the same promises (ledger reasons)

* The S08 rows' WEAKER reason is "ca1d7ab REMOVED … kept: `handleClaimResolved_spec` (backward),
  `payout_matches_compiled_claim` (definitional), `realizeWinnerPnl_spec` (kernel). LOST: #184 general winner open →
  close → realise → withdraw exact payout, #162 fronted winner chains, live-refresh winner existence, genesis resolve
  → claim zero-debt full payout and haircut ≤ trace debt, fronted-debt invariants".
* The S07 rows' reason: "LOST: … PnL-solvency / full-inv / bounty traces (now conditional on WaveHandlers = G1)".
* Gap references: `PROOFS.md` §8 G1 (WaveHandlers undischarged), G2 (RefinesStep), G3 (no compiled forward
  existence).

The forward-existence gap G3 is what `winner-exit-trace` closes here at model level. The trace scope that is now
conditional on G1 is what `pnl-trace` gives unconditionally, also at model level, within the ported registry.
