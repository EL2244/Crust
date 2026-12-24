# Imported research snapshots: provenance

This repository carries imported snapshots of three research repositories. Each was added with
full history the way [#301](https://github.com/Solizardking/Crust/pull/301) imported
`crust-svm/`: a `git subtree`-style merge commit (without squash) whose second parent is the
upstream commit, with the `git-subtree-dir`, `git-subtree-mainline` and `git-subtree-split` trailers.
The imported trees are byte-identical to the pinned upstream commits; no file inside them was edited.

| Folder | Source repository | Branch | Pinned commit | Upstream tree | License |
| --- | --- | --- | --- | --- | --- |
| `crust-svm/` | [Solizardking/crust-svm](https://github.com/Solizardking/crust-svm) | `main` | `227bdf925efd327585ab422a1485e68c552bdb52` | `bbe89bc3577974ab47f483ea88f4c663bf420e2c` | Apache-2.0 (`crust-svm/LICENSE`) |
| `crypto-notes/` | [Solizardking/crypto-notes](https://github.com/Solizardking/crypto-notes) | `main` | `0a48c5bb0e06e9c346c5635406d912532f75fbc8` | `739aa1662a9209304fb601d53178476b79103959` | MIT or CC0-1.0 (`crypto-notes/LICENSE-MIT`, `crypto-notes/LICENSE-CC0`) |
| `percolator-crust/` | [Solizardking/percolator-crust](https://github.com/Solizardking/percolator-crust) | `crust` | `f77efb26c50f09b6c74dbe256d1351c25029c7a7` | `dd2ec64ccf889ed162d174ef1bd73ad316705525` | Apache-2.0 (`percolator-crust/LICENSE`) |

- `crust-svm` `main` is still at `227bdf9`, the commit #301 imported, so `crust-svm/` needed no sync.
- `crypto-notes` `0a48c5b` is the merge of #10, "Candidate research note: SIMD 0772 post-quantum
  finality evidence (draft)". The draft is in
  [`crypto-notes/research/simd-0772-pq-finality-evidence/`](crypto-notes/research/simd-0772-pq-finality-evidence/README.md).
- `percolator-crust` `661d3f2` is the merge of #29, "Round 3 (proposed, not funded): R3-01 joint
  invariant reference model and R3-02/03/04 briefs", on the `crust` branch. The snapshot is pinned
  one commit later, at `f77efb2`, the merge of #30, "Update the Percolator research page links and
  reproducible demo", which changes only `site/build.py` and `site/index.html`. See
  [`percolator-crust/research/round-3/`](percolator-crust/research/round-3/r3-01/README.md) and
  [`percolator-crust/docs/round-3/`](percolator-crust/docs/round-3/README.md).

To check that a folder matches its pinned commit:

```sh
git rev-parse HEAD:crypto-notes        # 739aa1662a9209304fb601d53178476b79103959
git rev-parse HEAD:percolator-crust    # dd2ec64ccf889ed162d174ef1bd73ad316705525
git rev-parse HEAD:crust-svm           # bbe89bc3577974ab47f483ea88f4c663bf420e2c
```

## Status and scope

- The source repositories stay the canonical homes for their own issues and pull requests.
- The imported material is research: drafts, models, fixtures and receipts. It is not an audit,
  and nothing here claims mainnet readiness or production security. The Crust launchpad stays
  experimental and unaudited.
- Round 3 slot status lives in the Crust bounty board ([BOUNTIES.md](BOUNTIES.md), issue
  [#321](https://github.com/Solizardking/Crust/issues/321)). The Round 3 documents inside
  `percolator-crust/docs/round-3/` were written as a proposal before the slots opened, and say so.
- The `.github/` folders inside the imported snapshots are kept unchanged for fidelity. GitHub
  only runs workflows from the top-level `.github/workflows/`, so they do not run here. Some of
  them use unpinned action tags (`actions/checkout@v4`, `actions/setup-python@v5`).
- The Crust Research Lab (`crust lab`) leaves the three imported folders out, as it already did
  for `crust-svm/`. Check them with their own scripts, for example
  `crypto-notes/research/simd-0772-pq-finality-evidence/check.sh`.
- Licensing follows #301: `REUSE.toml` annotations give each imported folder its upstream license,
  and the root `NOTICE` points to the license files inside each folder.
