# Submitting an SVM crypto note

The upstream notes (`notes/000000-*` onward) come from [anthropics/crypto-notes](https://github.com/anthropics/crypto-notes) and take no pull requests here. The `notes/svm-*` series is different: any Solana or SVM developer can submit one, as long as every claim comes with evidence a reviewer can rerun.

## What a note needs

- A folder `notes/svm-NNNNNN-short-title/`, numbered after the newest `svm-` note.
- `README.md` opening with `# svm-NNNNNN: Title`, with a claim, what is proved, tested and run, and what is trusted.
- `spec/*.crust`: at least one [Crust](https://github.com/Solizardking/Crust) spec whose obligations Lean proves.
- `receipts/<spec>.receipt.json` for every spec, written by `crust prove`.
- `EVIDENCE.md`: every figure in the note under exactly one label: **model proof**, **signature conformance**, **executable** or **author-reported**.
- `check.sh`, executable, that reruns everything from a clean checkout.
- Lean with no `sorry`, `admit`, `native_decide` or added `axiom`.
- Test-only keys. No mainnet private keys, seed phrases or funded wallets anywhere in the note.

## Start one

```sh
cp -r templates/svm-note notes/svm-000002-your-title
curl -fsSL https://install.crust.trade | sh -s -- --lean   # crust + Lean 4.36.0
notes/svm-000002-your-title/check.sh
python3 scripts/check_svm_note.py notes/svm-000002-your-title
```

Open a pull request. CI checks the structure, scans the Lean, runs `crust check` on each spec, and reproves it with Lean.

## What review looks for

A reviewer reruns `check.sh`, confirms each executable figure against the named cluster, program id or transaction, and moves anything they could not reproduce to **author-reported**. Passing review means the evidence reproduces. It is not an audit, and it does not mean any program is safe to hold funds.

Crust runs under its [evaluation license](https://github.com/Solizardking/Crust/blob/main/EVALUATION-LICENSE.md), which covers using it to check notes here.
