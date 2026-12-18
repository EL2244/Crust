# percolator-rattle

An experimental, **unaudited** port of parts of
[percolator-lean](https://github.com/aeyakovenko/percolator-lean) to
[AnTT](https://github.com/anthropics/rattle) (the proof checker of Anthropic's Rattle, research
preview): executable functional models of the InsuranceModule and PercolatorVault queue handlers at
the exact byte layouts, error codes and instruction encodings, with their user promises proved.
Generic runtime lemmas live in [svm-antt](https://github.com/aeyakovenko/svm-antt).

Work in progress (slice 1).

## Check

```
build-tree/
  rattle-src/rattle/antt/   # AnTT checker + lib
  svm-antt/                 # dependency, mounted as `svm`
  percolator-rattle/        # this repo
```

```
antt check --no-cache src   # exit 0
```
