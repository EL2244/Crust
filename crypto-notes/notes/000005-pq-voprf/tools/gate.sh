#!/bin/bash
# gate.sh           translation up to date, Rust builds and tests, Lean builds, no holes, axioms, claims, coverage
# gate.sh lean [MODULES]   only the Lean part, for these modules and what they import
# gate.sh part NAME   one part of the verdict of check.sh, which lists them; those that read proofs take the compiled modules from the cache
# gate.sh piece K N   for one module in N: each is elaborated again from source over the cached imports and must give the cached file (tools/Same.lean)
# gate.sh selftest  checks that the gate refuses some planted faults
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"; export PATH=$root/tools/shim:${SYLV_TC:-$HOME/.cache/sylvanite}/bin:$PATH CARGO_TARGET_DIR=$root/target/cargo LK_GUARD=1
refuse() { echo "gate: refused: $*" >&2; exit 1; }
! git ls-files 2>/dev/null | grep -E '(^|/)(target|\.lake|__pycache__)(/|$)|\.(olean|pyc)$' || refuse "build outputs in the tree"
[ "${1:-}" != part ] || export LK_OFFLINE=1
[[ ${2:-} =~ ^(files|params|tables|tests|cases|variants|reference|vectors)$ ]] || tools/lk env true  # these need no Lean
modules() { (cd lean; find Sylvanite $([ ! -d Meta ] || echo Meta) -name '*.lean' | sort | sed 's/\.lean$//; s|/|.|g'); }
params() {
  local f="code/core/src/params_prf.rs lean/Sylvanite/Proof/Math/Privacy/Suites.lean lean/Sylvanite/Proof/Math/Privacy/Final.lean" h; h=$(sha256sum $f)
  tools/jail params $f writeup/SPEC.md -- params/verify.sh && sha256sum -c --quiet <<< "$h" || refuse "parameters: run params/regen.sh keep"
}
translation() {
  tools/translate.sh --check
  tools/ct_models/run.py --check
  tools/raw.py
  tools/leak_counts.py || refuse "the traces would miss a branch or an allocation"
}
tests() { mkdir -p target; cargo test -q --workspace > target/test.log 2>&1 || { tail -40 target/test.log; refuse "cargo test"; }; }
variants() {
  mkdir -p target
  for l in avx2 avx512; do RUSTFLAGS="--cfg sylvanite_no_$l" cargo test -q --target-dir target/no-$l -p sylvanite-core -p sylvanite --lib --test hash --test protocol --test 'nizk_*' --test kat --test primitives --test residue > target/test.log 2>&1 || { tail -40 target/test.log; refuse "cargo test without $l"; }; done
  cargo test -q --release -p sylvanite --test residue > target/test.log 2>&1 || { tail -40 target/test.log; refuse "residue in the release profile"; }
  cargo test -q --release -p sylvanite --test flip_in_constant -- --ignored > target/test.log 2>&1 || { tail -40 target/test.log; refuse "the key from a flipped constant"; }
  for d in tools/ct tools/bench tools/bench/final fuzz; do (cd "$d"; cargo check -q --all-targets) || refuse "$d does not build"; done
  for t in wasm32-unknown-unknown aarch64-unknown-linux-gnu; do cargo build -q -p sylvanite --target $t; done
  cargo check -q -p sylvanite-wasm --all-features --target wasm32-unknown-unknown
}
# The compiled files of note 000014 that the proofs import are those that its source gives.
standards() {
  local w f; w=$(mktemp -d); cp -rL lean/.lake/standards/{lake*,lean-toolchain,Standards,Forms} $w
  tools/lk env env -u LEAN_PATH lake -d $w build Standards Forms > $w/log 2>&1 || refuse "note 000014 does not build"
  for f in $(cd "$w"; find Standards Forms -name '*.lean' | sed 's/.lean$//'); do mkdir -p $w/same/$f
    tools/lk env lean --run ../tools/Same.lean ${f//\//.} {$w,.lake/standards}/.lake/build/lib/lean/$f.olean $w/same/$f || refuse "the compiled $f is not that of its source: remove lean/.lake/standards/.lake"
  done; rm -rf "$w"
}
lean() {
  local mods=("$@"); [ $# = 0 ] && mapfile -t mods < <(modules)
  [ $# != 0 ] || [ ! -e tools/lean_consts.sh ] || tools/lean_consts.sh check || refuse "Lean copies of suites.json are stale: run tools/lean_consts.sh"
  tools/dups.py || refuse "duplicate name"
  tools/lint.py || refuse "forbidden word in Lean source, or changed Lake configuration"
  tools/lk env true; tools/sources.py || refuse "Lean packages: run tools/setup.sh"
  ! grep -rqE '^import (Standards|Forms)' lean/Sylvanite || standards
  tools/syntax.py "$@" || refuse "syntax, attribute or option that tools/syntax.allow does not list: add it there if it runs no code of the project"
  tools/lk build "${mods[@]}" > lean/.lake/gate.log 2>&1 || { grep -vE '^(trace|✔|ℹ|info)' lean/.lake/gate.log | cut -c1-300 | head -60; refuse "lake build"; }
  env $([ $# != 0 ] || echo WHOLE=1) tools/lk plain lean --tstack=2000000 --run ../tools/Axioms.lean "${mods[@]}" || refuse "axioms"
  [ $# != 0 ] || tools/lk plain lean --tstack=1000000 --run ../tools/Closure.lean ../tools/closure.allow "${mods[@]}" || refuse "a definition that may have no algorithm: see tools/closure.allow"
  [ $# != 0 ] || [ ! -e writeup/SPEC.md ] || python3 tools/consts/check.py selftest || refuse "documents and constants differ"
  [ ! -e lean/Meta/Simulate.lean ] || { tools/lk build Meta.Simulate >/dev/null && tools/lk plain lean --tstack=1000000 --run ../tools/Regen.lean "${mods[@]}" &&
    { [ $# != 0 -o ! -e lean/Sylvanite/TCB/Traces/Core.lean ] || { tools/lk env lean ../tools/Instrumented.lean && tools/selftest/regen.sh; }; }; } || refuse "traces"
  for p in Gen TCB.Ct.Code; do tools/lk env lean --tstack=1000000 --run ../tools/Models.lean ../tools/models.allow Sylvanite.$p ${PROVED:-} "${mods[@]}" || [ $# != 0 -a -z "${LK_OFFLINE:-}" ] || refuse "models"; done  # a warning only for gate.sh lean MODULES
}
# Pieces and parts take the compiled modules from the cache, before anything loads them. check.sh requires that they print the same line.
all() { modules; (cd lean; ls Challenge/*.lean Challenge.lean Solution.lean 2> /dev/null || true) | sed 's/\.lean$//; s|/|.|g'; }
cached() {
  tools/lk env true; rm -rf lean/.lake/build; tools/lk build --no-build $(all) > lean/.lake/gate.log 2>&1 || refuse "the cache lacks modules: run tools/gate.sh part build"
  echo "gate: modules $(cd lean/.lake; find {.,standards/.lake}/build/lib/lean \( -name '*.olean*' -o -path '*/lean/Challenge/*.ilean' \) ! -name '*.hash' | sort | xargs sha256sum | sha256sum | cut -c1-32)"
}
piece() {
  local mods=(); mapfile -t mods < <(all | awk -v k=$1 -v n=$2 'NR % n == k % n')
  local w; w=$(mktemp -d)
  export OPTS=$(python3 -c 'import json, tomllib
flat = lambda d, p="": {k: v for a, b in d.items() for k, v in (flat(b, p + a + ".") if isinstance(b, dict) else {p + a: b}).items()}
print(json.dumps(flat(tomllib.load(open("lean/lakefile.toml", "rb"))["leanOptions"])))')
  printf '%s\n' "${mods[@]}" | W=$w LK_OFFLINE=1 xargs -P ${JOBS:-4} -I% bash -c 'f=$(echo % | tr . /)
    echo "{\"name\":\"%\",\"package\":\"sylvanite\",\"isModule\":false,\"importArts\":{},\"dynlibs\":[],\"plugins\":[],
      \"options\":$OPTS}" > $W/%.json
    tools/lk env ../tools/jail $W/% -- .lake/guard/bin/lean --setup $W/%.json $f.lean -o $W/%/olean -i $W/%/ilean > $W/%.log 2>&1 &&
    { [[ % != Challenge.* ]] || cmp $W/%/ilean lean/.lake/build/lib/lean/$f.ilean; } &&
    tools/lk env ../tools/jail $W/% -- lean --run ../tools/Same.lean % $W/%/olean .lake/build/lib/lean/$f.olean $W/% || { echo "refused: %"; exit 1; }; rm -r "$W"/%' ||
    refuse "piece $1 of $2"
  rm -rf "$w"
}
part() {
  case $1 in
  selftest) unset PASSED; . tools/selftest/run.sh; selftest;;
  files) tools/links.py && tools/lint.py && tools/dups.py || refuse "files"
    ! grep -rl '^// aeneas: skip' $(sed 's|.*|code/&/src|' tools/verified-crates) || refuse "these files are not translated";;
  source) tools/sources.py && tools/syntax.py || refuse "Lean source";;
  tests) grep -qw avx512f /proc/cpuinfo || [ $(uname -m) != x86_64 ] || echo "COUNT not run: the code for AVX-512"; tests;;
  translation|variants) $1;;
  cases) tools/cosim/run.py known || refuse "known answers of the cases";;
  lean) PROVED=proved lean
    tools/coverage/run.py --check
    tools/coverage/decisions.py
    tools/claims.py report results
    git ls-files --error-unmatch results/{coverage,proofs,reading,statements}.md > /dev/null && git diff --quiet -- results/{coverage,proofs,reading,statements}.md || refuse "the lists in results/ are stale"
    writeup/gen.py lean check || refuse "writeup/lean.json: run writeup/gen.py lean";;
  shared) LK_GUARD= tools/lk env python3 ../../../tools/lean/check.py "${@:2}" || refuse "tools/lean: ${*:2}";;
  controls) LK_GUARD= tools/lk env python3 ../../../tools/lean/check.py controls || refuse "tools/lean: controls";;
  cover|real*|fast*) mkdir -p target; tools/cosim/run.py $1 > target/cosim.log || { grep -v ' 0 differ $' target/cosim.log; refuse "cosim"; };;
  models) tools/models/run.py --check || refuse "library models";;
  probes) tools/probes/run.py --check || refuse "the translation differs from rustc";;
  second) tools/second/run.py && tools/second/run.py --mutate 1 || refuse "second translation";;
  blocks) tools/do/run.py || refuse "Aeneas's reading of do blocks";;
  reduce) mkdir -p target; tools/reduce-run/run.sh V192T > target/reduce.log 2>&1 || { tail -20 target/reduce.log; refuse "reductions against toy adversaries"; };;
  kernels) [ "${2:-}" != pins ] || rm -f "${LAKE_CACHE_DIR:-/nonexistent}"/export-*  # this one exports again, and check.sh compares the exports
    tools/kernels.sh "${@:2}" || refuse "independent kernels";;
  arena) tools/kernels/arena.sh && tools/kernels/arena.sh selftest || refuse "tests of the kernels";;
  params) params;;
  build) tools/lk build $(all) > lean/.lake/gate.log 2>&1 || { grep -E '^error' lean/.lake/gate.log | cut -c1-300 | head; refuse "lake build"; }; cached;;
  again) piece 0 1;;
  pins) tools/claims.py check || refuse "Solution, Challenge and pins.lock differ";;
  challenge) tools/comparator/run.sh full ${BY_FILE:+$(ls -S lean/Challenge | sed 's/\.lean$//')} || refuse "Comparator";;  # BY_FILE=1: tens of GB per job
  tables) tools/lean_consts.sh check || refuse "Lean copies of suites.json are stale: run tools/lean_consts.sh"
    tools/claims.py tables || refuse "tables of claims: run tools/claims.py update"
    tools/jail writeup -- bash -c 'writeup/gen.py && writeup/check.py final' || refuse "paper";;
  reference) python3 ref/test_ref.py P192T V192 || refuse "reference code";;
  references) rm -rf references/.lake/build lean/.lake/packages/{VCVio,PolyFun,cslib}/.lake/build; tools/references.py selftest || refuse "outside references";;
  vectors) (cd ref; python3 gen_vectors.py --check && python3 gen_edge.py --check) || refuse "the reference code does not give vectors"
    for x in sizes/slots sizes/unstructured prf/divisor_toy mlwe/{dual_coded,dual_quantum,dual_regime,provable_dual,module_bkz}; do python3 params/evidence/$x.py | cmp -s - params/evidence/$x.out || refuse "params/evidence/$x.out is stale"; done
    mkdir -p target; x=params/evidence/prf/involution_toy; cc -O2 -o target/toy $x.c -lm && target/toy | cmp -s - $x.out || refuse "$x.out is stale";;
  targets) PATH=${PATH#*shim:}  # known answers in release builds for this machine and aarch64
    cargo test -q --release --test kat --test cavp || refuse "known answers, release"
    CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_LINKER=$(tools/pkg pkgsCross.aarch64-multiplatform.buildPackages.gcc)/bin/aarch64-unknown-linux-gnu-gcc \
      CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_RUNNER=$(tools/pkg qemu-user)/bin/qemu-aarch64 \
      cargo test -q --release --test kat --test cavp --target aarch64-unknown-linux-gnu || refuse "known answers, aarch64";;
  ct|ct-*) PATH=${PATH#*shim:}; unset CARGO_TARGET_DIR  # outside the jail, so after the confined parts
    [[ $1 != ct && $1 != ct-wide ]] || tools/bench/dispatch-check.sh || refuse "dispatch"
    mkdir -p target; tools/ct/run.sh ${1:3} > target/ct.log || { grep -v ^ok target/ct.log; refuse "constant time"; };;
  browser) PATH=$(tools/pkg nodejs)/bin:${PATH#*shim:}; unset CARGO_TARGET_DIR; mkdir -p target results
    { code/wasm/build.sh && node code/wasm/js/test/run.mjs; } > target/browser.log 2>&1 || { grep -v ^ok target/browser.log; refuse "browser"; }
    local d; d=$(mktemp -d); cp -r Cargo.toml Cargo.lock rust-toolchain.toml code $d; OUT=$d $d/code/wasm/build.sh && cmp $d/client.wasm code/wasm/js/dist/client.wasm || refuse "client.wasm differs when built in another folder"; rm -rf "$d"
    cp code/wasm/js/dist/BUILD results/wasm.md;;
  *) refuse "no part $1";;
  esac
}
changes() { { git diff -- . ':!results' 2> /dev/null || true; } | sha256sum; }; before=$(changes)
case "${1:-}" in
"") part files; params; translation; tests; variants; part cover; lean; tools/claims.py check; tools/coverage/run.py; tools/coverage/decisions.py;;
lean) shift; lean "$@";;
selftest) part selftest;;
piece) cached; piece $2 $3;;
part) case $2 in again|translation|lean|shared|second|blocks|kernels|pins|challenge|references) cached;; esac; part "${@:2}";;
*) sed -n '2,6s/^# //p' "$0"; exit 2;;
esac
[ "$before" = "$(changes)" ] || refuse "the checks changed a source file"
echo "gate: accepted"
