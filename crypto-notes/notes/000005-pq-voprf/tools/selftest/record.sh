#!/bin/bash
# record.sh: check.sh, over stand-ins for the tools, runs every part on the files that the record names, and fails if the parts read other modules or a gate does not end well.
set -euo pipefail; unset CACHE
cd "$(dirname "$0")/../.."; root=$PWD; w=$(mktemp -d); n=$w/notes/note; mkdir -p $n/{tools,code,bench/ct} $w/notes/000014-standards/lean $w/bin; cp check.sh $n; ln -s $(realpath ../../tools) $w/tools
refuse() { echo "record: selftest: $*" >&2; exit 1; }
cd "$n"; for t in tools/setup.sh bench/ct/{guards.sh,summary.py} $w/bin/{cargo,nix-build} ../000014-standards/lean/a; do printf '#!/bin/sh\n' > $t; chmod +x $t; done; echo '*.pyc' > .gitignore; echo ../000014-standards/lean/a > tools/standards.list; sed -i 's/wide=+avx512f/wide=/' check.sh
gate() { printf '#!/bin/bash\nshift; echo "$*" >> %s/parts; %s\necho "gate: accepted"; %s\n' $w "$1" "${2:-}" > tools/gate.sh; chmod +x tools/gate.sh; }
# failed [ONLY]: the stages of full that fail, without those of the shared tools.
failed() { : > $w/parts; PATH=$w/bin:$PATH SYLV_TC=$w ONLY=${1:-'^(generated/files|audit|build|lock|kernels)'} ./check.sh full ${2:-} | awk '1; /^(PASS|FAIL) / {n++} END {if (!n) print "FAIL nothing"}' | sed -n 's/^FAIL \(\S*\).*/\1/p' | xargs || true; }
plant() { [[ $(failed "${@:3}") =~ $1 ]] || refuse "accepted: $2"; echo "$2" >> ${PLANTS:-/dev/null}; }
# Each part of gate.sh, each check of tools/ct, each piece of tools/cosim and each kernel has a stage.
parts=$(sed -n '/^part() {/,/^}/s/^  \([a-z|]*\)).*/\1/p' $root/tools/gate.sh | tr '|' '\n' | grep -vx 'again\|kernels\|shared'
  sed -n 's/.* checks=(\(.*\))$/\1/p' $root/tools/ct/run.sh | xargs printf 'ct-%s\n'; sed -n 's/^    every = //p' $root/tools/cosim/run.py | tr -d '[]",' | xargs -n1
  sed -n 's/.* || set -- //p' $root/tools/kernels.sh | xargs printf 'kernels %s\n'; printf 'shared %s\n' audit basis lock replay 'spec built used'; echo controls)
# All stages but those that call the shared tools or Cargo directly: text, records, fuzz, sanitize.
whole() { [ -z "$(failed '^[^tfrs]|^t[ae][^x]|^rep')" ] && [ "$(sort $w/parts)" = "$(sort -u <<< "$parts")" ]; }
gate true; whole || refuse "check.sh and gate.sh list other parts"
cp check.sh good; for s in 'gate blocks' 'apart ct-' 'gate kernels'; do sed -i "/ $s/d" check.sh; ! whole || refuse "no $s"; echo "no $s" >> ${PLANTS:-/dev/null}; cp good check.sh; done; rm good
gate '[ -z "$ONLY$PART$COSIM_PART$ANY_IMPORT$IND_RUNS$SYLVANITE_FUZZ$RUSTUP_TOOLCHAIN$LK_GUARD" ] && [ ! -e x.pyc ] && git diff --quiet && git ls-files --error-unmatch a.rs || exit 1'
touch x.pyc a.rs; [ -z "$(PART=1/9 COSIM_PART=1/9 ANY_IMPORT=1 IND_RUNS=0 SYLVANITE_FUZZ=0 RUSTUP_TOOLCHAIN=x LK_GUARD=x failed)" ] || refuse "settings or ignored files pass"
echo 'a.rs ident' > .gitattributes; plant generated/files .gitattributes; rm .gitattributes
gate true; echo b.rs > code/.gitignore; touch code/b.rs; plant generated/files "an ignored source" files; rm code/{.gitignore,b.rs}
git init -q $w; git add -f . x.pyc; plant generated/files "an ignored file that git tracks" files; git rm -qf x.pyc; [ -z "$(failed files)" ] || refuse "a clone"; rm -rf "$w"/.git
mkdir ../.cargo; plant generated/files "settings of Cargo above the note" files; rmdir ../.cargo
mkdir -p venv/bin; cp tools/setup.sh venv/bin/python3; plant records "a Python of the note" ^records; rm -r venv
gate true 'exit 1'; plant build "a gate that fails after its last line"
gate true 'echo gate: refused'; plant build "a gate that refuses after its last part"
gate '[ $1 != source ] || exit 1'; plant 'source build.* kernels/nanoda' "refused sources are built"
h='$(echo $* | sha256sum | cut -c1-64)'
gate "echo gate: modules ${h/64/32}"; plant ^check.sh "other modules" '^(build|lock)$'
gate "echo kernels: accepted: export $h"; plant ^check.sh "other exports" ^kernels/l
gate "echo gate: modules ${h/64/32}"; failed '^build$' --record > /dev/null; plant ^check.sh "other modules in an earlier run" '^lock$' --record
sed -i 's/^    records .*/    true/' check.sh; joined() { { printf 'record: check\n\n'; printf 'PASS %s 0\n    modules %s\n' "$@"; } > results/check-full.txt; echo PASS >> results/check-full.txt; }
joined build 0 kernels/pins 0 lock/pins 0; [ -z "$(failed ^records)" ] || refuse "a stored record"
joined build 0 kernels/pins 1 lock/pins 0; plant ^records "other modules in a joined record" ^records
joined text 0 kernels/pins 0 lock/pins 0; plant ^records "a joined record of another level" ^records
mkdir $w/cache; CACHE=$w/cache failed ^build > /dev/null; grep -qx build $w/parts || refuse "an empty cache"
touch $w/cache/x; CACHE=$w/cache failed ^build > /dev/null; grep -qx again $w/parts || refuse "a cache is taken on trust"; echo cache >> ${PLANTS:-/dev/null}
cd /; rm -rf "$w"; echo "record: selftest OK"
