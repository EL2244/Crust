#!/usr/bin/env bash
# run.sh hashes           the crate against accumulated.txt, under each selection of routines that this processor runs
# run.sh reached          these selections call all routines, as on Ice Lake and on Arm cores with SHA-3; needs gdb
# run.sh liboqs           liboqs against accumulated.txt; its own lines are left in out/liboqs.txt
# run.sh miri             an input of each set under each selection, five under aesni and n1, in Miri
# run.sh pointers         three wrong pointers, which Miri must report
# run.sh planted          the faults of planted.txt in copies of the crate, which the hashes and the targets must find
# run.sh selections, library, targets   for check.sh, which fuzzes: the list, the build of liboqs and of the targets
# Without a stage, the six above run. LIBOQS_SOURCE names the source of liboqs 0.16.0 or 0.15.0, built once in out/liboqs,
# JOBS the processes at one time, and SELECTIONS a shorter list of selections.
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD nightly=nightly-2026-11-14 jobs=${JOBS:-$(nproc)} arch=$(uname -m)
has() { local flag; for flag; do grep -qw "$flag" /proc/cpuinfo || return; done; }
if [[ $arch == x86_64 ]]; then
    cpu=x86-64-v3 selections=aesni
    ! has vaes || selections+=" vaes"
    ! has avx512vl || selections+=" clx"
    ! has vaes avx512vl avx512bw avx512_vnni || selections+=" icx spr gnr zen4"
else
    cpu=neoverse-n1 selections="n1 nosha3"
    ! has sha3 || selections+=" v1 sha3"
fi
selections=${SELECTIONS:-$selections}
export RUSTFLAGS="-Ctarget-cpu=$cpu --cfg fastfrodo_bench" LIBOQS_BUILD=${LIBOQS_BUILD:-$here/out/liboqs}
sets=$(cut -d' ' -f1 accumulated.txt | sort -u)
all=$((12 * $(wc -w <<< "$selections")))
mkdir -p out

# each 'LIST' 'LIST' COMMAND: runs the command on each pair, given as $1 and $2, and prints in order.
each() {
    local a b
    for a in $1; do for b in $2; do echo "$a $b"; done; done > out/pairs
    xargs -P "$jobs" -L 1 bash -c "($3) > $here/out/\"\$1-\$2.txt\" 2>&1 || echo FAIL \$1 \$2 >> $here/out/\"\$1-\$2.txt\"" - < out/pairs
    while read -r a b; do cat "out/$a-$b.txt"; done < out/pairs
}
# same NAME COUNT LINES: there are as many lines to read, and accumulated.txt has each.
same() {
    awk -v name="$1" -v count="$2" -v lines="$3" 'NR == FNR { want[$0]; next } { n++ } !($0 in want) { print; bad++ }
        END { n -= bad; print (n == lines && !bad ? "PASS" : "FAIL"), name ":", n, "of", lines, "hashes of", count, "inputs"
            exit bad || n != lines }' \
        "$here/accumulated.txt" -
}
library() {
    [[ ! -f $LIBOQS_BUILD/lib/liboqs.a ]] || return 0
    local all
    all=$(grep -ohE 'KEM_e?frodokem_[0-9]+_[a-z]+' "$LIBOQS_SOURCE/.CMake/alg_support.cmake" | sort -u | paste -sd';')
    { cmake -S "$LIBOQS_SOURCE" -B "$LIBOQS_BUILD" -DCMAKE_BUILD_TYPE=Release -DOQS_BUILD_ONLY_LIB=ON -DOQS_DIST_BUILD=ON \
        -DOQS_USE_OPENSSL=OFF -DOQS_MINIMAL_BUILD="$all" -DCMAKE_POSITION_INDEPENDENT_CODE=ON &&
        make -C "$LIBOQS_BUILD" -j"$jobs"; } > out/liboqs.log
}
version() { sed -n 's/.*OQS_VERSION_TEXT "\(.*\)"/\1/p' "$LIBOQS_BUILD/include/oqs/oqsconfig.h"; }
build() { cargo build -q --locked --release --example accumulate "$@"; }

hashes() {
    build --no-default-features
    each "$selections" "$sets" 'SELECTION=$1 target/release/examples/accumulate ours 2000 $2' | same "hashes ($selections)" 2000 $all
}
reached() {
    build --no-default-features
    local all found
    command -v gdb > /dev/null || { echo "FAIL reached: no gdb"; return 1; }
    all=$(nm target/release/examples/accumulate | grep -oE ' fastfrodo_\w+' | grep -v _entry | sort -u)
    printf 'tbreak %s\n' $all > out/gdb
    printf '%s\n' run 'while $_isvoid($_exitcode)' continue end >> out/gdb
    found=$(each "$selections" 5 'SELECTION=$1 gdb -q -batch -x out/gdb --args target/release/examples/accumulate ours $2 || true' |
        grep -oE '^Temporary breakpoint [0-9]+, .* in \w+' | grep -oE ' fastfrodo_\w+' | sort -u)
    echo "$([[ $all == "$found" ]] && echo PASS || echo FAIL) reached: $(wc -w <<< "$found") of $(wc -w <<< "$all") routines" $(comm -23 <(echo "$all") <(echo "$found") | sed 's/^/not/')
    [[ $all == "$found" ]]
}
liboqs() {
    library
    build
    each "1 5 2000" "$sets" 'target/release/examples/accumulate liboqs $1 $2' | LC_ALL=C sort -k 1,1 -k 2,2n | tee out/liboqs.txt |
        same "liboqs $(version)" "1, 5 or 2000" "$([[ $(version) == 0.15* ]] && echo 18 || echo 36)"
}
selections() { echo "$selections"; }
targets() { cargo fuzz build --fuzz-dir .; }
copy() {
    miri/copy.py out/miri
    export RUSTUP_TOOLCHAIN=$nightly MIRIFLAGS="-Zmiri-native-lib=$here/out/miri/native.so -Zmiri-env-forward=SELECTION"
    export run="cargo miri run -q --locked --no-default-features --manifest-path out/miri/fuzz/Cargo.toml --example accumulate"
    $run ours 0 > out/miri.log 2>&1
}
miri() {
    copy
    each "$(printf '%s:1 ' $selections | sed -E 's/(aesni|n1):1/\1:5/')" "$sets" \
        'SELECTION=${1%:*} $run ours ${1#*:} $2 2>&1 | grep -E "^(e?Frodo|error)"' | same "miri ($selections)" "1 or 5" $all
}
pointers() {
    copy
    local file=out/miri/code/src/kernels/frodo/$arch.rs change
    for change in 's/wrapping_add(\([0-9]*\) \* first)/wrapping_add(\1 * first + 2)/' \
        's/sample(x.as_mut_ptr()/sample(x[..1].as_mut_ptr()/' '/raw::sample/s/[a-z]*.as_ptr()/x.as_ptr()/'; do
        cp $file out/saved.rs
        sed -i "$change" $file
        SELECTION=${selections%% *} $run ours 1 FrodoKEM-640-SHAKE > out/miri.log 2>&1 || true
        cp out/saved.rs $file
        grep -q 'Undefined Behavior' out/miri.log || { echo "FAIL pointers: not reported: $change"; return 1; }
    done
    echo "PASS pointers: 3 wrong pointers reported"
}
planted() {
    library
    local file target change found=0 control=fails
    while read -r file target change; do
        rm -rf out/planted/{code,fuzz/src}
        mkdir -p out/planted/{code,fuzz}
        cp -r ../code/{Cargo.toml,src} out/planted/code
        cp -r Cargo.toml Cargo.lock build.rs src examples fuzz_targets out/planted/fuzz
        sed -i "$change" "out/planted/code/src/frodo/$file"
        (cd out/planted/fuzz && build --no-default-features && RUSTC_BOOTSTRAP=1 cargo fuzz build --fuzz-dir . "$target") 2> out/planted.log
        if each planted "$sets" 'out/planted/fuzz/target/release/examples/accumulate ours 2000 $2' | same - 2000 12 > /dev/null; then
            [[ $change == s/^// ]] && control=passes || echo "FAIL planted: not found by the hashes: $change"
        elif ! (cd out; set +o pipefail; planted/fuzz/target/$arch-unknown-linux-gnu/release/$target -fork="$jobs" -max_total_time=300 \
            -max_len=4096 2>&1 | grep -a panicked > planted.log); then
            echo "FAIL planted: not found by $target: $change"
        else
            found=$((found + 1))
        fi
    done < <(echo "kem.rs draws s/^//"; cat planted.txt)
    [[ $control == passes ]] || echo "FAIL planted: the unchanged copy fails"
    [[ $control == passes && $found == $(wc -l < planted.txt) ]] && echo "PASS planted: $found faults found by the hashes and by a target"
}

echo "# $(lscpu | sed -n 's/^Model name: *//p' | head -n 1), $(rustc --version | cut -d' ' -f1,2), $nightly"
status=0
set +e
for stage in ${1:-hashes reached liboqs planted pointers miri}; do
    (set -e; "$stage" "${@:2}")
    status=$((status | $?))
done
exit $status
