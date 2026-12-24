#!/bin/bash
# run.sh build OUT [TARGET [CPU]]        builds OUT/crates.a with the toolchain and flags of code/; CPU such as x86-64-v3
# run.sh taint OUT [CPU [options]]       builds, and runs steptaint on x86-64 or valgrind on AArch64
# run.sh time OUT [options of run.py]    links OUT/crates.a and times it; the results are in OUT/time
set -e; here=$(cd "$(dirname "$0")" && pwd); ct=${CT:-$here/../../../../../tools/ct}; mkdir -p "$2"; out=$(realpath "$2")
case $1 in
build) target=${3:-$(rustc -vV | sed -n 's/^host: //p')}; cd "$here/../../../code"
    cargo build --locked --release --manifest-path "$here/Cargo.toml" --target $target --target-dir "$out/target" ${features:+--features $features} \
        ${4:+--config "target.$target.rustflags = ['-Ctarget-cpu=$4']"}
    cp "$out/target/$target/release/libct_crates.a" "$out/crates.a" ;;
taint) features=taint CARGO_PROFILE_RELEASE_DEBUG=line-tables-only bash "$0" build "$out" "" $3; tool=steptaint; file=$out/0/crates.so
    [ $(uname -m) = x86_64 ] || tool=valgrind base=-Wl,-Ttext-segment=0x40000000  # loaded at the addresses that objdump shows
    make -s -C "$ct/$tool" OUT="$out/build"; bash "$ct/link.sh" "$out" crates "$out/crates.a" -lpthread -ldl -lm $base
    if [ $tool = steptaint ]; then { cat "$here/accept-taint.txt"; python3 "$here/panics.py" "$file"; } > "$out/accept.txt"
    else python3 "$here/panics.py" "$file" "$here/accept-taint.txt" > "$out/accept.txt"; strip -g "$file"; fi
    taint() { python3 "$ct/$tool"/*taint.py "$file" --build "$out/build" --inputs "$here/classes.py" --accept "$out/accept.txt" "$@"; }
    # The planted leaks have to be reported. On x86-64 the other calls also have to keep one path on all secrets, at accepted places too.
    [ "$(taint --only ' planted ' "${@:4}" | tee /dev/stderr | grep -c '^FAIL')" = 2 ] || { echo "FAIL: a planted leak was not found"; exit 1; }
    taint --only '^\S+ (?!planted)\S+ (?!step_)' $([ $tool = valgrind ] || echo --one-path) "${@:4}" ;;
time) shift 2; make -s -C "$ct" OUT="$out/build"; bash "$ct/link.sh" "$out" crates "$out/crates.a" -lpthread -ldl -lm
    # safe: the last line of the log gives the verdict
    python3 "$ct/run.py" "$out/time" "$out/@/crates.so" --build "$out/build" --inputs "$here/classes.py" "$@" | tee "$out/log" || true
    # The planted leaks have to differ, and the plain loops may.
    ! grep ',planted,' "$out/time/cells.csv" | grep -qv ,differs, || { echo "FAIL: a planted leak was not found"; exit 1; }
    read -r verdict cells < <(tail -n 1 "$out/log" | sed -E 's/ [^ ]*\.(planted|plain)\.[^ ]*//g')
    case "$verdict $cells" in "FAIL " | "INCOMPLETE " | PASS*) echo PASS ;; *) echo "$verdict $cells"; exit 1 ;; esac ;;
esac
