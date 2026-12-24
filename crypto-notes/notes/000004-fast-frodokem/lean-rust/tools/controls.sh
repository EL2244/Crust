#!/bin/bash
# controls.sh rust DIR   translates the crate with one fault at a time, at the places that need edits.sh or draws.py, into DIR/1, DIR/2, ..
# controls.sh lean DIR   each translation has to differ from Rust/Gen and to fail cosim.sh
# controls.sh proofs DIR   each translation has to break a proof in the file of the first column; needs a build
set -uo pipefail
[[ $# == 2 && $1 =~ ^(rust|lean|proofs)$ ]] || { echo "controls.sh rust|lean|proofs DIR" >&2; exit 2; }
here=$(cd "$(dirname "$0")/.." && pwd); dir=$(mkdir -p "$2" && cd "$2" && pwd) || exit; n=0 bad=0
while IFS='|' read -r proof file from to; do
  n=$((n + 1))
  if [ "$1" = rust ]; then
    rm -rf "${dir:?}/${n:?}"; mkdir -p "$dir"/$n/code; cp -r "$here"/../code/{src,.cargo,Cargo.toml,Cargo.lock} "$dir"/$n/code
    python3 -c 'import sys; f, a, b = (x.replace(r"\n", "\n") for x in sys.argv[1:]); s = open(f).read(); assert s.count(a) == 1, a; open(f, "w").write(s.replace(a, b))' "$dir"/$n/code/src/"$file" "$from" "$to" &&
      "$here"/tools/translate.sh --to "$dir"/$n "$dir"/$n/code || bad=1
    rm -rf "${dir:?}/${n:?}/code"
  elif [ "$1" = proofs ]; then
    copy=$dir/$n/tree/notes/note; rm -rf "${dir:?}/${n:?}/tree"; mkdir -p "$copy"; cp -a "$here" "$copy"/; cp "$dir"/$n/*.lean "$copy"/lean-rust/Rust/Gen
    ln -s "${here%/*}"/lean "$copy"/; ln -s "${here%/*/*}"/* "$copy"/../; ln -s "${here%/*/*/*}"/tools "$dir"/$n/tree/
    (cd "$copy"/lean-rust && lake build +Rust.${proof//\//.}) > "$dir"/$n/proofs.log 2>&1
    if grep "^error: Rust/$proof.lean" "$dir"/$n/proofs.log | grep -qviE 'timeout|heartbeats|recursion'; then echo "refused: $file $to (Rust/$proof.lean)"; else echo "PASSED: $file $to"; bad=1; fi
    rm -rf "${dir:?}/${n:?}/tree"
  elif cmp -s "$dir"/$n/Funs.lean "$here"/Rust/Gen/Funs.lean || SETS='^FrodoKEM-640' OBJECTS=$dir/objects "$here"/tools/cosim.sh "$dir"/$n/run "$dir"/$n > "$dir"/$n/log 2>&1 ||
    ! grep -q '^differs' "$dir"/$n/log; then echo "PASSED: $file $to"; bad=1
  else echo "refused: $file $to ($(grep -m 1 ^differs "$dir"/$n/log))"; fi
done << 'E'
Proof/Code/Bytes|bytes.rs|window[i] = src[i];|window[i] = src[i] & 0x7f;
Proof/Code/Bytes|bytes.rs|let (_, tail) = dst.split_at_mut(to);|let (_, tail) = dst.split_at_mut(to & !1 & !16);
Proof/Code/Hash|frodo/hash.rs|s[l] ^= load_le64(b, 8 * l);|s[l] ^= load_le64(b, 8 * (l & !16));
Proof/Code/Rows|frodo/rows.rs|            s[l] = 0;|            s[l] = 1;
Proof/Code/Tail|frodo/tail.rs|(written + len, read + absorbed)|(written + len, read + len)
Proof/Code/Tail|frodo/tail.rs|let (_, input) = message.split_at(read);|let (_, input) = message.split_at(read & !8);
Proof/Code/CodecPack|frodo/codec.rs|if h == 0 { (x0, x1, x2, x3) }|if h == 0 { (x1, x0, x2, x3) }
Proof/Code/CodecWords|frodo/codec.rs|m.len() != 128 {|m.len() != 127 {
Proof/Code/CodecWords|frodo/codec.rs|load_le64(r, 8 * l));|load_le64(r, 8 * (l & !64)));
Proof/Code/Draw|frodo/mod.rs|if unwritten.declassify() {|if !unwritten.declassify() {
Proof/Code/Draw|frodo/mod.rs|    crate::rng::fill(out)?;|    crate::rng::fill(out)?;\n    crate::rng::fill(out)?;
Proof/Code/Api|frodo/mod.rs|encapsulate(set, key)?;|encapsulate(set, key)?;\n    let _ = crate::rng::fill(&mut [0; 16]);
Proof/Code/Api|frodo/mod.rs|let (seed, _) = bytes.expose().split_at(set.seed_len());|let (_, seed) = bytes.expose().split_at(DRAW_LEN - set.seed_len());
Proof/Code/Methods|frodo/mod.rs|ephemeral: false,|ephemeral: true,
Solution|frodo/mod.rs|Aes,\n    name: "FrodoKEM-640|Shake,\n    name: "FrodoKEM-640
Proof/Code/Hash|frodo/hash.rs|if out.len() != input.len() {|if out.len() == input.len() {
E
# A second read that Aeneas merges with the first has to fail the comparison with the translation that keeps equal calls.
if [ "$1" = rust ]; then
  rm -rf "${dir:?}/merged"; mkdir "$dir"/merged; cp -r "$here"/../code/{src,.cargo,Cargo.toml,Cargo.lock} "$dir"/merged
  sed -i 's/^    let (ct, ss) = encapsulate(set, key)?;/    let _ = encapsulate(set, key);\n&/' "$dir"/merged/src/frodo/mod.rs
  "$here"/tools/translate.sh --calls "$dir"/merged > "$dir"/merged.log 2>&1
  if [ $? = 3 ]; then echo "refused: a second call of encapsulate (translate.sh --calls)"; else echo "PASSED: a second call of encapsulate"; bad=1; fi
  rm -rf "${dir:?}/merged"
fi
exit $bad
