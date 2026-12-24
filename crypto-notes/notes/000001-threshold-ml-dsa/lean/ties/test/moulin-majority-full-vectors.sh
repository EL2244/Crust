#!/bin/bash
# moulin-majority-full-vectors.sh [PLAY...]: runs the translated crate moulin-majority-full on whole sessions and compares it with Rust (see
# moulin-majority-full/README.md).
# three, packed and reshare are compared with the record of examples/transcript.rs, and their points are tested for stops. plain,
# seven, packed-file and nine are compared with vectors/runs.txt. kem compares ML-KEM with its record. tapes, constants and line are controls, which must fail as named. signed
# has the kernel verify the signature of three. With no PLAY it runs three, signed, tapes and constants. CODE names the folder code if it lies elsewhere, and RECORDS a folder that holds
# the records, for a machine without cargo. recompile/build.sh names the other settings. The modules that it builds must hold no
# sorry, and their safe declarations no further axiom. The trusted forms, opaque constants, twins and stubs of each program must be those of moulin-majority-full/trusted.txt.
# A record is stopped after 2 hours, and a run after 12. Exit 0 is a pass.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
code=$(cd "${CODE:-$here/../../../code}" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
ulimit -s unlimited
export FIRST=$here/moulin-majority-full LEAN_STACK_SIZE_KB=2000000
build() { bash "$here/recompile/build.sh" "$@" > "$work/log" 2>&1 || { tail "$work/log"; exit 2; }; }
made() {
  [ ! -x "$work/$1/run" ] || return 0
  build "Replay.$1" "$work/$1"
  ! grep 'declaration uses .sorry' "$work/log" || status=1
  (cd "$work" && grep '' "$1"/{trusted,opaque,twins,stubs}.txt) | LC_ALL=C sort | diff - <(grep "^$1/" "$FIRST/trusted.txt" | LC_ALL=C sort) || status=1
}
record() {
  if [ -n "${RECORDS:-}" ]; then cp "$RECORDS/$1.bin" "$work"; return; fi
  [ -f "$work/$1.bin" ] || (cd "$code" && timeout --foreground 7200 cargo run -q --release --locked -p moulin-majority-full --example transcript -- "$1" "$work/$1.bin" > /dev/null)
}
status=0
expect() { echo "$2: $3"; case $3 in $1*) ;; *) status=1 ;; esac; }
last() { timeout --foreground 43200 "$@" 2>&1 | tail -n 1 || true; }
[ $# -gt 0 ] || set -- three signed tapes constants
for play in "$@"; do
  case $play in
    three | packed | reshare)
      made Session; made Points; record "$play"
      expect pass "$play" "$(REPLAY_POINTS=$work/$play.points last "$work/Session/run" "$play" "$work/$play.bin")"
      expect pass "$play, points" "$(last "$work/Points/run" "$work/$play.points")" ;;
    signed)
      record three
      file=$FIRST/Replay/Signed.lean
      if [ -z "${LEAN_PATH:-}" ]; then (cd "$here/.." && lake build -q +Fips204.Witness.Check +Fips204.Witness.Statement); lean="lake env lean"; else lean=lean; fi
      python3 -c 'import re, sys; b, text = open(sys.argv[1], "rb").read(), open(sys.argv[2]).read()
head = r"import Fips204.Witness.Check\nimport Fips204.Witness.Statement\n/-! [^/\n]* -/\nnamespace Replay\nopen Fips204 Fips204.Witness\ndef signedThree : VerifyCase where\n"
tail = re.escape("""theorem signedThree_check : verifies ml65 signedThree.pk signedThree.msg signedThree.sig signedThree.ctx true = true := by decide +kernel
theorem signedThree_verifies : signedThree.Gives ml65 signedThree.msg true := verifies_spec (.inr (.inl rfl)) signedThree_check
end Replay
""")
values = re.fullmatch(head + "".join(rf"  {x} := hex \d+ 0x(\w+)\n" for x in ("pk", "ctx", "msg", "sig")) + tail, text)
assert all(bytes.fromhex(x) in b for x in values.groups())' "$work/three.bin" "$file" || status=1
      { cat "$file"; echo '#print axioms Replay.signedThree_verifies'; } > "$work/Signed.lean"
      out=$(cd "$here/.." && $lean "$work/Signed.lean" 2>&1) || status=1
      echo "signed: $out"
      [ "$out" = "'Replay.signedThree_verifies' depends on axioms: [propext, Classical.choice, Quot.sound]" ] || status=1 ;;
    tapes)
      made Session; record three
      for tape in 'random 1' 'random 2' 'random 3' 'host 1' label 'random coordinator'; do
        expect 'fail: differs' "control, tape $tape" "$(last "$work/Session/run" three "$work/three.bin" "$tape")"
      done ;;
    constants)
      record three
      while IFS=$'\t' read -r module old new end; do
        build Replay.Session "$work/changed" "Rust.MoulinMajorityFull.Funs.$module" "$old" "$new"
        expect "fail: $end" "control, $new" "$(last "$work/changed/run" three "$work/three.bin")"
      done <<'END'
Field	let i ← x >>> 40#i32	let i ← x >>> 41#i32	step, round 2
Audit	audit.ROWS : Std.Usize := 40#usize	audit.ROWS : Std.Usize := 41#usize	differs
Fips	fips.TAU : Std.Usize := 49#usize	fips.TAU : Std.Usize := 48#usize	differs
END
      ;;
    kem)
      record kem
      mkdir -p "$work/kem/Replay"
      for m in Sha3 KemCore; do (cd "$FIRST" && LEAN_PATH=$work/kem lean -o "$work/kem/Replay/$m.olean" "Replay/$m.lean"); done
      kem() { (cd "$FIRST" && LEAN_PATH=$work/kem last lean --run Replay/KemRun.lean "$1"); }
      expect pass kem "$(kem "$work/kem.bin")"
      # the secret of the first changed ciphertext, and the verdict on the last key
      python3 -c 'import sys; b = bytearray(open(sys.argv[1], "rb").read()); b[4 * 9 + 1632 + 3200 + 2 * 1664 - 1] ^= 1; b[-1] ^= 1; open(sys.argv[2], "wb").write(b)' "$work/kem.bin" "$work/changed.bin"
      expect 'fail: 62 of 64' 'control, two bytes of the record' "$(kem "$work/changed.bin")" ;;
    line)
      made Vectors
      sed '10s/= ./= x/' "$code/moulin/majority-full/vectors/runs.txt" > "$work/runs.txt"
      expect 'fail: differs' 'control, line 10 of the vector file' "$(last "$work/Vectors/run" plain "$work/runs.txt")" ;;
    *)
      made Vectors
      expect pass "$play" "$(last "$work/Vectors/run" "${play%-file}" "$code/moulin/majority-full/vectors/runs.txt")" ;;
  esac
done
exit $status
