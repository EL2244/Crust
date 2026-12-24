#!/bin/bash
# build.sh  : WHAT="x86 arm shipped-x86 shipped-arm CPU.." (default: all)
set -e; cd "$(dirname "$0")"; N=rustcrypto
CFG='--cfg=keccak_backend="soft"'
for w in ${WHAT:-x86 arm shipped-x86 shipped-arm graniterapids emeraldrapids sapphirerapids icelake-server cascadelake znver5 znver4 znver3 znver2 znver1 neoverse-v2 neoverse-v1}; do
  export CARGO_PROFILE_RELEASE_LTO=fat CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1 CARGO_PROFILE_RELEASE_PANIC=abort; f=$CFG
  case $w in
    x86|arm) a=$w; o=$N;;
    shipped-*) a=${w#*-}; o=$N-shipped; f=; unset CARGO_PROFILE_RELEASE_LTO CARGO_PROFILE_RELEASE_CODEGEN_UNITS CARGO_PROFILE_RELEASE_PANIC;;
    neoverse*) a=arm; o=$N-tuned.$w; f="$f -Ctarget-cpu=$w";;
    graniterapids|emeraldrapids|sapphirerapids|icelake-server|cascadelake|znver5|znver4) a=x86; o=$N-tuned.$w; f="$f -Ctarget-cpu=$w -Ctarget-feature=-avx512f";;
    *) a=x86; o=$N-tuned.$w; f="$f -Ctarget-cpu=$w";;
  esac
  want $o $a || continue
  t=x86_64-unknown-linux-gnu; [ $a = arm ] && t=aarch64-unknown-linux-gnu
  D=$CMP/build/$o-$a
  RUSTFLAGS="$f" CARGO_TARGET_DIR=$D cargo build -q --release --locked -j${J:-4} --target $t
  plug-link $o $a $D/$t/release/libplug.a
done
