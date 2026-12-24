#!/bin/bash
# cargo.sh [SRC] : builds the plug of the current folder.  WHAT="x86 arm CPU.." (default: x86 arm), NAME= output name, CARGO_ARGS, XFLAGS (extra rustc flags), LTO (fat|thin|false), CGU
# x86, arm: runs on every CPU of the architecture.  CPU: -C target-cpu for that CPU, into NAME-tuned.CPU
# FLAGS_x86, FLAGS_<CPU>: rustc flags in place of the default for that target
set -e; P=$PWD; NAME=${NAME:-$(basename $P)}; [ -n "$1" ] && ln -sfn "$1" $P/src-lib
export CARGO_PROFILE_RELEASE_LTO=${LTO:-fat} CARGO_PROFILE_RELEASE_CODEGEN_UNITS=${CGU:-1} CARGO_PROFILE_RELEASE_OPT_LEVEL=${OPT:-3} CARGO_PROFILE_RELEASE_PANIC=${PANIC:-abort}
for w in ${WHAT:-x86 arm}; do
  case $w in x86|arm) a=$w; o=$NAME; f=;; neoverse*) a=arm; o=$NAME-tuned.$w; f="-Ctarget-cpu=$w";; *) a=x86; o=$NAME-tuned.$w; f="-Ctarget-cpu=$w";; esac
  want $o $a || continue; v=FLAGS_${w//-/_}; [ -n "${!v}" ] && f=${!v}
  [ -n "$OUT" ] && o=${o/$NAME-tuned/$OUT}
  t=x86_64-unknown-linux-gnu; [ $a = arm ] && t=aarch64-unknown-linux-gnu
  export CC_x86_64_unknown_linux_gnu=$CMP/cc/gcc14-x86 CC_aarch64_unknown_linux_gnu=$CMP/cc/gcc14-arm
  D=$CMP/build/$o-$a
  RUSTFLAGS="$f $XFLAGS" CARGO_TARGET_DIR=$D cargo build -q --release --locked -j${J:-4} --target $t $CARGO_ARGS
  plug-link $o $a $D/$t/release/libplug.a
done
