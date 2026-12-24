# For printed.sh and written.sh, whose arguments are PROGRAM PART STAGE. They work in the folder out of a changed copy of the note (../../../mutants.toml).
K=$(realpath "$(dirname "$0")/.."); M=$(realpath $K/../$1/moulin); H=$M/tests; O=$PWD/out; F=${FIXED:-$HOME/.cache/threshold-ml-dsa/fixed}/$1; P=python3; part=$2
export RUSTUP_TOOLCHAIN=$(cd "$K" && rustc --print sysroot) JOBS=${INNER:-1} FIRST=1 OMP_NUM_THREADS=1 OMP_WAIT_POLICY=passive ASAN_OPTIONS=detect_leaks=0 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 NUMBA_CACHE_DIR=$F/numba TRACES=$F/traces
ulimit -S -s 1000000; ulimit -S -t 900; set -o pipefail; mkdir -p "$O" && cd "$O" || exit 2
quorum() { [ -d $M/gen-phase ]; }
fresh() { rm -rf w; mkdir -p w/log; cd w || exit 2; local f; for f in traces b t c-rust c-asan c-clang3 blind other e ready; do [ ! -e $F/$f ] || ln -s $F/$f $f; done; cp -r $F/c c; cp $F/log/*.done log 2> /dev/null; }
rows() { ROWS=$1 bash $H/all.sh . quick "${@:2}" && find . -type p,s -delete; }
