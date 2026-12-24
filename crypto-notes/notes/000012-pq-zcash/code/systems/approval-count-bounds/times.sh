# times.sh: builds and runs the timed programs on one core; the output is times.out. SSL and SSLLIB are as in ../logged-design/chain/build.sh.
cd "$(dirname "$0")" || exit 1; B=$(mktemp -d) || exit 1; trap 'rm -r "$B"' EXIT; L="${SSL:+-I$SSL} ${SSLLIB:+-L$SSLLIB -Wl,-rpath,$SSLLIB} -lcrypto"
g++ -O3 -march=native -mprefer-vector-width=512 -fno-strict-aliasing -w -I../logged-design/chain/approval steps.cpp -o "$B/steps" || exit 1
gcc -O3 -march=native -w action.c -o "$B/action" $L || exit 1
"$B/steps" && "$B/action"
