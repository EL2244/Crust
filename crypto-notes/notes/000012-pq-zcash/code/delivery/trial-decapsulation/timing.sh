# Times the scanner and the key-by-key baselines on x86-64, and writes timing.out. Run it pinned to one core: taskset -c 2 bash timing.sh
# A run counts only if the core's other hardware thread stayed idle. Each command gets nine such runs.
# A line gives the median of their nine medians, and the range, in microseconds per record.
cd "$(dirname "$0")"
[ -f bin/baseline ] || {
  for t in c a s; do bash build.sh $t || exit 1; done
  O=every bash build.sh a -DEVERY=1 || exit 1
  cargo build --release --locked --manifest-path baseline/Cargo.toml --target-dir bin/rust && cp bin/rust/release/baseline bin/ || exit 1
}
cpu=$(taskset -cp $$ | sed 's/.* //')
other=$(tr ',-' '\n\n' < /sys/devices/system/cpu/cpu$cpu/topology/thread_siblings_list | grep -vx $cpu)
ticks() { awk -v c=cpu$other '$1==c {print $2+$3+$4+$7+$8+$9, $5+$6}' /proc/stat; } # busy, idle
quiet() { # repeats a command until the other thread is busy for under 5% of its run
  while :; do
    a=($(ticks)); out=$("$@"); b=($(ticks))
    [ -z "$other" ] || [ $((19 * (b[0] - a[0]))) -le $((b[1] - a[1])) ] && break
    sleep 1
  done
  echo "$out"
}
nine() { # label, command: sorts the medians that nine runs print, line by line
  l=$1; shift
  for i in 1 2 3 4 5 6 7 8 9; do quiet "$@" | sed -E 's/^(.*[^ ]) +keys [0-9]+: us a ciphertext.* median ([0-9.]+)/\1|\2/; s/^(variant|reference).* median ([0-9.]+).*/|\2/' | cat -n; done |
    sort -t'|' -k1,1 -k2,2g | awk -F'|' -v l="$l" '{v[++n]=$2} n==9{sub(/^ *[0-9]+\t/,"",$1); printf "%-62s %9.2f  (%.2f to %.2f)\n", l $1, v[5], v[1], v[9]; n=0}'
}
{
  grep -m1 'model name' /proc/cpuinfo | cut -d: -f2
  echo "## the scanner (SR), one account, list of 4, AVX2"
  for m in 1 8 32 128 256; do nine "$m keys" bin/a s 2 $m 256; done
  nine "eight accounts, 64 keys" bin/a s 2 8 256 8
  echo "## list of 4,095"
  for m in 8 32 128 256; do nine "$m keys" bin/a s 2 $m 256 1 4095; done
  nine "eight accounts, 64 keys" bin/a s 2 8 256 8 4095
  echo "## eight keys, other builds"
  nine "re-encrypting under every key (ER, the same batches)" bin/every s 2 8 256
  nine "SSE4" bin/s s 2 8 256
  nine "plain C" bin/c s 2 8 256
  nine "a lone record, AVX2" bin/a s 2 8 1
  nine "a lone record, plain C" bin/c s 2 8 1
  nine "the plain reader of reference.h" bin/a r 2 8 200
  echo "## standard decapsulation, key by key"
  nine "8 keys, " bin/baseline 8 128
  nine "256 keys, " bin/baseline 256 8
  echo "## counts, eight keys: SR, then ER"
  bin/a s 2 8 256 | sed 's/.*open [0-9]* us, //'
  bin/every s 2 8 256 | sed 's/.*open [0-9]* us, //'
} > timing.out
