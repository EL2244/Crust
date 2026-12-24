#!/bin/sh
# Times the KEMs and the trials of a cell on one core, with AVX2 and with SSE2, and counts the device's operations; prints scan.out.
# Each time is the least of five medians.
cd "$(dirname "$0")/../../shared/cell-prototype" || exit 1
keep() { grep -E '^==|^dtk Dec.*filler|^cell: |^device: (SHOW|check|input)|^Enc|^Addr' | sed 's/ p10.*| / | /'; }
least() { awk '/^==/ { set = $0 } { k = set substr($0, 1, 38); t = substr($0, 47) + 0
  if (!(k in line)) { order[n++] = k; line[k] = $0; best[k] = t } else if (t < best[k]) { line[k] = $0; best[k] = t } }
  END { for (i = 0; i < n; i++) print line[order[i]] }'; }
grep -m1 'model name' /proc/cpuinfo
for cpu in x86-64-v3 x86-64; do
  RUSTFLAGS="-C target-cpu=$cpu" cargo build -q --release --target-dir target/$cpu -p delivery --bin kem 2> /dev/null || exit 1
  echo "# $cpu"
  for k in l34 l35 mk; do
    o=$(for i in 1 2 3 4 5; do target/$cpu/release/kem $k || exit 1; done) || exit 1; printf '%s\n' "$o" | keep | least
  done
done
