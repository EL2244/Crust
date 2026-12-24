#!/bin/sh
cc -O2 -o filter filter.c -lm || exit 1
echo "# bits"; for b in 6 7 8 9 10 12 14 16 18 20 24; do ./filter 576000 $b 8 4096; done
echo "# ribbon shards"; for s in 128 256 512 1024 2048 8192 16384; do ./filter 576000 9 0 $s | sed 's/.*ribbon/ribbon/'; done
echo "# set sizes"; for n in 750 48000 288000 3072000; do ./filter $n 9 8 4096; done
rm -f filter
