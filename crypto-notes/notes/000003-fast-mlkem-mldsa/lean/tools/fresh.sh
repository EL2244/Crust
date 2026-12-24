#!/bin/sh
# Lake does not see the files that modules read: this removes the compiled modules whose files have changed since their build.
cd "$(dirname "$0")/.." || exit 1; mkdir -p .lake/fresh
for m in $(grep -rlE '^(x86_program|a64_program|c_program|c_text) ' Gen Proof Witness --include=*.lean); do
  h=$(sed -nE 's/^(x86_program|a64_program|c_program|c_text) .* "([^"]*)"( seen_by .*)?$/\2/p' $m | (cd "$(dirname "$m")" && xargs cat) | cksum); s=.lake/fresh/$(echo $m | tr / .)
  [ "$(cat $s 2> /dev/null)" = "$h" ] || { rm -f ".lake/build/lib/lean/${m%.lean}".*; echo "$h" > $s; }
done
