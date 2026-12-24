#!/bin/bash
# planted.sh COORD_SO RECORD SCRATCH: each planted change of the port must show as a difference
H=$(cd "$(dirname "$0")" && pwd); S=$3; mkdir -p $S/honest/tests; ln -sfn $H/../../ref $S/ref; ln -sfn $H/../../tests $S/tests; cp $H/tie.py $S/honest/tests/
export PYTHONPATH=$H/../../ref
while IFS='|' read -r a b; do
  python3 - "$H/coord_fn.py" "$S/honest/tests/coord_fn.py" "$a" "$b" <<'E'
import sys; t = open(sys.argv[1]).read(); assert t.count(sys.argv[3]) == 1, sys.argv[3]; open(sys.argv[2], 'w').write(t.replace(sys.argv[3], sys.argv[4]))
E
  r=$(python3 $S/honest/tests/tie.py $1 $2 2>&1 | tail -1 | sed 's/.*different/different/' | cut -c1-80); echo "$a -> $b: $r"; [ "$a" = "$b" ] && c=$r || { n=$((n + 1)); [ "$r" = 'different 0' ] || k=$((k + 1)); }
done <<'L'
else bytes(48)|else bytes(48)
rank(m, G.index(i), u) < f]|rank(m, G.index(i), u + 1) < f]
else bytes(48)|else bytes(47) + b'\1'
(6 * s.p + g)|(6 * s.p + g + 1)
 + offs(s.shiftAt(psi, g))) % Q|) % Q
L
echo "$k of $n changes show; no change: $c"; [ "$k" = $n ] && [ "$c" = "different 0" ]
