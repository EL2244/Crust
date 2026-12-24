#!/bin/bash
# unwiped.sh OUT: control for spy.sh. In a copy of the binary, the entry step does not wipe its workspace, and spy.sh must say so.
T=$(dirname "$(realpath "$0")"); A=$([ $(uname -m) = aarch64 ] && echo a64 || echo x64); mkdir -p $1; O=$(realpath $1); cp -r $T/../gen/$A $O/img
python3 $T/../../../../tools/listing.py $O/img $T/../../gen/c/prog.c $O/listing.s || exit 2
python3 - $O/img $A <<'E' || exit 2
import re, sys
d = sys.argv[1]; t = open(d + '/../listing.s').read().split('\nmoulin_j_stepe:')[1]      # the first store of a vector after the call of the body
a, e = map(int, re.search(r'(?s)m_j_stepe .*?\t(?:movdqu xmmword|str q)[^\n]* (\d+)\n[^\n]* (\d+)\n', t).groups()); n = e - a
b = bytearray(open(d + '/image.bin', 'rb').read()); b[a:a + n] = b'\x90' * n if sys.argv[2] == 'x64' else bytes.fromhex('1f2003d5'); open(d + '/image.bin', 'wb').write(b); k = 0
def line(m): global k; n = m[1].count(',') + 1; k += n; return '\t.byte ' + ','.join(map(str, b[k - n:k]))
t = re.sub(r'\t\.byte (.*)', line, open(d + '/image.s').read()); assert k == len(b); open(d + '/image.s', 'w').write(t)
E
cp -r $T/../../caller $O/caller; sed -i '/sha3(h, moulin_image/s/bad |= [^;]*;//' $O/caller/moulin.c      # the calling program would refuse the changed binary
MAKEFLAGS=S=$O/caller bash $T/spy.sh $O $T/../../gen $O/img > $O/out && { echo unseen; exit 1; }
k=$(grep -c '^j_stepe RET bad=[1-9]' $O/spy.log); echo "seen at $k returns of step, $(grep -v '^j_stepe' $O/spy.log | grep -c 'bad=[1-9]\|BAD') findings at other entries"; [ $k != 0 ]
