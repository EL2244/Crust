#!/bin/bash
# bits_faults.sh PACKAGE (relative to this directory; run from proofs/, wordx on the path): injects faults into the Go text; each has to be refused by the parser, the executor or the checker of bits.
W=NistP/GoSmall/Words; t=$(mktemp -d); bad=0
printf 'setBytes66 setBytes66 o i\nfillBytes48 fillBytes48 i o\nleftmost521_128 leftmost521_128 o i\nleftmost384_64 leftmost384_64 o i\n' > $t/j
read s c k m <<< $(sed -n 's/^var \(secret521x6x16\) = shape{columns: \([0-9]*\), teeth: \([0-9]*\), count: \([0-9]*\).*/\1 \2 \3 \4/p' $W/driver.go); echo "d digits_${s}_4 o i" >> $t/j; echo "xorInner xorInner o i" >> $t/j
cat > $t/c.lean <<E
import NistP.GoSmall.Check.Bits
import Isa.Word.Text
open NistP.GoSmall NistP.GoSmall.Bits
#eval show IO Unit from do
  let .ok t := Isa.Word.parseTable (← IO.FS.readFile "$t/j.fn") | IO.println "refused"
  let g (i n w) := t[i]!.2.any (gives · n w)
  IO.println (if g 0 9 (fun j i => ofBytes 66 (64 * j + i)) && g 1 48 (toBytes 48) && g 2 9 (fun j i => ofBytes 128 (1024 - 521 + 64 * j + i)) &&
    g 3 9 (fun j i => ofBytes 64 (512 - 384 + 64 * j + i)) && g 4 $c (marked ⟨$c, $k, $m, 0, 0⟩ true 4) &&
    g 5 128 (fun j i => if i < 8 then (if j < 64 then var (64 * j + i) else const false).xor (const (Nat.testBit 0x36 i)) else const false) then "accepted" else "refused")
E
awk '{print $2}' $t/j > $t/w; go build -o $t/dump $W/dump/main.go
try() { rm -rf $t/p $t/j.fn; cp -r $W/$P $t/p; sed -i -e "$2" $t/p/*.go
  [ -n "$2" ] && diff -rq $t/p $W/$P > /dev/null && { echo "no change: $2"; bad=1; return; }
  r=refused; $t/dump $t/p amd64 json $W/go.txt $t/w $W/driver.go $W/parts.go > $t/d.json 2> /dev/null && wordx table $t/d.json $t/j > /dev/null 2>&1 && r=$(lake env lean $t/c.lean)
  echo "$r: $2"; [ "$r" = $1 ] || bad=1; }
P=$1; try accepted ''
for f in 's/w\[i\]<<8 | uint64(x)/w[i]<<7 | uint64(x)/' 's/PutUint64(b\[len(b)-8:\], w\[i\])/PutUint64(b[len(b)-8:], w[0])/' 's/excess > 0/excess > 7/' 's/<<(64-n)/<<(63-n)/' \
  's/w\[8\] >>= n/w[8] >>= 6/' 's/min(len(b), c.size)/min(len(b), c.size-1)/' 's/s.first(m+1)-1/s.first(m+1)/' 's/0x2000_4000_8001/0x2000_4001_0001/' \
  's/place%64 > 60/place%64 > 62/' 's/minus<<high-minus/minus<<high/' 's/(ones<<high)/(ones<<high<<1)/' 's/four >> (16 \* i)/four >> (15 * i)/' 's/| minus | marks/| minus/' 's/| minus | marks/| minus | marks ^ s.offset[0]/' \
  's/^\te.setBytes(b)$/\te.setBytes(b); e[0] ^= c.rr[0]/' \
  's/block\[64+j:\], pad/block[64+j:], 0/' 's/LittleEndian.Uint64(k\[j:\])/BigEndian.Uint64(k[j:])/' 's/j < 64; j += 8/j < 56; j += 8/'; do try refused "$f"; done
rm -rf $t; exit $bad
