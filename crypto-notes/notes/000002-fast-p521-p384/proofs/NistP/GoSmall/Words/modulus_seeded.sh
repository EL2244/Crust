#!/bin/bash
# modulus_seeded.sh PACKAGE (go), in the Lake directory: one fault at a time in modulus.go or the constants; parts, word functions and
# certificates are made anew, in GoSmall/Seed; the build has to fail. The first line is a harmless change and has to pass.
S=NistP/GoSmall/Seed; C=.lake/seeded; want=passes; bad=0; W=$(mktemp -d); cp -r NistP/GoSmall/Words/* $W; cp -r ../$1 $W/code
while IFS='|' read -r file from to; do
  rm -rf $S $C .lake/build/lib/lean/$S; mkdir -p $S; cp -r $W/code $C
  cp -r $W/*.go $W/*.py $W/*.txt $W/v*.jobs $W/modulus.jobs $W/modulus.stages $W/certs.sh $W/dump* $W/Modulus?*.lean $S/; rm $S/Modulus{Code,Read,Checked}.lean; : > $S/planes.wanted; : > $S/der.wanted
  for m in Link Kernel KernelRead; do echo "import NistP.GoSmall.Words.$m" > $S/$m.lean; done
  sed -i -E 's/^(import|code) NistP.GoSmall.Words.Modulus/\1 NistP.GoSmall.Seed.Modulus/; s#GoSmall/Words#GoSmall/Seed#g' $S/Modulus*.lean $S/modulus.stages $S/certs.sh
  f=$C/$file; [ $file = driver.go ] && f=$S/driver.go
  F="$from" T="$to" python3 -c 'import os,sys; s=open(sys.argv[1]).read(); assert os.environ["F"] in s; open(sys.argv[1],"w").write(s.replace(os.environ["F"],os.environ["T"],1))' $f || exit 2
  python3 $S/parts.py $C; bash -O nullglob $S/dump.sh $C; a=$(python3 $S/gen.py modulus 2>&1 | grep -c -E 'FAILED|NOT PROVED'); b=$(bash $S/certs.sh 2>&1 | grep -c 'no certificate')
  sed -i 's/kernel_decide/native_decide/' $S/Modulus/*.lean $S/Modulus{Checked,Parts}.lean      # a test of the checks, not a proof
  if lake build NistP.GoSmall.Seed.ModulusMain > .lake/seed.log 2>&1; then r=passes; else r="refused ($a $b $(grep -m1 -o -E 'Seed/[A-Za-z0-9/]+.lean:[0-9]+' .lake/seed.log))"; fi
  echo "$r: $from -> $to"; [ ${r%% *} = $want ] || bad=1; want=refused
done <<'E'
modulus.go|swap := neg & odd|swap := odd & neg
modulus.go|for range 30 {|for range 29 {
modulus.go|t = (t ^ swap) - 1|t = (t ^ swap) - 2
modulus.go|(y+1<<30)>>31|(y+1<<29)>>31
modulus.go|<< 54|<< 55
modulus.go|b.q*a.v + b.r*a.r|b.q*a.v + b.r*a.q
modulus.go|public && g ==|public && d ==
modulus.go|(xs&q+ys&r)<<4|(xs&q+ys&v)<<4
modulus.go|uint64(bc>>63)|uint64(0)
modulus.go|t[len(m)] = over + c|t[len(m)] = over
modulus.go|&^ x.isZero()|& ^uint64(0)
modulus.go|keep := -z.sub|keep := z.sub
modulus.go|-or)>>63 ^ 1|or)>>63 ^ 1
driver.go|passes:15|passes:14
modulus.go|:= f[0]^veil, g[0]^veil|:= f[0]^veil, g[0]
modulus.go|int64(blo&mask60)^veil|int64(blo&mask60)
modulus.go|= veil, veil|= veil, 0
modulus.go|*b = *s|*b, _ = *p, s
modulus.go|:= a, b, a, b,|:= a, b, b, a,
modulus.go|m0 := md.limbs|m0 := md.negated
modulus.go|m := a, b, a|m := a, a, a
modulus.go|m[i]&odd, carry|m[i]&^odd, carry
modulus.go|w.shiftRight(1)|w.shiftRight(2)
modulus.go|int64(x&mask60) ^ veil|int64(x&mask60) ^ 0
modulus.go|<<(60-4*i)|<<(59-4*i)
modulus.go|q, low, d)|q, low, c)
driver.go|start:limbs{6148914691236517141|start:limbs{6148914691236517173
E
rm -rf $S $C $W .lake/build/lib/lean/$S; exit $bad
