#!/bin/bash
# controls.sh WORK: writes one fault at a time into a copy of the parser; the run of fuzz.py that the line names has to find a text that differs.
set -e; here=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1"; work=$(cd "$1" && pwd); isa=$here/../../../../000015-processor-model/lean/Isa; bad=0
while IFS='|' read -r -u 3 name how file change; do
  w=$work/control; mkdir -p $w; [ ! -f $work/enum.txt ] || cp $work/enum.txt $w; rm -rf "$w/found.jsonl" "$w/copy"; cp -r "$isa" $w/copy; sed -i "$change" $w/copy/$file
  ! cmp -s $w/copy/$file "$isa/$file" || { echo "$name: nothing changed"; exit 1; }
  bash "$here/build.sh" $w $w/copy; python3 "$here/fuzz.py" $w $how > /dev/null
  n=$(python3 "$here/report.py" $w/found.jsonl | sed -n 's/^left: //p'); echo "control, $name: $n texts differ"; [ "$n" -gt 0 ] || bad=1
done 3<<'END'
a leading 0 read as decimal|mutate 12|Lex.lean|/'0' :: _ => none/d
{z} on a source|enum pairs|X86/Parse.lean|/throw "place of a mask"/d
alignment behind a call|mutate 12|Text.lean|s/throw "alignment directly after a call[^"]*"/pure st/
trigraphs|mutate 12|Text.lean|/throw "trigraph"/d
the address of a label before padding|mutate 12|Text.lean|s/if st.padded.contains n then/if false then/
padding of any byte read as NOPs|mutate 12|Text.lean|s/let nops := byte == 0x90 && /let nops := /
the VEX forms of vpmadd52 and vpdpwssd|enum pairs|Text.lean|s/\["vpmadd52", "vpdp"\]/["nothing"]/
a negative count of .skip|mutate 50|Text.lean|s/0 ≤ v && v ≤ 4096/v ≤ 4096/
a label behind a call given to the call|mutate 12|Text.lean|s/(.code st.code.size) with pending/(.code (st.code.size - if st.afterCall then 1 else 0)) with pending/
no nop read behind a call|mutate 12|Text.lean|s/if !maybeEmpty then pure (st.emit { mn := .s .nop, ops := \[\] } f l)/if !maybeEmpty then pure st/
.short read as four bytes|mutate 2|Text.lean|s/".value" => items 2/".value" => items 4/
binary numbers read in base 8|mutate 12|Lex.lean|s/digits 2 (c :: r)/digits 8 (c :: r)/
END
exit $bad
