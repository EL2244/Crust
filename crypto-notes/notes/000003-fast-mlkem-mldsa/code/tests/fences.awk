# Fences change no result, nor does a fall into the next function, so these are read from the text: awk -f tests/fences.awk asm/*/*.S
function need(ok, what) { seen++; if (!ok) { print "FAIL " name ": " what; bad = 1 } }
/^FASTP_(LOCAL|STATIC)/ { name = $2 }
/^  [a-z.]/ && !/^  \.(cfi|p2align)/ {
  if ($1 == "retq" && name ~ /dsa_(aim|hint_c)_avx|edge_enter_x86/) need(last == "lfence", "no lfence before the return")
  if ($1 == "ldmxcsr" && name ~ /edge_leave/) need(last == "lfence", "no lfence before the mode is restored")
  if ($1 == "ret" && name ~ /edge_enter_dit$/) need(before " " last == "dsb nsh isb", "no barrier before the return")
  if ($1 == "ret" && name ~ /edge_enter_dit_sb$/) need(last == ".inst 0xd50330ff", "no barrier before the return")
  before = last; last = $1 ($2 == "" ? "" : " " $2)
}
/^FASTP_END/ && last !~ /^(retq?|jmp|b)( |$)/ { print "FAIL " name ": no return at the end"; bad = 1 }
END { if (ARGC > 2 && seen != 12) { print "FAIL " seen " places, not 12"; bad = 1 } exit bad }
