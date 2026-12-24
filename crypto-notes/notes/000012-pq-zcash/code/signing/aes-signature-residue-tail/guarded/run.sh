#!/bin/bash
# test vector, bytes over random keys, decoder test, and small samples of the fault campaigns
export PYTHONHASHSEED=0
python3 driver.py > driver.out; IMG=build/plain python3 equal_bytes.py 12 > equal_bytes.out; python3 decoder_test.py | head -1 > decoder_test.out
{ for m in supskip "supreg 1000" "rand 300" "flash 200" "stuck 200" "both 100" stage; do IMG=build/plain python3 campaign.py $m; done; IMG=build/c-nocmp python3 campaign.py rand 300; IMG=build/fixedcoins python3 campaign.py trace 3; } > campaign.out
{ for m in reset "held 256" wipes; do IMG=build/plain python3 campaign.py $m; done; } > weaknesses.out
{ for m in "rand 6000" "pubreg 4000" "supreg 4000" stuckall; do IMG=build/plain python3 campaign.py $m; done; } > sample.out
