# Sizes for all.sh.
CASES=$(size "3of5 3of7" "3of5 3of7 5of9 3of15 17of25"); MORE=$(size "faults committees empty" "faults phases overlap committees shifts empty"); EMPTY=3of7-empty
KEYS="3of5-keygen 3of7-reshare"; BATCHES="3of7-packed 3of7-phases-1 3of15-packed"; AIMS="aim asm:12"
STORES="3 1 32 0 0 0
3 1 32 2 8 1
7 3 32 1 0 2
33 8 32 5 20 0
64 31 32 63 0 0
100 33 32 0 0 1
128 1 32 127 0 0
128 62 32 3 30 0"
LARGE=17of25-packed; REC25="17 8 25 32 5 17"; OTHER=chained-65; JUDGE="2 3"; BADKEY=
RECORDS="r5.coord tests/record.py 3 1 5 32 2 3
r7.coord tests/record.py 3 1 7 32 3 4
r25.coord tests/record.py 17 8 25 32 5 17
r9 honest/tests/record2.py"; PLANTED=$O/r5.coord
BITS="3 1 5 2 4
3 1 7 3 7
17 8 25 5 6"; MARGINS=1
LOWER='s/j_sumsq_r <= 930/j_sumsq_r <= 600/'; LOWSCEN=packed5; LEAKS=27
TIMES="3of5 3 1 5 32 2 3
17of25 17 8 25 32 5 17
67of100 67 33 100 32 16 67"
