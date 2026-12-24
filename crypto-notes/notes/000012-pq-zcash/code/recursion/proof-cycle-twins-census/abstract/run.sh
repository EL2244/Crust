#!/bin/sh
# Writes every output of this folder. Quoted arguments are digest bits and a prime, then flags (see ../README.md).
p=python3
$p honest.py > honest.out
(for a in "10 521" "12 1021" "14 4099"; do $p hostile.py 5000 $a; done) > hostile.out
(for a in "10 521" "12 1021" "14 4099"; do $p hostile.py 5000 $a com; done) > hostile_game.out
$p mutants.py > mutants.out
$p omitted_calls.py > omitted_calls.out
($p loops.py 30000 10 2147483647 0 com; $p loops.py 20000 12 2147483647 1 com; $p loops.py 40 4 37 0) > loops.out
$p windows.py 100 > windows.out
(for a in "10 521" "12 1021 nofold" "13 131"; do $p committed.py t 1500 $a; done; $p committed.py m) > committed.out
(for a in "10 521" "12 1021 com" "10 521 nocol"; do $p light_gates.py 700 $a; done) > light_gates.out
($p stops.py loop; TA=4 $p stops.py abort) > stops.out
TA=4 $p releases.py > releases.out
(for a in "11 521" "13 2039" "9 521 free"; do TA=4 $p blank_leaves.py 2000 $a; done) > blank_leaves.out
