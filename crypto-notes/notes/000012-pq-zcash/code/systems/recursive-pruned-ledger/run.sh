#!/bin/sh
# Writes the .out files (Python 3, no packages). JOBS sets the number of processes.
set -e; cd "$(dirname "$0")"; P=python3; export PYTHONHASHSEED=1
$P figures.py > figures.out
$P bindings.py > bindings.out
$P rule_attacks.py > rule_attacks.out
$P aimed_attacks.py > aimed_attacks.out
$P base_attacks.py > base_attacks.out
$P replay_bounds.py > replay_bounds.out
$P salts.py > salts.out
$P address_tag.py > address_tag.out
$P quorum_cases.py 16 > quorum_cases.out
$P node_table.py 6000 > node_table.out
for r in e sp; do echo mode $r; ROW=$r $P hop_graph.py 150; done > hop_graph.out
$P memo_frames.py 100 > memo_frames.out
($P authority.py full 0 6000; $P authority.py power 400) > authority.out
(KEYS=hostile PADA=1 $P memo_pairs.py 900 80; KEYS=hostile $P memo_pairs.py 270 60) > memo_pairs_keys.out
($P memo_pairs.py 3600 80; ROW=e $P memo_pairs.py 1260 60) > memo_pairs.out
($P memo_pairs.py 90 60 zero rcm text inner spends account nf lateshow viewed ownacct toldacct; $P memo_pairs.py 360 60 exposed) > memo_pairs_drop.out
$P memo_search.py 0 9 > memo_search.out
$P memo_search.py 0 1 sCm sKey sBox sVer sPk sValid pad2.0 pad2.2 pad4.0 pad4.1 pad5.0 pad6.1+pad7.1 > memo_search_mutants.out
$P tally.py > tally.out
$P cache_closure.py hsAn hsLift hsTe hKey hLo bdIn svKey upLd upAn > cache_closure.out
$P walks.py full 0 12000 > walks_full.out
$P walks.py power 10 > walks_power.out
(for m in traces base "salt 1 6" "auth 0 6000" "walk 0 4000"; do $P mirror_keys.py $m; done; echo 'control, mirror places counted as sound: alarms expected'; for m in "auth 0 100" "walk 0 100"; do NOTLOST=1 $P mirror_keys.py $m; done) > mirror_keys.out
