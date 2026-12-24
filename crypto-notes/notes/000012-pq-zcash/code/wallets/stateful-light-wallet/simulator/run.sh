#!/bin/sh
# regenerates every .out file; JOBS sets the number of parallel processes; scenes.out is run with Wphi off, which otherwise covers several rules of Wipe
python3 joint_runs.py 24 100 base > joint_runs.out
python3 joint_table.py > joint_table.out
SET='dict(bar=0)' python3 joint_runs.py 24 100 base > joint_runs_unbarred.out
python3 joint_runs.py 16 100 ctl > joint_controls.out
python3 payment_runs.py 24 100 base > payment_runs.out
python3 payment_runs.py 16 100 ctl > payment_controls.out
for k in load loans waits; do python3 daily_runs.py $k > daily_$k.out; done
SET='dict(Wphi=0)' python3 scenes.py payment_wallet > scenes.out
for p in pairs busy_pairs random_pairs lock_pairs reanchor; do python3 $p.py payment_wallet > $p.out; done
for p in history_pairs session_pairs turn_pairs short_sessions short_tables false_hit late_numbers retries credit_lag; do python3 $p.py joint_wallet > $p.out; done
