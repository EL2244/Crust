# Writes every NAME.out. The words luck, A, short and none set the mode. Any other word after the sizes
# is a control, which removes or alters one stop or rule. README.md explains them all.
cd "$(dirname "$0")"; P=python3
for o in "" stubs nofail noamb nolink noname nostale; do $P bytes_simulated.py 0 3000 luck $o; done > bytes_simulated.out
for o in A "A short" "" short "A toldclash" "A short toldclash"; do $P bytes_unprogrammed.py 0 3000 luck $o; done > bytes_unprogrammed.out
{ $P flat_inputless.py 12000 none; $P flat_inputless.py 3000 owner early unnamed pk blind tie stray clash; } > flat_inputless.out
{ $P flat_spends.py 1800 none; $P flat_spends.py 400 owner name dev rep tiea; } > flat_spends.out
{ $P flat_tables.py 1000 .02 none; $P flat_tables.py 900 .3 none; $P flat_tables.py 250 .3 early blind; } > flat_tables.out
$P flat_directed.py > flat_directed.out
$P anchor_index.py > anchor_index.out
