#!/bin/bash
# rerun.sh: after the other generators of Small: the dumps under the layouts of fastp_init_with and the modules on them
set -e; cd "$(dirname "$0")"; ./dump.sh; python3 gen.py More; for g in gen cgen a64 x86 all86 across; do python3 $g.py; done
python3 watch.py
python3 strict.py
python3 all64.py
./both.sh; python3 both.py
python3 lowered.py; python3 plain.py
python3 any.py      # last: it joins what the others prove
