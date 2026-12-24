# limits.sh DIR : where the validator stops. It needs the chains of chains.sh in DIR, and the full block of run.sh in DIR/../full
cd "$(dirname "$0")"; D=$1; W=$D/../limits; rm -rf "$W"; mkdir -p $W; export QUIET=1; strip(){ sed 's/ ms [0-9][0-9]*//; s/ [0-9]* ms//g'; }
echo "files whose second proof type and second branch no payment can satisfy:"; python3 export_files.py $D/cross.ch $W/bad; set -- $(head -1 $D/cross.ch | grep -o '"bd": "[0-9a-f]*' | cut -c8-)
python3 unsatisfiable.py $W/bad/$1/{full,pair}1 $W/bad/$2/{full,pair}0; build/rename $D/cross.ch $W/bad $W/renamed; READY=1 build/validate $W/renamed/empty.ch $W/renamed | strip
echo "a record that schedules the second stage at height 20:"; BR=0:Q:64,20:M:64 REAL=lans STOPS=6 LEN=20 SIZES=0,1 python3 honest.py $W/switch > /dev/null; python3 export_files.py $W/switch.ch $W/files; build/validate $W/switch.ch $W/files | strip
echo "the same chain with the schedule left out:"; LEAVE=1 build/validate $W/switch.ch $W/files | strip
echo "least stack for the full block, among 32 to 512 MB:"; for s in 32 64 96 128 192 256 384 512; do LEAN_STACK_SIZE_KB=$((s * 1024)) build/validate $D/../full/full.ch $D/../full/files 2>/dev/null | grep -q "differ 0" && echo $s && break; done
for k in zeros mints forms; do python3 junk.py $D/cross.ch $W/junk.ch $k 50; echo "junk block of 50 MB ($k):" $(/usr/bin/time -f "%M kB" build/validate $W/junk.ch 2>&1 | strip) "; on a stack of 256 MB:" $(LEAN_STACK_SIZE_KB=262144 build/validate $W/junk.ch 2>&1 | head -1 | strip); done
