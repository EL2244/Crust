# run.sh : the cases of network.py; pool_cases.py and the default list of relay_cases.py in both stages. REAL=lans: network.py and the pool cases marked real, on real proofs of all four kinds; J = processes
cd "$(dirname "$0")"; d=build/log$REAL; mkdir -p $d; ulimit -s 262144; S=64+128+256; if [ "$REAL" ]; then S=64; export NB=2 RATE=20 NM=400 THR=1; else export NB=6 NM=1200; fi
C="capsM capsQ reorg doom branch half junk withheld base lists few flood stop direct self shards views"; [ "$REAL" ] || C="$C relayM relayQ"
echo $C | tr ' ' '\n' | xargs -P${J:-2} -I{} sh -c "case {} in capsM) BR=0:M:$S python3 pool_cases.py;; capsQ) BR=0:Q:$S python3 pool_cases.py;; relayM) BR=0:M:$S python3 relay_cases.py | sed 1d;; relayQ) BR=0:Q:$S python3 relay_cases.py | sed 1d;; *) python3 network.py {};; esac > $d/{}.out 2>&1"
for c in $C; do grep -q "^${c%[MQ]} OK" $d/$c.out || { echo FAIL $c $(tail -1 $d/$c.out | cut -c1-200); bad=1; }; done
echo runs passed $(cat $d/*.out | grep -c "^[a-z0-9]* OK") of $(echo $C | wc -w), checks $(cat $d/*.out | grep -c " ok$"); grep -h "^caps" $d/caps*.out; exit ${bad:-0}
