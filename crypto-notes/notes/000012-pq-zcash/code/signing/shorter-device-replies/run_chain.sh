# run_chain.sh : the table of the test chain, both proofs and both builds of the device (run_chain.out). Needs what the chain's README lists.
cd "$(dirname "$0")"; ulimit -s 262144
echo "processor:$(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2)"
[ -e ../../systems/logged-design/chain/build/lib/libap22.so ] || bash ../../systems/logged-design/chain/build.sh
for ap in 30 22; do for lean in 0 1; do AP=$ap LEAN=$lean python3 in_chain.py $([ $lean = 0 ] && echo time) | grep -v ^image; done; done
