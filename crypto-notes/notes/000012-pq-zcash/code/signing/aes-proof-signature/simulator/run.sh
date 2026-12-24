#!/bin/sh
# The simulator runs the reference verifier's own code. Here sed adds two hooks to a copy of signer.h:
#   PROG, a table of programmed points that the hash consults first, for the opened leaves;
#   SIM, a switch that replaces every round message by random bytes. The code then derives V[d] from the
#   check (*), as the verifier does, so this is the sampler of Theorem 2(a), with rand() as its randomness.
cd "$(dirname "$0")" || exit 1; S=../../../shared/aes-signer/suite-c
mkdir -p build && cp $S/relation.h build/ || exit 1
edits() { s=$1; shift; for e; do sed -e "$e" $s | cmp -s - $s && { printf '%s: no match for %s\n' $s "$e" >&2; exit 1; }; set -- "$@" -e "$e"; shift; done; sed "$@" $s || exit 1; }   # sed, and each edit must take
edits $S/signer.h 's|^static D hb3(u64 a,const D&key,const K\*blk,K\*hi=0){|static bool SIM=0;static std::map<std::string,D>PROG;static std::string pkey(u64 a,const D\&k,const K*b){return std::string((char*)\&a,8)+std::string((char*)\&k,32)+std::string((char*)b,64);}\n&if(!PROG.empty()){auto q=PROG.find(pkey(a,key,blk));if(q!=PROG.end())return q->second;}|' 's|if(e)io(msg,8\*n);|if(e\&\&SIM)for(int i=0;i<8*n;i++)((u8*)msg)[i]=rand()>>7;&|' > build/signer.h
g++ -O2 -march=native -std=c++17 -w -Ibuild simulator.cpp -o build/simulator && build/simulator
