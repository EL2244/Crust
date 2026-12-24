# The commands of tfaest that scripts/taint.sh follows. It defines the shell functions tfaest and library, and runs this
# file in an empty directory. The parties listen on 50 ports from PORT on.

# group NAME MEMBERS GUESTS RULE BACKEND PORT: the directories NAME-0, NAME-1, ... with their channel keys.
group() {
    port=$((${PORT:-17500} + $6))
    members= addresses=
    for i in $(seq 0 $(($2 - 1))); do
        members=$members${members:+,}party-$i addresses=$addresses${addresses:+,}127.0.0.1:$((port + i))
    done
    for i in $(seq 0 $(($2 + $3 - 1))); do
        mkdir $1-$i
        printf '%s = %s\n' party $i members $members addresses $addresses reuse-rule $4 backend $5 >$1-$i/config
        for j in $(seq 0 $((i - 1))); do
            tfaest channel-key --output $1-$i/channel-$j.key
            # A link has the same inode, and so the same marks.
            ln $1-$i/channel-$j.key $1-$j/channel-$i.key
        done
    done
}

# together NAME PARTIES COMMAND...: one command at each listed party, with its number in place of %.
# A party written I:TEXT also gets the arguments TEXT, in which + stands for a space.
together() {
    name=$1 parties=$2 jobs= failed=0
    shift 2
    echo "$name $parties: $*"
    for party in $parties; do
        i=${party%%:*}
        tfaest $(echo "$@" | tr % $i) $(echo "$party" | cut -s -d : -f 2 | tr + ' ') --home $name-$i >$name-$i.out &
        jobs="$jobs $!"
    done
    for job in $jobs; do wait $job || failed=1; done
    return $failed
}

# aside COMMAND... runs in the background, and rejoin waits for all such commands.
aside() { "$@" & running="${running:-} $!"; }
rejoin() {
    for job in $running; do wait $job; done
    running=
}

# Marks are filed by inode number, so the shell makes its files before any file is removed.
echo hello >message
aside group a 3 0 overlap rep3 0
aside group b 3 0 allot rep3 10
aside group c 3 0 external rep3 20
aside group d 5 0 overlap shamir 20
aside group e 3 2 external rep3 20
aside group f 7 0 external shamir:dealt 30
aside group g 3 0 external rep3 40
aside group h 3 0 allot rep3 44
mkdir hub
printf '%s\n' '#!/bin/sh' 'echo consent $3' >consent && chmod +x consent
touch hub/config h-hub.out h-0.out h-1.out h-2.out
signed="--message message --signature signature-%"

for set in EM-128f 128f EM-128s 128s; do
    for variant in prime v3; do
        tfaest single-keygen --params $set --variant $variant --public-key $set-$variant.pub --secret-key $set-$variant
        aside tfaest single-sign --secret-key $set-$variant --message message --signature $set-$variant.signature
    done
done
rejoin

# 2 of 3: a quorum of three, both forms of the tree, and every price of a round.
three() {
    together a "0 1 2" keygen --threshold 2
    together a "0 1 2" presign --count 2
    together a "0 1 2" sign --presignature $(head -n 1 a-0.out) $signed
    together a "0 1 2" presign --nodes sketch --round-price high
    together a "0 1 2" sign --presignature $(cat a-0.out) $signed
    tfaest discard --home a-0 --presignature all
}

# An imported key. At each of two signers one received byte is altered: first in the handshake, after which
# the caller tries again, and then in a record, which ends the session.
imported() {
    together b "0:--secret-key+128f-prime 1 2" import --params 128f --threshold 2 --public-key 128f-prime.pub --owner 0
    together b "0 1 2" presign --round-price 0 --signers 0,1 --count 2
    set -- $(cat b-0.out)
    (export TAINT_FLIP=10 && together b "0 1" sign --presignature $1 $signed)
    (export TAINT_FLIP=1260 && ! together b "0 1" sign --presignature $2 $signed)
    tfaest list --home b-0 >/dev/null
    # A damaged record is erased when the store is opened.
    printf x | dd of=b-0/store bs=1 seek=1424 conv=notrunc 2>/dev/null
    [ -z "$(tfaest list --home b-0)" ]
}

# A split key moves to 3 of 5, where four of a pool of five sign, and on to 2 of 3, where two old holders leave.
moved() {
    key="--public-key EM-128f-prime.pub"
    tfaest split --secret-key EM-128f-prime --threshold 2 --homes c-0,c-1,c-2
    together d "0:--old-home+c-0 1:--old-home+c-1 2:--old-home+c-2 3 4" reshare --threshold 3 $key
    together d "0 1 2 3 4" presign
    together d "0 1 2 4" sign --presignature $(cat d-0.out) --signers 0,1,2,4 $signed
    guests=guest-0@127.0.0.1:$((${PORT:-17500} + 23)),guest-1@127.0.0.1:$((${PORT:-17500} + 24))
    together e "0:--old-home+d-0 1 2 3:--old-home+d-3 4:--old-home+d-4" reshare --threshold 2 $key --guests $guests
    together e "0 1 2" confirm $key
}

# FAEST v3 with a helper.
v3() {
    together g "0 1 2" keygen --params 128f --variant v3 --threshold 2 --helpers 1
    together g "0 1 2" sign-v3 --round-price high $signed
}

# The service: three servers, one of them with a policy program, and a coordinator that is asked for two signatures.
# It runs under MemorySanitizer only, for which scripts/taint.sh unmarks the coordinator's messages.
ask() {
    python3 -c 'import socket, sys
client = socket.socket(socket.AF_UNIX)
client.connect("hub/socket")
client.sendall(sys.argv[1].encode() + b"\n")
print(client.makefile().readline())' "$1" 2>/dev/null
}
service() {
    for i in 0 1 2; do
        tfaest channel-key --output hub/channel-$i.key
        ln hub/channel-$i.key h-$i/channel-coordinator.key
    done
    together h "0 1 2" keygen --threshold 2
    ln h-0/public.key hub
    grep -E '^(addresses|reuse-rule)' h-0/config >hub/config
    printf '%s = %s\n' params EM-128f threshold 2 stock 1 timeout-ms 600000 >>hub/config
    servers=
    for i in 0 1 2; do
        tfaest serve --home h-$i --policy $(echo ./consent sign-everything sign-everything | cut -d ' ' -f $((i + 1))) >h-$i.out &
        servers="$servers $!"
    done
    tfaest coordinate --home hub >h-hub.out &
    servers="$servers $!" signed=0
    for try in $(seq 1800); do
        if ask "sign 68656c6c6f" | grep -q '^ok '; then signed=$((signed + 1)); else sleep 1; fi
        [ $signed -lt 2 ] || break
    done
    ask status >/dev/null
    for server in $servers; do pkill -P $server; done
    wait
    [ $signed = 2 ]
}

for part in three imported moved v3; do aside $part; done
[ $tool != msan ] || aside service
aside together f "0 1 2 3 4 5 6" keygen --threshold 4
for part in planted decapsulate rep3 shamir v3 rep3-semi-honest shamir-semi-honest; do aside library $part; done
rejoin
