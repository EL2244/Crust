#!/bin/bash
# test.sh RELEASE : Protocol S on the list of one entry of a release (run.sh DIR release makes DIR/r/ten). The values come
# from proof-node's own evaluation of the tables at random points.
B=$(cd "$(dirname "$0")/.."; pwd)/bin; cd "$1" || exit
$B/tables test full entry 0:B.pg 1:O.pg 2:X.pg 3:TW.pg 4:TN.pg 5:E.pg 6:E2.pg 7:M.pg 8:Z.pg 14:F.pg 15:U.pg
