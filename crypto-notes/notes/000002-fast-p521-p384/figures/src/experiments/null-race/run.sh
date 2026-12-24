#!/bin/sh
# run.sh lib.so symbol core processes pairs > raw.txt : each process gets two fresh copies of the file.
set -eu
here=$(dirname "$0"); d=$(mktemp -d); trap 'rm -r "$d"' EXIT
cc -O2 -DWINDOW=16 -o $d/race $here/race.c -ldl
for i in $(seq $4); do
  cp $1 $d/a$i.so; cp $1 $d/b$i.so; echo "# process $i"
  taskset -c $3 $d/race $d/a$i.so $d/b$i.so $2 $5
done
