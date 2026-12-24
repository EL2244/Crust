#!/bin/bash
# go.sh : builds the plug with go (c-shared), four function layouts (-randlayout).
# WHAT="x86 arm CPU.." (default: x86 arm); x86, arm run on every CPU; CPU goes to NAME-tuned.CPU.  OUT= other output name, PGO= profile or off, LEVEL= GOAMD64/GOARM64, GC= -gcflags, LD= more -ldflags, LAY=0123
set -e; G0=$GC; NAME=$(basename $PWD)
for w in ${WHAT:-x86 arm}; do
  lv=; pgo=off; GC=$G0; o=${OUT:-$NAME}
  case $w in x86|arm) a=$w;; *) o=${OUT:-$NAME-tuned}.$w; . ./tuned.sh;; esac
  [ -n "$LEVEL" ] && lv=$LEVEL; [ -n "$PGO" ] && pgo=$PGO
  if [ $a = x86 ]; then e="GOARCH=amd64 GOAMD64=${lv:-v1}"; else e="GOARCH=arm64 GOARM64=${lv:-v8.0}"; fi
  for n in $(echo ${LAY:-0123} | fold -w1); do
    r=; [ $n = 0 ] || r=-randlayout=$n
    env $e CGO_ENABLED=1 CC=$CMP/cc/gcc14-$a GOFLAGS=-p=3 go build -trimpath -buildvcs=false -buildmode=c-shared -pgo=$pgo ${GC:+-gcflags=all=$GC} ${TAGS:+-tags=$TAGS} -ldflags="-w -checklinkname=0 $r $LD" -o $CMP/so/${o%%.*}-$n.so .
    rm -f "${CMP:?}/so/${o%%.*}-$n.h"
  done
  readelf -d $CMP/so/${o%%.*}-0.so | grep -E 'NEEDED|RPATH|RUNPATH|TEXTREL'
done
