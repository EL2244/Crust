#!/bin/sh
# Builds both programs, then writes test.out and bench.out. RUN may name a command that pins a program to one core.
set -e
cd "$(dirname "$0")"
sh build.sh test bench
build/test > test.out
{
    grep -m1 'model name' /proc/cpuinfo | sed 's/.*: /One core of: /'
    for n in 256 512 1024 2048 4096 8192; do for flow in fts stf; do $RUN build/bench $flow $n; done; done
    for n in 4096 8192; do for colors in 1 2 4; do $RUN build/bench clue $n $colors; done; done
} > bench.out
