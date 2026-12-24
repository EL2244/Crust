#!/bin/sh
# efforts.sh LOG..: takes the efforts of the plans from logs of lake build into efforts.txt
cd "$(dirname "$0")"; { grep -ah 'Plan: [1-9][0-9]* parts, effort' "$@" | sed 's/.*X86\.\(\w*\)Plan: \([0-9]*\) parts, effort \([0-9]*\).*/\1 \2 \3/' | awk '{ m = 14 * $2 - 14; print $1, ($3 < m ? $3 : m < 0 ? 0 : m) }'; cat efforts.txt; } | sort -suk1,1 > e.new; mv e.new efforts.txt
