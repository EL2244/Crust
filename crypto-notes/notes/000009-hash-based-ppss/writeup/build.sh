#!/bin/sh
# Builds the paper. Usage: build.sh [output.pdf]. Needs latexmk and TeX Live.
set -eu
command -v latexmk > /dev/null || { echo "build.sh needs latexmk" >&2; exit 1; }
export SOURCE_DATE_EPOCH=1796083200 FORCE_SOURCE_DATE=1
out=${1:-$(dirname "$0")/../hash-based-ppss.pdf}
case $out in /*) ;; *) out=$PWD/$out;; esac
cd "$(dirname "$0")"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir="$tmp" main.tex > "$tmp/log" 2>&1 || { tail -20 "$tmp/log"; exit 1; }
if grep -E 'undefined|multiply defined|Overfull .hbox .[0-9]{2,}' "$tmp/main.log"; then exit 1; fi
cp "$tmp/main.pdf" "$out"
