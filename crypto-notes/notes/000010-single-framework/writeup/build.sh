#!/bin/sh
# Rebuilds ../paper.pdf. Needs TeX Live and Python 3.
set -eu
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1796083200 FORCE_SOURCE_DATE=1
python3 mkbib.py
python3 mklean.py
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
for i in 1 2 3; do
  pdflatex -interaction=nonstopmode -halt-on-error -output-directory "$work" main.tex > "$work/out.txt" || { cat "$work/out.txt" >&2; exit 1; }
done
if grep -E 'undefined|multiply defined' "$work/main.log"; then exit 1; fi
grep -E 'Overfull|too large' "$work/main.log" || true
cp "$work/main.pdf" ../paper.pdf
