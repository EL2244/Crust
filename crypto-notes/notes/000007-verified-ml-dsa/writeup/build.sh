#!/bin/sh
# Writes refs.tex from refs.bib and builds verified-ml-dsa.pdf.
set -e
cd "$(dirname "$0")"; out=$(mktemp -d); trap 'rm -r "$out"' EXIT
python3 mkbib.py
for i in 1 2 3; do pdflatex -interaction=nonstopmode -halt-on-error -output-directory="$out" main.tex > "$out/log" || { grep -A3 "^!" "$out/log"; exit 1; }; done
cp "$out/main.pdf" verified-ml-dsa.pdf
