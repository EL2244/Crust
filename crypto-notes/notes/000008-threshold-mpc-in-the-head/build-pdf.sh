#!/bin/sh
# Builds the paper from tex/.
#
#     sh build-pdf.sh [FILE]    writes paper.pdf, or FILE
#
# Needs TeX Live 2023 and latexmk. On Ubuntu 24.04 these are the packages latexmk, lmodern,
# texlive-latex-recommended and texlive-latex-extra. The date is fixed, so this version of
# TeX Live always gives the same bytes.
set -eu
out=$(realpath "${1:-$(dirname "$0")/paper.pdf}")
cd "$(dirname "$0")"
command -v latexmk > /dev/null || { echo "build-pdf.sh: latexmk is not installed" >&2; exit 2; }
export SOURCE_DATE_EPOCH=1796083200 FORCE_SOURCE_DATE=1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp tex/* "$work"
(cd "$work" && latexmk -pdf -interaction=nonstopmode -halt-on-error \
  -usepretex='\pdftrailerid{}\pdfinfoomitdate=1\pdfsuppressptexinfo=-1\relax' main.tex > output.txt 2>&1) ||
  { cat "$work/output.txt" >&2; exit 1; }
if grep -E 'undefined|multiply defined|Overfull' "$work/main.log" >&2; then exit 1; fi
cp "$work/main.pdf" "$out"
