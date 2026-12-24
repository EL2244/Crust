#!/bin/sh
# Rebuilds the three papers from their sources. Needs latexmk and TeX Live (tested with 2023; on Debian and Ubuntu
# latexmk, lmodern, texlive-latex-extra and texlive-plain-generic).
# The date is fixed, so one TeX installation always gives the same bytes.
set -eu
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1796083200 FORCE_SOURCE_DATE=1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
find . -name '*.tex' -o -name '*.bib' | tar -cf - -T - | tar -xf - -C "$work"

build() {
  (cd "$work/$1" && latexmk -pdf -interaction=nonstopmode -halt-on-error \
    -usepretex='\pdftrailerid{}\pdfinfoomitdate=1\pdfsuppressptexinfo=-1\relax' main.tex > output.txt 2>&1) ||
    { cat "$work/$1/output.txt" >&2; exit 1; }
  grep -E 'undefined|multiply defined' "$work/$1/main.log" >&2 || true
  cp "$work/$1/main.pdf" "$2"
  echo "$2"
}

build faest-v3-security/tex faest-v3-security/paper.pdf
build potluck/tex potluck/paper.pdf
build schnorr-tricks/tex schnorr-tricks/paper.pdf
