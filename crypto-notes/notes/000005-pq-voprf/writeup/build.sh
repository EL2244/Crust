#!/bin/bash
# Builds writeup/build/main.pdf and lists the open marks; without a fault it copies the PDF to ../sylvanite.pdf. Needs python3, latexmk, pdfinfo and TeX Live
# (Debian: latexmk poppler-utils texlive-latex-extra texlive-science texlive-publishers texlive-pictures texlive-fonts-recommended lmodern).
set -euo pipefail
cd "$(dirname "$0")"
./gen.py
rc=0; ./check.py "$@" || rc=1
SOURCE_DATE_EPOCH=315532800 FORCE_SOURCE_DATE=1 latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build main.tex > gen/latex.log 2>&1 || { grep -A6 -m3 '^!' build/main.log; exit 1; }
! grep -aE 'Warning: (Reference|Citation|There were undefined)|multiply.defined' build/main.log || rc=1
grep -aE 'Overfull .hbox .[0-9]{2,}' build/main.log || true
[ $rc != 0 ] || cp build/main.pdf ../sylvanite.pdf
echo "paper: build/main.pdf, $(pdfinfo build/main.pdf 2>/dev/null | sed -n 's/^Pages: *//p') pages, main body ends on page $(sed -n 's/.*newlabel{end:body}{{[^}]*}{\([0-9]*\)}.*/\1/p' build/main.aux)"
exit $rc
