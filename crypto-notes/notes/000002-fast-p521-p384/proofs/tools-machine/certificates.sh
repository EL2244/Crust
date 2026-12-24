#!/bin/bash
# certificates.sh pack | unpack | list
# The contracts, word functions and certificates under NistP/Routines come from untrusted programs (NistP/Small/check.sh read); Lean checks them.
#   pack    moves them into generated.tar.xz      unpack  takes them out   (needed before lake build)      list    names the files that pack takes
set -u -o pipefail
cd "$(dirname "$(readlink -f "$0")")/.." || exit 2
data='NistP/Routines/([A-Za-z0-9_]+/)+[A-Za-z0-9_]+\.(abi64|cert|con|fn|spec|script)'
needed() { find NistP/Routines -type f -regextype posix-extended -regex "$data" ! -name recode.fn; }
case ${1:-} in
list) needed;;
pack) t=$(mktemp) || exit 1; needed | awk -F. '{print $NF, $0}' | LC_ALL=C sort | cut -d' ' -f2 > $t
  tar -c --owner=0 --group=0 --numeric-owner --mode=644 --mtime=@0 -T $t | xz -9e --lzma2=dict=192MiB > generated.tar.xz || exit 1
  xargs rm -f < $t; rm $t; find NistP -type d -empty -delete; ls -l generated.tar.xz;;
unpack) if [ -f generated.tar.xz ]; then      # plain files of data only
    l=$(xz -dc generated.tar.xz | tar -tv) || exit 1
    ! grep -vE "^-[^ ]+ +[^ ]+ +[0-9]+ +[^ ]+ +[^ ]+ +$data\$" <<< "$l" && ! grep '/recode\.fn$' <<< "$l" || { echo 'certificates.sh: not generated data' >&2; exit 1; }
    xz -dc generated.tar.xz | tar -xm || exit 1
  elif [ -z "$(needed | head -1)" ]; then echo 'certificates.sh: generated.tar.xz is missing, and the generated files are not in place' >&2; exit 1; fi;;
*) sed -n 2,4p "$0"; exit 2;;
esac
