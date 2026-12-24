# all.sh size|tests|model : the sets in use
cd "$(dirname "$0")" || exit 1
case $1 in
size) bash run.sh size "128 256 512" A stock 8 || exit 1; bash run.sh size "128 256" A S0 4 || exit 1; bash run.sh size 512 A S0 8 || exit 1; bash run.sh size "128 256 512" A stock 8 tape || exit 1
  bash run.sh size 256 A S0 4 wide || exit 1; for s in A18 P0; do bash run.sh size 256 A $s 8 || exit 1; done; bash run.sh size "128 256 512" U S0 4 || exit 1; for s in U C; do bash run.sh size 256 $s R13 4 || exit 1; done; bash run.sh size 256 C Z 4 || exit 1
  bash run.sh size 128 A stock 8 long || exit 1; bash run.sh size 128 A S0 4 long || exit 1;;
tests) bash run.sh rows 64 A stock 8 tape || exit 1; bash run.sh rows 64 A S0 4 || exit 1; bash run.sh rows 64 U R13 4 || exit 1; bash run.sh proof 64 A stock 8 || exit 1; bash run.sh proof 64 A S0 4 || exit 1;;
model) bash run.sh model 64 A S0 4 || exit 1; bash run.sh model 64 U R13 4 || exit 1;;
*) echo "all.sh size|tests|model" >&2; exit 1;;
esac
