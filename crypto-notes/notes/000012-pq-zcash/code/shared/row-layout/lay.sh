# lay.sh TEXT DIR [MCAP] : lays an operation text (first line '# rows record-bytes') into DIR. MCAP = most product rows, the rest go to dot rows. env TOOLS = output of build.sh, WV = native expander (.so), CUT = checks left out
[ -x "$TOOLS/layout" ] || { echo "run build.sh first" >&2; exit 1; }
H=$(dirname $0);mkdir -p $2;python3 $H/split.py $1 $2/ops.txt||exit 1;cp $1 $2/text.wit;cp $TOOLS/libwitness.so $2;rm -f "$2/expander.so";[ -n "$WV" ]&&cp $WV $2/expander.so
ulimit -s 1000000;MCAP=$3 $TOOLS/layout $2/ops.txt $2 15 34
