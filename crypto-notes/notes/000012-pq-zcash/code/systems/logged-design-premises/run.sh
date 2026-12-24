# run.sh: writes every NAME.out but room_halt.out, which room_halt.sh prints
cd "$(dirname "$0")" || exit
for f in schedules epoch_close dropped_links sizes; do python3 $f.py > $f.out || exit; done
