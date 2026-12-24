# run.sh ledger|once|privacy|flat|founding|deletions_ledger|deletions_once|deletions_privacy|deletions_aimed: writes NAME.out. A line with a rule name deletes that rule (control).
cd "$(dirname "$0")"; P="python3 run.py"
ledger(){ $P moves 0 1200; $P moves 1200 1500 narrow=1; $P aimed 0 250; $P aimed 0 150 joiner=1; $P aimed_caps 0 200; $P aimed_caps 200 400 tight=1; $P founding 0 300; $P exhaustive 0 40
  $P aimed_caps 0 60 O.again; $P moves 0 100 R.entry; $P moves 0 250 R.nmax; }
once(){ $P pay_once 0 3000; $P pay_once_forks 0 6000; for r in O.id0 O.seen O.lent; do $P pay_once_forks 0 1500 $r; done; }
privacy(){ $P invariant 0 600 byquery=1 meet=1; $P lucky_guesses 0 800 open=.7; $P lucky_guesses 800 1100 open=.9 meet=1
  $P privacy_objects 0 800 byquery=1; $P privacy 0 500 meet=1; $P privacy_marks 0 3000; $P privacy_unsound 0 1000 open=.97 eras=1 meet=1; $P privacy_parts 0 300 byquery=1
  $P privacy_stale 0 300; $P privacy_depth 0 90; $P privacy 500 1100 byquery=1 branches=1
  $P privacy_depth 0 90 U.top; $P privacy_depth 0 90 S.points; $P privacy_objects 0 200 byquery=1 U.amb; $P privacy 0 150 meet=1 F.zstr; $P privacy 0 100 F.keeper; }
flat(){ $P flat_privacy 0 14000; python3 deletions.py flat; }
founding(){ python3 founding.py; python3 founding_places.py; }
deletions_ledger(){ python3 deletions.py ledger; }
deletions_once(){ python3 deletions.py once; }
deletions_privacy(){ python3 deletions.py privacy; }
deletions_aimed(){ python3 deletions.py aimed; }
$1 > $1.out
