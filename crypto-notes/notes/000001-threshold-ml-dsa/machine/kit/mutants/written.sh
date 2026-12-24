#!/bin/bash
# written.sh PROGRAM PART STAGE. PART: coordinator (its library) or caller (the two programs, on the binaries).
# STAGE: build, then rows of all.sh quick: single (single functions), short (the library under the address sanitizer), tools (the library in the program coord), long, full (longer rows under the sanitizer, of all.sh full on a quorum), builds (rows that build variants of the programs).
. "$(dirname "$0")/common.sh"
library() { fresh; cp $F/fast.so c/lib.so; quorum || { gcc -O1 -w -fPIC $1 -fopenmp -shared -Ic/c $M/caller/coord.c -o c/coord.so; return; }
  for x in core:phase batchcoord:batch; do y=${x%:*}; [ ../$y.o -nt $M/caller/$y.c ] || gcc -O2 -w -fPIC -I$M/gen-${x#*:} -c $M/caller/$y.c -o ../$y.o || return; cp ../$y.o c; done
  gcc -shared c/core.o -o c/core.so && gcc -O1 -w -fPIC $1 -fopenmp -shared -Ic/c -I$M/caller $H/thaw.c c/core.o c/batchcoord.o -o c/thaw.so && cp c/thaw.so c/coord.so; }
checked() { mkdir bin; echo "LD_PRELOAD=$(gcc -print-file-name=libasan.so) exec $(command -v python3) \"\$@\"" > bin/python3; chmod +x bin/python3; PATH=$PWD/bin:$PATH; }
programs() { fresh; rm b; ln -s ../b b; }
case $part.$3 in
coordinator.build) library -fsanitize=address && cp c/coord.so ../play;;
coordinator.single) cd w || exit; rows 'coordmath|lengths' units;;
coordinator.short) cd w || exit; checked; rows '(heads|keys|blank|flood|judge.py (table|sets)|erased).* on c|ledger|coordinator of c . (ready|beyond)' coordinator parties;;
coordinator.long) library && rows '(judge.py (cells|framing|pairs)|copies.py) on c |judge.py on c .* 2$|plays.py on c . (3|part [23])|of c [| ]|mixed|versus.py, the same|tie.py|drive' reference coordinator parties ports;;
coordinator.tools) cd w || exit; rm b; make -s -C $M/binary OUT=$O/b && cp -r $F/b/rust $(find $F/b/ -name core.so -o -name thaw.so) ../b && ln -s ../b b && rows '(demo|approvers|cuts|many|stream).* on b' tools;;
coordinator.full) library -fsanitize=address && checked; ulimit -S -t 2400; if quorum; then ROWS='(judge.py (framing|batch|replay|gaps|phase|glue|gaplist)|accuse.py) on c |of c . each kind of lie' bash $H/all.sh . full coordinator
  else rows 'judge.py on c .* 3$|stale.py on c |part 1' parties; fi;;
caller.build) make -s -C $M/binary OUT=$O/b && cp -r $F/b/rust $(find $F/b/ -name core.so -o -name thaw.so) b && cat b/moulin b/coord > play;;
caller.single) programs; rows parts tools;;
caller.short) programs; rows '(demo|approvers|cuts|many).* on b|texts' tools;;
caller.long) programs; JOBS=3 rows 'left.sh|(faults|pairs|stream).* on b' tools;;
caller.builds) programs; JOBS=3 rows 'spy.sh [|,]|marks' tools;;
*) exit 2;;
esac
