#!/bin/sh
# Writes the .out files.
set -e; cd "$(dirname "$0")"
export RUSTFLAGS="-C target-cpu=native"
w() { cargo run -q --release -p wallet -- "$@"; }
w worlds 600 > worlds.out
w mutants 40 > mutants.tmp && mv mutants.tmp mutants.out
w aimed $(grep SURVIVED mutants.out | cut -d" " -f2) dev.out.out0own+dev.out.pay.j1 dev.read.width+dev.out.out0cap rel.scope.sw+rel.run.pol e.N+e.sh+e.sigs e.sh+e.sigs e.states+e.sigs w.order.runs+w.runs.free press.up.under+press.dwell user.enr.t+user.cmp.t > aimed.out
w custody 400 none press.up press.clear kc.chg.nk kc.dk kc.iv kc.ovk.ak z.ak z.t enr.holds enr.wf dev.refs > custody.out
w games 300 > games.out
w games 100 V.Z V.block V.branch V.layout V.m V.scope ad.j e.N e.phi e.root e.sh e.states k.ad k.d k.mu mu.ovk note.pad.cm note.pad.k note.rcm.pk note.rcm.rho note.rcm.v out.ad out.cm out.ovk own.bl.k own.chg p.s.value siv.k w.N.tag w.change.anyorder w.fill.mark w.filler.r w.order.r w.order.runs w.out.mark w.runs.free > games_deleted.out
{ w cases 300; w cases 300 ask.pend ask.un.pend ask.seen | grep -e deleted -e re-issued; w cases 300 ask.pend ask.un.pend ask.seen seen.skip | grep -e deleted -e re-issued; } > cases.out
{ w walks 1000; for x in paid dead.nf.h tie.wait nodel prove.wait prove.left; do w walks 50 user.care $x; done; w walks 300 paid.read; } > walks.out
c() { cargo run -q --release -p wallet --features crates -- worlds $1 | grep -e FAIL -e violations; }
{ echo "ideal proofs:"; c 40; echo "real proofs:"; REAL_PROOFS=1 c 4; } > crates.out
