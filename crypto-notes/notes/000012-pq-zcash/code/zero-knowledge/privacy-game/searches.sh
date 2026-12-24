# Usage: bash searches.sh menus|plants|slack.  Writes menus.out, plants.out or slack.out.  Plain wallets, added clauses on; NP sets the number of processes (6).
# menus: every sequence of each menu to the given depth (branches over the size cap are skipped), then random runs.
# plants, slack: one search for each planted fault in the lists PLANTS and SLACK, under a time limit.
cd "$(dirname "$0")"; export PYTHONHASHSEED=0 SECS=100000 NP=${NP:-6}
R() { python3 attack_recursive.py recursive:Recursive "{'extra':'all','weak':True,'p':{'K':6,'exp':'far','svc':True}}" "$@"; }
M() { python3 attack_recursive.py recursive_memos:RecursiveMemos "{'extra':'all','weak':True,'p':{'plain':True,'exact':True,'K':6,'svc':True,'C':2}}" "$@"; }
L() { p=$1; shift; python3 attack_logged.py logged:Logged "{'extra':'all','p':{$p}}" "$@"; }
P="'P':True"; W="$P,'W':True"; G="$P,'mg':'node'"; F="$P,'flat':True"
menus() {
  R ex deep:3 shape:1 three:2 link:3 sender:3 steal:2 quiet:3; R rnd 1500 40
  M ex deep:2 shape:1 three:1 link:2 sender:2 steal:2 quiet:3; M rnd 1000 40
  L "$P" ex twin:3 half:4 shape:1 three:1 link:3 sender:2 steal:2 quiet:3; L "$P" rnd 250 60
  L "$W" ex twin:3 half:4 shape:1 three:1 link:2 sender:2 steal:2 quiet:3; L "$W" rnd 250 60
  L "$G" ex twin:3 half:4 shape:1 three:1 link:3 sender:2 steal:2 quiet:3; L "$G" rnd 250 60
  L "$F" ex twin:4 half:4 shape:1 three:2 link:3 sender:2 steal:2 quiet:3; L "$F" rnd 250 60
}
plants() {   # merged has no sealed witness, flat no approvals: the plants on these parts are left out there
  R plants 180; M plants 180; L "$P" plants 180; L "$W" plants 180
  L "$G" plants 180 mk_no_nk mk_no_c nf_const theta_reuse alpha_reuse in_order out_order dummy_redraw dummy_no_epoch dm_raw unbound_memo no_input_no_approval type_by_age retake_ok take_any_addr addr_static filler_zero rcm_public seal_order
  L "$F" plants 180 mk_no_nk mk_no_c nf_const theta_reuse in_order out_order dummy_redraw dummy_no_epoch dm_raw unbound_memo ke_public ke_reuse type_by_age retake_ok take_any_addr addr_static filler_zero rcm_public seal_order
}
slack() {
  R plants 180 mk_no_nk mk_no_rcm mk_no_ak theta_0 gamma_0 tau_0
  L "$P" plants 180 mk_no_rcm approval_unbound; L "$W" plants 180 mk_no_rcm approval_unbound scan_no_i
}
$1 > $1.out
