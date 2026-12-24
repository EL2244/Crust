#!/bin/sh
# Configurations (mode E L fin grid K NE notes cks), then one mutation per line.
cd "$(dirname "$0")" && T=$(mktemp -d) && B=$T/model && rustc -O --edition 2021 -o "$B" node_model.rs || exit 1
trap 'rm -rf "$T"' EXIT
xargs -L 1 "$B" <<E > "$B.out" || exit 1
0 3 0 1 1 2 6 1 2
0 3 0 1 1 3 6 1 2
0 3 1 1 1 2 4 2 1
0 3 1 1 1 2 6 1 2
0 3 1 1 1 3 6 1 2
0 3 1 2 1 2 6 1 2
0 3 1 2 1 3 6 1 2
0 4 1 2 2 2 6 1 2
0 4 1 2 2 3 6 1 2
0 4 2 1 1 2 6 1 2
0 4 2 1 1 3 6 1 2
0 4 2 3 1 2 6 1 2
0 4 2 3 1 3 6 1 2
1 3 0 1 1 2 6 1 2
1 3 0 1 1 3 6 1 2
1 3 1 1 1 2 4 2 1
1 3 1 1 1 2 6 1 2
1 3 1 1 1 3 6 1 2
1 3 1 2 1 2 6 1 2
1 3 1 2 1 3 6 1 2
1 4 1 2 2 2 6 1 2
1 4 1 2 2 3 6 1 2
1 4 2 1 1 2 6 1 2
1 4 2 1 1 3 6 1 2
1 4 2 3 1 2 6 1 2
1 4 2 3 1 3 6 1 2
E
LC_ALL=C sort "$B.out"
xargs -L 1 "$B" <<E > "$B.out" || exit 1
0 3 0 1 1 2 5 2 1 ck_mk
0 3 0 3 1 2 5 1 1 ck_no_rewind
0 3 0 2 1 2 6 1 1 ck_over
0 3 0 2 1 2 6 1 1 cu_gap
0 3 0 2 1 2 6 1 1 cu_open
0 3 0 2 1 2 6 1 1 cu_over
0 3 0 2 1 2 6 1 1 early_tile
0 3 0 2 1 2 6 1 1 far_exp
0 3 0 2 1 2 6 1 1 file_anchor
0 3 0 2 1 2 6 1 1 file_exp
0 3 0 2 1 2 6 1 1 fz_slides
0 3 0 2 1 2 6 1 1 in_block
0 4 5 1 1 2 6 1 0 lag_ge_E
0 3 0 2 1 2 6 1 1 late
0 3 0 2 1 2 6 1 1 no_back
0 3 0 2 1 2 6 1 1 no_cu
0 3 0 2 1 2 6 1 1 no_fin_keep
0 3 1 2 1 2 6 1 1 no_incl
0 3 0 2 1 2 6 1 1 no_undo
0 3 0 2 1 2 6 1 1 old_anchor
0 3 0 2 1 2 6 1 1 port_loop
0 3 0 1 1 2 5 2 1 port_mk
0 3 0 2 1 2 6 1 1 port_no_lam
0 3 0 2 1 2 6 1 1 port_s_free
0 3 0 2 1 2 6 1 1 port_s_gt
0 3 0 2 1 2 6 1 1 rd_gap
0 3 0 2 1 2 6 1 1 rd_open
0 3 0 2 1 2 6 1 1 short_window
0 3 0 2 1 2 5 1 0 stale_X
0 3 0 2 1 2 5 1 0 stale_forest
0 3 0 2 1 2 6 1 1 tile_no_rewind
0 3 0 2 1 2 6 1 1 tile_no_y
0 3 0 2 1 2 6 1 1 z_short
1 3 0 1 1 2 5 2 1 ck_mk
1 3 0 3 1 2 5 1 1 ck_no_rewind
1 3 0 2 1 2 6 1 1 ck_over
1 3 1 2 1 2 6 1 1 cu_gap
1 3 0 2 1 2 6 1 1 cu_over
1 3 0 2 1 2 6 1 1 early_tile
1 3 0 2 1 2 6 1 1 far_exp
1 3 0 2 1 2 6 1 1 file_anchor
1 3 0 2 1 2 6 1 1 file_exp
1 3 0 2 1 2 6 1 1 fz_slides
1 3 0 2 1 2 6 1 1 in_block
1 3 0 2 1 2 6 1 1 late
1 3 0 2 1 2 6 1 1 no_back
1 3 0 2 1 2 6 1 1 no_cu
1 3 0 2 1 2 6 1 1 no_fin_keep
1 3 0 2 1 2 6 1 1 no_incl
1 3 0 2 1 2 6 1 1 no_undo
1 3 0 2 1 2 6 1 1 old_anchor
1 3 0 2 1 2 6 1 1 pair_early
1 3 0 2 1 2 6 1 1 pair_end
1 3 0 2 1 2 6 1 1 pair_mined
1 3 0 2 1 2 6 1 1 port_loop
1 3 0 1 1 2 5 2 1 port_mk
1 3 0 2 1 2 6 1 1 port_no_lam
1 3 0 2 1 2 6 1 1 port_s_free
1 3 1 2 1 2 6 1 1 port_s_gt
1 3 0 2 1 2 6 1 1 rd_gap
1 3 0 2 1 2 6 1 1 rd_open
1 3 0 2 1 2 6 1 1 short_window
1 3 0 3 1 2 6 1 0 stale_X
1 3 0 2 1 2 5 1 0 stale_forest
1 3 0 2 1 2 6 1 1 tile_no_rewind
1 3 0 2 1 2 6 1 1 var_shape
1 3 0 2 1 2 6 1 1 z_short
E
LC_ALL=C sort -k1,1 -k10,10 "$B.out"
