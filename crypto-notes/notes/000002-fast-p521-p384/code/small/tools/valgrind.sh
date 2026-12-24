#!/bin/sh
# valgrind.sh SOURCE.tar.bz2 PREFIX [OPTION..] builds a Valgrind that follows secrets through all flags and reports each
# branch on them (tried on 3.22.0 and 3.27.1); the options go to configure. Memcheck skips two of the four words that
# stand for the flags. On AArch64 they hold the carry that adcs and sbcs read, on x86-64 the flags that inc, dec and
# rotations keep. Put PREFIX/bin on PATH and PREFIX/include on CPATH.
set -e
mkdir -p "$2" && prefix=$(realpath "$2") && work=$(mktemp -d)
tar -xjf "$1" -C "$work" --strip-components=1
shift 2
cd "$work"
for a in arm64 amd64; do
  sed -i 's/mcx_mask = (1<<0) | .*;/mcx_mask = 0;/' VEX/priv/guest_${a}_toIR.c # where flags are read
  test "$(grep -c '^ *call->Iex.CCall.cee->mcx_mask = 0;' VEX/priv/guest_${a}_toIR.c)" -ge 3
  sed -i -E 's/ALWAYSDEFD\(guest_CC_(OP|NDEP)\)/ALWAYSDEFD(guest_EMNOTE)/' VEX/priv/guest_${a}_helpers.c # from block to block
  test "$(grep -c 'ALWAYSDEFD(guest_EMNOTE)' VEX/priv/guest_${a}_helpers.c)" = 3
done
# On x86-64 inc and dec pass the carry on, and a condition that does not read the carry does not depend on it.
op='binop(Iop_Sub64, IRExpr_Get(OFFB_CC_OP, Ity_I64), mkU64(AMD64G_CC_OP_INCB))' # below 8 for inc and dec
sed -i "/^static IRExpr\* mk_amd64g_calculate_condition/,/^}/s/IRExpr_Get(OFFB_CC_NDEP, Ity_I64)/\
cond \/ 2 == AMD64CondB \/ 2 || cond \/ 2 == AMD64CondBE \/ 2 ? & : \
IRExpr_ITE(binop(Iop_CmpLT64U, $op, mkU64(8)), mkU64(0), &)/" VEX/priv/guest_amd64_toIR.c
grep -q 'mkU64(AMD64G_CC_OP_INCB)' VEX/priv/guest_amd64_toIR.c
# Two branches to one place stay apart. Joined, a public condition can hide a secret one (--vex-guest-chase=no).
sed -i 's/\(vcon->guest_chase *= \)True/\1False/' VEX/priv/main_main.c
grep -q 'vcon->guest_chase *= False' VEX/priv/main_main.c
./configure --prefix="$prefix" --enable-only64bit "$@" > /dev/null
make -j "$(nproc)" > /dev/null 2>&1
make install > /dev/null
rm -rf "$work"
