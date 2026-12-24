#!/bin/bash
# libs.sh OUT: OUT/SET/bin.so and c.so (lib.c on the binary for this machine and on the generated C), and OUT/shell-bin.so and shell-c.so (the shell, all sets).
set -e; H=$(dirname "$(realpath "$0")"); O=$(realpath -m "$1"); A=$([ $(uname -m) = aarch64 ] && echo a64 || echo x64)
for s in 44 65 87; do mkdir -p $O/$s
  gcc -O2 -fPIC -shared -Wl,-Bsymbolic -I$H/../$s/$A $H/lib.c $H/../$s/$A/image.s -o $O/$s/bin.so
  gcc -O2 -fPIC -shared -Wl,-Bsymbolic -I$H/../$s/c $H/lib.c $H/../$s/c/mldsa.c -o $O/$s/c.so; done
for k in bin:$A c:c; do make -s -C $H/../shell CODE=${k#*:} OUT=$O/shell-${k%:*}
  gcc -O2 -fPIC -shared -o $O/shell-${k%:*}.so $H/coins.c -Wl,--whole-archive $O/shell-${k%:*}/libmldsa.a -Wl,--no-whole-archive -Wl,-Bsymbolic; done
