#!/bin/bash
# outside.sh [openssl] [valgrind] : builds the tools that a distribution may lack into ./outside, and writes outside/env.
#   openssl  3.5, for ML-KEM and SLH-DSA
#   valgrind with the changes of tools/ct/valgrind, for shared/wallet-proof
# Then run  . outside/env  before the programs. An archive that is already in ./outside is not downloaded again.
set -e; cd "$(dirname "$0")"; mkdir -p outside; cd outside; P=$PWD; J=$(nproc)
get() { f=${1##*/}; [ -f "$f" ] || curl -fLO "$1"; echo "$2  $f" | sha256sum -c; rm -rf src; mkdir src; tar xf "$f" -C src --strip-components 1; }
[ $# -gt 0 ] || set openssl valgrind
for t; do case $t in
openssl)
  get https://github.com/openssl/openssl/releases/download/openssl-3.5.9/openssl-3.5.9.tar.gz 603f5602e2eef00d77fbd429d34dcd5822bb301757a1bc9cdb24c670f1eb859a
  (cd src; ./Configure --prefix="$P" --openssldir="$P/ssl" --libdir=lib no-docs no-tests; make -j$J; make install_sw install_ssldirs);;
valgrind)
  get https://sourceware.org/pub/valgrind/valgrind-3.27.1.tar.bz2 5d589152eb8071c02feab8ce6ab719e431a1fbc3e2b1700f5432632a8b9264dc
  PLAIN=1 bash ../../../../tools/ct/valgrind/build.sh valgrind-3.27.1.tar.bz2 "$P";;
*) echo "usage: outside.sh [openssl] [valgrind]" >&2; exit 1;;
esac; rm -rf src; done
cat > env <<E
export PATH="$P/bin:\$PATH" CPATH="$P/include\${CPATH:+:\$CPATH}" LIBRARY_PATH="$P/lib\${LIBRARY_PATH:+:\$LIBRARY_PATH}"
export LD_LIBRARY_PATH="$P/lib\${LD_LIBRARY_PATH:+:\$LD_LIBRARY_PATH}" PKG_CONFIG_PATH="$P/lib/pkgconfig\${PKG_CONFIG_PATH:+:\$PKG_CONFIG_PATH}" SSL_INC="$P/include" OPENSSL="$P/bin/openssl"
E
