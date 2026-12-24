#!/bin/bash
# differ.sh CODE WORK [IR]: the parser against LLVM's interpreter.  IR holds Rust/, Port/ and Clang/ (default: those of Small).  It needs Nix, for LLVM 23.1.0 (NIXPKGS: another package set, such as '<nixpkgs>'),
# rustc 1.89.0, clang 18 and an x86-64 machine; about three hours on 32 threads, of which all but 15 minutes for the long cases (LONG= leaves them out).  WORDS, if the sizes are not those of exports.rs and T3 is not at word 200: curve, key, peer, place and size of the memory, T3.
# It fails on a fault whose class is not in known.txt, and where compiled code differs from what is expected.
set -e; t=$(dirname $(realpath $0)); c=$(realpath $1); mkdir -p $2; cd $2; ir=${3:-$t/../..}
if [ ! -x ubi ]; then
  pin='fetchTarball { url = "https://github.com/NixOS/nixpkgs/archive/c59305bab2065cfecc4944690d9eedbb56f3a9fa.tar.gz"; sha256 = "sha256-69xHQhAeMAD2wDXO7T2pcOZIF9Sga2W+JkmY2a11Ops="; }'
  get() { nix-build -E "(import (${NIXPKGS:-$pin}) { }).$1" -o $2; }
  for x in "" .dev .lib .src; do get llvmPackages_23.llvm$x llvm$x; done; get gcc gcc
  s=llvm.src/llvm/tools/llubi/lib; gcc/bin/g++ -O2 -DNDEBUG -std=c++17 -fno-rtti -I$s -Illvm.dev-dev/include $s/*.cpp $t/ubi.cpp -Lllvm.lib-lib/lib -lLLVM -Wl,-rpath,$(realpath llvm.lib-lib/lib) -o ubi
fi
export UBI=$PWD/ubi LLVM=$PWD/llvm/bin/
python3 $t/corpus.py corpus tests hand=$t/hand llvm=llvm.src/llvm/test/tools/llubi made=${MADE:-150} rust=${RUST:-20} c=${C:-20} crate=$c:$ir
bash $t/ubrun.sh $t/../../../.. run corpus
