#!/bin/bash
# cerberus.sh SOURCE PREFIX: builds Cerberus (github.com/rems-project/cerberus at 50621977ba28; OCaml 5.5, dune, lem, menhir and the libraries of cerberus.opam) for cerberus.py, with long long of
# 128 bits, which stands for __int128, and with size_t ranked as the type that it is.  Then: PATH=PREFIX/bin:$PATH CERB_INSTALL_PREFIX=PREFIX
set -e; cd $1
perl -0pi -e 's/(module DefaultImpl.*?max_alignment =\s+)8/${1}16/s; s/( +)\| Long\n +\| LongLong ->\n( +)8/$1| Long ->\n${2}8\n$1| LongLong ->\n${2}16/g' ocaml_frontend/ocaml_implementation.ml
perl -0pi -e 's/ +\| \((Size_t, _|_, Size_t)\) -> \(\* NON-std \*\)\n +Size_t\n//g; s/(?m)^(let (eq|lt)_integer_rank ity1 ity2 =)/$1 let ity1 = Implementation.normalise_integerType ity1 in let ity2 = Implementation.normalise_integerType ity2 in/g' frontend/model/ail/ailTypesAux.lem
perl -pi -e 's/(dead_allocations): .*/$1: unit IntMap.t;/; s/(dead_allocations)= \[\]/$1= IntMap.empty/; s/List.mem (alloc_id st.dead)/IntMap.mem $1/; s/alloc_id :: (st.dead)/IntMap.add alloc_id () $1/' memory/concrete/impl_mem.ml      # for speed
OPAM_SWITCH_PREFIX=/none make DUNEFLAGS=--profile=release cerberus; dune install --prefix $2 cerberus-lib cerberus
