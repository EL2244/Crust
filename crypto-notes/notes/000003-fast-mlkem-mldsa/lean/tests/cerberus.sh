#!/bin/bash
# cerberus.sh DIR: fetches Cerberus and Lem, the language it is written in, and builds them for cerberus.py, with size_t ranked as the type that it is.
# Then: PATH=DIR/inst/bin:$PATH CERB_INSTALL_PREFIX=DIR/inst.  The packages that it needs are in REQUIREMENTS.md.
set -e; mkdir -p "$1"; cd "$1"; I=$PWD/inst; mkdir -p $I/lib
get() { [ -d $2 ] || git clone -q https://github.com/rems-project/$1 $2; git -C $2 checkout -qf $3; }
get lem lem c1bd47a0923234473d7c8076f13bde1fb45945e3; get cerberus cerberus 50621977ba282ac527e9259f7e9334d2c5bef41c
export PATH=$I/bin:$PATH OCAMLPATH=$I/lib OCAMLFIND_DESTDIR=$I/lib LEMLIB=$I/share/lem/library
[ -x $I/bin/lem ] || (cd lem; make; make install INSTALL_DIR=$I; make -C ocaml-lib install INSTALLDIR=$I/lib)
cd cerberus; rm -rf coq
perl -0pi -e 's/ +\| \((Size_t, _|_, Size_t)\) -> \(\* NON-std \*\)\n +Size_t\n//g; s/(?m)^(let (eq|lt)_integer_rank ity1 ity2 =)/$1 let ity1 = Implementation.normalise_integerType ity1 in let ity2 = Implementation.normalise_integerType ity2 in/g' frontend/model/ail/ailTypesAux.lem
perl -pi -e 's/(dead_allocations): .*/$1: unit IntMap.t;/; s/(dead_allocations)= \[\]/$1= IntMap.empty/; s/List.mem (alloc_id st.dead)/IntMap.mem $1/; s/alloc_id :: (st.dead)/IntMap.add alloc_id () $1/' memory/concrete/impl_mem.ml      # for speed
perl -pi -e 's/trace= ME_.*? :: (dr_st.trace)/trace= $1/' frontend/model/driver.lem      # for memory: no trace, and no bytes of dead objects
perl -0pi -e 's/(KILLING.*?last_used= Some alloc_id;)/$1 bytemap= List.fold_left (fun m i -> IntMap.remove (N.add addr (N.of_int i)) m) st.bytemap (List.init (N.to_int alloc.size) Fun.id);/s' memory/concrete/impl_mem.ml
OPAM_SWITCH_PREFIX=/none make DUNEFLAGS=--profile=release cerberus; dune install --prefix $I cerberus-lib cerberus
