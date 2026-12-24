#!/bin/bash
# build.sh NSS_DIR NSPR_DIR x86|arm PK11_NAME FREEBL_NAME [COMPILER=gcc14] [EXTRA_CFLAGS]
# Static NSS by its own gyp files (what "build.sh --opt --static --disable-tests" makes), then the two plugs. A name "-" skips that plug.
set -e; NSS=$(realpath $1); NSPR=$(realpath $2); A=$3; N1=$4; N2=$5; C=${6:-gcc14}; X=$7; H=$(dirname $(realpath $0))
export CC=$CMP/cc/$C-$A; CXX=${CC/gcc/g++}; export CXX=${CXX/clang22/clang22++}
W=$CMP/build/nss-build; P=$W/nspr-$A; B=$W/$A-$C$(echo "$X" | tr -c 'a-zA-Z0-9\n' _); T=x64; [ $A = arm ] && T=arm64
if [ ! -f $P/lib/libnspr4.a ]; then mkdir -p $P/o; ( cd "$P/o"; h=; [ $A = arm ] && h="--host=aarch64-linux-gnu --build=x86_64-linux-gnu"
  CC=$CMP/cc/gcc14-$A CXX= HOST_CC=gcc CFLAGS="-O2 -fPIC -ffunction-sections" $NSPR/configure --prefix=$P --disable-debug --enable-optimize --enable-64bit $h && make && make install ) > $P/log 2>&1; fi
mkdir -p $B; export AR=${AR:-ar} CC_host=gcc CXX_host=g++
( cd "$NSS"; CFLAGS="$X" gyp -f ninja --depth=$NSS --generator-output=$B -Dstatic_libs=1 -Ddisable_tests=1 -Ddisable_werror=1 -Dsign_libs=0 -Dtarget_arch=$T -Denable_sslkeylogfile=0 \
  -Dnss_dist_dir=$B/dist -Dnss_dist_obj_dir=$B/dist/Release -Dnspr_include_dir=$P/include/nspr -Dnspr_lib_dir=$P/lib nss.gyp )
L=$B/dist/Release/lib; F="freebl_static crux pqcwrap_static gcm nssutil"
[ $A = x86 ] && F="$F hw-acc-crypto-avx hw-acc-crypto-avx2 sha-x86_c_lib ghash-aes-x86_c_lib intel-gcm-wrap_c_lib" || F="$F armv8_c_lib ghash-aes-aarch64_c_lib aarch64-gcm-wrap_c_lib"
K="nss_static pk11wrap_static softokn_static cryptohi certhi certdb nsspki nssdev nssb sqlite"; l(){ for x in "$@"; do echo $L/lib$x.a; done; }
ninja -C $B/out/Release -j${J:-4} nss_exports $(l $F) $([ $N1 = - ] || l $K) > $B/log
export CFLAGS="${X//-flto/-fno-lto} -I$B/dist/public/nss -I$B/dist/private/nss -I$P/include/nspr"
R="$P/lib/libplc4.a $P/lib/libplds4.a $P/lib/libnspr4.a"
# with -flto (clang): one link-time optimisation, whose object the other layouts reuse
p(){ n=$1; s=$2; shift 2; case "$X" in *-flto*) export LDFLAGS="-flto -O3 --ld-path=$CMP/cc/llvm/ld.lld -Wl,--lto-O3 $(echo "$X" | grep -o -- '-inline-threshold=[0-9]*' | sed 's/^/-Wl,-mllvm,/')"
  LAY=0 LDFLAGS="$LDFLAGS -Wl,--lto-obj-path=$B/$n.lto.o" plug-link $n $A $s "$@"; [ "$LAY" = 0 ] || LAY=123 plug-link $n $A $s $B/$n.lto.o "$@";; *) plug-link $n $A $s "$@";; esac; }
[ $N1 = - ] || p $N1 $H/plug_pk11.c $(l $K $F) $R
[ $N2 = - ] || p $N2 $H/plug_freebl.c $(l $F) $R
