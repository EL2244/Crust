#!/bin/bash
# build.sh OUT: drivers for other implementations. OSSL lists pairs of folders INCLUDE:LIB of OpenSSL 3.5 or later (default: pkg-config),
# BC_JAR names the jar of Bouncy Castle 1.87, and go is Go 1.27 or later. What is missing is left out.
H=$(dirname "$(realpath "$0")"); O=$(realpath -m "$1"); mkdir -p $O; bad=0
for p in ${OSSL-$(pkg-config --atleast-version=3.5 libcrypto && echo $(pkg-config --variable=includedir libcrypto):$(pkg-config --variable=libdir libcrypto))}; do
  i=${p%:*}; l=${p#*:}; v=$(grep -m1 'define OPENSSL_VERSION_STR' $i/openssl/opensslv.h | cut -d'"' -f2)
  g=$(dirname $(ldd $l/libcrypto.so.3 | awk '/libc.so/ {print $3}'))      # the C library that this build was linked with
  gcc -O2 -I$i $H/ossl.c -o $O/openssl-$v $l/libcrypto.so.3 -Wl,-rpath,$l:$g,--allow-shlib-undefined,--dynamic-linker=$(ls $g/ld-linux-*) || bad=1; done
if R=$(go env GOROOT 2> /dev/null) && [ -d $R/src/crypto/mldsa ]; then echo "{\"Replace\": {\"$R/src/crypto/driver/main.go\": \"$H/main.go\"}}" > $O/overlay.json
  (cd "$R/src" && GOFLAGS=-mod=mod CGO_ENABLED=0 go build -overlay $O/overlay.json -o $O/go crypto/driver) || bad=1; fi
if [ "$BC_JAR" ]; then javac -nowarn -cp $BC_JAR -d $O $H/Bc.java && printf '#!/bin/sh\nexec java -Xlog:disable -cp %s:%s Bc\n' $(realpath $BC_JAR) $O > $O/bc && chmod +x $O/bc || bad=1; fi
{ ls $O | grep openssl-; [ -f $O/go ] && go version; [ -f $O/bc ] && basename $BC_JAR
  python3 -c 'import cryptography as c; from cryptography.hazmat.backends.openssl import backend as b; print("cryptography", c.__version__, b.openssl_version_text())'; } > $O/versions 2> /dev/null
exit $bad
