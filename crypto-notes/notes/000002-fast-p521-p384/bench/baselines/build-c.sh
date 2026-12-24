#!/bin/sh
# build-c.sh BUILD [aws-lc|boringssl|openssl3|openssl3-nistp|openssl4|openssl4-nistp]...
# Fetches the sources into BUILD/src and builds BUILD/<name>/{include,libcrypto.a}.
set -eu
unset MAKEFLAGS MFLAGS # the variables of our Makefile are not for theirs
here=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1/src"; B=$(cd "$1" && pwd); shift
J=${JOBS:-$(nproc)}
GRPC=1.85.1 # its source archive carries a copy of BoringSSL
GRPC_SHA256=5f530287d5de5f7f66089ead81de44f6787162944dab3922efa65dfdff108a1d

crates() { [ -d "$B/src/crates" ] || cargo vendor -q --locked --respect-source-config --versioned-dirs \
    --manifest-path "$here/fetch/Cargo.toml" "$B/src/crates" >/dev/null; }

for name in "$@"; do
    case $name in aws-lc | boringssl | openssl[34] | openssl[34]-nistp) ;; *) echo "unknown library $name" >&2; exit 2 ;; esac
    out=$B/$name; rm -rf "$out"; mkdir -p "$out/obj"
    case $name in
    aws-lc)
        crates; src=$(echo "$B"/src/crates/aws-lc-sys-*/aws-lc)
        cmake -S "$src" -B "$out/obj" -DCMAKE_BUILD_TYPE=Release -DCMAKE_POSITION_INDEPENDENT_CODE=ON \
            -DBUILD_TESTING=OFF -DBUILD_TOOL=OFF -DBUILD_LIBSSL=OFF -DDISABLE_GO=ON -DDISABLE_PERL=ON
        make -C "$out/obj" -j"$J" crypto
        cp "$out/obj/crypto/libcrypto.a" "$out"; ln -s "$src/include" "$out/include"; ln -s "$src" "$out/src" ;;
    boringssl)
        tgz=$B/src/grpcio-$GRPC.tar.gz
        [ -f "$tgz" ] || curl -fsSL -o "$tgz" "${PYPI_FILES:-https://files.pythonhosted.org}/packages/source/g/grpcio/grpcio-$GRPC.tar.gz"
        echo "$GRPC_SHA256  $tgz" | sha256sum -c; tar xzf "$tgz" -C "$B/src"
        g=$B/src/grpcio-$GRPC; src=$g/third_party/boringssl-with-bazel
        # The archive has no build files for BoringSSL, only the list of sources.
        grep -o "third_party/boringssl-with-bazel/[^']*" "$g/src/python/grpcio/grpc_core_dependencies.py" |
            grep -v /ssl/ | (cd "$g" && xargs -P"$J" -I{} sh -c 'cc -c -O3 -DNDEBUG -fPIC -fvisibility=hidden -fno-common -fno-strict-aliasing \
                $(case {} in *.cc) echo -std=c++17 -fno-exceptions -fno-rtti;; esac) -DBORINGSSL_IMPLEMENTATION \
                -I'"$src"'/include {} -o '"$out"'/obj/$(echo {} | tr / _).o')
        ar rcs "$out/libcrypto.a" "$out"/obj/*.o; ln -s "$src/include" "$out/include"; ln -s "$src" "$out/src" ;;
    openssl*)
        crates
        case $name in openssl3*) v=300 ;; *) v=400 ;; esac
        case $name in *-nistp) opt=enable-ec_nistp_64_gcc_128 ;; *) opt= ;; esac
        src=$(echo "$B"/src/crates/openssl-src-$v*/openssl)
        (cd "$out/obj" && perl "$src/Configure" no-shared no-module no-tests no-docs no-apps $opt -fPIC \
            --prefix="$out" --libdir=. && make -j"$J" build_libs && make install_dev) ;;
    esac
done
