#!/bin/sh
# Runs the tests in the ways to build that take other paths. Needs gcc, qemu-aarch64 and the modules of _asm. From the package: sh testdata/modes.sh
export GOFLAGS="-timeout=60m $GOFLAGS" # TestSteps takes minutes.
bad=0; TMPDIR=$(mktemp -d) || exit 1; export TMPDIR; trap 'rm -rf "$TMPDIR"' EXIT
# try adds ./... to the command, which sh -c takes as $0.
try() { name=$1; shift; if out=$(env CGO_ENABLED=0 "$@" ./... 2>&1); then echo "ok    $name"; else echo "FAIL  $name: $out" | head -n 30; bad=1; fi; }
try default go test -count=1
try "x86-64-v3, Armv8.2" GOAMD64=v3 GOARM64=v8.2 go test -count=1
try conditions sh -c 'd=$(mktemp -d) && go run ./testdata/conditions "$d" *.go *.s && go test -count=1 -tags conditions -overlay "$d/overlay.json" .'
try purego go test -count=1 -tags purego
try "no AVX-512" GODEBUG=cpu.avx512f=off go test -count=1
try "no AVX2" GODEBUG=cpu.avx2=off go test -count=1 -short
try "FIPS 140-3" GODEBUG=fips140=on go test -count=1
try "FIPS 140-3 only" GODEBUG=fips140=only go test -count=1
try BoringCrypto CGO_ENABLED=1 GOEXPERIMENT=boringcrypto go test -count=1
try "runtime secret" GOEXPERIMENT=runtimesecret go test -count=1
# The next runs have a crypto/sha512 that saves its state in another form, or not at all: TestStandard has to fail, and all else to pass.
d=$(mktemp -d) || exit 1; f=$(go env GOROOT)/src/crypto/internal/fips140/sha512/sha512.go
sed 's/"sha\\x/"sha2\\x/' "$f" > "$d/sha512.go"; echo "{\"Replace\": {\"$f\": \"$d/sha512.go\"}}" > "$d/overlay.json"
try "other state" sh -c "go test -count=1 -overlay '$d/overlay.json' -skip '^TestStandard\$' . && ! go test -count=1 -overlay '$d/overlay.json' -run '^TestStandard\$' ."
sed 's/AppendBinary/appendBinary/' "$f" > "$d/sha512.go"
try "no state" sh -c "go test -count=1 -overlay '$d/overlay.json' -skip '^TestStandard\$' . && ! go test -count=1 -overlay '$d/overlay.json' -run '^TestStandard\$' ."
for bit in 16 64; do # another form for SHA-384 alone, or SHA-512
sed "s/AppendUint64(b, d.h\[0\])/AppendUint64(b, d.h[0]^uint64(d.size\&$bit))/; s/b, d.h\[0\] = consumeUint64(b)/&; d.h[0] ^= uint64(d.size\&$bit)/" "$f" > "$d/sha512.go"
try "one other state" sh -c "go test -count=1 -short -overlay '$d/overlay.json' -skip '^TestStandard\$' . && ! go test -count=1 -overlay '$d/overlay.json' -run '^TestStandard\$' ."
done
try race CGO_ENABLED=1 go test -count=1 -short -race
try PIE go test -count=1 -buildmode=pie
try plugin CGO_ENABLED=1 sh -c 'd=$(mktemp -d) && go build -buildmode=plugin -o "$d/p.so" ./testdata/plugin && go run ./testdata/plugin/open "$d/p.so"'
try unoptimised go test -count=1 -short "-gcflags=-N -l" -skip "Allocations|Seed|Veiled|Offsets|SumPlace|KeyWords"
try PGO sh -c 'd=$(mktemp -d) && go test -run - -bench "^Benchmark$" -benchtime 50ms -cpuprofile "$d/p" -o "$d/t" . && go test -count=1 -short -pgo "$d/p" -skip "Allocations|TestSteps|KeyWords|WipedBeforeMultiple|SumPlace|Offsets" .'
try "moving stacks" go test -count=1 -short -gcflags=-d=maymorestack=runtime.mayMoreStackMove -skip "Wiped|NoSplitDepth|Registers|Dumps|StackStays|HeapCopies|Overwritten|Seed|Veiled|Inversions|DrainZeroes|KeyWords"
try "oldest Go" GOTOOLCHAIN=go$(sed -n 's/^go //p' go.mod).0 go test -count=1
[ "$(uname -m)" != x86_64 ] || try 386 GOARCH=386 go test -count=1
[ "$(uname -m)" != x86_64 ] || try "traces as other cores" sh -c 'go test -count=1 -run OtherCores . -allcores'
try arm64 GOARCH=arm64 go test -count=1 -short -exec qemu-aarch64
for bytes in 16 32 64 256; do try "SVE2, $bytes bytes" GOARCH=arm64 QEMU_CPU=max,sve-default-vector-length=$bytes FASTP_WANT=sve2 go test -count=1 -run "Wanted|Three|Trio|Fields|Wyche" -exec qemu-aarch64; done
try "SVE2 without SVE" GOARCH=arm64 QEMU_CPU=max GODEBUG=cpu.sve=off FASTP_WANT=neon go test -count=1 -run "Wanted|Three|Trio" -exec qemu-aarch64
try "Apple's number" GOARCH=arm64 QEMU_CPU=max,sve=off,sme=off,midr=0x611f0320 go test -count=1 -run TrioChoice -exec qemu-aarch64
try trampolines GOARCH=arm64 go test -count=1 "-ldflags=-randlayout=2 -debugtramp=2" -run "Fields|Chains" -exec qemu-aarch64
try "generator for amd64" sh -c 'go test -C _asm -count=1 .'
try "generator for arm64" sh -c 'go test -C _asm/arm64 -count=1 .'
for t in windows/arm64 freebsd/arm64 android/arm64 darwin/arm64 darwin/amd64 windows/amd64 linux/s390x linux/riscv64 js/wasm; do try "$t" GOOS="${t%/*}" GOARCH="${t#*/}" go vet; done
units() { GOOS="$1" GOARCH=amd64 go build -o "$d/p" ./testdata/plugin && go tool nm "$d/p" | grep -c -E 'fastp\.(use(IFMA|AVX2)|mul(Pairs)?(384|521))'; }
d=$(mktemp -d) || exit 1; [ "$(units freebsd)" -gt 0 ] && [ "$(units netbsd)" = 0 ] && echo "ok    no vector fields on NetBSD" || { echo "FAIL  vector fields on NetBSD"; bad=1; }; rm -r "$d"
exit $bad
