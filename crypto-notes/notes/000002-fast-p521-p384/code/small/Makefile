# The library, then the checks. README.md says what each check shows, and ../../REQUIREMENTS.md what it needs.
CFLAGS ?= -O2
OUT ?= build
TARGET := $(shell $(CC) -dumpmachine)
X86 = $(filter x86_64%,$(TARGET))
LINUX = $(findstring linux,$(TARGET))
$(shell [ -e asm/machine_aarch64.S ] || sh ../parts/join.sh)
ASM = $(if $(X86),asm/machine_x86_64.S) $(if $(filter aarch64% arm64%,$(TARGET)),asm/machine_aarch64.S)
SRC = $(wildcard c/*.c) $(ASM)
HEADERS = $(wildcard c/*.h asm/*.h asm/*.inc) Makefile $(OUT)/flags
FLAGS = $(filter-out -ftrapv -fsplit-stack,$(CFLAGS)) -std=c99 -fno-jump-tables -D_DEFAULT_SOURCE -Wall -Wextra -Ic
$(shell mkdir -p $(OUT); echo '$(CC) $(CFLAGS)' | cmp -s - $(OUT)/flags || echo '$(CC) $(CFLAGS)' > $(OUT)/flags)

$(OUT)/libfastp.a: $(SRC) $(HEADERS)
	rm -rf $(OUT)/o && mkdir -p $(OUT)/o
	cd $(OUT)/o && $(CC) $(FLAGS) -fPIC -c $(abspath $(SRC))
	rm -f $@ && $(AR) rcs $@ $(OUT)/o/*.o

# Programs in tests/, tools/ and examples/.
vpath %.c tests tools examples
$(OUT)/%: %.c $(SRC) $(HEADERS) $(wildcard tests/*.h)
	$(CC) $(FLAGS) -o $@ $< $(SRC) $(LIBS) $(EXTRA)
LINKED = $(addprefix $(OUT)/,bench bench_public cpu_test dump openssl residue_test sign taint trace_test vectors)
$(LINKED): $(OUT)/libfastp.a
$(LINKED): private SRC := $(OUT)/libfastp.a
INNER = compare_test field_test formula_test number_test program_test public_test refusal_test routine_test
INCLUDE_CURVE = $(addprefix $(OUT)/,$(INNER) apart_test carry_test guard_test pace_test routine_mutants programs rare_test unwind_test)
$(INCLUDE_CURVE): c/curve.c
$(INCLUDE_CURVE): SRC := $(filter-out c/curve.c,$(SRC))
$(INCLUDE_CURVE): FLAGS += -DFIXED=
$(OUT)/detect_test: SRC :=
$(OUT)/direct: SRC := c/formulas.c c/machine.c c/modulus.c
$(OUT)/direct: FLAGS += -DFASTP_NO_ASM
LAZY = $(if $(findstring linux-gnu,$(TARGET)),$(if $(filter -static -fsanitize=% -fno-plt,$(CFLAGS)),,1))
$(OUT)/residue_test: LIBS = $(if $(LAZY),-Wl$(comma)-z$(comma)lazy)
comma = ,
$(OUT)/openssl: LIBS = -lcrypto
STEPS = -no-pie -Wl,--wrap=memcpy,--wrap=memmove,--wrap=memset,-z,now
$(OUT)/step_test: FLAGS += $(STEPS)
$(OUT)/carry_test $(OUT)/routine_mutants: FLAGS += -no-pie
$(OUT)/carry_test $(OUT)/routine_mutants: tests/routine_test.c

listing: $(OUT)/programs
	@$(RUN) $< 0 list

# What every build should pass. RUN is an emulator, if any.
check: check-inner check-rare check-memory check-vectors check-example $(if $(LINUX),check-layout check-unwind $(if $(X86),check-reach $(if $(RUN),,run-carry_test))) \
  $(if $(RUN),,check-openssl $(if $(LINUX),check-signing))
# All that takes minutes, on a Linux host with the tools that REQUIREMENTS.md names.
check-all: check check-combs check-layouts check-steps check-trace check-taint check-options check-trapv check-stacks check-sanitize check-switches check-coverage \
  check-arm check-cpus check-macho check-targets check-gen check-plain check-bytes check-methods check-rust check-rust-combs check-rust-steps check-rust-taint check-rust-cover \
  check-rust-bti check-rust-apple check-rust-targets $(if $(X86),check-rust-cpus)
run-%: $(OUT)/%
	$(RUN) $<
.SECONDARY:
check-inner: $(addprefix run-,$(INNER))
check-rare: $(addprefix run-,rare_test pace_test detect_test cpu_test)
check-memory: $(addprefix run-,guard_test residue_test)
	$(if $(LAZY),LD_BIND_NOT=1 $(RUN) $(OUT)/residue_test) # every call of libc is bound as a first one
check-unwind: run-unwind_test
check-openssl: run-openssl
$(OUT)/apart_test: tests/vectors.c
check-vectors: $(OUT)/vectors $(OUT)/apart_test
	$(RUN) $< testdata/*.txt
	$(RUN) $(OUT)/apart_test testdata/*_ecdsa.txt few
check-example: $(OUT)/sign $(OUT)/dump $(OUT)/direct
	$(RUN) $(OUT)/direct
	$(RUN) $(OUT)/sign
	$(RUN) $(OUT)/dump p521 521 > $(OUT)/p521_const.c
	$(CC) $(FLAGS) -DDUMPED -o $(OUT)/sign_const examples/sign.c $(OUT)/p521_const.c $(OUT)/libfastp.a $(EXTRA)
	$(RUN) $(OUT)/sign_const
check-layout:
	$(MAKE) -sB OUT=$(OUT)/layout CFLAGS=-O0 $(OUT)/layout/libfastp.a
	sh tools/layout.sh $(OUT)/layout/o $(CC) $(FLAGS)

# Secrets.
check-steps: $(OUT)/step_test
	$< $(CALLS)
check-signing: $(OUT)/step_test
	$< 1
check-combs: # the other layouts of fastp_init_with
	for m in 0x100 0x200 0x300 0x400 0x500; do $(MAKE) -s OUT=$(OUT)/comb$$m CFLAGS="$(CFLAGS) -DFASTP_METHOD=$$m" check-inner \
	  check-memory check-vectors $(if $(RUN),,check-openssl) || exit 1; done
CHECKER = ../../proofs/tools-schedule
check-layouts: $(OUT)/programs
	mkdir -p $(OUT)/schedules && $(RUN) $< 0 layouts | python3 tools/schedules.py $(CHECKER) $(OUT)/schedules
check-trace: $(OUT)/trace_test
	$<
check-taint: $(OUT)/taint
	for cpu in 0 $(if $(X86),2 34 290 65538 65826,4 260 65924); do valgrind -q --error-exitcode=1 $< $$cpu || exit 1; done
	for c in control near far joined; do valgrind -q --error-exitcode=42 $< 0 $$c 2> /dev/null; \
	  test $$? = 42 || { echo "control $$c is not seen: see tools/valgrind.sh"; exit 1; }; done
check-options: # results, branches and what compiled code leaves behind depend on the build
	$(MAKE) -s OUT=$(OUT)/options CFLAGS='-O3 -march=native' check-vectors check-memory # step_test may not know its instructions
	for o in -O1 -O3 -Os '-O3 -flto' '-O2 -fno-omit-frame-pointer -fstack-protector-strong'; do \
	  $(MAKE) -s OUT=$(OUT)/options CFLAGS="$$o" check-vectors check-memory check-signing || exit 1; done
check-trapv: # FLAGS drop it: gcc would turn signed arithmetic into calls that branch
	$(MAKE) -s OUT=$(OUT)/trapv CC=gcc CFLAGS='-O2 -ftrapv' check-vectors check-taint
check-stacks: # clearing needs one whole stack: FLAGS drop the first option, machine.h refuses the second
	$(MAKE) -s OUT=$(OUT)/split CFLAGS='-O2 -fsplit-stack' check-memory
	clang $(FLAGS) -fsanitize=safe-stack -fsyntax-only c/machine.c 2>&1 | grep -q 'without -fsanitize=safe-stack'

# Other builds, and longer searches.
check-sanitize:
	$(MAKE) check-inner check-openssl check-example $(OUT)/sanitize/vectors OUT=$(OUT)/sanitize \
	  CFLAGS='-O1 -fsanitize=address,undefined -fno-sanitize-recover=all'
	$(OUT)/sanitize/vectors testdata/rfc.txt testdata/wycheproof_ecdh.txt few
check-switches: # each with the machines that have to be gone
	for s in ASM: $(if $(X86),IFMA:ifma AVX2:avx2 MULX:mulx ASM384:.*384 ASM521:.*521,SVE:sve); do \
	  $(CC) $(FLAGS) -DFASTP_NO_$${s%:*} -o $(OUT)/switch tests/vectors.c $(SRC) && ! nm $(OUT)/switch | grep "fastp_run_$${s#*:}" && \
	  FASTP_REQUIRE= $(RUN) $(OUT)/switch testdata/rfc.txt few || exit 1; done
check-coverage: # needs clang 18 and its llvm-cov, and a core with IFMA or SVE2
	@python3 tests/coverage.py $(OUT)/coverage
check-mutants: $(OUT)/routine_mutants # lists what routine_test does not notice; SET is a value of cpu
	for bits in 384 521; do seq 0 $$(($(JOBS) - 1)) | xargs -P $(JOBS) -I@ $< $(SET) $$bits @ $(JOBS); done
SECONDS ?= 600
JOBS ?= 8
ARITHMETIC = p384 p521 modulus machine # built plain: it has few branches to follow, and its loops would drown them
fuzz: $(OUT)/openssl # the same calls, chosen by libFuzzer
	@mkdir -p $(OUT)/corpus && $< 1 600 $(OUT)/corpus
	cd $(OUT) && clang $(FLAGS) -I$(abspath c) -c $(abspath $(ARITHMETIC:%=c/%.c))
	clang $(FLAGS) -g -DFUZZ -fsanitize=fuzzer,address,undefined -fno-sanitize-recover=all -o $(OUT)/fuzz tests/openssl.c \
	  $(filter-out $(ARITHMETIC:%=c/%.c),$(SRC)) $(ARITHMETIC:%=$(OUT)/%.o) -lcrypto
	cd $(OUT) && ./fuzz -jobs=$(JOBS) -workers=$(JOBS) -max_len=400 -len_control=0 -use_value_profile=1 -max_total_time=$(SECONDS) corpus

# Other processors, under qemu.
ARM = CC=aarch64-linux-gnu-gcc CFLAGS='-O2 -static' OUT=$(OUT)/arm
check-arm check-bti check-plain: override export FASTP_REQUIRE = neon,words,sve,dit,sb
check-arm: check-bti # NEON, then SVE2 with vectors of 128, 256 and 512 bits
	$(MAKE) check $(ARM) RUN='qemu-aarch64 -cpu neoverse-v1' FASTP_REQUIRE=neon,words,dit
	$(MAKE) check check-switches $(ARM) RUN='qemu-aarch64 -cpu neoverse-n2' FASTP_REQUIRE=$(FASTP_REQUIRE)
	for bytes in 32 64; do q="qemu-aarch64 -cpu max,sve-default-vector-length=$$bytes"; \
	  $$q $(OUT)/arm/field_test 1 400 && $$q $(OUT)/arm/vectors testdata/rfc.txt few && $$q $(OUT)/arm/residue_test asm || exit 1; done
	qemu-aarch64 -cpu max,sve-default-vector-length=256 $(OUT)/arm/residue_test asm # the largest frame of a signal
BTI = -mbranch-protection=standard
QEMU = qemu-aarch64 -cpu max -L /usr/aarch64-linux-gnu
check-bti: # the loader enforces branch targets on a library marked throughout; the control has lost the assembly's pads
	@mkdir -p $(OUT)/bti/control
	sed '/hint #34$$/d' asm/machine_aarch64.S > $(OUT)/bti/control.S
	for v in .:asm/machine_aarch64.S control:$(OUT)/bti/control.S; do aarch64-linux-gnu-gcc $(FLAGS) $(BTI) -Iasm -Wa,-Iasm -fPIC -shared \
	  -nostartfiles -Wl,-z,force-bti,--fatal-warnings,-soname,fastp.so -o $(OUT)/bti/$${v%:*}/fastp.so c/*.c $${v#*:} || exit 1; done
	aarch64-linux-gnu-gcc $(FLAGS) $(BTI) -o $(OUT)/bti/vectors tests/vectors.c $(OUT)/bti/fastp.so
	$(QEMU) -E LD_LIBRARY_PATH=$(OUT)/bti $(OUT)/bti/vectors testdata/rfc.txt few
	$(QEMU) -E LD_LIBRARY_PATH=$(OUT)/bti/control $(OUT)/bti/vectors testdata/rfc.txt few; test $$? = 132 # SIGILL
AVX2 = -c -o $(OUT)/avx2.o -Wa,-march=generic64+avx2+bmi+bmi2+adx+fma+ibt
CORES = Nehalem:0 SandyBridge:0 Haswell:0 Broadwell:2 Broadwell,-avx:0 Broadwell,-avx2:0 Broadwell,-bmi1,-bmi2:0 Broadwell,-bmi2:0 Broadwell,-xsave:0 \
  Broadwell,level=6:0 Broadwell,model=142:2 Broadwell,model=143:66 Broadwell,model=207:8194 Broadwell,model=173:1026 Broadwell,family=26:2 \
  Broadwell,model=85:65538 Broadwell,model=86:2 EPYC:34 EPYC,model=32:34 EPYC,model=49:65826 \
  EPYC,family=25:65570 EPYC,family=25,-fma:34 EPYC,family=26:65698 EPYC,-adx:0
check-cpus: # detection on other cores
	@mkdir -p $(OUT)
	for t in x86_64 aarch64; do $$t-linux-gnu-gcc $(FLAGS) -static -o $(OUT)/cpu_$$t tests/cpu_test.c c/cpu.c || exit 1; done
	for c in $(CORES); do \
	  qemu-x86_64 -cpu $${c%:*} $(OUT)/cpu_x86_64 $${c#*:} 2> /dev/null || exit 1; done
	x86_64-linux-gnu-gcc $(FLAGS) -DFASTP_NO_ASM -static -o $(OUT)/cpu_none tests/cpu_test.c c/cpu.c && qemu-x86_64 $(OUT)/cpu_none 0
	for c in neoverse-n1:4 neoverse-v1:327948 neoverse-n2:2332; do qemu-aarch64 -cpu $${c%:*} $(OUT)/cpu_aarch64 $${c#*:} || exit 1; done
	aarch64-linux-gnu-gcc $(FLAGS) -static -o $(OUT)/vectors_aarch64 tests/vectors.c c/*.c asm/machine_aarch64.S
	FASTP_REQUIRE=neon qemu-aarch64 -cpu neoverse-n1 $(OUT)/vectors_aarch64 testdata/rfc.txt few # has neither DIT nor sb
	x86_64-linux-gnu-gcc $(FLAGS) -static -o $(OUT)/vectors_x86_64 tests/vectors.c c/*.c asm/machine_x86_64.S
	FASTP_REQUIRE=avx2,mulx qemu-x86_64 -cpu EPYC $(OUT)/vectors_x86_64 testdata/rfc.txt few 2> /dev/null # has no AVX-512
	x86_64-linux-gnu-gcc $(AVX2) -DFASTP_NO_IFMA asm/machine_x86_64.S # GNU as refuses what these cores lack
	x86_64-linux-gnu-gcc $(AVX2) asm/machine_x86_64.S 2>&1 | grep -q 'is not supported' # the control
check-macho: # LLVM's assembler takes the text for macOS; two headers stand in for the system's, and nothing is linked
	@mkdir -p $(OUT)/macho/sys && echo 'int sysctlbyname();' > $(OUT)/macho/sys/sysctl.h && printf '#include <stddef.h>\nvoid *memcpy(), *memmove(), *memset();\nsize_t strlen();\nint memcmp();\n' > $(OUT)/macho/string.h
	for t in x86_64 arm64; do for f in c/*.c asm/*.S; do \
	  clang --target=$$t-apple-macos11 -O2 -w -ffreestanding -I$(OUT)/macho -c -o $(OUT)/macho/o $$f || exit 1; done; done
	for t in x86_64:x86_64 arm64:aarch64; do o=$(OUT)/macho/parts; { cat asm/machine_$${t#*:}.S; echo .subsections_via_symbols; } > $$o.S; \
	  clang --target=$${t%:*}-apple-macos11 -Iasm -c -o $$o.o $$o.S && $$(rustc --print sysroot)/lib/rustlib/*/bin/rust-lld -flavor darwin -dylib \
	    -arch $${t%:*} -platform_version macos 11 11 -dead_strip $$(llvm-nm $$o.o | sed -n 's/.* \(_fastp_run\)/-u \1/p') -o $$o $$o.o && \
	  test $$(llvm-size -m $$o | awk '/__text/ { print $$NF }') -ge $$(llvm-size -m $$o.o | awk '/__text/ { print $$NF }') || exit 1; done # as rustc links it
check-targets: # the portable code on other processors, and what other systems change
	@mkdir -p $(OUT)/targets
	for t in mips64el-linux-gnuabi64:mips64el powerpc64le-linux-gnu:ppc64le riscv64-linux-gnu:riscv64 s390x-linux-gnu:s390x; do \
	  $${t%:*}-gcc $(FLAGS) -static -o $(OUT)/targets/vectors tests/vectors.c c/*.c && \
	  FASTP_REQUIRE= qemu-$${t#*:} $(OUT)/targets/vectors testdata/rfc.txt few || exit 1; done
	for t in mips64el-linux-gnuabi64:'move..24,.0' powerpc64le-linux-gnu:'xx.* 13,' riscv64-linux-gnu:ft11,zero s390x-linux-gnu:'vzero\|lzdr'; do \
	  $${t%:*}-gcc -O2 -S -o - c/machine.c | grep -q "$${t#*:}" || exit 1; done # registers are cleared
	clang --target=powerpc64le-linux-gnu -faltivec-src-compat=xl -fsyntax-only c/p384.c 2>&1 | grep -q "'lanes' declared as an array with a negative size"
	test "$$(for s in freebsd netbsd; do clang --target=x86_64-unknown-$$s -ffreestanding -S -o - c/cpu.c | grep -c xgetbv; done | xargs)" = '1 0'
	for t in x86_64:IBT,.SHSTK aarch64:BTI,.PAC; do $${t%:*}-linux-gnu-gcc -DFASTP_NO_ASM -c -o $(OUT)/targets/empty.o asm/machine_$${t%:*}.S && \
	  readelf -n $(OUT)/targets/empty.o | grep -q $${t#*:} || exit 1; done
check-rust-targets: # x18 is cleared where it is a temporary, and detection returns 0 where it cannot ask (needs rust-src)
	for t in aarch64-unknown-freebsd aarch64-unknown-netbsd aarch64-unknown-openbsd aarch64-unknown-none aarch64-linux-android \
	    aarch64-unknown-linux-ohos x86_64-apple-darwin x86_64-unknown-freebsd x86_64-unknown-netbsd x86_64-unknown-openbsd x86_64-fortanix-unknown-sgx; do \
	  RUSTC_BOOTSTRAP=1 cargo rustc -q -Zbuild-std=core --release --lib --target $$t --target-dir $(OUT)/targets -- \
	    -Zcross-crate-inline-threshold=never --emit llvm-ir=$(OUT)/targets/$$t.ll || exit 1; done
	test "$$(cd $(OUT)/targets; grep -lE '"mov x18, xzr"|xgetbv' *.ll | xargs)" = \
	  'aarch64-unknown-freebsd.ll aarch64-unknown-netbsd.ll aarch64-unknown-none.ll aarch64-unknown-openbsd.ll x86_64-apple-darwin.ll x86_64-unknown-freebsd.ll x86_64-unknown-openbsd.ll'
	test "$$(cd $(OUT)/targets; grep -l 1075970048 x86_64*.ll | xargs)" = 'x86_64-unknown-freebsd.ll x86_64-unknown-openbsd.ll' # the bits DQ, IFMA and BW: macOS does not ask
	test $$(cd $(OUT)/targets; for s in free open; do sed -n '/^define.*3Cpu6detect/,/^}/p' x86_64-unknown-$${s}bsd.ll | wc -l; done | uniq | wc -l) = 2 # OpenBSD has one more condition
	test $$(cd $(OUT)/targets; grep -hA2 '^define.*3Cpu6detect' *bsd.ll *none.ll *sgx.ll | grep -c 'ret i32 0') = 6
	for f in '' fixed-x18; do RUSTC_BOOTSTRAP=1 cargo rustc -q -Zbuild-std=core --release --lib --features "$$f" \
	  --target aarch64-unknown-linux-gnu --target-dir $(OUT)/targets -- --emit llvm-ir=$(OUT)/targets/linux$$f || exit 1; done
	test "$$(cd $(OUT)/targets; grep -l '"mov x18, xzr"' linux*)" = linux

# The generator and its output.
check-reach: # no entry for secrets reaches floating point
	python3 tools/reach.py $(OUT)

check-gen: # the sum is that of the text, without comments, as probed on Granite and Emerald Rapids (README): after a change, probe again, then update it
	python3 tools/shift.py --check
	test -z "$$(gofmt -l gen)" && go vet ./gen && go test -c -o $(OUT)/gen_test ./gen && $(OUT)/gen_test
	! grep -w "[xw]18" asm/machine_aarch64.S # the register of the platform
	test $$(grep -c "cfi_offset\|cfi_register" asm/machine_aarch64.S) = $$(grep -c cfi_restore asm/machine_aarch64.S) # no red zone keeps them
	awk '/cfi_startproc/ {d = 0; on = 1} /def_cfa_register/ {on = 0} on && /^\t(add|sub) sp, sp/ {d += ($$1 == "sub" ? 1 : -1) * substr($$4, 2) * ($$5 ? 4096 : 1); getline; \
	  if ($$1 !~ /def_cfa/ || $$NF != d) exit 1}' asm/machine_aarch64.S # a signal can follow each move of sp
	rm -rf $(OUT)/asm && mkdir $(OUT)/asm && go run ./gen $(OUT)/asm
	for t in x86_64 aarch64; do diff $(OUT)/asm/machine_$$t.S asm || exit 1; done
	test "$$(cat asm/abi.h asm/elf.inc asm/machine_x86_64.S | perl -0pe 's,\s*/\*.*?\*/,,gs' | cksum)" = '4170522762 3527778'
	diff $(OUT)/asm/chains.h c && diff $(OUT)/asm/chains.rs rust/src
.PHONY: check-methods
check-methods: # the checks again under each method of fastp_init_with, in C and in Rust
	for m in 1 2 3 4 5 6 7 8 9 a; do o=$(OUT)/method$$m; $(MAKE) -s OUT=$$o CFLAGS="-O2 -DFASTP_METHOD=0x$$m" CALLS=0 \
	  check-vectors check-memory check-openssl check-steps check-trace check-taint $$o/programs && FASTP_METHOD=$$m RUSTFLAGS="--cfg fastp_method" \
	  FASTP_PROGRAMS=$$o/programs cargo test -q --release --target-dir $$o/rust -- --include-ignored --skip taint || exit 1; done
	for m in 101 202 303 404 505 106 207 308 409 50a; do $(MAKE) -s OUT=$(OUT)/method$$m CFLAGS="-O2 -DFASTP_METHOD=0x$$m" check-vectors run-program_test || exit 1; done # with a layout
check-plain: # the assembly in the order in which gen writes them down
	mkdir -p $(OUT)/plain && cp asm/* $(OUT)/plain && PLAIN=1 go run ./gen $(OUT)/plain
	$(if $(X86),PLAIN=1 $(MAKE) check-inner OUT=$(OUT)/plain/x86 ASM=$(OUT)/plain/machine_x86_64.S CFLAGS='-O2 -Iasm' FASTP_REQUIRE=ifma)
	PLAIN=1 $(MAKE) check-inner $(ARM) OUT=$(OUT)/plain ASM=$(OUT)/plain/machine_aarch64.S CFLAGS='-O2 -static -Wa,-Iasm' RUN='qemu-aarch64 -cpu max' FASTP_REQUIRE=$(FASTP_REQUIRE)
same = sh tools/same.sh $$o
check-bytes: # the control has nop for ret, and has to differ; LLD may turn adrp and add into nop and adr unless told not to
	@mkdir -p $(OUT)/bytes
	for t in x86_64 aarch64; do g=$$t-linux-gnu; r=$$t-unknown-linux-gnu; o=$(OUT)/bytes/$$t.o; $$g-gcc -c -o $$o asm/machine_$$t.S || exit 1; \
	  for c in $$g-gcc "clang --target=$$g"; do \
	    $$c $(FLAGS) -o $(OUT)/bytes/sign examples/sign.c c/*.c asm/machine_$$t.S && $(same) $(OUT)/bytes/sign || exit 1; done; \
	  for lto in off thin fat; do CARGO_PROFILE_RELEASE_LTO=$$lto RUSTFLAGS="-Clinker=$$g-gcc -Clink-arg=-Wl,--no-relax" cargo build -q --release --target $$r \
	    --target-dir $(OUT)/bytes --example bench && $(same) $(OUT)/bytes/$$r/release/examples/bench || exit 1; done; \
	  sed 's/^\tret$$/nop/' asm/machine_$$t.S > $(OUT)/bytes/control.S; $$g-gcc $(FLAGS) -Iasm -Wa,-Iasm -o $(OUT)/bytes/control \
	    examples/sign.c c/*.c $(OUT)/bytes/control.S && $(same) $(OUT)/bytes/control | grep 'text differs' || { echo 'the control does not differ'; exit 1; }; done
	x86_64-linux-gnu-objcopy -O binary -j .text $(OUT)/bytes/x86_64.o $(OUT)/bytes/text # as probed on Granite and Emerald Rapids
	test "$$(cksum < $(OUT)/bytes/text)" = '3357066578 641394'

# The crate.
check-rust: $(OUT)/programs
	python3 tools/routines-rust.py | diff - rust/src/routines.rs
	FASTP_PROGRAMS=$< cargo test --release -- --include-ignored --skip taint
	cargo test --release --no-default-features
	RUSTFLAGS=-Cdebug-assertions cargo test --release --target-dir $(OUT)/debug --lib --test vectors
	RUSTFLAGS=-Ctarget-cpu=native cargo test --release --target-dir $(OUT)/native --lib --test vectors --test secrets
check-rust-combs: # programs and tables as in C, and the tests, under the other layouts
	for m in 100 200 300 400 500; do $(MAKE) -s OUT=$(OUT)/comb0x$$m CFLAGS="$(CFLAGS) -DFASTP_METHOD=0x$$m" $(OUT)/comb0x$$m/programs && \
	  FASTP_METHOD=$$m RUSTFLAGS="--cfg fastp_method" FASTP_PROGRAMS=$(OUT)/comb0x$$m/programs cargo test -q --release --target-dir $(OUT)/combs -- \
	  --include-ignored --skip taint --skip long_digests || exit 1; done
check-rust-steps: # check-steps on the crate
	cargo build -q --release --target-dir $(OUT)/steps
	rustc --edition 2021 -O --crate-type staticlib -o $(OUT)/steps/fastp.a tests/steps_rust.rs --extern fastp=$(OUT)/steps/release/libfastp.rlib
	$(CC) $(FLAGS) -DRUST $(STEPS),--gc-sections -o $(OUT)/steps/test tests/step_test.c $(OUT)/steps/fastp.a
	$(OUT)/steps/test $(CALLS)
check-rust-taint:
	CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUNNER='valgrind -q' CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_RUNNER='valgrind -q' \
	  cargo test --release --test secrets -- --ignored
check-rust-cover: # every region runs, every condition is met and missed
	python3 tools/cover-rust.py
check-rust-long: # against libcrypto, some minutes
	FASTP_ROUNDS=20000 FASTP_SEED=$$(date +%s) cargo test --release --test openssl -- --ignored
check-rust-cpus: # x86-64: detection on the cores of check-cpus
	for c in $(CORES); do FASTP_CPU=$${c#*:} CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUNNER="qemu-x86_64 -cpu $${c%:*}" \
	  cargo test -q --release --lib machines 2> /dev/null | grep 'ok. 1 passed' || exit 1; done
check-rust-apple: # detection on Apple's systems, on any host
	cargo build -q --release --target-dir $(OUT)/apple
	sed -n '/^#.cfg(target_vendor = "apple")/,/^}/p' rust/src/aarch64.rs | tail -n +2 > $(OUT)/apple/detect.rs
	FASTP_DETECT=$(abspath $(OUT))/apple/detect.rs rustc --edition 2021 -o $(OUT)/apple/test tests/apple_rust.rs --extern fastp=$(OUT)/apple/release/libfastp.rlib
	$(OUT)/apple/test
check-rust-bti:
	RUSTC_BOOTSTRAP=1 RUSTFLAGS='-Zbranch-protection=bti -Cunsafe-allow-abi-mismatch=branch-protection -Clinker=aarch64-linux-gnu-gcc' \
	  cargo build --release --target aarch64-unknown-linux-gnu --example bti
	e=target/aarch64-unknown-linux-gnu/release/examples/bti; $(QEMU) $$e && { $(QEMU) $$e control; test $$? = 132; }
# Miri interprets code for this target on any host.
MIRI = RUSTFLAGS='--cfg cosim' MIRIFLAGS="-Zmiri-strict-provenance $(1)" cargo miri test --target x86_64-unknown-linux-gnu --no-default-features --lib --
check-miri: # the portable code, under both models of borrows
	$(call MIRI,) few marked_digits machines | grep 'ok. 3 passed'
	$(call MIRI,-Zmiri-tree-borrows) few | grep 'ok. 1 passed'
check-miri-long: # all operations, an hour
	for c in 14 15; do $(call MIRI,-Zmiri-env-set=FASTP_CASES=$$c) few | grep 'ok. 1 passed' || exit 1; done
check-kani:
	RUSTFLAGS='--cfg miri' cargo kani --no-default-features -j --output-format terse
PROOFS ?= ../../proofs
check-cosim: # against the translation that the proofs are about; its cases take any feature word
	@[ "$$(uname -m)" != x86_64 ] || grep -qw avx512f /proc/cpuinfo || { echo "check-cosim needs AVX-512 on x86-64" >&2; exit 1; }
	bash $(PROOFS)/tools-aeneas/translate.sh . --check
	bash $(PROOFS)/tools-aeneas/cosim.sh . $(OUT)/cosim

.PHONY: listing fuzz check $(addprefix check-,all signing inner rare memory unwind openssl vectors example layout reach steps trace taint options trapv \
  sanitize switches coverage mutants arm bti cpus macho targets gen plain bytes rust rust-steps rust-taint rust-cover rust-long rust-cpus rust-apple rust-bti rust-targets \
  miri miri-long kani cosim)
