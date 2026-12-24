CFLAGS ?= -O2
OUT ?= build
$(if $(filter 1,$(words $(OUT))),,$(error OUT must be one word))
ASM = asm
VECTORS ?= ../vectors
MACHINE := $(shell $(CC) -dumpmachine)
ARCH = $(if $(filter x86_64%,$(MACHINE)),x86_64,$(if $(filter aarch64% arm64%,$(MACHINE)),aarch64,none))
FLAGS = $(CFLAGS) -std=c11 -fwrapv -D_DEFAULT_SOURCE -Wall -Wextra -fPIC -Iinclude -Ic -Iasm/include -Wa,-Iasm/include
FLAGS += $(if $(filter aarch64%,$(MACHINE)),-ffixed-x18) # the exit code does not clear x18: some platforms reserve it for their own use
# Stack frames span many pages, so each page is probed as the stack grows. gcc for AArch64 assumes 64 KiB guards otherwise.
takes = $(shell echo | $(CC) -Werror $(1) -xc -c -o /dev/null - 2>/dev/null && echo $(1))
FLAGS += $(call takes,-fstack-clash-protection) $(call takes,--param=stack-clash-protection-guard-size=12)
# Otherwise gcc would reuse addresses across calls, spilling and reloading them (README, Secrets).
$(OUT)/target_avx%.o $(OUT)/target_zen.o: FLAGS += $(call takes,-fno-gcse --param=max-cse-insns=1)
OBJECTS = $(patsubst c/%.c,$(OUT)/%.o,$(wildcard c/*.c)) $(patsubst $(ASM)/$(ARCH)/%.S,$(OUT)/%.o,$(wildcard $(ASM)/$(ARCH)/*.S))
TESTS = $(patsubst %.c,$(OUT)/%,$(notdir $(wildcard tests/*.c tests/fuzz/*.c)))

$(OUT)/libfastpq.a: $(OBJECTS)
	rm -f $@ && $(AR) rcs $@ $^
$(OUT)/%.o: c/%.c $(wildcard include/*.h c/*.h c/*.inc c/target_sha3.c) # inlining across files would move frames out of the cleared stack
	@mkdir -p $(OUT)
	$(CC) $(FLAGS) -fno-lto -c -o $@ $<
REWRITE = $(if $(PLAIN_LOADS)$(findstring sanitize,$(CFLAGS))$(findstring NO_ASM,$(CFLAGS)),,$(filter x86_64,$(ARCH)))
ifneq ($(REWRITE),) # words reach general registers through a vector register (README, Loads in compiled code)
FIXED := $(call takes,-ffixed-r11 -ffixed-xmm15)
$(patsubst %,$(OUT)/target_%.o,avx2 avx512y avx512 zen): $(OUT)/%.o: c/%.c tools/loads.awk $(wildcard include/*.h c/*.h c/*.inc)
	@mkdir -p $(OUT)
	$(CC) $(FLAGS) $(FIXED) -fno-lto -S -o $(@:.o=.s) $<
	awk -v fixed=$(if $(FIXED),1) -f tools/loads.awk $(@:.o=.s) > $(@:.o=.loads.s) && $(CC) $(filter-out -g -g1 -g2 -g3 -flto%,$(CFLAGS)) -w -c -o $@ $(@:.o=.loads.s)
endif
$(OUT)/%.o: $(ASM)/$(ARCH)/%.S $(wildcard asm/include/*)
	@mkdir -p $(OUT)
	$(CC) $(FLAGS) -c -o $@ $<
ifneq ($(filter %linux-gnu,$(MACHINE)),) # tests call routines that no target uses, so the whole archive is linked
WHOLE = -Wl,--whole-archive
PART = -Wl,--no-whole-archive
else ifneq ($(findstring apple,$(MACHINE)),)
WHOLE = -Wl,-all_load,-undefined,dynamic_lookup
endif
LINUX = $(findstring linux,$(MACHINE))
ifneq ($(LINUX)$(findstring bsd,$(MACHINE)),)
NOW = -Wl,-z,now # lazy binding saves registers on the stack (README, Requirements)
endif
vpath %.c tests tests/fuzz tests/secrets tools
$(OUT)/%: %.c $(OUT)/libfastpq.a $(wildcard tests/*.h tests/*/*.h)
	$(CC) $(FLAGS) -Itests -o $@ $< $(WHOLE) $(OUT)/libfastpq.a $(PART) -lm $(NOW) $(LDFLAGS)

# Each program in tests/ is run with the vector directory as argument. This build includes the portable code for every pool width.
check:
	awk -f tests/fences.awk asm/*/*.S
	$(MAKE) run-tests OUT=$(OUT)/test CFLAGS='$(CFLAGS) -DFASTPQ_ALL_WIDTHS'
	$(if $(filter none,$(ARCH))$(findstring sanitize,$(CFLAGS)),,$(MAKE) check-residue)
	$(MAKE) check-limits
	$(if $(REWRITE),$(if $(filter %linux-gnu,$(MACHINE)),$(MAKE) check-loads))
run-tests: $(TESTS)
	for t in $^; do echo $$t; $(RUN) $$t $(VECTORS) || exit 1; done
check-sanitize:
	$(MAKE) check OUT=$(OUT)/sanitize CFLAGS='-O1 -fsanitize=address,undefined -fno-sanitize-recover=all'
check-portable:
	$(MAKE) check OUT=$(OUT)/portable CFLAGS='$(CFLAGS) -DFASTPQ_NO_ASM'
# Fuzzing against AWS-LC, whose source bench/compare/compare.py fetch awslc unpacks: build/fuzz/fuzz_* run under libFuzzer, and
# build/awslc/fuzz_* print AWS-LC's results for a corpus. tests/fuzz/run.sh runs them.
AWSLC ?= ../bench/compare/work/src/aws-lc-sys/aws-lc
FUZZERS = fuzz_kem fuzz_dsa fuzz_sha3
AGAINST = -DFASTPQ_ALL_WIDTHS -DAWSLC -I$(AWSLC) -I$(AWSLC)/include
UNCOUNTED = -fno-sanitize-coverage=inline-8bit-counters,pc-table,trace-cmp,indirect-calls,stack-depth # only the library guides the search
fuzz: $(OUT)/aws-lc/crypto/libcrypto.a
	$(MAKE) $(FUZZERS:%=$(OUT)/fuzz/%) OUT=$(OUT)/fuzz CC=clang LDFLAGS='$< -fsanitize=fuzzer $(UNCOUNTED)' \
	  CFLAGS='-O2 -g -fsanitize=fuzzer-no-link,address,undefined -fno-sanitize-coverage=trace-cmp -fno-sanitize-recover=all -DLIBFUZZER $(AGAINST)'
	$(MAKE) $(FUZZERS:%=$(OUT)/awslc/%) OUT=$(OUT)/awslc LDFLAGS='$< -lpthread' CFLAGS='$(CFLAGS) $(AGAINST)'
$(OUT)/aws-lc/crypto/libcrypto.a:
	cmake -S $(AWSLC) -B $(OUT)/aws-lc -DCMAKE_BUILD_TYPE=Release -DBUILD_TESTING=OFF -DBUILD_LIBSSL=OFF -DBUILD_TOOL=OFF \
	  -DDISABLE_GO=ON -DDISABLE_PERL=ON -DENABLE_SOURCE_MODIFICATION=OFF > /dev/null && $(MAKE) -s -C $(OUT)/aws-lc crypto
# What calls leave behind. bench/taint tracks secrets through branches and addresses.
SECRETS = $(MAKE) OUT=$(OUT)/secrets CFLAGS='$(CFLAGS) -g -DFASTPQ_TAINT'
CPUS = 0 $(if $(filter x86_64,$(ARCH)),1) $(if $(filter aarch64,$(ARCH)),4)
check-residue: # under LD_BIND_NOT glibc binds at every call what it binds lazily
	@$(if $(filter none,$(ARCH)),echo check-residue runs on x86-64 and AArch64 only; exit 1)
	+$(SECRETS) $(OUT)/secrets/residue && LD_BIND_NOT=1 $(RUN) $(OUT)/secrets/residue > $(OUT)/secrets/residue.txt || { grep -v ^ok $(OUT)/secrets/residue.txt; exit 1; }
check-binding: # glibc: the residue test finds secrets on the stack if the C library is bound lazily
ifneq ($(filter-out none,$(ARCH))$(LINUX)$(findstring musl,$(MACHINE))$(findstring android,$(MACHINE)),$(ARCH)linux)
	@echo check-binding: skipped
else
	$(MAKE) OUT=$(OUT)/lazy CFLAGS='$(CFLAGS) -fplt -g -DFASTPQ_TAINT' LDFLAGS='$(LDFLAGS) -Wl,-z,lazy' $(OUT)/lazy/residue
	env -u LD_BIND_NOW LD_BIND_NOT=1 $(RUN) $(OUT)/lazy/residue | grep -q '^FAIL.* differ: [1-9]' || { echo nothing is left under lazy binding; exit 1; }
endif
IMPORTS = mem(cpy|move|set|cmp)|bcmp|__mem(cpy|move|set)_chk|__stack_chk_(fail|guard)|_GLOBAL_OFFSET_TABLE_
foreign = { $(CC) -r -nostdlib -o $(OUT)/whole.o $(1) && nm -u $(OUT)/whole.o || echo failed; } | grep -vxE ' *U ($(2))'
check-imports: $(OBJECTS) # the names that the library takes from outside; as a control, memmove is found if it is not listed
ifneq ($(filter %linux-gnu,$(MACHINE)),)
	! $(call foreign,$^,$(IMPORTS)|getauxval)
	! $(call foreign,$(filter-out %/cpu.o,$^),$(IMPORTS)|fastpq_cpu)
	$(call foreign,$^,$(subst move|,,$(IMPORTS))) | grep -qw memmove
else
	@echo check-imports: skipped
endif
check-limits:
	+$(SECRETS) $(OUT)/secrets/limits && $(RUN) $(OUT)/secrets/limits
check-options: # the data left behind by compiled code depends on the compiler and options
	for c in gcc clang; do for o in -O1 -O2 -O3 -Os '-O2 -fno-omit-frame-pointer -fstack-protector-strong'; do echo $$c $$o; rm -rf $(OUT)/options; mkdir -p $(OUT); \
	  $(MAKE) -s check-residue check-imports $(if $(REWRITE),$(if $(filter %linux-gnu,$(MACHINE)),check-loads)) OUT=$(OUT)/options CC=$$c CFLAGS="$$o" > $(OUT)/options.txt || { grep -v ^ok $(OUT)/options.txt; s=1; }; done; done; exit $$s
check-lto: # -flto in CFLAGS does not reach the library
	for c in gcc clang; do rm -rf $(OUT)/lto; $(MAKE) -s check-residue OUT=$(OUT)/lto CC=$$c CFLAGS='-O2 -flto' && \
	  for o in $(OUT)/lto/secrets/*.o; do readelf -S $$o | grep -q '[.]text' && ! readelf -S $$o | grep -q gnu.lto_ || exit 1; done || exit 1; done
check-loads: $(OUT)/libfastpq.a # x86-64: tools/loads.awk keeps the meaning of each form (needs AVX2), and leaves no load in the objects
	if grep -qw avx2 /proc/cpuinfo; then python3 tools/loads_test.py; fi
	python3 tools/loads.py $(patsubst %,$(OUT)/target_%.o,avx2 avx512y avx512 zen)
# In the portable arithmetic LLVM emits no select, minimum, maximum, absolute value or saturating sum, and turns no comparison into a number:
# some processors branch on these. Excepted are the samplers, the width of a field and the maximum of two addresses. Branches are not read.
check-selects:
	for t in i586-linux thumbv6m-none-eabi riscv32 wasm32 x86_64-linux aarch64-linux; do for o in -O2 -O3 -Os; do for f in kem dsa; do \
	  clang --target=$$t $$o -ffreestanding -Ic -Itests/freestanding -S -emit-llvm -o - c/$${f}_portable.c | \
	  awk '/^define/ { f = $$0 } / = (select|[zs]ext (nneg )?(<[0-9]+ x )?i1[ >])|@llvm[.]([su](min|max)|abs|[su](add|sub)[.]sat)/ && !/^declare|umax.i64/ && \
	    f !~ /sample/ && !(/i32 [36], i32 4$$/ && f ~ /@(commit_row|verify_row|hint|pack_eta|windows)[(]/) { print f; bad = 1 } END { exit bad || !f }' || exit 1; done; done; done
gen:
	unset ASM PLAIN LISTED WITHOUT FLAT WIDE; python3 gen/main.py && python3 gen/dsa_tables.py && python3 gen/plan.py && python3 gen/plan_dsa.py
check-gen: # the generator leaves asm/ and c/ as they are
	python3 gen/core_test.py
	python3 gen/plan_test.py
	t=$$(mktemp) && find asm c -type f | sort | xargs sha256sum > "$$t" && $(MAKE) -s gen > /dev/null && find asm c -type f | sort | xargs sha256sum | diff "$$t" - && rm "$$t"
check-plain: # the routines in the order in which gen/ writes them down
	PLAIN=1 ASM=$(OUT)/plain/asm python3 gen/main.py && python3 tools/plain.py $(OUT)/plain/asm
	$(MAKE) check OUT=$(OUT)/plain ASM=$(OUT)/plain/asm
check-veneers: # AArch64: the tests pass with x16 and x17 overwritten at the entry of every function, as by a veneer, and fail with x3
ifneq ($(ARCH)$(LINUX)$(findstring NO_ASM,$(CFLAGS)),aarch64linux)
	@echo check-veneers: skipped
else
	for r in 16:17 3:3; do mkdir -p $(OUT)/x$${r%:*} && cp -r asm/include $(OUT)/x$${r%:*} && \
	  sed -i "s/^  hint #34$$/&\n  mov x$${r%:*}, #0x1234\n  mov x$${r#*:}, #0x5678/" $(OUT)/x$${r%:*}/include/fastp_a64_elf.inc || exit 1; done
	$(MAKE) run-tests OUT=$(OUT)/x16 CFLAGS='$(CFLAGS) -DFASTPQ_ALL_WIDTHS -I$(OUT)/x16/include -Wa,-I$(OUT)/x16/include'
	$(MAKE) $(OUT)/x3/vectors_sha3 OUT=$(OUT)/x3 CFLAGS='$(CFLAGS) -DFASTPQ_ALL_WIDTHS -I$(OUT)/x3/include -Wa,-I$(OUT)/x3/include'
	! $(RUN) $(OUT)/x3/vectors_sha3 $(VECTORS) > /dev/null
endif
.PHONY: check-binding check-imports check-veneers
check-formats: # LLVM's assembler accepts every file, for both ELF and Mach-O
	for t in x86_64-linux-gnu x86_64-apple-macos aarch64-linux-gnu arm64-apple-macos; do a=$$(echo $$t | sed 's/-.*//; s/arm64/aarch64/'); \
	  for f in asm/$$a/*.S; do clang --target=$$t -Iasm/include -c -o /dev/null $$f || exit 1; done; done
	t=$$(mktemp -d) && for f in c/target_avx*.c c/target_zen.c; do clang --target=x86_64-apple-macos -O2 -ffreestanding -Itests/freestanding -Iinclude -Ic -S -o "$$t/a.s" $$f && \
	  awk -f tools/loads.awk "$$t/a.s" > "$$t/b.s" && grep -q xmm15 "$$t/b.s" && clang --target=x86_64-apple-macos -c -o /dev/null "$$t/b.s" || exit 1; done && rm -r "$$t"
check-rust:
	cargo test --release
	cargo test --release --no-default-features
check-rust-sanitize: # the crate and the C under the address sanitizer; undefined behaviour in the C traps
	for f in '' --no-default-features; do CC=clang CFLAGS='-O1 -fsanitize=address,undefined -fsanitize-trap=undefined' RUSTFLAGS=-Zsanitizer=address \
	  RUSTDOCFLAGS=-Zsanitizer=address RUSTC_BOOTSTRAP=1 cargo test $$f --target $$(rustc -vV | sed -n 's/host: //p') || exit 1; done
check-miri:
	mkdir -p $(OUT) && $(CC) -E -P include/fastpq.h | python3 rust/stubs.py > $(OUT)/stubs.rs
	STUBS=$(abspath $(OUT))/stubs.rs MIRIFLAGS='-Zmiri-symbolic-alignment-check -Zmiri-strict-provenance' cargo +nightly-2026-11-14 miri test --test miri
check-miri-faults: # check-miri fails after each change of rust/faults.txt, though the crate compiles
	t=$$(mktemp -d) && cp -r Makefile Cargo.* asm c include rust tools "$$t" && $(MAKE) -s -C "$$t" check-miri > /dev/null 2>&1 && while read -r f; do sed "$$f" rust/lib.rs > "$$t/rust/lib.rs" && \
	  (cd "$$t" && cargo check -q && ! $(MAKE) -s check-miri > /dev/null 2>&1) && echo "found $$f" || { echo "MISSED $$f"; s=1; }; done < rust/faults.txt && rm -r "$$t" && exit $$s
.PHONY: fuzz check-rust-sanitize check-miri check-miri-faults
.PHONY: check-rust check check-residue check-limits check-options check-lto check-loads check-selects run-tests check-sanitize check-portable gen check-gen check-plain check-formats
