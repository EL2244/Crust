# make           the benchmark program and all baselines (fetches and builds them: some minutes)
# make bench     the benchmark program only
# make small     the adapters for the C implementation in ../code/small (make small-rust: the Rust; make small-go: ../go; make small-clang: the portable C by clang)
# make tables    summary.csv, headline.csv, RESULTS.md and the ratios from results/; compares the tables of the pages
BUILD ?= build
SMALL ?= ../code/small
CFLAGS = -O2 -Wall -Wextra
SO = -shared -fPIC -Wl,--version-script=baselines/export.map -Wl,-Bsymbolic -Wl,--gc-sections

C_LIBS = aws-lc boringssl openssl3 openssl3-nistp openssl4 openssl4-nistp
ALL = bench $(C_LIBS:=.so) rust.so rust-fiat.so go.so
all: $(ALL)
$(ALL): %: $(BUILD)/%
.PHONY: all $(ALL) small small-rust small-clang small-go small-list verified-garbage.so tables
hash = $(shell cat $(1) | sha256sum | cut -c1-12)
.SECONDARY:
.NOTPARALLEL:

$(BUILD)/bench: bench.c adapter.h arch.h
	@mkdir -p $(BUILD)
	$(CC) $(CFLAGS) -DSOURCE='"$(call hash,$^)"' -o $@ $< -ldl

# Everything that is written from results/: the machines of the note in their order, then any other.
MACHINES = ice-lake cascade-lake granite-rapids sapphire-rapids emerald-rapids zen-2 zen-3 zen-4 zen-5 neoverse-n1 neoverse-v1 neoverse-v2 neoverse-n3
FOLDERS = $(MACHINES:%=results/%) $(filter-out $(MACHINES:%=results/%) results/tuning,$(patsubst %/,%,$(wildcard results/*/)))
tables:
	python3 aggregate.py $(FOLDERS)
	python3 tables.py $(FOLDERS) > RESULTS.md
	python3 ratios.py > results/ratios.txt
	python3 ratios_more.py > results/ratios-more.txt
	python3 appendix_tables.py

$(BUILD)/%/libcrypto.a:
	sh baselines/build-c.sh $(BUILD) $*

OPTIONS_aws-lc = cmake Release
OPTIONS_boringssl = copy in grpcio 1.85.1; -O3 -fvisibility=hidden
OPTIONS_openssl3 = default configuration
OPTIONS_openssl4 = default configuration
OPTIONS_openssl3-nistp = enable-ec_nistp_64_gcc_128
OPTIONS_openssl4-nistp = enable-ec_nistp_64_gcc_128
$(C_LIBS:%=$(BUILD)/%.so): $(BUILD)/%.so: baselines/libcrypto.c adapter.h $(BUILD)/%/libcrypto.a
	$(CC) $(CFLAGS) $(SO) -DNAME='"$*"' -DOPTIONS='"$(OPTIONS_$*)"' -isystem $(BUILD)/$*/include -isystem $(BUILD)/$*/src \
	    -o $@ $< $(BUILD)/$*/libcrypto.a -lpthread $(if $(filter boringssl,$*),-static-libstdc++ -l:libstdc++.a)

# RustCrypto, ring and graviola; the second build selects RustCrypto's fiat-crypto field for P-384.
CARGO = cargo build --release --locked --manifest-path baselines/rust/Cargo.toml
$(BUILD)/rust.so: $(wildcard baselines/rust/*)
	$(CARGO) --target-dir $(BUILD)/rust && cp $(BUILD)/rust/release/libadapter.so $@
$(BUILD)/rust-fiat.so: $(wildcard baselines/rust/*)
	RUSTFLAGS='--cfg p384_backend="fiat"' $(CARGO) --target-dir $(BUILD)/rust-fiat && cp $(BUILD)/rust-fiat/release/libadapter.so $@

# Not in "all"; built with rustc 1.100.  Load it as verified-garbage.so:verified-garbage.
$(BUILD)/verified-garbage.so: $(wildcard baselines/verified-garbage/*)
	RUSTUP_TOOLCHAIN=1.100.0 cargo build --release --locked --manifest-path baselines/verified-garbage/Cargo.toml --target-dir $(BUILD)/vg && cp $(BUILD)/vg/release/libadapter.so $@
verified-garbage.so: $(BUILD)/verified-garbage.so

$(BUILD)/go.so: baselines/go/adapter.go baselines/go/table.c adapter.h
	cd baselines/go && go build -trimpath -buildmode=c-shared -o $(abspath $@) .

# One shared object for each curve and choice of machine (make small CC=clang for another compiler).  Nonces take the HMAC of AWS-LC.
# ADD=1024 (FASTP_SHORT, Granite Rapids) adds bits to the answer of fastp_cpu, for a host that reports another model.
MORE = $(if $(ADD),-DADD=$(ADD) -Wl$(comma)--wrap=fastp_cpu more_bits.c)
comma = ,
small_link = $(CC) $(CFLAGS) $(SO) $(MORE) -I$(SMALL)/c -isystem $(BUILD)/aws-lc/include -DBITS=$$c -DSOURCE='"$(call hash,$(SMALL)/c/* $(SMALL)/asm/* $(SMALL)/rust/src/*)"'
# NAME:OPTION for small.c.  Every small-no-* also clears FASTP_TUNED, since other bits would select the routines of another core; small-no-dit keeps it.
SMALL_BUILDS = small: 'small-narrow:-DNEEDS=FASTP_IFMA -DWITH=FASTP_NARROW' 'small-no-routines:-DKEEP=~FASTP_TUNED' \
    'small-no-fences:-DKEEP=~(FASTP_TUNED|FASTP_PACED|FASTP_SPACED|BITS/521*FASTP_MIXED)' \
    'small-no-wide:-DKEEP=~(FASTP_TUNED|FASTP_WIDE|BITS/521*FASTP_SHORT|384/BITS*FASTP_MIXED)' \
    'small-no-ifma:-DKEEP=~(FASTP_TUNED|FASTP_IFMA)' 'small-no-avx2:-DKEEP=~(FASTP_TUNED|FASTP_IFMA|FASTP_AVX2)' \
    'small-no-sve2:-DKEEP=~(FASTP_TUNED|FASTP_SVE2)' 'small-no-pairs:-DKEEP=~(FASTP_TUNED|FASTP_SVE2|FASTP_PAIRS*!(cpu&FASTP_MULX))' \
    'small-no-dit:-DKEEP=~(FASTP_DIT|FASTP_SB)' 'small-portable:-DKEEP=FASTP_DIT|FASTP_SB' \
    'small-mulx-routines:-DNEEDS=FASTP_MULX -DKEEP=FASTP_MULX|FASTP_TUNED' 'small-avx2:-DNEEDS=FASTP_MULX -DKEEP=FASTP_MULX -DWITH=FASTP_AVX2' \
    comb-start:-DMETHOD=FASTP_COMB_START comb-eight:-DMETHOD=FASTP_COMB_EIGHT comb-top:-DMETHOD=FASTP_COMB_TOP comb-sums:-DMETHOD=FASTP_COMB_SUMS comb-fours:-DMETHOD=FASTP_COMB_FOURS
small_lib = $(MAKE) -C $(SMALL) OUT=$(abspath $(BUILD))/$(1) $(addprefix $(abspath $(BUILD))/$(1)/,$(2))
small: $(BUILD)/aws-lc/libcrypto.a
	$(call small_lib,small,bench bench_public methods)
	$(if $(ADD),$(CC) -O2 -I$(SMALL)/c $(MORE) -o $(BUILD)/small/bench $(SMALL)/tests/bench.c $(BUILD)/small/libfastp.a)
	for c in 384 521; do for v in $(SMALL_BUILDS); do \
	    $(small_link) -DNAME="\"$${v%:*}\"" $${v#*:} -o $(BUILD)/$${v%:*}-p$$c.so small.c $(BUILD)/small/libfastp.a $< -lpthread || exit 1; \
	done; done
small-clang: $(BUILD)/aws-lc/libcrypto.a
	$(call small_lib,clang,libfastp.a) CC=clang
	for c in 384 521; do $(small_link) -DNAME='"small-portable-clang"' '-DKEEP=FASTP_DIT|FASTP_SB' -o $(BUILD)/small-portable-clang-p$$c.so small.c $(BUILD)/clang/libfastp.a $< -lpthread || exit 1; done
small-rust: $(BUILD)/aws-lc/libcrypto.a
	$(MAKE) -C ct $(abspath $(BUILD))/shim/small_shim.a OUT=$(abspath $(BUILD))/shim SMALL=$(abspath $(SMALL))
	for c in 384 521; do for v in small-rust: 'small-portable-rust:-DKEEP=FASTP_DIT|FASTP_SB'; do \
	    $(small_link) -DNAME="\"$${v%:*}\"" $${v#*:} -o $(BUILD)/$${v%:*}-p$$c.so small.c $(BUILD)/shim/small_shim.a $< -lpthread -ldl || exit 1; \
	done; done
# MODEL=0xa06d1 (Granite Rapids) replaces the answer of cpuModel, for a host that reports another model.
small-go:
	@mkdir -p $(BUILD)
	sed '$(if $(MODEL),s/ifmaFormats(cpuModel())/ifmaFormats(0, $(MODEL))/)' ../go/ifma_amd64.go > $(BUILD)/model.go
	echo '{"Replace": {"$(abspath ../go/ifma_amd64.go)": "$(abspath $(BUILD))/model.go"}}' > $(BUILD)/model.json
	cd small-go && CGO_CFLAGS="-O2 -I$(CURDIR)" go build -overlay $(abspath $(BUILD))/model.json -trimpath -buildmode=c-shared -o $(abspath $(BUILD))/small-go.so .
small-list:
	@echo $(BUILD)/small-p[0-9]*.so $(BUILD)/small-narrow-p*.so $(BUILD)/small-no-routines-p*.so $(BUILD)/small-no-ifma-p*.so $(BUILD)/small-avx2-p*.so $(BUILD)/small-portable-p*.so
