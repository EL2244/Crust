# make          the shared sampler and its controls (../../../../tools/ct), ../../code/small under test in eight links (build/0 .. 7: gcc.so or clang.so by CC, rustc.so, and inverse.so, its inversions alone), and build/layout
# make keyed    the same with ECDH timed from the first use of the key, in build/keyed; no-drain: without the 64 stores of zero (x86-64); no-rule: with addresses and counts of the x86-64 assembly loaded by mov; no-index: with its loads from a base alone left without an index
# make go       ../../go under test: build/ctgo, the sampler for run.py, with go, avx2, ifma, words, neon, sve2 or control for the adapter; go-links: eight links (LINKS='0 1 .. 63' gives more)
# make count    the counter of the prefetcher's work (x86-64); walks: the loads and words that set it off; aim: the pointer probe; both with links in build/probe (LINKS as above; EVEN=1 pads in steps of 32 bytes and keeps the order of the files)
# make marked   the test for prefetchers that follow stored words (macOS on AArch64); marked-go for ../../go; signatures: the signatures made from a table of inputs, for stale.py
# make step     ../../code/small for steptaint (build/step_gcc.so or step_clang.so by CC, step_rust.so)
# OS=Darwin TARGET=aarch64-apple-darwin GOOS=darwin GOARCH=arm64 with a cross compiler as CC builds for macOS elsewhere
CT ?= ../../../../tools/ct
SMALL ?= ../../code/small
GO ?= ../../go
OUT ?= build
RUSTC ?= rustc
RUSTFLAGS ?= -O
ifeq ($(origin CC),default)
CC = gcc
endif
OS ?= $(shell uname)
ASM ?= $(if $(filter Darwin,$(OS)),aarch64,$(shell uname -m))
WARN = -Wall -Wextra
NAME = $(notdir $(CC))
SMALL_C = $(wildcard $(SMALL)/c/*.c $(SMALL)/asm/*_$(ASM).S)
SMALL_FLAGS = -std=c99 -fno-jump-tables -D_DEFAULT_SOURCE -I. -I$(SMALL)/c

all: $(OUT)/sample $(OUT)/0/controls.so $(OUT)/0/$(NAME).so $(OUT)/0/rustc.so $(OUT)/0/inverse.so $(OUT)/layout
count: probe-links $(OUT)/count
aim: probe-links $(OUT)/aim
marked: $(OUT)/marked $(OUT)/marked-rust

$(OUT)/sample $(OUT)/0/controls.so: | $(OUT)
	$(MAKE) -C $(CT) CC=$(CC) OUT=$(abspath $(OUT)) $(abspath $@)
$(OUT)/0/$(NAME).so: adapter.c backend.h $(wildcard $(SMALL)/c/* $(SMALL)/asm/*)
	CC=$(CC) bash $(CT)/link.sh $(OUT) $(NAME) $(SMALL_FLAGS) $(KEYED) -DNAME='"$(NAME)"' $< $(SMALL_C)
$(OUT)/0/rustc.so: adapter.c backend.h $(OUT)/small_shim.a
	CC=$(CC) bash $(CT)/link.sh $(OUT) rustc $(SMALL_FLAGS) $(KEYED) -DNAME='"rustc"' $< $(OUT)/small_shim.a -ldl -lpthread
$(OUT)/small_shim.a: small_shim.rs $(wildcard $(SMALL)/rust/src/* $(SMALL)/asm/*) | $(OUT)
	CARGO_PROFILE_RELEASE_DEBUG=true cargo build -q --release --lib --manifest-path $(SMALL)/Cargo.toml --target-dir $(OUT)/small-crate $(if $(TARGET),--target $(TARGET))
	$(RUSTC) --edition 2021 $(RUSTFLAGS) -g --crate-type staticlib $(if $(TARGET),--target $(TARGET)) --extern fastp=$(OUT)/small-crate/$(TARGET)/release/libfastp.rlib -o $@ $<
$(OUT)/0/inverse.so: inverse.c backend.h $(wildcard $(SMALL)/c/* $(SMALL)/asm/*)
	CC=$(CC) bash $(CT)/link.sh $(OUT) inverse $(SMALL_FLAGS) $< $(filter-out %/curve.c,$(SMALL_C))
$(OUT)/layout: layout.c backend.h $(SMALL_C) | $(OUT)
	$(CC) -O1 $(SMALL_FLAGS) -o $@ $< $(filter-out %/curve.c,$(SMALL_C))

COPY = mkdir -p $(OUT)/$@ && rm -rf $(OUT)/$@/small && cp -r $(SMALL) $(OUT)/$@/small
AGAIN = $(MAKE) OUT=$(OUT)/$@ SMALL=$(OUT)/$@/small
keyed:
	$(COPY)
	perl -pi -e 's/^(  )(return run\(c, routine\(c, TIMES\) \? ECDH_BY)/$$1extern void ct_mark(void);\n$$1ct_mark();\n$$1$$2/ and $$n++; END { $$n == 1 or die }' $(OUT)/$@/small/c/curve.c
	perl -pi -e 's/^( +)(let program = self\.c\.field\.either\(TIMES, ECDH_BY, ECDH\))/$$1extern "C" { fn ct_mark(); }\n$$1#[allow(unsafe_code)]\n$$1unsafe { ct_mark() };\n$$1$$2/ and $$n++; END { $$n == 1 or die }' $(OUT)/$@/small/rust/src/curve.rs
	$(AGAIN) KEYED=-DKEYED
no-drain:
	$(COPY)
	perl -pi -e 's/\.rept 64/.rept 0/ and $$n++; END { $$n == 2 or die $$n }' $(OUT)/$@/small/c/curve.c $(OUT)/$@/small/rust/src/x86_64.rs
	$(AGAIN)
no-index:
	$(COPY)
	perl -pi -e '$$n += s/^(\tmov\w* -?\d*)\(,(%r\w+),1\)/$$1($$2)/; END { $$n == 506 or die $$n }' $(OUT)/$@/small/asm/machine_x86_64.S
	$(AGAIN)
no-rule: # the 151 places of fetch in gen/x86.go and 25 reloads of the caller's registers in gen/lanes.go
	$(COPY)
	perl -0pi -e '$$n = s/\tvmovq (-?\d*\(%r(?:14|15|sp|bx)\)|952\(%rsi\)), %xmm0\n\tvmovq %xmm0, (%r\w+)\n/\tmovq $$1, $$2\n/g; $$n == 176 or die $$n' $(OUT)/$@/small/asm/machine_x86_64.S
	$(AGAIN)

probe-links: $(OUT)/0/controls.so $(OUT)/layout $(OUT)/small_shim.a
	mkdir -p $(OUT)/probe/$(NAME) && for f in adapter.c $(SMALL_C); do $(CC) -O2 -fPIC -fvisibility=hidden -fstack-clash-protection $(SMALL_FLAGS) -I$(CT) -DPROBE -DNAME='"$(NAME)"' -c -o $(OUT)/probe/$(NAME)/$$(basename $$f).o $$f || exit 1; done
	$(CC) -O2 -fPIC -fvisibility=hidden $(SMALL_FLAGS) -I$(CT) -DPROBE -DNAME='"rustc"' -c -o $(OUT)/probe/rustc.o adapter.c
	cd $(OUT)/probe && for i in $(LINKS); do mkdir -p $$i; printf '.section .text.pad,"axR",%%progbits\n.skip %d\n.section .note.GNU-stack,"",%%progbits\n' $$((16 * $(if $(EVEN),2,i) * i + 16)) > pad.s; \
	  $(CC) -shared -Wl,-z,now,--gc-sections -o $$i/$(NAME).so pad.s $$(python3 -c "import random, sys; a = sys.argv[1:]; $(if $(EVEN),,random.Random($$i).shuffle(a); )print(*a)" $(NAME)/*.o) && \
	  $(CC) -shared -Wl,-z,now,--gc-sections -o $$i/rustc.so pad.s rustc.o ../small_shim.a -ldl -lpthread || exit 1; done
$(OUT)/count: count.c | $(OUT)
	$(CC) -O2 $(WARN) -I$(CT) -o $@ $< -ldl -lm
$(OUT)/aim: aim.c | $(OUT)
	$(CC) -O2 $(WARN) -I$(CT) -o $@ $< -ldl
$(OUT)/stores: stores.c | $(OUT)
	$(CC) -O2 -mno-red-zone -rdynamic $(WARN) -I$(CT) -o $@ $< -ldl
$(OUT)/marked: marked.c $(wildcard $(SMALL)/c/* $(SMALL)/asm/*) | $(OUT)
	$(CC) -O2 -I$(SMALL)/c -o $@ $< $(SMALL)/c/*.c $(SMALL)/asm/*_aarch64.S
$(OUT)/marked-rust: marked.c small_shim.rs
	$(MAKE) OUT=$(OUT)/exact RUSTFLAGS='$(RUSTFLAGS) --cfg exact' $(OUT)/exact/small_shim.a
	$(CC) -O2 -I$(SMALL)/c -o $@ $< $(OUT)/exact/small_shim.a

STEP = -O2 -g $(SMALL_FLAGS) -Isteptaint -Wl,--gc-sections
step: $(OUT)/list $(OUT)/small_shim.a
	$(CC) $(STEP) -shared -fPIC -Wl,-z,now -DNAME='"$(NAME)"' -o $(OUT)/step_$(NAME).so steptaint/adapter_small.c $(SMALL_C)
	$(CC) $(STEP) -shared -fPIC -Wl,-z,now -DNAME='"rust"' -o $(OUT)/step_rust.so steptaint/adapter_small.c $(OUT)/small_shim.a
$(OUT)/list: steptaint/list.c steptaint/ops.h | $(OUT)
	$(CC) -O2 $(WARN) -o $@ $< -ldl
$(OUT)/taint: steptaint/taint.c steptaint/ops.h $(OUT)/list
	$(CC) -O2 -g $(WARN) -o $@ $< -ldl

LINKS = 0 1 2 3 4 5 6 7
go-links: go
	cd $(OUT)/go && for i in $(LINKS); do mkdir -p ../$$i; CGO_ENABLED=0 go build -tags ct -ldflags "-randlayout=$$i -funcalign=$$((16 << i % 3))" -o ../$$i/ctgo ./ctgo; done
key-first: # go-links with the scalar as the first word of a private key
	mkdir -p $(OUT)/$@ && rm -rf $(OUT)/$@/package && cp -r $(GO) $(OUT)/$@/package
	perl -0pi -e 's/(\tc \*curve \/\/ first[^\n]*\n)(.*?\tx, d +limbs\n)/$$2$$1/s or die' $(OUT)/$@/package/ecdsa.go
	$(MAKE) OUT=$(OUT)/$@ GO=$(OUT)/$@/package go-links
no-loops: # go-links without drainSlowly
	mkdir -p $(OUT)/$@ && rm -rf $(OUT)/$@/package && cp -r $(GO) $(OUT)/$@/package
	perl -0pi -e 's/\tslowly bool\n// or die; s/\tif g.slowly \{.*?\n\t\}\n//s or die' $(OUT)/$@/package/nonce.go
	perl -0pi -e 's/\tg.slowly = [^\n]*\n// or die' $(OUT)/$@/package/frame_amd64.go
	$(MAKE) OUT=$(OUT)/$@ GO=$(OUT)/$@/package go-links
walks: go
	cd $(OUT)/go && CGO_ENABLED=0 GOOS=linux GOARCH=amd64 go build -tags ct -o ../walks ./walks
signatures: go
	cd $(OUT)/go && CGO_ENABLED=0 go build -tags ct -o ../signatures ./signatures
marked-go: go
	cd $(OUT)/go && CGO_ENABLED=0 GOOS=darwin GOARCH=arm64 go build -tags ct -o ../marked-go ./marked
	cd $(OUT)/go && sed -i.kept 's/marks = mark \* ones/marks = 0/' comb.go && ! cmp -s comb.go comb.go.kept && CGO_ENABLED=0 GOOS=darwin GOARCH=arm64 go build -tags ct -o ../marked-go-unmarked ./marked && mv comb.go.kept comb.go
go: | $(OUT)
	rm -rf $(OUT)/go && cp -r $(GO) $(OUT)/go && cp -r go/* $(OUT)/go
	cd $(OUT)/go && CGO_ENABLED=0 go build -tags ct -o ../ctgo ./ctgo
$(OUT):
	mkdir -p $@
clean:
	rm -rf $(OUT)
.PHONY: all probe-links count aim marked marked-go keyed no-drain no-rule no-index step go go-links key-first no-loops walks signatures clean
