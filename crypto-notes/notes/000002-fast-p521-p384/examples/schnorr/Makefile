# make check: the scheme against spec.py, and the tests on secrets, under each form of the hash that the host runs.
# make faults: each planted fault fails them. make taint: needs the patched Valgrind. RUN is an emulator, if any.
# The timings are run by bench/ablations/verification/run.sh.
SMALL = ../../code/small
OUT ?= build
CFLAGS ?= -O2
FLAGS = $(CFLAGS) -std=gnu99 -fno-jump-tables -Wall -Wextra -Wno-unused-function -I$(SMALL)/c
has = $(shell grep -s -m 1 -o -w $(1) /proc/cpuinfo)
X86 = $(filter x86_64%,$(shell $(CC) -dumpmachine))
HASHES = plain $(if $(X86),$(if $(call has,avx2),avx2) $(if $(call has,avx512vl),lines pairs))
plain =
avx2 = -DSHAKE256_TARGET='"avx2"'
lines = -DSHAKE256_TARGET='"avx512vl"' -DSHAKE256_WIDTH=256
pairs = -DSHAKE256_TARGET='"avx512vl"' -DSHAKE256_WIDTH=128
FROM ?= .
LIB = $(OUT)/small/libfastp.a

check: $(addprefix check-,$(HASHES))
	python3 spec.py | cmp - vectors.txt
check-%: $(OUT)/test-% $(OUT)/secrets-% $(OUT)/cases.txt
	$(RUN) $< vectors.txt $(OUT)/cases.txt
	$(if $(RUN),,$(OUT)/secrets-$* stack && $(OUT)/secrets-$* trace)
$(OUT)/test-%: test.c $(FROM)/*.h $(LIB)
	$(CC) $(FLAGS) $($*) -I$(FROM) -o $@ $< $(LIB)
$(OUT)/secrets-%: secrets.c $(FROM)/*.h $(LIB)
	$(CC) $(FLAGS) $($*) -I$(FROM) -o $@ $< $(LIB)
$(OUT)/cases.txt: cases.py spec.py vectors.txt
	mkdir -p $(OUT) && python3 cases.py > $@.new && mv $@.new $@
$(LIB): $(wildcard $(SMALL)/c/* $(SMALL)/asm/*)
	$(MAKE) -s -C $(SMALL) OUT=$(abspath $(OUT))/small
$(OUT)/unit-%.o: time.c *.h $(LIB)
	$(CC) $(FLAGS) $($*) -DUNIT=$* -c -o $@ $<
$(OUT)/schnorr: time.c $(HASHES:%=$(OUT)/unit-%.o) $(LIB)
	$(CC) $(FLAGS) -o $@ $^
taint: $(OUT)/secrets-plain
	for cpu in 0 $(if $(X86),2 34 65538,4 260 65924); do valgrind -q $< taint $$cpu || exit 1; done
faults: $(OUT)/cases.txt $(LIB)
	sh faults.sh $(OUT)
.SECONDARY:
.PHONY: check taint faults
