# make OUT=folder [GEN=printed code] [IMG=binary]    links the binaries for the processor at hand: the calling program moulin of ../caller, its coordinator, and lib.so, coord.so for ../tests
MAKEFLAGS += -r
unexport CPATH C_INCLUDE_PATH
ifndef OUT
$(error give OUT, a folder of your own)
endif
ARCH ?= $(if $(filter aarch64,$(shell uname -m)),a64,x64)
GEN ?= ../gen
PHASE ?= gen-phase/$(ARCH)
BATCH ?= gen-batch/$(ARCH)
IMG ?= gen/$(ARCH)
CHECKS ?= gen-caller/$(ARCH)
S = ../caller
W = -std=gnu99 -O2 -w -D_FORTIFY_SOURCE=2 -fstack-protector-strong -Wl,-z,relro,-z,now,--gc-sections
all: $(OUT)/moulin $(OUT)/coord $(OUT)/coord.so $(OUT)/lib.so
print = -DPROG_PRINT=0x`cat $1 | sha256sum | cut -c1-16`ULL
$(OUT)/image.o: $(IMG)/image.s
	mkdir -p $(OUT) && as $< -o $@
# the names of the printed header stand for those of the binary
$(OUT)/names/prog.h: $(IMG)/image.spec
	mkdir -p $(OUT)/names && { echo '#include <moulin.h>'; echo '#define prog_work moulin_work'; echo '#define prog_io moulin_io'; awk '$$1 == "entry" {print "#define prog_" $$2 " moulin_" $$2}' $<; } > $@
# of the printed code only the sizes of stores are linked
$(OUT)/glue.o: $(S)/glue.c $(GEN)/c/prog.c
	mkdir -p $(OUT) && gcc -std=c99 -O2 -w $(DEFS) -ffreestanding -ffunction-sections -fdata-sections -fPIC -idirafter $(GEN)/c $(call print,$(GEN)/c/prog.[ch]) -c $< -o $@
# the tests of the calling program run on a binary of their own
$(OUT)/tests.o: $(CHECKS)/image.s
	mkdir -p $(OUT) && as $< -o $@
$(OUT)/checks/prog.c: $(CHECKS)/image.spec
	mkdir -p $(@D) && { echo '#include <checks.h>'; echo '#define prog_work checks_work'; echo '#define prog_io checks_io'; awk '$$1 == "entry" {print "#define prog_" $$2 " checks_" $$2}' $<; } > $@
$(OUT)/checks.o: $(S)/checks.c $(OUT)/checks/prog.c $(CHECKS)/checks.h $(CHECKS)/image.s
	gcc -std=gnu99 -O2 -w -fPIC -idirafter $(OUT)/checks -idirafter $(CHECKS) -DIMAGE=checks_image -DPROG_PRINT=`wc -c < $(CHECKS)/image.bin` -c $< -o $@
$(OUT)/moulin: $(S)/moulin.c $(S)/system.c $(S)/system.h $(S)/sheet.h $(IMG)/moulin.h $(OUT)/names/prog.h $(OUT)/glue.o $(OUT)/image.o $(OUT)/checks.o $(OUT)/tests.o $(SPY)
	gcc $(W) $(if $(WRAP),,-DTARGETS) -idirafter $(OUT)/names -idirafter $(IMG) $(S)/moulin.c $(S)/system.c $(OUT)/glue.o $(OUT)/image.o $(OUT)/checks.o $(OUT)/tests.o $(SPY) $(WRAP) -o $@
# the phases and disputes of the coordinator and its code for batches run on binaries of their own; the rest is compiled
shim = mkdir -p $(@D) && { echo '\#include <$1.h>'; for n in work io; do echo "\#define prog_$$n $1_$$n"; done; echo '\#define PROG_STACK_BYTES $2_STACK_BYTES'; awk '$$1 == "entry" {print "\#define prog_" $$2 " $1_" $$2}' $<; } > $@
$(OUT)/phase.o: $(PHASE)/image.s
	mkdir -p $(OUT) && as $< -o $@
$(OUT)/batch.o: $(BATCH)/image.s
	mkdir -p $(OUT) && as $< -o $@
$(OUT)/phase/prog.c: $(PHASE)/image.spec
	$(call shim,phase,PHASE)
$(OUT)/batch/prog.c: $(BATCH)/image.spec
	$(call shim,batch,BATCH)
$(OUT)/core.o: $(S)/core.c $(S)/core.h $(OUT)/phase/prog.c $(PHASE)/phase.h $(PHASE)/image.s
	gcc -std=gnu99 -O2 -w -fPIC -idirafter $(OUT)/phase -idirafter $(PHASE) -DIMAGE=phase_image -DPROG_PRINT=`wc -c < $(PHASE)/image.bin` -c $< -o $@
$(OUT)/batchcoord.o: $(S)/batchcoord.c $(S)/batchcoord.h $(OUT)/batch/prog.c $(BATCH)/batch.h $(BATCH)/image.s
	gcc -std=gnu99 -O2 -w -fPIC -idirafter $(OUT)/batch -idirafter $(BATCH) -DIMAGE=batch_image -DPROG_PRINT=`wc -c < $(BATCH)/image.bin` -c $< -o $@
R = $(OUT)/coord.o $(OUT)/core.o $(OUT)/phase.o $(OUT)/batchcoord.o $(OUT)/batch.o
$(OUT)/coord.o: $(wildcard $(S)/coord*) $(S)/judge.h $(S)/hash.h $(S)/core.h $(S)/batchcoord.h $(GEN)/c/prog.c
	mkdir -p $(OUT) && gcc -std=gnu99 -O2 -w -fopenmp -fstack-clash-protection -fPIC -ffunction-sections -fdata-sections -idirafter $(GEN)/c $(call print,$(GEN)/c/prog.[ch]) -c $(S)/coord.c -o $@
$(OUT)/coord: $(S)/coord_tool.c $(S)/system.c $(R)
	gcc $(W) $^ -fopenmp -o $@
$(OUT)/coord.so: $(R) coord/names.map
	gcc -shared -fopenmp -Wl,--gc-sections,--version-script=coord/names.map $(R) -o $@
$(OUT)/lib.so: $(OUT)/image.o $(GEN)/c/prog.c mklib.sh
	bash mklib.sh $(IMG) $(GEN) $(OUT)
.PHONY: all
.DELETE_ON_ERROR:
