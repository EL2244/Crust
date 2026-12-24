# make OUT=folder [GEN=, CHECKS=, CORE=, BATCHCOORD=folders of the printed code of parties, the tests of the calling program, the coordinator and its code for batches]    builds the calling programs moulin (party) and coord
MAKEFLAGS += -r
unexport CPATH C_INCLUDE_PATH
GEN ?= ../gen
CHECKS ?= ../gen-caller
CORE ?= ../gen-phase
BATCHCOORD ?= ../gen-batch
ifndef OUT
$(error give OUT, a folder of your own)
endif
CC = gcc
OPT ?= -O2
W = -std=gnu99 -Wall -Wextra -Wno-misleading-indentation -Wno-format-truncation -D_FORTIFY_SOURCE=2 -fstack-protector-strong -idirafter $(GEN)/c -Wl,-z,relro,-z,now
print = -DPROG_PRINT=0x`cat $1 | sha256sum | cut -c1-16`ULL
all: $(OUT)/moulin $(OUT)/coord
$(OUT)/moulin: moulin.c glue.c checks.c sheet.h system.c system.h $(GEN)/c/prog.c $(CHECKS)/prog.c
	mkdir -p $(OUT) && $(CC) -std=c99 $(OPT) $(DEFS) -ffreestanding -fstack-clash-protection -fPIC -idirafter $(GEN)/c $(call print,$(GEN)/c/prog.[ch]) -c glue.c -o $(OUT)/glue.o
	$(CC) -std=c99 $(OPT) -ffreestanding -fstack-clash-protection -fPIC -idirafter $(CHECKS) $(call print,$(CHECKS)/prog.[ch]) -c checks.c -o $(OUT)/checks.o
	$(CC) $(W) -O2 moulin.c system.c $(OUT)/glue.o $(OUT)/checks.o -o $@
$(OUT)/coord: coord_tool.c coord.c coord*.h judge.h hash.h system.c system.h gauss_tail.h core.c core.h batchcoord.c batchcoord.h $(GEN)/c/prog.c $(CORE)/prog.c $(BATCHCOORD)/prog.c
	mkdir -p $(OUT) && $(CC) -std=gnu99 $(OPT) -w -fstack-clash-protection -idirafter $(CORE) $(call print,$(CORE)/prog.[ch]) -c core.c -o $(OUT)/core.o && $(CC) -std=gnu99 $(OPT) -w -fstack-clash-protection -idirafter $(BATCHCOORD) $(call print,$(BATCHCOORD)/prog.[ch]) -c batchcoord.c -o $(OUT)/batchcoord.o
	$(CC) -std=gnu99 $(OPT) -fopenmp -w -fstack-clash-protection -idirafter $(GEN)/c $(call print,$(GEN)/c/prog.[ch]) -c coord.c -o $(OUT)/coord.o && $(CC) $(W) -Wno-sign-compare -O2 coord_tool.c system.c $(OUT)/coord.o $(OUT)/core.o $(OUT)/batchcoord.o -fopenmp -o $@
.PHONY: all
