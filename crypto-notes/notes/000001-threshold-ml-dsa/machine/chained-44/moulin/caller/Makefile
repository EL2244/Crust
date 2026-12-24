# make [GEN=, CHECKS=folders of the printed code of parties and of the tests of the calling program] [OUT=folder]    builds the calling programs moulin (party) and coord
GEN ?= ../gen
CHECKS ?= ../gen-caller
OUT ?= /tmp/moulin44-build
CC = gcc
OPT ?= -O2
W = -std=gnu99 -Wall -Wextra -Wno-misleading-indentation -Wno-format-truncation -D_FORTIFY_SOURCE=2 -fstack-protector-strong -I$(GEN)/c -Wl,-z,relro,-z,now
all: $(OUT)/moulin $(OUT)/coord
$(OUT)/moulin: moulin.c glue.c checks.c sheet.h system.c system.h $(GEN)/c/prog.c $(CHECKS)/prog.c
	mkdir -p $(OUT) && $(CC) -std=c99 $(OPT) -ffreestanding -fstack-clash-protection -fPIC -I$(GEN)/c -c glue.c -o $(OUT)/glue.o
	$(CC) -std=c99 $(OPT) -ffreestanding -fstack-clash-protection -fPIC -I$(CHECKS) -DPROG_PRINT=0x`cat $(CHECKS)/prog.[ch] | sha256sum | cut -c1-16`ULL -c checks.c -o $(OUT)/checks.o
	$(CC) $(W) -O2 moulin.c system.c $(OUT)/glue.o $(OUT)/checks.o -o $@
$(OUT)/coord: coord_tool.c coord.c coord*.h system.c gauss_tail.h $(GEN)/c/prog.c
	mkdir -p $(OUT) && $(CC) -std=gnu99 $(OPT) -fopenmp -w -I$(GEN)/c -c coord.c -o $(OUT)/coord.o && $(CC) $(W) -Wno-sign-compare -O2 coord_tool.c system.c $(OUT)/coord.o -fopenmp -o $@
.PHONY: all
