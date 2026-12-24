# make OUT=folder [GEN=printed code] [IMG=binary]    links the binary for this processor: the calling program moulin of ../caller, its coordinator, and lib.so, coord.so for ../tests
ifndef OUT
$(error give OUT, a folder of your own)
endif
GEN ?= ../gen
ARCH ?= $(if $(filter aarch64,$(shell uname -m)),a64,x64)
IMG ?= gen/$(ARCH)
CHECKS ?= gen-caller/$(ARCH)
S = ../caller
W = -std=gnu99 -O2 -w -D_FORTIFY_SOURCE=2 -fstack-protector-strong -Wl,-z,relro,-z,now,--gc-sections
all: $(OUT)/moulin $(OUT)/coord $(OUT)/coord.so $(OUT)/lib.so
$(OUT)/image.o: $(IMG)/image.s
	mkdir -p $(OUT) && as $< -o $@
# the names of the printed header stand for those of the binary
$(OUT)/names/prog.h: $(IMG)/image.spec
	mkdir -p $(OUT)/names && { echo '#include <moulin.h>'; echo '#define prog_work moulin_work'; echo '#define prog_io moulin_io'; awk '$$1 == "entry" {print "#define prog_" $$2 " moulin_" $$2}' $<; } > $@
# of the printed code only the sizes of stores are linked
$(OUT)/glue.o: $(S)/glue.c $(GEN)/c/prog.c
	mkdir -p $(OUT) && gcc -std=c99 -O2 -w -ffreestanding -ffunction-sections -fdata-sections -fPIC -I$(GEN)/c -c $< -o $@
# the tests of the calling program run on a binary of their own
$(OUT)/tests.o: $(CHECKS)/image.s
	mkdir -p $(OUT) && as $< -o $@
$(OUT)/checks/prog.c: $(CHECKS)/image.spec
	mkdir -p $(@D) && { echo '#include <checks.h>'; echo '#define prog_work checks_work'; echo '#define prog_io checks_io'; awk '$$1 == "entry" {print "#define prog_" $$2 " checks_" $$2}' $<; } > $@
$(OUT)/checks.o: $(S)/checks.c $(OUT)/checks/prog.c $(CHECKS)/checks.h $(CHECKS)/image.s
	gcc -std=gnu99 -O2 -w -fPIC -idirafter $(OUT)/checks -idirafter $(CHECKS) -DIMAGE=checks_image -DPROG_PRINT=`wc -c < $(CHECKS)/image.bin` -c $< -o $@
$(OUT)/moulin: $(S)/moulin.c $(S)/system.c $(S)/system.h $(S)/sheet.h $(IMG)/moulin.h $(OUT)/names/prog.h $(OUT)/glue.o $(OUT)/image.o $(OUT)/checks.o $(OUT)/tests.o $(SPY)
	gcc $(W) $(if $(WRAP),,-DTARGETS) -I$(OUT)/names -I$(IMG) $(S)/moulin.c $(S)/system.c $(OUT)/glue.o $(OUT)/image.o $(OUT)/checks.o $(OUT)/tests.o $(SPY) $(WRAP) -o $@
# the coordinator keeps printed code for public arithmetic; Assemble is that of the binary
$(OUT)/coord.o: $(wildcard $(S)/coord*) coord/prog.c $(GEN)/c/prog.c $(IMG)/moulin.h
	mkdir -p $(OUT) && gcc -std=gnu99 -O2 -w -fopenmp -fPIC -ffunction-sections -fdata-sections -Icoord -I$(GEN)/c -I$(IMG) -c $(S)/coord.c -o $@
$(OUT)/coord: $(S)/coord_tool.c $(S)/system.c $(OUT)/coord.o $(OUT)/image.o
	gcc $(W) $^ -fopenmp -o $@
$(OUT)/coord.so: $(OUT)/coord.o $(OUT)/image.o coord/names.map
	gcc -shared -fopenmp -Wl,--gc-sections,--version-script=coord/names.map $(OUT)/coord.o $(OUT)/image.o -o $@
$(OUT)/lib.so: $(OUT)/image.o $(GEN)/c/prog.c mklib.sh
	bash mklib.sh $(IMG) $(GEN) $(OUT)
.PHONY: all
.DELETE_ON_ERROR:
