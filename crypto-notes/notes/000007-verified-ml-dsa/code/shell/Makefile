# make: libmldsa.a, the three sets on the binaries for this machine. make CODE=c: the same on the generated C, with the flags under which its timing is tested.
# Each set is linked with its shell into one object in which only the names mldsaN_* stay global.
CODE = $(if $(filter aarch64,$(shell uname -m)),a64,x64)
OUT = build/$(CODE)
HARDEN = -O2 -fstack-clash-protection -fPIC
$(OUT)/libmldsa.a: $(OUT)/44.o $(OUT)/65.o $(OUT)/87.o
	rm -f $@; ar rcs $@ $^
$(OUT)/%.o: shell.c ml_dsa.h Makefile ../%/$(CODE)/mldsa.h ../%/$(CODE)/$(if $(filter c,$(CODE)),mldsa.c,image.s)
	mkdir -p $(OUT)
	$(if $(filter c,$(CODE)),$(CC) $(HARDEN) -ffreestanding -c ../$*/c/mldsa.c,$(CC) -c ../$*/$(CODE)/image.s) -o $(OUT)/code$*.o
	$(CC) $(HARDEN) -Wall -Wextra -DSET=$* -I../$*/$(CODE) -c shell.c -o $(OUT)/shell$*.o
	ld -r $(OUT)/code$*.o $(OUT)/shell$*.o -o $(OUT)/both$*.o
	objcopy -w --keep-global-symbol='mldsa$*_*' $(OUT)/both$*.o $@
