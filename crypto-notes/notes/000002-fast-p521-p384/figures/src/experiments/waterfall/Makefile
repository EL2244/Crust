# make AWS=dir SMALL=dir BENCH=dir; AWS as built by bench/baselines/build-c.sh
AWS ?= ../../../../bench/build/aws-lc
SMALL ?= ../../../../code/small
BENCH ?= ../../../../bench
S2N = $(AWS)/src/third_party/s2n-bignum/s2n-bignum-imported
LABELS = Lfull384mul Lfull384sqr Lmul521x LSQR521x Lfastp384_times_adx_window Lfastp384_times_adx_end Lfastp521_times_adx_window Lfastp521_times_adx_result
$(if $(filter x86_64%,$(shell $(CC) -dumpmachine)),,$(error the waterfall is measured on x86-64))
waterfall: waterfall.c ours.c ours.h fields.S steps.h timer.h
	$(MAKE) -C $(SMALL) OUT=$(CURDIR)/build $(CURDIR)/build/libfastp.a
	objcopy $(LABELS:%=--globalize-symbol=%) build/o/machine_x86_64.o
	$(CC) -O2 -fno-jump-tables -I$(SMALL)/c -c -o build/o/curve.o ours.c
	$(CC) -O2 -mavx -I$(BENCH) -I$(SMALL)/c -I$(AWS)/include -I$(AWS)/src -I$(S2N)/include -o $@ waterfall.c fields.S \
	    $(S2N)/x86_att/p384/p384_montjadd.S $(S2N)/x86_att/p521/p521_jadd.S \
	    $(S2N)/x86_att/p384/p384_montjmixadd.S $(S2N)/x86_att/p521/p521_jmixadd.S build/o/*.o $(AWS)/libcrypto.a -lpthread
clean:
	rm -rf build waterfall
