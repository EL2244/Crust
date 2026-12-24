# make AWSLC=DIR (with include/, src/ and libcrypto.a), then sh run.sh
SMALL ?= ../../code/small
OUT ?= build
AWSLC ?= ../build/aws-lc
ARCH ?= $(subst arm64,aarch64,$(shell uname -m))
SO = -O2 -fPIC -shared -D_DEFAULT_SOURCE
all: $(OUT)/speed $(OUT)/small.so $(OUT)/aws-lc.so
$(OUT)/speed: speed.c ../arch.h
	mkdir -p $(OUT) && $(CC) -O2 -o $@ $< -ldl
$(OUT)/small.so: small.c $(wildcard $(SMALL)/c/* $(SMALL)/asm/*)
	mkdir -p $(OUT) && $(CC) $(SO) -fno-jump-tables -I$(SMALL)/c -I../../examples/schnorr -o $@ $< $(SMALL)/c/*.c $(SMALL)/asm/*_$(ARCH).S
$(OUT)/aws-lc.so: ../baselines/libcrypto.c
	mkdir -p $(OUT) && $(CC) $(SO) -I.. -DNAME='"aws-lc"' -DOPTIONS='""' -isystem $(AWSLC)/include -isystem $(AWSLC)/src -o $@ $< $(AWSLC)/libcrypto.a -lpthread
