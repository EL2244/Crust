# Cost of single measures, and static counts

The programs here time the [C implementation](../../code/small/C.md) of [this note](../../README.md) on P-384 and P-521 in several *forms*. A form is a copy of the code from which one measure has been removed at build time, such as the prefetches, the fences around changes of MXCSR or a [rule on loads](../../code/small/MACHINE.md#rules-on-loads-and-prefetchers). Forms are used only for timing. They keep the [orders of instructions](../../code/small/gen/README.md#orders) of the built code, but removing a measure shifts the addresses of the code that follows it. Further programs count instructions, and time test kernels for AArch64. The results are in [../results/tuning](../results/tuning/README.md).

Each form is timed in several [backends](../../code/small/MACHINE.md#backends). `detected` is the choice that detection makes, together with the [routines](../../code/small/MACHINE.md#routines) for the core, and `programs` is the same choice without routines. `ifma128`, `avx2`, `mulx` and `portable` run without routines, and `mulx_routines` runs the Cascade Lake routines.

The commands pass options to [the benchmark program](../README.md). Its [window probe](../README.md#shared-cores) is a short loop that detects whether another hardware thread shares a core. `-w` supplies the probe's value on an unshared core (the commands below use the value for Ice Lake), and on cores with one thread `-A` replaces `-w`. `-c none` reads cycles from the [clock probe](../README.md#core-cycles-without-counters) rather than from counters. The head of run.sh explains `SETS`, `WINDOW` and `COLD`.

    make -C .. bench aws-lc.so
    sh build.sh                                                     # all forms, a few minutes
    FLAGS="-c none -w 1120" sh run.sh my-machine detected programs ifma128 avx2 mulx      # a few minutes a backend; on AArch64, SETS=ahead; on Ice Lake, COLD="-L 128"
    SETS="portable wait" WINDOW=1120 FLAGS="-c none -w 1120" sh run.sh my-machine      # Ice Lake
    python3 collect.py ../results/tuning my-machine                 # adds or replaces this machine's rows
    python3 kernels.py > ../results/tuning/kernels.csv     # seconds, any machine
    python3 designs.py > ../results/tuning/designs.csv              # numpy, scipy, a C compiler; fifteen processor-minutes, any machine
    python3 ports.py 2 > ../results/tuning/ports.csv                # Ice Lake, a processor number; six minutes

| file | what it does |
|---|---|
| build.sh, run.sh, collect.py | build the forms in the list at the top of build.sh and time them, interleaved in one process, in [the benchmark program](../README.md); batches of processes with speculative store bypass disabled (SSBD) alternate with batches without that setting. run.sh fails if a form does not give the same results as AWS-LC |
| ssbd.c | starts a process with speculative store bypass disabled |
| wait.c, key.c | time single calls of key generation immediately after a pause and 256-bit stores |
| ports.py | counts how the multiplications on mulx use ports and issue slots, and times a test kernel for P-521 in general registers |
| kernels.py | counts instructions, vector operations, multiplications, loads and stores in the shared assembly, for each stretch between labels and for each loop |
| designs.py | counts the operations of [test kernels](../ablations/vector/README.md) for the field representations of chapter 10, each tested against its formula |
| [arm/](arm/README.md) | test kernels for AArch64: products and doublings by number of word products, reduction, limbs and share of NEON |
