# Loop time against loop size

For the figure `11-decode` in [chapter 11](../../../../writeup/11-machine.md) of [this note](../../../../README.md) on fast P-384 and P-521, `gen.py` generates loops that repeat three independent vector instructions until the loop reaches a specified code size, at widths of 128, 256 and 512 bits. `decode.c` times them in random order, placing a [probe](../../../../writeup/12-search-measure.md#probes), a short timed test of the core's state, before and after each sample to find out whether the SMT sibling thread was active. It needs x86-64 Linux with AVX-512. `summary.py` reduces the runs to rows of `../../data/11-decode.csv`, the summary the figure is plotted from.

    python3 gen.py && gcc -O1 -I. -o decode decode.c decode.S
    taskset -c 2 ./decode 50 > run-1.txt          # seconds; more runs give more samples
    python3 summary.py "Ice Lake" run-*.txt       # rows of ../../data/11-decode.csv

Samples with the sibling active are recorded under whatever other load the host is carrying at that moment.
