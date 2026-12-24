# Timing a build with and without a change

[run.py](run.py) copies the source tree, builds one program in two forms, unchanged and with a small change, and alternates between timing the two builds. The function order chosen by the linker affects timing even when nothing else differs, and to allow for this each form is linked in nine orders.

## Running

The script needs Linux on x86-64, along with the linker shipped with the pinned compiler. Start it from the `code` folder on a machine that is otherwise idle:

    python3 prototypes/timed-changes/run.py clearing  # what clearing costs in mldsa
    python3 prototypes/timed-changes/run.py inline    # what the engine loses if a load in the library for AES is a call
    python3 prototypes/timed-changes/run.py builds    # how far the simulator's cost of a check moves among builds

## Tasks

| Task | Program | Change |
|-|-|-|
| clearing | [times.rs](../../common/mldsa/examples/times.rs) of [mldsa](../../common/mldsa) | the six calls in ring.rs that clear scratch arrays are removed; the permutation runs without a stack frame of its own and without overwriting |
| inline | the benchmark of [seed-engine](../../seed-engine) at 7 of 13 and 9 of 17, on a processor with VAES on 512 bits | the two calls of the trait Calls in [ext.rs](../../seed-engine/src/ext.rs) are inlined, and the compiler then makes the library's load a call |
| builds | [check_cost.rs](../../../commonware/sim/examples/check_cost.rs) of [chain-sim](../../../commonware/sim) | chain-scheme, which holds the generic code of one library, is compiled in 1, 4 or 64 units |

## Checks and resolution

In clearing and inline, all builds must give identical signatures or bytes, and the function names have to show that the load became a call. The unchanged form gets nine additional link orders, and an effect at or below the ratio that these builds show is taken as unresolved. The reports of clearing and inline are in [runs.txt](runs.txt).
