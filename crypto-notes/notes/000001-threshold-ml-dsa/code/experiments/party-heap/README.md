# party-heap

The crate measures the heap memory held by a party during a session of unaided Moulin ([plain batches](../../moulin/unaided), [blocks](../../moulin/block)), [majority Moulin](../../moulin/majority), [Gyre](../../gyre) and [robust Frazil](../../frazil-robust). It also times the expensive requests named in [the limits of robust Frazil](../../frazil-robust/README.md#cost-of-disputes).

## Running

Run from `code` and turn on one feature at a time, as cargo unifies the features within a build:

    cargo test -p party-heap
    cargo run --release -p party-heap --features gyre --example gyre -- 17 25

The examples are block, frazil_robust, gyre, majority and unaided, each under the feature of its name (frazil-robust for the second). Each explains its arguments at the top of its source. Reports are kept in [runs](runs), each filed under the command that produced it. All parties run in one process, which brings the largest runs to about 20 GB.

## Method

Each example pulls in the benchmark driver of its crate by path and swaps [harness](../../common/harness) out for this crate. The meter wraps each call, whether a party or the coordinator makes it. The allocator books each allocation against the owner of the call that made it, no matter which thread frees it. Until the call returns, a party holds the message it reads along with its reply. The replies are passed on to the coordinator once the call has returned. A report states the peak, what was held before counting began, the most held between calls, and what remained at the end, each figure as its maximum over the parties.

## Testing

A test attributes allocations of known size. There is also a control with the plain meter, which attributes nothing to any party. For blocks, the peak and the between-call maximum match those of [the crate's own test](../../moulin/block/runs/memory.txt).

## Limitations

The count is of bytes requested from the allocator. It does not include stacks, code or memory that the allocator sets aside for itself. Although each party needs a copy of Moulin's public tables, they are counted one time and reported separately. The count misses shares and keys when a driver deals them outside the meter. The drivers hand over all messages of a round together, leaving the coordinator holding them all at the same time. The fixed seeds make heap counts reproducible. A reported time is the processor time of one call or one dispute and includes the cost of attributing allocations. The timed forged cases and requests are costly instances of their kind, not necessarily the costliest.
