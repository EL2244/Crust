# aggregate-buffers

This crate supplies the large buffers that the provers of [Moraine](../../../ideas/aggregate/moraine-two-layer.md) work in. The contents of a `Buf` are plain data, aligned to 4,096 bytes. A pooled buffer draws its memory from one process-wide arena and gives it back to that arena on drop, so consecutive steps of a proof reuse the same pages.

## Requirements

The crate requires Linux, where it is tested, or another Unix system with `mmap`, `mprotect` and `madvise`. The arena reserves 260 GiB of address space. If the reservation fails, each buffer gets a mapping of its own.

## Building and testing

```
cargo test -p aggregate-buffers
```

## Layout

| Component | File |
|-|-|
| `Buf` and the trait `Pod` | `src/buf.rs` |
| the arena | `src/arena.rs` |

## Limitations

- Pooled buffers must hold nothing but public data, since a buffer goes back to the arena unwiped and the next pooled buffer begins with whatever it left there.
- Memory mapped by the arena stays with the process.
- Unsafe code appears in `arena.rs` and `buf.rs`, for system calls on mappings and for raw views of those mappings.
- The crate is covered by no theorem and used by no verifier.
