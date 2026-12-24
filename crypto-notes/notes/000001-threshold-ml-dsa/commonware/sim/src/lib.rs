//! A simulated network of validators, for tests and benchmarks.
//!
//! Each validator runs Commonware's published network stack, block broadcast, marshal and Simplex. The
//! sockets, the store and, on the simulated clocks, the cores are models. The table clock skips some work.
pub mod block;
pub mod charged;
pub mod context;
pub mod cpu;
pub mod fabric;
pub mod forms;
pub mod lattice;
pub mod node;
pub mod outsider;
pub mod probe;
pub mod report;
pub mod run;
pub mod side;
pub mod store;
pub mod table;
pub mod wire;
