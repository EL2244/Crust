//! Base layer of the tower: the circuit that checks the inner proof (a level-9 stamp), and the block front end of
//! Section K, which reduces it to one linear claim on the witness bits.
pub mod circuit;
pub mod front;
pub mod interactive;
pub mod low_rank;
pub mod world;
