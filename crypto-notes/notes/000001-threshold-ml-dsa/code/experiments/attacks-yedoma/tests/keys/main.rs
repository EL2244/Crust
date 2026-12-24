//! Set-ups and key generations under copies and repeated bytes. A hit holder is honest, and starts again on a store
//! and on bytes that it has used before. Cheaters and the coordinator hold the record of all messages.
#[path = "../kit/mod.rs"]
mod kit;

mod again;
mod algebra;
mod link;
mod names;
mod panels;
mod stores;
