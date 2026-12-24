//! What freshet shows in a build with no feature. Each text that must not compile has the form of the first one, which
//! compiles.
//!
//! ```
//! use freshet::{Carded, Claim, Holding, Setting, prepare::party};
//! let _ = (Carded::check, Claim::check, Holding::me, Setting::row_len, party::hello, party::Drawn::seal);
//! let _ = |table: freshet::Table| table.tab;
//! use freshet::prepare::coordinator::{Checking, Judging, Tabling};
//! let _ = (party::COMPLAINT, party::MISSING, Tabling::named, |checking: Checking| checking.named);
//! let _ = (freshet::Opened::tab, freshet::Table::decode, freshet::Members::verify);
//! let _ = (Checking::fits, Checking::leave_out, Judging::disputes, Judging::settle, Judging::named);
//! let _ = (Judging::short, Judging::expose);
//! let _ = (party::Spared::show, Holding::pass, Holding::pass_final, freshet::Members::check, freshet::retirement);
//! let _ = |rows: freshet::Rows, s: Setting, frame: freshet::Frame| (rows.tally.false_rows(&s), frame, freshet::NONE);
//! ```
//!
//! The two readers that test no signature, their bodies, and fields without which no such value is formed:
//!
//! ```compile_fail
//! let _ = freshet::Claim::read;
//! ```
//! ```compile_fail
//! let _ = freshet::Carded::read;
//! ```
//! ```compile_fail
//! let _ = |claim: freshet::Claim| claim.salt;
//! ```
//! ```compile_fail
//! let _ = freshet::Claim::parse;
//! ```
//! ```compile_fail
//! let _ = freshet::Carded::parse;
//! ```
//! ```compile_fail
//! let _ = |opened: freshet::Opened| opened.salt;
//! ```
//! ```compile_fail
//! let _ = |carded: freshet::Carded| carded.keys;
//! ```
//!
//! The polynomials of a dealer:
//!
//! ```compile_fail
//! let _ = |drawn: freshet::prepare::party::Drawn| drawn.dealing;
//! ```
//!
//! The modules below the steps:
//!
//! ```compile_fail
//! use freshet::decode;
//! ```
//! ```compile_fail
//! use freshet::holding;
//! ```
//! ```compile_fail
//! use freshet::label;
//! ```
//! ```compile_fail
//! use freshet::lock;
//! ```
//! ```compile_fail
//! use freshet::members;
//! ```
//! ```compile_fail
//! use freshet::setting;
//! ```
//! ```compile_fail
//! use freshet::steer;
//! ```
//! ```compile_fail
//! use freshet::table;
//! ```
//! ```compile_fail
//! use freshet::prepare::deal;
//! ```
//! ```compile_fail
//! use freshet::prepare::echo;
//! ```
//! ```compile_fail
//! use freshet::prepare::label;
//! ```
//! ```compile_fail
//! use freshet::prepare::lot;
//! ```
//! ```compile_fail
//! use freshet::prepare::shape;
//! ```
//! ```compile_fail
//! use freshet::prepare::spares;
//! ```
//! ```compile_fail
//! use freshet::prepare::values;
//! ```
#![forbid(unsafe_code)]
