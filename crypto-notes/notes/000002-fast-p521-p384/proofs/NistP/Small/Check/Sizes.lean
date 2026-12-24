/-! # Sizes of the types of fastp.h and of the crate, in words (part of the statements) -/
namespace NistP.Small

/-- fastp_curve, the places of its field (the low half) and its stamp, fastp_work -/
def curveWords : Nat := 41136
def numberAt : Nat := 179
def stampAt : Nat := 250
def workWords : Nat := 8928
/-- What drivers are given for the work area of C or of Rust, with words to spare -/
def givenWords : Nat := 9600
/-- A key has tables, its stamp and 17 words with the point; a peer has tables, its stamp and the seed. -/
def keyTables : Nat := 28192
def peerTables : Nat := 10368
def keyWords : Nat := keyTables + 18
def peerWords : Nat := peerTables + 5

/-- The word PACE under cpu, without COLD -/
def Prep.paceOf (cpu : Nat) : Nat := cpu / 64 % 4 + cpu / 512 % 2 * 8

namespace Rust
/-- Curve, Work and its tables of a point seen once; CURVE_WORDS, KEY_WORDS and PEER_WORDS (Rust/exports.rs) -/
def ownWords : Nat := 324
def workSize : Nat := 8936
def onceWords : Nat := 704
def storeWords : Nat := 40880
def curveRoom : Nat := storeWords + 7
def keyRoom : Nat := keyTables + 7
def peerRoom : Nat := peerTables + 4 + 7
end Rust

end NistP.Small
