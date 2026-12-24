//! The calls that the translation to Lean does not read: ML-KEM-1024, and the parts of graupel-fhe and of the core that
//! name the rows of the table, form them, weigh their errors and load a table.
use graupel::Abort;
use graupel::engine::{Engine, public_vectors};
use graupel::hash::{Digest, block_id};
use graupel::table::{Table, ZERO_ROWS};
use graupel_fhe::adjoint::{Adjoint, Term, Weights};
use graupel_fhe::dealer::{Dealer, lock_row_linear};
use graupel_fhe::table::{Row, RowKind, lock_rows, main_rows, small_row};
use kem::Set::MlKem1024;
use zeroize::Zeroizing;

/// Whether a key passes the checks of FIPS 203 and is not blank.
pub fn valid_key(key: &[u8]) -> bool {
    kem::valid_key(MlKem1024, key)
}

/// A capsule to a valid key and its secret, from 32 bytes of coins.
pub fn encapsulate(key: &[u8], coins: &[u8; 32]) -> Option<(Vec<u8>, Zeroizing<[u8; 32]>)> {
    kem::encapsulate(MlKem1024, key, coins)
}

/// The secret of a capsule of the right length.
pub fn decapsulate(seed: &[u8; 64], capsule: &[u8]) -> Option<Zeroizing<[u8; 32]>> {
    kem::decapsulate(MlKem1024, seed, capsule)
}

/// The rows of the table in the order of its file: the signing-key row, the three zero rows, the 20 lock rows and
/// the rows of the main ring.
pub fn rows_in_order() -> Vec<Row> {
    on_clean_stack!({
        let mut rows = vec![small_row(RowKind::SigningKey, 0)];
        for number in 0..ZERO_ROWS {
            rows.push(small_row(RowKind::Zero, number));
        }
        rows.extend(lock_rows());
        rows.extend(main_rows());
        rows
    })
}

/// The name under which the halves c1 of a kind of row are drawn.
pub fn label(kind: RowKind) -> Vec<u8> {
    kind.label().as_bytes().to_vec()
}

/// What forms the rows of the main ring on values for sk, its square, ok, s and Gamma.
pub fn dealer(main: &[i64], square: &[i64], opening: &[i64], signing: &[i64], gamma: &[i64]) -> Dealer {
    Dealer::linear(main, square, opening, signing, gamma)
}

/// The half c0 of a row of the main ring, from its half c1 and its error.
pub fn main_row(dealer: &Dealer, row: &Row, c1: &[u32], error: &[i64]) -> Vec<u32> {
    dealer.stored(row, c1, error)
}

/// The half c0 of a lock row with no error, on values for ok, the lock key and their product. The words leave their
/// wiped vector with no copy, and the one caller adds the error in place.
pub fn lock_row(row: &Row, opening: &[i64], lock_key: &[i64], product: &[i64], c1: &[u32]) -> Vec<u32> {
    std::mem::take(&mut lock_row_linear(row, opening, lock_key, product, c1))
}

/// The tables that pull_back reads.
pub fn adjoint() -> Adjoint {
    Adjoint::new()
}

/// The sum over the rows with halves at the prime p of the weight alpha of the row's group times the inner product of
/// eta with the row's whole error, as weights on the secrets and a constant. groups gives each row's group and quarter.
pub fn pull_back(
    adjoint: &Adjoint,
    p: u64,
    eta: &[u64],
    rows: &[Row],
    groups: &[[usize; 2]],
    halves: &[Option<Box<[Vec<u32>; 2]>>],
    alpha: &[u64],
) -> Weights {
    let mut terms = Vec::new();
    for r in 0..rows.len() {
        if let Some([c0, c1]) = halves[r].as_deref() {
            let [group, quarter] = groups[r];
            terms.push(Term { row: &rows[r], weight: alpha[group], quarter, halves: [c0, c1] });
        }
    }
    adjoint.pull_back(p, eta, &terms)
}

/// Loads the table as a signer does and evaluates block 0 of the all-zero coin. It gives the table's hash and the
/// block's noise bounds.
pub fn trial(table: &[u8]) -> Result<(Digest, Vec<u8>), Abort> {
    let table = Table::load(table)?;
    let block = table.engine().evaluate(&public_vectors(&block_id(&[0; 64], 0)));
    Ok((*table.hash(), table.engine().bounds(&block)))
}

/// The hash of a table's bytes, for tests that leave the trial block out.
pub fn table_hash(table: &[u8]) -> Digest {
    graupel::table::table_hash(table)
}
