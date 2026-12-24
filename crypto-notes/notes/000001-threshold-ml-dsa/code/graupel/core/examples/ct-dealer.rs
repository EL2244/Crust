//! The dealer under the check of secrets (CT_EXAMPLE=ct-dealer bash ct.sh graupel): its seed is marked secret, and it
//! draws all secrets, writes the small rows, the lock's rows and one main row of each kind, and deals the shares.
use graupel::dealer::{deal_with, error};
use graupel::table::{uniform_half, write_row};
use graupel_fhe::dealer::Dealer;
use graupel_fhe::table::{RowKind, main_rows};

fn main() {
    let seed = ct::secret([7; 64]);
    let dealt = deal_with(2, 3, &seed, &mut |secrets, table| {
        let dealer = Dealer::new(&secrets.main, &secrets.opening, &secrets.signing, &secrets.gamma);
        for row in main_rows().iter().filter(|row| row.number == 0) {
            let c1 = uniform_half(&secrets.table_seed, row);
            let c0 = match row.kind {
                RowKind::Seed => dealer.stored(row, &c1, &secrets.seed_values[0]),
                _ => dealer.stored(row, &c1, &error(&seed, row)),
            };
            write_row(table, row, &c0);
        }
    });
    // The group key and the table are public, so output that reads them is no place.
    let sum = |bytes: &[u8]| bytes.iter().fold(0u8, |sum, byte| sum ^ byte);
    println!("{} {}", sum(&dealt.table), sum(&dealt.group.encode()));
}
