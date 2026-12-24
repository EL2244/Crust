//! Fixed values, which hold on every compiler and machine.
mod common;
use common::*;
use harness::vectors::Vectors;
use harness::{Meter, hex};
use varve::ext::CAPSULE;
use varve::open::packed;
use varve::{Step, field, table};

fn seed(run: &[u8; 48], view: u64, value: &[u16]) -> [u8; 32] {
    varve::hash::seed(run, view, &varve::open::packed(&value[..21]))
}

fn open(name: &str, head: &str) -> Vectors {
    Vectors::open(format!("{}/vectors/{name}.txt", env!("CARGO_MANIFEST_DIR")), head)
}

#[test]
fn vectors_of_single_calls() {
    let mut v =
        open("calls", "Single calls. run = 48 bytes 01, secret = 32 bytes 02, address (run, 5, 3, 2).");
    let (run, secret) = ([1; 48], [2; 32]);
    let key = table::short_key(&run, 5, 3, 2, &secret);
    v.bytes("short key", &key);
    let (short, long) = (table::pair(&run, 5, 3, 2, 21, &key), table::pair(&run, 5, 3, 2, 226, &key));
    v.bytes("pad and mask, 21 + 21 values", &packed(&short));
    v.bytes("pad and mask, 226 + 21 values", &packed(&long));
    let coin: Vec<u16> = (0..246).map(|i| field::reduce(i * i * i + 1)).collect();
    v.bytes(
        "tag of the short pair under the coin i^3 + 1",
        &packed(&table::tag(&coin, &short[..21], &short[21..])),
    );
    v.bytes("tag of the long pair", &packed(&table::tag(&coin, &long[..226], &long[226..])));
    v.bytes("seed of view 2^40 on the short pad", &seed(&run, 1 << 40, &short));
    v.bytes("weights from 1, 2, 5, 128 to 0", &packed(&field::weights(&[1, 2, 5, 128], 0)));
    v.finish();
}

fn whole_run(v: &mut Vectors, n: usize, late: &[u16], faults: &mut dyn Faults) {
    let (world, mut meter) = (small(n), Meter::new(n).with_transcript());
    let done = session(&mut meter, &world, late, faults).swap_remove(1).unwrap();
    let (table, voters) = (&done.table, all_but(n, &[])[world.setup.f..].to_vec());
    v.text("parties, late", &format!("{n}, {late:?}"));
    v.bytes("session", &world.setup.sid);
    v.bytes("digest of all messages", &meter.transcript());
    v.bytes("root", &table.root());
    v.digest("digest of the table", &table.to_bytes());
    v.digest("digest of the proof", &done.proof);
    for view in 1..=5 {
        let row = SMALL.row(view).unwrap();
        let fields: Vec<_> = voters.iter().map(|&j| field_of(&world, table, j, row).unwrap()).collect();
        let (seed, _) =
            table.rows[row - 1].open_seed(&world.setup, &table.head, view, &voters, &fields).unwrap();
        v.text("fields", &fields.iter().map(|f| hex(f)).collect::<Vec<_>>().join(" "));
        v.bytes("seed", &seed);
    }
}

#[test]
fn vectors_of_whole_runs() {
    let head = "Whole runs on the seeds of tests/common, with 3 views, 2 spare rows and view 2 keyed.\n\
                In the last run party 1 gives party 5 a false point, and false points in the first round of entries.";
    let mut v = open("runs", head);
    whole_run(&mut v, 4, &[], &mut Calm);
    whole_run(&mut v, 7, &[6, 7], &mut Calm);
    let world = small(7);
    let mut faults = With::change(|d| {
        let (deals, spreads) = (d.step == Step::Deal as u8, d.step == Step::Spread as u8);
        if d.sender == 1 && deals {
            redeal(&world, &all_but(6, &[]), d, |parts| bump(&mut parts[4][CAPSULE..], 0));
        }
        if d.sender == 1 && spreads {
            bump(&mut d.body, 0);
            d.parts[..6].iter_mut().for_each(|part| bump(part, 0));
        }
        d.sender == 1 && (deals || spreads)
    });
    whole_run(&mut v, 7, &[7], &mut faults);
    v.finish();
}
