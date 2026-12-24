//! Test vectors for the suites of this crate, from the seed 00 01 ... 1f.
use prime_device::account::*;
use prime_device::device::*;
use prime_device::host::*;
use prime_device::memo::Coins;
use prime_device::world::*;
use prime_ledger::notes::Note;
use prime_ledger::word::{hex, int};

fn digest(bytes: &[u8]) -> String {
    format!("{} bytes, BLAKE3 {}", bytes.len(), blake3::hash(bytes).to_hex())
}

fn main() {
    let fw = standard();
    let person = |suite| {
        let device = Device::restore(fw.clone(), &std::array::from_fn(|i| i as u8), noise(0));
        Person { device, ..Person::new(&fw, 0, suite) }
    };
    println!("signer {}", hex(&Firmware::vector(&*fw.schemes[0])));
    for suite in [CHECKED, OPAQUE, KEYS] {
        let (p, j) = (person(suite), [1; 16]);
        let e = p.export().unwrap();
        println!("## {}\navk {}\nvr {}", e.suite, hex(&e.account.avk), hex(&e.account.vr));
        println!(
            "key {}\nupgrade word {}\nkey for coins {}",
            hex(&e.leaves[0].0),
            hex(&e.leaves[0].1),
            digest(&e.coin_key)
        );
        print!("{}{}", p.address(false, &j).unwrap().text(), p.address(true, &[0; 16]).unwrap().text());
        let mut member = person(suite);
        member.join(&copy(&int(1), 1, vec![p.found(&int(1))]));
        print!("{}", member.load().unwrap().text());
    }
    let (p, branch, z) = (person(CHECKED), &fw.branches[0], [2; 16]);
    let e = p.export().unwrap();
    let address = e.account.address(branch.memo.keys, &[1; 16]);
    let index = change_index(&int(1));
    let note = Note { pk: e.account.keys(&index).pk, v: 110_000, rcm: int(2), psi: int(3) };
    let pays = vec![Pay { address: address.clone(), v: 80_000, text: b"text".into() }];
    let order = Order { spends: vec![Owned { note, index }], pays, ..Default::default() };
    let plan = Draft::checked(NETWORK, branch, &e, &order, (1000, 10), z).unwrap().seal();
    let (screens, replies) = p.approve(&plan.request(0, 0, false, false)).unwrap();
    let Reply::Signature(signature) = &replies[0] else { unreachable!() };
    println!("## a payment\naddress {}", digest(&address.encode(NETWORK)));
    println!("record's index {}", hex(&Coins::new(&e.account, z).index()));
    println!("memo {}", digest(&plan.tx.body().unwrap().effects.memo));
    println!("{}M {}\nsignature {}", screens.text(), hex(&plan.message(0)), digest(signature));
}
