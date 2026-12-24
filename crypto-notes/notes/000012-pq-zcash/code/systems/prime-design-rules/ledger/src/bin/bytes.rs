//! Byte counts from serialized transactions and blocks. Arguments: the lengths of a block proof and a mergeable proof.
use prime_ledger::coin::{coinbase_id, Policy, Record, Scheme, Signer};
use prime_ledger::params::*;
use prime_ledger::proof::{BLOCK_PROOF, MERGEABLE_PROOF};
use prime_ledger::tx::*;
use prime_ledger::wallet::carry;
use prime_ledger::wire::*;
use prime_ledger::word::{int, sorted, ZERO};

/// A stripped payment of `n` actions, with words numbered by `i`.
fn payment(i: u64, n: u64, memo: usize) -> Tx {
    let rks = sorted((1..=n).map(|j| [i, j, 1, 0]).collect());
    let effects = Effects { vbal: 0, rks, fcw: int(i), memo: vec![0; memo] };
    let pairs = (1..=n).map(|j| [[i, j, 2, 0], [i, j, 3, 0]]).collect();
    let body = Body { effects, pairs, fee: 2, change: [i, 0, 4, 0] };
    Tx { bundle: Some(Bundle { body, stamp: None }), ..Tx::default() }
}

fn input(i: u64, scheme: Scheme, t: u8, n: usize) -> Input {
    let signer = |seat| Signer { seat, key: vec![0; scheme.key_len()], signature: vec![0; scheme.signature_len()] };
    let policy = Policy { scheme, t, least_height: 0, digests: vec![ZERO; n] };
    let record = Record { amount: 1, salt: ZERO, uw: ZERO, policy, signers: (0..t).map(signer).collect() };
    Input { id: int(i), record: Some(record) }
}

const OUTPUT: Output = Output { owner: [1, 0, 0, 0], value: 1 };

/// The length of a block of a coinbase and these transactions, after a round trip through the parser.
fn block(txs: Vec<Tx>) -> usize {
    let input = Input { id: coinbase_id(0), record: None };
    let txs = [vec![Tx { inputs: vec![input], outputs: vec![OUTPUT], ..Tx::default() }], txs].concat();
    let bytes = block_bytes(&txs);
    assert_eq!(block_bytes(&parse_block(&bytes).unwrap()), bytes);
    bytes.len()
}

/// The largest count up to `most` whose block fits the cap.
fn fit(most: usize, f: impl Fn(usize) -> Vec<Tx>) -> usize {
    let (mut low, mut high) = (0, most + 1);
    while high - low > 1 {
        let mid = (low + high) / 2;
        if block(f(mid)) <= BLOCK_BYTES {
            low = mid;
        } else {
            high = mid;
        }
    }
    low
}

fn main() {
    let arg = |i: usize, default| std::env::args().nth(i).map_or(default, |x: String| x.parse().unwrap());
    let (proof, upload) = (arg(1, BLOCK_PROOF), arg(2, MERGEABLE_PROOF));
    let stamped = |txs: Vec<Tx>| carry(txs, int(1), vec![0; proof]);
    let sum = |txs: &[Tx]| txs.iter().map(|t| tx_bytes(t).len()).sum::<usize>();
    // k payments of four actions, 910 to a stamp
    let merged = |k: usize, memo: usize| -> Vec<Tx> {
        let all: Vec<Tx> = (1..=k as u64).map(|i| payment(i, 4, memo)).collect();
        all.chunks(910).flat_map(|c| stamped(c.to_vec())).collect()
    };

    println!("block proof {proof}, mergeable proof {upload}");
    let p = payment(1, 4, 0);
    let (body, tx) = (body_bytes(p.bundle.as_ref()).len(), tx_bytes(&p).len());
    let stamp = stamp_bytes(stamped(vec![p.clone()])[0].stamp().unwrap()).len();
    println!("empty transaction {}, of which outside the bundle part {}", tx_bytes(&Tx::default()).len(), tx - body);
    println!("coinbase with one output {}", block(vec![]) - 1);
    println!(
        "body of 4 actions {body}, of 3 actions {}, of none {}",
        sum(&[payment(1, 3, 0)]) - tx + body,
        sum(&[payment(1, 0, 0)]) - tx + body
    );
    println!("stripped payment {tx}, stamp part with no guest {stamp}");
    for k in [1, 10, 75, 910] {
        let all = sum(&merged(k, 0));
        println!(
            "{k} to a stamp: {:.0} bytes a payment, {:.0} without the fields outside the bundle",
            all as f64 / k as f64,
            all as f64 / k as f64 - (tx - body) as f64
        );
    }
    let upload_tx = carry(vec![p.clone()], int(1), vec![0; upload]);
    println!("upload of one payment {}", block_bytes(&upload_tx).len());
    let unmerged = fit(254, |k| (1..=k as u64).flat_map(|i| stamped(vec![payment(i, 4, 0)])).collect());
    let bare = fit(8000, |k| merged(k, 0));
    println!(
        "payments in a block: unmerged {unmerged} ({:.2} a second), merged {bare} ({:.1} a second)",
        unmerged as f64 / 75.,
        bare as f64 / 75.
    );

    // A memo has 33 bytes and max(1, n - 5) entries of a ciphertext, 89 bytes and 16 bytes of text.
    for (set, ct) in [("512", 768), ("768", 1088), ("1024", 1568)] {
        let memo = |n: usize| 33 + n.saturating_sub(5).max(1) * (ct + 89 + 16);
        let p = payment(1, 4, memo(4));
        let (body, tx) = (body_bytes(p.bundle.as_ref()).len(), tx_bytes(&p).len());
        let k = fit(8000, |k| merged(k, memo(4)));
        let n = fit(4095, |n| stamped(vec![payment(1, n as u64, memo(n))]));
        print!(
            "ML-KEM-{set}: body {body}, payment {tx}, MB a day at 1 and 10 a second {:.0} {:.0}, ",
            tx as f64 * 0.0864,
            tx as f64 * 0.864
        );
        println!(
            "merged payments in a block {k} ({:.1} a second), actions of one bundle {n}, fee units {}",
            k as f64 / 75.,
            p.fee_units(if ct > 1088 { 1800 } else { 1300 })
        );
    }

    // Beside one stamped payment: inputs with an output each, in one transaction and in one transaction each.
    let beside = |txs: Vec<Tx>| [stamped(vec![payment(1, 4, 0)]), txs].concat();
    for scheme in Scheme::ALL {
        let clear = |from: usize, k: usize| {
            let inputs = (from..from + k).map(|i| input(i as u64, scheme, 1, 1)).collect();
            Tx { inputs, outputs: vec![OUTPUT; k], ..Tx::default() }
        };
        let together = fit(600, |k| beside(vec![clear(0, k)]));
        let apart = fit(600, |k| beside((0..k).map(|i| clear(i, 1)).collect()));
        let record = record_bytes(&input(0, scheme, 1, 1)).len();
        println!(
            "{}: record {record}, records in a block {together}, or {apart} in separate transactions",
            scheme.name()
        );
    }
    let slh = Scheme::SlhDsa128f;
    println!("SLH-DSA-128f, 2 of 3: record {}", record_bytes(&input(0, slh, 2, 3)).len());
    let dust = Tx { outputs: vec![OUTPUT; 2000], ..Tx::default() };
    let sweep = |k: usize| Tx {
        inputs: (0..k).map(|i| input(i as u64, slh, 1, 1)).collect(),
        outputs: vec![OUTPUT],
        ..Tx::default()
    };
    let (alone, with) = (fit(600, |k| vec![sweep(k)]), fit(600, |k| beside(vec![sweep(k)])));
    print!("2,000 coins: {} bytes to pay, {} to spend, ", sum(&[dust]), sum(&[sweep(2000)]));
    println!("in {} blocks, or {} beside a stamp", 2000usize.div_ceil(alone), 2000usize.div_ceil(with));

    let largest = |memo: usize, inputs: usize| {
        let mut tx = payment(1, 4095, memo);
        tx.inputs = (0..inputs).map(|i| input(i as u64, slh, 1, 1)).collect();
        stamped(vec![tx])
    };
    print!("4,095 actions: block of {} bytes, ", block(largest(0, 0)));
    println!(
        "room for a memo of {} bytes or {} inputs",
        fit(BLOCK_BYTES, |m| largest(m, 0)),
        fit(600, |k| largest(0, k))
    );
    let most = fit(30_000, |n| {
        (0..n as u64).step_by(4095).flat_map(|i| stamped(vec![payment(i + 1, 4095.min(n as u64 - i), 0)])).collect()
    });
    println!("most actions in a block {most}, with {} tachygrams", 2 * most + most.div_ceil(4095));
    for stamps in [BLOCK_STAMPS, BLOCK_STAMPS + 1] {
        let positions = 1 + E as usize * stamps + E as usize - 1;
        println!("positions under an epoch's last anchor at {stamps} advances a block: {positions} of {}", 1 << 20);
    }
}
