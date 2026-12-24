//! Prints test vectors: a transaction, its txid and sighash, the id of output 0, and the message signed for input 0.
use prime_ledger::coin::*;
use prime_ledger::sim::coin_key;
use prime_ledger::tx::*;
use prime_ledger::wallet::{carry, sign_input, Address};
use prime_ledger::wire::tx_bytes;
use prime_ledger::word::{hex, int, ZERO};

fn main() {
    let keys = [1, 2, 3].map(|i| coin_key(Scheme::MlDsa44, i));
    let digests = keys.iter().map(CoinKey::digest).collect();
    let policy = Policy { scheme: Scheme::MlDsa44, t: 1, least_height: 70_000, digests };
    let address = Address { policy, salt: int(4), uw: int(5) };
    let head = Tx { format: 1, network: 2, branch: 3, lock: 4, expiry: 5, ..Tx::default() };
    let outputs = vec![Output { owner: address.owner(), value: 6 }, Output { owner: int(7), value: 8 }];
    let effects = Effects { vbal: -9, rks: vec![int(10), int(11)], fcw: int(12), memo: (0..=255).collect() };
    let body = Body { effects, pairs: vec![[int(13), int(14)], [int(15), int(16)]], fee: 17, change: int(18) };
    let bundle = Some(Bundle { body, stamp: None });
    let coinbase = Input { id: coinbase_id(19), record: None };
    let mut full = Tx {
        inputs: vec![address.input(int(20), 21)],
        outputs: outputs.clone(),
        bundle: bundle.clone(),
        ..head.clone()
    };
    sign_input(&mut full, 0, &[(1, &keys[1])]);
    let stripped = Tx { bundle, ..head.clone() };
    let stamped = carry(vec![stripped.clone(), full.clone()], int(22), vec![23; 24]).remove(0);
    for tx in [head.clone(), Tx { inputs: vec![coinbase], outputs, ..head }, stripped, stamped, full] {
        let (txid, bytes) = (tx.txid(), tx_bytes(&tx));
        let (m, id) = (tx.sighash(&txid), tx.inputs.first().map_or(ZERO, |i| i.id));
        let raw: String = bytes.iter().map(|b| format!("{b:02x}")).collect();
        println!("{raw} {} {} {} {}", hex(&txid), hex(&m), hex(&output_id(&txid, 0)), hex(&record_message(&m, &id)));
    }
}
