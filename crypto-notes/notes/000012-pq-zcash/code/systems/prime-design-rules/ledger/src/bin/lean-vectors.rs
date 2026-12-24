//! Writes the staged chain and the blocks of each attack in the wire format of the Lean model, for
//! `ExecutableRuns/LedgerVectors.lean`. Counts, bundle parts and trailing bytes are copied, and each block keeps its
//! length. An input's record becomes its amount, its owner word and one byte that says whether the record passes.
//! The model's txid is simpler than the design's, so each block comes with a table of txids, sighashes and coin ids.
use prime_ledger::attacks::{all, World};
use prime_ledger::check::without;
use prime_ledger::coin::{coinbase_id, output_id, Scheme};
use prime_ledger::proof::Ideal;
use prime_ledger::tx::{Block, Tx};
use prime_ledger::validator::Seen;
use prime_ledger::wire::*;
use prime_ledger::word::{int, to_bytes};
use std::io::Write;

const PARSING: [&str; 12] = [
    "wire.shortest",
    "wire.flag",
    "wire.trailing",
    "body.vbal",
    "body.fee",
    "body.no-action",
    "body.rk-order",
    "body.size",
    "body.nonzero",
    "body.distinct",
    "stamp.guest-order",
    "stamp.size",
];

fn put_blob(out: &mut Vec<u8>, data: &[u8]) {
    out.extend((data.len() as u32).to_le_bytes());
    out.extend(data);
}

/// The part outside the bundle. The bytes that the model calls `rest` are the start of the txid.
fn clear_part(t: &Seen, height: u32) -> (Vec<u8>, usize) {
    let (tx, mut out, mut rest) = (&t.tx, vec![], 15);
    put_size(&mut out, tx.inputs.len());
    for i in &tx.inputs {
        out.extend(to_bytes(&i.id));
        let Some(r) = &i.record else {
            out.extend(((-tx.balance()).max(0) as u64).to_le_bytes());
            out.extend([0, 0, 0]);
            rest -= 10;
            continue;
        };
        out.extend(r.amount.to_le_bytes());
        out.extend([r.policy.scheme as u8, 32]);
        out.extend(to_bytes(&r.owner()));
        let room = record_bytes(i).len() - 42;
        let len = room - if room > 253 { 3 } else { 1 };
        put_size(&mut out, len);
        out.push(without(&["C1.least-height"], || r.check(&t.m, &i.id, height, &[Scheme::SlhDsa128f])).is_ok() as u8);
        out.extend(vec![0; len - 1]);
    }
    put_size(&mut out, tx.outputs.len());
    for o in &tx.outputs {
        out.extend(to_bytes(&o.owner));
        out.extend(o.value.to_le_bytes());
    }
    out.push(rest as u8);
    out.extend(&to_bytes(&t.txid)[..rest]);
    out.extend(tx.expiry.to_le_bytes());
    (out, rest)
}

fn block(block: &Block, height: u32) -> Option<Vec<u8>> {
    let parse = |b: &[u8]| without(&PARSING, || parse_block(b)).ok();
    let padded = [&block.bytes[..], &[0]].concat();
    let txs: Vec<Seen> = parse(&padded)?.into_iter().map(Seen::new).collect();
    let mut at = [1, 3, 5, 9][block.bytes[0].saturating_sub(252) as usize];
    let (mut out, mut bytes) = (to_bytes(&coinbase_id(height)).to_vec(), padded[..at].to_vec());
    out.extend((txs.len() as u32).to_le_bytes());
    for t in &txs {
        let (clear, rest) = clear_part(t, height);
        let (whole, head) = (tx_bytes(&t.tx).len(), tx_bytes(&Tx { bundle: None, ..t.tx.clone() }).len() - 1);
        assert_eq!(clear.len(), head);
        bytes.extend(clear);
        bytes.extend(&padded[at + head..at + whole]);
        at += whole;
        let mut key = [0; 32];
        key[..rest].copy_from_slice(&to_bytes(&t.txid)[..rest]);
        out.extend([key, to_bytes(&t.txid), to_bytes(&t.m)].concat());
        out.extend((t.tx.outputs.len() as u32).to_le_bytes());
        out.extend((0..t.tx.outputs.len()).flat_map(|j| to_bytes(&output_id(&t.txid, j))));
    }
    bytes.extend(&padded[at..]);
    bytes.pop();
    put_blob(&mut out, &bytes);
    Some(out)
}

fn case(name: &str, verdict: &str, unproved: bool, blocks: &[Block], from: u32) -> Option<Vec<u8>> {
    let mut out = vec![];
    put_blob(&mut out, name.as_bytes());
    put_blob(&mut out, verdict.as_bytes());
    out.extend((unproved as u32).to_le_bytes());
    out.extend((blocks.len() as u32).to_le_bytes());
    for (b, h) in blocks.iter().zip(from..) {
        out.extend(block(b, h)?);
    }
    Some(out)
}

fn main() {
    std::thread::Builder::new().stack_size(64 << 20).spawn(run).unwrap().join().unwrap();
}

fn run() {
    let world = World::new(Ideal::new(int(7)), int(7));
    let stage = world.blocks();
    let mut out = std::io::stdout().lock();
    out.write_all(&case("staged chain", "", false, &stage, 0).unwrap()).unwrap();
    for a in all().into_iter().flat_map(|g| g.1) {
        let Some((blocks, end)) = a.blocks(&world) else { continue };
        // The model packs a memo in quadratic time.
        if a.name.starts_with("block of") {
            continue;
        }
        let verdict = end.err().map_or("", |r| r.0);
        out.write_all(&case(a.name, verdict, a.unproved, &blocks, stage.len() as u32).unwrap_or_default()).unwrap();
    }
}
