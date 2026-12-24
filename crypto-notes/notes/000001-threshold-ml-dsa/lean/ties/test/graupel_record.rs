//! Records the inputs of the run in vectors/run.txt, and the answers of its engine, for GraupelRun.lean. graupel-run.sh
//! copies it into the tests of the crate for one run, with GRAUPEL_RECORD set to a folder. Each value is a file of bytes.
mod common;

use common::clear::{self, Clear};
use graupel::coordinator;
use graupel::dealer::deal_with;
use graupel::engine::Engine;
use graupel::hash::Digest;
use graupel::party;
use graupel::table::Table;
use graupel_fhe::opening::{Ciphertext, Fractions};
use graupel_fhe::table::lock_rows;
use harness::seed::fixed;
use harness::vectors::digest;

fn put(name: &str, bytes: &[u8]) {
    let folder = std::env::var("GRAUPEL_RECORD").unwrap();
    std::fs::write(std::path::Path::new(&folder).join(name), bytes).unwrap();
}

fn words(x: &[u32]) -> Vec<u8> {
    x.iter().flat_map(|x| x.to_le_bytes()).collect()
}

fn halves(ct: &Ciphertext) -> Vec<u8> {
    [words(&ct.c0), words(&ct.c1)].concat()
}

fn name(bytes: &[u8]) -> String {
    digest(bytes).iter().map(|b| format!("{b:02x}")).collect()
}

struct Recorder(Clear);

impl Engine for Recorder {
    type Block = (clear::Block, String);
    type Attempt = (clear::Attempt, String);

    fn evaluate(&self, vectors: &[u16]) -> Self::Block {
        let block = self.0.evaluate(vectors);
        let id = name(&vectors.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>());
        put(&format!("{id} x0"), &halves(&block.x[0]));
        put(&format!("{id} x1"), &halves(&block.x[1]));
        put(&format!("{id} bounds"), &self.0.bounds(&block));
        put(&format!("{id} digest"), &self.0.digest(&block));
        (block, id)
    }
    fn bounds(&self, block: &Self::Block) -> Vec<u8> {
        self.0.bounds(&block.0)
    }
    fn digest(&self, block: &Self::Block) -> Digest {
        self.0.digest(&block.0)
    }
    fn nonce_shares(&self, block: &Self::Block, share: &[u32], first: bool) -> Fractions {
        self.0.nonce_shares(&block.0, share, first)
    }
    fn attempt(&self, block: &mut Self::Block, k: usize) -> Self::Attempt {
        (self.0.attempt(&mut block.0, k), format!("{} {k}", block.1))
    }
    fn statistic(&self, attempt: &Self::Attempt, c: &[i64; 256], e: &[i64; 128]) -> Ciphertext {
        let ct = self.0.statistic(&attempt.0, c, e);
        let input: Vec<u8> = c.iter().chain(e).flat_map(|x| x.to_le_bytes()).collect();
        put(&format!("{} statistic {}", attempt.1, name(&input)), &halves(&ct));
        ct
    }
    fn reject_bit(&self, attempt: &Self::Attempt, refused: &[bool; 32]) -> Ciphertext {
        let ct = self.0.reject_bit(&attempt.0, refused);
        put(&format!("{} reject {}", attempt.1, name(&refused.map(u8::from))), &halves(&ct));
        ct
    }
    fn lock_products(&self, delta: &Ciphertext, reject: &Ciphertext, first: bool) -> [Ciphertext; 5] {
        self.0.lock_products(delta, reject, first)
    }
}

#[test]
fn record() {
    let dealt = deal_with(2, 3, &fixed("run dealer", 0), &mut |secrets, table| {
        table.extend_from_slice(&clear::part(secrets))
    });
    let mut rows = Vec::new();
    let _ = Table::<()>::load_with(&dealt.table, |reader| {
        for row in lock_rows() {
            rows.extend(reader.row(&row)?.concat());
        }
        None
    });
    put("lock rows", &words(&rows));
    let table = Table::load_with(&dealt.table, |reader| Clear::load(reader).map(Recorder)).unwrap();
    put("table hash", table.hash());
    put("signing row", &halves(table.signing_row()));
    for share in &dealt.shares {
        put(&format!("share {}", share.party()), &share.encode());
        put(&format!("seed {}", share.party()), &fixed::<48>("run fresh", share.party() as u64));
    }
    let (signers, message) = ([1u8, 3], b"a message of the vectors");
    let (started, task) = coordinator::start(&dealt.group, 2, &signers).unwrap();
    let start = |&p: &u8| party::start(&dealt.shares[p as usize - 1], &table, &task, &fixed("run fresh", p as u64)).unwrap();
    let (states, replies): (Vec<_>, Vec<_>) = signers.iter().map(start).unzip();
    let (listed, reply) = started.list_commitments(&replies).unwrap();
    let (states, replies): (Vec<_>, Vec<_>) = states.into_iter().map(|s| s.open_coin(&reply).unwrap()).unzip();
    let (listed, reply) = listed.list_openers(&replies).unwrap();
    let (states, replies): (Vec<_>, Vec<_>) =
        states.into_iter().map(|s| s.commit_nonces(&table, &reply).unwrap()).unzip();
    let (mut batch, reply) = listed.collect(&replies).unwrap();
    let mut parties: Vec<_> = states.into_iter().map(|s| s.finish(&reply).unwrap()).collect();
    for attempts in [&[0][..], &[1, 13], &[2, 3, 4, 5, 6, 7, 8, 9]] {
        let (requested, request) = batch.request(attempts, b"ctx", message).unwrap();
        let open = |b: party::Batch<Recorder>| {
            let approval = common::approve(&b, b"ctx", message);
            b.open_w(&request, &approval).map_err(|r| r.abort).unwrap()
        };
        let (states, replies): (Vec<_>, Vec<_>) = parties.into_iter().map(open).unzip();
        let (picked, reply) = requested.list_openers(&replies).unwrap();
        let (states, replies): (Vec<_>, Vec<_>) =
            states.into_iter().map(|s| s.share_statistic(&table, &reply).unwrap()).unzip();
        let (returned, reply) = picked.return_v(&replies).unwrap();
        let replies: Vec<_>;
        (parties, replies) = states.into_iter().map(|s| s.respond(&table, &reply).unwrap()).unzip();
        batch = returned.finish(&replies).unwrap().0;
    }
}
