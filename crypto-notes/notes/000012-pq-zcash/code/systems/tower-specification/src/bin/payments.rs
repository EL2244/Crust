//! payments DIR [payments=6144] [seed=1] [epochs=25] [offset=4000] [filler=3000] [oldest=0] [k] [branch] [wide=0]
//! Writes the witnesses of distinct payments on one synthetic chain, and the block that holds them.
use ledger::bundle::*;
use ledger::history::par_map;
use ledger::net::Net;
use ledger::synthetic::*;
use ledger::tower::Claim;
use ledger::vars::*;
use ledger::word::*;
use ledger::{blake3, wire};
use std::io::Write;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let arg = |k: &str, default: u64| args.iter().find_map(|a| a.strip_prefix(k)?.strip_prefix('=')?.parse().ok()).unwrap_or(default);
    let mut p = ledger::net::Params::standard();
    p.k = arg("k", p.k as u64) as usize;
    p.branch = arg("branch", p.branch);
    let net = &Net::new(p);
    let shape = Shape {
        seed: arg("seed", 1), payments: arg("payments", 6144) as usize, epochs: arg("epochs", 25), offset: arg("offset", 4000),
        filler: arg("filler", 3000), oldest: arg("oldest", 0) == 1, wide: arg("wide", 0) > 0,
        repeat: arg("wide", 0) == 2,
    };
    let (mut chain, paid) = payments(net, &shape, |_, _| ());
    let dir = std::path::Path::new(&args[1]);
    std::fs::create_dir_all(dir).unwrap();
    let write = |name: &str, parts: &mut dyn Iterator<Item = Vec<u8>>| {
        let mut f = std::io::BufWriter::new(std::fs::File::create(dir.join(name)).unwrap());
        let (mut size, mut digest) = (0, ZERO);
        for part in parts {
            f.write_all(&part).unwrap();
            size += part.len();
            digest = blake3::hash_words(&[digest, blake3::hash(&part)]);
        }
        println!("{name:12} {size:>10} bytes  chained digest {}", hex(&digest));
    };
    let words = |l: &[W]| limbs_to_bytes(l.as_flattened());

    // Every statement is checked before it is written.
    let n = paid.len();
    let groups: Vec<Witnessed> = paid.iter().flat_map(|y| y.version.witnessed(net, &y.signatures)).collect();
    assert!(par_map(groups.len(), 2, |i| groups[i].holds(net)).iter().all(|ok| *ok) != shape.repeat);
    for (name, mut parts) in files(net, &groups) {
        write(name, &mut parts);
    }
    let reads: usize = groups.iter().map(|y| y.v.1.history.reads.len()).sum();

    let stamp = Stamp { bodies: paid.iter().map(|y| y.version.body.clone()).collect(), anchors: vec![chain.len(); n], evidence: vec![] };
    let claim = Claim::new(net, &chain.state, &stamp).unwrap();
    let place: WordMap<u64> = claim.table.iter().copied().zip(0..).collect();
    write("list", &mut std::iter::once(words(&claim.list())));
    write("table", &mut std::iter::once(words(&claim.table)));
    write("index", &mut groups.iter().map(|y| limbs_to_bytes(&[place[&y.v.0.anchor]])));
    let block = Block { stamps: vec![stamp], mints: vec![] };
    write("block", &mut std::iter::once(wire::block(net, &block)));
    assert!(block.sorted(net));
    println!("chain id {}", hex(&net.chain_id));
    println!("height {}, payments {n}, reads {reads}, anchors in the table {}, used {}", chain.len(), claim.table.len(),
             groups.iter().map(|y| y.v.0.anchor).collect::<WordSet>().len());
    println!("within the size limit of {} bytes: {}", net.p.body_limit, wire::block(net, &block).len() <= net.p.body_limit);
    println!("the block under the rules on the state, which do not read its size: {:?}", chain.push(net, &block).map(|_| "taken"));
}
