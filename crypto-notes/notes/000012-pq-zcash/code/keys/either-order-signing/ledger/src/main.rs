//! ledger PROVERS.. : payments under one-message keys on the tower design's ledger, made in all six orders and mined under one block proof.
//! The arguments start the wallet's provers. SCRATCH names a folder for the aggregator's files; without it the program stops after the uploads.
//! SINGLE=n makes n payments of one group each, and HOSTS=k runs k hosts at once.
use ledger::archive::Archive;
use ledger::backend::{Backend, Programs};
use ledger::bundle::*;
use ledger::device::{Quorum, Request};
use ledger::net::{Net, Params};
use ledger::synthetic::{filler, one_time_avk, Coins};
use ledger::tower::{self, Claim};
use ledger::vars::Vars;
use ledger::wallet::*;
use ledger::word::*;
use shifted_keys::signer::{self, Export, Link, Scheme, Shift};
use shifted_keys::wire::{self, verify_row, Signer};
use shifted_keys::words::Chain;
use std::io::{Read, Write};
use std::process::{Child, Command, Stdio};
use std::time::Instant;

const BUILD: [u8; 32] = [7; 32];

struct Provers(Child);
impl Provers {
    fn ask(&mut self, request: &[u64]) -> Option<Vec<u8>> {
        self.0.stdin.as_mut()?.write_all(&limbs_to_bytes(&[&[request.len() as u64], request].concat())).ok()?;
        let (out, mut n) = (self.0.stdout.as_mut()?, [0; 8]);
        out.read_exact(&mut n).ok()?;
        let mut answer = vec![0; u64::from_le_bytes(n) as usize];
        out.read_exact(&mut answer).ok()?;
        (!answer.is_empty()).then_some(answer)
    }
}

/// A device holds a seed and the account that it enrolled.
struct Device {
    signer: Signer,
    avk: W,
}
impl Device {
    /// Rebuilds the group words, the sighash and the item of the range's first group, and signs if the request names that item.
    fn approve(&self, net: &Net, p: &signer::Params, q: &Request, ask: &wire::Request) -> Option<Vec<u8>> {
        q.check(net, self.avk).ok()?;
        let item = to_bytes(&q.head.s_pub(q.head.txid(net), q.lo).item(net));
        matches!(ask, wire::Request::Tower { phi, .. } if *phi == item).then(|| self.signer.answer(p, ask).ok().map(|y| y.0))?
    }
}

struct Owner {
    quorum: Quorum,
    account: Account,
    devices: Vec<Device>,
    exports: Vec<Export>,
}
impl Owner {
    fn new(net: &Net, p: &signer::Params, coins: &mut Coins, t: u64, members: usize) -> Owner {
        let signers: Vec<Signer> = (0..members).map(|_| Signer::new(to_bytes(&coins.word()), BUILD)).collect();
        let exports: Vec<Export> = signers.iter().map(|s| s.export(p)).collect();
        let quorum = Quorum { t, members: exports.iter().map(|e| (from_bytes(&e.lk(p)), coins.word())).collect(), hv: coins.word() };
        let avk = quorum.avk(net);
        Owner { quorum, account: Account { avk, vr: coins.word() }, devices: signers.into_iter().map(|signer| Device { signer, avk }).collect(), exports }
    }
}

/// A row of a group: a seat or a dummy, with the host's draw.
struct Row {
    seat: Option<usize>,
    export: Export,
    ask: wire::Request,
    shift: Shift,
    reply: Option<Vec<u8>>,
}

/// A payment on the host: its plan, the draws, and what has been made so far.
struct Payment<'a> {
    owner: &'a Owner,
    plan: Plan,
    version: Version,
    rows: Vec<[Row; 2]>,
    values: Vec<Vec<u8>>,
    links: Vec<Vec<u8>>,
}
impl<'a> Payment<'a> {
    fn item(&self, net: &Net, j: usize) -> W {
        self.version.body.head.s_pub(self.version.body.head.txid(net), j).item(net)
    }

    /// Draws a shifted key for each row. The host signs for the dummies at once.
    fn draw(&mut self, net: &Net, p: &signer::Params, coins: &mut Coins, seats: &[usize]) {
        for j in 0..self.plan.request.groups.len() {
            let row = |n: usize| {
                let seat = seats.get(n).copied().filter(|_| j == 0);
                let dummy = Signer::new(to_bytes(&coins.word()), BUILD);
                let export = seat.map_or_else(|| dummy.export(p), |i| self.owner.exports[i].clone());
                let theta = [to_bytes(&coins.word()), to_bytes(&coins.word())].concat().try_into().unwrap();
                let (ask, shift) = wire::Request::Tower { build: BUILD, theta, a: 0, n: n as u8, kd: [0; 32], phi: to_bytes(&self.item(net, j)) }.draw(p, &export);
                let reply = seat.is_none().then(|| dummy.answer(p, &ask).unwrap().0);
                Row { seat, export, ask, shift, reply }
            };
            let rows = [0, 1].map(row);
            self.rows.push(rows);
        }
    }

    fn value(&mut self, net: &Net, provers: &mut Provers) {
        let request = |y: &ledger::vars::Witnessed| {
            let reads = y.v.1.history.reads.iter().flat_map(|r| Vars::of_row(r).limbs());
            std::iter::once(0).chain(Vars::of_v(&y.v.0, &y.v.1).limbs()).chain(reads).collect::<Vec<u64>>()
        };
        self.values = self.version.witnessed(net, &[]).iter().map(|y| provers.ask(&request(y)).expect("a value proof")).collect();
    }

    /// kind 1 asks for a proof of a true relation, and kind 2 for one of anything
    fn link(&mut self, net: &Net, p: &signer::Params, provers: &mut Provers, kind: u64) {
        let (q, quorum) = (&self.plan.request, &self.owner.quorum);
        let (n, avk) = (q.groups.len(), self.plan.avk);
        self.links.clear();
        for j in 0..n {
            let x = q.head.s_pub(q.head.txid(net), j);
            let mut words = vec![x.a, x.txid, x.prev, avk, quorum.root(net), quorum.hv];
            for g in [&q.groups[j], &q.groups[(j + n - 1) % n]] {
                words.extend([g.zeta, g.opening(net, avk, 0, n as u64).rest(net)].iter().chain(&g.betas));
            }
            let mut request: Vec<u64> = [&[kind], words.as_flattened(), &[j as u64, 0, n as u64, quorum.t]].concat();
            for r in &self.rows[j] {
                let (l, seat) = (Link::new(p, &r.export, &r.shift), r.seat.unwrap_or(0));
                let place = &quorum.rows(net, &[seat])[1];
                request.extend([from_bytes(&l.lk(p)), place.ws[1], from_bytes(&l.salt[..32]), from_bytes(&l.salt[32..])].as_flattened());
                request.extend(place.path.iter().flat_map(|y| y.1).chain([seat as u64]));
                let numbers: Vec<i32> = [l.h.as_flattened(), l.t1.as_flattened(), l.r.as_flattened(), l.e.as_flattened()].concat();
                request.extend(numbers.chunks(2).map(|c| c[0] as u32 as u64 | (c[1] as u32 as u64) << 32));
            }
            self.links.push(provers.ask(&request).expect("a link"));
        }
    }

    fn approve(&mut self, net: &Net, p: &signer::Params) {
        for r in self.rows[0].iter_mut() {
            if let Some(i) = r.seat {
                r.reply = self.owner.devices[i].approve(net, p, &self.plan.request, &r.ask);
            }
        }
    }

    /// Verifies every row, and gives the upload of each group: item V, item S, value proof, link, rows.
    fn finish(&self, net: &Net, p: &signer::Params) -> Option<Vec<Vec<u8>>> {
        let group = |j: usize| {
            let item = to_bytes(&self.item(net, j));
            let mut upload = [&self.values[j][..32], &item, &self.values[j][32..], &self.links[j]].concat();
            for (n, r) in self.rows[j].iter().enumerate() {
                let row = [&r.shift.key[..], r.reply.as_ref()?].concat();
                verify_row(p, &row, &item, n as u8)?;
                upload.extend(row);
            }
            Some(upload)
        };
        (0..self.rows.len()).map(group).collect()
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 2 {
        eprintln!("usage: ledger PROVERS..");
        std::process::exit(2);
    }
    let net = &Net::new(Params::standard());
    let p = &signer::Params::new(Scheme::Tower, Chain { net: 1, id: to_bytes(&net.chain_id) });
    let start_provers = || Provers(Command::new(&args[1]).args(&args[2..]).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap());
    let number = |name: &str| std::env::var(name).ok().and_then(|x| x.parse::<usize>().ok());
    let mut coins = Coins::new(1, 0);

    // Four kinds of account, payments of 2, 6 and 9 inputs, six orders; each payment has an owner of its own.
    let kinds: [(u64, usize, &[usize]); 4] = [(1, 1, &[0]), (1, 2, &[1]), (2, 3, &[0, 2]), (2, 16, &[3, 15])];
    let orders = ["value link approve", "value approve link", "link value approve", "link approve value", "approve value link", "approve link value"];
    let cases: Vec<(usize, usize, usize)> = (0..number("SINGLE").unwrap_or(72)).map(|i| (i % 6, i / 6 % 4, if number("SINGLE").is_some() { 2 } else { [2, 6, 9][i / 24] })).collect();
    let owners: Vec<Owner> = cases.iter().map(|c| Owner::new(net, p, &mut coins, kinds[c.1].0, kinds[c.1].1)).collect();
    let tip = 3 * net.epoch_len() + 600;
    let mut births: Vec<(u64, Mint)> = vec![];
    let mut note = |o: &Owner, j: u64| {
        let (pk, id, rcm, v) = (o.account.address(net, j).pk(net), coins.word(), coins.word(), 100_000 + coins.below(1 << 30));
        births.push((coins.below(tip - 10), Mint { id, kappa: net.kappa(rcm, pk), v }));
        (j, Note { pk, psi: Mint::psi(net, id), rcm, v })
    };
    let notes: Vec<Vec<(u64, Note)>> = cases.iter().zip(&owners).map(|(c, o)| (0..c.2 as u64).map(|j| note(o, j)).collect()).collect();
    let mut chain = Archive::new(net);
    for h in 0..tip {
        let stamps = if h % net.epoch_len() == 100 { filler(net, &mut coins, &chain, 60) } else { vec![] };
        chain.push(net, &Block { stamps, mints: births.iter().filter(|b| b.0 == h).map(|b| b.1).collect() }).expect("a valid block");
    }

    let plan_for = |i: usize, coins: &mut Coins| {
        let (o, total) = (&owners[i], notes[i].iter().map(|y| y.1.v).sum::<u64>());
        let own = o.account.address(net, 20).pk(net);
        let outputs = vec![(coins.word(), 50_000, coins.word()), (own, total - 70_000, coins.word())];
        let q = ledger::wallet::Payment { inputs: notes[i].clone(), outputs, feemax: 20_000, change_pk: own, ..Default::default() };
        let plan = plan(net, &o.account, &|mk| chain.unspent(net, mk), net.ep(tip), &q, coins.word(), &one_time_avk(net)).unwrap();
        let version = at(net, &chain, o, &plan, tip - 5, 5_000);
        Payment { owner: o, plan, version, rows: vec![], values: vec![], links: vec![] }
    };
    let pay = |i: usize, provers: &mut Provers| {
        let (c, mut coins) = (cases[i], Coins::new(1, 1 + i as u64));
        let mut y = plan_for(i, &mut coins);
        y.draw(net, p, &mut coins, kinds[c.1].2);
        for step in orders[c.0].split(' ') {
            match step {
                "value" => y.value(net, provers),
                "link" => y.link(net, p, provers, 1),
                _ => y.approve(net, p),
            }
        }
        let start = Instant::now();
        let mut upload = y.finish(net, p).expect("valid rows");
        let after = start.elapsed().as_secs_f64() * 1e3;
        if i % 5 == 0 {
            // a higher fee and a later anchor: the links and the rows stay
            y.version = at(net, &chain, y.owner, &y.plan, tip, 9_000);
            y.value(net, provers);
            upload = y.finish(net, p).unwrap();
        }
        (y, upload, after)
    };
    let hosts = number("HOSTS").unwrap_or(1);
    let host = |k: usize| {
        let mut provers = start_provers();
        (k * cases.len() / hosts..(k + 1) * cases.len() / hosts).map(|i| pay(i, &mut provers)).collect::<Vec<_>>()
    };
    let mut paid: Vec<_> = std::thread::scope(|s| (0..hosts).map(|k| s.spawn(move || host(k))).collect::<Vec<_>>().into_iter().flat_map(|t| t.join().unwrap()).collect());
    let mut after: Vec<f64> = paid.iter().filter(|y| y.1.len() == 1).map(|y| y.2).collect();
    let first = &paid[0];
    println!("upload of a group: value proof {} + link {} + rows {} = {} bytes, besides the body", first.0.values[0].len(), first.0.links[0].len(),
             2 * signer::ROW, first.1[0].len() - 32);
    after.sort_by(f64::total_cmp);
    eprintln!("host's work after approval, one group: least {:.2} ms, median {:.2} ms, most {:.2} ms", after[0], after[after.len() / 2], after[after.len() - 1]);

    let Ok(dir) = std::env::var("SCRATCH") else { return };
    let backend = Programs { net, script: std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("either.sh"), dir: dir.into() };
    let mut provers = start_provers();
    let admit = |y: &Payment, upload: &[u8]| backend.admit([from_bytes(&y.values[0][..32]), y.item(net, 0)], upload);
    println!("admission of an honest upload: {}", admit(&first.0, &first.1[0]));
    let (rows, n) = (2 * signer::ROW, first.1[0].len());
    let (mut swapped, mut foreign, mut other_link) = (first.1[0].clone(), first.1[0].clone(), first.1[0].clone());
    swapped[n - rows..].rotate_left(signer::ROW);
    foreign[n - rows..].copy_from_slice(&paid[1].1[0][n - rows..]);
    other_link[73_358..n - rows].copy_from_slice(&paid[1].1[0][73_358..n - rows]);
    let (mut long, mut short) = (first.1[0].clone(), first.1[0].clone());
    long.insert(n - rows, 0);
    short.remove(n - rows - 1);
    for (what, upload) in [
        ("its two rows swapped", swapped),
        ("the rows of another payment", foreign),
        ("the link of another payment", other_link),
        ("a byte more after the link", long),
        ("the link's last byte left out", short),
    ] {
        println!("admission with {what}: {}", admit(&first.0, &upload));
    }
    // The host knows everything but the signers' seeds. It signs with keys of its own, or with too few members.
    for (what, i, seats) in [("a dummy in the signer's row", 0, &[][..]), ("one of two signers", 12, &[0]), ("one member in both rows", 12, &[2, 2])] {
        let mut y = plan_for(i, &mut coins);
        y.draw(net, p, &mut coins, seats);
        y.value(net, &mut provers);
        y.link(net, p, &mut provers, 2);
        y.approve(net, p);
        println!("admission with {what}: {}", admit(&y, &y.finish(net, p).unwrap()[0]));
    }
    let mut changed = first.0.plan.request.clone();
    changed.head.memo.push(num(1));
    println!("the device, asked to sign the drawn key under another memo: {}", first.0.owner.devices[0].approve(net, p, &changed, &first.0.rows[0][0].ask).is_some());

    paid.sort_by(|a, b| cmp(&a.0.version.body.head.txid(net), &b.0.version.body.head.txid(net)));
    let mut stamp = Stamp { bodies: paid.iter().map(|y| y.0.version.body.clone()).collect(), anchors: vec![tip; paid.len()], evidence: vec![] };
    let claim = Claim::new(net, &chain.state, &stamp).unwrap();
    let place = |y: &Payment| claim.table.iter().position(|a| *a == y.version.anchor.word).unwrap() as u64;
    let index: Vec<u64> = paid.iter().flat_map(|y| vec![place(&y.0); y.1.len()]).collect();
    let uploads: Vec<&[u8]> = paid.iter().flat_map(|y| y.1.iter().map(|u| &u[..])).collect();
    stamp.evidence = [vec![1], backend.prove_block(&claim, &index, &uploads).expect("a block proof")].concat();
    let check = |s: &Stamp| Claim::new(net, &chain.state, s).is_some_and(|c| tower::check(net, &c, &s.evidence, |l, t, x| backend.verify(l, t, x)));
    println!("block of {} payments in {} groups, proof of {} bytes: {}", paid.len(), uploads.len(), stamp.evidence.len() - 33, check(&stamp));
    let altered: [(&str, fn(&mut Stamp)); 4] = [
        ("another fee", |s| s.bodies[3].fee += 1),
        ("another memo", |s| s.bodies[3].head.memo.push(ZERO)),
        ("another expiry", |s| s.bodies[3].head.expiry += 1),
        ("a payment left out", |s| drop((s.bodies.pop(), s.anchors.pop()))),
    ];
    for (what, alter) in altered {
        let mut s = stamp.clone();
        alter(&mut s);
        println!("the same proof, with {what}: {}", check(&s));
    }
    let block = Block { stamps: vec![stamp], mints: vec![] };
    println!("the block under the rules on the state: {:?}", chain.push(net, &block).map(|_| "taken"));
    println!("the block again: {:?}", chain.push(net, &block).map(|_| "taken"));
}

/// The plan's body and value witnesses at this anchor and fee
fn at(net: &Net, chain: &Archive, o: &Owner, plan: &Plan, anchor: u64, fee: u64) -> Version {
    plan.version(net, &o.account, chain.anchor(anchor).unwrap(), &FromArchive(net, chain, anchor), &o.quorum.rows(net, &[0]), fee).unwrap()
}
