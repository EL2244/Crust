//! Roots for the tests and the demo, with an approver before each of their parties.
#![allow(dead_code)]
#[path = "../../../graupel/core/tests/common/mod.rs"]
mod graupel_run;
#[path = "../../../gyre/examples/support/net.rs"]
mod gyre_run;
#[path = "../../../moulin/majority-full/tests/support/mod.rs"]
mod moulin_run;
#[path = "../../../moulin/unaided/tests/common/mod.rs"]
mod moulin_unaided_run;
#[path = "../../../nilas/tests/common/mod.rs"]
pub mod nilas_run;
#[path = "../../../rime/tests/common/mod.rs"]
mod rime_run;

use graupel::engine::Engine;
use graupel::table::Table;
use graupel_run::clear::Clear;
use harness::meter::all;
use harness::seed::Seeds;
use harness::{Meter, To, stock};
use moulin_majority_full::signer::{GroupKey, Kept, Message, Plan, ReadyBatch};
use moulin_unaided::engine::Lattice;
use nilas_root::{Approver, Policy, plain, x509};
use rime::{Session, Suite};

/// The format of the strings that the root signs.
#[derive(Clone, Copy)]
pub enum Format {
    Plain,
    X509,
}

impl Format {
    /// The context and the string that an approver forms from a certificate of Nilas.
    pub fn form(
        self,
        approver: &Approver,
        root: &[u8],
        certificate: &[u8],
    ) -> Result<(Vec<u8>, Vec<u8>), String> {
        let formed = match self {
            Format::Plain => approver.plain(certificate, NOW).map(|m| (plain::CONTEXT.to_vec(), m)),
            Format::X509 => approver.x509(&anchor(root), certificate, NOW).map(|m| (Vec::new(), m)),
        };
        formed.map_err(|e| format!("{e:?}"))
    }

    /// The same at the coordinator, which names the string to sign.
    fn propose(
        self,
        meter: &mut Meter,
        approver: &Approver,
        root: &[u8],
        certificate: &[u8],
    ) -> Result<(Vec<u8>, Vec<u8>), String> {
        meter.coordinator(|| self.form(approver, root, certificate))
    }

    /// What a verifier reads once for each key. The coordinator puts it together.
    pub fn credential(self, meter: &mut Meter, root: &[u8], string: &[u8], signature: &[u8]) -> Vec<u8> {
        meter.coordinator(|| match self {
            Format::Plain => plain::credential(string, signature),
            Format::X509 => x509::certificate(&anchor(root), string, signature),
        })
    }
}

/// The approvers' clock.
pub const NOW: u64 = 100;

pub fn approver(list: &[u8]) -> Approver {
    Approver::new(list, Policy { longest: 100, skew: 10, suffix: Vec::new() }).unwrap()
}

pub fn anchor(root: &[u8]) -> x509::Anchor {
    x509::Anchor::new(mldsa::Set::MlDsa65, root).unwrap()
}

/// A signer under one fixed key of ML-DSA-65. The call that makes a root notes on a meter the bytes that a party
/// stores, and counts the key generation there if the parties run one.
pub trait Root {
    fn public_key(&self) -> Vec<u8>;
    /// Whether the parties generate the key, which a dealer or a stock signer makes off the meter.
    fn generated(&self) -> bool {
        true
    }
    /// Prepared attempts that are left for later keys.
    fn left(&self) -> usize {
        0
    }
    /// The bytes that one party keeps ready for the next key: a whole batch, or an offer.
    fn stock(&self) -> usize {
        0
    }
    /// Signs the string of a certificate. The coordinator proposes the string of
    /// `proposed`, and shows the approvers `shown`. An honest one passes the same certificate twice.
    fn certify(
        &mut self,
        meter: &mut Meter,
        format: Format,
        proposed: &[u8],
        shown: &[u8],
    ) -> Result<Vec<u8>, String>;
}

/// One stock signer, as a stand-in. It is no member of the group, and has a place of its own on the meter.
pub struct Single {
    signer: stock::Signer,
    approver: Approver,
    place: usize,
}

impl Single {
    /// It stores the seed of its key and the member list.
    pub fn new(meter: &mut Meter, list: &[u8], place: usize, seeds: Seeds) -> Single {
        let signer = stock::Signer::from_seed(stock::Set::MlDsa65, &seeds.get("root", 0, 0));
        meter.store(32 + list.len());
        Single { signer, approver: approver(list), place }
    }
}

impl Root for Single {
    fn public_key(&self) -> Vec<u8> {
        self.signer.public_key()
    }

    fn generated(&self) -> bool {
        false
    }

    fn certify(
        &mut self,
        meter: &mut Meter,
        format: Format,
        proposed: &[u8],
        shown: &[u8],
    ) -> Result<Vec<u8>, String> {
        let root = self.public_key();
        // The coordinator forms the string, as under each root. The credential takes the string that the root signed,
        // so that tests see what a changed message can get.
        format.propose(meter, &self.approver, &root, proposed)?;
        let moves = meter.round_by_value(&[self.place], vec![()], To::All(shown), |_, (), m| {
            let (ctx, string) = format.form(&self.approver, &root, m)?;
            Ok::<_, String>((string.clone(), self.signer.sign(&ctx, &string)))
        });
        let (string, signature) = all(moves).map_err(|e| format!("{e:?}"))?.remove(0);
        Ok(format.credential(meter, &root, &string, &signature))
    }
}

/// Rime in its masked form, whose first T parties sign.
pub struct Rime {
    group: rime::Group,
    parties: Vec<rime_run::Party>,
    approver: Approver,
    ids: Vec<usize>,
    seeds: Seeds,
    sessions: u64,
    /// The offers that the last Commit made for the next session, and their handles.
    next: Option<(Vec<rime::Offer>, Vec<Vec<u8>>)>,
    /// Whether the source of each party gives the same bytes for each handle.
    pub stuck: bool,
    /// The label of the bytes with which each party hedges its nonces.
    pub hedge: &'static str,
}

impl Rime {
    pub fn new(meter: &mut Meter, list: &[u8], t: usize, n: usize, seeds: Seeds) -> Result<Rime, String> {
        let (data, parties) = rime_run::keygen(meter, Suite::Masked65, false, t, n, seeds)?;
        // Key generation has counted the coordinator's load of the key.
        let group = rime::group(&parties[0].description, &data).unwrap();
        let (approver, ids) = (approver(list), (0..t).collect());
        let hedge = "root hedge";
        Ok(Rime { group, parties, approver, ids, seeds, sessions: 0, next: None, stuck: false, hedge })
    }

    /// One session, with a round of offers if none are held. None means that no attempt passed.
    fn session(
        &mut self,
        meter: &mut Meter,
        format: Format,
        asked: &(Vec<u8>, Vec<u8>),
        shown: &[u8],
    ) -> Result<Option<Vec<u8>>, String> {
        self.sessions += 1;
        let (group, ids, seeds, k) = (&self.group, &self.ids, self.seeds, self.sessions);
        let signer = |i: usize| self.parties[i].signer.as_ref().unwrap();
        let stuck = self.stuck;
        let handle = |label, i| if stuck { seeds.get("root stuck", i, 0) } else { seeds.get(label, i, k) };
        fn text<T, E: std::fmt::Debug>(r: Result<T, E>) -> Result<T, String> {
            r.map_err(|e| format!("{e:?}"))
        }
        let (offers, handles) = match self.next.take() {
            Some(held) => held,
            None => {
                let moves = meter.round_by_value(ids, vec![(); ids.len()], To::All(&[]), |i, (), _| {
                    Ok::<_, String>(signer(i).offer(&handle("root handle", i)))
                });
                text(all(moves))?.into_iter().unzip()
            }
        };
        let salts: Vec<[u8; 32]> = ids.iter().map(|&i| ct::open(seeds.get("root salt", i, k))).collect();
        let set = (1 << ids.len()) - 1;
        let (mut session, requests) =
            text(meter.coordinator(|| Session::begin(group, set, &handles, &salts)))?;
        let moves = meter.round_by_value(ids, offers, To::Each(&requests), |i, offer, m| {
            let q = signer(i).hedged(&offer, m, &seeds.get(self.hedge, i, k))?;
            let (c, next, value) =
                rime::unless_stuck(&q, signer(i).commit(offer, &q, &handle("root next", i)))?;
            Ok::<_, rime::Abort>(((c, next), value))
        });
        let (states, values): (Vec<_>, Vec<_>) = text(all(moves))?.into_iter().unzip();
        let (committed, offers): (Vec<_>, Vec<_>) = states.into_iter().unzip();
        self.next = Some((offers, text(meter.coordinator(|| session.committed(group, &values)))?));
        let requests = text(meter.coordinator(|| session.reveal(&asked.0, &asked.1)))?;
        let requests: Vec<_> = meter.coordinator(|| requests.iter().map(|r| [shown, r].concat()).collect());
        let moves = meter.round_by_value(ids, committed, To::Each(&requests), |i, committed, m| {
            let (certificate, request) = m.split_at(shown.len().min(m.len()));
            let request = text(signer(i).read_reveal(committed, request))?;
            let (ctx, string) = format.form(&self.approver, group.public_key(), certificate)?;
            text(signer(i).reveal(request, group.gid(), set, &ctx, &string))
        });
        let (revealed, values): (Vec<_>, Vec<_>) = text(all(moves))?.into_iter().unzip();
        let requests = match meter.coordinator(|| session.revealed(group, &values)) {
            Err(rime::Abort::Nobody) => return Ok(None),
            other => text(other)?,
        };
        let moves = meter.round_by_value(ids, revealed, To::Each(&requests), |i, revealed, m| {
            signer(i).sign(revealed, m).map(|value| ((), value))
        });
        let values: Vec<_> = text(all(moves))?.into_iter().map(|x| x.1).collect();
        text(meter.coordinator(|| session.signed(group, &values)))
    }
}

impl Root for Rime {
    fn public_key(&self) -> Vec<u8> {
        self.group.public_key().to_vec()
    }

    fn stock(&self) -> usize {
        size_of::<rime::Offer>()
    }

    fn certify(
        &mut self,
        meter: &mut Meter,
        format: Format,
        proposed: &[u8],
        shown: &[u8],
    ) -> Result<Vec<u8>, String> {
        let root = self.public_key();
        let asked = format.propose(meter, &self.approver, &root, proposed)?;
        loop {
            if let Some(signature) = self.session(meter, format, &asked, shown)? {
                stock::assert_verifies(&root, &asked.0, &asked.1, &signature);
                return Ok(format.credential(meter, &root, &asked.1, &signature));
            }
        }
    }
}

/// Majority Moulin with packed preprocessing where the committee allows it. Attempts that are left serve the next key.
pub struct Moulin {
    group: moulin_run::Group,
    key: GroupKey,
    approver: Approver,
    parties: Vec<u8>,
    packing: Option<[u8; 2]>,
    batch: Option<ReadyBatch>,
    attempts: u8,
    parallel: usize,
}

impl Moulin {
    /// A root that prepares batches of `attempts` and runs `parallel` of them side by side. The meter also counts the
    /// signature by which the key certifies its own report, on batches of four attempts side by side.
    pub fn new(
        meter: &mut Meter,
        list: &[u8],
        (t, n): (usize, usize),
        attempts: u8,
        parallel: usize,
        name: &str,
    ) -> Moulin {
        let mut group = moulin_run::Group::replayable(t as u8, n as u8, name);
        let reports = group.reported(meter);
        let mut plan = Plan::new(n, t, attempts as usize).expect("3 <= t <= n <= 128");
        let pick = plan.pick(&Vec::from_iter(1..=n as u8)).unwrap();
        let (parties, k, w) = plan.widen(&pick);
        let packing = (k > 1).then_some([k as u8, w as u8]);
        let random = |i| moulin_run::fixed(format!("{name}/certify/{i}"));
        let key = group.certify_on(meter, random, &reports, None, (&parties, packing));
        meter.signed();
        meter.store(group.lasting_bytes() + key.to_stored().len() + size_of::<Kept>());
        let approver = approver(list);
        Moulin { group, key, approver, parties, packing, batch: None, attempts, parallel }
    }
}

impl Root for Moulin {
    fn public_key(&self) -> Vec<u8> {
        self.key.public_key().as_bytes().to_vec()
    }

    fn left(&self) -> usize {
        self.batch.as_ref().map_or(0, ReadyBatch::attempts_left)
    }

    fn stock(&self) -> usize {
        let serves_later = self.parallel < self.attempts.into();
        if serves_later { moulin_run::batch_bytes(self.group.made.into()) } else { 0 }
    }

    fn certify(
        &mut self,
        meter: &mut Meter,
        format: Format,
        proposed: &[u8],
        shown: &[u8],
    ) -> Result<Vec<u8>, String> {
        let (root, key, group) = (self.public_key(), &self.key, &mut self.group);
        let kept = Kept::new(group.committee.hash(), *key.key_hash(), group.committee.title());
        let ids: Vec<usize> = self.parties.iter().map(|&i| i as usize - 1).collect();
        let approvals = meter.deliver(&ids, &mut group.nodes, To::All(shown), |_, node, m| {
            let (ctx, string) = format.form(&self.approver, &root, m)?;
            node.signer
                .approve(key, &kept, &Message::new(&ctx, &string).unwrap())
                .map_err(|e| format!("{e:?}"))
        });
        all(approvals).map_err(|e| format!("{e:?}"))?;
        let (ctx, string) = format.propose(meter, &self.approver, &root, proposed)?;
        let (message, tap) = (Message::new(&ctx, &string).unwrap(), &mut moulin_run::Honest);
        loop {
            let mut batch = match self.batch.take() {
                Some(batch) if batch.attempts_left() > 0 => batch,
                _ => {
                    group.drop_batch();
                    let batch = group.preprocess(meter, key, &self.parties, self.attempts, self.packing, tap);
                    batch.map_err(|e| format!("{e:?}"))?
                }
            };
            let made = self.parallel.min(batch.attempts_left());
            let signatures =
                group.sign(meter, &mut batch, made, &message, tap).map_err(|e| format!("{e:?}"))?;
            self.batch = Some(batch);
            if let Some(signature) = signatures.first() {
                stock::assert_verifies(&root, &ctx, &string, signature.as_bytes());
                return Ok(format.credential(meter, &root, &string, signature.as_bytes()));
            }
        }
    }
}

/// Shows the certificate to the approvers of these parties, and gives the proposed string if each of them formed it.
/// The three roots below are driven under the empty context, so they take the X.509 format alone.
fn approved(
    meter: &mut Meter,
    ids: &[usize],
    approver: &Approver,
    root: &[u8],
    proposed: &[u8],
    shown: &[u8],
) -> Result<Vec<u8>, String> {
    let string = Format::X509.propose(meter, approver, root, proposed)?.1;
    let formed = meter.deliver_by_value(ids, vec![(); ids.len()], To::All(shown), |_, (), m| {
        let own = Format::X509.form(approver, root, m)?.1;
        if own == string { Ok(()) } else { Err("not approved".to_string()) }
    });
    all(formed).map_err(|e| format!("{e:?}"))?;
    Ok(string)
}

/// Gyre, in batches of eight attempts.
pub struct Gyre {
    net: gyre_run::Net,
    group: gyre_run::Group,
    task: gyre::task::Task,
    batch: Option<gyre::coordinator::Coordinator>,
    approver: Approver,
}

impl Gyre {
    pub fn new(meter: &mut Meter, list: &[u8], t: usize, n: usize, seeds: Seeds) -> Gyre {
        let mut net = gyre_run::Net::new(n, seeds);
        net.renews = true;
        let mut group = net.group(&(0..n).collect::<Vec<_>>(), t, ((t - 1) / 2).min(n - t));
        let sharing = net.keygen(meter, &mut group).unwrap();
        let task = gyre_run::Net::task(&group, gyre::task::Kind::Sign, Some(&sharing), 8, 1);
        Gyre { net, group, task, batch: None, approver: approver(list) }
    }
}

impl Root for Gyre {
    fn public_key(&self) -> Vec<u8> {
        self.task.sharing.as_ref().unwrap().key.encoded().to_vec()
    }

    fn left(&self) -> usize {
        self.batch.as_ref().map_or(0, |batch| batch.attempts_left())
    }

    fn stock(&self) -> usize {
        gyre_run::pool(self.group.form, 8)
    }

    fn certify(
        &mut self,
        meter: &mut Meter,
        _: Format,
        proposed: &[u8],
        shown: &[u8],
    ) -> Result<Vec<u8>, String> {
        let root = self.public_key();
        let string = approved(meter, &self.group.places, &self.approver, &root, proposed, shown)?;
        loop {
            if self.left() == 0 {
                self.batch = Some(self.net.prepare(meter, &mut self.group, &self.task).ok_or("no batch")?);
            }
            let batch = self.batch.as_mut().unwrap();
            if let Some(signature) = self.net.sign(meter, &mut self.group, batch, &string) {
                stock::assert_verifies(&root, b"", &string, &signature);
                return Ok(Format::X509.credential(meter, &root, &string, &signature));
            }
        }
    }
}

/// Graupel on a dealt key.
pub struct Graupel<E: Engine> {
    dealt: graupel::dealer::Dealt,
    table: Table<E>,
    signers: Vec<u8>,
    batch: Option<(graupel_run::Prepared<E>, u8)>,
    approver: Approver,
    seeds: Seeds,
    batches: u64,
}

impl Graupel<Clear> {
    /// On the engine in the clear, which gives the messages of the homomorphic engine and not its time.
    pub fn clear(meter: &mut Meter, list: &[u8], t: usize, n: usize, seeds: Seeds) -> Self {
        let dealt =
            graupel::dealer::deal_with(t as u8, n as u8, &seeds.get("root", 0, 0), &mut |secrets, table| {
                table.extend_from_slice(&graupel_run::clear::part(secrets))
            });
        let table = Table::load_with(&dealt.table, Clear::load).unwrap();
        Graupel::on(meter, dealt, table, list, t, seeds)
    }
}

impl<E: Engine> Graupel<E> {
    fn on(
        meter: &mut Meter,
        dealt: graupel::dealer::Dealt,
        table: Table<E>,
        list: &[u8],
        t: usize,
        seeds: Seeds,
    ) -> Self {
        meter.store(dealt.shares[0].sealed().len());
        let (signers, approver) = ((1..=t as u8).collect(), approver(list));
        Graupel { dealt, table, signers, batch: None, approver, seeds, batches: 0 }
    }

    /// The length of the public table, which each party stores.
    pub fn table_bytes(&self) -> usize {
        self.dealt.table.len()
    }
}

impl<E: Engine + Sync> Root for Graupel<E>
where
    E::Block: Send,
    E::Attempt: Send + Sync,
{
    fn public_key(&self) -> Vec<u8> {
        self.dealt.group.public_key.to_vec()
    }

    fn generated(&self) -> bool {
        false
    }

    fn left(&self) -> usize {
        self.batch.as_ref().map_or(0, |batch| graupel_fhe::ATTEMPTS - batch.1 as usize)
    }

    fn certify(
        &mut self,
        meter: &mut Meter,
        _: Format,
        proposed: &[u8],
        shown: &[u8],
    ) -> Result<Vec<u8>, String> {
        let (root, ids) = (self.public_key(), (0..self.signers.len()).collect::<Vec<_>>());
        let string = approved(meter, &ids, &self.approver, &root, proposed, shown)?;
        loop {
            if self.left() == 0 {
                self.batches += 1;
                let (dealt, table) = (&self.dealt, &self.table);
                let batch =
                    graupel_run::prepare(meter, dealt, table, &self.signers, 1, self.seeds, self.batches)?;
                self.batch = Some((batch, 0));
            }
            let (batch, attempt) = self.batch.take().unwrap();
            let (batch, signature) =
                graupel_run::session(meter, &self.table, &self.signers, batch, attempt, &string)?;
            self.batch = Some((batch, attempt + 1));
            if let Some(signature) = signature {
                stock::assert_verifies(&root, b"", &string, &signature);
                return Ok(Format::X509.credential(meter, &root, &string, &signature));
            }
        }
    }
}

/// Unaided Moulin in batches of four attempts, which run side by side. The first T parties sign.
pub struct MoulinUnaided {
    crs: moulin_unaided::Crs,
    group: moulin_unaided_run::Group,
    signers: Vec<u8>,
    approver: Approver,
    seeds: Seeds,
    batches: u64,
}

impl MoulinUnaided {
    /// The meter also counts the reference string for batches, and the key file, for which a verifier asks.
    pub fn new(meter: &mut Meter, list: &[u8], t: usize, n: usize, seeds: Seeds) -> MoulinUnaided {
        let group = moulin_unaided_run::key::<Lattice>(meter, (t, n), 0, seeds).unwrap();
        let signers = Vec::from_iter(1..=t as u8);
        let expand = || moulin_unaided_run::string(&group.committee, &group.key, &signers, 4);
        let crs = moulin_unaided_run::expanded(meter, &Vec::from_iter(0..t), expand).unwrap().0;
        let mut root = MoulinUnaided { crs, group, signers, approver: approver(list), seeds, batches: 0 };
        let file = root.sign(meter, None).unwrap();
        let (key, committee) = (&root.group.key, &root.group.committee);
        let kept = meter.deliver_by_value(&Vec::from_iter(0..n), vec![(); n], To::All(&file), |_, (), m| {
            key.accepts_key_file(&committee.hash(), committee.order(), &key.name, m).then_some(()).ok_or(())
        });
        all(kept).expect("the key file verifies");
        meter.signed();
        root
    }

    /// The reference string, which each signer keeps in memory for all later keys.
    pub fn string(self) -> moulin_unaided::Crs {
        self.crs
    }

    /// Signs the string, or else the key file, on fresh batches until an attempt passes.
    fn sign(&mut self, meter: &mut Meter, string: Option<&[u8]>) -> Result<Vec<u8>, String> {
        loop {
            self.batches += 1;
            let (crs, group, seeds, base) = (&self.crs, &self.group, self.seeds, 16 * self.batches);
            let batch = |k| {
                moulin_unaided_run::batch_on::<Lattice>(meter, crs, group, &self.signers, 4, seeds, base + k)
            };
            let mut ready = moulin_unaided_run::lucky(batch).map_err(|e| format!("{e:?}"))?;
            let attempts = ready.coordinator.left();
            let signed = match string {
                Some(string) => moulin_unaided_run::sign(meter, &mut ready, &attempts, string),
                None => moulin_unaided_run::sign_key_file(meter, &mut ready, group, &attempts),
            };
            if let Some(signature) = signed.map_err(|e| format!("{e:?}"))?.into_iter().next() {
                return Ok(signature);
            }
        }
    }
}

impl Root for MoulinUnaided {
    fn public_key(&self) -> Vec<u8> {
        self.group.key.public_key().to_vec()
    }

    fn certify(
        &mut self,
        meter: &mut Meter,
        _: Format,
        proposed: &[u8],
        shown: &[u8],
    ) -> Result<Vec<u8>, String> {
        let (root, ids) = (self.public_key(), Vec::from_iter(0..self.signers.len()));
        let string = approved(meter, &ids, &self.approver, &root, proposed, shown)?;
        let signature = self.sign(meter, Some(&string))?;
        stock::assert_verifies(&root, b"", &string, &signature);
        Ok(Format::X509.credential(meter, &root, &string, &signature))
    }
}

/// The purpose 1.3.6.1.5.5.7.3.36.
pub const DOCUMENT_SIGNING: [u8; 8] = [0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 36];

/// The verdict of a stock X.509 validator on a certificate under the root at a time, and on a signature under it.
pub fn validates(root: &[u8], certificate: &[u8], now: u64, message: &[u8], signature: &[u8]) -> bool {
    use rustls_pki_types::{CertificateDer, UnixTime};
    use webpki::aws_lc_rs::ML_DSA_65;
    let (top, leaf) = (CertificateDer::from(anchor(root).certificate()), CertificateDer::from(certificate));
    let anchors = [webpki::anchor_from_trusted_cert(&top).unwrap()];
    let Ok(leaf) = webpki::EndEntityCert::try_from(&leaf) else { return false };
    let now = UnixTime::since_unix_epoch(std::time::Duration::from_secs(now));
    let usage = webpki::KeyUsage::required(&DOCUMENT_SIGNING);
    leaf.verify_for_usage(&[ML_DSA_65], &anchors, &[], now, usage, None, None).is_ok()
        && leaf.verify_signature(ML_DSA_65, message, signature).is_ok()
}
