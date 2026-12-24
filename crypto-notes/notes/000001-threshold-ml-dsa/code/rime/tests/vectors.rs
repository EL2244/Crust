//! The whole runs that the Python reference recorded in vectors/transcripts.jsonl, replayed message by message. The
//! single functions of vectors/functions.jsonl are replayed by the crate's own tests.
mod json;

use json::{Json, digest, shake};
use rime::shaped::ShapedSigner;
use rime::{
    Abort, Batch, ClearCoordinator, ClearGroup, ClearSigner, Form, Group, Judged, KeyGen, Next, Offer,
    OpenCoordinator, OpenSigner, Options, Relay, Session, Signer, Suite,
};
use std::collections::HashMap;

/// What a session leaves: the next offers and handles, and a signature if it made one.
type Ended = (Vec<Offer>, Vec<Vec<u8>>, Option<Vec<u8>>);

/// A key: the parties' seeds, the description and the recovery data.
struct Key {
    seeds: Vec<[u8; 32]>,
    description: Vec<u8>,
    data: Vec<u8>,
}

impl Key {
    fn recover(&self, i: u16) -> Result<Signer, Abort> {
        Signer::recover(&self.seeds[usize::from(i) - 1], &self.description, &self.data)
    }
}

/// The fresh bytes of a run, and the log of its messages.
struct World {
    seed: Vec<u8>,
    log: Vec<(String, Vec<u8>)>,
    handles: HashMap<u16, usize>,
    /// The signer that answers first under the option of wanted attempts, or 0.
    local: u16,
}

/// The values of two signers in their order, where own is the place of the first given.
fn order(own: usize, mine: Vec<u8>, theirs: &[u8]) -> Vec<Vec<u8>> {
    if own == 0 { vec![mine, theirs.to_vec()] } else { vec![theirs.to_vec(), mine] }
}

/// The list of all parties, with the signers first.
fn list(g: &Group, signers: &[u16]) -> Vec<u16> {
    signers.iter().copied().chain((1..=g.row().parties()).filter(|i| !signers.contains(i))).collect()
}
/// The handles that end the last replies, as replies to Offer requests. The recorded runs keep their signers and drop
/// some sessions, so each later session takes a new coordinator.
fn again(g: &Group, parties: &[u16], requests: &[Vec<u8>], last: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let one = |((i, request), reply): ((&u16, &Vec<u8>), &Vec<u8>)| {
        let mut input = [&b"rime/keygen/reply"[..], &[0; 47]].concat();
        for part in [&g.gid()[..], &i.to_le_bytes(), &[1, 0], request] {
            input.extend((part.len() as u64).to_le_bytes());
            input.extend(part);
        }
        [&shake(&input, 64), &reply[reply.len() - 64..]].concat()
    };
    parties.iter().zip(requests).zip(last).map(one).collect()
}

impl World {
    fn fresh<const N: usize>(&self, label: &str) -> [u8; N] {
        shake(&[&self.seed, label.as_bytes()].concat(), N).try_into().unwrap()
    }
    fn note(&mut self, step: &str, parties: &[u16], messages: &[Vec<u8>]) {
        self.log.extend(parties.iter().zip(messages).map(|(i, b)| (format!("{step}/{i}"), b.clone())));
    }
    fn handle(&mut self, i: u16) -> [u8; 48] {
        let m = *self.handles.entry(i).and_modify(|m| *m += 1).or_insert(0);
        self.fresh(&format!("handle/{i}/{m}"))
    }

    /// The parties' seeds, the description and the recovery data.
    fn make_key(&mut self, byte: u8, attempts: u16, t: u8, n: u16) -> Result<Key, Abort> {
        let all: Vec<u16> = (1..=n).collect();
        let seeds: Vec<[u8; 32]> = all.iter().map(|i| self.fresh(&format!("identity/{i}"))).collect();
        let keys = seeds.iter().map(rime::identity_key).collect::<Result<Vec<_>, _>>()?;
        let options = Options { bound: byte >= 128, wanted: byte % 128 >= 64, attempts };
        let description = rime::describe_with(Suite::of(byte % 32).unwrap(), options, t, b"test", &keys);
        let mut relay = Relay::new(&description)?;
        let (mut runs, mut messages) = (vec![], vec![]);
        for (i, seed) in all.iter().zip(&seeds) {
            let (run, message) = KeyGen::start(seed, &description, &self.fresh(&format!("run/{i}")))?;
            runs.push(run);
            messages.push(message);
        }
        for k in 1..=4 {
            self.note(&format!("keygen/{k}/party"), &all, &messages);
            let replies = relay.round(&messages)?;
            self.note(&format!("keygen/{k}/reply"), &all, &replies);
            messages.clear();
            for (run, reply) in std::mem::take(&mut runs).into_iter().zip(&replies) {
                match run.reply(reply)? {
                    Next::Round(run, message) => {
                        runs.push(*run);
                        messages.push(message);
                    }
                    Next::Certified(message) => messages.push(message),
                }
            }
        }
        self.note("keygen/certify", &all, &messages);
        let data = relay.finish(&messages)?;
        self.log.push(("recovery-data".into(), data.clone()));
        Ok(Key { seeds, description, data })
    }

    /// The acknowledgements of all parties, and the confirmed data.
    fn confirm(&mut self, k: &Key) -> Result<Vec<u8>, Abort> {
        let (all, mut acks): (Vec<u16>, _) = ((1..=k.seeds.len() as u16).collect(), vec![]);
        for &i in &all {
            acks.push(k.recover(i)?.acknowledge(&self.fresh(&format!("ack/{i}")))?);
        }
        self.note("ack", &all, &acks);
        let confirmed = rime::confirm(&k.description, &k.data, &acks)?;
        self.log.push(("confirmed-record".into(), confirmed.clone()));
        Ok(confirmed)
    }

    /// Party p on a new device.
    fn repair(&mut self, k: &Key, confirmed: &[u8], p: u16, helpers: &[u16]) -> Result<Signer, Abort> {
        let seed = self.fresh(&format!("repair/{p}"));
        let (gid, ek) = rime::repair_key(&seed, &k.description, confirmed, p)?;
        self.log.push(("repair/key".into(), ek.clone()));
        let mut parcels = vec![];
        for &j in helpers {
            parcels.push(k.recover(j)?.repair_parcel(&gid, p, &ek)?);
        }
        self.note("repair/parcel", helpers, &parcels);
        let boxed = Signer::take_parcels(&seed, &k.description, &k.data, &gid, p, &parcels)?;
        self.log.push(("repair/box".into(), boxed.clone()));
        Signer::recover_repaired(&seed, &k.description, &k.data, p, &boxed)
    }

    /// One round: the requests, a step of each signer on its state, and the values.
    fn round<P, Q>(
        &mut self,
        step: &str,
        signers: &[Signer],
        states: Vec<P>,
        requests: &[Vec<u8>],
        mut call: impl FnMut(&mut Self, &Signer, P, &[u8]) -> Result<(Q, Vec<u8>), Abort>,
    ) -> Result<(Vec<Q>, Vec<Vec<u8>>), Abort> {
        let parties: Vec<u16> = signers.iter().map(Signer::party).collect();
        self.note(&format!("{step}/request"), &parties, requests);
        let (mut next, mut values) = (vec![], vec![]);
        for ((x, state), request) in signers.iter().zip(states).zip(requests) {
            let (state, value) = call(self, x, state, request)?;
            next.push(state);
            values.push(value);
        }
        self.note(&format!("{step}/value"), &parties, &values);
        Ok((next, values))
    }

    /// Session s of a one-round form: the next offers and handles, and the signature if there is one.
    fn once(
        &mut self,
        s: usize,
        g: &Group,
        signers: &[Signer],
        offers: Vec<Offer>,
        handles: &[Vec<u8>],
        salts: &[[u8; 32]],
        ctx: &[u8],
        msg: &[u8],
    ) -> Result<Ended, Abort> {
        let set = signers.iter().map(|x| 1 << (x.party() - 1)).sum();
        let (batch, requests) = Batch::begin(g, set, handles, salts)?;
        let (both, values) =
            self.round(&format!("{s}/commit"), signers, offers, &requests, |w, x, o, r| {
                let (d, o, value) = x.commit_once(o, r, &w.handle(x.party()))?;
                Ok(((d, o), value))
            })?;
        let (drawn, offers): (Vec<_>, Vec<_>) = both.into_iter().unzip();
        let (listed, handles) = batch.committed(g, &values)?;
        if g.row().form() == Form::Plain {
            let (signing, requests) = listed.sign_plain(g, &self.fresh(&format!("search/{s}")), ctx, msg)?;
            let (_, values) = self.round(&format!("{s}/sign"), signers, drawn, &requests, |_, x, d, r| {
                Ok(((), x.sign_once(x.ask_plain(d, r)?, x.group().gid(), set, ctx, msg)?))
            })?;
            return Ok((offers, handles, signing.signed(g, &values)?));
        }
        let (bound, values) =
            self.round(&format!("{s}/bind"), signers, drawn, &listed.bind(), |_, x, d, r| x.bind(d, r))?;
        let (signing, requests) = match listed.bound(g, &values)?.sign(g, ctx, msg) {
            Ok(done) => done,
            Err(e) => return Err(e.abort),
        };
        let (_, values) = self.round(&format!("{s}/sign"), signers, bound, &requests, |_, x, b, r| {
            Ok(((), x.sign_once(x.ask(b, r)?, x.group().gid(), set, ctx, msg)?))
        })?;
        Ok((offers, handles, signing.signed(g, &values)?))
    }

    /// Sessions of the open form until one signs.
    fn open(
        &mut self,
        k: &Key,
        parties: &[u16],
        ctx: &[u8],
        msg: &[u8],
        host: u16,
    ) -> Result<Vec<u8>, Abort> {
        let (g, set) = (&rime::group(&k.description, &k.data)?, parties.iter().map(|i| 1 << (i - 1)).sum());
        let each = parties
            .iter()
            .map(|&i| OpenSigner::recover(&k.seeds[usize::from(i) - 1], &k.description, &k.data));
        let xs = each.collect::<Result<Vec<_>, _>>()?;
        let names: Vec<[u8; 32]> = parties.iter().map(|i| self.fresh(&format!("name/{i}"))).collect();
        let (mut offers, mut last) = (vec![], vec![]);
        for s in 0..64 {
            let mut co = OpenCoordinator::new(g, &list(g, parties))?;
            let requests = co.offer(g, &names)?;
            if s == 0 {
                (offers, last) =
                    self.step("offer", parties, vec![(); xs.len()], &requests, |w, m, (), r| {
                        xs[m].offer(r, &w.handle(parties[m]))
                    })?;
            }
            let salts: Vec<[u8; 32]> = parties.iter().map(|i| self.fresh(&format!("salt/{i}/{s}"))).collect();
            let requests = co.begin(g, &again(g, parties, &requests, &last), &salts)?;
            let both: Vec<_>;
            (both, last) = self.step(&format!("{s}/commit"), parties, offers, &requests, |w, m, o, r| {
                xs[m].commit(o, r, &w.handle(parties[m])).map(|(c, o, value)| ((c, o), value))
            })?;
            let mut committed: Vec<_>;
            (committed, offers) = both.into_iter().unzip();
            co.committed(g, &last)?;
            let requests = co.reveal(g, ctx, msg, &self.fresh(&format!("pick/{s}")))?;
            let values = if host != 0 {
                let own = usize::from(parties[0] != host);
                let (near, far, c) = (&xs[own], &xs[1 - own], committed.remove(own));
                let (revealed, early) =
                    near.reveal(near.read_reveal(c, &requests[own])?, g.gid(), set, ctx, msg)?;
                let request = co.request_pair(g, near.party(), &early)?;
                self.log.push((format!("{s}/both/request/{}", far.party()), request.clone()));
                let q = far.read_pair(committed.remove(0), &request)?;
                let reply = far.reveal_and_sign(q, g.gid(), set, ctx, msg)?;
                self.log.push((format!("{s}/both/value/{}", far.party()), reply.clone()));
                let requests = co.revealed(g, &order(own, vec![], &reply))?;
                order(own, near.sign(revealed, &requests[own])?, &[])
            } else {
                let (revealed, values) =
                    self.step(&format!("{s}/reveal"), parties, committed, &requests, |_, m, c, r| {
                        xs[m].reveal(xs[m].read_reveal(c, r)?, g.gid(), set, ctx, msg)
                    })?;
                let requests = co.revealed(g, &values)?;
                self.step(&format!("{s}/sign"), parties, revealed, &requests, |_, m, p, r| {
                    Ok(((), xs[m].sign(p, r)?))
                })?
                .1
            };
            if let Some(signature) = co.signed(g, &values)? {
                return Ok(signature);
            }
        }
        Err(Abort::Nobody)
    }

    /// Sessions until one signs. host names the signer beside the coordinator in the order for two signers, or is 0.
    fn sign(
        &mut self,
        g: &Group,
        signers: &[Signer],
        ctx: &[u8],
        msg: &[u8],
        host: u16,
    ) -> Result<Vec<u8>, Abort> {
        let parties: Vec<u16> = signers.iter().map(Signer::party).collect();
        let set = parties.iter().map(|i| 1 << (i - 1)).sum();
        let (mut offers, mut handles): (Vec<_>, Vec<_>) =
            signers.iter().map(|x| x.offer(&self.handle(x.party()))).unzip();
        self.note("offer", &parties, &handles);
        for s in 0..64 {
            let salts: Vec<[u8; 32]> = parties.iter().map(|i| self.fresh(&format!("salt/{i}/{s}"))).collect();
            if matches!(g.row().form(), Form::Stamped | Form::Plain) {
                let made;
                (offers, handles, made) = self.once(s, g, signers, offers, &handles, &salts, ctx, msg)?;
                match made {
                    Some(signature) => return Ok(signature),
                    None => continue,
                }
            }
            let (mut session, requests) = Session::begin(g, set, &handles, &salts)?;
            let (both, values) =
                self.round(&format!("{s}/commit"), signers, offers, &requests, |w, x, o, r| {
                    let (c, o, value) = x.commit(o, r, &w.handle(x.party()))?;
                    Ok(((c, o), value))
                })?;
            let mut committed: Vec<_>;
            (committed, offers) = both.into_iter().unzip();
            handles = session.committed(g, &values)?;
            let requests = session.reveal(ctx, msg)?;
            let own = usize::from(parties[0] != host);
            let made = if let Some(at) = parties.iter().position(|&i| i == self.local) {
                let (mut revealed, values) =
                    self.round(&format!("{s}/reveal"), signers, committed, &requests, |_, x, c, r| {
                        x.reveal(x.read_reveal(c, r)?, x.group().gid(), set, ctx, msg)
                    })?;
                let request = session.revealed_first(g, &values, self.local)?;
                self.log.push((format!("{s}/sign/request/{}", self.local), request.clone()));
                let (first, picks) = signers[at].sign_wanted(revealed.remove(at), &request)?;
                self.log.push((format!("{s}/sign/value/{}", self.local), first.clone()));
                let Some(requests) = session.follow(g, &first, picks)? else { continue };
                let others: Vec<u16> = parties.iter().copied().filter(|&i| i != self.local).collect();
                self.note(&format!("{s}/sign/request"), &others, &requests);
                let (mut values, remote) = (vec![], signers.iter().filter(|x| others.contains(&x.party())));
                for ((x, r), request) in remote.zip(revealed).zip(&requests) {
                    values.push(x.sign_wanted(r, request)?.0);
                }
                self.note(&format!("{s}/sign/value"), &others, &values);
                values.insert(at, first);
                session.signed(g, &values)?
            } else if host != 0 {
                let (near, far, c) = (&signers[own], &signers[1 - own], committed.remove(own));
                let (revealed, early) =
                    near.reveal(near.read_reveal(c, &requests[own])?, near.group().gid(), set, ctx, msg)?;
                let request = session.pair_request(g, near.party(), &requests[1 - own], &early)?;
                self.log.push((format!("{s}/both/request/{}", far.party()), request.clone()));
                let (q, other) = far.read_pair(committed.remove(0), &request)?;
                let (state, reply) = match g.row().form() {
                    Form::Masked => (None, far.reveal_and_sign(q, far.group().gid(), set, ctx, msg, &other)?),
                    _ => far
                        .reveal_and_flag(q, far.group().gid(), set, ctx, msg, &other)
                        .map(|(state, reply)| (Some(state), reply))?,
                };
                self.log.push((format!("{s}/both/value/{}", far.party()), reply.clone()));
                let (second, third) = session.split_reply(far.party(), &reply)?;
                let requests = session.revealed(g, &order(own, early, &second))?;
                if let Some(theirs) = state {
                    let (mine, bits) = near.flag(revealed, &requests[own])?;
                    let Some(requests) = session.flagged(g, &order(own, bits, &third))? else { continue };
                    let flagged = if own == 0 { vec![mine, theirs] } else { vec![theirs, mine] };
                    let (_, values) =
                        self.round(&format!("{s}/respond"), signers, flagged, &requests, |_, x, p, r| {
                            Ok(((), x.respond_to(p, r)?))
                        })?;
                    session.responded(g, &values)?
                } else {
                    session.signed(g, &order(own, near.sign(revealed, &requests[own])?, &third))?
                }
            } else {
                let (revealed, values) =
                    self.round(&format!("{s}/reveal"), signers, committed, &requests, |_, x, c, r| {
                        x.reveal(x.read_reveal(c, r)?, x.group().gid(), set, ctx, msg)
                    })?;
                let requests = session.revealed(g, &values)?;
                let third = format!("{s}/sign");
                if g.row().form() == Form::Masked {
                    let (_, values) = self
                        .round(&third, signers, revealed, &requests, |_, x, p, r| Ok(((), x.sign(p, r)?)))?;
                    session.signed(g, &values)?
                } else {
                    let (flagged, values) =
                        self.round(&third, signers, revealed, &requests, |_, x, p, r| x.flag(p, r))?;
                    let Some(requests) = session.flagged(g, &values)? else { continue };
                    let (_, values) =
                        self.round(&format!("{s}/respond"), signers, flagged, &requests, |_, x, p, r| {
                            Ok(((), x.respond_to(p, r)?))
                        })?;
                    session.responded(g, &values)?
                }
            };
            if let Some(signature) = made {
                return Ok(signature);
            }
        }
        Err(Abort::Nobody)
    }

    /// The clear form: sessions in one mode until one signs. The first sessions end after Reveal with Attest at the
    /// first two signers, one for each cell in attest.
    fn clear(&mut self, k: &Key, parties: &[u16], line: &Json) -> Result<Vec<u8>, Abort> {
        let (ctx, msg, mode) =
            (line.at("ctx").bytes(), line.at("msg").bytes(), line.at("mode").number() as u8);
        let attest = line.get("attest").map_or(vec![], Json::numbers);
        let (c, set) =
            (ClearGroup::new(&k.description, &k.data)?, parties.iter().map(|i| 1 << (i - 1)).sum());
        let each = parties
            .iter()
            .map(|&i| ClearSigner::recover(&k.seeds[usize::from(i) - 1], &k.description, &k.data));
        let xs = each.collect::<Result<Vec<_>, _>>()?;
        let names: Vec<[u8; 32]> = parties.iter().map(|i| self.fresh(&format!("name/{i}"))).collect();
        let (g, mut offers, mut last) = (c.group(), vec![], vec![]);
        for s in 0..64 {
            let mut co = ClearCoordinator::new(&c, &list(g, parties))?;
            let requests = co.offer(&c, mode, &names)?;
            if s == 0 {
                (offers, last) =
                    self.step("offer", parties, vec![(); xs.len()], &requests, |w, m, (), r| {
                        xs[m].offer(r, &w.handle(parties[m]))
                    })?;
            }
            let salts: Vec<[u8; 32]> = parties.iter().map(|i| self.fresh(&format!("salt/{i}/{s}"))).collect();
            let used = co.begin(&c, &again(g, parties, &requests, &last), &salts, mode)?;
            let (both, committed): (Vec<_>, Vec<_>);
            (both, last) = self.step(&format!("{s}/commit"), parties, offers, &used, |w, m, o, r| {
                xs[m].commit(o, r, &w.handle(parties[m])).map(|(c, o, value)| ((c, o), value))
            })?;
            (committed, offers) = both.into_iter().unzip();
            co.committed(&c, &last)?;
            let requests = co.reveal(&c, &ctx, &msg, &self.fresh(&format!("pick/{s}")))?;
            let (revealed, values) =
                self.step(&format!("{s}/reveal"), parties, committed, &requests, |_, m, c, r| {
                    xs[m].reveal(xs[m].read_reveal(c, r)?, g.gid(), set, &ctx, &msg)
                })?;
            if let Some(&cell) = attest.get(s) {
                let requests =
                    [0, 1].map(|e| [&used[e][..64], &parties[1 - e].to_le_bytes(), &[cell as u8]].concat());
                self.step(&format!("{s}/attest"), &parties[..2], revealed, &requests, |w, m, p, r| {
                    xs[m].attest(p.close(), r, &w.fresh(&format!("attest/{}/{s}", parties[m])))
                })?;
                continue;
            }
            let Judged::Passed(requests) = co.revealed(&c, &values)? else { return Err(Abort::Nobody) };
            let (mut records, values) =
                self.step(&format!("{s}/sign"), parties, revealed, &requests, |_, m, p, r| {
                    let (record, value) = xs[m].sign(p, r);
                    Ok((record, value?))
                })?;
            let Judged::Passed(mut sig) = co.signed(&c, &values)? else { return Err(Abort::Nobody) };
            for name in ["respond", "again"] {
                if let Some(requests) = co.want() {
                    let values;
                    (records, values) =
                        self.step(&format!("{s}/{name}"), parties, records, &requests, |_, m, p, r| {
                            let (record, value) = xs[m].respond(p, r);
                            Ok((record, value?))
                        })?;
                    sig = co.responded(&c, &values)?;
                }
            }
            if let Some(sig) = sig {
                return Ok(sig);
            }
        }
        Err(Abort::Nobody)
    }
    /// One round of the open or the clear form. The call takes the place of the signer.
    fn step<P, Q>(
        &mut self,
        name: &str,
        parties: &[u16],
        states: Vec<P>,
        requests: &[Vec<u8>],
        call: impl Fn(&mut Self, usize, P, &[u8]) -> Result<(Q, Vec<u8>), Abort>,
    ) -> Result<(Vec<Q>, Vec<Vec<u8>>), Abort> {
        self.note(&format!("{name}/request"), parties, requests);
        let each = states.into_iter().zip(requests).enumerate().map(|(m, (p, r))| call(self, m, p, r));
        let (next, values): (Vec<_>, Vec<_>) = each.collect::<Result<Vec<_>, _>>()?.into_iter().unzip();
        self.note(&format!("{name}/value"), parties, &values);
        Ok((next, values))
    }

    /// One round of shaped nonces.
    fn shaped_round<P, Q>(
        &mut self,
        name: &str,
        xs: &[ShapedSigner],
        states: Vec<P>,
        requests: &[Vec<u8>],
        call: impl Fn(&mut Self, &ShapedSigner, P, &[u8]) -> Result<(Q, Vec<u8>), Abort>,
    ) -> Result<(Vec<Q>, Vec<Vec<u8>>), Abort> {
        let parties: Vec<u16> = xs.iter().map(ShapedSigner::party).collect();
        self.note(&format!("{name}/request"), &parties, requests);
        let each = xs.iter().zip(states).zip(requests).map(|((x, p), r)| call(self, x, p, r));
        let (next, values): (Vec<_>, Vec<_>) = each.collect::<Result<Vec<_>, _>>()?.into_iter().unzip();
        self.note(&format!("{name}/value"), &parties, &values);
        Ok((next, values))
    }

    /// Sessions of shaped nonces until one signs, with host as in sign.
    fn shaped(
        &mut self,
        k: &Key,
        parties: &[u16],
        ctx: &[u8],
        msg: &[u8],
        host: u16,
    ) -> Result<Vec<u8>, Abort> {
        let g = rime::group(&k.description, &k.data)?;
        let set = parties.iter().map(|i| 1 << (i - 1)).sum();
        let each = parties
            .iter()
            .map(|&i| ShapedSigner::recover(&k.seeds[usize::from(i) - 1], &k.description, &k.data));
        let xs = each.collect::<Result<Vec<_>, _>>()?;
        let (mut offers, mut handles): (Vec<_>, Vec<_>) =
            xs.iter().map(|x| x.offer(&self.handle(x.party()))).unzip();
        self.note("offer", parties, &handles);
        for s in 0..64 {
            let salts: Vec<[u8; 32]> = parties.iter().map(|i| self.fresh(&format!("salt/{i}/{s}"))).collect();
            let (mut session, requests) = Session::begin(&g, set, &handles, &salts)?;
            let (both, values) =
                self.shaped_round(&format!("{s}/commit"), &xs, offers, &requests, |w, x, o, r| {
                    let (c, o, value) = x.commit(o, r, &w.handle(x.party()))?;
                    Ok(((c, o), value))
                })?;
            let mut committed: Vec<_>;
            (committed, offers) = both.into_iter().unzip();
            handles = session.committed(&g, &values)?;
            let requests = session.reveal(ctx, msg)?;
            if host != 0 {
                let own = usize::from(parties[0] != host);
                let (near, far, c) = (&xs[own], &xs[1 - own], committed.remove(own));
                let (revealed, early) =
                    near.reveal(near.read_reveal(c, &requests[own])?, g.gid(), set, ctx, msg)?;
                let request = session.pair_request(&g, host, &requests[1 - own], &early)?;
                self.log.push((format!("{s}/both/request/{}", far.party()), request.clone()));
                let (q, other) = far.read_pair(committed.remove(0), &request)?;
                let (state, reply) = match g.row().form() {
                    Form::Masked => (None, far.reveal_and_sign(q, g.gid(), set, ctx, msg, &other)?),
                    _ => far.reveal_and_flag(q, g.gid(), set, ctx, msg, &other).map(|x| (Some(x.0), x.1))?,
                };
                self.log.push((format!("{s}/both/value/{}", far.party()), reply.clone()));
                let (second, third) = session.split_reply(far.party(), &reply)?;
                let requests = session.revealed(&g, &order(own, early, &second))?;
                let made = if let Some(theirs) = state {
                    let (mine, bits) = near.flag(revealed, &requests[own])?;
                    let Some(requests) = session.flagged(&g, &order(own, bits, &third))? else { continue };
                    let flagged = if own == 0 { vec![mine, theirs] } else { vec![theirs, mine] };
                    let (_, values) =
                        self.shaped_round(&format!("{s}/respond"), &xs, flagged, &requests, |_, x, p, r| {
                            Ok(((), x.respond_to(p, r)?))
                        })?;
                    session.responded(&g, &values)?
                } else {
                    session.signed(&g, &order(own, near.sign(revealed, &requests[own])?, &third))?
                };
                match made {
                    Some(signature) => return Ok(signature),
                    None => continue,
                }
            }
            let (revealed, values) =
                self.shaped_round(&format!("{s}/reveal"), &xs, committed, &requests, |_, x, c, r| {
                    x.reveal(x.read_reveal(c, r)?, x.signer().group().gid(), set, ctx, msg)
                })?;
            let requests = session.revealed(&g, &values)?;
            let made = if g.row().form() == Form::Masked {
                let (_, values) =
                    self.shaped_round(&format!("{s}/sign"), &xs, revealed, &requests, |_, x, p, r| {
                        Ok(((), x.sign(p, r)?))
                    })?;
                session.signed(&g, &values)?
            } else {
                let (flagged, values) =
                    self.shaped_round(&format!("{s}/sign"), &xs, revealed, &requests, |_, x, p, r| {
                        x.flag(p, r)
                    })?;
                let Some(requests) = session.flagged(&g, &values)? else { continue };
                let (_, values) =
                    self.shaped_round(&format!("{s}/respond"), &xs, flagged, &requests, |_, x, p, r| {
                        Ok(((), x.respond_to(p, r)?))
                    })?;
                session.responded(&g, &values)?
            };
            if let Some(signature) = made {
                return Ok(signature);
            }
        }
        Err(Abort::Nobody)
    }

    /// The run of a line: its public key and signature.
    fn run(&mut self, c: &Json) -> Result<(Vec<u8>, Vec<u8>), Abort> {
        let parties = |x: &Json| x.numbers().iter().map(|&i| i as u16).collect::<Vec<_>>();
        let number = |name: &str| c.get(name).map_or(0, Json::number);
        let k =
            self.make_key(number("suite") as u8, number("k") as u16, number("t") as u8, number("n") as u16)?;
        let shaped = matches!(
            Suite::of(number("suite") as u8 % 32),
            Some(Suite::Shaped65 | Suite::Shaped87 | Suite::ShapedFlags65 | Suite::ShapedFlags87)
        );
        if shaped {
            let (ctx, msg) = (c.at("ctx").bytes(), c.at("msg").bytes());
            let sig = self.shaped(&k, &parties(c.at("signers")), &ctx, &msg, number("host") as u16)?;
            return Ok((rime::group(&k.description, &k.data)?.public_key().to_vec(), sig));
        }
        if c.get("mode").is_some() {
            let sig = self.clear(&k, &parties(c.at("signers")), c)?;
            return Ok((rime::group(&k.description, &k.data)?.public_key().to_vec(), sig));
        }
        if number("suite") == 9 {
            let (ctx, msg) = (c.at("ctx").bytes(), c.at("msg").bytes());
            let sig = self.open(&k, &parties(c.at("signers")), &ctx, &msg, number("host") as u16)?;
            return Ok((rime::group(&k.description, &k.data)?.public_key().to_vec(), sig));
        }
        let confirmed = if number("repair") != 0 { self.confirm(&k)? } else { vec![] };
        let (g, mut signers) = (rime::group(&k.description, &k.data)?, vec![]);
        for i in parties(c.at("signers")) {
            signers.push(if i64::from(i) == number("repair") {
                self.repair(&k, &confirmed, i, &parties(c.at("helpers")))?
            } else {
                k.recover(i)?
            });
        }
        let sig =
            self.sign(&g, &signers, &c.at("ctx").bytes(), &c.at("msg").bytes(), number("host") as u16)?;
        Ok((g.public_key().to_vec(), sig))
    }
}

/// The first step at which the crate departs from a line, if there is one.
fn departs(c: &Json) -> Option<String> {
    let Some(suite) = Suite::of(c.at("suite").number() as u8 % 32) else {
        return Some("the crate lacks this suite".into());
    };
    let form = suite.form();
    let local = c.get("local").map_or(0, Json::number) as u16;
    let mut world = World { seed: c.at("seed").bytes(), log: vec![], handles: HashMap::new(), local };
    let ended = world.run(c);
    let mut mine = world.log.iter();
    for step in c.at("steps").list() {
        let [name, len, hash] = step.list() else { panic!("a step has three fields") };
        let Some((at, bytes)) = mine.next() else {
            return Some(format!("{}: the run ended before it with {:?}", name.text(), ended.err()));
        };
        if (at.as_str(), bytes.len() as i64, digest(bytes).as_str())
            != (name.text(), len.number(), hash.text())
        {
            return Some(format!(
                "{}: the crate gave {at}, {} bytes, {}",
                name.text(),
                bytes.len(),
                digest(bytes)
            ));
        }
    }
    match ended {
        Ok((pk, sig))
            if mine.next().is_none()
                && digest(&pk) == c.at("pk").text()
                && digest(&sig) == c.at("sig").text() =>
        {
            // A stamped signature begins with 66 bytes that head the context string.
            let (stamp, sig) = sig.split_at(if form == Form::Stamped { 66 } else { 0 });
            let ctx = [stamp, &c.at("ctx").bytes()].concat();
            harness::stock::assert_verifies(&pk, &ctx, &c.at("msg").bytes(), sig);
            None
        }
        _ => Some("the key, the signature or the number of steps".into()),
    }
}

#[test]
fn the_crate_meets_each_recorded_run() {
    let lines = json::lines("transcripts.jsonl");
    let missed: Vec<String> = std::thread::scope(|s| {
        let runs: Vec<_> = lines.iter().map(|c| s.spawn(move || departs(c))).collect();
        let ended = runs.into_iter().map(|x| x.join().unwrap());
        ended.enumerate().filter_map(|(k, x)| Some(format!("line {}, {}", k + 1, x?))).collect()
    });
    assert!(lines.len() == 33 && missed.is_empty(), "{missed:#?}");
}

#[test]
fn the_crate_meets_each_recorded_run_of_the_clear_form() {
    let lines = json::lines("clear.jsonl");
    let missed: Vec<String> = std::thread::scope(|s| {
        let runs: Vec<_> = lines.iter().map(|c| s.spawn(move || departs(c))).collect();
        let ended = runs.into_iter().map(|x| x.join().unwrap());
        ended.enumerate().filter_map(|(k, x)| Some(format!("line {}, {}", k + 1, x?))).collect()
    });
    assert!(lines.len() >= 5 && missed.is_empty(), "{missed:#?}");
}

#[test]
fn the_crate_meets_each_recorded_run_of_shaped_nonces() {
    let lines: Vec<Json> =
        json::lines("shaped.jsonl").into_iter().filter(|c| c.get("seed").is_some()).collect();
    let missed: Vec<String> = std::thread::scope(|s| {
        let runs: Vec<_> = lines.iter().map(|c| s.spawn(move || departs(c))).collect();
        let ended = runs.into_iter().map(|x| x.join().unwrap());
        ended.enumerate().filter_map(|(k, x)| Some(format!("line {}, {}", k + 1, x?))).collect()
    });
    assert!(lines.len() == 6 && missed.is_empty(), "{missed:#?}");
}

#[test]
fn a_changed_input_or_value_is_seen() {
    let line = &json::lines("transcripts.jsonl")[0];
    let with = |name: &str, x: Json| {
        let Json::Object(mut fields) = line.clone() else { panic!("a line is an object") };
        fields.iter_mut().find(|f| f.0 == name).unwrap().1 = x;
        departs(&Json::Object(fields))
    };
    assert_eq!(departs(line), None);
    assert!(with("msg", Json::Text("00".into())).unwrap().starts_with("0/reveal/request/1"));
    assert!(with("sig", line.at("pk").clone()).unwrap().starts_with("the key"));
    assert!(
        with("steps", Json::List(line.at("steps").list()[..20].to_vec())).unwrap().starts_with("the key")
    );
}
