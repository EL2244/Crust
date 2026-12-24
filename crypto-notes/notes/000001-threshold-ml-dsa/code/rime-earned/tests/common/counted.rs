//! The driver of the benchmarks. The stock is filled before the message, and each step after it counts as online.
//! Sessions that open share their rounds with one another and with the session in use.
use super::krate::{Abort, Answer, File, Parties, Session};
use super::world::{Halt, LEAD, NOW, World, ids};
use harness::meter::all;
use harness::{Meter, Phase, To};

/// A session on its way to the stock: its number, the steps that it has passed, and the requests of the next one.
pub struct Opening {
    number: u64,
    passed: u8,
    session: Session,
    requests: Vec<Vec<u8>>,
}
/// What a run of later signatures gives: their number and the last one, the sessions in stock before each message, as
/// a sum and at most, and the signatures that used more sessions than this stock held.
#[derive(Default)]
pub struct Steady {
    pub made: u64,
    pub last: Vec<u8>,
    pub held: u64,
    pub most: u64,
    pub past: u64,
}
/// Joined bytes, cut at these lengths.
fn parts(mut b: &[u8], lens: &[usize]) -> Vec<Vec<u8>> {
    let mut cut = |len: usize| {
        let (part, rest) = b.split_at(len.min(b.len()));
        b = rest;
        part.to_vec()
    };
    lens.iter().map(|&len| cut(len)).collect()
}

impl World {
    /// The one delivery of the file to each party, which installs it.
    pub fn hand_file(&self, meter: &mut Meter) {
        let everyone: Vec<usize> = (0..self.hosts.len()).collect();
        let install = |_, _: &mut (), b: &[u8]| File::install(self.lead().group(), b).map(drop);
        let done = meter.deliver(&everyone, &mut vec![(); everyone.len()], To::All(self.file()), install);
        all(done).expect("a file");
    }
    fn begin(&mut self, meter: &mut Meter, set: Parties) -> Result<(), Halt> {
        self.begun += 1;
        let seed = self.seeds.get("session", 0, self.begun);
        let begun = meter.coordinator(|| self.lead().begin(set, &seed));
        let (session, requests) = begun.map_err(Halt::Coordinator)?;
        self.opening.push(Opening { number: self.begun, passed: 0, session, requests });
        Ok(())
    }
    /// Takes the replies to a step of a session that opens.
    fn advance(
        &mut self,
        meter: &mut Meter,
        set: Parties,
        o: Opening,
        replies: &[Vec<u8>],
    ) -> Result<(), Halt> {
        if o.passed == 2 {
            let named = o.session.in_play();
            let next = meter.coordinator(|| o.session.refined(self.lead(), replies));
            self.shelve(set, named, next.map_err(Halt::Coordinator)?);
            return Ok(());
        }
        let step = if o.passed == 0 { Session::committed } else { Session::opened };
        let next = meter.coordinator(|| step(o.session, self.lead(), replies));
        let (session, requests) = next.map_err(Halt::Coordinator)?;
        self.opening.push(Opening { number: o.number, passed: o.passed + 1, session, requests });
        Ok(())
    }
    /// One round. Each signer gets the next request of each session that opens, and then the signers at these places
    /// get a request of the session in use, whose replies come back.
    fn turn(
        &mut self,
        meter: &mut Meter,
        set: Parties,
        places: &[usize],
        asked: &[Vec<u8>],
    ) -> Result<Vec<Vec<u8>>, Halt> {
        let (signers, opening) = (ids(set), std::mem::take(&mut self.opening));
        let list = |place: usize| opening.iter().map(|o| (o.number, &o.requests[place])).collect::<Vec<_>>();
        let mut lists: Vec<_> = (0..signers.len()).map(list).collect();
        places.iter().zip(asked).for_each(|(&place, request)| lists[place].push((0, request)));
        let called: Vec<usize> = (0..signers.len()).filter(|&place| !lists[place].is_empty()).collect();
        let to: Vec<usize> = called.iter().map(|&place| signers[place]).collect();
        let joined: Vec<Vec<u8>> =
            called.iter().map(|&place| lists[place].iter().flat_map(|x| x.1).copied().collect()).collect();
        let hosts = self.hosts.iter_mut().enumerate().filter(|x| to.contains(&x.0)).map(|x| x.1);
        let states: Vec<_> = hosts.zip(called.iter().map(|&place| &lists[place])).collect();
        let (seeds, now) = (self.seeds, NOW + self.begun);
        let moves = meter.round_by_value(&to, states, To::Each(&joined), |i, (host, list), message| {
            let (host, mut at) = (host.as_mut().ok_or(Abort::Refused)?, 0);
            let (mut lens, mut out) = (Vec::new(), Vec::new());
            for (number, request) in list {
                let request = message.get(at..at + request.len()).ok_or(Abort::Malformed)?;
                let reply = host.request(&LEAD, &seeds.get("fresh", i, *number), now, request)?;
                at += request.len();
                lens.push(reply.len());
                out.extend(reply);
            }
            Ok((lens, out))
        });
        let moves = all(moves).map_err(|(place, why)| Halt::Party(to[place], why))?;
        let mut replies: Vec<_> = moves.iter().map(|(lens, out)| parts(out, lens)).collect();
        let at = |place: &usize| called.iter().position(|x| x == place).expect("a called place");
        let own = places.iter().map(|place| replies[at(place)].pop().expect("a reply")).collect();
        for (a, o) in opening.into_iter().enumerate() {
            let theirs: Vec<_> = replies.iter_mut().map(|r| std::mem::take(&mut r[a])).collect();
            self.advance(meter, set, o, &theirs)?;
        }
        Ok(own)
    }
    /// Fills the stock ahead of a message, in one batch that also ends the sessions that still open.
    pub fn ready(&mut self, meter: &mut Meter, set: Parties) -> Result<(), Halt> {
        if self.opening.is_empty() && self.in_stock(set) >= self.spare {
            return Ok(());
        }
        meter.begin(Phase::Offline);
        while self.in_stock(set) + self.opening.len() < self.spare {
            self.begin(meter, set)?;
        }
        while !self.opening.is_empty() {
            self.turn(meter, set, &[], &[])?;
        }
        Ok(())
    }
    /// One request of Respond. After a wait the refill opens side by side, and the request leaves again once all its
    /// sessions have passed Open.
    fn answer(
        &mut self,
        meter: &mut Meter,
        set: Parties,
        session: Session,
        requests: &[Vec<u8>],
    ) -> Result<(Session, Answer), Halt> {
        let places: Vec<usize> = (0..requests.len()).collect();
        self.asks += 1;
        let replies = self.turn(meter, set, &places, requests)?;
        let next = meter.coordinator(|| session.responded(self.lead(), &replies));
        let (session, answer) = next.map_err(Halt::Coordinator)?;
        let Answer::Waiting(places) = answer else { return Ok((session, answer)) };
        self.waits += 1;
        while self.opening.iter().filter(|o| o.passed < 2).count() < self.lead().refill() {
            self.begin(meter, set)?;
        }
        while self.opening.iter().any(|o| o.passed < 2) {
            self.turn(meter, set, &[], &[])?;
        }
        let again = meter.coordinator(|| session.again(self.lead()));
        let (session, requests) = again.map_err(Halt::Coordinator)?;
        let replies = self.turn(meter, set, &places, &requests)?;
        meter.coordinator(|| session.responded(self.lead(), &replies)).map_err(Halt::Coordinator)
    }
    /// Steps 4 to 6 on a session from the stock.
    fn spend(
        &mut self,
        meter: &mut Meter,
        set: Parties,
        session: Session,
        msg: &[u8],
    ) -> Result<Option<Vec<u8>>, Halt> {
        let attempts = self.lead().group().row().attempts() as u64;
        if session.in_play() == 0 {
            meter.attempts(attempts, 0);
            return Ok(None);
        }
        let places: Vec<usize> = (0..ids(set).len()).collect();
        let next = meter.coordinator(|| session.reveal(self.lead(), b"", msg));
        let (session, requests) = next.map_err(Halt::Coordinator)?;
        let replies = self.turn(meter, set, &places, &requests)?;
        let next = meter.coordinator(|| session.revealed(self.lead(), &replies));
        let (session, requests) = next.map_err(Halt::Coordinator)?;
        let replies = self.turn(meter, set, &places, &requests)?;
        self.flags(session.in_play(), &replies);
        let next = meter.coordinator(|| session.flagged(self.lead(), &replies));
        let mut session = next.map_err(Halt::Coordinator)?;
        meter.attempts(attempts, session.in_play() as u64);
        while let Some((asking, requests)) = meter.coordinator(|| session.ask(self.lead())) {
            let answer;
            (session, answer) = self.answer(meter, set, asking, &requests)?;
            if let Answer::Signed(sig) = answer {
                return Ok(Some(sig));
            }
        }
        Ok(None)
    }
    /// A signature under the empty context, which stock verifiers must accept. When the last spare session is taken, a
    /// new one opens beside it if none opens yet. With no spare, sessions open at a wait or an empty stock.
    pub fn counted(&mut self, meter: &mut Meter, set: Parties, msg: &[u8]) -> Result<Vec<u8>, Halt> {
        let (gid, to) = (self.gid(), ids(set));
        self.meet(set);
        self.ready(meter, set)?;
        for &i in &to {
            self.host(i).approve_message(&gid, b"", msg);
        }
        for _ in 0..400 {
            meter.begin(Phase::Online);
            if self.in_stock(set) == 0 && self.opening.is_empty() {
                self.begin(meter, set)?;
            }
            while self.in_stock(set) == 0 {
                self.turn(meter, set, &[], &[])?;
            }
            let session = self.take(set);
            let handles: Vec<_> =
                (0..to.len()).filter_map(|place| session.handle(place)).map(Vec::from).collect();
            self.used += 1;
            if self.spare > 0 && self.in_stock(set) == 0 && self.opening.is_empty() {
                self.begin(meter, set)?;
            }
            let signature = self.spend(meter, set, session, msg)?;
            self.end(meter, &to, &handles);
            if let Some(sig) = signature {
                meter.signed_stock(self.lead().group().public_key(), b"", msg, &sig);
                for &i in &to {
                    self.host(i).withdraw_message(&gid, b"", msg);
                }
                return Ok(sig);
            }
        }
        panic!("no end")
    }
    /// Signs the numbers from 0 on, at least count of them, and fills the stock. What a wait leaves over stays in stock.
    /// Signing goes on while this surplus lasts, so that the meter holds one opened session for each one that was used.
    /// Where responses cost more than used sessions earn, the stock only grows, so it stops at cap signatures.
    pub fn steady(&mut self, meter: &mut Meter, set: Parties, count: u64, cap: u64) -> Result<Steady, Halt> {
        let (mut run, mut made) = (Steady::default(), 0);
        self.meet(set);
        while made < count || made < cap && self.in_stock(set) + self.opening.len() > self.spare {
            self.ready(meter, set)?;
            let (held, used) = (self.in_stock(set) as u64, self.used);
            run.last = self.counted(meter, set, &made.to_le_bytes())?;
            (run.held, run.most) = (run.held + held, run.most.max(held));
            run.past += u64::from(self.used - used > held);
            made += 1;
        }
        self.ready(meter, set)?;
        Ok(Steady { made, ..run })
    }
}
