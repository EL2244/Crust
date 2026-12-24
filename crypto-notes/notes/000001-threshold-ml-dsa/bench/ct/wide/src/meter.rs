//! Replaces harness::meter under the drivers of seed-engine's tests: one thread, no clock, no counts.
#[derive(Clone, Copy)]
pub enum Phase {
    Keygen,
    Offline,
    Online,
}

#[derive(Clone, Copy)]
pub enum To<'a> {
    All(&'a [u8]),
    Each(&'a [Vec<u8>]),
}

#[derive(Clone, Debug)]
pub enum Silence<E> {
    Aborted(E),
    #[allow(dead_code)]
    Dropped,
}

type Ends<T, E> = Vec<Result<T, Silence<E>>>;

pub fn all<T, E>(replies: Ends<T, E>) -> Result<Vec<T>, (usize, Silence<E>)> {
    replies.into_iter().enumerate().map(|(i, reply)| reply.map_err(|e| (i, e))).collect()
}

pub struct Meter;

impl Meter {
    pub fn begin(&mut self, _: Phase) {}

    pub fn coordinator<T>(&mut self, work: impl FnOnce() -> T) -> T {
        work()
    }

    pub fn deliver_by_value<P, T, E>(
        &mut self,
        ids: &[usize],
        states: Vec<P>,
        to: To,
        step: impl Fn(usize, P, &[u8]) -> Result<T, E>,
    ) -> Ends<T, E> {
        let message = |place: usize| match to {
            To::All(message) => message,
            To::Each(messages) => &messages[place],
        };
        let places = ids.iter().zip(states).enumerate();
        places.map(|(place, (&i, state))| step(i, state, message(place)).map_err(Silence::Aborted)).collect()
    }

    pub fn round_by_value<P, Q, E>(
        &mut self,
        ids: &[usize],
        states: Vec<P>,
        to: To,
        step: impl Fn(usize, P, &[u8]) -> Result<(Q, Vec<u8>), E>,
    ) -> Ends<(Q, Vec<u8>), E> {
        let ends = self.deliver_by_value(ids, states, to, step);
        ends.iter().flatten().for_each(|(_, reply)| ct::open_slice(reply));
        ends
    }

    pub fn deliver<P, T, E>(
        &mut self,
        ids: &[usize],
        parties: &mut [P],
        to: To,
        step: impl Fn(usize, &mut P, &[u8]) -> Result<T, E>,
    ) -> Ends<T, E> {
        let picked = parties.iter_mut().enumerate().filter(|(i, _)| ids.contains(i)).map(|(_, party)| party);
        self.deliver_by_value(ids, picked.collect(), to, step)
    }

    pub fn round<P, E>(
        &mut self,
        ids: &[usize],
        parties: &mut [P],
        to: To,
        step: impl Fn(usize, &mut P, &[u8]) -> Result<Vec<u8>, E>,
    ) -> Ends<Vec<u8>, E> {
        let ends = self.deliver(ids, parties, to, step);
        ends.iter().flatten().for_each(|reply| ct::open_slice(reply));
        ends
    }
}
