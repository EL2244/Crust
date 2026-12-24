//! Repair, where keys come from the pieces' seeds: a new device of party p, on a seed of its own, gets the seeds that
//! p holds from the other parties, one parcel each under ML-KEM, and boxes those that pass their public identifiers.
//! Each other party holds the seeds that it shares with p, so T helpers suffice, whoever they are. Nothing is drawn,
//! so repeats give equal bytes.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Party;
use crate::confirm::check_confirmed;
use crate::ext;
use crate::frame::hk;
use crate::group::Group;
use crate::group::check_for;
use crate::pack::join;
use crate::params::KEM;
use crate::session::Signer;
use crate::sets;
use crate::share;
use crate::share::load;
use crate::share::seed_id;
use crate::share::seeds_of;
use crate::wipe::Wiped;
use crate::wipe::cut;
use crate::wipe::same;
use crate::wipe::xor;
use core::hint::black_box;

/// The secret of a repair, from a device's seed: the seed of its key of ML-KEM (i = 0) or a helper's coins.
fn repair(seed: &Key, gid: &Digest, i: Party, p: Party, ek: &[u8]) -> Wiped<Digest> {
    hk(b"repair").part(seed).part(gid).word(i).word(p).part(ek).secret()
}
/// The seeds x under the pad that the shared key gives, which both hides and opens.
fn wrap(key: &Key, gid: &Digest, i: Party, p: Party, ct: &[u8], x: &[u8]) -> Wiped<Vec<u8>> {
    let ps: Wiped<Digest> = hk(b"wrap").part(key).part(gid).word(i).word(p).part(ct).secret();
    let mut out = hk(b"pad").part(&ps.0[..]).stream(x.len());
    xor(&mut out.0, x);
    out
}
fn repairable(g: &Group, p: Party) -> Result<(), Abort> {
    if g.row.suite.seeded() && p >= 1 && p <= g.row.n { Ok(()) } else { Err(Abort::Refused) }
}

/// Request: the name gid of the key and the encapsulation key that a new device of party p shows with it, on its own
/// seed, from confirmed data of the description that its owner trusts.
pub fn repair_key(
    seed: &Key,
    description: &[u8],
    confirmed: &[u8],
    p: Party,
) -> Result<(Digest, Vec<u8>), Abort> {
    ct::wiped!(crate::wipe::DEEP, {
        let g = check_confirmed(description, confirmed)?;
        repairable(&g, p)?;
        Ok((g.gid, ext::kem_public(&repair(seed, &g.gid, 0, p, &[]).0)))
    })
}

impl Signer {
    /// Help: the parcel for the new device that shows gid, p and ek. It holds this party's number, a ciphertext, and
    /// the seeds that it shares with p under the pad. Calling it is the application's word that party p asked for this
    /// repair under these three values, and that gid is the published name of the key in use (V19). One wrong call
    /// gives the key to T - 1 corrupt parties. Against faults, the parcel leaves only if a second run gives the same
    /// bytes and the seeds still give the mac of the box.
    pub fn repair_parcel(&self, gid: &Digest, p: Party, ek: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(crate::wipe::STEP, {
            let (g, i) = (&self.g, self.share.i);
            repairable(g, p)?;
            if !same(gid, &g.gid) || !ext::kem_valid(ek) || p == i {
                return Err(Abort::Refused);
            }
            let (first, second) = (self.parcel(p, ek), self.parcel(black_box(p), ek));
            if same(&first.0, &second.0) & self.intact() { Ok(first.0.to_vec()) } else { Err(Abort::Nobody) }
        })
    }
    /// This party's number, a ciphertext, and the seeds that it shares with p under the pad.
    #[inline(never)]
    fn parcel(&self, p: Party, ek: &[u8]) -> Wiped<Vec<u8>> {
        let (g, i) = (&self.g, self.share.i);
        let coins = repair(&self.seed.0, &g.gid, i, p, ek);
        #[cfg(test)]
        let coins = tests::strike(coins);
        let (ct, key) = ext::encaps(ek, &cut::<32>(&coins.0[..], 0).0);
        let ct = Wiped::new(ct);
        let x = seeds_of(&self.share, &sets::common(g.row.t, g.row.n, i, p));
        #[cfg(test)]
        let x = tests::strike(x);
        let y = wrap(&key.0, &g.gid, i, p, &ct.0, &x.0);
        Wiped::new(join(&Wiped::new(join(&i.to_le_bytes(), &ct.0)).0, &y.0))
    }
    /// Whether the party's seed and the held seeds, which are the whole secret of its box, give the mac of the box, and
    /// the list that names these seeds is the row's (V27).
    #[inline(never)]
    fn intact(&self) -> bool {
        let (g, x) = (&self.g, &self.share);
        let mac = hk(b"mac").part(&self.seed.0[..]).part(&g.gid).word(x.i).part(&x.seeds.0).public::<64>();
        same(&mac, &self.mac) & (x.held == sets::held(g.row.t, g.row.n, x.i))
    }

    /// Restore: the box of party p on a new device's seed, from at most N parcels of helpers, for the key gid of the
    /// request. Each seed must pass its identifier, and each held piece must come from some parcel.
    pub fn take_parcels(
        seed: &Key,
        description: &[u8],
        data: &[u8],
        gid: &Digest,
        p: Party,
        parcels: &[Vec<u8>],
    ) -> Result<Vec<u8>, Abort> {
        ct::wiped!(crate::wipe::DEEP, {
            let g = check_for(description, data)?.g;
            repairable(&g, p)?;
            if !same(gid, &g.gid) || parcels.len() > usize::from(g.row.n) {
                return Err(Abort::Refused);
            }
            let (dz, held) = (repair(seed, &g.gid, 0, p, &[]), sets::held(g.row.t, g.row.n, p));
            let (mut found, mut marks) = (Wiped::new(vec![0u8; 32 * held.len()]), vec![false; held.len()]);
            open_all(&g, &dz.0, p, &held, parcels, &mut found.0, &mut marks);
            if !all(&marks) {
                return Err(Abort::Refused);
            }
            let boxed = share::close_box(seed, &g.gid, p, &found.0);
            load(&g, p, &share::open_box(seed, &g.gid, p, &boxed)?.0)?;
            Ok(boxed)
        })
    }

    /// Party p on a new device, from its seed, the recovery data and the box that take_parcels gave.
    pub fn recover_repaired(
        seed: &Key,
        description: &[u8],
        data: &[u8],
        p: Party,
        boxed: &[u8],
    ) -> Result<Self, Abort> {
        ct::wiped!(crate::wipe::DEEP, {
            let g = check_for(description, data)?.g;
            repairable(&g, p)?;
            if boxed.len() != g.row.secret_len() + 64 {
                return Err(Abort::Malformed);
            }
            let share = load(&g, p, &share::open_box(seed, &g.gid, p, boxed)?.0)?;
            Ok(Self { g, share, seed: cut(seed, 0), mac: share::mac_of(boxed) })
        })
    }
}

fn all(marks: &[bool]) -> bool {
    let mut all = true;
    for m in 0..marks.len() {
        all &= marks[m];
    }
    all
}
fn open_all(
    g: &Group,
    dz: &Digest,
    p: Party,
    held: &[u16],
    parcels: &[Vec<u8>],
    found: &mut [u8],
    marks: &mut [bool],
) {
    for m in 0..parcels.len() {
        open(g, dz, p, held, &parcels[m], found, marks);
    }
}
/// Opens one parcel for party p and keeps each seed that passes its identifier. A parcel that does not decode is
/// passed over.
fn open(g: &Group, dz: &Digest, p: Party, held: &[u16], b: &[u8], found: &mut [u8], marks: &mut [bool]) {
    if b.len() < 2 + KEM {
        return;
    }
    let (j, ct) = (u16::from_le_bytes([b[0], b[1]]), &b[2..2 + KEM]);
    if j < 1 || j > g.row.n || j == p {
        return;
    }
    let list = sets::common(g.row.t, g.row.n, j, p);
    if b.len() != 2 + KEM + 32 * list.len() {
        return;
    }
    let x = wrap(&ext::decaps(dz, ct).0, &g.gid, j, p, ct, &b[2 + KEM..]);
    for m in 0..list.len() {
        let y = &x.0[32 * m..32 * m + 32];
        let at = sets::index(held, list[m]);
        if at < held.len() && same(&seed_id(&g.row, y, &g.sid, list[m]), g.seed_id(list[m])) {
            found[32 * at..32 * at + 32].copy_from_slice(y);
            marks[at] = true;
        }
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::{KeyGen, Next, Relay, Suite};
    use std::cell::Cell;

    thread_local! {
        /// The values that a passing fault strikes, one bit each from the lowest: the seeds at the end of Load, and the
        /// coins and seeds of each run of parcel.
        pub(crate) static FAULTS: Cell<u8> = const { Cell::new(0) };
    }
    pub(crate) fn strike<T: AsMut<[u8]> + zeroize::Zeroize>(mut value: Wiped<T>) -> Wiped<T> {
        if FAULTS.replace(FAULTS.get() >> 1) & 1 == 1 {
            (*value.0).as_mut().fill(0);
        }
        value
    }

    /// The description and the recovery data of a key of 2 of 3 on the seeds 1, 2 and 3.
    fn key() -> (Vec<u8>, Vec<u8>) {
        let seeds = [[1; 32], [2; 32], [3; 32]];
        let d =
            crate::describe(Suite::Seeded65, false, 2, b"", &seeds.map(|s| crate::identity_key(&s).unwrap()));
        let mut relay = Relay::new(&d).unwrap();
        let (mut runs, mut sent): (Vec<_>, Vec<_>) =
            seeds.iter().map(|s| KeyGen::start(s, &d, s).unwrap()).unzip();
        while !runs.is_empty() {
            let replies = relay.round(&sent).unwrap();
            sent.clear();
            for (run, reply) in core::mem::take(&mut runs).into_iter().zip(replies) {
                match run.reply(&reply).unwrap() {
                    Next::Round(run, message) => (runs.push(*run), sent.push(message)).0,
                    Next::Certified(message) => sent.push(message),
                }
            }
        }
        let data = relay.finish(&sent).unwrap();
        (d, data)
    }

    #[test]
    fn a_helper_sends_nothing_after_a_fault_in_its_seeds_or_in_one_run() {
        let (d, data) = key();
        let old = |i| Signer::recover(&[i; 32], &d, &data).unwrap();
        let gid = old(1).g.gid;
        let ek = |seed, p| ext::kem_public(&repair(&[seed; 32], &gid, 0, p, &[]).0);
        let parcels = [1, 3].map(|i| old(i).repair_parcel(&gid, 2, &ek(9, 2)).unwrap());
        let boxed = Signer::take_parcels(&[9; 32], &d, &data, &gid, 2, &parcels).unwrap();
        let new = || Signer::recover_repaired(&[9; 32], &d, &data, 2, &boxed).unwrap();
        let faults: [fn(&mut Signer); 7] = [
            |x| x.share.held.swap(0, 1),
            |x| x.share.held.clear(),
            |x| x.seed.0.fill(0),
            |x| x.seed.0[31] ^= 1,
            |x| x.share.seeds.0.fill(0),
            |x| x.share.seeds.0[0] ^= 1,
            |x| *x.share.seeds.0.last_mut().unwrap() ^= 128,
        ];
        // A helper from the first recovery data, and one on a repaired device.
        for helper in [&(|| old(1)) as &dyn Fn() -> Signer, &new] {
            let help = |x: &Signer| x.repair_parcel(&gid, 3, &ek(8, 3));
            assert!(help(&helper()).is_ok(), "the twin");
            for fault in faults {
                let mut x = helper();
                fault(&mut x);
                assert_eq!(help(&x), Err(Abort::Nobody));
            }
            // The first place lies inside the recovery, so the mac must be that of the box.
            for places in [1, 2, 4, 8, 16] {
                FAULTS.set(places);
                assert_eq!(help(&helper()), Err(Abort::Nobody));
            }
        }
    }
}
