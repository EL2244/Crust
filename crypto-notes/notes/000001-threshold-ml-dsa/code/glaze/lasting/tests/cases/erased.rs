//! The strings of a start, the early key of the coins, the key of draws, the phase, exact directions, latents, shells and
//! exact radii leave the live blocks of the heap in time.
use crate::common::host::Ask;
use crate::common::play::{Play, sent};
use crate::live::{holding, live, place, word};
use glaze::draw::Draw;
use glaze::latent::{self, Latent, Toss};
use glaze_joined::{rotation, toss};
use glaze_lasting::coordinator::{Pool, commit_request};
use glaze_lasting::strings;
use moulin_mpc::coins::{Coins, Key};
use std::mem::offset_of;

/// A pool of one block with one attempt, the label of its start, the round of Multiply, and the toss seed once it
/// stands.
pub fn in_time(mut p: Play, label: &str, multiply: usize, seeded: fn(&mut Play) -> [u8; 64]) {
    let asked = [Pool::new(&p.request).1, 0u64.to_le_bytes().to_vec()].concat();
    let (mut d, mut parts) =
        (Draw::new(label, &[&p.hosts[0].signer.key().hedge(16, &asked, &[1; 64])]), [[0; 64]; 4]);
    parts.iter_mut().for_each(|x| d.fill(x));
    let before = parts.map(|x| holding(&x));
    p.upto(1);
    assert_eq!([before, parts.map(|x| holding(&x))], [[1; 4], [0; 4]]);
    let (sid, mut key, mut twin) = (p.hub.public().sid, [0; 64], Coins::new(&parts[0], &parts[1]));
    Draw::new("glaze-lasting/draw-key", &[&parts[3], &sid]).fill(&mut key);
    // The keys of the coins: the blocks that leave with a twin in the test.
    twin.derive(&sid);
    let keys = [Key::Early, Key::Dither, Key::Check].map(|which| {
        let before = live(64);
        twin.erase(which);
        let after = live(64);
        let count = |all: &[u8], b: &[u8]| all.chunks(64).filter(|x| *x == b).count();
        let gone = before.chunks(64).find(|b| count(&before, b) > count(&after, b)).expect("a key");
        <[u8; 64]>::try_from(gone).expect("64")
    });
    assert_eq!(keys.map(|x| holding(&x)), [0, 1, 1]);
    p.upto(multiply - 1);
    let phase = [0, 1, 2].map(|i| p.hosts[0].signer.session().inner().1[i].to_ne_bytes());
    let before = [holding(&key), holding(phase.as_flattened())];
    p.upto(multiply);
    assert_eq!([before, [holding(&key), holding(phase.as_flattened())]], [[1; 2], [0; 2]]);
    p.ready();
    let (parts, seeded) = (p.parts(), seeded(&mut p));
    let (head, context) = (commit_request(&parts.1, 0), toss::context(&parts.1.sid, 0, 0));
    let fixed = strings::fixed(&context, &p.hosts[0].signer.block_view(0).0, 0);
    let hedged = p.hosts[0].signer.key().hedge(2, &[&context[..], &head].concat(), &[7; 32]);
    let mut d = Draw::new("glaze-joined/commit", &[&context, &hedged[..32]]);
    let ([shift, shift2], _) = (toss::shifts(&seeded, 0, 0).map(|x| x as usize), d.key());
    let drawn = latent::draw(&mut d, &fixed, &Toss { shift, shift2 }, &rotation::expand(&seeded, 0, 0));
    let values = [fixed.direction[0], drawn.g[0], drawn.rho].map(i128::to_ne_bytes);
    let shell = drawn.shell;
    drop((fixed, drawn));
    let (_, request) = p.revealed(&parts, 0);
    assert_eq!(values.map(|x| holding(&x)), [0, 1, 1]);
    let at = place(&values[2]).expect("a radius") - offset_of!(Latent, rho) + offset_of!(Latent, shell);
    assert!(shell > 0 && word(at) == Some(shell));
    sent(p.ask(Ask::Score, &[request]));
    assert_eq!((values.map(|x| holding(&x)), word(at)), ([0; 3], Some(0)));
}
