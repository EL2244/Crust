//! Worker faults in Gyre that each give one signature. The host hands the identity key to each step of a member, so a
//! faulty member can sign an approval. One call under the key of the host stands for this fault. Approvals name the
//! record and the key and no batch, so the faults can lie in separate batches, at any time before the one that signs.
use attacks_general::report;
use attacks_gyre::desk::Side;
use attacks_gyre::finish::signature;
use attacks_gyre::message::{SIGN, SIGN_APPROVED};
use attacks_gyre::online::mu_of;
use attacks_gyre::wire::put_parties;
use attacks_gyre::world::{NEVER, World};
use attacks_gyre::{Kind, approval, hash, request};
use harness::stock;

/// Parties 1 to c are corrupt. Each of the next parties up to T is faulty once, but for the last one if it is sound.
/// In its place the adversary lists the signature of party 1 again. The batches that follow have no fault.
fn play(t: usize, f: usize, c: usize, last_is_sound: bool) -> (bool, String) {
    let all = Vec::from_iter(1..=t as u32);
    let (mut world, record, sharing) = World::keyed(t, t + f, f, &all[..c], "approvals");
    let (task, name) = (record.task(Kind::Sign, Some(&sharing), 4, 1), record.committee().name());
    let mut body = Vec::new();
    put_parties(&mut body, &all);
    let mut signed = Vec::new();
    for &party in &all[..t - usize::from(last_is_sound)] {
        let hedge = world.coins();
        let me = &world.reach(&record, party, "worker fault").0.identity;
        signed.push(approval(me, &name, &sharing.key, b"", NEVER, &hedge).unwrap());
    }
    signed.resize(t, signed[0].clone());
    body.extend(signed.concat());
    let text = request(b"", NEVER).unwrap();
    body.extend(&text);
    for _ in 0..24 {
        let processes = world.join_all(&record, &task);
        let mut side = Side::open(&mut world, &task, processes).unwrap();
        assert_eq!(side.lock(&mut world), t + f);
        (side.mu, side.view) = (mu_of(&sharing.key, &text), hash::view(&side.view, SIGN, &text));
        if side.send(&mut world, SIGN_APPROVED, |_, _| body.clone()) == 0 {
            return (false, world.outcome("no member takes the request"));
        }
        side.echo(&mut world);
        while side.set_size() > 0 {
            let shown = side.finish(&mut world).unwrap();
            let made =
                |mask: Vec<u32>| signature(&sharing.key, &shown.challenges[0], &shown.responses, &mask);
            if let Some(sig) = shown.mask.clone().and_then(made) {
                let passes = stock::verifies(sharing.key.encoded(), b"", NEVER, &sig);
                return (passes, world.outcome("a signature"));
            }
        }
    }
    (false, world.outcome("no attempt passed"))
}

#[test]
fn approvals_from_single_faults() {
    for (t, f, c) in [(3, 1, 0), (5, 2, 1)] {
        let (forged, how) = play(t, f, c, false);
        report(&format!("T = {t}, f = {f}, T approvals"), forged, true, &how);
        let (forged, how) = play(t, f, c, true);
        report(&format!("T = {t}, f = {f}, T - 1 approvals"), forged, false, &how);
    }
}
