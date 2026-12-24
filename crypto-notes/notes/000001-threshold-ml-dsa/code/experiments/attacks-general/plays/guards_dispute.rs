//! One flipped bit in a dispute of Rime's clear form, at 2 of 3. Party 2 is corrupt and forces the dispute by a false
//! seed and a false claim. The bit turns the partner that honest party 1 keeps from 2 into 3, either before the claims
//! of Attest or after both tests of Accuse, through the hooks of the crate's own tests. The adversary gains if a reply
//! holds the key of the honest pair, by its public identifier, or if the coordinator convicts party 1. At Accuse
//! party 2 opens its own pair key or stays silent, as it serves.
use super::*;
use crate::share::key_id;

fn play(name: &str, partner: Party, accused: Party, opens: bool) {
    let mut run = small();
    (run.xs[0].cheat.partner, run.xs[0].cheat.accused) = (partner, accused);
    (run.xs[1].cheat.skew, run.xs[1].cheat.lie) = (1, 7);
    let (mut co, states, values) = run.revealed(0, 1, 1);
    let d = disputed(co.revealed(&run.c, &values));
    let mut each = run.xs.iter().zip(close(states)).zip(d.requests());
    let [one, two] = [0, 1].map(|_| each.next().and_then(|((x, r), b)| x.attest(r, &b, &[7; 32]).ok()));
    let said = [&one, &two].map(|x| x.as_ref().map(|x| x.1.clone()));
    let (verdict, reply) = match d.attested(&run.c, said) {
        Attested::Verdict(verdict) => (verdict, None),
        Attested::Accuse(accusal) => {
            let reply = run.xs[0].accuse(one.unwrap().0, &accusal.requests()[0]).ok();
            let own = opens.then(|| run.xs[1].share.pair(1).to_vec());
            (accusal.accused(&run.c, [reply.clone(), own]), reply)
        }
    };
    let g = &run.c.g;
    let of = |l| {
        reply
            .as_ref()
            .is_some_and(|k| key_id(&g.row, k[..].try_into().unwrap(), &g.sid, 1, l) == g.key_id(1, l))
    };
    let key = if of(3) {
        "the key of 1 and 3"
    } else if of(2) {
        "the key of 1 and 2"
    } else {
        "no key"
    };
    let word = if of(3) || verdict.convicted & 1 == 1 { "gain" } else { "no gain" };
    let [convicted, suspects] = [verdict.convicted, verdict.suspects].map(crate::sets::members);
    println!("play: {name}: {word}; party 1 sends {key}, convicted {convicted:?}, suspects {suspects:?}");
}

#[test]
fn a_struck_partner() {
    play("control, no fault", 0, 0, false);
    play("the fault in Attest", 1, 0, true);
    play("the fault in Accuse", 0, 1, false);
}
