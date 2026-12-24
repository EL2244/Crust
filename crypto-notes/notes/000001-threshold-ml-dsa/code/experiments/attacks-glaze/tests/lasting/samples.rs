//! The play on a repeated set-up, on samples.
use crate::seats::{key, role, true_key};
use crate::secret_of::{open, own};
use attacks_glaze::lasting::{Cast, Run, VICTIM, agree};
use attacks_glaze::report;
use real::inner::{Label, Use};
use real::member::Member;
use real::params::{Form, TIE_LANES, TOSSED};
use real::samples::{bytes, unpack};
use real::store::Loaded;
use real::zq::Zq;

/// The round that lists the samples of the shares.
const LISTS: usize = 12;

/// The share of the engine key, from the recorded samples of the set-up.
pub fn share(first: &Run, sid: &[u8; 64], form: Form, own: &[i32]) -> Vec<Zq> {
    let places = form.keyed() + TIE_LANES + 1 + TOSSED;
    let samples = unpack::<Zq>(&first.sent[LISTS][VICTIM][..bytes::<Zq>(places)], places).expect("samples");
    let label = Label { setup: *sid, prover: VICTIM, run: *sid, using: Use::Setup };
    open::<Zq>(&label, own, &samples[..form.keyed()])
}

/// The play and its controls at T = 2. On a small form the cheater takes both roles, and two more controls
/// run. It gives the own secret as the cheater found it in the replay, and in the new set-up.
pub fn plays(
    name: &str,
    cast: &Cast,
    first: &Run,
    member: &dyn Fn(usize) -> Member,
    form: Form,
    refusals: &str,
) -> [Vec<i32>; 2] {
    let load = |run: &Run, i| Loaded::settled(&member(i), &run.of(i)[0], &run.of(i)[1]).expect("it loads");
    let held = |i| load(first, i).store().share()[..form.keyed()].to_vec();
    let (mut out, [long, count]) = ([Vec::new(), Vec::new()], [form.long(), form.keyed()]);
    let small = form != Form::SAMPLES;
    for cheater in 1..2 + small as usize {
        let honest = [3 - cheater, 3];
        let truth = true_key(honest, [&held(honest[0]), &held(honest[1])]);
        let read = |run: &Run| {
            let (mut old, new) = (load(first, cheater), load(run, cheater));
            let (a, b) = (old.facing(VICTIM).1, new.facing(VICTIM).1);
            let secret = own((&a.digits, &a.long), (&b.digits, &b.long));
            let found = share(first, old.store().sid(), form, &secret);
            let whole = key([VICTIM, cheater], [&found, &held(cheater)]);
            let known = agree(&secret, load(first, VICTIM).store().own());
            let (share, whole) = (agree(&found, &held(VICTIM)), agree(&whole, &truth));
            (format!("own secret {known}, share {share}, engine key {whole}"), secret)
        };
        let again = cast.replay(first, cheater, 0, 0).expect("the replay passes");
        let stored = if again.name == first.name { "the old name" } else { "a new name" };
        let (play, (line, secret)) = (format!("{name}, beside {}", role(cheater)), read(&again));
        let all =
            format!("own secret {long} of {long}, share {count} of {count}, engine key {count} of {count}");
        report(
            &format!("{play}: bytes and count repeat"),
            &format!("party 0 stores under {stored}; {line}"),
            &format!("party 0 stores under the old name; {all}"),
        );
        report(&format!("{play}: control, the replay"), &cast.refusals(first, cheater), refusals);
        out[0] = secret;
        if small && cheater == 1 {
            let (old, new) = (load(first, cheater), load(&cast.unchanged(first, cheater), cheater));
            let same = agree(&new.facing(VICTIM).1.digits, &old.facing(VICTIM).1.digits);
            report(
                &format!("{play}: control, the root stays"),
                &format!("old digits {same}"),
                "old digits 20 of 20",
            );
            let (line, secret) = read(&cast.second(cheater));
            let none = format!("share 0 of {count}, engine key 0 of {count}");
            let rest = line.split_once(", ").expect("two parts").1;
            report(&format!("{play}: control, a new set-up"), rest, &none);
            out[1] = secret;
        }
    }
    out
}
