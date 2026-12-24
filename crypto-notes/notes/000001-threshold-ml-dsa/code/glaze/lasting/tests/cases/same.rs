//! The steps that are those of the joined form give its bytes, and ML-DSA-65 signs too.
use crate::both;
use crate::common::host::Ask;
use crate::common::keys::{Signing, Source};
use crate::common::play::{self, Play, sent};
use crate::common::run::{Counts, Desk};
use crate::common::{self, SMALL, base};
use glaze_joined::form::Form as Kind;
use glaze_joined::{coordinator, pool};
use harness::meter::{Meter, Phase};
use harness::seed::Seeds;

#[test]
fn commit_reveal_and_score_give_the_bytes_of_the_joined_form() {
    both(|kind| {
        let (mut p, keys) = (Play::new(kind, 5, 2, 1, 1), play::keys(kind, 5, 2, true).1);
        p.upto(5);
        let (ready, public) = pool::dealt(&p.group, &keys, 1, &[1; 32], &|_| ()).expect("a pool");
        for (host, view) in p.hosts.iter_mut().zip(ready.iter().map(|r| r.view())) {
            host.signer.take_over(&public.sid, &view.toss, &view.seeds[0], &view.e);
        }
        let (mut signers, head) =
            (base::run::signers(&p.group, keys, ready), coordinator::commit_request(&public, 0));
        let cells = sent(p.ask(Ask::Commit, std::slice::from_ref(&head)));
        assert!(signers.iter_mut().zip(&cells).all(|(s, x)| s.commit(&head, &[7; 32]).as_ref() == Ok(x)));
        p.approve(b"m");
        let group = p.group.clone();
        let mut block = coordinator::Block::new(&group, &public, 0, &cells).expect("cells");
        let request = block.reveal_request();
        let seeds = sent(p.ask(Ask::Reveal, std::slice::from_ref(&request)));
        assert!(
            signers
                .iter_mut()
                .zip(&seeds)
                .all(|(s, x)| base::run::reveal(s, &request, b"m").as_ref() == Ok(x))
        );
        assert!(block.take_seeds(b"m", &seeds));
        let request = block.score_request((0..2).map(|k| block.steer(k)).collect());
        let scores = sent(p.ask(Ask::Score, std::slice::from_ref(&request)));
        assert!(signers.iter_mut().zip(&scores).all(|(s, x)| s.score(&request, &[7; 32]).as_ref() == Ok(x)));
    });
}

#[test]
fn seven_of_ten_sign_for_ml_dsa_65() {
    let seeds = Seeds::Fixed("65");
    let key = Signing::new(211, Kind::TOSSED, Source::Quick, seeds);
    let mut group = key.group.clone();
    let mut disks = common::dealt(SMALL, &key.members(), &[6; 32]);
    disks.truncate(7);
    let keys = key.keys(0);
    drop(key);
    let wide = std::sync::Arc::get_mut(&mut group).expect("one owner");
    (wide.row.core.per_block, wide.follows.score.level, wide.follows.score.window) =
        (2, 0, glaze::params::P as i64);
    let (mut hosts, mut meter) = (common::hosts(&group, disks, keys), Meter::new(10));
    let request = common::request(&group, &hosts, 2, 2);
    meter.begin(Phase::Online);
    let mut desk = Desk { meter: &mut meter, group: &group, hosts: &mut hosts, seeds };
    let signature = desk.first(&request, b"m", 0, 0, &mut Counts::default()).expect("a signature");
    assert_eq!(signature.len(), 3309);
}
