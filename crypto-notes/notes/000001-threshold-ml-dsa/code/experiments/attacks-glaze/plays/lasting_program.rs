//! A false program at all parties of glaze-lasting (specs/glaze-lasting.md, section 7). Five signers on row 207 and
//! dealt stores of the form for use. A block has 200 attempts in place of 2, so that six pools give 1,200 coins.
#[allow(dead_code)]
mod common;
#[allow(dead_code)]
#[path = "play/lead.rs"]
mod lead;

use common::play::{self, Play};
use glaze::params::UNITS_PER_LN2;
use glaze_joined::form::Form as Kind;
use glaze_joined::wire;
use glaze_lasting::member::Member;
use glaze_lasting::params::Form;
use glaze_proof::Fp;
use lead::{report, signed};

/// The judge adds the shares of u to each last opening, which gives the coin. A true coin lies under ln 2 with chance
/// 1/2, and reaches 3 ln 2 with chance 1/8.
#[test]
fn coins_and_signatures() {
    let (group, keys) = play::keys(Kind::PLAIN, 5, 200, false);
    let members = Vec::from_iter(keys.iter().map(|k| Member::of(&group, k).expect("a member")));
    let hosts = common::hosts(&group, common::dealt(Form::LATE, &members, &[3; 32]), keys);
    let (mut p, mut low, mut high, mut signatures) = (Play::on((group, hosts), 1, 1), 0, 0, 0);
    for _ in 0..6 {
        p.upto(p.request.rounds() - 1);
        let replies = p.close();
        assert!(p.deliver(&replies).iter().all(Option::is_none));
        let mut coins = wire::get_fps(&replies[0], 200).expect("last openings");
        for host in p.hosts.iter_mut() {
            coins.iter_mut().zip(host.signer.block_view(0).1).for_each(|(x, y): (&mut Fp, Fp)| *x += y);
        }
        low += coins.iter().filter(|x| x.to_u64() < UNITS_PER_LN2).count();
        high += coins.iter().filter(|x| x.to_u64() >= 3 * UNITS_PER_LN2).count();
        signatures += signed(&mut p).expect("no refusal") as usize;
        p.again();
    }
    let coins = format!("of 1200 coins {low} lie under ln 2 and {high} reach 3 ln 2");
    report("six pools", format!("no refusal, {signatures} signatures pass, {coins}"));
}
