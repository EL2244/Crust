//! Four parties make a key and move it to ten, of which seven must approve. These sign, also beside a cheater.
#[path = "support/net.rs"]
mod net;
use gyre::message::SHARES;
use gyre::task::Kind;
use harness::Meter;
use harness::seed::Seeds;
use net::Net;

fn main() {
    let (mut meter, mut net) = (Meter::new(12), Net::new(12, Seeds::Fresh));
    let mut first = net.group(&[0, 1, 2, 3], 3, 1);
    let sharing = net.keygen(&mut meter, &mut first).unwrap();
    println!("Four parties made an ML-DSA-65 key with no dealer.");
    let mut second = net.group(&[2, 3, 4, 5, 6, 7, 8, 9, 10, 11], 7, 3);
    let (sharing, erase) = net.reshare(&mut meter, &mut first, &mut second, &sharing).unwrap();
    assert!(erase);
    println!("The key moved to ten parties, and the old shares were erased.");
    let task = Net::task(&second, Kind::Sign, Some(&sharing), 8, 1);
    let made = net.sign_many(&mut meter, &mut second, &task, 1).unwrap();
    println!("Stock verifiers accept {made} signature(s).");
    net.parties[5].cheat = Some(|_, _, mut answer| {
        if answer[0] == SHARES && answer.len() > 1000 {
            answer[1] ^= 1;
        }
        Some(answer)
    });
    let made = net.sign_many(&mut meter, &mut second, &task, 1).unwrap();
    let named: Vec<_> = (1..=10).filter(|&s| second.book.lied[s - 1]).collect();
    assert_eq!(named, [4]);
    println!("Beside false shares they accept {made} more, and the coordinator names party {named:?}.");
}
