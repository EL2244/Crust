//! A party's server on edited calls from the coordinator.
#![no_main]

use std::fs;
use std::path::PathBuf;
use std::sync::LazyLock;
use tf_fuzz::group::{Group, MESSAGE};
use tf_fuzz::service::{self, party::Party, wire, wire::Call};
use tf_fuzz::{options::Options, reuse, store::FileStore};
use tf_net::Link;
use tf_threshold::potluck::Order;
use tf_threshold::{PartySet, Request, Store};

/// The directory of party 0 in the group of five, and its store before any call.
static HOME: LazyLock<(PathBuf, Vec<u8>)> = LazyLock::new(|| {
    let (home, group) = (tf_fuzz::directory(), Group::get(1));
    fs::write(home.join("share.key"), &*group.keys[0].to_bytes()).unwrap();
    let store = FileStore::open(home.join("store"), &group.keys[0]).unwrap();
    store.insert(&[(group.presignature.sid(), group.records[0].clone())]).unwrap();
    let store = fs::read(home.join("store")).unwrap();
    (home, store)
});

/// A channel that delivers these bytes.
struct Stream(std::vec::IntoIter<u8>);

impl Link for Stream {
    fn send(&mut self, _: u32, message: &[u8]) -> tf_net::Result<()> {
        Ok(self.0 = [self.0.as_slice(), message].concat().into_iter())
    }

    fn recv(&mut self, message: &mut [u8]) -> tf_net::Result<u32> {
        tf_net::ensure(message.len() <= self.0.len(), "length")?;
        Ok((message.fill_with(|| self.0.next().unwrap()), 0).1)
    }
}

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let (input, group, (home, store)) = (&mut tf_fuzz::Input(data), Group::get(1), &*HOME);
    let (key, sid, (name, rule)) = (&group.keys[0], group.presignature.sid(), reuse::RULES[input.below(3)]);
    let addresses = "addresses = [::1]:1, [::1]:2, [::1]:3, [::1]:4, [::1]:5";
    let config = format!("party = 0\nmembers = a, b, c, d, e\n{addresses}\nreuse-rule = {name}\n");
    fs::write(home.join("config"), config).unwrap();
    fs::write(home.join("store"), store).unwrap();
    let options = format!("home = {}\npolicy = sign-everything", home.display());
    let party = tf_fuzz::unlocked(|| Party::open(Options::from_text(&options)?)).unwrap();

    let (mut bound, mut erased) = (None, false);
    for _ in 0..=input.byte() % 4 {
        let quorum =
            if rule == reuse::Rule::Allot { reuse::allotted(&sid, key.holders(), 3) } else { key.holders() };
        let quorum = PartySet::from_bytes([quorum.to_bytes()[0] ^ input.byte(), 0, 0, 0]);
        let valid = match input.byte() % 5 {
            0 => Call::Round1(Order { sid, quorum, message: MESSAGE }),
            1 => Call::Round2 { sid, ticket: group.tickets[0], message: MESSAGE },
            2 => Call::Discard(&[[0; 32], sid]),
            3 => Call::List,
            _ => Call::Presign { name: sid, request: Request::new(quorum, quorum, 0) },
        };
        let mut link = Stream(Vec::new().into_iter());
        wire::send(&mut link, Some(&input.edit(&valid.to_bytes()))).unwrap();
        link = Stream(input.edit(link.0.as_slice()).into_iter());
        let Ok(Some(bytes)) = wire::receive(&mut link, wire::MAX_CALL) else { return };
        let Some(call) = service::parse(&bytes) else { return };
        assert_eq!(call.to_bytes(), bytes);
        // The target runs no MPC.
        if matches!(call, Call::Presign { request, .. } if request.check(key).is_ok()) {
            continue;
        }
        let answer = party.answer(&call).ok();
        match call {
            Call::Round1(Order { sid: asked, quorum, message }) => {
                let allowed = match rule {
                    reuse::Rule::Overlap => quorum.len() >= 4,
                    reuse::Rule::Allot => quorum == reuse::allotted(&sid, key.holders(), 3),
                    reuse::Rule::External => quorum.len() >= 3,
                };
                let allowed = allowed
                    && asked == sid
                    && !erased
                    && quorum.contains(0)
                    && quorum.is_subset(key.holders());
                assert_eq!(answer.is_some(), allowed && *bound.get_or_insert(message.to_vec()) == message);
            }
            Call::Round2 { sid: asked, ticket, message } => {
                assert_eq!(
                    answer.is_some(),
                    !erased && (asked, ticket, message) == (sid, group.tickets[0], MESSAGE)
                );
            }
            Call::Discard(sids) => erased |= sids.contains(&sid),
            Call::List => assert_eq!(answer.unwrap(), if erased { &[][..] } else { &sid }),
            Call::Presign { .. } => assert_eq!(answer, None),
        }
    }
});
