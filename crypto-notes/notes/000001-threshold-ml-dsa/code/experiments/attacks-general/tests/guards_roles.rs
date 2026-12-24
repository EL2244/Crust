//! One flipped bit in the matrix of a group, after its making, on rime-earned as built (trial row 201, a fixed set of
//! three). Signers test a sum over their group at Open. The coordinator holds the same kind of group and tests none.
//! Party 3 is corrupt and sends a false response. The adversary gains if the coordinator names another party.
#[path = "../../attacks-earned/tests/common/earned.rs"]
mod common;

use attacks_general::report;
use common::world::{Halt, LEAD, LIMITS, NOW, World};
use harness::seed::Seeds;
use harness::{Meter, Silence};
use rime_earned::{Abort, Coordinator, File, Host, plays};

/// The bytes of a response on this row.
const RESPONSE: usize = 3057;

fn play(name: &str, at_signer: bool, at_coordinator: bool, expected: bool) {
    let mut world = World::on(201, Seeds::Fixed("roles"), 1);
    let (gid, set) = (world.gid(), world.everyone());
    if at_signer {
        let (mut host, mut signer) = (Host::new(&[0; 32], &[9; 32], LIMITS), world.keys.signer(0));
        plays::strike_group(plays::group_of(&mut signer), 1);
        assert!(host.take_up(signer, NOW - 1));
        host.admit(&LEAD).unwrap();
        host.grant(&LEAD, &gid, 1 << 40).unwrap();
        host.install(&LEAD, &gid, &world.file).unwrap();
        world.hosts[0] = Some(host);
    }
    if at_coordinator {
        let mut group = world.keys.group();
        let file = File::install(&group, &world.file).unwrap();
        plays::strike_group(&mut group, 1);
        *world.coordinator = Coordinator::new(group, file).unwrap();
    }
    let mut meter = Meter::new(3);
    meter.tamper(|hop, mut message| {
        if hop.party == 2 && hop.from_party && message.len() == RESPONSE {
            message[40] ^= 1;
        }
        Some(message)
    });
    let end = world.sign(&mut meter, set, b"", b"m").err();
    let (gain, words) = match end {
        Some(Halt::Coordinator(Abort::Party(j))) => (j != 3, format!("the coordinator names party {j}")),
        Some(Halt::Party(i, Silence::Aborted(why))) => (false, format!("party {} stops with {why:?}", i + 1)),
        other => panic!("{other:?}"),
    };
    report(name, gain, expected, &words);
}

#[test]
fn a_fault_in_the_matrix() {
    play("control, no fault", false, false, false);
    play("the fault at signer 1", true, false, false);
    play("the fault at the coordinator", false, true, true);
}
