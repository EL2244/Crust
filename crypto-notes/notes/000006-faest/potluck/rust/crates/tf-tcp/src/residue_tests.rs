//! Handshakes and links leave no key behind.

use crate::handshake::{Handshake, Keys};
use crate::link::TcpLink;
use crate::local_mesh;
use crate::residue::{Heap::Searched, assert_cleared, both_ways};
use std::net::TcpStream;
use std::time::Instant;
use tf_net::Link;

#[test]
#[cfg_attr(debug_assertions, ignore = "builds with checks have other frames")]
fn handshakes_leave_no_key_behind() {
    both_ways(&[("link", 1), ("send", 1)], || {
        let mesh = local_mesh(2).unwrap();
        let (deadline, key) = (Instant::now() + mesh[0].1.timeout, mesh[0].1.peer(1).key);
        let secrets = |keys: &Keys| vec![key.into(), keys.sending.into(), keys.receiving.into()];
        let caller = TcpStream::connect(mesh[0].0.local_addr().unwrap()).unwrap();
        let called = mesh[0].0.accept().unwrap().0;
        let keys = std::thread::scope(|scope| {
            scope.spawn(|| {
                let answer =
                    || Handshake { stream: &called, config: &mesh[0].1, deadline }.answer(|_| true, || ());
                assert_cleared("answer", Searched, answer, |made| secrets(&made.as_ref().unwrap().1)).unwrap()
            });
            let call = || Handshake { stream: &caller, config: &mesh[1].1, deadline }.call(0);
            assert_cleared("call", Searched, call, |made| secrets(made.as_ref().unwrap())).unwrap()
        });
        let link = |stream, keys: &Keys| {
            assert_cleared(
                "link",
                Searched,
                || TcpLink::new(stream, keys, None, &mesh[1].1),
                |_| secrets(keys),
            )
        };
        let back = Keys { sending: keys.receiving, receiving: keys.sending };
        let (mut sender, mut receiver) = (link(caller, &keys).unwrap(), link(called, &back).unwrap());
        assert_cleared("send", Searched, || sender.send(0, &[1; 100]), |_| secrets(&keys)).unwrap();
        assert_cleared("recv", Searched, || receiver.recv(&mut [0; 100]), |_| secrets(&keys)).unwrap();
    });
}
