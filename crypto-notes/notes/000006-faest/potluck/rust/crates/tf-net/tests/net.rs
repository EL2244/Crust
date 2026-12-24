//! Channels in memory, names of sessions and the meter.

use std::cell::Cell;
use std::time::Duration;
use tf_net::meter::{machine_time, process_cpu_time, thread_cpu_time};
use tf_net::{Error, Link, Net, Result, memory};

#[test]
fn messages_arrive_in_order_and_only_at_their_length() {
    let received = memory::run(3, |mut net| {
        assert!(net.parties() == 3 && net.peers().eq((0..3).filter(|&party| party != net.me())));
        let me = net.me() as u8;
        [net.exchange(&[me]).unwrap(), net.exchange(&[me, 9]).unwrap()]
    });
    let expected = [vec![vec![0], vec![1], vec![2]], vec![vec![0, 9], vec![1, 9], vec![2, 9]]];
    assert_eq!(received, vec![expected; 3]);
    for length in [1, 3] {
        memory::run(2, |mut net| {
            let peer = 1 - net.me();
            net.send(peer, &[0; 2]).unwrap();
            assert!(matches!(net.recv(peer, length), Err(Error::Abort("message length"))));
            net.exchange(&[]).unwrap();
        });
    }
    let mut alone = memory::named(memory::mesh(2).remove(1));
    assert!(matches!((alone.send(0, &[]), alone.recv(0, 0)), (Err(Error::Io(_)), Err(Error::Io(_)))));
}

#[test]
fn the_name_depends_on_the_members_and_on_all_that_is_bound() {
    let name = |members: &[u8], contexts: &[&[u8]]| {
        let mut net = Net::new(vec![None], members);
        contexts.iter().for_each(|context| net.bind(context));
        net.name()
    };
    let names =
        [name(b"a", &[]), name(b"b", &[]), name(b"a", &[b"x"]), name(b"b", &[b"x"]), name(b"a", &[b"y"])];
    assert_eq!(std::collections::HashSet::from(names).len(), names.len());
    assert_eq!(name(b"a", &[b"x"]), names[2]);
}

/// Gives each message its length as its depth, and 10 bytes of framing. Closing it waits at the barrier.
struct Framed<'a>(&'a std::sync::Barrier);

impl Link for Framed<'_> {
    fn send(&mut self, depth: u32, message: &[u8]) -> Result<()> {
        assert_eq!(depth, u32::from(message[0]));
        Ok(())
    }

    fn recv(&mut self, message: &mut [u8]) -> Result<u32> {
        Ok(message.len() as u32)
    }

    fn wire_length(&self, length: usize) -> usize {
        length + 10
    }
}

impl Drop for Framed<'_> {
    fn drop(&mut self) {
        self.0.wait();
    }
}

thread_local! {
    static CPU: Cell<Duration> = const { Cell::new(Duration::from_secs(100)) };
}

/// Also shows that the links close at once, since each waits for the other.
#[test]
fn costs_are_filed_under_the_current_labels() {
    static CLOSING: std::sync::Barrier = std::sync::Barrier::new(2);
    let link = || Some(Box::new(Framed(&CLOSING)) as Box<dyn Link>);
    let mut net = Net::with_cpu_clock(vec![link(), None, link()], b"", || CPU.get());
    let work = |seconds| CPU.set(CPU.get() + Duration::from_secs(seconds));
    net.send(0, &[1, 0]).unwrap();
    net.send(2, &[1]).unwrap();
    work(1);
    assert_eq!(net.meter().stage("second"), "setup");
    net.recv(0, 3).unwrap();
    work(2);
    assert_eq!(net.meter().activity("check"), "evaluate");
    net.recv(2, 5).unwrap();
    net.recv(2, 4).unwrap();
    std::thread::sleep(Duration::from_millis(20));
    assert_eq!(net.meter().activity("evaluate"), "check");
    net.recv(0, 7).unwrap();
    net.send(0, &[8]).unwrap();
    work(4);
    let summary = |net: &mut Net| -> Vec<_> {
        let costs = net.meter().take();
        assert!(costs.iter().all(|cost| cost.activity != "check" || cost.wall >= Duration::from_millis(20)));
        costs.iter().map(|c| (c.stage, c.activity, c.cpu.as_secs(), c.sent, c.received, c.rounds)).collect()
    };
    let expected = [
        ("setup", "evaluate", 1, 23, 0, 0),
        ("second", "evaluate", 6, 11, 30, 5),
        ("second", "check", 0, 0, 29, 2),
    ];
    assert_eq!(summary(&mut net), expected);
    net.send(0, &[8]).unwrap();
    assert_eq!(summary(&mut net), [("second", "evaluate", 0, 11, 0, 0)]);
}

#[test]
fn links_in_memory_have_no_framing() {
    let costs = memory::run(2, |mut net| net.exchange(&[0; 7]).map(|_| net.meter().take()).unwrap());
    assert!(costs.iter().all(|costs| (costs[0].sent, costs[0].received, costs[0].rounds) == (7, 7, 1)));
}

#[test]
fn the_clocks_measure_different_things() {
    let read = || [machine_time(), process_cpu_time(), thread_cpu_time()];
    let (before, busy) = (read(), Duration::from_millis(50));
    std::thread::spawn(move || while thread_cpu_time() < busy {}).join().unwrap();
    let [machine, process, thread] = std::array::from_fn(|clock| read()[clock] - before[clock]);
    assert!(machine >= busy / 2 && process >= busy / 2 && thread < busy / 2);
}

#[test]
fn errors_name_their_reason() {
    let io = Error::from(std::io::Error::other("gone"));
    let texts = [io, Error::Abort("a check"), Error::Refused("a reason")].map(|error| error.to_string());
    assert_eq!(texts, ["I/O error: gone", "aborted after a failed check: a check", "refused: a reason"]);
}

/// The wall clock can jump, and counts from 1970.
#[test]
fn the_machine_time_is_not_the_wall_clock() {
    assert!(machine_time() < std::time::UNIX_EPOCH.elapsed().unwrap() / 2);
}
