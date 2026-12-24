//! The TCP channels and the network emulation, through their public interface.

use std::io::{ErrorKind, Read, Write};
use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::thread;
use std::time::{Duration, Instant};
use tf_net::meter::thread_cpu_time;
use tf_net::{Error, Net, Result};
use tf_tcp::{Config, Profile, connect, local_mesh};

const SHORT: Duration = Duration::from_millis(300);

/// Runs each party on its own thread, after `adjust` has seen its number and configuration.
fn run<T: Send>(
    parties: usize,
    adjust: impl Fn(usize, &mut Config),
    party: impl Fn(Net) -> Result<T> + Sync,
) -> Vec<Result<T>> {
    let mut mesh = local_mesh(parties).unwrap();
    for (i, (_, config)) in mesh.iter_mut().enumerate() {
        config.timeout = Duration::from_secs(20);
        adjust(i, config);
    }
    thread::scope(|scope| {
        let threads: Vec<_> =
            mesh.iter().map(|(listener, config)| scope.spawn(|| party(connect(listener, config)?))).collect();
        threads.into_iter().map(|thread| thread.join().unwrap()).collect()
    })
}

fn all<T>(results: Vec<Result<T>>) -> Vec<T> {
    results.into_iter().map(Result::unwrap).collect()
}

fn message(sender: usize, length: usize) -> Vec<u8> {
    let mut bytes = vec![0; length];
    tf_core::Prg::new([sender as u8; 32]).fill(&mut bytes);
    bytes
}

fn timed_out<T>(result: Result<T>) -> bool {
    matches!(result, Err(Error::Io(error)) if error.kind() == ErrorKind::TimedOut)
}

#[test]
fn everyone_can_send_before_anyone_receives() {
    let lengths = [0, 1, 65535, 65536, 65537, 40 << 20, 3];
    all(run(
        3,
        |_, _| (),
        |mut net| {
            for length in lengths {
                let received = net.exchange(&message(net.me(), length))?;
                assert!((0..3).all(|party| received[party] == message(party, length)));
            }
            let cost = &net.meter().take()[0];
            assert_eq!((cost.rounds as usize, cost.sent), (lengths.len(), cost.received));
            Ok(())
        },
    ));
}

#[test]
fn leaving_delivers_the_backlog() {
    all(run(
        2,
        |_, _| (),
        |mut net| {
            let large = message(0, 50 << 20);
            if net.me() == 0 {
                return net.send(1, &large);
            }
            thread::sleep(SHORT);
            assert!(net.recv(0, large.len())? == large);
            assert!(
                matches!(net.recv(0, 1), Err(Error::Io(error)) if error.kind() == ErrorKind::UnexpectedEof)
            );
            Ok(())
        },
    ));
}

#[test]
fn parties_that_leave_with_unread_backlogs_do_not_wait_for_each_other() {
    let start = Instant::now();
    // Party 1 waits for a message that party 2 never sends; the other two give up mid-protocol.
    let results = run(
        3,
        |_, _| (),
        |mut net| match net.me() {
            0 => net.send(1, &vec![0; 50 << 20]),
            1 => net.recv(2, 1).map(drop),
            _ => net.send(0, &vec![0; 50 << 20]),
        },
    );
    assert!(results[1].is_err());
    run(2, |_, _| (), |mut net| net.send(1 - net.me(), &vec![0; 50 << 20]));
    assert!(start.elapsed() < Duration::from_secs(10));
}

#[test]
fn a_stalled_peer_costs_bounded_time_and_memory() {
    let adjust = |_, config: &mut Config| (config.timeout, config.backlog_limit) = (SHORT, 1 << 20);
    let (done, start) = (AtomicBool::new(false), Instant::now());
    all(run(3, adjust, |mut net| {
        if net.me() > 0 {
            while !done.load(Relaxed) && start.elapsed() < 20 * SHORT {
                thread::sleep(SHORT / 10);
            }
            return Ok(());
        }
        assert!(timed_out(net.recv(1, 1)));
        assert!(timed_out((0..64).try_for_each(|_| net.send(2, &[0; 1 << 20]))));
        done.store(true, Relaxed);
        Ok(())
    }));
}

#[test]
fn a_wrong_length_is_an_immediate_and_final_error() {
    for (sent, expected) in [(10, 11), (11, 10), (0, 1), (1, 0), (65536, 131072), (131072, 65536)] {
        let results = run(
            2,
            |_, _| (),
            |mut net| {
                if net.me() == 0 {
                    net.send(1, &vec![0; sent])?;
                    return net.recv(1, 0).map(drop);
                }
                assert!(matches!(net.recv(0, expected), Err(Error::Abort("message length"))));
                assert!(net.recv(0, sent).is_err() && net.send(0, &[]).is_err());
                Ok(())
            },
        );
        assert!(results[0].is_err() && results[1].is_ok());
    }
}

#[test]
fn parties_that_disagree_do_not_connect() {
    let changes: [fn(&mut Config); 3] = [
        |config| config.context.push(0),
        |config| config.profile = Profile::LAN,
        |config| config.peers[0].as_mut().unwrap().key[31] ^= 1,
    ];
    for change in changes {
        let adjust = |party, config: &mut Config| {
            config.timeout = SHORT;
            if party == 1 {
                change(config);
            }
        };
        assert!(run(2, adjust, |_| Ok(())).iter().all(Result::is_err));
    }
}

#[test]
fn one_key_for_two_peers_is_refused() {
    let adjust =
        |_, config: &mut Config| config.peers.iter_mut().flatten().for_each(|peer| peer.key = [1; 32]);
    assert!(run(3, adjust, |_| Ok(())).iter().all(|result| matches!(result, Err(Error::Refused(_)))));
}

#[test]
fn a_silent_peer_is_reported_as_a_timeout() {
    let mut mesh = local_mesh(2).unwrap();
    mesh[1].1.timeout = SHORT;
    assert!(timed_out(connect(&mesh[1].0, &mesh[1].1)));
}

#[test]
fn stray_callers_do_not_end_a_session() {
    let adjust = |_, config: &mut Config| {
        let Some(peer) = &config.peers[0] else { return };
        for (number, length) in [(0, 64), (1, 0), (1, 40), (1, 500), (2, 64), (u32::MAX, 64)] {
            let noise = [&number.to_le_bytes()[..], &message(0, length)].concat();
            TcpStream::connect(peer.address).unwrap().write_all(&noise).unwrap();
        }
    };
    all(run(2, adjust, |mut net| net.exchange(b"hello")));
}

/// Held by tests that open hundreds of sockets. Two at once would exceed the usual limit of 1024 file descriptors.
static MANY_SOCKETS: Mutex<()> = Mutex::new(());

/// More idle connections than a listener keeps, opened slowly enough for the kernel's queue.
fn silent_strangers(address: SocketAddr) -> [TcpStream; 300] {
    std::array::from_fn(|_| {
        thread::sleep(Duration::from_millis(1));
        TcpStream::connect(address).unwrap()
    })
}

#[test]
fn silent_strangers_do_not_delay_a_session() {
    let _alone = MANY_SOCKETS.lock();
    let mut mesh = local_mesh(3).unwrap();
    mesh.iter_mut().for_each(|(_, config)| config.timeout = Duration::from_secs(10));
    let party = |i: usize| connect(&mesh[i].0, &mesh[i].1)?.exchange(b"hello");
    thread::scope(|scope| {
        let listener = scope.spawn(|| party(0));
        let (_strangers, started) = (silent_strangers(mesh[0].0.local_addr().unwrap()), Instant::now());
        for thread in [scope.spawn(|| party(1)), scope.spawn(|| party(2)), listener] {
            thread.join().unwrap().unwrap();
        }
        assert!(started.elapsed() < Duration::from_secs(2));
    });
}

#[test]
fn a_silent_stranger_is_hung_up_on_before_the_session_times_out() {
    let mut mesh = local_mesh(2).unwrap();
    mesh[0].1.timeout = Duration::from_secs(60);
    thread::scope(|scope| {
        let listener = scope.spawn(|| connect(&mesh[0].0, &mesh[0].1).is_ok());
        let mut stranger = TcpStream::connect(mesh[0].0.local_addr().unwrap()).unwrap();
        stranger.set_read_timeout(Some(Duration::from_secs(20))).unwrap();
        let hung_up = matches!(stranger.read(&mut [0]), Ok(0));
        assert!(connect(&mesh[1].0, &mesh[1].1).is_ok() && listener.join().unwrap() && hung_up);
    });
}

#[test]
fn silent_strangers_do_not_push_out_a_caller_that_was_answered() {
    let _alone = MANY_SOCKETS.lock();
    let (mut mesh, middle) = (local_mesh(2).unwrap(), TcpListener::bind("127.0.0.1:0").unwrap());
    let address = mesh[0].0.local_addr().unwrap();
    mesh[0].1.timeout = Duration::from_secs(10);
    mesh[1].1.peers[0].as_mut().unwrap().address = middle.local_addr().unwrap();
    let party = |i: usize| connect(&mesh[i].0, &mesh[i].1)?.exchange(b"hello");
    thread::scope(|scope| {
        let parties = [scope.spawn(|| party(0)), scope.spawn(|| party(1))];
        let (caller, mut listener) = (middle.accept().unwrap().0, TcpStream::connect(address).unwrap());
        // The hello passes, and the answer is held back until the strangers have arrived.
        std::io::copy(&mut (&caller).take(4 + 1184 + 32), &mut listener).unwrap();
        listener.peek(&mut [0]).unwrap();
        let _strangers = silent_strangers(address);
        thread::scope(|scope| {
            scope.spawn(|| relay(&caller, &listener, None));
            relay(&listener, &caller, None);
        });
        assert!(parties.into_iter().all(|party| party.join().unwrap().is_ok()));
    });
}

#[test]
fn replayed_hellos_make_room_for_a_new_caller() {
    let _alone = MANY_SOCKETS.lock();
    let (mut mesh, mut hello) = (local_mesh(2).unwrap(), Vec::new());
    let address = mesh[0].0.local_addr().unwrap();
    assert!(connect(&mesh[1].0, &Config { timeout: SHORT, ..mesh[1].1.clone() }).is_err());
    mesh[0].0.accept().unwrap().0.read_to_end(&mut hello).unwrap();
    mesh[0].1.timeout = Duration::from_secs(10);
    thread::scope(|scope| {
        let listener = scope.spawn(|| connect(&mesh[0].0, &mesh[0].1).is_ok());
        let call = |pause| {
            let mut stream = TcpStream::connect(address).unwrap();
            thread::sleep(pause);
            stream.write_all(&hello).and_then(|()| stream.read_exact(&mut [0; 1152])).unwrap();
            stream
        };
        let mut replays = [Duration::ZERO; 300].map(call);
        call(SHORT);
        replays[0].set_read_timeout(Some(SHORT)).unwrap();
        assert_eq!(replays[0].read(&mut [0]).unwrap(), 0);
        assert!(connect(&mesh[1].0, &mesh[1].1).is_ok() && listener.join().unwrap());
    });
}

/// Copies one direction of a connection, flipping the byte at `flip`, and returns what it saw.
fn relay(mut from: &TcpStream, mut to: &TcpStream, flip: Option<usize>) -> Vec<u8> {
    let (mut seen, mut byte) = (Vec::new(), [0]);
    // On a busy machine a party can give up before it takes the relay's call.
    from.set_read_timeout(Some(Duration::from_secs(10))).unwrap();
    while from.read_exact(&mut byte).is_ok()
        && to.write_all(&[byte[0] ^ u8::from(flip == Some(seen.len()))]).is_ok()
    {
        seen.push(byte[0]);
    }
    let _ = to.shutdown(Shutdown::Write);
    seen
}

const SECRET: [u8; 16] = [0x5a; 16];

/// Exchanges `SECRET` through a relay. Returns, per party, whether it succeeded and what it was sent.
fn relayed(mesh: &[(TcpListener, Config)], flips: [Option<usize>; 2]) -> ([bool; 2], [Vec<u8>; 2]) {
    let middle = TcpListener::bind("127.0.0.1:0").unwrap();
    let mut configs = [0, 1].map(|party| mesh[party].1.clone());
    configs[1].peers[0].as_mut().unwrap().address = middle.local_addr().unwrap();
    let party = |i: usize| connect(&mesh[i].0, &configs[i]).and_then(|mut net| net.exchange(&SECRET)).is_ok();
    thread::scope(|scope| {
        let parties = [0, 1].map(|i| scope.spawn(move || party(i)));
        let caller = middle.accept().unwrap().0;
        drop(middle);
        let listener = TcpStream::connect(mesh[0].0.local_addr().unwrap()).unwrap();
        let seen = thread::scope(|scope| {
            let back = scope.spawn(|| relay(&listener, &caller, flips[1]));
            [relay(&caller, &listener, flips[0]), back.join().unwrap()]
        });
        (parties.map(|thread| thread.join().unwrap()), seen)
    })
}

fn impatient_pair() -> Vec<(TcpListener, Config)> {
    let mut mesh = local_mesh(2).unwrap();
    mesh.iter_mut().for_each(|(_, config)| config.timeout = 5 * SHORT);
    mesh
}

#[test]
fn every_part_of_a_connection_is_authenticated() {
    let (succeeded, seen) = relayed(&impatient_pair(), [None; 2]);
    assert_eq!((succeeded, seen.each_ref().map(Vec::len)), ([true; 2], [1252 + 40, 1152 + 40]));
    let _alone = MANY_SOCKETS.lock();
    for (victim, seen) in seen.iter().enumerate() {
        // The long ML-KEM fields in the middle are only sampled.
        let tail = seen.len() - 100;
        let positions: Vec<_> = (0..8).chain((8..tail).step_by(31)).chain(tail..tail + 100).collect();
        for positions in positions.chunks(75) {
            thread::scope(|scope| {
                for &position in positions {
                    let flips = [0, 1].map(|party| (party == victim).then_some(position));
                    scope.spawn(move || assert!(!relayed(&impatient_pair(), flips).0[victim]));
                }
            });
        }
    }
}

#[test]
fn keys_are_fresh_and_recordings_are_useless() {
    let mesh = impatient_pair();
    let (first, second) = (relayed(&mesh, [None; 2]).1, relayed(&mesh, [None; 2]).1);
    let mut payloads: Vec<_> =
        first.iter().chain(&second).map(|seen| &seen[seen.len() - 32..][..16]).collect();
    payloads.push(&SECRET);
    payloads.sort();
    payloads.dedup();
    assert_eq!(payloads.len(), 5);

    let mut replay = TcpStream::connect(mesh[0].0.local_addr().unwrap()).unwrap();
    replay.write_all(&first[0]).unwrap();
    assert!(matches!(connect(&mesh[0].0, &mesh[0].1), Err(Error::Abort(_))));
}

#[test]
fn profiles_round_trip_through_text() {
    for text in ["loopback", "lan", "wan", "100mbit-80ms", "0.5mbit-0.25ms", "0mbit-3ms"] {
        assert_eq!(text.parse::<Profile>().unwrap().to_string(), text);
    }
    assert_eq!("10000mbit-0.2ms".parse(), Ok(Profile::LAN));
    assert_eq!("0mbit-0ms".parse(), Ok(Profile::LOOPBACK));
    for text in ["", "100mbit", "-1mbit-1ms", "1mbit-NaNms", "infmbit-1ms"] {
        assert!(text.parse::<Profile>().is_err());
    }
}

/// The emulation is never faster than its model. The upper bounds are loose, and need to hold only once,
/// because tests share the machine; the `calibrate` example measures the actual overhead.
#[test]
fn emulation_follows_its_model_without_using_the_cpu() {
    let profile: Profile = "80mbit-20ms".parse().unwrap();
    // Party 0 sends `count` messages to each of two peers, then waits for both, `trips` times.
    for (trips, count, length, milliseconds) in [(10, 1, 1, 200), (10, 20, 1, 200), (1, 1, 1_000_000, 220)] {
        let measure = || {
            all(run(
                3,
                |_, config| config.profile = profile,
                |mut net| {
                    net.exchange(&[])?;
                    let (start, cpu) = (Instant::now(), thread_cpu_time());
                    for _ in 0..trips {
                        if net.me() == 0 {
                            (0..2 * count).try_for_each(|i| net.send(1 + i % 2, &vec![0; length]))?;
                            net.peers().try_for_each(|peer| net.recv_into(peer, &mut []))?;
                        } else {
                            (0..count).try_for_each(|_| net.recv(0, length).map(drop))?;
                            net.send(0, &[])?;
                        }
                    }
                    Ok((start.elapsed(), thread_cpu_time() - cpu))
                },
            ))
        };
        let model = Duration::from_millis(milliseconds);
        let in_time = |_| {
            let (wall, cpu) = measure()[0];
            assert!(model <= wall, "{wall:?} against {model:?}");
            wall < 2 * model && cpu < model / 4
        };
        assert!((0..20).any(in_time), "always much slower than {model:?}, or busy");
    }
}

#[test]
fn the_meter_separates_working_from_waiting() {
    let mut net = Net::new(vec![None], b"alone");
    net.meter().stage("work");
    let start = thread_cpu_time();
    while thread_cpu_time() - start < SHORT / 10 {}
    net.meter().stage("wait");
    thread::sleep(SHORT);
    let costs = net.meter().take();
    assert!(costs[1].cpu >= SHORT / 10 && costs[2].cpu < SHORT / 10 && costs[2].wall >= SHORT);
}

#[test]
fn a_caller_tries_again_and_reports_the_last_refusal() {
    let mut mesh = local_mesh(2).unwrap();
    thread::scope(|scope| {
        let caller = scope.spawn(|| connect(&mesh[1].0, &mesh[1].1).is_ok());
        (0..3).for_each(|_| drop(mesh[0].0.accept().unwrap()));
        assert!(connect(&mesh[0].0, &mesh[0].1).is_ok() && caller.join().unwrap());
    });

    mesh[1].1.timeout = SHORT;
    let listener = mesh[0].0.try_clone().unwrap();
    thread::spawn(move || listener.incoming().for_each(drop));
    // On a busy machine the last attempt can run out of time.
    assert!((0..10).any(|_| matches!(connect(&mesh[1].0, &mesh[1].1), Err(Error::Abort(_)))));
}

#[test]
fn a_broken_listener_is_an_error() {
    let (listener, config) = local_mesh(2).unwrap().remove(0);
    let same_socket = TcpStream::from(std::os::fd::OwnedFd::from(listener.try_clone().unwrap()));
    same_socket.shutdown(Shutdown::Read).unwrap();
    let result = connect(&listener, &config);
    assert!(matches!(result, Err(Error::Io(error)) if error.kind() == ErrorKind::InvalidInput));
}

#[test]
fn the_named_profiles_have_their_documented_rates() {
    assert_eq!(["10000mbit-0.2ms".parse(), "1000mbit-50ms".parse()], [Ok(Profile::LAN), Ok(Profile::WAN)]);
}
