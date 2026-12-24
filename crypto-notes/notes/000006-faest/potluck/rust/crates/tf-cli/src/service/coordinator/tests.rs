//! The coordinator's decisions, against parties in this process whose conduct each test sets.

use super::*;
use crate::home::write;
use faest::SecretKey;
use std::net::TcpListener;
use std::path::PathBuf;
use tf_mpc::clear::Clear;
use tf_tcp::Profile;
use tf_threshold::{KeyShare, MemoryStore, keygen, potluck};

#[derive(Clone, Copy)]
enum Conduct {
    Honest,
    Refuses,
    /// Damages its answer in round 1, so that everyone declines round 2.
    Lies,
    Silent,
}

struct Signer {
    key: KeyShare,
    store: MemoryStore,
    conduct: Mutex<Conduct>,
    /// The calls to discard so far, each with its number of sids.
    discards: Mutex<Vec<usize>>,
    /// Its answer to the next call to presign.
    batch: Mutex<Option<Vec<u8>>>,
}

impl Signer {
    fn answer(&self, call: Call) -> Option<Vec<u8>> {
        let (Self { key, store, .. }, conduct) = (self, *lock(&self.conduct));
        match (call, conduct) {
            (Call::Discard(sids), _) => {
                lock(&self.discards).push(sids.len());
                Some(Vec::new())
            }
            (Call::List, _) => Some(store.ready().concat()),
            (Call::Presign { .. }, _) => lock(&self.batch).take(),
            (Call::Round1(_), Conduct::Refuses) => None,
            (_, Conduct::Silent) => {
                sleep(Duration::from_secs(5));
                None
            }
            (Call::Round1(order), _) => {
                let mut share = potluck::round1(key, store, &order).ok()?.to_bytes();
                share[usize::from(key.me())] ^= u8::from(matches!(conduct, Conduct::Lies));
                Some(share)
            }
            (Call::Round2 { sid, ticket, message }, _) => {
                Some(potluck::round2(key, store, sid, message, &ticket).ok()?.to_bytes())
            }
        }
    }

    fn serve(self: Arc<Self>, listener: TcpListener, key: [u8; 32]) {
        let (board, address) = (Switchboard::new(Profile::LOOPBACK), listener.local_addr().unwrap());
        let channel = wire::channel(self.key.me(), [None, Some(Peer { address, key })], Profile::LOOPBACK);
        let connections = board.expect(&channel).unwrap();
        board.listen(listener);
        for (_, mut link) in connections {
            let signer = Arc::clone(&self);
            std::thread::spawn(move || {
                while let Ok(Some(call)) = wire::receive(&mut *link, wire::MAX_CALL) {
                    let answer = signer.answer(Call::from_bytes(&call).unwrap());
                    drop(wire::send(&mut *link, answer.as_deref()));
                }
            });
        }
    }
}

/// A directory for a coordinator of a key with threshold 2.
struct Hub {
    directory: PathBuf,
    addresses: String,
    signers: Vec<Arc<Signer>>,
}

impl Hub {
    fn new(parties: usize) -> Self {
        let directory = std::env::temp_dir().join(format!("tf-hub-{}", hex(&os_random::<16>())));
        fs::create_dir(&directory).unwrap();
        let secret = SecretKey::generate(Scheme { params: EM_128F, variant: Variant::Prime });
        write(&directory.join("public.key"), &secret.public_key().to_bytes()).unwrap();
        let (mut addresses, mut signers) = (Vec::new(), Vec::new());
        for key in keygen::split(&secret, 2, parties).unwrap() {
            let (listener, channel_key) = (TcpListener::bind("127.0.0.1:0").unwrap(), os_random());
            write(&directory.join(format!("channel-{}.key", key.me())), &channel_key).unwrap();
            addresses.push(listener.local_addr().unwrap().to_string());
            let (store, conduct) = (MemoryStore::new(&key), Mutex::new(Conduct::Honest));
            let signer =
                Arc::new(Signer { key, store, conduct, discards: Mutex::default(), batch: Mutex::default() });
            signers.push(Arc::clone(&signer));
            std::thread::spawn(move || signer.serve(listener, channel_key));
        }
        Self { directory, addresses: addresses.join(","), signers }
    }

    fn open(&self, settings: &str) -> Result<Coordinator> {
        let config = format!("addresses = {}\nstock = 0\n{}", self.addresses, settings.replace(';', "\n"));
        Coordinator::open(&self.directory, Options::from_text(&config)?)
    }

    /// A coordinator that has heard from every party and has `count` presignatures.
    fn start(&self, rule: &str, count: usize) -> Coordinator {
        let coordinator =
            self.open(&format!("threshold = 2;timeout-ms = 60000;reuse-rule = {rule}")).unwrap();
        let everyone = PartySet::all(self.signers.len());
        let batches = tf_net::memory::run(self.signers.len(), |net| {
            let (signer, request) = (&self.signers[net.me()], Request::new(everyone, everyone, count));
            potluck::presign(&mut Clear::new(net, [1; 32]), &signer.key, &signer.store, &request).unwrap()
        });
        batches[0].iter().for_each(|made| coordinator.stock.add(made.sid(), &made.to_bytes()).unwrap());
        let calls: Vec<_> = everyone.iter().map(|party| (party, Call::Discard(&[]))).collect();
        eventually(|| {
            coordinator.ask(&calls, coordinator.timeout);
            everyone.iter().all(|party| coordinator.is_up(party))
        });
        coordinator
    }

    fn set(&self, party: usize, conduct: Conduct) {
        *lock(&self.signers[party].conduct) = conduct;
    }
}

impl Drop for Hub {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.directory).unwrap();
    }
}

fn eventually(mut condition: impl FnMut() -> bool) {
    let started = Instant::now();
    while !condition() {
        assert!(started.elapsed() < Duration::from_secs(60));
        sleep(REST);
    }
}

fn suspects(coordinator: &Coordinator) -> Vec<Vec<PartyId>> {
    lock(&coordinator.failures).iter().map(|(_, suspects)| suspects.iter().collect()).collect()
}

#[test]
fn settings_are_checked_up_to_their_limits() {
    let mut hub = Hub::new(5);
    for (settings, complaint) in [
        ("threshold = 3;batch = 1024", None),
        ("threshold = 2;committee = 0,2,4;signers = 2,4", None),
        ("threshold = 2", None),
        ("threshold = 1", Some("out of range")),
        ("threshold = 6", Some("out of range")),
        ("threshold = 2;batch = 0", Some("out of range")),
        ("threshold = 2;batch = 1025", Some("out of range")),
        ("threshold = 3;committee = 0,1,2,3", Some("no honest majority")),
        ("threshold = 2;committee = 0,1,2,5", Some("invalid committee")),
        ("threshold = 2;committee = 0,1,2;signers = 0,1,3", Some("invalid signers")),
        ("threshold = 2;signers = 0,1,1", Some("invalid signers")),
        ("threshold = 2;signers = 0", Some("invalid signers")),
    ] {
        let error =
            hub.open(&format!("{settings};reuse-rule = overlap")).err().map(|error| error.to_string());
        assert_eq!(error.is_some(), complaint.is_some(), "{settings}: {error:?}");
        assert!(error.unwrap_or_default().contains(complaint.unwrap_or_default()), "{settings}");
    }
    for (parties, complaint) in [(32, "channel-5.key"), (33, "out of range"), (34, "out of range")] {
        hub.addresses = vec!["127.0.0.1:1"; parties].join(",");
        assert!(hub.open("threshold = 2").err().unwrap().to_string().contains(complaint), "{parties}");
    }
}

#[test]
fn the_longest_message_is_read_and_a_longer_line_ends_the_connection() {
    let hub = Hub::new(3);
    let coordinator = hub.open("threshold = 2;reuse-rule = overlap").unwrap();
    for (digits, answer) in [(0, "error no quorum that is up has a presignature\n"), (1, ""), (2, "")] {
        let (mut client, server) = UnixStream::pair().unwrap();
        std::thread::scope(|scope| {
            scope.spawn(|| coordinator.serve(server).unwrap());
            drop(writeln!(client, "sign {}", "0".repeat(2 * wire::MAX_MESSAGE + digits)));
            client.shutdown(std::net::Shutdown::Write).unwrap();
            assert_eq!(std::io::read_to_string(&client).unwrap_or_default(), answer);
        });
    }
}

#[test]
fn blame_goes_to_the_absent_or_else_to_the_whole_quorum_and_success_lifts_it() {
    let hub = Hub::new(4);
    let mut coordinator = hub.start("external", 1);
    let presignature = coordinator.stock.take(&coordinator.key, false, |_| Some(0)).unwrap().unwrap();
    let attempt = |coordinator: &Coordinator, quorum: [PartyId; 2]| {
        let mut unwilling = Vec::new();
        let signature = coordinator.attempt(&presignature, PartySet::new(quorum), b"m", &mut unwilling);
        (signature.is_some(), unwilling)
    };
    hub.set(0, Conduct::Refuses);
    hub.set(1, Conduct::Lies);
    assert_eq!(attempt(&coordinator, [0, 2]), (false, vec![0]));
    assert_eq!(attempt(&coordinator, [1, 2]), (false, vec![]));
    assert_eq!(suspects(&coordinator), [vec![0], vec![1, 2]]);
    assert_eq!(attempt(&coordinator, [2, 3]), (true, vec![]));
    assert_eq!(suspects(&coordinator), [[0], [1]]);

    hub.set(3, Conduct::Silent);
    coordinator.timeout = Duration::from_secs(2);
    assert!(matches!(attempt(&coordinator, [2, 3]), (false, unwilling) if unwilling.contains(&3)));
    assert_eq!(coordinator.attempts.load(Relaxed), 4);
}

#[test]
fn recent_suspects_are_avoided_while_there_is_a_choice() {
    let hub = Hub::new(4);
    let coordinator = hub.start("external", 1);
    let mut taken = Vec::new();
    let mut choices = |tried: &[PartySet], unwilling: &[PartyId]| -> HashSet<_> {
        let quorums = (0..300).map(|_| coordinator.choose(&mut taken, tried, unwilling).unwrap());
        quorums.map(|quorum| quorum.map(|quorum| quorum.iter().collect::<Vec<_>>())).collect()
    };
    let sets = |quorums: &[[PartyId; 2]]| quorums.iter().map(|quorum| Some(quorum.to_vec())).collect();
    assert_eq!(choices(&[], &[]).len(), 6);
    assert_eq!(choices(&[], &[1]), sets(&[[0, 2], [0, 3], [2, 3]]));
    assert_eq!(choices(&[], &[0, 1, 2]), [None].into());

    let ago = |seconds| Instant::now() - Duration::from_secs(seconds);
    let failures = [(ago(61), vec![3]), (ago(30), vec![0, 1]), (ago(1), vec![]), (ago(0), vec![1])];
    *lock(&coordinator.failures) = failures.map(|(time, suspects)| (time, PartySet::new(suspects))).into();
    assert_eq!(choices(&[], &[]), sets(&[[2, 3]]));
    assert_eq!(suspects(&coordinator), [vec![0, 1], vec![1]]);
    assert_eq!(choices(&[], &[3]), sets(&[[0, 2]]));
    assert!(choices(&[PartySet::new([2, 3])], &[]).is_superset(&sets(&[[0, 2], [0, 3]])));
    assert_eq!((taken.len(), coordinator.stock.count()), (1, 0));
}

#[test]
fn an_allotted_presignature_is_chosen_for_its_quorum() {
    let hub = Hub::new(3);
    let coordinator = hub.start("allot", 12);
    let quorums = || coordinator.stock.sids().into_iter().map(|sid| allotted(&sid, coordinator.pool, 2));
    let last = quorums().next_back().unwrap();
    let suspect = coordinator.pool.iter().find(|&party| !last.contains(party)).unwrap();
    lock(&coordinator.failures).push((Instant::now(), PartySet::new([suspect])));
    let mut taken = Vec::new();
    assert_eq!(coordinator.choose(&mut taken, &[], &[]).unwrap(), Some(last));
    assert_eq!(allotted(&taken[0].sid(), coordinator.pool, 2), last);

    // If that quorum has been tried, the oldest presignature of another one is next.
    let other = quorums().find(|&quorum| quorum != last);
    assert_eq!(coordinator.choose(&mut taken, &[last], &[]).unwrap(), other);
    assert_eq!(coordinator.choose(&mut taken, &[], &[0, 1]).unwrap(), None);
}

#[test]
fn signing_gives_up_after_twice_as_many_attempts_as_there_are_signers() {
    let hub = Hub::new(7);
    let coordinator = hub.start("external", 2);
    (0..7).for_each(|party| hub.set(party, Conduct::Lies));
    assert_eq!(coordinator.sign(b"m").err().unwrap().to_string(), "no quorum signed");
    assert_eq!([&coordinator.attempts, &coordinator.taken].map(|count| count.load(Relaxed)), [14, 1]);
    (0..7).for_each(|party| hub.set(party, Conduct::Honest));
    assert!(coordinator.sign(b"m").is_ok());
    assert_eq!([&coordinator.attempts, &coordinator.taken].map(|count| count.load(Relaxed)), [15, 2]);
    assert!(coordinator.spent.iter().all(|spent| lock(spent).len() == 2));
}

#[test]
fn cleaning_waits_for_what_was_running() {
    let hub = Hub::new(3);
    let coordinator = hub.open("threshold = 2;reuse-rule = overlap").unwrap();
    let ((started, start), done) = (mpsc::channel(), AtomicUsize::new(0));
    std::thread::scope(|scope| {
        scope.spawn(|| {
            coordinator.while_running(|| {
                started.send(()).unwrap();
                sleep(20 * REST);
                done.store(1, Relaxed);
            })
        });
        start.recv().unwrap();
        coordinator.outlast_running();
        assert_eq!(done.load(Relaxed), 1);
    });
    assert!(lock(&coordinator.running).is_empty());
}

#[test]
fn a_party_is_called_often_and_given_no_more_than_one_call_holds() {
    let hub = Hub::new(3);
    let coordinator = hub.open("threshold = 2;reuse-rule = overlap;timeout-ms = 4000").unwrap();
    let most = wire::MAX_MESSAGE / 32;
    *lock(&coordinator.spent[1]) = vec![[0; 32]; most + 100];
    let started = Instant::now();
    std::thread::spawn(move || coordinator.keep_in_touch(1));
    eventually(|| lock(&hub.signers[1].discards).len() >= 2);
    assert_eq!(lock(&hub.signers[1].discards)[..2], [most, 0]);
    assert!((1..12).contains(&started.elapsed().as_secs()));
}

#[test]
fn the_longest_message_is_signed_and_a_file_under_another_name_is_passed_over() {
    let hub = Hub::new(3);
    let coordinator = hub.start("overlap", 2);
    let [first, second] = [0, 1].map(|i| hub.directory.join("stock").join(hex(&coordinator.stock.sids()[i])));
    fs::copy(second, first).unwrap();
    assert!(coordinator.sign(&vec![1; wire::MAX_MESSAGE]).is_ok());
    assert_eq!(coordinator.stock.count(), 0);
}

#[test]
fn a_refill_needs_equal_copies_from_all_and_starts_only_when_the_stock_is_short() {
    let hub = Hub::new(3);
    let mut coordinator = hub.start("overlap", 3);
    let take = || coordinator.stock.take(&coordinator.key, true, |_| Some(0)).unwrap().unwrap().to_bytes();
    let batch = [take(), take()].concat();
    let offer = |copies: [Option<&[u8]>; 3]| {
        hub.signers.iter().zip(copies).for_each(|(signer, copy)| *lock(&signer.batch) = copy.map(Vec::from));
    };
    for odd in 0..3 {
        for copy in [None, Some(&batch[1..])] {
            offer(std::array::from_fn(|party| if party == odd { copy } else { Some(&batch[..]) }));
            assert!(coordinator.refill(2).is_err() && coordinator.stock.count() == 1);
        }
    }

    offer([Some(&batch[..]); 3]);
    (coordinator.target, coordinator.batch, coordinator.expected) = (2, 2, Mutex::new(1));
    let coordinator = Arc::new(coordinator);
    let stocking = Arc::clone(&coordinator);
    std::thread::spawn(move || stocking.keep_stocked());
    sleep(30 * REST);
    assert_eq!(coordinator.status(), r#"{"up":[0, 1, 2],"stock":1,"made":0,"taken":0,"attempts":0}"#);
    *lock(&coordinator.expected) = 0;
    eventually(|| coordinator.made.load(Relaxed) == 2);
    eventually(|| *lock(&coordinator.expected) == 0);
    assert_eq!(coordinator.stock.count(), 3);
}

#[test]
fn nothing_is_refilled_while_a_member_has_not_been_heard() {
    let hub = Hub::new(3);
    let mut coordinator = hub.open("threshold = 2;reuse-rule = overlap;timeout-ms = 60000").unwrap();
    coordinator.target = 1;
    eventually(|| matches!(coordinator.ask(&[(1, Call::List)], coordinator.timeout)[0].1, Answer::Given(_)));
    assert!(coordinator.status().starts_with(r#"{"up":[1],"#));
    *lock(&hub.signers[1].batch) = Some(Vec::new());
    std::thread::spawn(move || coordinator.keep_stocked());
    sleep(30 * REST);
    assert!(lock(&hub.signers[1].batch).is_some());
}

#[test]
fn suspicion_does_not_change_an_allotted_quorum() {
    let hub = Hub::new(3);
    let coordinator = hub.start("allot", 12);
    for _ in 0..12 {
        let mut taken = Vec::new();
        let quorum = coordinator.choose(&mut taken, &[], &[]).unwrap();
        assert_eq!(quorum, Some(allotted(&taken[0].sid(), coordinator.pool, 2)));
    }
}

#[test]
fn a_secret_counts_as_lost_only_after_refills_and_signings_have_ended() {
    let hub = Hub::new(3);
    let coordinator = Arc::new(hub.start("overlap", 2));
    let [arriving, lost] =
        [(); 2].map(|()| coordinator.stock.take(&coordinator.key, false, |_| Some(0)).unwrap().unwrap());
    // A refill is running, and a signing begins while the cleaner waits for it.
    *lock(&coordinator.running) = vec![Instant::now() + 50 * REST, Instant::now()];
    let cleaner = Arc::clone(&coordinator);
    std::thread::spawn(move || cleaner.keep_clean(0));
    sleep(60 * REST);
    coordinator.stock.add(arriving.sid(), &arriving.to_bytes()).unwrap();
    lock(&coordinator.running).pop();
    sleep(20 * REST);
    assert!(lock(&coordinator.spent[0]).is_empty());
    lock(&coordinator.running).pop();
    eventually(|| !lock(&coordinator.spent[0]).is_empty());
    sleep(20 * REST);
    assert_eq!(*lock(&coordinator.spent[0]), [lost.sid()]);
}

#[test]
fn only_the_external_rule_waits_for_the_disk_before_it_uses_a_presignature() {
    for (rule, expected) in [("external", "stock"), ("overlap", "")] {
        let hub = Hub::new(3);
        let (coordinator, root) = (hub.start(rule, 1), hub.directory.canonicalize().unwrap());
        crate::sync_tests::synced(&root);
        coordinator.choose(&mut Vec::new(), &[], &[]).unwrap();
        assert_eq!(crate::sync_tests::synced(&root), expected);
    }
}

#[test]
fn each_line_gets_its_answer() {
    let hub = Hub::new(3);
    let coordinator = hub.open("threshold = 2;reuse-rule = overlap").unwrap();
    let (mut client, server) = UnixStream::pair().unwrap();
    client.write_all(b"status\nsign 0\nstatus").unwrap();
    client.shutdown(std::net::Shutdown::Write).unwrap();
    coordinator.serve(server).unwrap();
    let expected = format!("ok {}\nerror expected 'sign HEX' or 'status'\n", coordinator.status());
    assert_eq!(std::io::read_to_string(client).unwrap(), expected);
}

#[test]
fn a_line_is_forgotten_once_it_is_answered() {
    let hub = Hub::new(3);
    let coordinator = hub.open("threshold = 2;reuse-rule = overlap").unwrap();
    let (mut client, server) = UnixStream::pair().unwrap();
    client.write_all(b"status\nstatus\n").and(client.shutdown(std::net::Shutdown::Write)).unwrap();
    coordinator.serve(server).unwrap();
    assert_eq!(std::io::read_to_string(&client).unwrap().matches("ok {").count(), 2);
}
