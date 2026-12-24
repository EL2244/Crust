//! A party, key holder or helper, as a server.

use super::lock;
use super::wire::{self, Call};
use crate::Result;
use crate::commands::{require_variant, round_price};
use crate::home::{Home, hex, naming, read_array};
use crate::options::Options;
use crate::store::FileStore;
use faest::Variant;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpListener;
use std::os::unix::fs::MetadataExt;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::{Arc, Mutex};
use std::thread::{Builder, ScopedJoinHandle};
use tf_mpc::Abb;
use tf_net::Link;
use tf_tcp::{Peer, Switchboard, check_keys};
use tf_threshold::potluck::{self, Order};
use tf_threshold::{KeyShare, NodeCode, Request, RoundPrice};

/// The most presignatures that a party holds.
pub(super) const MAX_STOCK: usize = 1 << 20;

/// The most connections from the coordinator, with room for those that it left behind in a crash.
pub const MAX_CONNECTIONS: usize = 2 * super::remote::MAX_CALLS;

/// One party's server.
pub struct Party {
    home: Home,
    key: KeyShare,
    store: FileStore,
    board: Arc<Switchboard>,
    /// The program that decides whether to sign a message. Without one, every message is signed.
    policy: Option<PathBuf>,
    round_price: RoundPrice,
    node_code: NodeCode,
    /// How many more presignatures may be in the making, which bounds the memory in use.
    capacity: Mutex<usize>,
}

/// Answers the coordinator until the process is stopped.
pub fn serve(options: Options) -> Result<()> {
    let party = Party::open(options)?;
    party.listen(|call| party.answer(call))
}

impl Party {
    /// Reads the options of `tfaest serve`.
    pub fn open(mut options: Options) -> Result<Self> {
        let mut home = Home::open(&mut options)?;
        let policy = Some(options.path("policy")?).filter(|policy| policy.as_os_str() != "sign-everything");
        let policy = policy.map(std::path::absolute).transpose()?;
        let capacity = Mutex::new(options.optional("capacity")?.unwrap_or(256));
        let round_price = round_price(&mut options)?;
        let node_code = options.choice("nodes", NodeCode::ALL)?.unwrap_or(NodeCode::Table);
        options.finish()?;
        home.reuse_rule()?;
        let (key, store) = home.load_key()?;
        require_variant(key.public_key(), Variant::Prime)?;
        home.fit_backend(home.everyone(), key.threshold())?;
        Ok(Self {
            board: Switchboard::new(home.network),
            home,
            key,
            store,
            policy,
            round_price,
            node_code,
            capacity,
        })
    }

    /// Gives each of the coordinator's calls to `answer`, on one thread per connection.
    pub fn listen(&self, answer: impl Fn(&Call) -> Result<Vec<u8>> + Sync) -> Result<()> {
        let converse = |mut link: Box<dyn Link>| -> tf_net::Result<()> {
            while let Some(call) =
                wire::receive(&mut *link, wire::MAX_CALL)?.as_deref().and_then(Call::from_bytes)
            {
                let answer = answer(&call).inspect_err(|error| eprintln!("party {}: {error}", self.key.me()));
                wire::send(&mut *link, answer.ok().as_deref())?;
            }
            Ok(())
        };
        // The coordinator always makes the call, so its address is never used.
        let address = self.home.address(self.key.me())?;
        let coordinator = Peer { address, key: read_array(&self.home.path("channel-coordinator.key"))? };
        let others = self.home.channels(self.home.everyone(), "")?.peers;
        check_keys(others.iter().flatten().chain([&coordinator]))?;
        let channel = wire::channel(self.key.me(), [None, Some(coordinator)], self.home.network);
        let connections = self.board.expect(&channel)?;
        self.board.listen(TcpListener::bind(address)?);
        std::thread::scope(|scope| {
            // If there is no room for a connection, or it fails, the coordinator calls again.
            let (places, mut threads) = (Arc::new(()), Vec::<ScopedJoinHandle<_>>::new());
            for (_, link) in connections.filter(|_| Arc::strong_count(&places) <= MAX_CONNECTIONS) {
                let place = Arc::clone(&places);
                threads.extract_if(.., |thread| thread.is_finished()).for_each(|thread| drop(thread.join()));
                threads.extend(Builder::new().spawn_scoped(scope, || drop((converse(link), place))));
            }
        });
        Ok(())
    }

    /// The honest answer to a call.
    pub fn answer(&self, call: &Call) -> Result<Vec<u8>> {
        let Self { key, store, .. } = self;
        Ok(match *call {
            Call::Presign { name, request } => self.presign(
                name,
                &Request { round_price: self.round_price, node_code: self.node_code, ..request },
            )?,
            Call::Round1(ref order) => {
                self.home.reuse_rule()?.check(key, store, order)?;
                self.consult_policy(order)?;
                potluck::round1(key, store, order)?.to_bytes()
            }
            Call::Round2 { sid, ref ticket, message } => {
                potluck::round2(key, store, sid, message, ticket)?.to_bytes()
            }
            Call::Discard(sids) => store.discard(sids).map(|()| Vec::new())?,
            Call::List => store.held().concat(),
        })
    }

    /// An exit status of 0 is not enough for consent, because a script that is cut short has it too.
    fn consult_policy(&self, &Order { sid, quorum, message }: &Order) -> Result<()> {
        let Some(program) = &self.policy else { return Ok(()) };
        let quorum = quorum.iter().map(|party| party.to_string()).collect::<Vec<_>>().join(",");
        let digest = hex(&self.key.public_key().mu(message));
        let consent = format!("consent {digest}\n");
        let stamp =
            || naming(program, program.metadata()).map(|file| (file.len(), file.ctime(), file.ctime_nsec()));
        let (before, mut command) = (stamp()?, Command::new(program));
        let mut policy =
            command.args([hex(&sid), quorum, digest]).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn()?;
        let (mut input, output) = policy.stdin.take().zip(policy.stdout.take()).expect("piped above");
        // Writing and reading go on together, so that neither pipe can fill up and block the other.
        let printed = std::thread::scope(|scope| -> std::io::Result<_> {
            let writer = Builder::new().spawn_scoped(scope, move || input.write_all(message))?;
            let mut printed = Vec::new();
            let read = BufReader::new(output.take(consent.len() as u64)).read_until(b'\n', &mut printed);
            match writer.join().expect("writing does not panic") {
                // The program may decide without reading the whole message.
                Err(error) if error.kind() != std::io::ErrorKind::BrokenPipe => Err(error),
                _ => read.map(|_| printed),
            }
        });
        if !policy.wait()?.success() {
            return Err("the policy refuses the request".into());
        }
        // A shell can run the start of one version of a script and the end of the next, skipping its checks.
        if stamp()? != before {
            return Err("the policy changed while it ran".into());
        }
        if printed? != consent.as_bytes() {
            return Err("the policy's output does not start with the line \"consent DIGEST\"".into());
        }
        Ok(())
    }

    fn presign(&self, name: [u8; 32], request: &Request) -> Result<Vec<u8>> {
        request.check(&self.key)?;
        {
            let mut capacity = lock(&self.capacity);
            let left = capacity
                .checked_sub(request.count)
                .filter(|_| self.store.count() + request.count <= MAX_STOCK);
            *capacity = left.ok_or("there is no room for more presignatures")?;
        }
        let presign = || {
            yield_to_signing();
            self.run_session(name, request).map_err(|error| error.to_string())
        };
        let result = std::thread::scope(|scope| {
            Builder::new().spawn_scoped(scope, presign).map(|thread| thread.join())
        });
        *lock(&self.capacity) += request.count;
        Ok(result?.map_err(|_| "presigning panicked")??)
    }

    fn run_session(&self, name: [u8; 32], request: &Request) -> Result<Vec<u8>> {
        let Self { home, key, .. } = self;
        let net =
            self.board.connect(&home.channels(request.committee, &format!("presign {}", hex(&name)))?)?;
        let presign = |abb: &mut dyn Abb| Ok(potluck::presign(abb, key, &self.store, request)?);
        let (presignatures, costs) = home.run_black_box(net, presign)?;
        home.report.write(key.me(), costs.into_iter())?;
        Ok(presignatures.iter().map(potluck::Presignature::to_bytes).collect::<Vec<_>>().concat())
    }
}

/// Lowers the priority of the calling thread, so that presigning does not hold up signing.
fn yield_to_signing() {
    unsafe extern "C" {
        safe fn nice(increment: std::ffi::c_int) -> std::ffi::c_int;
    }
    // On Linux this affects one thread, and raising the value cannot fail.
    nice(10);
}

#[cfg(test)]
#[test]
fn a_large_stock_leaves_room_for_a_large_batch() {
    use crate::home::write;
    use tf_threshold::{MAX_BATCH, PartySet, Store, keygen};
    assert_eq!(MAX_CONNECTIONS, 512);

    let home = std::env::temp_dir().join(format!("tf-party-{}", hex(&tf_core::prg::os_random::<16>())));
    std::fs::create_dir(&home).unwrap();
    let secret =
        faest::SecretKey::generate(faest::Scheme { params: faest::EM_128F, variant: Variant::Prime });
    let addresses = ["127.0.0.1:1"; 3].join(",");
    let config = format!("party = 2\nmembers = a,b,c\naddresses = {addresses}\nreuse-rule = overlap");
    write(&home.join("config"), config.as_bytes()).unwrap();
    write(&home.join("share.key"), &keygen::split(&secret, 2, 3).unwrap()[2].to_bytes()).unwrap();
    let options = format!("home = {}\npolicy = sign-everything\ncapacity = {MAX_BATCH}", home.display());
    let party = Party::open(Options::from_text(&options).unwrap()).unwrap();

    let record = |number: u16| (std::array::from_fn(|i| number.to_le_bytes()[i % 2]), vec![1].into());
    party.store.insert(&(0..1025).map(record).collect::<Vec<_>>()).unwrap();
    let error = party.presign([0; 32], &Request::new(PartySet::all(3), PartySet::all(3), MAX_BATCH));
    assert!(error.unwrap_err().to_string().contains("channel-0.key"));
    std::fs::remove_dir_all(home).unwrap();
}
