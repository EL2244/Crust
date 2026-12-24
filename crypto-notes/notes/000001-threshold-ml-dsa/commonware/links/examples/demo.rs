//! Two peers with ML-DSA-65 identities open a link over TCP and exchange a message.
use chain_links::{
    identity::{NamedKey, PrivateKey},
    links,
};
use commonware_cryptography::Signer as _;
use commonware_runtime::{Listener as _, Network as _, Runner as _, Spawner as _, Supervisor as _, tokio};
use commonware_stream::Upgrader as _;
use commonware_utils::union_unique;
use harness::{seed, stock};

const NAMESPACE: &[u8] = b"demo";

fn main() {
    let key: PrivateKey = PrivateKey::new(&seed::fresh());
    let (dialer, listener) = (NamedKey::from(key.clone()), NamedKey::from(PrivateKey::new(&seed::fresh())));
    let (name_d, name_l) = (dialer.public_key(), listener.public_key());
    println!("dialer   {name_d}\nlistener {name_l}");

    let config = tokio::Config::new();
    let folder = config.storage_directory().clone();
    tokio::Runner::new(config).start(|context| async move {
        let mut socket = context.bind("127.0.0.1:0".parse().unwrap()).await.unwrap();
        let address = socket.local_addr().unwrap();
        let server = context.child("listener").spawn(move |context| async move {
            let (_, sink, stream) = socket.accept().await.unwrap();
            let admit = |name| async move { name == name_d };
            let link = links(listener).listen(context, NAMESPACE, 1024, admit, stream, sink);
            let (peer, _, mut receiver) = link.await.unwrap();
            let message = receiver.recv().await.unwrap().coalesce();
            println!("received {:?} from {peer}", String::from_utf8_lossy(message.as_ref()));
        });
        let (sink, stream) = context.dial(address).await.unwrap();
        let link = links(dialer).dial(context.child("dialer"), NAMESPACE, 1024, name_l, stream, sink);
        let (mut sender, _receiver) = link.await.unwrap();
        sender.send(&b"hello"[..]).await.unwrap();
        server.await.unwrap();
    });
    std::fs::remove_dir_all(folder).unwrap();

    let signature = key.sign(NAMESPACE, b"a peer record");
    stock::assert_verifies(&key.public_key(), &[], &union_unique(NAMESPACE, b"a peer record"), &signature);
    println!("three stock verifiers accept the identity's signature");
}
