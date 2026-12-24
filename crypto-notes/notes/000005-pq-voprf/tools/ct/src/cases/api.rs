//! The public API as programs call it.
use sylvanite_core::params::{DIGEST_BYTES, SK_BYTES};
use crate::{Case, Env};
use sylvanite::rand_core::{TryCryptoRng, TryRng};
use sylvanite::{B192, Client, Coins, Error, Evaluator, MemoryStore, P192T, PublicKey, Server, Suite, V192, V192T, Validated, add_check, strip_check};
use sylvanite_core::params_ctx::Ctx;
use sylvanite_core::{pack, server, wire};
use sylvanite_ct::public_slice;

/// Hands out its bytes as they are, so that a seed fixes the run.
pub struct Rng(pub Vec<u8>);

impl Rng {
    /// Draws differ also if the secrets are zero.
    pub fn new(e: &mut Env, n: usize) -> Rng {
        Rng(e.secrets(n, |x| x as u8).iter().zip(0..).map(|(x, i): (_, u32)| x ^ (i % 251) as u8).collect())
    }
}

impl sylvanite::vectors::Unmixed for Rng {}
impl Coins for Rng {
    fn coins(&mut self, out: &mut [u8]) -> Result<(), Error> {
        let at = self.0.len() - out.len();
        out.copy_from_slice(&self.0[at..]);
        Ok(self.0.truncate(at))
    }
}

/// A caller's generator, whose bytes are mixed with the system's.
pub struct Mixed(pub Rng);

impl TryRng for Mixed {
    type Error = Error;
    fn try_next_u32(&mut self) -> Result<u32, Error> {
        unimplemented!()
    }
    fn try_next_u64(&mut self) -> Result<u64, Error> {
        unimplemented!()
    }
    fn try_fill_bytes(&mut self, out: &mut [u8]) -> Result<(), Error> {
        self.0.coins(out)
    }
}

impl TryCryptoRng for Mixed {}

fn mixed(e: &mut Env) {
    let (mut rng, mut out) = (Mixed(Rng(e.secrets(100, |x| x as u8))), [0; 100]);
    e.run(|| rng.coins(&mut out)).unwrap();
    e.show(&out)
}

/// The secret key of the test vectors, and its public key in short form.
pub fn keys<S: Suite>() -> (Vec<u8>, Vec<u8>) {
    macro_rules! v {
        ($($n:literal),*) => { [$(include_str!(concat!("../../../../vectors/", $n, ".json"))),*] };
    }
    let text = v!("P192T", "V192", "V192T", "B192")[S::ID as usize - 2];
    let hex = &text[text.find("\"sk\": \"").unwrap() + 7..];
    let sk: Vec<u8> = (0..SK_BYTES).map(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap()).collect();
    let cx = Ctx::new(S::PARAMS);
    let mut short = sk[..2].to_vec();
    pack::words_to_bytes(&wire::put_body(&cx, &server::load_sk(&cx, &sk).unwrap().key.body), &mut short);
    short.extend(&sk[3 + DIGEST_BYTES..SK_BYTES - DIGEST_BYTES]);
    (sk, short)
}

fn session<S: Suite>(e: &mut Env) {
    let (mut sk, short) = keys::<S>();
    let tag: &[u8] = if S::TAGGED { b"tag" } else { b"" };
    e.valid(&mut sk[2..2 + DIGEST_BYTES]);
    let server = e.run(|| Server::<S>::from_bytes(&sk)).unwrap();
    let key = PublicKey::<S>::from_short(&short, &Validated::from_protected_storage(server.key_ref())).unwrap();
    let inputs = e.secrets(20 * S::OUTPUTS, |x| x as u8);
    let inputs: Vec<&[u8]> = inputs.chunks(20).collect();
    let rng = &mut Rng(e.secrets(DIGEST_BYTES, |x| x as u8));
    let (request, state) = e.run(|| key.blind_batch(&inputs, tag, rng)).unwrap();
    public_slice(&request);
    let response = e.run(|| server.blind_evaluate(&request, tag)).unwrap();
    public_slice(&response);
    let out = e.run(|| state.finalize_batch(&response)).unwrap();
    let ek = e.run(|| server.evaluation_key());
    let ev = e.run(|| Evaluator::<S>::from_bytes(&ek)).unwrap();
    assert!(e.run(|| ev.verify(inputs[0], tag, out[0].as_bytes())));
    let wrong = e.secrets(DIGEST_BYTES, |x| x as u8);
    assert!(!e.run(|| ev.verify(inputs[0], tag, &wrong)));
    let again = e.run(|| ev.evaluate(inputs[0], tag)).unwrap();
    assert!(e.run(|| again.matches(out[0].as_bytes())));
    e.run(|| again.clone());
    let bytes = e.run(|| server.to_bytes());
    let stored = e.run(|| add_check(&bytes)).unwrap();
    e.run(|| strip_check(&stored)).unwrap();
    e.run(|| drop((server, ev, again)));
    e.show(out[0].as_bytes())
}

fn single(e: &mut Env) {
    let (sk, short) = keys::<V192>();
    let server = Server::<V192>::from_bytes(&sk).unwrap();
    let key = PublicKey::<V192>::from_short(&short, &Validated::from_protected_storage(server.key_ref())).unwrap();
    let input = e.secrets(20, |x| x as u8);
    let (request, state) = key.blind(&input, b"", &mut Rng(e.secrets(DIGEST_BYTES, |x| x as u8))).unwrap();
    public_slice(&request);
    let response = server.blind_evaluate(&request, b"").unwrap();
    let out = e.run(|| state.finalize(&response)).unwrap();
    e.show(out.as_bytes())
}

/// Refused requests and responses, and the other calls on a key.
fn refusals<S: Suite>(e: &mut Env) {
    let (mut sk, short) = keys::<S>();
    let tag: &[u8] = if S::TAGGED { b"tag" } else { b"" };
    e.valid(&mut sk[2..2 + DIGEST_BYTES]);
    let server = Server::<S>::from_bytes(&sk).unwrap();
    let key = PublicKey::<S>::from_short(&short, &Validated::from_protected_storage(server.key_ref())).unwrap();
    let (x, rng) = (e.secrets(20, |x| x as u8), &mut Rng::new(e, 2 * DIGEST_BYTES));
    let [(one, first), (mut two, second)] = [0; 2].map(|_| key.blind_batch(&[&x], tag, rng).unwrap());
    public_slice(&one);
    public_slice(&two);
    let mut response = e.run(|| server.blind_evaluate(&one, tag)).unwrap();
    public_slice(&response);
    assert_eq!(e.run(|| second.finalize_batch(&response)).is_err(), S::ID != P192T::ID);
    *response.last_mut().unwrap() ^= 1;
    drop(e.run(|| first.finalize_batch(&response)));
    two[one.len() / 2] ^= 1;
    drop(e.run(|| server.blind_evaluate(&two, tag)));
    e.run(|| server.evaluate(&x, tag)).unwrap();
    assert!(e.run(|| server.check_public_key(&short)).is_err());
    e.run(|| sylvanite_ct::guard::guarded(|| {
        // The claim lists the call that clears the core's flag, which the library does not make.
        let mut once = sylvanite_core::api::Server::load(S::ID, &sk).unwrap();
        once.skip_fault_check();
        once.blind_evaluate(&one, tag).unwrap();
    }));
}

/// Seed 0: all but the last byte are right, in an output, a check value and a test of an output.
fn near(e: &mut Env) {
    let (sk, ev, out, stored) = e.kept("key", |e| {
        let sk = keys::<P192T>().0;
        e.secret(&sk[2..2 + DIGEST_BYTES]);
        let ev = Evaluator::<P192T>::from_bytes(&Server::<P192T>::from_bytes(&sk).unwrap().evaluation_key()).unwrap();
        let (out, stored) = (ev.evaluate(b"x", b"tag").unwrap(), add_check(&sk).unwrap());
        (sk, ev, out, stored)
    });
    let (other, damaged) = (e.near(out.as_bytes()), [&sk[..], &e.near(&stored[sk.len()..])].concat());
    assert!(!e.run(|| out.matches(&other) | strip_check(&damaged).is_ok() | ev.verify(b"x", b"tag", &other)));
}

fn held<S: Suite>(e: &mut Env) {
    let (sk, short) = keys::<S>();
    let tag: &[u8] = if S::TAGGED { b"tag" } else { b"" };
    let server = Server::<S>::from_bytes(&sk).unwrap();
    let kref = server.key_ref();
    let list = [Validated::from_protected_storage(&kref.as_bytes()[..])];
    let mut c = Client::<S, _>::open_trusted(MemoryStore::default(), Default::default(), &list).unwrap();
    c.load(&short).unwrap();
    let inputs = e.secrets(20 * S::OUTPUTS, |x| x as u8);
    let inputs: Vec<&[u8]> = inputs.chunks(20).collect();
    let rng = &mut Rng::new(e, 2 * (DIGEST_BYTES + 8));
    let (_, other) = e.run(|| c.blind(&inputs, tag, 1 << 30, rng)).unwrap();
    let (request, job) = e.run(|| c.blind(&inputs, tag, 1 << 30, rng)).unwrap();
    public_slice(&request);
    let response = server.blind_evaluate(&request, tag).unwrap();
    let out = e.run(|| c.finalize(&job, &response, 1 << 30)).unwrap();
    e.run(|| c.cancel(other)).unwrap();
    e.show(out[0].as_bytes())
}

fn derive(e: &mut Env) {
    let master = e.secrets(DIGEST_BYTES, |x| x as u8);
    let seed = e.run(|| sylvanite::derive_seed::<P192T>(&master, b"label").unwrap());
    let kref = e.run(|| Server::<P192T>::from_seed(&seed)).unwrap().0.key_ref();
    let server = e.run(|| Server::<P192T>::from_seed_expecting(&seed, &kref)).unwrap().0;
    e.run(|| server.public_key()).unwrap();
    e.show(&seed[..])
}

fn generate(e: &mut Env) {
    let rng = &mut Rng::new(e, DIGEST_BYTES);
    let server = e.run(|| Server::<P192T>::generate(rng)).unwrap().0;
    e.show(&server.to_bytes())
}

pub fn cases() -> Vec<Case> {
    let c = |name, run| Case { name, run, timed: false };
    vec![
        c("api_p192t", session::<P192T> as fn(&mut Env)),
        c("api_v192", session::<V192>),
        c("api_v192t", session::<V192T>),
        c("api_b192", session::<B192>),
        c("api_single", single),
        c("api_client_v192t", held::<V192T>),
        c("api_client_b192", held::<B192>),
        c("api_refusals_p192t", refusals::<P192T>),
        c("api_refusals_v192", refusals::<V192>),
        c("x86_keygen_p192t", derive),
        c("x86_generate_p192t", generate),
        Case { name: "api_mixed", run: mixed, timed: true },
        Case { name: "api_near", run: near, timed: true },
    ]
}
