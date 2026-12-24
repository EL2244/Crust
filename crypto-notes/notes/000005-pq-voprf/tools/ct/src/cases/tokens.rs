use sylvanite_core::params::DIGEST_BYTES;
use crate::{Case, Env};
use sylvanite_core::{error::ApiError, params::REF_LEN, scheme::Scheme};
use sylvanite_tokens::accept::{Cell, Config};
use sylvanite_tokens::auth::{Offer, write_offer};
use sylvanite_tokens::desk::{self, Io};
use sylvanite_tokens::directory::{Directory, Entry};
use sylvanite_tokens::kind::{kind, response_media};
use sylvanite_tokens::machine::{Event, FORGET, REFILL, SHOW};
use sylvanite_tokens::{b64, json::write_directory, lists::dated, message::join_responses, mac, message::Challenge};

fn base64(e: &mut Env) {
    let m = e.secrets(sylvanite_tokens::message::TOKEN_LEN, |x| x as u8);
    e.shown(|| b64::decode(&b64::encode(&m)).unwrap());
}

fn record_mac(e: &mut Env) {
    let (k, m, t) = (e.bytes(), e.secrets(100, |x| x as u8), e.secrets(DIGEST_BYTES, |x| x as u8));
    e.shown(|| [mac::check(&k, &m, &t)]);
}

/// Seed 0: all but the last byte of the tag are right.
fn near_mac(e: &mut Env) {
    let (k, m) = (e.bytes(), e.secrets(100, |x| x as u8));
    let t = e.near(&mac::mac(&k, &m));
    e.shown(|| [mac::check(&k, &m, &t)]);
}

/// An OPRF whose requests and outputs are secret.
struct Toy;
type Out<T> = Result<T, ApiError>;

impl Scheme for Toy {
    type Key = ();
    type State = Vec<u8>;
    type Secret = ();
    type Eval = ();
    fn validate(_: u8, _: &[u8], _: &[u8]) -> Out<()> { Ok(()) }
    fn shorten(_: u8, pk: &[u8]) -> Out<Vec<u8>> { Ok(pk.to_vec()) }
    fn from_short(_: u8, _: &[u8], _: &[u8]) -> Out<()> { Ok(()) }
    fn blind_coins(_: &()) -> usize { DIGEST_BYTES }
    fn blind(_: &(), _: Vec<Vec<u8>>, _: &[u8], coins: &[u8]) -> Out<(Vec<u8>, Vec<u8>)> { Ok((coins.to_vec(), coins.to_vec())) }
    fn finalize(_: &(), s: &mut Vec<u8>, _: &[u8]) -> Out<Vec<[u8; DIGEST_BYTES]>> { Ok(vec![s[..].try_into().unwrap()]) }
    fn generate_coins(_: u8) -> usize { todo!() }
    fn generate(_: u8, _: &[u8]) -> Out<((), Vec<u8>)> { todo!() }
    fn load(_: u8, _: &[u8]) -> Out<()> { todo!() }
    fn secret_ref(_: &()) -> Vec<u8> { todo!() }
    fn secret_bytes(_: &()) -> Vec<u8> { todo!() }
    fn evaluation_key(_: &()) -> Vec<u8> { todo!() }
    fn blind_evaluate(_: &(), _: &[u8], _: &[u8]) -> Out<Vec<u8>> { todo!() }
    fn evaluator(_: u8, _: &[u8]) -> Out<()> { todo!() }
    fn eval_ref(_: &()) -> Vec<u8> { todo!() }
    fn evaluate(_: &(), _: &[u8], _: &[u8]) -> Out<[u8; DIGEST_BYTES]> { todo!() }
    fn verify(_: &(), _: &[u8], _: &[u8], _: &[u8]) -> bool { todo!() }
}

const TYPE: u16 = 0x5303;
const DAY: u64 = 86400;

/// One operation of desk.rs over records in memory, up to its last step.
fn play(records: &mut [Vec<u8>], key: [u8; 32], coins: &mut Vec<u8>, op: u8, field: &[u8], now: u64) -> Io {
    let k = kind(TYPE).unwrap();
    let cells = vec![Cell { info: b"o".into(), extensions: vec![] }];
    let (request_url, key_base) = (b"https://r/r".into(), b"https://r/k/".into());
    let c = Config { kind: k, issuer: b"i".into(), base: b"https://i".into(), request_url, key_base, origins: None, cells,
        batch: 2, window: DAY, period: DAY, failures: 8, sealed: true };
    let mut key_ref = vec![0; REF_LEN];
    key_ref[0] = TYPE as u8;
    let list = Directory { uri: b"/r".into(), keys: vec![Entry { kind: TYPE, key: key_ref, not_before: 0, not_after: 200 * DAY }] };
    let mut d = desk::open::<Toy>(c, key, op, b"o".into()).ok().unwrap();
    let mut io = desk::start::<Toy>(&mut d, field, now);
    loop {
        let slot = |name: &[u8]| 3 * name[0] as usize + name[1] as usize;
        let ev = match io {
            Io::Coins(n) => {
                io = desk::inner::<Toy>(&mut d, Some(coins.split_off(coins.len() - n)), now);
                continue;
            }
            Io::Read(name, _) => Event::Bytes(records[slot(&name)].clone()),
            Io::Swap(name, _, _, new) | Io::Put(name, _, new) => { records[slot(&name)] = new; Event::Flag(true) }
            Io::File => Event::Bytes(dated(now, &write_directory(&list))),
            Io::Get(..) => Event::Bytes(vec![4; 60]),
            Io::Post(_, form, ..) => {
                let one = vec![4; k.response];
                Event::Reply(200, response_media(form), join_responses(&[TYPE; 2], &[Some(one.clone()), Some(one)]))
            }
            last => return last,
        };
        io = desk::resume::<Toy>(&mut d, ev, now);
    }
}

/// Two refills, the second under the stored key, a visit, and forgetting.
fn client(e: &mut Env) {
    let (key, mut coins) = (e.bytes(), e.secrets(1000, |x| x as u8));
    let challenge = Challenge { kind: TYPE, issuer: b"i".into(), context: vec![], origin_info: b"o".into() };
    let field = write_offer(&Offer { challenge, token_key: None, max_age: None, extensions: vec![] });
    let (mut r, noon) = (vec![vec![]; 18], 100 * DAY + DAY / 2);
    e.run(|| {
        assert!(matches!(play(&mut r, key, &mut coins, REFILL, &[0], noon), Io::Count(2)));
        assert!(matches!(play(&mut r, key, &mut coins, REFILL, &[0], noon + DAY), Io::Count(2)));
        assert!(matches!(play(&mut r, key, &mut coins, SHOW, &field, noon + DAY), Io::Header(_)));
        assert!(matches!(play(&mut r, key, &mut coins, FORGET, &[0], noon + DAY), Io::Count(_)));
    });
}

pub fn cases() -> Vec<Case> {
    let c = |name, run| Case { name, run, timed: true };
    vec![c("tok_b64", base64 as fn(&mut Env)), c("tok_mac", record_mac), c("tok_near", near_mac), c("tok_client", client)]
}
