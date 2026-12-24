//! Tokens without a network: issuer, origin, a client that asks on demand, and one that fetches a day ahead.

use sylvanite::SysRng;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use sylvanite::tokens::*;
use sylvanite::{B192, FileStore, V192};

#[cfg(not(test))]
#[global_allocator]
static ALLOCATOR: sylvanite::Wiping<std::alloc::System> = sylvanite::Wiping(std::alloc::System);

const DAY: u64 = 86400;
static CLOCK: AtomicU64 = AtomicU64::new(20000 * DAY + DAY / 2);

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let dir = std::env::temp_dir().join(format!("privacy-pass-{}", std::process::id()));
    let clock = || CLOCK.load(Relaxed);
    // USE:
    // Once: keys, stores of spent tokens, and the first list. Keep key.to_bytes() and the publisher's state.
    let (rng, now, names) = (&mut SysRng, clock(), ("issuer.example", "site.example"));
    let (single, batch) = (TokenType::of::<V192>()?, TokenType::of::<B192>()?);
    let keys = vec![IssuerKey::generate(single, now - DAY..now + 90 * DAY, rng)?, IssuerKey::generate(batch, now - DAY..now + 90 * DAY, rng)?];
    SpentFiles::create(&dir.join("single"))?;
    SpentFiles::create(&dir.join("batch"))?;
    let origin = |t, key: &IssuerKey, spent| Origin::new(t, names, vec![OriginKey::from_bytes(&key.origin_key())?], vec![], spent);
    let origin_1 = origin(single, &keys[0], SpentFiles::open(dir.join("single"))?)?;
    let origin_31 = origin(batch, &keys[1], SpentFiles::open(dir.join("batch"))?)?;
    let (public, issuer) = (keys[0].public_key().to_vec(), Issuer::new("/token-request", keys)?);
    let list = publish(History::Launch, "https://issuer.example", &issuer.directory(), now)?.list.unwrap();

    // On demand: simple, but the time of the request links it to the visit. A real issuer charges a quota in the last argument.
    let mut client = OnDemand::<V192, _>::open(FileStore::open(dir.join("count"))?, names.0, list.clone(), &public, b"", clock)?;
    let post = |body: &[u8]| Ok(issuer.answer(ON_DEMAND, body, &[], now, |_tokens| true));
    let token = client.token("site.example", origin_1.challenge(now)?.as_bytes(), rng, post)?;
    assert_eq!(origin_1.redeem(token.as_bytes(), now), Ok(()));
    assert_eq!(origin_1.redeem(token.as_bytes(), now), Err(Error::Spent));

    // A day ahead: 31 tokens from one request.
    let settings = Settings::new(batch, names.0, "https://issuer.example", list, "site.example");
    let mut client = Client::new(settings, RecordFiles::open(dir.join("wallet"))?, Direct(issuer))?.with_clock(clock);
    client.refill(rng)?;
    let now = CLOCK.fetch_add(DAY, Relaxed) + DAY;
    let token = client.authorize("https://site.example/page", 401, origin_31.challenge(now)?.as_bytes(), rng)?.unwrap();
    assert_eq!(origin_31.redeem(token.as_bytes(), now), Ok(()));
    assert_eq!(client.held()?, [30, 0]);
    // END
    println!("both tokens passed");
    Ok(std::fs::remove_dir_all(dir)?)
}

/// In place of the network: see token_client.rs.
struct Direct(Issuer);

impl Http for Direct {
    fn get(&mut self, url: &str, _: usize, _: u64) -> Result<Vec<u8>, Error> {
        self.0.public_key(url.trim_start_matches("https://issuer.example")).map(Vec::from).ok_or(Error::Network)
    }
    fn post(&mut self, _: &str, content_type: &str, _: &str, body: &[u8], _: usize, _: u64) -> Result<Reply, Error> {
        Ok(self.0.answer(content_type, body, &[], CLOCK.load(Relaxed), |_| true))
    }
    fn loopback(&self) -> bool {
        false
    }
}

#[test]
fn runs() {
    main().unwrap()
}
