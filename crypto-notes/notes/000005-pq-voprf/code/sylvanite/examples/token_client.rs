//! A client of token_server.rs. The build has no TLS, so tokens and the bearer secret go to loopback addresses only.
//!
//! token_client refill|forget|URL|demand=URL STATE LIST TYPE BASE SITE
//!
//! BASE is the issuer's, as http://127.0.0.1:8080; SITE is the origin_info of the tokens. The variable TOKEN holds
//! the bearer secret, if the issuer wants one. Tokens that refill fetches serve from the next day on; demand asks at once
//! (V192, whatever TYPE and SITE). The privacy claim for the token client (SOUNDNESS.md) does not cover a device that uses
//! both refill and demand with one issuer.

use sylvanite::{FileStore, Suite, SysRng, V192};
use std::{error::Error as Any, time::Duration};
use sylvanite::tokens::*;

#[cfg(not(test))]
#[global_allocator]
static ALLOCATOR: sylvanite::Wiping<std::alloc::System> = sylvanite::Wiping(std::alloc::System);

fn agent(seconds: u64) -> ureq::Agent {
    let config = ureq::Agent::config_builder().http_status_as_error(false).max_redirects(0).max_idle_connections(0).proxy(None);
    config.timeout_global(Some(Duration::from_secs(seconds.min(60)))).build().into()
}

fn body(r: &mut ureq::http::Response<ureq::Body>, limit: usize) -> Result<Vec<u8>, Error> {
    let long = |e| if matches!(e, ureq::Error::BodyExceedsLimit(_)) { Error::Malformed } else { Error::Network };
    r.body_mut().with_config().limit(limit as u64).read_to_vec().map_err(long)
}

/// The bearer secret goes to the issuer with token requests only.
pub struct Web(pub Option<String>);

impl Http for Web {
    fn get(&mut self, url: &str, limit: usize, seconds: u64) -> Result<Vec<u8>, Error> {
        body(&mut agent(seconds).get(url).call().ok().filter(|r| r.status() == 200).ok_or(Error::Network)?, limit)
    }

    fn post(&mut self, url: &str, content_type: &str, accept: &str, message: &[u8], limit: usize, seconds: u64) -> Result<Reply, Error> {
        let post = agent(seconds).post(url).header("Content-Type", content_type).header("Accept", accept);
        let post = self.0.iter().fold(post, |p, secret| p.header("Authorization", format!("Bearer {secret}")));
        let mut r = post.send(message).or(Err(Error::Network))?;
        let content_type = r.headers().get("Content-Type").and_then(|v| v.to_str().ok()).unwrap_or("").into();
        let body = if r.status() == 200 { body(&mut r, limit)? } else { Vec::new() };
        Ok(Reply { status: r.status().as_u16(), content_type, body })
    }

    fn loopback(&self) -> bool {
        true
    }
}

/// One visit with a token on demand. Returns the last status. `OnDemand` leaves the test of the transport to its caller.
pub fn demand(url: &str, state: &str, list: Vec<u8>, (issuer, base): (&str, &str), mut web: Web) -> Result<u16, Box<dyn Any>> {
    let here = |u: &str| u.parse::<ureq::http::Uri>().is_ok_and(|u| matches!(u.host(), Some("127.0.0.1" | "[::1]" | "localhost")));
    if !here(url) || !here(base) {
        return Err("not a loopback address".into());
    }
    let key = key_path(&current_key(&list, TokenType::of::<V192>()?, now())?);
    let public = web.get(&format!("{base}{key}"), V192::MAX_PUBLIC_KEY_LEN, 60)?;
    let mut client = OnDemand::<V192, _>::open(FileStore::open(state.into())?, issuer, list, &public, b"", now)?;
    let first = agent(60).get(url).call()?;
    let field = first.headers().get("WWW-Authenticate").filter(|_| first.status() == 401).ok_or("no challenge")?;
    let post = |body: &[u8]| web.post(&format!("{base}/token-request"), ON_DEMAND, "*/*", body, V192::RESPONSE_LEN, 60);
    let token = client.token(url.split('/').nth(2).ok_or("URL")?, field.as_bytes(), &mut SysRng, post)?;
    Ok(agent(60).get(url).header("Authorization", &*token).call()?.status().as_u16())
}

/// One visit. Returns the last status, or Empty without a token: then go on without.
pub fn visit(client: &mut Client<RecordFiles, Web>, url: &str) -> Result<u16, Error> {
    let first = agent(60).get(url).call().or(Err(Error::Network))?;
    let fields: Vec<_> = first.headers().get_all("WWW-Authenticate").iter().map(|v| v.as_bytes()).collect();
    let Some(token) = client.authorize(url, first.status().as_u16(), &fields.join(&b", "[..]), &mut SysRng)? else {
        return Ok(first.status().as_u16());
    };
    Ok(agent(60).get(url).header("Authorization", &*token).call().or(Err(Error::Network))?.status().as_u16())
}

#[allow(dead_code)]
fn main() -> Result<(), Box<dyn Any>> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let [verb, state, list, name, base, site] = &args[..] else { return Err("see the head of token_client.rs".into()) };
    let issuer = base.split_once("://").ok_or("BASE")?.1;
    if let Some(url) = verb.strip_prefix("demand=") {
        let web = Web(std::env::var("TOKEN").ok());
        return Ok(println!("status {}", demand(url, state, std::fs::read(list)?, (issuer, base), web)?));
    }
    let mut settings = Settings::new(TokenType::from_name(name)?, issuer, base, std::fs::read(list)?, site);
    if name == "V192T" {
        settings.cells[0].extensions = vec![0, 0];
    }
    let mut client = Client::new(settings, RecordFiles::open(state)?, Web(std::env::var("TOKEN").ok()))?;
    match &verb[..] {
        "refill" => println!("fetched {}", client.refill(&mut SysRng)?),
        "forget" => client.forget(&mut SysRng)?,
        url => println!("{:?}", visit(&mut client, url)),
    }
    println!("tokens for today and tomorrow: {:?}", client.held()?);
    Ok(())
}
