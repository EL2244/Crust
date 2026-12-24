//! Which settings, challenges and addresses a client accepts.
use sylvanite_tokens::accept::*;
use sylvanite_tokens::auth::Offer;
use sylvanite_tokens::error::TokenError as Error;
use sylvanite_tokens::kind::{AMORTIZED, Kind, SINGLE, form, kind};
use sylvanite_tokens::message::Challenge;

fn cell(info: &[u8], extensions: &[u8]) -> Cell {
    Cell { info: info.to_vec(), extensions: extensions.to_vec() }
}

fn config() -> Config {
    Config {
        kind: kind(0x5303).unwrap(),
        issuer: b"i".to_vec(),
        base: b"https://i".to_vec(),
        request_url: vec![],
        key_base: vec![],
        origins: None,
        cells: vec![cell(b"", b"")],
        batch: 1,
        window: 1,
        period: 1,
        failures: 1,
        sealed: false,
    }
}

#[test]
fn each_limit() {
    let limits: [(fn(&mut Config, usize), usize); 8] = [
        (|c, n| c.issuer = vec![b'a'; n], 65535),
        (|c, n| c.base = vec![b'a'; n], 65535),
        (|c, n| c.request_url = vec![b'a'; n], 65535),
        (|c, n| c.key_base = vec![b'a'; n], 65535),
        (|c, n| c.cells = vec![cell(&vec![b'a'; n], b"")], 65535),
        (|c, n| c.cells = (0..n).map(|i| cell(&[i as u8], b"")).collect(), 16),
        (|c, n| c.batch = n, 16),
        (|c, n| c.failures = n, 1024),
    ];
    for (i, (set, most)) in limits.into_iter().enumerate() {
        let ok = |n| {
            let mut c = config();
            set(&mut c, n);
            config_ok(&c)
        };
        assert!(ok(most) && !ok(most + 1), "{i}");
    }
    assert!(!config_ok(&Config { base: vec![], ..config() }));
}

#[test]
fn the_type_is_that_of_the_table() {
    let changes: [fn(&mut Kind); 8] = [
        |k| k.value = 1,
        |k| k.outputs += 1,
        |k| k.tagged = true,
        |k| k.key_len += 1,
        |k| k.max_public_key += 1,
        |k| k.min_request += 1,
        |k| k.max_request += 1,
        |k| k.response += 1,
    ];
    for change in changes {
        let mut c = Config { cells: vec![], ..config() };
        assert!(config_ok(&c));
        change(&mut c.kind);
        assert!(!config_ok(&c));
    }
}

#[test]
fn cells_differ() {
    let (x, y, z) = (&[0, 0][..], &[0, 4, 0, 1, 0, 0][..], &[0, 4, 0, 2, 0, 0][..]);
    let ok = |cells: &[(&[u8], &[u8])]| {
        config_ok(&Config { kind: kind(0x5304).unwrap(), cells: cells.iter().map(|c| cell(c.0, c.1)).collect(), ..config() })
    };
    assert!(ok(&[(b"a", x), (b"a", y), (b"a", z), (b"ab", x), (b"", x)]));
    assert!(!ok(&[(b"a", x), (b"b", x), (b"a", x)]) && !ok(&[(b"a", x), (b"a", x), (b"b", x)]) && !ok(&[(b"a", &[0])]));
}

#[test]
fn secure_addresses() {
    assert!(secure(b"https", b"a") && !secure(b"httpsx", b"a") && !secure(b"http", b"a"));
    for host in ["127.0.0.1", "[::1]", "localhost"] {
        assert!(secure(b"http", host.as_bytes()) && !secure(b"http", format!("{host}.a").as_bytes()));
    }
}

#[test]
fn challenges() {
    let offer = |kind, issuer: &[u8], context: &[u8]| Offer {
        challenge: Challenge { kind, issuer: issuer.to_vec(), context: context.to_vec(), origin_info: vec![] },
        token_key: None,
        max_age: None,
        extensions: vec![],
    };
    let (good, other, unknown) = (|| offer(0x5303, b"i", b""), || offer(0x5303, b"ix", b""), || offer(2, b"i", b""));
    assert_eq!(fits(&config(), &offer(0x5303, b"i", b"1"), b"o"), Err(Error::Challenge));
    let choose = |offers: &[Offer]| choose(&config(), offers, b"o");
    assert_eq!(choose(&[unknown(), other(), good()]), Ok(0));
    assert_eq!([choose(&[]), choose(&[unknown()])], [Err(Error::Unsupported); 2]);
    assert_eq!([choose(&[other(), unknown()]), choose(&[unknown(), other()])], [Err(Error::Challenge); 2]);
    let listed = Config { origins: Some(vec![b"o".to_vec()]), ..config() };
    assert_eq!([b"o", b"p"].map(|o| sylvanite_tokens::accept::choose(&listed, &[good()], o)), [Ok(0), Err(Error::Challenge)]);
}

#[test]
fn addresses_for_requests() {
    let url = |uri: &[u8]| request_url(&config(), uri);
    assert_eq!(url(b"r"), Ok(b"https://i/.well-known/r".to_vec()));
    assert!(url(b":r").is_err() && url(b"r:").is_err() && url(b"//r").is_err() && url(b"https://ix/r").is_err());
    assert!(url(&[b'r'; 65535]).is_ok() && url(&[b'r'; 65536]).is_err());
}

#[test]
fn several_tokens_make_an_amortized_batch() {
    assert_eq!([1, 2, 31].map(|outputs| form(&Kind { outputs, ..config().kind })), [SINGLE, AMORTIZED, AMORTIZED]);
}
