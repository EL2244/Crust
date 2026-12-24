#![no_main]
use sylvanite::passwords::{Key, SecretKey};
use sylvanite::tokens::logic::{auth::*, json::*, kind::kind, message::*, record::*};

fn text<T: std::fmt::Debug>(x: &T) -> String {
    format!("{x:?}")
}

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let Some((which, b)) = data.split_first() else { return };
    match which % 13 {
        0 => assert!(read_challenge(b).map_or(true, |x| write_challenge(&x) == b)),
        1 => drop(is_extensions(b)),
        2 => read_offers(b).iter().map(write_offer).for_each(|h| assert_eq!(read_offers(&h).iter().map(write_offer).collect::<Vec<_>>(), [h])),
        3 => drop(read_credential(b)),
        4 => assert!(read_request(b).map_or(true, |r| write_request(r.kind.value, r.truncated, &r.blinded, &r.extensions) == b)),
        5 => drop(split_requests(b)),
        6 => drop(split_responses(b, &[kind(0x5303).unwrap(); 3])),
        7 => {
            let Ok(x) = read_directory(b) else { return };
            assert_eq!(text(&read_directory(&write_directory(&x)).unwrap()), text(&x));
        }
        9 => assert!(read_mirror(b).is_none_or(|x| write_mirror(&x) == b)),
        10 => assert!(read_wallet(b).is_none_or(|x| b.is_empty() || write_wallet(&x) == b)),
        11 => assert!(read_times(b).is_none_or(|x| b.is_empty() || write_times(&x) == b)),
        8 => drop(SecretKey::from_bytes(b)),
        _ => drop(Key::from_stored(b)),
    }
});
