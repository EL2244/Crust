//! Configuration files and the values in them.
#![no_main]

use tf_fuzz::home::{Home, hex, unhex};
use tf_tcp::Profile;

const VALID: &str = "# comment\nparty = 1\nmembers = a, b, c\naddresses = 127.0.0.1:1, [::1]:2, 10.0.0.1:3
backend = shamir:dealt\nsecurity = malicious-128\nreuse-rule = allot\nnetwork = 100mbit-0.5ms\n";

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let input = &mut tf_fuzz::Input(data);
    let (directory, config) = (tf_fuzz::directory(), input.edit(VALID.as_bytes()));
    std::fs::write(directory.join("config"), &config).unwrap();
    match Home::at(directory) {
        Ok(mut home) => {
            assert!(home.everyone().contains(home.me) && home.names().len() == home.everyone().len());
            assert_eq!(home.network.to_string().parse(), Ok(home.network));
            home.network.transmission_time(1 << 20);
            let (members, threshold) = (input.edit(&[0, 1]), input.below(40));
            drop(home.party_set(&members).and_then(|set| home.fit_backend(set, threshold)));
        }
        Err(_) => assert_ne!(config, VALID.as_bytes()),
    }
    let text = String::from_utf8_lossy(&input.edit(b"10mbit-1ms")).into_owned();
    assert!(text.parse::<Profile>().is_ok_and(|profile| profile.to_string().parse() != Ok(profile)) == false);
    assert!(unhex(&text).is_none_or(|bytes| hex(&bytes) == text.to_lowercase()));
});
