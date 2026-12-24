//! Configuration files, key files and the names of presignatures.
#![no_main]

use mqom_fuzz::Group;
use mqom_fuzz::home::{Home, hex, unhex};
use std::fs;
use tf_cli::options::Options;

const VALID: &str = "# comment\nparty = 1\nmembers = a, b, c\naddresses = 127.0.0.1:1, [::1]:2, 10.0.0.1:3
backend = rep3\nsecurity = malicious-128\nreuse-rule = allot\nnetwork = 100mbit-0.5ms\ntimeout = 5\n";

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let (input, directory) = (&mut tf_fuzz::Input(data), tf_fuzz::directory());
    let open = |config: &[u8], signers: &[u8]| {
        fs::write(directory.join("config"), config).unwrap();
        let options =
            format!("home = {}\nsigners = {}", directory.display(), String::from_utf8_lossy(signers));
        let mut options = Options::from_text(&options)?;
        let home = Home::open(&mut options)?;
        tf_cli::Result::Ok((home.parties(&mut options, "signers")?, home))
    };
    let path = directory.join("share.key");
    drop(fs::remove_file(&path));
    open(VALID.as_bytes(), b"0").unwrap().1.save_key(&Group::get(0).keys[1]).unwrap();
    let valid = fs::read(&path).unwrap();

    let (config, signers, key) = (input.edit(VALID.as_bytes()), input.edit(b"0, 2"), input.edit(&valid));
    fs::write(&path, &key).unwrap();
    match open(&config, &signers) {
        Ok((signers, home)) => {
            assert!(signers.is_none_or(|signers| signers.is_subset(home.everyone())));
            let loaded = tf_fuzz::unlocked(|| home.load_key()).is_ok();
            assert!(if config == VALID.as_bytes() {
                loaded == (key == valid)
            } else {
                !loaded || key[32..] == valid[32..]
            });
        }
        Err(_) => assert!(config != VALID.as_bytes() || signers != b"0, 2"),
    }
    let name = String::from_utf8_lossy(&input.edit(b"0123456789abcdef")).into_owned();
    assert!(unhex::<8>(&name).is_none_or(|bytes| hex(&bytes) == name));
});
