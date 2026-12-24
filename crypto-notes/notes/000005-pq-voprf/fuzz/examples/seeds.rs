//! Writes valid messages as the starting corpus.
use sylvanite_core::params::DIGEST_BYTES;
use sylvanite_core::transcript::digest_from_bytes;
use sylvanite_core::{keygen, server};
use sylvanite_fuzz::pick;

fn save(target: &str, name: &str, i: u8, data: &[u8]) {
    let dir = format!("{}/corpus/{target}", env!("CARGO_MANIFEST_DIR"));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(format!("{dir}/seed-{name}-{i}"), [&[i], data].concat()).unwrap();
}

fn main() {
    let list = br#"{"issuer-request-uri":"/a","token-keys":[{"token-type":21251,"token-key":"AAEC","not-before":1,"not-after":2}],"x":[null,1e3,"\u00e9"]}"#;
    save("libraries", "list", 3, list);
    save("apps", "list", 7, list);
    for i in 0..4 {
        let (w, _) = pick(&[i]).unwrap();
        let (pk, _) = keygen::generate(&w.cx, &digest_from_bytes(&w.sk[2..2 + DIGEST_BYTES].try_into().unwrap())).unwrap();
        save("request", "r", i, &w.request);
        save("response", "r", i, &w.response);
        save("public_key", "pk", i, &pk);
        save("short_key", "pk", i, &keygen::shorten(&w.cx, &pk).unwrap());
        save("secret_keys", "sk", i, &w.sk);
        save("secret_keys", "ek", i, &server::put_ek(&w.cx, &w.srv.ek));
    }
}
