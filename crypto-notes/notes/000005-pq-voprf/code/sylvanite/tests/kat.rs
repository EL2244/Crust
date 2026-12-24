//! Known answers from the Python reference (vectors/README.md).
mod common;
use sylvanite_core::params::DIGEST_BYTES;
use common::{Fixed, refs};
use serde_json::Value;
use sha2::{Digest, Sha256};
use sylvanite::*;

const DIR: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../vectors");

fn hx(v: &Value) -> Vec<u8> {
    hex::decode(v.as_str().unwrap()).unwrap()
}

fn list(v: &Value) -> &Vec<Value> {
    v.as_array().unwrap()
}

fn same_blob(b: &[u8], v: &Value, what: &str) {
    assert_eq!(b.len() as u64, v["len"].as_u64().unwrap(), "{what}: length");
    assert_eq!(Sha256::digest(b)[..], hx(&v["sha256"])[..], "{what}");
}

fn mutate(b: &[u8], c: &Value) -> Vec<u8> {
    let mut b = b.to_vec();
    if let Some(o) = c["offset"].as_u64() {
        hx(&c["xor"]).iter().enumerate().for_each(|(i, x)| b[o as usize + i] ^= x);
    } else {
        b.truncate(b.len() - c["drop_last"].as_u64().unwrap() as usize);
        b.extend(hx(&c["append"]));
    }
    b
}

fn vectors<S: Suite>() {
    let text = std::fs::read(format!("{DIR}/{}.json", S::NAME)).unwrap();
    let v: Value = serde_json::from_slice(&text).unwrap();
    let pd: Vec<u8> = S::PARAMS.pd.iter().flat_map(|w| w.to_le_bytes()).collect();
    assert_eq!(hx(&v["pd"]), pd, "the vectors are for other parameters");
    let generate = |k: &Value| {
        let (server, pk) = Server::<S>::from_seed(&hx(&k["seed"]).try_into().unwrap()).unwrap();
        assert_eq!(server.to_bytes()[2 + DIGEST_BYTES] as u64, k["attempt"].as_u64().unwrap());
        same_blob(&pk, &k["pk"], "pk");
        assert_eq!(server.key_ref().key_id(), hx(&k["kid"]));
        (server, pk)
    };
    list(&v["more_keys"]).iter().for_each(|k| drop(generate(k)));
    let (server, pk) = generate(&v["key"]);
    let sk = server.to_bytes();
    assert_eq!(sk[..], hx(&v["key"]["sk"]));
    assert_eq!(server.evaluation_key()[..], hx(&v["key"]["ek"]));
    let key = PublicKey::<S>::validate(&pk, &server.key_ref()).unwrap();
    for c in list(&v["key_negative"]["reject"]) {
        assert_eq!(PublicKey::<S>::validate_any(&mutate(&pk, c)).err(), Some(Error::InvalidKey), "{c}");
    }
    for c in list(&v["sk_negative"]) {
        assert_eq!(Server::<S>::from_bytes(&mutate(&sk, c)).err(), Some(Error::Deserialize), "{c}");
    }
    let d = &v["derive_seed"];
    assert_eq!(derive_seed::<S>(&hx(&d["master"]), &hx(&d["info"])).unwrap()[..], hx(&d["seed"]));

    let blind = |s: &Value| {
        let inputs: Vec<_> = list(&s["inputs"]).iter().map(hx).collect();
        key.blind_batch(&refs(&inputs), &hx(&s["tag"]), &mut Fixed(hx(&s["rnd"]))).unwrap()
    };
    for s in list(&v["sessions"]) {
        let (request, state) = blind(s);
        same_blob(&request, &s["request"], "request");
        let response = server.blind_evaluate(&request, &hx(&s["tag"])).unwrap();
        assert_eq!(response, hx(&s["response"]));
        let outputs = state.finalize_batch(&response).unwrap();
        assert_eq!(outputs.len(), list(&s["outputs"]).len());
        for (i, out) in outputs.iter().enumerate() {
            assert_eq!(out.as_bytes()[..], hx(&s["outputs"][i]));
            assert_eq!(*out, server.evaluate(&hx(&s["inputs"][i]), &hx(&s["tag"])).unwrap());
        }
    }
    let first = &v["sessions"][0];
    let (tag, request, response) = (hx(&first["tag"]), blind(first).0, hx(&first["response"]));
    for c in list(&v["request_negative"]["reject"]) {
        assert_eq!(server.blind_evaluate(&mutate(&request, c), &tag), Err(Error::InvalidRequest), "{c}");
    }
    let wrong = hx(&v["request_negative"]["wrong_tag"]);
    assert_eq!(server.blind_evaluate(&request, &wrong), Err(Error::InvalidRequest));
    for c in list(&v["response_negative"]["reject"]) {
        assert_eq!(blind(first).1.finalize_batch(&mutate(&response, c)).err(), Some(Error::Verify), "{c}");
    }
    for c in list(&v["evaluate"]) {
        let input = vec![hx(&c["input_byte"])[0]; c["input_len"].as_u64().unwrap() as usize];
        match server.evaluate(&input, &hx(&c["tag"])) {
            Ok(out) => assert_eq!(out.as_bytes()[..], hx(&c["output"])),
            Err(e) => assert_eq!(format!("{e:?}"), c["error"].as_str().unwrap()),
        }
    }
    // The crafted files are for V192.
    assert_eq!(v["crafted"].as_array().is_some_and(|c| !c.is_empty()), S::ID == sylvanite::V192::ID);
    for c in v["crafted"].as_array().into_iter().flatten() {
        let name = c["file"].as_str().unwrap();
        let data = std::fs::read(format!("{DIR}/{name}")).unwrap();
        if name.contains("-pk-") {
            assert_eq!(PublicKey::<S>::validate_any(&data).err(), Some(Error::InvalidKey), "{name}");
        } else if c["verdict"] == "accept" {
            assert_eq!(server.blind_evaluate(&data, b""), Ok(hx(&c["response"])), "{name}");
        } else {
            assert_eq!(server.blind_evaluate(&data, b""), Err(Error::InvalidRequest), "{name}");
        }
    }
}

each_suite!(vectors);
