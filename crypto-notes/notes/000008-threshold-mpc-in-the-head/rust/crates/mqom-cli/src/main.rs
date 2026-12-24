//! Threshold MQOM from the command line, with one process for each party.
//!
//! The commands and the configuration are a part of those of `tfaest` (note 000006), so that the
//! benchmark driver of that note can run it.

mod home;
mod store;

use home::{Home, create, hex, read, unhex};
use mqom::{FAST, Params, PublicKey};
use mqom_threshold::{Order, Presignature, Request, RoundPrice, Rule, Sid, default_quorum};
use std::fs;
use std::process::ExitCode;
use tf_cli::{Result, options::Options};
use tf_core::alloc::WipingAllocator;

#[global_allocator]
static ALLOCATOR: WipingAllocator = WipingAllocator;

const USAGE: &str = "usage:
  tmqom keygen  --home DIR --threshold T [--params gf16-fast-ct|gf16-short-ct]
  tmqom confirm --home DIR
  tmqom presign --home DIR [--signers I,J,...] [--count N] [--sessions N] [--round-price 0|low|high|BYTES]
  tmqom sign    --home DIR --presignature NAME [--signers I,J,...] --message FILE --signature FILE
  tmqom discard --home DIR --presignature NAME|all
  tmqom verify  --public-key FILE --message FILE --signature FILE [--params SET]

All parties run keygen, confirm and presign, and the members of a quorum run sign. keygen writes
DIR/share.key, and DIR/public.key once all parties have saved their shares; confirm repeats that last step.
With --report FILE, costs are appended to FILE (not for verify).

DIR holds the files channel-J.key and config, as scripts/demo.sh shows. config has the lines party,
members, addresses and reuse-rule, and may have backend and network, as for tfaest, and timeout, the
seconds to wait for a peer (120). The list of members cannot change after keygen.

Using a presignature for two messages reveals the key. DIR/store binds each presignature to the first
message that this signer consents to, so it must never be restored from a copy. The reuse-rule says
which quorums may use the presignatures that presign makes, and is stored with each of them:
  allot     one quorum of T signers, which presign prints after the name and sign takes by default
  overlap   any quorum with at least (M + T) / 2 of the M signers; sign takes all M by default
  external  any T signers; each operator must first assign the presignature to the message for good,
            in a log that all signers share
Signers that did not take part in a signature should discard its presignature. A tmqom built from other
sources erases all presignatures when it opens DIR/store.";

fn keygen(mut options: Options) -> Result<()> {
    let mut home = Home::open(&mut options)?;
    let (params, threshold) = (params(&mut options)?, options.required("threshold")?);
    options.finish()?;
    if home.path("share.key").try_exists()? || home.path("store").try_exists()? {
        return Err("this directory already has share.key or store; use a new directory".into());
    }
    fs::create_dir_all(home.path("presignatures"))?;
    let key = home.with_black_box("keygen", |home, abb| {
        let key = mqom_threshold::generate(abb, params, threshold)?;
        abb.net().meter().stage("store");
        home.save_key(&key)?;
        mqom_threshold::confirm(abb.net(), &key)?;
        Ok(key)
    })?;
    create(&home.path("public.key"), &key.public_key().to_bytes())
}

fn confirm(mut options: Options) -> Result<()> {
    let mut home = Home::open(&mut options)?;
    options.finish()?;
    let (key, path) = (home.load_key()?.0, home.path("public.key"));
    home.with_channels(key.parties(), "confirm", |net| Ok(mqom_threshold::confirm(net, &key)?))?;
    if path.try_exists()? { Ok(()) } else { create(&path, &key.public_key().to_bytes()) }
}

fn presign(mut options: Options) -> Result<()> {
    let mut home = Home::open(&mut options)?;
    let request = Request {
        signers: home.parties(&mut options, "signers")?.unwrap_or(home.everyone()),
        rule: home.rule()?,
        count: options.optional("count")?.unwrap_or(1),
        round_price: options.optional("round-price")?.unwrap_or(RoundPrice::LOW),
    };
    let sessions: usize = options.optional("sessions")?.unwrap_or(1);
    options.finish()?;
    let ((key, store), directory) = (home.load_key()?, home.path("presignatures"));
    for _ in 0..sessions {
        home.with_black_box("presign", |_, abb| {
            let presignatures = mqom_threshold::presign(abb, &key, &store, &request)?;
            abb.net().meter().stage("store");
            for presignature in presignatures.iter().filter(|_| request.signers.contains(key.me())) {
                let name = hex(&presignature.sid());
                create(&directory.join(&name), &presignature.to_bytes())?;
                match default_quorum(&key, &store, presignature.sid())? {
                    Some(quorum) if request.rule == Rule::Allot => {
                        let members: Vec<_> = quorum.iter().map(|member| member.to_string()).collect();
                        println!("{name} {}", members.join(","));
                    }
                    _ => println!("{name}"),
                }
            }
            Ok(())
        })?;
    }
    Ok(())
}

fn sign(mut options: Options) -> Result<()> {
    let mut home = Home::open(&mut options)?;
    let sid: Sid = unhex(&options.required::<String>("presignature")?).ok_or("invalid presignature name")?;
    let quorum = home.parties(&mut options, "signers")?;
    let (message, output) = (read(&options.path("message")?)?, options.path("signature")?);
    options.finish()?;
    let ((key, store), path) = (home.load_key()?, home.path("presignatures").join(hex(&sid)));
    let presignature = Presignature::from_bytes(key.public_key(), &read(&path)?)?;
    let quorum = quorum.or(default_quorum(&key, &store, sid)?).ok_or("signers is missing")?;
    let order = Order { sid, quorum, message: &message };
    let signature = home.with_channels(quorum, &hex(&sid), |net| {
        Ok(mqom_threshold::sign(net, &key, &store, &presignature, &order)?)
    })?;
    create(&output, &signature)?;
    store.discard(sid)?;
    Ok(fs::remove_file(path)?)
}

/// Erases one presignature, or all of them, used or not.
fn discard(mut options: Options) -> Result<()> {
    let home = Home::open(&mut options)?;
    let wanted: String = options.required("presignature")?;
    options.finish()?;
    let store = home.load_key()?.1;
    let sids =
        if wanted == "all" { store.held() } else { vec![unhex(&wanted).ok_or("invalid presignature name")?] };
    for sid in sids {
        store.discard(sid)?;
        // The public part is missing if presigning was interrupted before it was written.
        let path = home.path("presignatures").join(hex(&sid));
        if path.try_exists()? {
            fs::remove_file(path)?;
        }
    }
    Ok(())
}

fn verify(mut options: Options) -> Result<()> {
    let key = read(&options.path("public-key")?)?.try_into().map_err(|_| "a public key has 64 bytes")?;
    let key = PublicKey::from_bytes(params(&mut options)?, &key);
    let (message, signature) = (read(&options.path("message")?)?, read(&options.path("signature")?)?);
    options.finish()?;
    if !key.verify(&message, &signature) {
        return Err("the signature is invalid".into());
    }
    println!("valid");
    Ok(())
}

fn params(options: &mut Options) -> Result<&'static Params> {
    // The benchmark driver also names a variant of FAEST, which means nothing here.
    options.optional::<String>("variant")?;
    Ok(options.choice("params", Params::ALL.map(|params| (params.name(), params)))?.unwrap_or(&FAST))
}

fn main() -> ExitCode {
    let mut arguments = std::env::args().skip(1);
    let command = match arguments.next().as_deref() {
        Some("keygen") => keygen,
        Some("confirm") => confirm,
        Some("presign") => presign,
        Some("sign") => sign,
        Some("discard") => discard,
        Some("verify") => verify,
        _ => |_| Err(USAGE.into()),
    };
    match Options::from_arguments(arguments).and_then(command) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("tmqom: {error}");
            ExitCode::FAILURE
        }
    }
}
