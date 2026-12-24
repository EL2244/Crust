//! The commands of `tfaest`; `usage.txt` describes their options.

use crate::Result;
use crate::home::{Home, create, hex, read, read_array, unhex, write, write_secret};
use crate::options::Options;
use crate::reuse::Rule;
use faest::{EM_128F, Params, PublicKey, Scheme, SecretKey, Variant};
use std::path::{Path, PathBuf};
use tf_core::prg::os_random;
use tf_tcp::ChannelKey;
use tf_threshold::potluck::{self, Order, Presignature};
use tf_threshold::{Access, NodeCode, PartySet, Request, RoundPrice, Sid, keygen, v3};

/// Makes a key for the channel between two parties.
pub fn channel_key(mut options: Options) -> Result<()> {
    let output = options.path("output")?;
    options.finish()?;
    let key: ChannelKey = os_random();
    write_secret(&output, &key)
}

/// Generates a shared key.
pub fn keygen(mut options: Options) -> Result<()> {
    let mut home = Home::open(&mut options)?;
    let (scheme, access) = (scheme(&mut options)?, access(&mut options)?);
    options.finish()?;
    home.create_key("keygen", access.threshold, |abb| keygen::generate(abb, scheme, access))
}

/// Shares an existing key.
pub fn import(mut options: Options) -> Result<()> {
    let mut home = Home::open(&mut options)?;
    let public = public_key(&mut options)?;
    let (access, owner) = (access(&mut options)?, options.required("owner")?);
    let secret = (owner == home.me).then(|| read_secret_key(&options.path("secret-key")?)).transpose()?;
    options.finish()?;
    home.create_key("import", access.threshold, |abb| {
        keygen::import(abb, access, &public, owner, secret.as_ref())
    })
}

/// Makes presignatures.
pub fn presign(mut options: Options) -> Result<()> {
    let mut home = Home::open(&mut options)?;
    let (committee, signers) =
        (parties(&home, &mut options, "committee")?, parties(&home, &mut options, "signers")?);
    let (key, store) = home.load_key()?;
    require_variant(key.public_key(), Variant::Prime)?;
    // Connecting compares the rules, and only now does the whole pool connect. Two quorums that share
    // only corrupt signers would never notice that their rules differ.
    home.reuse_rule()?;
    let committee = committee.unwrap_or(home.everyone());
    let signers =
        signers.unwrap_or(PartySet::new(key.holders().iter().filter(|&holder| committee.contains(holder))));
    let mut request = Request::new(committee, signers, options.optional("count")?.unwrap_or(1));
    request.node_code = options.choice("nodes", NodeCode::ALL)?.unwrap_or(request.node_code);
    request.round_price = round_price(&mut options)?;
    let sessions: usize = options.optional("sessions")?.unwrap_or(1);
    options.finish()?;
    if !committee.contains(home.me) {
        return Ok(());
    }

    request.check(&key)?;
    home.fit_backend(committee, key.threshold())?;
    let directory = home.presignatures();
    for _ in 0..sessions {
        home.with_black_box(committee, "presign", |abb| {
            let presignatures = potluck::presign(abb, &key, &store, &request)?;
            abb.net().meter().stage("store");
            if signers.contains(key.me()) {
                for presignature in presignatures {
                    let name = hex(&presignature.sid());
                    create(&directory, &name, &presignature.to_bytes())?;
                    println!("{name}");
                }
            }
            Ok(())
        })?;
    }
    Ok(())
}

/// Prints the names of the presignatures that this party has not used, and any quorum they are allotted to.
pub fn list(mut options: Options) -> Result<()> {
    let home = Home::open(&mut options)?;
    options.finish()?;
    let (key, store) = home.load_key()?;
    for sid in store.ready() {
        match home.reuse_rule().and_then(|rule| Ok((rule, rule.default_quorum(&key, &store, sid)?))) {
            Ok((Rule::Allot, Some(quorum))) => {
                let members: Vec<_> = quorum.iter().map(|member| member.to_string()).collect();
                println!("{} {}", hex(&sid), members.join(","));
            }
            _ => println!("{}", hex(&sid)),
        }
    }
    Ok(())
}

/// Erases one presignature, or all of them, used or not.
pub fn discard(mut options: Options) -> Result<()> {
    let home = Home::open(&mut options)?;
    let wanted: String = options.required("presignature")?;
    options.finish()?;

    let (_, store) = home.load_key()?;
    let sids: Vec<_> = store.held().into_iter().filter(|sid| wanted == "all" || hex(sid) == wanted).collect();
    if sids.is_empty() && wanted != "all" {
        return Err("no presignature has this name".into());
    }
    store.discard(&sids)?;
    for path in sids.iter().map(|sid| home.presignatures().join(hex(sid))) {
        // The public part is missing if presigning was interrupted before it was written.
        if path.try_exists()? {
            std::fs::remove_file(path)?;
        }
    }
    Ok(())
}

/// Spends a presignature on a message.
pub fn sign(mut options: Options) -> Result<()> {
    let mut home = Home::open(&mut options)?;
    let sid = unhex(&options.required::<String>("presignature")?).and_then(|bytes| Sid::try_from(bytes).ok());
    let sid = sid.ok_or("invalid presignature name")?;
    let path = home.presignatures().join(hex(&sid));
    let (message, output) = (read(&options.path("message")?)?, options.path("signature")?);
    let quorum = parties(&home, &mut options, "signers")?;
    options.finish()?;

    let (key, store) = home.load_key()?;
    let presignature = Presignature::from_bytes(key.public_key(), &read(&path)?)?;
    if presignature.sid() != sid {
        return Err("the public part belongs to another presignature".into());
    }
    let rule = home.reuse_rule()?;
    let quorum = quorum.or(rule.default_quorum(&key, &store, sid)?).ok_or("signers is missing")?;
    let order = Order { sid, quorum, message: &message };
    rule.check(&key, &store, &order)?;
    let signature = home.with_channels(quorum, &hex(&sid), |net| {
        Ok(potluck::sign(net, quorum, &key, &store, &presignature, &order)?)
    })?;
    write(&output, &signature)?;
    store.discard(&[sid])?;
    Ok(std::fs::remove_file(path)?)
}

/// Signs under an unmodified FAEST v3 key, with one run of the MPC per message.
pub fn sign_v3(mut options: Options) -> Result<()> {
    let mut home = Home::open(&mut options)?;
    let committee = parties(&home, &mut options, "committee")?.unwrap_or(home.everyone());
    let (messages, outputs) = (options.list::<PathBuf>("message")?, options.list::<PathBuf>("signature")?);
    let round_price = round_price(&mut options)?;
    options.finish()?;
    if messages.len() != outputs.len() {
        return Err("each message needs its own signature file".into());
    }
    let messages = messages.iter().map(|path| read(path)).collect::<Result<Vec<_>>>()?;

    // The lock keeps the share from being retired in the meantime.
    let (key, _lock) = home.load_key()?;
    require_variant(key.public_key(), Variant::V3)?;
    home.fit_backend(committee, key.threshold())?;
    for (message, output) in messages.iter().zip(&outputs) {
        let signature = home.with_black_box(committee, "sign-v3", |abb| {
            Ok(v3::sign(abb, &key, committee, round_price, message)?)
        })?;
        write(output, &signature)?;
    }
    Ok(())
}

/// Verifies a signature, whoever made it.
pub fn verify(mut options: Options) -> Result<()> {
    let key = public_key(&mut options)?;
    let (message, signature) = (read(&options.path("message")?)?, read(&options.path("signature")?)?);
    options.finish()?;
    if !key.verify(&message, &signature) {
        return Err("the signature is invalid".into());
    }
    println!("valid");
    Ok(())
}

/// Generates a single signer's key.
pub fn single_keygen(mut options: Options) -> Result<()> {
    let scheme = scheme(&mut options)?;
    let (public, secret) = (options.path("public-key")?, options.path("secret-key")?);
    options.finish()?;
    let key = SecretKey::generate(scheme);
    write_secret(&secret, &[&scheme.id()[..], &key.public_key().x, key.secret()].concat())?;
    write(&public, &key.public_key().to_bytes())
}

/// Signs as a single signer.
pub fn single_sign(mut options: Options) -> Result<()> {
    let key = read_secret_key(&options.path("secret-key")?)?;
    let (message, output) = (read(&options.path("message")?)?, options.path("signature")?);
    options.finish()?;
    write(&output, &key.sign(&message))
}

fn parties(home: &Home, options: &mut Options, name: &str) -> Result<Option<PartySet>> {
    options.has(name).then(|| home.party_set(&options.list(name)?)).transpose()
}

/// The protocols check this too, but only once a session has started.
pub(crate) fn require_variant(key: &PublicKey, variant: Variant) -> Result<()> {
    if key.scheme.variant != variant {
        return Err(format!("this command is only for keys of the variant {}", variant.name()).into());
    }
    Ok(())
}

fn scheme(options: &mut Options) -> Result<Scheme> {
    let params = options.choice("params", Params::ALL.map(|params| (params.name(), params)))?;
    let variant = options.choice("variant", Variant::ALL.map(|variant| (variant.name(), variant)))?;
    Ok(Scheme { params: *params.unwrap_or(&EM_128F), variant: variant.unwrap_or(Variant::Prime) })
}

pub(crate) fn round_price(options: &mut Options) -> Result<RoundPrice> {
    Ok(options.optional("round-price")?.unwrap_or(RoundPrice::LOW))
}

pub(crate) fn access(options: &mut Options) -> Result<Access> {
    Ok(Access {
        threshold: options.required("threshold")?,
        helpers: options.optional("helpers")?.unwrap_or(0),
    })
}

pub(crate) fn public_key(options: &mut Options) -> Result<PublicKey> {
    Ok(PublicKey::from_bytes(scheme(options)?, &read_array(&options.path("public-key")?)?))
}

/// The file names its scheme, because one key must not be used with two.
pub(crate) fn read_secret_key(path: &Path) -> Result<SecretKey> {
    let [first, second, rest @ ..] = read_array::<34>(path)?;
    let (halves, _) = rest.as_chunks();
    let key =
        Scheme::from_id([first, second]).and_then(|scheme| SecretKey::new(scheme, halves[1], halves[0]));
    key.ok_or_else(|| format!("{}: not a secret key", path.display()).into())
}
