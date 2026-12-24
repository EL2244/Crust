//! Password hardening in one process: enrol, check, import an Argon2id hash, rotate the key, reset.

use sylvanite::SysRng;
use sylvanite::V192T;
use sylvanite::passwords::*;

#[global_allocator]
static ALLOCATOR: sylvanite::Wiping<std::alloc::System> = sylvanite::Wiping(std::alloc::System);

fn main() -> Result<()> {
    let rng = &mut SysRng;
    // The service. Real ones keep the quotas in journals (hardening_server.rs).
    let (secret, public) = SecretKey::generate::<V192T>(rng)?;
    let service = Service::new(b"shop", vec![secret.clone()], Quota::accounts(), Quota::moves())?;
    let send = |route, message: &[u8]| service.answer(route, message);

    // The web server. Real ones learn the key's reference from their operator, and keep records and counts in durable stores.
    let key = Key::validate::<V192T>(&public, secret.key_ref())?;
    let (costs, decoy) = (Stretch::default(), Memory::default());
    init(&decoy, rng)?; // once
    let door = Door::open(b"shop", vec![key.clone()], costs, Memory::default(), &decoy, Failures::in_memory())?;
    let door = door.with_imports(Stretch::new(65536, 2, 1)?);
    let login = |user: &[u8], password: &[u8]| {
        let rng = &mut SysRng;
        let (data_key, stale) = door.finish(door.check(user, password, rng)?, send, rng)?;
        // After Conflict (two logins at once) check again. Here the login has passed. If the renewal fails, log it: the next login tries again.
        if let Some(Err(e)) = stale.map(|r| door.finish(door.renew(r, rng)?, send, rng)) {
            eprintln!("not renewed: {e}");
        }
        Ok(data_key)
    };

    let (data_key, _) = door.finish(door.enrol(b"ann", b"correct horse", rng)?, send, rng)?;
    assert_eq!(login(b"ann", b"correct horse")?, data_key);
    assert_eq!(login(b"ann", b"wrong"), Err(Error::Denied));
    assert_eq!(login(b"nobody", b"wrong"), Err(Error::Denied));

    // An account from the old password table. Its first login replaces the old hash and gives the data key.
    let old = "$argon2id$v=19$m=65536,t=2,p=1$c29tZXNhbHQ$CTFhFdXPJO1aFaMaO6Mm5c8y7cJHAph8ArZWb2GRPPc";
    door.finish(door.import(b"bob", old, rng)?, send, rng)?;
    login(b"bob", b"password")?;

    // Rotation: the service adds the key, then the web server. Records are renewed as their users log in.
    let (next, public) = SecretKey::generate::<V192T>(rng)?;
    let newer = Key::validate::<V192T>(&public, next.key_ref())?;
    service.set_keys(vec![next.clone(), secret])?;
    door.set_keys(vec![newer.clone(), key], costs)?;
    assert_eq!(login(b"ann", b"correct horse")?, data_key);

    // Only a password renews a record. Bob was idle, so his record and data key go with the old key.
    door.set_keys(vec![newer], costs)?;
    service.set_keys(vec![next])?;
    assert_eq!(login(b"ann", b"correct horse")?, data_key);
    assert_eq!((login(b"bob", b"password"), door.retired()), (Err(Error::Denied), 1));
    door.finish(door.reset(b"bob", b"a new one", rng)?, send, rng)?;
    login(b"bob", b"a new one").map(drop)
}

#[test]
fn runs() {
    main().unwrap()
}
