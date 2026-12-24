//! The client that keeps the limit on refused responses, in a file.
use std::time::{SystemTime, UNIX_EPOCH};
use sylvanite::{Client, FileStore, Limits, Server, SysRng, V192, Wiping};

#[global_allocator]
static ALLOCATOR: Wiping<std::alloc::System> = Wiping(std::alloc::System);

fn now() -> u64 {
    SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |t| t.as_secs())
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let (server, pk) = Server::<V192>::generate(&mut SysRng)?;
    let (reference, dir) = (server.key_ref(), std::env::temp_dir().join(format!("sylvanite-{}", std::process::id())));
    // USE:
    // One store for each server; the same list of references and the same limits for all clients.
    let store = FileStore::open(dir.clone())?;
    let mut client = Client::<V192, _>::open(store, Limits::default(), &[reference.as_bytes()]).ok_or("limits")?;
    client.validate(&pk)?;
    let (request, job) = client.blind(&[b"input"], b"", now(), &mut SysRng)?;
    let outputs = match server.blind_evaluate(&request, b"") {
        Ok(response) => client.finalize(&job, &response, now())?,
        Err(e) => return client.cancel(job).map_err(Into::into).and(Err(e.into())),
    };
    // END
    assert_eq!(outputs[0], server.evaluate(b"input", b"")?);
    Ok(std::fs::remove_dir_all(dir)?)
}

#[test]
fn runs() {
    main().unwrap()
}
