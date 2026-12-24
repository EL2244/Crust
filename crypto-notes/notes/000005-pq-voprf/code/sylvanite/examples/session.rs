//! One evaluation of the verifiable OPRF, with both sides in one process.
use sylvanite::{Error, PublicKey, Server, SysRng, V192, Wiping};

// Erases freed memory, which can hold secrets.
#[global_allocator]
static ALLOCATOR: Wiping<std::alloc::System> = Wiping(std::alloc::System);

fn main() -> Result<(), Error> {
    // Server, once: keep server.to_bytes() secret, publish pk and the reference.
    let (server, pk) = Server::<V192>::generate(&mut SysRng)?;
    let reference = server.key_ref();

    // Client: check the key's proof, then blind. The second argument is the public tag of the T suites.
    let key = PublicKey::<V192>::validate(&pk, &reference)?;
    let (request, state) = key.blind(b"input", b"", &mut SysRng)?;

    // Server: count each answer against the client's quota.
    let response = server.blind_evaluate(&request, b"")?;

    // Client: a wrong response gives Error::Verify. Limit such errors, as Client does.
    let output = state.finalize(&response)?;
    assert_eq!(output, server.evaluate(b"input", b"")?);
    Ok(())
}
