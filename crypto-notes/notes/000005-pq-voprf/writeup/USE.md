# Running and adapting the code

The library has the calls of RFC 9497 (blind, blind-evaluate, finalize, evaluate) and a fifth, with which a client validates the server's key before using it. Part I covers the OPRF and what the security theorems leave to the application. Part II covers tokens, password hardening and the browser client. [SPEC.md](SPEC.md) is the normative document, and [the paper](../sylvanite.pdf) explains the construction. The labels C1 to C22 and A1 to A12 refer to the claims and assumptions in [SOUNDNESS.md](../SOUNDNESS.md). A behaviour marked *tested* is one that a test in this repository demonstrates.

# Part I. The OPRF

## 1. Suites and build

The verifiable suites, V and B, let a client detect an incorrect response, which is necessary wherever outputs are later presented to the server. The plain suite P does not. A trailing T means that the output is bound to a public *tag*, for instance an account's handle or a token's metadata. B, the batch suite, has no tag and evaluates many inputs in one request.

| Suite | Verifiable | Tag | Inputs | Request | Key | Use |
|---|---|---|---|---|---|---|
| `P192T` | no | yes, may be empty | 1 | 34.2 kB | 80.1 kB | hardening with a trusted service |
| `V192` | yes | no | 1 | 62.3 kB | 415 kB | single tokens |
| `V192T` | yes | yes | 1 | 69.2 kB | 658 kB | tokens with metadata, or hardening with any service |
| `B192` | yes | no | 31 | 183 kB | 713 kB | batches of tokens |

The crate lives in code/sylvanite. Native builds work with stable Rust 1.95 or later, but a wasm32 build needs the pinned nightly toolchain. To run one of the examples below, use `cargo run --release -p sylvanite --example NAME`.

```sh
cargo add sylvanite --path <this note>/code/sylvanite --features std,tokens,passwords
```

The build uses `std` only if a feature requires it. The feature `std` enables `FileStore` (records kept in files), `tokens` the API of section 5 and `passwords` that of section 6; `vectors` exists only for known-answer tests. A program that holds secrets installs `Wiping`, the allocator that clears freed memory, as the examples do. It also copies `[profile.release]` from this workspace (section 4). Build in release mode, since an unoptimised build is an order of magnitude slower and keeps its overflow checks. For development work, set `opt-level = 3` under `[profile.dev.package."*"]`.

## 2. One session

The server generates its key once. It then publishes the public key, which is large, and with it a *reference* of 57 bytes that names the suite and includes a hash of the key. The client takes the reference from a source it trusts and the key from any source whatever, then validates the key by checking the hash and the proof that the key contains. Every evaluation after this consists of one request and one response. The `info` argument supplies the tag and is empty for suites without tags.

```rust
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
```

Nothing in RFC 9497 corresponds to validation, but privacy depends on it. Under a key that has no valid proof, even one request can reveal the input, without `finalize` detecting it.

### Requirements on the application

Since these calls keep no counts and have no view of other clients, five points are up to the application.

1. **Key consistency.** A key or tag specific to one client identifies that client, so all clients must receive the same key and few tags. Because a cached key acts as an identifier set by the key's host, bundle the key with the client or fetch it anew at each visit. The transport also makes a client recognisable, so privacy between clients needs a relay (section 7).

2. **Input lengths.** Inputs reveal their lengths, so pad them to one length or hash them.

3. **Limit on rejected responses.** Keep a count of rejected responses at the client, and stop when it reaches a limit (section 3). P192T offers no such check, and anyone is able to alter its responses. Send its messages over a channel that authenticates the server and binds every response to the request it answers (SPEC.md 10.5).

4. **Rate limits and key lifetime.** Rate-limit answers per key and tag, atomically and before the answer is sent. Refusing a request can cost almost as much as answering it, since the server verifies a proof for every request. Retire each key after 2^55 to 2^63 requests, depending on the suite. The lifetime is 2^64 slot evaluations (SPEC.md 10.6). A slot is a plaintext packed into a request, and a verifiable request packs its input alongside the hidden check slots of section 3. Each slot counts as one evaluation and each input as one more. Each call of `evaluate` or `verify` on an input that an adversary chose, such as a presented token, also counts as one slot evaluation.

5. **Platform.** The randomness must be fresh and secret, and the memory free of bit flips (section 4).

Section 1 of SOUNDNESS.md gives the counts at which the bounds become vacuous. The counts of rejected responses are operating limits, because a server reaches them by guessing the client's hidden checks (section 3). The remaining counts are limits of the proofs.

### Keys

`Server::generate` can take seconds. Save `to_bytes()` (171 secret bytes) and publish the public key under `key_ref()`. `from_seed(derive_seed(master, label))` derives a key from a master secret. The call checks only a lower bound on the master's length. The proofs assume a master that is as long as a digest (56 bytes), is uniform and secret, serves one suite and takes each label once (A4, SPEC.md 9.1). Two different public keys derived from one seed can reveal the secret key. Keep each seed to a single suite, record `key_ref()`, and from then on derive the key only with `from_seed_expecting`, which compares it with the recorded reference.

`validate`, run by the client, checks the key's proof against a reference obtained from an authenticated source. To skip re-checking the proof, save the *short form* `shorten(&pk)`, the public key stripped of its proof, and `validated().reference()` in storage that nobody but the client writes to, and read them back with `Validated::from_protected_storage` and `from_short`. Neither loader checks a proof, and values supplied by a server must never be passed to either.

### Batches, redemption and errors

Each B192 batch holds precisely 31 inputs, processed by `blind_batch` and `finalize_batch`. The client state can be neither copied nor stored. A fork of the process or a restored snapshot still duplicates it, and the application must then finalise at most one of the copies (A5). `finalize` consumes the state both when it succeeds and when it fails.

`Evaluator::from_bytes(&server.evaluation_key())` can compute any output but does not answer requests. Use `verify` to test a presented output. Computing the output with `evaluate` and comparing the two reveals more and is not covered by any claim. A damaged evaluation key raises no error on loading; to guard against this, store it with `add_check` and load it with `strip_check`.

Stop reading at `MAX_REQUEST_LEN`, `MAX_PUBLIC_KEY_LEN` and `RESPONSE_LEN` bytes. Bound the length of tags as well, since they are hashed before the proof is checked. The API's error names drop the suffix Error from those in SPEC.md.

| `Error` | Meaning | Action |
|---|---|---|
| `InvalidKey` | malformed, its proof fails, or it is not the expected key | do not use it, and do not fall back to another key, suite or tag (SPEC.md 10.4) |
| `InvalidInput`, `Deserialize` | the input, tag, count or stored key is not allowed | correct the caller or the store |
| `InvalidRequest` | malformed, or the proof fails | refuse with one error that gives no detail, and count the request against the sender's rate limit |
| `Verify` | the response is incorrect | count it (section 3); the state is spent, and a further attempt is a new session |
| `Blind`, `KeyGen`, `Rng` | every attempt was rejected, or randomness was not available | call again, which draws fresh randomness; a derived key needs another label |
| `Fault` | the machine computed a value incorrectly, and nothing was released | take the machine out of service (section 4) |

## 3. Counting rejected responses

A request in a verifiable suite contains hidden check slots, whose pattern a server must guess if it alters its answer. A guess is right with probability 2^-39 (2^-42 for B192), and the client sees a wrong one as the error `Verify`. Attempts against all clients add up, so each client must cap how many it allows: it counts every `Verify`, stops at a limit and keeps the same key after any error (SPEC.md 10.4). Only the client can perform the check, and a third party cannot take its result as evidence. Unanswered requests are not counted. An output that is shown later is hidden only among the sessions that were answered and accepted, and a server shrinks that set by leaving requests unanswered. The OPRF's `Client` wraps the calls of section 2 and keeps the count in a store.

```rust
// One store for each server; the same list of references and the same limits for all clients.
let store = FileStore::open(dir.clone())?;
let mut client = Client::<V192, _>::open(store, Limits::default(), &[reference.as_bytes()]).ok_or("limits")?;
client.validate(&pk)?;
let (request, job) = client.blind(&[b"input"], b"", now(), &mut SysRng)?;
let outputs = match server.blind_evaluate(&request, b"") {
    Ok(response) => client.finalize(&job, &response, now())?,
    Err(e) => return client.cancel(job).map_err(Into::into).and(Err(e.into())),
};
```

A `Client` serves a single server and suite; an application opens at least one whenever it starts, and each session that it runs is a *job*. All such objects count in one store that the device keeps for that server. In the default configuration the store permits 8 rejected responses per day (the *limit*), of which one `Client` object may consume 2 (the *burst*); the day is the default *period* of the count. The count is raised and written to the store before any response is checked, then lowered again if the response passes; that way a crash cannot hide an attempt.

The limit is no more reliable than the store and the clock; if the store is lost or rolled back, the count starts again. The count is also observable, as a stopped client sends no more requests. A server or network attacker halts an object by using up its burst. By reaching the limit it halts every object on the store, after which it can recognise the client for the rest of the day. For this a count of limit − burst suffices, since the next object's burst then reaches the limit and shows which client opened it.

Below that count, C17 shows that one new object can be swapped once between two clients without an observer telling which of the two opened it. The claim is about the part of `Client` that Aeneas translates into Lean (code/bridge/src/holder.rs), in a model of the store and the clock, and holds under these conditions.

- The two clients are in the same period, their clocks move together, the inputs have equal lengths, and both counts remain below limit − burst (6 under the default settings).
- The swap is covered only until either application ends, and only if no other object of a client finalises a session, even on a correct response, while that client's count, without what the swapped object adds, stands at limit − burst − 1.
- Faults of the store follow the object, so a device whose own store fails is not hidden.
- Outputs of the swapped sessions are revealed only for both clients together, under one key and tag. If outputs are revealed, the suite must be verifiable, and the bound grows with the sum of all limits over all periods.

Because sessions of one object share its burst and the claim treats them as linked, a session that must not be linked to the application's other sessions needs a separate object. The claim says nothing about key fetching, the choice of tag and time, or transport. Section 5 of SOUNDNESS.md sets out its scope, and section 3 of that file says where `Client` departs from the model.

### Keys, stores and clocks

`Client` takes the first reference from a list that is the same for every client, and validates the key each time it starts. `open_trusted` also loads short forms, without checking a proof, so use it only for a list whose maker has validated the keys; if unlinkability matters, do not give it references that an individual client has pinned.

Use exactly one store per server, and the same limit, burst and period for all of its users. The store must be protected against reading, writing, rollback and erasure by any other party, and is never recreated. Open only as many objects as unlinkability requires, since a server can add one burst to the count for every object, k bursts for k objects, up to the limit.

A `MemoryStore` loses its contents when dropped. The file stores in this crate check a directory's mode (0700) but not who owns it, and offer no protection against rollback, so put them where only the application's account can write. In a store that the application provides, `swap` returns true only if the record was unchanged and has been replaced atomically and durably, and `read` returns None, not an empty record, when the record cannot be read. When several processes share a store, it must implement `lock`, and the stores must be opened after forking.

Read `now` afresh for each call from a clock that never goes backwards, and put a bound on how far that clock can jump. A reused reading can grant one burst too many, and one reading that lies far in the future keeps the count from renewing before that time; both effects are tested. Cancel any job that gets no response, because only 64 can be open.

| `ClientError` | Meaning | Action |
|---|---|---|
| `Key`, `Unknown`, `Input` | the key was refused; the key is not loaded or the job is not open; the input is not allowed | correct the list or the caller, and keep the same key |
| `Limit` | the limit or the burst is used up, or 64 jobs are already open; the job remains open | cancel jobs without a response; otherwise wait for the next period and report the count to a third party (SPEC.md 10.4) |
| `Store` | the record failed; the job remains open. Failed writes consume the burst and end in `Limit` | retry once, then repair the store, without recreating it, and open a new `Client` |
| `Blind` | blinding or the generator failed | call again |
| `Verify` | the response was rejected and counted | as in section 2 |

## 4. Randomness, faults, erasure and timing

Most of the proofs assume that the machine behaves correctly. The countermeasures in the library, and the reach of each, are described below.

### Randomness

When the randomness is known, guessable inputs are exposed and the check slots are defeated (tested); when seeds are predictable, keys are disclosed (A4). For these reasons, `rng` must be a cryptographic generator. The crate XORs the output of every draw with fresh bytes from the operating system, to make a generator that repeats after a fork harmless. No such second source exists in browsers or on bare-metal targets, and after a snapshot is restored the system's source can repeat.

### Faults

If a bit of a server's key, or of the tables derived from it at load time, stays flipped, a client can recover the key. Against this, `blind_evaluate` decrypts the request twice, with two copies of the key, and the server compares a checksum over the loaded key and its tables before and after each answer. On any difference it returns `Fault` and halts at once. Clients see the answers of a fault-free server up to the halt if a stored copy of the decryption key or one stored number under the checksum (a byte, a limb or a coefficient) changes persistently, or if one of the two computations of a response goes wrong (C4, where the code that halts is a model). A flip during a call can instead end the call in a panic (tested), which halts the key if the build unwinds and aborts the process under the release profile. Evaluators likewise compare the checksum and halt, and `faulted()` reports a halt.

The moment of the halt can depend on the key, which makes each reload or replica one more attempt for the attacker. After a `Fault`, record it durably, take the machine out of service, and do not restart it automatically. Treat any panic or crash of a server as a `Fault`; the example servers record panics with a panic hook, which a crash by a signal does not run. Disable core dumps, because an abort erases nothing and the dump holds the loaded key.

The protection reaches only as far as the loaded key of a `Server` or `Evaluator`.

- Flips in the program's code or constants, and flips that happen before the load, go undetected. They can cause wrong replies, additional outputs or disclosure of the key (tested on a constant), which is why servers need ECC memory and isolation.
- Callers of code/core get neither the checksum nor the halt; one persistent flip there reveals the key (tested).
- Clients have no checksum. A single flip in the tables a client has loaded can reveal the input to the server and let wrong outputs through (tested).
- Neither `to_bytes` nor `evaluation_key` compares a checksum, not even after a `Fault`.
- In the applications of Part II, quotas have no checksum; the table of spent tokens duplicates its hash key, expiries, lengths and the mark up to which entries have been dropped, but not its entries.

Section 5 of [SOUNDNESS.md](../SOUNDNESS.md) lists the other faults that the claim excludes, among them changes that cancel in the checksum and transient faults outside the two computations, and gives the loss in the bounds per reload or replica.

### Erasure

A key, state or output is erased when it is dropped. Scratch buffers are erased only under `Wiping`, which also leaves 40 bytes of each block unused, at the ends where the inner allocator may look for its links. Since operations on secrets finish by overwriting the scratch registers and 64 KiB of stack (128 with debug assertions), a thread needs that much stack on top of the caller's frames. `guarded` extends this overwriting to the caller's code. Neither alternate signal stacks (tested) nor the bytes that the caller copies out are cleared.

`finalize` and the erase calls of api.rs are proved, in the source of code/core, to set the secrets of a session, a server or an evaluator to zero (C2). That drops make these calls, that temporary values are erased and that the compiled code clears the memory is [tested](../bench/ct/README.md#taint-tracking-and-what-is-left-behind) but not proved.

### Timing

The calls listed in lean/Sylvanite/Spec/Claims/Calls.lean are proved to run in constant time at the source level with respect to branches, indices and allocations (C3). Power, speculation and other threads lie outside the claim. SPEC.md 10.1 sets out what the OPRF's API makes public, and section 5 of SOUNDNESS.md the narrower terms for tokens and passwords. Argon2id, in particular, reads memory at addresses that depend on the OPRF's output (A11).

Native binaries are tested for constant time on the code paths that the tests exercise. They are built with the pinned compiler and stable 1.95 and 1.100, with this workspace's release profile and four others, for the target-cpu x86-64, x86-64-v3 or aarch64's default. Dependent crates must copy the release profile (overflow checks disabled) and rerun the tools/ct tests whenever the compiler, the profile or the target-cpu changes. The targets differ as follows.

- On x86-64, a trusted macro dispatches at run time to AVX2, and to AVX-512 for Keccak. Leave sylvanite-core at the workspace's optimisation level, the one at which check.sh tests the AVX-512 code. Secrets are processed with MXCSR = 0x1fbf, the setting Intel recommends. `guarded` and each call of `Wiping` begin with 64 stores of zero, which on Zen 3 and Zen 4 push copies of secrets out of the queue of stores. DOITM cannot be set from user code, and some instructions absent from Intel's list for it are assumed to be data-independent.
- On aarch64, DIT is set if Linux, Android or an Apple system reports it, and on other systems only if the build has the target feature `dit`. FMOV between register files is assumed to be data-independent.
- For wasm, neither the bytecode nor the machine code that a runtime compiles it to is tested for constant time.
- Building for any other target, or for a target-cpu with AVX-512 or SVE (such as `native` on a processor that has it), requires `--cfg sylvanite_unchecked_target`, and a target without vector registers is rejected.

On some cores the timing of loads or the prefetcher depends on data even when no branch or address does, and compiled code such as this library cannot rule that out. Note 000002 [lists the effects by processor](../../000002-fast-p521-p384/writeup/A-lifting.md#processors). A [timing test](../bench/ct/README.md#timing) compares running times on special and on random secrets, and inserts delays to measure what it can detect. Its stored runs cover twelve server processors on shared hosts and an Apple M2 in a virtual machine, and say nothing about other processors. No difference appears on Cascade Lake, Sapphire Rapids, Zen 2, Neoverse N1, Neoverse V2 and the M2. The others show small ones, in cases where taint tracking finds no branch or address on secrets; on four of these, disabling speculative store bypass (SSBD) removes them.

| Processor | Differences |
|---|---|
| Ice Lake | Zero, constant and sparse secrets, up to 0.3% of the time (0.6% for a single input); none with SSBD |
| Emerald Rapids, Granite Rapids | Words that look like pointers, up to 1% of a short call (2% for a single input); a few cycles among random secrets; none with SSBD |
| Zen 3, Zen 4 | Up to 5 cycles for zero and sparse secrets (10 for a single input); up to 2 cycles r.m.s. among random secrets; more with SSBD |
| Zen 5 | By the clock, constant secrets, up to 0.03%; none in cycles of the core |
| Neoverse V1 | 2 cycles in 13,000 in one function, for constant secrets; none with SSBD |

On Ice Lake, Emerald Rapids, Granite Rapids and Neoverse V1, run calls on secrets with SSBD. On Linux and Android, `ssbd(|| …)` around calls of the library sets it for the calling thread and restores it afterwards. It has an effect on aarch64 and on Intel's cores other than Skylake-SP, Cascade Lake and Sapphire Rapids. Elsewhere, or if the system refuses, the calls run unchanged. `ssbd_is_on` reports whether SSBD is active, except when Linux on aarch64 sets it for all threads. The library does not set it automatically, since this needs up to three calls of `prctl`, which a seccomp filter has to allow. Its [cost](../results/ct/ssbd.csv) is up to 6% of the time of a call of P192T or V192, and up to 13% in `finalize`, of which under 2 µs are the system calls. Leave it off on Zen 3 and Zen 4, where the setting enlarges the differences to up to 0.4% of a call. On Apple's M2, DIT does not stop the prefetcher.

Zero does occur as a secret in use, as the multiplier mu_j of a dummy check slot of Blind, which holds only the client's random offset gamma_j and whose position must stay hidden from the server. The step that handles it shows no difference on any of these processors, but finer cases show up to roughly a cycle on Zen 5, by the clock, and on Ice Lake without SSBD ([details and limits](../bench/ct/README.md#differences)).

Native code is tested on Linux and, by the timing test, on macOS too. The library computes nothing in floating point, and builds with landing pads [run under control-flow protection](../bench/ct/README.md#floating-point-and-control-flow-protection).

# Part II. Clients and applications

## 5. Privacy Pass tokens

A client uses a token to show a site that an issuer has vouched for it, without revealing which client it is. In this profile a token pairs an OPRF input with its output, which the client obtains blindly from the *issuer*. The site, which RFC 9576 calls the *origin*, has the evaluation key, recomputes the output and records that the token is spent. The profile has neither public verification nor private metadata.

Blinding hides which request produced which token, but not the key or the time of a request, and these can identify the client. A fourth party, the *publisher*, prevents an issuer from giving one client a separate key: it provides all clients with the same dated list of keys. To keep the time of a request from linking it to a visit, the token client fetches tokens before they are needed. Once a day, at a time that it sets, it *refills*, fetching one batch of tokens for the next day whatever number it has left. On a challenge from a site, it presents a token from the previous day's batch, without contacting any other party. The daily cost under B192 is 186 kB for 31 visits, with the key counted separately.

The remaining leakage is mostly which clients have tokens. The issuer can single out one client to serve or refuse. Sites that accept the same tokens can drain a client's tokens and observe the count. A mark of this kind lasts one *period*, a day by default. Serving the same client alone in every period lets the issuer renew the mark. An issuer that hosts the key can keep it up until the next key, even through a relay, by withholding a new key from all other clients. At a site that links a user's visits by other means, such as an account, marks accumulate and identify the client (C19; the paper's appendix *The Token Client* sets out the complete leakage).

### Example

The code below is an excerpt of examples/privacy_pass.rs that runs all parties in one process. It sets up the keys and the first list, gets one token on demand, and later gets a batch one day before it is needed. `Direct` plays the part of the network and `held` tallies the tokens for the current period and the next. The example simplifies by using long-lived keys, having one issuer offer both kinds of issuance, granting every quota through the last argument of `answer`, and letting the issuer publish its own list.

```rust
// Once: keys, stores of spent tokens, and the first list. Keep key.to_bytes() and the publisher's state.
let (rng, now, names) = (&mut SysRng, clock(), ("issuer.example", "site.example"));
let (single, batch) = (TokenType::of::<V192>()?, TokenType::of::<B192>()?);
let keys = vec![IssuerKey::generate(single, now - DAY..now + 90 * DAY, rng)?, IssuerKey::generate(batch, now - DAY..now + 90 * DAY, rng)?];
SpentFiles::create(&dir.join("single"))?;
SpentFiles::create(&dir.join("batch"))?;
let origin = |t, key: &IssuerKey, spent| Origin::new(t, names, vec![OriginKey::from_bytes(&key.origin_key())?], vec![], spent);
let origin_1 = origin(single, &keys[0], SpentFiles::open(dir.join("single"))?)?;
let origin_31 = origin(batch, &keys[1], SpentFiles::open(dir.join("batch"))?)?;
let (public, issuer) = (keys[0].public_key().to_vec(), Issuer::new("/token-request", keys)?);
let list = publish(History::Launch, "https://issuer.example", &issuer.directory(), now)?.list.unwrap();

// On demand: simple, but the time of the request links it to the visit. A real issuer charges a quota in the last argument.
let mut client = OnDemand::<V192, _>::open(FileStore::open(dir.join("count"))?, names.0, list.clone(), &public, b"", clock)?;
let post = |body: &[u8]| Ok(issuer.answer(ON_DEMAND, body, &[], now, |_tokens| true));
let token = client.token("site.example", origin_1.challenge(now)?.as_bytes(), rng, post)?;
assert_eq!(origin_1.redeem(token.as_bytes(), now), Ok(()));
assert_eq!(origin_1.redeem(token.as_bytes(), now), Err(Error::Spent));

// A day ahead: 31 tokens from one request.
let settings = Settings::new(batch, names.0, "https://issuer.example", list, "site.example");
let mut client = Client::new(settings, RecordFiles::open(dir.join("wallet"))?, Direct(issuer))?.with_clock(clock);
client.refill(rng)?;
let now = CLOCK.fetch_add(DAY, Relaxed) + DAY;
let token = client.authorize("https://site.example/page", 401, origin_31.challenge(now)?.as_bytes(), rng)?.unwrap();
assert_eq!(origin_31.redeem(token.as_bytes(), now), Ok(()));
assert_eq!(client.held()?, [30, 0]);
```

The commands below run the same parties over HTTP without TLS. They assume that `cargo build --release -p sylvanite --examples --all-features` has been run and that E=target/release/examples is set. The comments opening token_server.rs and token_client.rs explain the arguments.

```sh
$E/token_server init keys http://127.0.0.1:8080
$E/token_server serve keys 127.0.0.1:8080 127.0.0.1:8080 1000 &
$E/token_client demand=http://127.0.0.1:8080/protected/V192 count keys/list V192 http://127.0.0.1:8080 127.0.0.1:8080
$E/token_client refill wallet keys/list B192 http://127.0.0.1:8080 127.0.0.1:8080
$E/token_client http://127.0.0.1:8080/protected/B192 wallet keys/list B192 http://127.0.0.1:8080 127.0.0.1:8080   # Empty until tomorrow, UTC
```

### Wire format

The privately verifiable token types for RFC 9576 to 9578 are 0x5303 (V192), 0x5304 (V192T, where the extensions serve as the tag) and 0x5305 (B192, whose requests each hold 31 tokens). A token is 154 bytes long. The profile follows RFC 9578, and SPEC.md 11.4 notes where it departs. The main departure is that token-key holds a 57-byte reference that clients ignore in challenges, and the actual key is served at /.well-known/sylvanite/HEX. Each directory entry must carry not-before and not-after. Extensions include their two-byte length, making the empty value `[0, 0]`. Under V192T a client fixes a value of the extensions for each set of sites that share tokens (a *cell*, defined below). The issuer's host reads a body only up to the length that `Issuer::max_request` returns. `Issuer::directory` writes only the keys of that issuer.

### The token client

`tokens::Client` takes as its configuration an issuer, a token type, the list and up to 16 *cells*. A cell is a value of origin_info, paired for V192T with a value of the extensions, and it decides which sites a set of tokens is valid for. An empty origin_info allows every site, so a site that receives a token can spend it at another; the setting `origins` limits the sites whose challenges the client answers. Since sites can read this list from the answers they get, it belongs to the application rather than the user. Each name is a host name rather than a URL and must match the challenge byte for byte. Time is split into *periods*, whose default length is one day. The client never responds to a challenge by sending a request. It has three calls:

- `refill` is triggered by the application's timer and fetches one batch per cell and period, to be used in the period after. It tries once, and a batch that has been spent is not replaced early.
- `authorize` consumes one stored token at each visit, without contacting any other party.
- `forget` discards the stored tokens.

When a period is one UTC day, the table below gives the schedule by the client's clock (SPEC.md 11.4 expresses the rules in seconds).

| Time | Event |
|---|---|
| 00:00 | the tokens fetched on the previous day come into use, and older ones are no longer used |
| 01:00 to 21:00 | `refill` may start a pass over the cells |
| 22:00 | the refill of a cell may no longer start |
| 23:00 | no refill starts a further step, since each is limited to an hour |

The *idle hours* of a period, whatever its length, are its first hour and its last three hours, and no pass starts during them. Having accepted the list, a refill writes the period into the store before contacting anyone. Every failure after the period is written, including a refused connection, returns an error and consumes the period. Later calls of `refill` return 0, as they do during the idle hours. Tokens first become usable one period after the first refill. `forget` drops the tokens held under the current settings and those of the cell in progress, but it keeps the key, the count of failed sessions and the notes on which cells were tried. An ongoing refill continues with the later cells, so call `forget` again once it has finished.

Clients with the same settings form the anonymity set. Any difference in type, key, issuer, cells or their order, batch size, limit on failures, relay addresses or `origins` divides it. One configuration that keeps the set large combines B192, one cell shared by many sites, a period of one day, keys that last 28 days and overlap by one week, and an application that runs continuously.

### Requirements on the host

The privacy claims depend on these conditions (A10, A12).

- Refills go through a relay (section 7) and run on a schedule that is independent of both visits and the store. Do not use issuance on demand with the same issuer. The native client has no timer. The browser client's timer keeps an independent schedule only within a single page that runs without interruption on a device that stays online. While the browser reports that it is offline, a refill returns `Network` without using up the period, so outside the idle hours the issuer sees the refill within an hour of the device's return to the network.
- Call `authorize` once for each visit, never after a redirect. Keep separate `tokens::Client` instances for visits and for refills, and create new ones for each new list. The `Http` supplied by the caller must open fresh connections and honour the deadline it is given.
- All clients have the same settings, with the publisher's window, a period of at least a day and no cell listed twice. The *window*, seven days by default, bounds the age of a list and spaces the keys (SPEC.md 11.2). Set up the store once, while it is empty, and do not alter the settings afterwards. A wipe, or any change of issuer, type, period or cells, restarts the count of failed sessions.
- An individual `secret` (a MAC key for the stored key) is held either by every client or by none. It must be random, and whoever can write the records must be able neither to read nor to replace it, because under it the stored key loads without a check of its proof.
- Keep records and their names secret, swap them atomically, and never roll them back or copy them (the rule for directories is in section 3). Unspent tokens can be redeemed until their key ends. They stay in the records until `forget` is called or a refill obtains tokens three periods, or a multiple of three, after the one that fetched them.
- Send tokens immediately over TLS to the named origin, with no cache, referrer, redirect or credentials.
- Keep clocks steady, close to true time and at most 3000 seconds from other clients' clocks. A clock's offset persists. Sites can observe it near the turn of a period, and the issuer can observe it near the ends of the refill hours. An interrupted refill prevents any other refill from running for 65 minutes or, if the clock had run well ahead, until the time it had shown.

### Issuer

Authenticate the client and charge its quota before answering, and make no refund. The last argument of `answer` is called with the number of tokens to charge (31 for each B192 request) and must take them from the quota atomically. Under V192T, the argument `allowed` lists only the values of the extensions due to that client. The examples hold counts in memory and contain no TLS and no attester. Use a key for one token type and answer requests under it only through the issuer, since an answer given elsewhere yields tokens outside the quota (A10).

A new key reaches clients through the issuer's directory, from which the publisher makes the list. Once listed, a key cannot be withdrawn. Keys are rotated in four steps.

1. Generate the new key weeks before its start, and set that start at least two periods before the older key ends; `publish` does not check this overlap.
2. Save the key and construct new `Origin`s that hold both keys. Through an `Arc` the same store survives the change. If the key is missing, each new token yields `NoKey`.
3. Build a new `Issuer` with both keys and serve its directory, which the publisher must see at least eight days before the new key starts. Requests name a key by one byte of its id, and `Issuer::new` returns `Directory` if two keys of a type that are valid together share that byte; in that case generate the new key again.
4. Drop the older key once it has ended.

When a key is stolen, keep it on the list, take it out of the origins and add the next key if it is not listed yet. Clients are left without tokens until the next key has started and a whole period has gone by after that. With a key added only then, this takes nine days at minimum, and with a 90-day key, tokens come back 61 days after its start at the earliest, since a key may end at most 30 days after the next one starts (SPEC.md 11.2). Keep keys short-lived so that this gap is small.

### Origin

The origin is trusted as much as the issuer, because it can create tokens. Origins accept, under a key that neither party has lost, at most as many tokens for a value of the extensions as were issued for that value or otherwise given away (presented by an honest client, say), up to the OPRF's bound on forgery; a token accepted twice gives a collision of SHA-256 (C18).

The second statement rests on the store of spent tokens, which is the origin's responsibility, and on the end of a key never being postponed, because the entry of a spent token is dropped after that end. Origins that accept the same tokens (those sharing type, issuer and origin_info) all use a single store with one writer, which is never recreated or rolled back before its keys expire. A restart clears `SpentMemory`, and `SpentFiles` serves only one process, so several hosts must share a `SpentStore` that they provide. Its `insert` must test for the nonce, under any expiry time, and record it in one atomic and durable step. It must also return `Spent` for any expiry time whose entries it may have dropped, since otherwise a host whose clock lags or is set back accepts a token again. If the log is deleted during operation, tokens can be accepted a second time after a restart. If the clock has run ahead, valid tokens are treated as `Spent` until that time (tested).

A token remains valid until its key ends, and up to that point every spent token takes 32 bytes on disk and an entry in memory. No client but the honest one respects periods: a modified client can build up its quota over the key's lifetime and spend the whole of it at once. A forged token can be presented by anyone, with no credential needed, and the origin pays one evaluation to refuse it. `tokens::Client` never answers a challenge with a redemption context; `with_contexts` is provided for issuance on demand. Both `redeem` and `answer` block.

### Publisher

Every privacy claim assumes that all clients select the same key (A10), and the publisher, which is independent of the issuer, ensures this. It runs `publish` daily, which checks the issuer's directory of keys against the rules of SPEC.md 11.2 and dates a new list. It does so with one state for each issuer, which has one writer and is never restored from an older copy, and with a steady clock close to true time, and it stores the state durably before releasing the list. The token client cannot check any of this.

Clients do not need to hold the same version of the list. In a given period, every in-date list from one publisher's history gives the refills of clients with the same settings the same key, if any, and the same address (C19). At the default window this needs a publisher whose clock is no more than 3000 seconds behind any client's and less than 22 hours ahead of it.

Every client needs a new list before its own runs out, because a client without a current list receives no tokens, which distinguishes it from other clients. A list remains valid for the window minus up to one period (some six days with the defaults). With the defaults it is good for refills up to the sixth day after the day of its date (the seventh if it is dated in the last two hours of a day), so fetch more often than weekly. Neither the issuer nor any site may control the channel, and because lists carry no signature the channel must be authentic, as with code. The claims say nothing about fetching a list, which is as visible as any other fetch.

`publish` refuses a directory that breaks the rules at a window of seven days or changes the request URI, so a new key of a type already listed must be seen eight days before it starts. A refused directory leaves the old state in force, and no new list is dated until the issuer removes the refused entry, which gives an issuer a way to stop every client.

Call `History::Launch` once, at the first start, with every type listed; a result that is not stored amounts to a dry run. `History::Again` accepts a key announced too late while applying all the other rules. `History::New` either replaces a lost state or follows a key dropped early, and it allows old keys to return. Neither of these two produces a list for eight days. No claim covers them, a type added later, or the first days after Launch.

### Errors

| Party | Error | Meaning | Action |
|---|---|---|---|
| client | `Empty` | no stored token matches | go on without a token; this must not trigger a refill |
| | `Directory` | the list is missing or stale or violates the rules | supply a new list; the period is not used up |
| | `NoKey` | no key is valid at the start of the period, or the selected key ends before the next period does | wait; the period is used up |
| | `Refused`, `Network`, `Oprf(Verify)` | the issuer or key host refused, was unreachable or answered incorrectly (an invalid key included), or the generator failed | wait; the period is used up, except after `Network` in a browser that reports itself offline |
| | `Budget` | too many failed sessions in the last day (8, or twice the cells if that is more). With one try for each cell and period, `Client` meets this limit only after its clock went back | check the clock and wait |
| | `Store` | a record failed, or a deadline passed | in a visit, go on without a token. `forget` clears a damaged record of tokens, and a damaged key is fetched again; damage to the records of periods, of failures or of the lease (the lock that a refill holds) stops refills until the store is replaced |
| | `Challenge`, `Extensions`, `Unsupported`, `Malformed` | not for this client, a bad setting, or a list or reply that does not parse | go on without a token |
| origin | `Forged`, `Spent`, `NoKey` and those of the previous row | anyone can cause these | the same 401 with a challenge for all of them, without detail |
| | `Store` | the store failed; after a failed write it refuses all tokens until a restart (`store_stopped`) | 503; raise an alert |
| origin, issuer | `Oprf(Fault)` | see section 4 | 500 or 503; take the machine out of service |
| publisher | `Directory` | a rule of SPEC.md 11.2 is broken, the request URI changed, or the clock went back | release no list; tell the issuer |

### Issuance on demand

`OnDemand` (V192, V192T) stores no tokens; like RFC 9578 clients, it requests a token on being challenged. It is simpler, but it gives up the privacy described above, since the logs kept by the issuer and the site are enough to match a request to its visit, and the issuer can fingerprint a client by refusing it. Forgery and double spending are bounded (C18). That is all that is claimed for it; its code is not translated into Lean. A request's bytes do not link it to its token among clients that share a key and extensions, up to the terms for blinding and the error probability of the checks; the paper's appendix *Tokens* argues this.

The key is fetched from `key_path(&current_key(..))`. Two rejected responses halt the object and eight halt the store, at every site, until the end of the day (`Budget`); `Refused` is not counted. Each call costs a token, so the application chooses the sites for which it calls. It passes as `site` the host, with its port, that sent the challenge in a 401 over TLS and not after a redirect, which `token` cannot check, and it sends the result to that host once. After `NoKey` or `Directory`, open the client again with the new key or list.

## 6. Password hardening

Hardening involves a second party in order to stop an attacker who has copied a table of password hashes from searching it offline. On the web server (`Door`), every account has a *record* that only an OPRF output can open. The key of that OPRF is in the custody of a rate-limited *service* (`Service`), and a stolen record cannot be searched without the service.

A login consists of the web server blinding a hash of the password and sending one request. The tag of the request includes the record's *handle*, a random value drawn for each password, by which the service counts requests against a quota. The web server unblinds the returned answer, stretches it with Argon2id and opens the record; the record keeps a *data key* for the account. A login costs one request and one Argon2id call, whose default parameters are 64 MiB, 3 passes and 4 lanes. Setting a password, at an enrolment, a change or a renewal, costs an Argon2id call of its own and one request, or two under P192T, each charged to the quota. The handle reaches the service; names and passwords never do. While the password stays unchanged, the handle acts as the account's pseudonym. If a service can try names at the web server, it links them to their handles.

If a name has no record, the web server derives a handle from the name and its *decoy secret* and goes through the same steps as for any other login. When the service's key changes, a record is *renewed* on its next login and never otherwise, so an account left idle or locked until the old key is retired must go through `reset`, losing its data key.

### Example

The example walks through enrolling a user, importing an old hash, rotating the key and resetting the account that missed the rotation. `finish` brings a call to completion by way of `send`, the channel to the service.

```rust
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
```

hardening_server.rs and hardening_client.rs repeat this over HTTP and with files (restart the server after `rotate`). `resume` is for asynchronous hosts and advances a call by one step. SPEC.md 11.5 specifies the protocol.

### Web server

On top of its records, the web server keeps the reference of the service's key, the decoy secret and a failure count.

Take the suite and the key reference from the web server's operator, not from the service: a record enrolled or renewed under a planted key can be searched offline once it is stolen, and C20 claims nothing for it. Keep `Key::to_stored` in storage to which the web server has sole write access, because `Key::from_stored` checks no proof, and under a key without a valid proof one request can reveal the hash of the password (section 2).

The record store replaces a value durably and only if it is unchanged since it was read, and it is never rolled back (A11), since a restored record brings back the earlier password. The `Directory` store of this crate does not resist a rollback. Every record store has one decoy secret, common to all web servers, which run with identical keys and costs. Created once by `init`, it is kept permanently and separately from the records. A new decoy secret causes imported accounts to be `Denied` without any alarm.

The durable *failure count* (type `Failures`) stands in for the limit of section 3: four rejected responses within a short time halt all logins at that web server for up to six hours. Each web server must keep its count in a separate store, so n web servers tolerate n times as many rejected responses. The count is kept across changes of key and is not rolled back (A11). It needs a clock that does not jump, since a jump forward forgives rejected responses, and so does time that passes twice, as after the clock is set back.

The count bounds what a service or network gains under V192T by guessing the check slots. Every rejected response that the counts permit adds 2^-39 to the bounds on guessing a password, forging a record and causing a wrong verdict, and twice that for data keys (C20, C21). For one guess and a mass of 2^-20 for the two likeliest passwords, the bound on guessing, at the default rate and alongside 2^40 logins, reaches twice that mass after 2^8.4 server-years, with the terms for the hardness assumptions set to zero. Each further bit of the password halves the mass, and with it this time. This cap on the term for check slots is proved for steps that run in turn, whereas `Door` overlaps them, and the bounds of C20 are for classical attackers and one hidden password. The bound that models Argon2id as a random function has no such cap. It rises by four times 2^-39 for every login, enrolment or *second step* of any user, the second step being the one that writes the new record after a login has changed the password or renewed an outdated record.

Because a failed write or a kill during `resume` may be recorded as a rejected response and lead to `Halted` (tested), drain the server before stopping it. `stopped()` reports a halt for the operator's alarm. A halt ends without intervention as the count recovers. To end it sooner, repair the channel, stop the web server and `swap` the entry "failures" of its store to `None`. Every reset of this kind permits another four rejected responses, not counted in the bounds above (A11).

The application keeps to these rules.

- A record is bound to its name and tenant (the customer of the service, named in the tag); under any other name or tenant it returns `Denied` without raising an alarm. Normalise names and passwords, and use an unchanging name. An account is renamed by running a login and enrolling once more with a new data key.
- The account's quota is charged for every answer, be it for a correct password, an enrolment, an import or a lost reply, so anyone able to reach the web server can keep an account locked. The default rates are under *Errors*, and `Quota::new` sets others. Have the web server cap attempts from unknown devices at a rate lower than the service's. Should a reply be lost, send the same message again within `send`: the service replies from the cache while the answer is still cached, but a new call counts against the quota once more.
- Report `Limited` and `Halted` to the user as `Denied` and log them, and pad every reply out to a fixed duration. Because setting a password is charged to the account's quota, a name with a record gets `Limited` one or two tries sooner than a name without (tested) until the charge has refilled, which takes 144 minutes in V192T and 288 in P192T at the default rates. `Limited`, an already taken name at `enrol` and a missing name at `reset` all return at once, and other timing differences arise with two suites, two costs or imported records.
- Log failed renewals and watch `retired()`, the count of logins denied because the record's key or import is retired.
- Create the user's login session while the application's password-change lock is held.
- `reset` checks no password, so let a user set a password with it only after authenticating that user by other means.

### Service

The service holds its keys and the quotas. Its keys serve hardening only, since another use that answers under them for the same tags bypasses the quota. Back up the keys; if they are lost, so is every account. Leaving the scheme requires each user to log in.

Against an attacker who has stolen records but holds no key under which to test them, the quota bounds the guesses with which it can name a password (C20). Their number is at most the attempts made at the web server plus what the quota grants one handle over the period of the attack, taken once for each enrolment with the password or change to it and once for each login that tried it on a record that was never stored with it. That period holds the attacker's requests under the handles of the stolen records, before or after the theft. If the password was tried on a record stored with another one, as when a user types an old password, it also holds all other requests under the handle of that record. A small second quota is reserved for renewals; its requests are extra and fall outside the claim. `Service` answers the calls under one handle in turn, as the claim assumes: up to three wait, and further ones get `Limited(1)` (tested).

Records under a stolen key are protected by Argon2id alone. If Argon2id is modelled as a random function, each call at the costs in use is one guess, and the bound charges two more for every later answer to any user (C20). Here the claim does not cover time, memory or data keys. Under P192T nothing is claimed once the holder of the key has answered, in place of the service, the call that set a stolen record or a login with the password on a record that was planted, is another user's or lies under a retired key. A change of password does not protect a record stolen before it.

The operator of the service keeps to these rules.

- Authenticate tenants and use TLS in both directions; for P192T the claim assumes this channel. Keep one `Service` for each tenant, over all its keys, and choose it by the tenant that the channel authenticated; the claim covers one tenant and one suite. The service's host reads at most `max_message` bytes of a message.
- Persist both quotas, the main one and the reserve for renewals, to journals (`with_journal`), since counts held in memory do not survive a restart. The journals are locked to one process, so the service runs without a replica. It requires a clock that does not jump. A journal that is restored from a copy, cut short or started again can forgive charges without an error. The same holds for zeros written over the last 256 entries appended to it, which read as writes that a crash cut short. Other damage is refused.
- Give the table of quotas room to spare and watch for refused enrolments. Its default capacity is 2^22 handles, each held until its budget has refilled. New handles are refused while the table is full. Made-up names are enough to fill it. A full or nearly full table shows callers which names have an entry in it (tested).

### Key rotation

Rotate keys if there is cause, or when a key reaches the end of its lifetime (section 2). Wrap under a second key any data that must survive a lost account. The new key is added at the service before anywhere else. Each web server appends it to its list, and once every web server has done so, all of them switch to it as their first key together. Once no call that began before the switch is left, count the records still under the old key with `key_of`, which returns a stored record's key. The old key is then dropped by the web servers and, last of all, by the service. Store the list before calling `set_keys`: a restart discards whatever it has set.

Records are enrolled, changed and renewed by each web server under the first key and the costs that it has when the step that sets the password begins (C20), even when those costs are lower. A step that began before a switch still writes under the earlier key. If web servers differ, they renew the records back and forth between them, using up the quota. During any period with two live keys, the key used tells the service which names are real (tested). If the service drops a key earlier than the web servers, only the accounts of that key receive `UnknownKey`, and so they are enumerated.

### Importing Argon2id hashes

Open the web server with `with_imports(old costs)`. The costs given must not fall below `Stretch::MIN` (19456 KiB, 2 passes). Then `import` every Argon2id PHC string (each string takes one enrolment and one Argon2id call). Refuse `enrol` for any name still to be imported, since otherwise a third party could take it (tested). Destroy the old hashes once trial logins have been done and the service's keys and the decoy secret have been backed up. Finally, `reset` the accounts that are left, the same way on every web server.

Each string is of the form `$argon2id$v=19$m=,t=,p=$salt$hash`, in unpadded base64 and without pepper or data. Its lengths and lanes must respect the limits of SPEC.md 11.5, and memory and memory times passes must not go beyond the given costs. A refused string is reported as `Malformed`.

Give the first login the bytes that were hashed. If those bytes were not normalised, use `change(name, raw, normalised)`. The password itself is enrolled at the first login, under a new handle and a new data key, and so the key returned by `import` must not be used (`is_imported` shows, before the call, whether an account is imported). The new handle opens a second quota of guesses. The login may end in `Unreachable`, `Limited` or `Conflict` even when the password is correct, in which case it is tried again.

The claims say nothing about imports, and any surviving copy of an old hash permits an offline search until the password is changed. An imported record whose costs exceed the given ones, or any imported record while imports are off, is treated as retired; every imported record is lost if the decoy secret is lost. While imports are on, each login performs one additional Argon2id call at these costs before the quota of the service applies. Even so, timing reveals which accounts were imported at lower costs.

### Errors

In `Limited(s)` and `Halted(s)`, s is the number of seconds to wait.

| Error | Meaning | Action |
|---|---|---|
| `Denied` | wrong password, unknown name, retired key or altered record | deny |
| `Limited(s)` | the account's quota (a burst of 10 that refills at 10 an hour, within a burst of 30 that refills at 10 a day; 6 more for renewals, which the tenant's credential can spend on guesses), a full table, or more than four calls at once for one account | deny; log |
| `Halted(s)` | the failure count is at its limit (4 rejected responses, then one per 6 hours): all calls stop, across restarts; any party able to answer in place of the service can cause it | deny; raise an alert; recover as under *Web server* |
| `Unreachable` | no reply, a wrong length or any refusal of the service (credential, tenant, fault); no verdict, and the web server counts nothing | log the status in `send`, since the error does not carry it |
| `BadServer` | a rejected response, counted | raise an alert |
| `Conflict` | the record changed; from a login, the password was correct (concurrent logins cause it); from `enrol` or `import`, the name exists | after a login, log a pass and check again; after `change`, check again and treat it as a possible takeover; after `reset`, hold the account's other calls and repeat |
| `Storage` | a store failed, a record does not parse, or its key left the list during the call | a change may be in force, so try the new password |
| `Memory` | Argon2id could not allocate memory | lower `with_slots`, the number of Argon2id calls at a time |
| `UnknownKey` | the answer says that the service lacks the key; there is no verdict | treat it as `Unreachable`, raise an alert, and do not drop a key because of it |
| `Malformed` | bad argument, message or hash to import | correct the caller |
| `Oprf(e)` | a bad key of the service, no randomness or, from `Service::answer`, `Fault` (`faulted()` reports it) | see section 2 |

## 7. Browsers and node

The package in code/wasm/js provides two WebAssembly clients, for browsers and node 22.13: `OprfClient`, which keeps the count of rejected responses described in section 3, and `TokenClient`, the token client of section 5. Everything in it is client code. The exported function `start()` loads the WebAssembly module, known as an *engine*, within a worker. `TokenClient` accepts two engines and uses one of them for refills. To check its records it uses `crypto.subtle`, which needs a page served over https or from localhost and may keep copies that the client cannot erase.

### The relay

The OPRF hides the input. Hiding the client is the task of the transport, and a browser does not do it: a server can plant an identifier through the headers of one reply and read it back on the next request. Traffic to key hosts, issuers and OPRF servers is therefore routed through a relay that forwards only the bodies (OHTTP, RFC 9458), and the privacy claims hold only with such a relay. The package does not include one. Wrap a relay as the request-sending function (`send` or `issuerFetch`), or set `requestUrl` and `keyUrl`. The client's credential is sent to an attester (RFC 9576) or crosses the relay inside the body.

An ETag acts as such an identifier in every browser as soon as the cache is in use (RFC 9110, section 17.14); hence `TokenClient` sets `cache: "no-store"` by default. In a page it also defaults to `opaqueFetch`. Tests in Chrome 153 (code/wasm/js/test/headers.mjs, output in results/headers.txt) show the following.

- With plain `fetch`, the NEL, Use-As-Dictionary and Link headers of a single reply leave behind an identifier that survives restarts. Requests from different pages share one connection or, if the server closes its connections, resume one TLS session; neither link outlasts a restart of the browser.
- `opaqueFetch` refuses redirects, attaches no cookies to the requests it sends, and sends from a credentialless frame whose network state does not outlive the page. Inside a page, NEL and the cookie that a Link preload carries still fingerprint each request, and the requests share a connection or a resumed TLS session. The next page carried none of these fingerprints, opened a new connection and resumed no session.

In browsers that lack credentialless frames, `opaqueFetch` falls back to sending from a data: worker, which conceals the page's origin but has no separate network state. This case is untested; requests from different pages must be expected to be linked by connections and TLS sessions until the browser closes. The relay does not stop a site from using the same methods to fingerprint visits to it.

### Hosts

A web page is not private from its own server, the party that supplies its code. The code, the key list and the key's reference have to be delivered over a channel that neither that server nor the issuer nor the site controls. Behind a relay, an extension or a node program can achieve privacy. In a page, sound randomness has to come from the generator without a second source (section 4).

| Host | Privacy | Requirements |
|---|---|---|
| Page | none against the page's server. Storage is per origin. Refills reveal when the page is open, and the timer for refills (the method `start` of `TokenClient`) begins by waiting up to an hour (up to a day in the idle hours), so a short visit obtains no tokens | CSP `script-src 'self' 'wasm-unsafe-eval'`, in Chrome with a script hash for `opaqueFetch` (the error quotes it), and `worker-src 'self' data:`; servers allow any origin and expose WWW-Authenticate |
| Extension | possible behind a relay | an offscreen document (the WebAssembly module cannot run in service workers), `'wasm-unsafe-eval'`, the options `fetch` and `issuerFetch`, without credentials |
| node | possible behind a relay | the node `FileStore` (SQLite; one lock for all names, blocking writes; deleted values can stay on disk) |

Both clients take a `Store`. In one that the application provides, `update` is atomic among all users of the store and resolves only once the new value is durable. A browser's storage is weaker than a file because it is open to eviction, to clearing (Clear-Site-Data) and to partitioning (by framing), and each of these resets or multiplies the count of rejected responses. Forbid framing and ask for persistence; without persistence, the limit applies only up to the next eviction. Whatever script runs on the origin can read or insert tokens and reset the count, so give the client an origin that serves nothing else, and set `keySecret` (the MAC key for the stored key) only where such scripts cannot read it. After `forget()`, IndexedDB keeps tokens on disk for some time, and those tokens remain redeemable.

A page puts its Origin header on requests that do not go through a relay or `opaqueFetch`. The issuer and the origin must share no host, port or certificate; the examples share one purely for the sake of trials.

Checking a response occupies time, delaying other tabs in a way that can link them, and a stalling server can read a device fingerprint from the timers of a hidden page. Let the worker supply the deadlines, as in the examples; waiting for a lock still uses the page's timers. The module clears the memory it owns, yet copies on the JavaScript heap and the native stack persist. Do not send or log the engine's handles for its objects or anything the callback `onCall` reports (the time and memory taken by each call).

### Building and calling the package

```sh
TSC="npx -y -p typescript@7.0.2 tsc" code/wasm/build.sh   # needs the pinned nightly, node 22.13 and npm
(cd code/wasm/js && npm pack) && npm install code/wasm/js/sylvanite-0.1.0.tgz
X=node_modules/sylvanite/examples
node $X/tokens.mjs http://127.0.0.1:8080 keys/list store   # against token_server above
$E/oprf_server 127.0.0.1:8081 &                   # prints URL and reference
node $X/oprf.mjs URL REFERENCE input store
```

E means the same as in section 5. To load the package in a page without a bundler, serve dist/ and name it in an import map. The inputs to `evaluate`, inside `OprfClient.use`, are bytes or text of visible length, so hash them first. To switch to a new list, `close()` the `TokenClient` and open a new one. The `now` option, given in milliseconds, sets the clock for trials, and credentials go in `requestInit`. Names of cells, issuers and sites are written as host or host:port and must be identical byte for byte.

```js
import { OprfClient, TokenClient, body, currentKey, opaqueFetch, start } from "sylvanite";

// list is the file that is bundled with the application. The store must last: new IndexedDbStore(name), or new FileStore(dir) under node.
// The issuer is on another host than the site, and issuerFetch reaches it through a relay. Tokens come a day ahead; in a page, refills follow its load.
export async function dayAhead(base, list, site, store, options) {
  const tokens = new TokenClient({ engine: await start(), refillEngine: await start(), tokenType: "B192", issuer: new URL(base).host,
    issuerUrl: base, cells: [{ originInfo: site }], directory: { shipped: list }, store, ...options });
  tokens.start(console.error); // Refills until stop() or close().
  return tokens; // At each page load: tokens.visit(site).fetch(url)
}

// A deadline from the worker: the timers of a hidden page show the device's phase to a server that stalls.
const after = (engine, ms, stop = new AbortController()) => (engine.call("pause", ms).then(() => stop.abort(), () => {}), stop.signal);

// On demand: the issuer and the site can link request and visit by time.
export async function onDemand(base, list, url, store) {
  const fetch = globalThis.document ? opaqueFetch() : globalThis.fetch; // Hides the page's origin.
  const bytes = async r => (r.ok ? body(r, 1 << 20) : Promise.reject(new Error("status " + r.status)));
  const engine = await start(), plain = { credentials: "omit", referrerPolicy: "no-referrer", redirect: "error", cache: "no-store", signal: after(engine, 120e3) };
  const send = async (body, signal) => bytes(await fetch(base + "/token-request",
    { ...plain, method: "POST", body, signal, headers: { "Content-Type": "application/private-token-request" } }));
  try {
    const [reference, path] = await currentKey(engine, list, "V192"), first = await fetch(url, plain);
    const token = await OprfClient.use({ engine, store, server: base, scheme: "V192", keys: [reference] }, async client => {
      await client.validate(await bytes(await fetch(base + path, plain)));
      return client.token(list, new URL(base).host, url, first, send);
    });
    return await fetch(url, { ...plain, headers: { Authorization: token } });
  } finally {
    await engine.close();
  }
}
```
