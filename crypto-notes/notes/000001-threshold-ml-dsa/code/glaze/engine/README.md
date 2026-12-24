# glaze-engine

This crate builds Glaze's pool without a dealer: the T signers compute it among themselves on the engine of unaided Moulin ([moulin-mpc](../../moulin/mpc)). The pool is the preprocessing that Glaze's signers perform before signing. For each attempt (one nonce paired with one challenge), it holds:

- additive shares, mod $`P`$ and in score units, of the secret exponential $`E = K\ln 2 + e_J`$;
- additive shares of the link's masks $`\mu \in \mathbb{F}_P^4`$;
- MACs on these five values, under a key in $`\mathbb{F}_{P^3}`$ that no other attempt shares.

The last step in generating a pool is the engine's final check. After that, the signers of [glaze](../core) take the coins. When the toss is done, they open the links $`\ell = \mu + \lambda' E`$ and verify their MACs.

[The page](../../../ideas/test-hidden/glaze.md) and [the proof](../../../proofs/glaze.md) (Protocol, steps 1 to 4) set out the design, and section 7 of [specs/glaze.md](../../../specs/glaze.md) holds the specification.

## Security model and caller obligations

The crate assumes the model of the [engine's proof](../../../proofs/moulin-unaided-engine.md), applied to this layout by [Glaze's proof](../../../proofs/glaze.md#the-pool-on-the-engine): static corruption of the coordinator and of up to $`T - 1`$ signers, random oracles, and the engine's premises. The caller must:

- provide each signer with its key, which names the signer's set and contains an own key and a secret pair key for each other signer;
- give each session 64 fresh secret bytes; these are hashed with the own key and must never repeat under a given key. Tasks do repeat, so if there is doubt about the source, overwrite 8 fixed bytes of them with one counter that all the party's processes under this key share. Increment that counter on disk in one atomic update before each start, never set it back, keep it when the key is dropped, refuse the start if it cannot be read, and on a new disk take its value from storage that outlives the disk. A counter that is added to the bytes or joined by exclusive or will not do, since a chosen source cancels it, and neither will a clock ([share and forgery at 8 of 8](../../experiments/attacks-glaze/tests/sources_repeat.rs));
- never copy a session, and never restore one;
- keep the duties of [section 11 of the specification](../../../specs/glaze.md#11-what-the-caller-must-ensure), among them to choose each start, its request and the reference string of each call on public values only, and to end each session under a key when the key is dropped;
- approve the pool's `Request` and pass it to each signer, which compares the coordinator's task to it. Build it with `Request::new` from the group of the signer's own key (with its steering name, on a centred row), the set and the number of blocks;
- before a session, expand the reference string with `Request::expand`, and lend the result to each call;
- feed the coins of `Step::Done`, which is returned after the final check, to `Signer::take_coins`. The coins name their pool, signer, set, key and row, and unless glaze's feature `lab` is on they cannot be copied. `Signer::key` lends the key for a further pool.

## Running

    cargo run --release -p glaze-engine --example demo   # 8 of 8 on the lattice engine, a signature, and a false opening refused
    cargo test -p glaze-engine                           # layout, program, values and MACs, refusals, wiping, altered messages, signing
    cargo bench -p glaze-engine --bench rows -- quick    # bytes and rounds of a small pool; without quick, pools of one and of two full layouts a cell
    cargo bench -p glaze-engine --bench signing -- 7-of-10    # the rows of glaze on the engine's coins, about 10 minutes on 8 cores
    cargo run --release -p glaze-engine --example pool_sizes  # bytes and rounds of one pool at 8 of 8 by its size (runs/pool_sizes.txt)

## Code map

| Step | Code |
|-|-|
| Step 1: where E, mu, their MACs and the signs lie; the engine's caps on ciphertexts and on the pairs that it multiplies | `place::Placement` |
| The exponential: the chain of fair bits, and the table of 128 points in 19 products | `gates::Gates` (`start`, `chain_step`, `leaves`, `third`, `second`, `root`), `gates::table_coefficients`, `gates::top` |
| Step 1: MACs on E (opened less a mask that has a MAC) and on mu, with the two keys of a row linked by their difference | `gates::Gates::open_e`, `gates::Gates::keep` |
| The engine's rounds, the program's rounds and the final check | `pool::Pool` (a moulin-mpc `Session`) |
| Step 1: shares of zero on E, mu, the keys and the MACs under glaze/pads, keyed on the session's sid; the channel's keys | `pads::pad`, `pads::engine_keys` |
| Steps 2 to 4: the roots, the toss, the opened links and the check of their MACs | `glaze::session::Signer::pool_start` to `pool_ready`, `glaze::link` |

## Verification

The module Refine.GlazeEngine.Main holds Lean proofs of the theorems below. The claims on code are about the translation of the default build, with 64-bit words, and joins and honest are about the text alone.

| Theorem | What it states |
|-|-|
| computes | on any returned values, with chains up to 23 and far below P, the placement and the stages are the layout and the program of the model Glaze.Game.OnEngine. For a group in the ranges of glaze's refinement proof and a ready reference string, if the engine and the stages meet their laws, then on any key, request and incoming bytes each start and each call gives, with no panic, the bytes, coins, name or abort of a Lean text of section 7; a last call fails to end only where a draw of pads does |
| on_lattice | the lattice engine and the stages meet these laws, and `expand` makes the reference string ready |
| joins | in the text, a run that ends is a path of the party of the engine's model, and a request on one of the game's 12 plain rows is the game's. There, under a reading of the game's table that holds the pads, the coins are those that the game hands a signer. Aborted runs are not joined. No game is played on the bytes of a pool, so no bound reaches them |
| honest, whole | honest members stop at a test or end under one name. On true products, which are a premise, their coins sum to E as the signs give it, with true MACs, as glaze's honest run asks. On an honest network the translated calls return what the text returns, and on any replies a member's messages, aborts and end are those of the text |
| keyed (module Refine.GlazeEngine.Joined) | on keys that are ready and paired, as the dealer's refinement proof gives them, in a group in the ranges of glaze's refinement proof, all start if their request has a placement and the reference string was expanded for it, and the keys and coins meet the premises of glaze's honest run; the premise on MACs holds if the products were true |

The proofs do not extend to the compiler, the translators and their models (which treat the engine's hashes as arbitrary functions), the allocator, the supplied maps of moulin-mpc, timing or wiping. Nothing is claimed about what the hedge of fresh bytes provides. A pool on the lattice engine is not proved to end, and its products are not proved true. `mutants.tsv` records changes that each break a proof, and harmless ones that break none.

## Tests

Each refusal below is tested beside an unaltered run that passes.

- Layout and program: no two values share a place, and no cap is exceeded. moulin-mpc audits programs, and at some sizes up to 16,400 attempts it confirms the proof's Lemma U on `Gates`. Each opening is a square or is covered by a mask reserved for it that nothing reads earlier, and each E reads the signs assigned to it. The audit further catches the faults that the test plants (`tests/audit.rs`).
- Values: added together, the shares give E with its form and distribution, a chain of ones included; each MAC is the key times its value; and the shares of zero shift each share only under its pair keys (`tests/values.rs`).
- Session: a coin's masks and key occupy slots of their own, each session has fresh pads, the coins wait until the last echo, and the reference string identifies the public key (`tests/session.rs`).
- Refusals: the final check of the lattice engine catches a false opening, and glaze's check catches a false MAC or a false share of E. The code also refuses a zero square; a task, set or key that belongs to another pool; a set that does not increase or does not fit its row; a pool beyond the caps; a chain above 22 (23 on a centred row); an absent reference string; and a truncated message.
- On the insecure engine, a tampered message never causes a panic, a false E or a false signature. The default campaign covers all messages in a session with two signers, but only a few messages of a full run of eight.
- Signing succeeds with 8 of 8 on coins from the lattice engine and with 5 of 7 on two pools of a set with gaps, and the stock verifiers check the signatures. (`tests/gaps.rs` compares the pads and the channel's keys with the specification too.)
- The changes listed in `tests/mutants.tsv` all concern wiping, and each of them makes some test fail.

## Limitations

- Two equal requests share one task. If a signer repeats its 64 bytes on such a request, it repeats its nonce. Corrupt signers can repeat theirs, and the session then repeats its id and coins. If Pool1 and Commit also repeat their bytes, two releases on them reveal the signer's share ([repeated sources](../../experiments/attacks-glaze/tests/sources_repeat.rs), [on the engine](../../experiments/attacks-glaze/tests/sources_engine.rs)). The crate does not reject this, and that is why the fresh bytes above must never repeat.
- Keys come from a dealer, and the coins are the only thing generated here. The protocol lacks identifiable abort: a corrupt signer can spoil a pool and not be identified. An honest session also sometimes ends early by chance (at 17 signers, at most 0.34% of the time, according to [the engine's specification](../../../specs/moulin-unaided-engine.md)).
- Turning on the feature `insecure-engine` brings in an engine that shows all values to the coordinator. Its only purpose is testing, and nothing in the build stops a caller from turning it on, so a build for real keys must leave it off.
- Wiping is best effort. A session that finishes or aborts wipes its pair keys, the channel's keys, its secret and its coins. After its start has returned it holds no copy of the own key, and the start and each round wipe their stack frames (`tests/wipe.rs`, `tests/stack.rs`). The wiping misses two things. First, on a plain row the value of `Step::Done` holds stale bytes from the caller's stack, in padding and in the space set aside for the missing steering name. In builds below optimization level 2 or for size, the start's frames can be the source of these bytes. Second, no drop wipes the caller's own copies, so a caller that needs them wiped must wipe them itself.
- Timing: on x86-64 and x86-64-v3, `bash ct.sh glaze-engine` finds no branch, index or division on a secret. This holds both for a session of two signers on the lattice engine and for glaze's check of the MACs (`examples/ct.rs`).
- The table has 19 products, not 18. Four base signs with all six products would bring a row of the engine's $`B^2`$ to 25, over its cap of 24, and so the base has three signs.
- If all chain bits are one, E is far $`+ e_J`$, and far lies half of $`P`$ away from the middle of the window. E is then at a distance of at least $`P/2 - \ln 2`$ from the middle.
- Pools live in memory, and a full layout of 16,380 attempts at 8 of 8 spans 60 ciphertexts.

## See also

[Rows of glaze](../../../benchmarks/designs/glaze.md), [rows of glaze-engine](../../../benchmarks/designs/glaze-engine.md), [translation](../../../lean/ties/Rust/GlazeEngine), [refinement proofs](../../../lean/ties/Refine/GlazeEngine).
