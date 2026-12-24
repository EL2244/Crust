# Soundness

This page states what is proved about Sylvanite, the oblivious PRF of [this note](README.md), what the proofs rest on and how to check them. [The paper](sylvanite.pdf) explains the ideas and the proofs and numbers its theorems as this page does. Should this text and the Lean differ, the Lean statement is the proved one.

**What is proved.** Aeneas translates the library's Rust source into Lean functions; each of the 22 claims, C1 to C22, is a Lean theorem about those functions. Together they state that

- the code computes the specification;
- the calls listed in the claim run in constant time at source level, except for the values they *declassify* (make public on purpose);
- by default a server either answers correctly or halts after one persistent fault in its loaded key;
- the code obeys concrete bounds in security games.

Lean's kernel checks the proofs from the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and five other checkers replay them. Neither `sorry` nor `native_decide` occurs in any proof under a claim, so none of these proofs trusts compiled code. A few loops in the definitions have a bound on their iterations, and item T1 of section 4 explains why no such bound can make a claim trivial.

**What is assumed.** The bounds idealise either SHAKE256, as a random oracle with classical (ROM) or quantum (QROM) access, or Keccak-f, as a random permutation; none of them is a statement about SHAKE256 as such. The exception, the bound on double spending of tokens, involves no ideal hash function and relies on collisions of SHA-256. One of the bounds on password hardening also models Argon2id as a random function. Privacy and verifiability of the OPRF against a malicious server need no hardness assumption, while the bounds against a malicious client include advantages against Module-LWE and the power-residue PRF. Section 3 numbers the assumptions A1 to A12.

**What is trusted.** The main trusted components are the translation from Rust to Lean, the compilers, and a layer of untranslated code that draws coins and keeps stores, locks and clocks. They are tested. Section 4 divides the trusted base into items T1 to T7.

**Where the claims stop.** A server that guesses the check slots attains the count of rejected responses at which the bound on verifiability becomes vacuous, which is why a deployment must count rejected responses over all clients. With the estimated costs of attacks inserted, the QROM bounds on pseudorandomness and passwords become vacuous within the lifetime of a key, which is a limit of the proofs ([section 1](#where-the-bounds-end)). The claims on clients, tokens and passwords hold in a model of the host, and those on their privacy concede a listed leakage ([section 5](#clients-and-applications)).

**What has to be read.** Judging whether the theorems express the intended properties means reading the claims, the 26,870 lines of definitions under them, the translated code, and the models and commands of T1 to T3 and T6. The smallest claim has a few hundred lines of definitions. Section 6 gives the evidence that the definitions have content. Section 7 offers a reading order and the commands that rerun the checks.

These terms give the status of a statement.

- *Proved:* a named theorem that Lean's kernel accepts from the three axioms.
- *Checked:* a trusted tool accepts a file for all inputs, without a named theorem.
- *Tested:* a test in this repository exercises it on some inputs.
- *Argued:* only on paper.
- *Estimated:* a cost, not a bound.
- *Assumed:* a hypothesis about mathematics or the world.
- *Trusted:* a tool, model or piece of code that would void a claim if it were faulty.

The claims are stated without their proofs in lean/Challenge/. Other Lean paths are given relative to lean/Sylvanite, and the Rust crates sit under code/.

| Lean | Contents | | Rust, under code/ | Contents |
|---|---|---|---|---|
| Spec/ | the protocol and the games | | core | the OPRF; api.rs is its interface, sum.rs the checksum against faults |
| Gen/ | the translated Rust | | bridge | holder.rs, the client that counts rejected responses |
| TCB/ | trusted models | | tokens | Privacy Pass; desk.rs is the token client |
| Solution | the claims with proofs | | pw | password hardening; porter.rs is the web server |
| Witness/ | instances of premises, attacks on weakened schemes, controls (section 6) | | reduce | reductions as programs |
| lean/Meta | commands that generate definitions, and tactics | | sylvanite, wasm, ct | untranslated layer, browser module, low-level primitives |

## 1. Claims

The first four claims are about the code as a program. The code uses SHAKE256 as its hash function (C1), computes the specification (C2), and runs its listed calls in constant time at the level of the source (C3). The library's server decrypts each request twice (*double decryption*). After a persistent bit flip in its loaded key, or an error in either of the two computations of a response, it answers as a fault-free server would until it halts (C4). The faults are injected into the translated code; the code that halts the server, the *latch*, is a model. The table sorts the other eighteen claims by property and model.

| Property | ROM | QROM |
|---|---|---|
| **Against servers, with no hardness assumption** | | |
| Requests hide inputs of equal length; a validated key has a key witness (short secrets under which it encrypts a PRF key) and is bound to its reference | C8 | C12 |
| In the verifiable suites, accepted outputs follow the function of the validated key, and revealed outputs cannot be linked to their sessions among the accepted sessions that share key, tag and input length | C9 | C12 |
| **Against clients** | | |
| No output beyond those served | C6, C7 | C10 |
| Other outputs are pseudorandom; one password guess per output or test | C7 | C11 |
| **Refinements** | | |
| Honest runs succeed | C5 | C5 |
| The bounds hold, at larger constants and counts, when calls reveal their *traces* (branches, indices, allocations) | C13 | C13 |
| Only Keccak-f is ideal | C14, random permutation | |
| Reductions with a bound on their steps | C15 | C15, operations only |
| An ideal functionality | C22 | |
| **Clients and applications** | | |
| A rule for client programs; the library's client | C16, C17 | C16, C17 |
| Tokens; the token client | C18, C19 | C18, C19 |
| Hardening against stolen records | C20 | |
| Hardening against the service | C21 | C21 |

### Terms of the bounds

Most bounds are built from the terms below, at a count T of hash calls. T is at least `Count.work`, which includes the calls made by honest parties.

- **ε_cl(Q)** (`Final.Numbers.client`), a statistical term, is the loss incurred when Q client sessions are replaced by simulated sessions, whose requests and verdicts depend on the inputs only through their lengths. Their outputs do depend on the inputs, and may carry a deviation, the factor by which the server multiplied its answer. The term is the sum of one term ε_ses per session and of terms in T.
- **R p_max** is the term for verifiability. A server that wants to alter an answer must guess which of the check slots, the extra plaintexts of a request, repeat the input. Each guess succeeds with the error probability p_max, a wrong one produces a rejected response, and after R rejected responses all clients stop.
- **ε_srv** (`Numbers.server`) is the bound for attacks on servers. It is the number of keys times the bound for one key, in which a loss Λ (3 to 15, by suite; one more in the ROM with traces) multiplies the advantage against the PRF, an advantage against Module-LWE for each column of the public matrices and a term linear in T.

Bounds on passwords also contain the trivial probability p_G of a correct guess. For q_G guesses, p_G bounds the mass of any q_G + 1 passwords, or of any q_G for forgery and data keys in C20.

### Terms of the claims

[USE.md](writeup/USE.md) explains these terms alongside the interface.

- *Suites.* The four parameter sets: P192T has tags but no check slots, V192 has check slots, V192T has both, and B192 has check slots plus several inputs in a request. Those last three make up the *verifiable* suites. A tag and inputs are *admissible* when the specification allows their number and lengths.
- *Keys.* The *reference* of a key identifies its suite and includes a hash of the public key. A *short* key is a public key kept without its proof. A *master* is a secret used to derive seeds for keys. A prover may start over, and each try is an *attempt*.
- *Views.* The *dummy view* is what the server sees of an attempt with a dummy in every slot. *Typed* random oracles give each use of the hash function an oracle of its own. The table of bounds in C2 is [params/bounds.md](params/bounds.md).
- *Clients in the games.* The *target clients* are those whose privacy is at stake when the adversary drives other honest clients as well. In *exact simulation* the simulated clients ignore how the server altered an answer that they accept, so their outputs are values of the function of the key. In an *exchange* the game secretly swaps two clients, and the adversary must detect the swap.
- *Games.* POPRF, POPRIV1 and POPRIV2 are adapted from Tyagi et al.: pseudorandomness, and privacy with revealed outputs, under honest servers whose keys the adversary may learn and under malicious servers. VER and UNIQ are won by an accepted wrong output and by two distinct accepted outputs for one input. A game against clients is *with all calls* when, beside requests, tests and corruptions, the adversary may evaluate directly and watch or relay honest sessions.
- *Batches.* In the *game of batches* the adversary describes several worlds that agree, session by session, on the reference, tag and input lengths and has to tell which of them the clients run.
- *The library's client.* An application opens it as an *object*. The objects tied to one server draw on a common count of rejected responses, with a *limit* per period, and any one object may consume a *burst* of that limit. The sessions of an object are its *jobs*.
- *Tokens.* The *token client* fetches tokens before they are needed, in *refills*, a batch per *cell*, a set of sites sharing tokens and identified by a value of the origin_info field. The *publisher* is a party, distinct from the issuer, that gives every client the same dated list of keys. Each token client keeps its records in a *store*. A *post* carries one or more requests to the issuer, a *visit* presents a token to a site, and *extensions* are the public metadata that serves as the tag in V192T. `OnDemand` is a simpler client that requests a token when challenged.
- *Hardening.* A web server is the OPRF client of a *service*. The record kept for an account stores a *handle*, a random value in the tag under which the service counts requests toward a *quota*, and a sealed *data key*. If a name has no record, the handle comes from the web server's *decoy secret*. A *tenant* is a customer of the service; each request's tag names its tenant. When a login changes the password or renews an outdated record, it leaves behind a *second step* that writes the new record. The *failure count* is the web server's durable limit on rejected responses, a token bucket from which each takes one unit.

### Statements

Each row holds the sentence that stands before the theorem in lean/Challenge/. The file heads there state the conditions and limits of the claims and, where the names differ, relate the Lean variables to the notation used here. Games keep the paper's names; JKX18 is the OPAQUE paper by Jarecki, Krawczyk and Xu. *About* says whether a claim speaks of the specification (model) or of the translated Rust (source), and *Lines to read* counts the lines of definitions under it and of translated code. Besides the entries in the column *Depends on*, every claim depends on T1, claims about source on T2 and T3, and claims about the code as built on T4 and T5.

#### The code

| # | Claim | About; model | Kind | Depends on | Theorem | Lines to read |
|---|---|---|---|---|---|---|
| C1 | The hash layer of the code, sponge.rs over keccak.rs, computes the first 136 bytes of SHAKE256 as FIPS 202 defines it on bit strings. | source; standard | proved: correct | T1-T3 | [`Sylvanite.Claim.fips`](lean/Challenge/Hash.lean#L8) | 249 + 819 in Gen/ |
| C2 | For every suite and every hash function, the entry points of the core, the functions of api.rs and the listed calls of the other crates return without a panic, on objects from their constructors, and compute the programs of the specification. The OPRF's games with real parties have the same outcome probabilities with api.rs as with the specification, and with traces api.rs refines the specification call by call. The constants of the Rust suite and their digest are those of the theorems. The suite's column in the table of bounds is correct as arithmetic. Its entry for one attempt bounds the distance of the view of an attempt from a dummy view plus the chance that the client's norm test fails. Its entry for one session bounds the cost of a session, beside terms in the number of hash calls, when clients are simulated over typed random oracles. | model, source; any hash (ROM for the last part) | proved: correct, safe | T1-T3, T6; A1 for its last part; for passwords A11 | [`Sylvanite.Claim.correct`](lean/Challenge/Code.lean#L79) | 8,905 + 25,233 in Gen/ |
| C3 | For each listed call, the trace (branches, indices, allocations) of a run that returns is computed from the public view of its arguments and the values that it declassifies. On keys and states that the code made or accepted, api.rs declassifies only the values given to the adversary in the games with traces (again where a call is repeated), verdicts of comparisons, the public key and what the verifiers of keys and requests declassify. On damaged keys the loaders declassify only verdicts and the parts of the public key that follow from the stored bytes, and a server with double decryption whose two copies of the decryption key differ declassifies that verdict and no response. For the other calls the list states what is declassified. | source; standard | proved: constant time | T1-T3, T6; for passwords A11 | [`Sylvanite.Claim.ct`](lean/Challenge/Code.lean#L136) | 6,904 + 35,438 in Gen/ |
| C4 | Let a loaded server use double decryption. After a lasting change of one stored copy of the decryption key, a reply of BlindEvaluate follows from the time of the change, public values and the faultless reply; if one of the two computations of the response to an accepted request is wrong, the reply is the faultless one or Fault. The checksum covers all that answers read of the loaded key and its tables, and it changes with any one stored number among these. Behind a latch that compares the checksum and halts the server at the first Fault, a client under such lasting changes and wrong computations sees the replies of the faultless server, halted at some point. An event then has at most the sum of its probabilities in the runs halted at each point. | source, in a model of the latch; any hash | proved | T1-T3, T5, T6 | [`Sylvanite.Claim.fault`](lean/Challenge/Code.lean#L153) | 3,969 + 18,196 in Gen/ |

#### The OPRF (Part I)

| # | Claim | About; model | Kind | Depends on | Theorem | Lines to read |
|---|---|---|---|---|---|---|
| C5 | For every hash function, if KeyGen and Blind return and direct evaluation is defined on the inputs, then the key validates and an honest session gives the outputs of direct evaluation. In the ROM and the QROM, on admissible tags and inputs that an adversary chooses, three events have small probability: an honest run fails or gives other outputs; Blind fails under a key that the code accepts; a call for a key, a value or a session fails in the server games, with or without traces. Twice the last bound is added to that of POPRIV1 when each output is returned on its own, and in the ideal world of POPRF the last bound grows by the bound on the distance between the two worlds. | model, source; any hash, ROM, QROM | proved: correct | A1, A4, A5; in the ideal world of POPRF also A2, A3, A7, A8; T6 | [`Sylvanite.Claim.live`](lean/Challenge/Live.lean#L32) | 9,627 + 21,054 in Gen/ |
| C6 | An adversary that sends requests, tests outputs and corrupts keys, with no direct evaluations and no honest sessions, produces one valid output more than it was served under an uncorrupted key and one tag with probability at most ε_srv. The reduction queries the PRF at a number of points linear in the requests and tests. | source; ROM | proved: secure | A1-A5, A7 | [`Sylvanite.Claim.omu`](lean/Challenge/Rom.lean#L47) | 5,455 + 20,929 in Gen/ |
| C7 | Let the adversary also evaluate directly and watch or relay Q honest sessions. The probability of a one-more forgery and the distance from a simulator with a random function (POPRF) are each at most ε_srv + ε_cl(Q). Among passwords of one length, a password is guessed with probability at most p_G + ε_srv + ε_cl(Q) + ε_cl(Q'), where Q includes the victim's sessions with honest servers and Q' counts those that the adversary answers itself. | source; ROM | proved: secure | A1-A5, A7 | [`Sylvanite.Claim.prf`](lean/Challenge/Rom.lean#L58) | 5,694 + 20,929 in Gen/ |
| C8 | With no hardness assumption, clients that run Q sessions against any server are within ε_cl(Q) of simulated clients. A server that sees requests and verdicts distinguishes inputs of equal length with advantage at most 2 ε_cl(Q), and the same bound holds for POPRIV1 with Q honest sessions. Except with probability ε_cl(0), a validated key has a key witness and is bound to its reference. In the specification, for every hash function, the function of a generated key is that of Evaluate, Verify compares with it, and the loads of a public key under one reference, full or short, give one client key. With traces, Q may count the sessions of target clients only (POPRIV1 apart), as in `ver`. | model, source; ROM | proved: secure | A1, A4, A5; for target clients T6 | [`Sylvanite.Claim.priv`](lean/Challenge/Rom.lean#L82) | 6,205 + 21,054 in Gen/ |
| C9 | In the verifiable suites, let all clients stop after R rejected responses. A wrong output, two outputs for one input and the distance from exact simulation are each bounded by R p_max + ε_cl(Q), and the advantages in POPRIV2 and in the game of batches, which reveal outputs once the sessions in question have accepted, by R p_max + 2 ε_cl(Q). If the game draws the inputs from one distribution on strings of one length, one of n_t accepted outputs under one reference and tag is linked to its place among them with probability at most 1/n_t + R p_max + ε_cl(Q), and at most (1 + c R p_max)/n_t + ε_cl(Q) for c = 257/256 times the number of outputs of a request. With traces, at the constants of `traced`, R and Q may count the rejected responses and sessions of target clients only, with the calls of other clients counted as hash calls. | source; ROM | proved: secure | A1, A4, A5; for target clients T6 | [`Sylvanite.Claim.ver`](lean/Challenge/Rom.lean#L110) | 6,187 + 21,054 in Gen/ |
| C10 | The probability of a one-more forgery is bounded by the advantages of explicit reductions against Module-LWE and the PRF, multiplied by Λ and the number of keys and linear up to cross terms, and by statistical terms, of which the one that limits the number of queries is quadratic in it. One bound holds without direct evaluations and honest sessions, and a weaker one with all calls. The reductions query the PRF classically, and their queries and operations are counted. | source; QROM | proved: secure | A1-A5, A8 | [`Sylvanite.Claim.qomu`](lean/Challenge/Qrom.lean#L40) | 6,665 + 20,929 in Gen/ |
| C11 | Let a be the sum of statistical terms and the square roots of the advantages of two explicit reductions against Module-LWE and the PRF, multiplied by counts of queries and requests and by the square roots of Λ and of the number of keys. Up to further statistical terms, the servers are within 2a of a simulator with a random function (POPRF), and among passwords of one length a password is guessed with probability at most (√p_G + a)². If all stolen outputs are under one key fixed in advance, a second bound on guessing rests on one reduction and multiplies p_G by a factor. | source; QROM | proved: secure | A1-A5, A8 | [`Sylvanite.Claim.qprf`](lean/Challenge/Qrom.lean#L64) | 7,745 + 20,929 in Gen/ |
| C12 | With no hardness assumption, the laws and bounds of `priv` and, in the verifiable suites, those of `ver` hold with the quantum forms of ε_cl and with about the same p_max. Outside POPRIV1 the term that limits the number of hash queries is quadratic in it. The laws are those of the specification. The forms for target clients hold with traces, at the counts and constants that `traced` has in the QROM. | model, source; QROM | proved: secure | A1, A4, A5; for target clients T6 | [`Sylvanite.Claim.qpriv`](lean/Challenge/Qrom.lean#L92) | 6,349 + 21,054 in Gen/ |
| C13 | For every hash function, api.rs with its traces refines the specification with its leakage completed, by a program that may hash, from public and declassified values. At larger counts of hash calls, the bounds of `omu`, `prf`, `priv` and `ver` hold with traces at Λ + 1 and 2 ε_ses, and those of `qomu`, `qprf` and `qpriv` at 2^5 ε_ses. | source; ROM, QROM | proved: secure | as the claims that it extends; T6 | [`Sylvanite.Claim.traced`](lean/Challenge/Traces.lean#L28) | 10,349 + 21,054 in Gen/ |
| C14 | The sponge with one block of output gives the first 136 bytes of SHAKE256 over Keccak-f, and over a random permutation it is indifferentiable from a random oracle at a loss of N^2 / 2^512, where N counts calls of the permutation and hashed blocks. For api.rs with sponge.rs over a random permutation, the classical bounds of `live`, `omu`, `prf`, `priv`, `ver` and `traced` hold with this term added, twice between two real worlds, where N also counts 2^57 for each call of an honest party. At Keccak-f these games are those of the code with SHAKE256. | source; Keccak-f | proved: secure | A2-A7; T6 | [`Sylvanite.Claim.perm`](lean/Challenge/Keccak.lean#L33) | 8,129 + 21,856 in Gen/ |
| C15 | In the ROM and over a random permutation, bounds of the form of `omu` and `prf` hold with reductions built from Rust programs (code/reduce) under a driver written in Lean, each of which returns within the steps of the adversary plus an overhead. In the QROM, the counts in `qomu` and `qprf` bound the PRF queries, tables and operations of the programs whose advantages appear in the bounds, and what computing the traces of `traced` adds to them is bounded. | source; ROM, Keccak-f, QROM | proved | A1-A8; T6, T7 | [`Sylvanite.Claim.time`](lean/Challenge/Time.lean#L31) | 9,313 + 27,417 in Gen/ |
| C22 | api.rs realises our OPRF functionality within ε_srv + 2 ε_cl(Q) + Q/2^126 for Q sessions, where T counts each hash call 2^9 (j + 1) times. The plain form holds if all but j responses are authenticated (B192: j = 0) and, with one input per request, for any responses, where j counts all calls of Finalize. In the verifiable suites, if clients stop after R rejected responses, the verifiable form holds for any responses, with j = 0 in T and R p_max added. For one key, one admissible tag and input length and one input per request, the code also realises the functionality of JKX18 (Fig. 3) at the bound for any responses plus a bound on failures of the honest server. The public key is the first message of each session, and that functionality is taken with one amendment from their Appendix A: the adversary may send SndrComplete after a compromise. Where the leakage of offline evaluations is shown, the adversary is also told of these evaluations. | source; ROM | proved: secure | A1-A5, A7 | [`Sylvanite.Claim.uc`](lean/Challenge/Simulation.lean#L40) | 6,690 + 20,929 in Gen/ |

#### Clients and applications (Part II)

| # | Claim | About; model | Kind | Depends on | Theorem | Lines to read |
|---|---|---|---|---|---|---|
| C16 | Any program that calls the clients of api.rs, with their traces, is within ε_cl(Q) + ε_cl(0) of its run over simulated clients (`Ind.core`), for Q sessions. If a classical client machine over simulated clients is within ε_tie, under every hash function, of a simulator that sees only its leakage, then over api.rs it is within ε_tie + ε_cl(Q) + ε_cl(0) of that simulator, and clients with equal leakage can be exchanged at twice that loss. If the machine reveals outputs, the suite must be verifiable, the clients must stop after R rejected responses in total, and R p_max is added to the distance, so 2 R p_max to the loss of an exchange. | source; ROM, QROM, Keccak-f | proved: secure | A1, A4-A6; T6 | [`Sylvanite.Claim.ind`](lean/Challenge/Clients.lean#L83) | 6,634 + 21,856 in Gen/ |
| C17 | The library's client (code/bridge/src/holder.rs on api.rs) is within ε_cl(Q) + ε_cl(0) of the ideal client of Spec/Ind/Shipped.lean, whose simulator is not given the inputs or the client's name. One new object with inputs of equal lengths can be exchanged once between two clients at twice that loss, if their clocks are coupled, neither client stops, faults of the store follow the object, and both counts of rejected responses, without what that object adds, are below limit − burst and no Finalize on another object can bring them to it. If outputs are revealed, the suite must be verifiable and R p_max is added to the distance, so 2 R p_max to the loss of an exchange, for R the sum of all limits over all periods; the outputs of exchanged jobs are revealed only for both clients together, under one key and tag. | source, in a model of the untranslated code; ROM, QROM | proved: secure | A1, A4, A5, A12; T5 | [`Sylvanite.Claim.client`](lean/Challenge/Clients.lean#L98) | 5,024 + 21,693 in Gen/ |
| C18 | The probability that a server panics, or that more tokens are accepted under an uncorrupted key than were issued or given away, is at most the OPRF's bound on forgery with all calls. A token accepted twice gives a collision of SHA-256, unless the end of its key was moved later. Requests and tokens are within R p_max + 3 ε_cl(Q) + n ε_mac of ideal ones, where Q counts the clients' steps, n the MAC keys, and ε_mac bounds forgery of the MAC on a stored key; the order of two tokens of one type, challenge, key and extensions is hidden at twice that, and the origin_info of refills at 2 (ε_cl(Q) + n ε_mac). An honest refill and its visits fail only with small probability. An origin whose settings pass their test passes a token on to verification, with the token's own extensions, exactly if it has the origin's type and listed extensions, names a valid key of that type and answers the challenge of this period or the last; the token reaches the store of spent tokens exactly if the OPRF then confirms it. A client accepts a list exactly if it is at most a window old, parses and passes directory::shipped; an accepted list keeps the rules, and the client selects the newest key of its type that has started, if that key is valid. A publisher's check requires notice for new keys of known types and lets no key go before its end. Recent copies of one publisher's list select the same key, if any, unless a key starts between the readings; within bounds on the lead and lag of clocks and the age of copies, its lists are common to all readers (`Keys.Common`) if its first version lists the type. Under any events a client blinds and posts only in a refill, under the current key that it validated or loaded and after raising its count of failures; a refill posts at most once, and only the requests that it blinded; the client contacts only the configured addresses, and presents only a token from its wallet for a challenge that allows the site. | source, in a model of the host; ROM, QROM, standard | proved: correct, secure | A1-A5, A7-A10, A12; T5 | [`Sylvanite.Claim.tok`](lean/Challenge/Tokens.lean#L149) | 8,766 + 30,253 in Gen/ |
| C19 | If all clients read consistent lists of keys (`Tok.Desk.Consistent`), the token client desk.rs is, in visits, refills and forgetting, within ε_desk of the ideal client of Spec/Tokens/DeskIdeal.lean, which keeps a finite state beside its open objects and whose simulator is not told the client's name. Here ε_desk is R p_max + 4 ε_cl(Q) + ε_cl(0) + (stores + 1) ε_mac. Away from the times at which clocks can disagree, clients with equal settings and equal state for visits, or for refills and later periods, can be exchanged at a loss of 2 ε_desk; if all list files keep the rules (`Feed.Lawful`), this holds also when each client carries its own file in date. One bundled list and the versions of one honest publisher meet both hypotheses, and the calls that open, start and resume an operation of desk.rs do not panic. | source, over a model of store, clock and network; ROM, QROM | proved: secure, safe | A1, A4, A5, A10, A12; T5 | [`Sylvanite.Claim.desk`](lean/Challenge/Tokens.lean#L174) | 6,426 + 29,246 in Gen/ |
| C20 | On porter.rs with the service of harden.rs, a classical attacker with stolen records and q_G guesses names the one hidden password, without first forging a record, with probability at most p_G + ε_uc plus statistical terms, where ε_uc is the bound of `uc` (ε_srv + 2 ε_cl and a small term). Like bounds hold for forging a record and, with ε_uc for each world, for telling a data key from random, with p_G the mass of any q_G passwords. They also hold offline: once the key of a stolen record is corrupted, each answer to any user counts as two guesses, and each hash query as one or, for naming and forging with Argon2id a random function, each call of Argon2id at the costs in use. A wrong verdict on the service's answers has probability at most ε_uc plus a statistical term. On an open channel, and for verdicts on any answer (V192T), ε_uc grows by 4 p_max for each login, enrolment or second step of any user; honest failure counts that allow R rejected responses cap this at R p_max, for verdicts and where hash queries are the offline guesses. For every hash function the code plays the games of the specification without a crash (those with Argon2id random apart), the web server keeps its rules on records, and the quota bounds the requests that the service answers under the tags of stolen records. With the library's hash layer and shapes of keys, one honest run (enrolment, logins, a renewal, a change) fails with probability at most 2^-66. | source, in a model of the host; ROM | proved: correct, secure | A1-A5, A7, A11, A12; T5 | [`Sylvanite.Claim.harden`](lean/Challenge/Hardening.lean#L187) | 9,316 + 24,716 in Gen/ |
| C21 | No hardness assumption is used. What the service, the network and the web server's callers see of porter.rs is statistically close to an explicit simulation from the inputs and a listed leakage of each account (`Account.leakage`), and accounts with equal leakage can be exchanged from some step on at twice that distance. Until one passes, logins and changes under a name not tried before do not reveal whether it has a record, to those who saw no message under its handle, once the service's earlier charges to that handle have refilled, and unless the record's key is live but no longer current; the handles that the web server draws are uniform. Up to statistical terms, a malicious service without records or calls to the web server learns from the steps of harden.rs and limit.rs handles, verdicts, stale records and repeats of an unknown name, but no password, name or data key passed to these steps (the data keys compared have equal lengths), and it cannot make one record serve two tenants, names, passwords or data keys. In V192T it gets the right password judged wrong with probability at most R p_max (QROM: times 513/512) plus statistical terms, for R rejected responses allowed. | source, in a model of the host; ROM, QROM | proved: secure | A1, A4, A5, A11, A12; T5 | [`Sylvanite.Claim.hidden`](lean/Challenge/Hardening.lean#L253) | 6,853 + 23,369 in Gen/ |

### Where the bounds end

A bound *becomes vacuous* at the count of calls where it reaches 1 or, for passwords, twice the trivial probability p_G = 2^-20. A script (writeup/facts.py) computes these counts from the formulas of the bounds as Lean exports them; they are not theorems unless one is named. The conventions follow.

- Every entry is log2 of the count, for the weakest suite, one key and no calls of a kind that the row does not name. A client's session includes its load of the key and its finish.
- A *relayed session* is an honest session whose messages pass through the adversary, who learns its verdict but not its outputs. It counts toward both sessions and requests.
- p_G stays fixed as the counts grow, so the counted calls either are not guesses or try passwords whose mass, with the final guess, stays within p_G. For uniform 20-bit passwords, the rows for the OPRF allow no guess but the final one.
- *With estimated costs*, an advantage against Module-LWE or the PRF is taken to be at most the work of the reduction divided by the estimated cost of the attack. This rule is a heuristic for search problems, whereas A2 and A3 are decision problems; the QROM entries for pseudorandomness and passwords depend on it most. In the ROM the work is that of the bounds of C15, whose count T is larger. The adversary is charged no computation beyond its calls. Its own work is priced [below](#own-work-of-the-adversary).
- In the QROM the work depends on how a reduction stores the oracle's database. The programs of C15 keep sorted lists. Since the entries charge every operation a *scan* of its list, the work grows as the square of the number of hash queries when these are many. The lists are charged at the room needed by the adversary's own hash queries; the programs in the bounds keep lists at least as long and give the same advantages (`Thin.Plain.told`, `Thin.Frugal.told`, `Thin.FrugalM.told`). Figures for *trees*, in parentheses, charge one unit per operation except a measurement, which still scans. This is the cost when the lists are kept as radix trees in quantum memory with random access, up to factors in the length of an input and the logarithm of the number of entries (argued in the paper's appendix *Proofs in the QROM*; part of A8).

| Bound | Counted in | ROM | QROM |
|---|---|---|---|
| Privacy of requests | hash queries | 199.0 | 97.9 |
| | sessions | 91.0 | 74.9 |
| Verifiability | rejected responses, all clients | 39.0 | 38.9 |
| Forgery, with estimated costs | hash queries | 198.0 | 91.7 (97.8) |
| Pseudorandomness, with estimated costs | hash queries | 191.6 | 43.6 (59.4) |
| | relayed sessions | | 32.8 (43.4) |
| Passwords, with estimated costs | hash queries | 171.3 | 37.9 (52.6) |
| | relayed sessions | | 27.6 (36.6) |

The first three rows and the QROM column include traces. A key is retired after 2^55 to 2^63 requests. The rows against clients are to be compared with that range. For the sessions and rejected responses in the rows against servers the range is only a guide, because those are counted over all clients and keys, and a malicious server need not retire a key.

- The count in rejected responses falls below the range, and a server that guesses the check slots reaches that count. This is the quantity that a deployment must count.
- The QROM entries for pseudorandomness and passwords are limits of the proofs. The paper's section *Range of the Concrete Bounds* discusses them and compares all counts with NIST category 3.
- The forms for target clients count the calls of other clients as hash queries. The first of them become vacuous after 2^161.0 sessions that these clients start, and in the QROM after 2^59.9, which lies inside the lifetime of a key of P192T.

#### All bounds

The left half of the next table sets the terms for A2 and A3 to zero. Its right half inserts the estimated costs, in the ROM into the bounds of C15 where that claim applies; even without the inserted terms, the larger count T of those bounds lowers these entries. Scans are charged in the QROM rows, trees in the rows below them. In the rows against clients, the sessions column counts sessions that the adversary observes without relaying them. For hardening, part (i) of the paper's theorem is the online bound, for stolen records, and part (ii) the offline bound, for an adversary that also takes the key.

| Claim | Bound | A2, A3 zero | | | | estimated costs | | | |
|---|---|---|---|---|---|---|---|---|---|
| | **Against servers** | queries | rejected | sessions | keys | queries | rejected | sessions | keys |
| C8, C13 | privacy of requests; traces | 199.0 | – | 91.0 | – | – | – | – | – |
| C12, C13 | QROM | 97.9 | – | 74.9 | – | – | – | – | – |
| C9, C13 | POPRIV2, batches, VER, UNIQ; traces | 199.0 | 39.0 | 91.0 | – | – | – | – | – |
| C12, C13 | QROM | 97.9 | 38.9 | 74.9 | – | – | – | – | – |
| | **Against clients** | queries | requests | sessions | keys | queries | requests | sessions | keys |
| C6, C15 | forgery | 198.0 | 186.0 | – | 77.5 | 198.0 | 64.0\* | – | 60.0\* |
| C7, C15 | forgery with all calls, POPRF | 194.9 | 185.7 | 93.0 | 77.5 | 191.6 | 64.0\* | 90.0\* | 60.0\* |
| C7, C15 | passwords | 174.6 | 165.4 | 73.0 | 67.5 | 171.3 | 64.0\* | 73.0 | 60.0\* |
| C13 | POPRF with traces (no steps proved) | 194.8 | 174.8 | 92.0 | 77.5 | – | – | – | – |
| C14, C15 | Keccak-f: forgery | 198.0 | 186.0 | – | 77.5 | 198.0 | 64.0\* | – | 60.0\* |
| C14, C15 | Keccak-f: POPRF | 194.9 | 185.7 | 93.0 | 77.5 | 191.5 | 64.0\* | 90.0\* | 60.0\* |
| C10, C13, C15 | QROM, traces: forgery | 97.8 | 77.8 | – | 71.9 | 91.7 | 69.5 | – | 69.2 |
| C10, C13, C15 | lists kept as trees |  |  |  |  | 97.8 | 77.8 | – | 69.2 |
| C10, C13, C15 | QROM, traces: forgery with all calls | 96.5 | 76.9 | 72.9 | 59.0 | 91.7 | 69.5 | 72.9 | 58.9 |
| C10, C13, C15 | lists kept as trees |  |  |  |  | 96.5 | 76.9 | 72.9 | 58.9 |
| C11, C13, C15 | QROM, traces: POPRF | 95.7 | 78.9 | 72.9 | 88.9 | 43.6 | 36.9 | 44.1 | 68.2 |
| C11, C13, C15 | lists kept as trees |  |  |  |  | 59.4 | 48.9 | 44.3 | 68.5 |
| C11, C13, C15 | QROM, traces: passwords | 85.4 | 67.8 | 62.6 | 45.4 | 37.9 | 31.8 | 37.2 | 45.4 |
| C11, C13, C15 | lists kept as trees |  |  |  |  | 52.6 | 42.1 | 37.5 | 45.4 |
| C22 | simulation, responses authenticated | 188.4 | 166.4 | 92.0 | 77.0 | 188.4† | 166.4† | 92.0† | 77.0† |
| C22 | any responses, beside 2^40 sessions | 148.4 | 166.4 | – | 77.0 | 148.4† | 166.4† | – | 77.0† |
| C22 | the same for Fig. 3 of JKX18 | 148.4 | 166.4 | – | – | 148.4† | 166.4† | – | – |
| | **Failures in the real server games** | queries | requests | sessions | keys | queries | requests | sessions | keys |
| C5 | with traces | 121.0 | 100.9 | 79.0 | 78.0 | – | – | – | – |
| C5 | QROM, with traces | 59.0 | 52.9 | 52.9 | 85.5 | – | – | – | – |
| | **Clients and tokens** | queries | allowed | steps | keys | queries | allowed | steps | keys |
| C16 | programs: exchange, outputs revealed | 198.0 | 38.0 | 91.0 | – | – | – | – | – |
| C16 | QROM | 97.4 | 37.9 | 74.4 | – | – | – | – | – |
| C17 | library client: exchange, outputs revealed | 198.0 | 38.0 | 92.0 | – | – | – | – | – |
| C17 | QROM | 97.4 | 37.9 | 67.4 | – | – | – | – | – |
| C18 | tokens: unlinking a pair | 197.4 | 38.0 | 90.4 | – | – | – | – | – |
| C18 | QROM | 97.1 | 37.9 | 65.5 | – | – | – | – | – |
| C19 | token client: exchange | 196.6 | 38.0 | 63.0\* | – | – | – | – | – |
| C19 | QROM | 96.7 | 37.9 | 63.0\* | – | – | – | – | – |
| | **Hardening** | queries | logins |  | keys | queries | logins |  | keys |
| C20 | guessing, by part (i) | 165.2 | 63.7 | – | 66.7 | 165.2† | 63.7† | – | 66.7† |
| C20 | by part (ii) | 165.2 | 71.9 | – | 67.0 | 165.2† | 71.9† | – | 67.0† |
| C20 | open channel (V192T), by part (i) | 169.3 | 16.9 | – | 68.1 | 169.3† | 16.9† | – | 68.1† |
| C20 | open channel, capped, by part (ii) | 169.3 | 71.9 | – | 68.2 | 169.3† | 71.9† | – | 68.2† |
| C20 | verdicts | 185.3 | 91.1 | – | 77.0 | 185.3† | 91.1† | – | 77.0† |
| C20 | verdicts, verifiable (V192T) | 189.4 | 37.0 | – | 78.2 | 189.4† | 37.0† | – | 78.2† |
| C21 | accounts: exchange | 183.1 | 88.8 | – | – | – | – | – | – |
| C21 | QROM | 89.8 | 47.3 | – | – | – | – | – | – |
| C21 | a malicious service alone | 185.5 | 90.7 | – | – | – | – | – | – |
| C21 | QROM | 90.7 | 56.4 | – | – | – | – | – | – |

On the left, rows with traces become vacuous no later than the forms without, failures apart, and forgery of tokens has the counts of forgery with all calls, a post counting as 16 requests. Rejected: rejected responses of all clients. Sessions against clients are watched by the adversary. Any responses: suites with one input for each request. Allowed: the rejected responses that the limits of all clients allow, which time alone uses up. The rows for programs include traces, take an exact tie and count the rejected responses after which all clients stop; the rows for tokens have two stores. Hardening: one guess and no exposed key corrupt (after a corruption each hash query is a guess, and each answer to any user two). A login is two calls, by part (i) those of another user. Every entry includes one key, one enrolment and one login (the guess), and for accounts two names; the entries for guessing are where the bound reaches 2p. Capped: behind the honest failure count of one web server, at the default rate for a year. Keys: generated, with no further requests. \* The limit of the claim, counted over the calls of the whole game; a single key retires before the limit on requests, after 2^55 to 2^63 requests. † No steps are proved, and Module-LWE is charged the T hash calls of the reduction, less than it is known to cost.

The counts drop when calls are mixed, keys are added, the adversary computes or time passes. The main cases are below; the paper's appendix *Full Tables for the Range of the Bounds* gives the rule for inserting estimated costs, all counts under mixed calls and those for the other parts of the claims.

#### Mixed calls

| Bound | Alongside | Vacuous at |
|---|---|---|
| QROM, traces: pseudorandomness | 2^32 hash queries | 2^31.1 relayed sessions (2^43.4) |
| QROM, traces: passwords | 2^32 hash queries | 2^14.4 relayed sessions (2^36.6) |
| Simulation with any responses, A2 and A3 zero | as many sessions as a key serves | 2^125.4 hash queries |
| Hardening, A2 and A3 zero: guessing, verdicts, exchange of accounts | 2^40 logins | 2^126.4, 2^146.4, 2^144.9 hash queries |

In simulation with any responses hash queries multiply with sessions, and in the ROM rows for hardening, except those for V192T only, with the logins of all users. The number of points at which the reductions query the PRF also grows. It passes 2^64 after 2^43.9 requests for every ROM row but forgery when traces are included, and for hardening after 2^10.9 logins of other users by part (i) or 2^28.4 logins by part (ii), which also bounds online guessing.

#### Many keys

The bounds against clients, on failures and on hardening count the calls under all keys together, retired keys included, and most of them also rise with the number of keys. The table shows the number of keys at which a bound becomes vacuous if every key is used until its lifetime ends.

| Bound | Keys used up by | Terms for A2, A3 | Keys |
|---|---|---|---|
| QROM, traces: forgery, both forms | the adversary's requests | estimated costs, scans | 2^6.4 |
| QROM, traces: forgery with all calls | the adversary's requests | trees, or zero | 2^9.2 |
| | relayed sessions | estimated costs, scans | 2^2.4 |
| | relayed sessions | trees, or zero | 2^6.4 |
| ROM: forgery | the adversary's requests | zero | 2^61.5 |
| ROM: POPRF with traces, passwords, failures | relayed sessions | zero | 2^32.9, 2^14.0, 2^16.4 |
| Hardening, authentic channel: guessing by parts (i) and (ii) | logins, one request each | zero | 2^0.5, 2^10.9 |

The rows for scans are those of P192T and are set by the estimated costs, with the PRF priced at the points of all keys. The count 2^9.2 is set by a term that grows as the number of keys times the square of the requests. C15 bounds the steps of the ROM reductions only for fewer than 2^64 requests that the adversary sends or relays, a limit that the lifetimes of 2 keys of P192T use up (41 of V192 or V192T, 287 of B192).

#### Own work of the adversary

Because a reduction runs the adversary, the adversary's computation apart from its calls adds to the work in the terms for A2 and A3, and in every row with estimated costs it multiplies with the number of keys. C15 passes on the steps that the adversary announces and, in the QROM, the number of its quantum instruments; that this own work adds in full is argued (A7, A8). In the QROM it is counted in the units of the estimated quantum costs (core-SVP operations, Grover iterations), each of many gates.

- When the terms are linear, own work matters only close to the cost of the attacks, minus the loss of the reduction and, for passwords, the bits of p_G. With one key and no calls it renders the ROM bounds without traces vacuous at 2^241.4 gates, or 2^221.4 when guessing passwords, and the QROM bounds on forgery at 2^189.8 units, or 2^184.6 together with the requests of a key's lifetime.
- In the QROM bounds on pseudorandomness and passwords its square root multiplies the numbers of queries, requests and sessions. Their entries in hash queries and relayed sessions lose less than a bit up to 2^91 units (2^61 for trees). Alongside 2^128 units, for both scans and trees, the bound on pseudorandomness becomes vacuous after 2^28.9 hash queries or 2^26.5 relayed sessions, and the bound on passwords after 2^18.6 or 2^16.3. Quadrupling the work halves these counts.

#### Limits that renew

When clients stop at a limit that renews, elapsed time stands in for calls in the term R p_max.

- *The library's client* (C17). At the default limit, the bound on exchange becomes vacuous after 2^35.0 client-days. Each client is counted for the whole run plus two days, since d days touch d + 1 periods and a new record is charged one extra period. If two clients are fixed beforehand, the limits of the other clients do not count, as the server can run those clients (argued). With 2^128 hash queries (QROM 2^72), including those of the other clients, and 2^20 sessions, the resulting bound is 2^-32.4 if both records are used within the same 24 hours and 2^-25.4 within the same year.
- *Tokens.* Assume 2^20 stores over a year at 8 failures per day (the default for up to four cells), 2^64 hash queries and 2^48 counted sessions and tokens. In the ROM the bound on the order of two tokens (C18) is then at most 1/64 (`tok_year`), as is the bound on the exchange of two clients (C19; `desk_year`, for published lists with a window of a week, a reply to the token client counting as 18 sessions). The year enters through the rejected responses that the limits allow in it; a single exchange between clients whose clocks have unequal offsets can cover them for a much shorter time ([section 5](#clients-and-applications)).
- *Hardening over an open channel.* Behind honest failure counts at the default rate, with the terms for A2 and A3 at zero and 2^40 logins alongside, the offline bound on guessing becomes vacuous after 2^8.4 server-years.

## 2. Chain

The table gives the links between the assumptions and the running program, each with its support. The links from the translated code to the specification and from the specification to the bounds are proved. Module-LWE, the PRF and the step from an ideal hash function to SHAKE256 are assumed. The translator, the compilers and the processor are trusted and tested.

| From | To | Status | Evidence, assumptions, trusted items |
|---|---|---|---|
| Module-LWE, the power-residue PRF | Bounds against clients, as advantages of explicit reductions | proved; the problems, and the efficiency of reductions without proved steps, are assumed; the costs of attacks are estimated | A2, A3, A7, A8, T7 |
| No hardness assumption | Bounds against servers | proved | A4, A5 |
| SHA-256, hosts | Bounds on tokens, passwords and the library's client | proved; the properties of SHA-256 and of the hosts are assumed | A9 to A12 |
| Published games, FIPS 180-4 and 202, [SPEC.md](writeup/SPEC.md) | Definitions in Spec/ and, for the two standards, in [note 000014](../000014-standards/README.md) | trusted by reading; constants checked with a trusted tool; vectors tested; games tested by proved attacks and controls | T1; tools/consts/check.py, vectors/, section 6 |
| VCVio's oracle programs, random oracle, advantages and Merkle trees | The same definitions in Spec/ | proved equal, in a separate Lake project, within the limits given under T1 | references/lock |
| Outside specifications of FIPS 180-4 and 202 | The definitions of note 000014 | proved equal in that note and checked there | [its references](../000014-standards/references/README.md) |
| Games with a lazy or quantum oracle or a random permutation | The means over all functions or permutations in which the claims state them | proved, in theorems separate from the claims (in those on hardening, mostly within them); pinned by [the lock](#the-lock-on-the-statements) | `measurable_pr_eval`, `mean_eval`; for the code of each suite `games_mean`, `traced_mean`, `perm_mean`, `live_mean`, `crowd_mean`, `client_mean`, `tok_mean`, `visits_bound`, `desk_mean`, `argon_mean`, `drained_bound`, `uc_mean` |
| Games over a uniform function or permutation | The same games played with SHAKE256 or Keccak-f | assumed | A1, A6 |
| Programs of Spec/ | Gen/, for every hash function, call by call, traces included | proved; the token parties are the Rust itself | C1, C2, C3, C13; T3, T6 |
| Gen/ | The Rust of tools/verified-crates | trusted; at SHAKE256, returned values are checked by a second translation with a trusted tool and are tested (protocols are tested over a fast stand-in for the Aeneas library and, except for P192T, with reduced parameters) | T2; tools/raw.py, tools/second, tools/cosim |
| Aeneas's library and TCB/Model/, which Gen/ imports | TCB/Lib/{Rust,RustIter}.lean; code/ct | proved equal, one model at a time; the targets are trusted | T2, T3 |
| Translated Rust | The library as a whole | trusted; tested | T5 |
| Source | Machine code and wasm (values) | trusted; known answers tested on the host (release builds included) and on aarch64 under emulation; the browser module is tested in node, headless Chrome and Firefox, but not against known answers | T4; vectors/ |
| Source | Machine code and wasm (constant time, erasure) | machine code is tested along the paths of tools/ct and trusted elsewhere; in wasm, constant time is trusted and erasure is tested by the tests of the browser module | T4, T6 |
| Machine code, wasm | Processor, engine | trusted | T4, T6 |

## 3. Assumptions

The random oracle, Module-LWE and the PRF (A1 to A3) are the cryptographic assumptions. A4 and A5 require good coins and an application that follows the protocol. A6 to A8 are model assumptions and A9 to A12 application assumptions. The OPRF's bounds against servers use only A1, A4 and A5. The paper's section *Assumptions and Parameters* discusses A1 to A3 along with the attacks and their costs. Its appendix *Assumptions and Estimates in Detail* sets out the rest in full and says what follows if one of them is false.

| # | Assumption | In Lean |
|---|---|---|
| A1 | SHAKE256 read to 136 bytes is a random oracle, queried in superposition in the QROM | the models `Final.Rom`, `Qrom` and the mean over functions |
| A2 | Decisional Module-LWE, also against quantum adversaries | the term `mlweAdv` |
| A3 | The power-residue PRF, also against quantum adversaries, under classical queries, at the numbers of points given below | the term `prfAdv` |
| A4 | Coins, seeds and masters (as long as a digest) are uniform, independent and secret | the draws of the games |
| A5 | The application validates keys, loads short keys only under validated references, makes secret keys with KeyGen, uses a seed in one suite, finalises a state once (copies of it included), releases one proof per attempt, stops clients after R rejected responses in total and retires keys | built into the games, except for the key lifetime; the game keeps the count R, and no code keeps one count for all clients or counts requests |
| A6 | Keccak-f is a uniform permutation, in place of A1; classical adversaries | `Sponge.mean` |
| A7 | ROM: reductions, simulators and the program that computes traces are efficient wherever C15 does not bound their steps, with two exceptions: the outputs of simulated clients, which are not computed efficiently and which no assumption needs, and some strings that the simulator of C22 decodes by choice and not by an algorithm, which are either too long to write or without effect on its answers (`reserved_unread`) | not stated |
| A8 | QROM: given quantum RAM and advice, the programs on lists and POPRF's simulator are efficient, and A2 and A3 hold against them; figures for trees take the programs in that form | not stated; operations are counted |
| A9 | SHA-256 resists collisions, and the explicit finder is efficient, in both models | a term for the finder, which runs the adversary |
| A10 | Tokens: consistent lists of keys, clocks with bounded error, shared settings, a durable store of spent tokens and protected client records, all listed below | hypotheses and games of Spec/Tokens |
| A11 | Passwords: one victim, whose password is drawn from a distribution that depends on the hash function only through counted calls; Argon2id is a fixed function, or a random one at the costs in use, and leaks nothing (the implementation used here leaks through addresses, branches and divisions); a decoy secret that is uniform, secret and not lost; authentic key references and, with P192T, an authentic channel; stores and failure counts that do not roll back | games of Spec/Passwords |
| A12 | Hosts of the clients: secret records written atomically and never lost or rolled back; atomic calls; clocks that do not go back; refills scheduled without regard to visits or the store; anonymous transport that forwards bodies only; keys bundled or fetched alike; for the token client, one setting for life, a store set up once and empty, each token sent at once, once and to the site visited, and no issuance on demand at the same issuer | built into the games |

**A3, the number of points.** It is linear in the calls to honest parties for C6, C10 and C11. In the ROM each hash call adds a further point for forgery with all calls, POPRF, passwords, tokens and the verifiable forms of C22 and C20, and 2j + 1 further points, again for each hash call, in the plain forms of these two, where j counts the altered responses (all responses, without an authentic channel) or, for hardening, grows with the logins of all users.

**A10 in full.**

- *Keys.* Lists of keys are consistent. Where each client carries its own list file, the files keep the rules for lists and are in date. Each key has one type, requests under it are answered only through the issuer, and its end is never moved later.
- *Clocks.* The clocks of token clients and of the publisher run ahead of one reference time by fixed offsets. Those of the clients are at most 3000 seconds, and the largest of them plus the publisher's is under 82500.
- *Settings.* All token clients have the publisher's window for lists, which exceeds the publisher's offset by more than an hour, and one period of at least a day. The cells of a client differ in the digest of their challenge or in their extensions.
- *Spent tokens.* All origins that share type, issuer and origin_info share one durable store with one writer, never lost, restored or created again.
- *Records.* Wallets are secret and intact, and the names of records are secret. A uniform, secret MAC key lasts for the life of each store, at all clients or at none. Counts of failures are intact and raised in time.

**A12 and the hosts of this repository.** A12 idealises a client's host; the hosts here differ from it.

- `Client` (OPRF) locks only in Finalize and uses a single record for all the suites of a server.
- The hardening web server's calls overlap.
- Untranslated code in the token clients implements the loop, the deadlines and the pass over cells. Overlapping visits wait for one another, and the application sets the schedule. A fetch in a browser can overrun a deadline by its timeout. A refill in a browser that reports itself offline ends without using up its period and the timer tries again, so the time of the refill can indicate, to within an hour, when the device returned to the network. No game covers check values on stored records or the handling of a record that fails its check.

## 4. Trusted base

T1 to T3 lie between the Rust source and the theorems, and T4 and T5 between the source and the running program. T6 and T7 are the models of leakage and of cost. The evidence for each item follows it.

### T1, logic

Trusted here are the three axioms, Lean's kernel and elaborator, the definitions of Lean, Mathlib (whose build cache is not compared with its sources), Aeneas and note 000014, and check.sh with everything it calls. T1 also includes that the definitions express what the text states, and that no honest party compares a hash value with a literal taken from SHAKE256. Such a test could pass for SHAKE256 and almost never for a random function, so bounds that average over functions would not show it.

Four of the files in lean/Meta are trusted: Instrument, Simulate, Calls and Num (518 lines). During the build, the first three emit definitions of traces, simulators, and the translated BlindEvaluate with four of its calls as parameters, where C4 injects faults. Num rewrites `num(..)` in statements into numerals read from Spec/Par*. The other files build proofs, which the kernel checks, and auxiliary definitions, on which no statement of a claim depends.

These loops under the claims have a bound on their iterations:

- The honest visit of C18 (`Visit.run`, 20 steps): reaching the bound counts as a failure, and more steps for a run of the loop do not lower its probability of success (`run_longer`).
- The driver of the timed reductions (2^64 and 2^128 iterations): C15 asserts that every path returns within its step count, so each of these reductions is the same program at every larger bound (`Bounds.unreached`).
- The program that computes the traces of the verifiers in the games with traces (2^20 hash calls for a request, 2^23 for a key): C13 asserts that under every hash function, on the keys and states that the games reach, its traces are those of the code.
- The Gaussian sampler that reductions run on uniform words (Spec/Math/Cost/Samp.lean) returns zero after a fixed number of failed tries: the bounds are proved for the reductions with this sampler.

The token client's loop over coins has no bound in its game (`Comp.loop`); C19 asserts that no step asks for coins more than 17 times, so the loop ends (`loop_ends`). Retry limits in KeyGen, Blind, TagHash, the samplers and the nonce search belong to the specification. lean/basis.txt classifies the definitions under the statements that recurse on a number; the check fails if it finds one that the list omits.

*Evidence.* The attacks, controls and planted faults of section 6 test the definitions and the tools. In addition:

- *Other checkers* (tools/kernels.sh). They read an export of every declaration under lean/Sylvanite with all that it depends on. Four read the entire export, namely [con-leche](https://github.com/leanprover/con-leche), Carneiro's Lean4Lean, and Lean 4.35's kernel in its plain and its paranoid form. The fifth, Bailey's nanoda, gets it in pieces, other theorems being taken as axioms. All but Lean4Lean ship with the Lean 4.35.0 release. The exporter under all of them and under `lake comparator` is source of that release, compiled with our version of Lean.
- *Tests of the checkers.* They are run on the public tests of the Lean Kernel Arena, and tools/kernels/arena.allow lists where they deviate from the expected result. The pinned nanoda accepts six of the bad exports, all about inductive types and their recursors. Lean4Lean refuses five bad exports only because it does not know the prelude they are built with, which leaves it untested on these.
- *Statements.* `lake comparator` compares the proved claims with the stated ones, using modules compiled in a sandbox that we provide (tools/confined). tools/gate.sh rejects a name that shadows a field, the translated code or a name of a library, apart from the names and last words (for instance `pure` or `get`) listed in tools/shadows.allow and short names of a library that none of our definitions uses. results/statements.md lists the claims with fully qualified names.
- *VCVio.* Oracle programs, query bounds, the random oracle, the Module-LWE and PRF advantages, and Merkle openings are proved equal to their counterparts in VCVio (references/; its tag for Lean 4.34.0, built with 4.34.1). These proofs, with everything they depend on, are checked by con-leche and nanoda. The theorems on query bounds, the random oracle and the two advantages quantify over programs with uniform coins, which leaves out reductions that draw an exact Gaussian. On both sides, the ring and its reduction, the map χ and its range are our definitions, and the PRF advantage is compared with the distance between the two experiments of VCVio, each taken at its respective range. The Merkle theorems are stated for a side-effect-free hash. Closeness of distributions, evaluation on a query log and the quantum model are not compared.
- *Standards.* FIPS 202 and FIPS 180-4 are taken from note 000014, which proves them equal to outside specifications over [the inputs named there](../000014-standards/references/README.md#what-is-proved), among them SHAKE256 to SymCrypt's for all messages and output lengths. The check of that note runs these proofs, and check.sh here does not. On messages of 2^61 bytes or more, which FIPS 180-4 excludes, our SHA-256 follows the code and reduces the length in the padding; the challenges among which C18 finds a collision are far shorter.

### T2, translation

T2 is made up of

- Aeneas and its front end Charon, with Charon's own rustc, unpatched (tools/pins.toml);
- the Aeneas library, ported to the Lean version used here, with its elaborator for `do` blocks (tools/aeneas in the repository, whose check.sh compares the port with the original and is run separately from this note's);
- the refusals of tools/translate.py, which can write to Gen only (tools/raw.py compares its rewriting of Aeneas's output with Gen term by term);
- the three files of Gen that declare classes and instances (Shipped, T/Perm, T/Hasher), which are pinned and read;
- tools/extract.py and tools/subset.rs (631 lines), and tools/raw.py and Raw.lean (644);
- TCB/Lib/{Rust,RustIter}.lean, which define the semantics of Rust's library. In this semantics allocation always succeeds, which leaves the claims silent on runs that exhaust memory; dropping a value has no effect, and overflow panics.

*Evidence.* In every translated crate, reductions included, a second translator (1,585 lines) must return what the translation returns; it shares the rustc front end, types and models with the first. All of Aeneas's models of Rust's library that the code uses, formatting excepted, are proved equal to the semantics in TCB/Lib, some of them under side conditions. A tool verifies that these theorems, through their form, pin down each model, and their statements are read. For every Rust construct, a small program is run both in rustc and through the translation; both results must agree unless a check of the subset refuses the program (tools/probes). For every `do` block that Aeneas elaborates in Gen, TCB, Spec, Witness and Challenge, tools/do makes the kernel check a proof that the block equals the reading Lean itself gives it, with returned comparisons read as Booleans. The Rust and the Lean run on the same inputs (co-simulation), the Lean as the C that it emits, edited to set the width of `usize` and to hold Aeneas's lists with length as plain lists. The code also undergoes mutation testing.

### T3, primitives

T3 covers the effect-free assembly blocks and the compiler hints that translated code calls: TCB/Ct/Prim.lean (18 lines) and tools/ct_models, under the models in TCB/Model/.

*Evidence.* `ct_models_hold` for the values; listed bodies and probes of optimised code for the optimisation barriers; tests.

### T4, compilation

Trusted are rustc, LLVM, the processor and the wasm engine, and on x86-64 the macros in code/ct/src/cpu.rs. The macros wrap the bodies of some functions in closures, compile them additionally for AVX2 (and one for AVX-512) and choose at run time which form is executed, whereas both translators start from the plain bodies.

*Evidence.*

- Known answers, among them NIST's vectors for SHAKE256 at every level of vector instructions.
- Fuzzing of the parsers, and of hash functions, Base64, JSON and arithmetic against other libraries (results/fuzz-parsers.txt).
- Builds in two folders that produce identical bytes, for the browser module and, with the sources under a fixed path, for the programs run under memcheck (results/wasm.md, native.md).
- A comparison, in tools/extract.py, of each crate after macro expansion by Charon's compiler and by the library's, as text and by the result types, calls, operators, casts and constants of their MIR. It does not settle whether types are inferred identically in both. By the same comparison the program is identical for Linux, macOS, iOS, Windows, Android, FreeBSD, bare arm64, wasm32 and WASI. Native tests run on Linux, and the timing test also runs on macOS.

### T5, untranslated code

T5 comprises code/{sylvanite,wasm}; the allocator, guards and assembly in code/ct; the TypeScript; the external crates (argon2, base64ct, getrandom, rand_core, zeroize; Rust's std); and any translated code that no claim reaches. This code draws coins, erases, manages records, disks, locks and clocks, and stops a server on its first fault. It must call the API as the games do; on calls made by translated code, it must behave as the theorems' hypotheses state.

- *The latch* is modelled in C4 as `Fault.step`. The model of faults lets a computation return on data that change while it runs. In the library such a computation can panic, and then the latch closes as the call unwinds or, under the release profile, the process aborts; either counts as the halt.
- *The connection to the OPRF.* This code connects the translated clients and applications to the OPRF through `Dispatch` in code/sylvanite/src/scheme.rs and, for passwords, the host `Local`. The theorems take the translated scheme `Plain` and a model of a host that calls api.rs.
- *The host for passwords.* The hypotheses cover more calls than the library serves, describing a host whose generator and Argon2id answer on all arguments, and a failure count that maps every server to a number. `Local` refuses costs that fail `Stretch::new` and salts of other than 32 bytes, and its generator refuses every call at the service and while the web server reads its stored decoy secret. The failure count (`Entry` in code/sylvanite/src/passwords/limit.rs) keeps one number, needs reads and writes to alternate, and reads a number more than an hour beyond an empty bucket as an empty bucket.
- *Narrower contracts for these calls.* Witness/PwLibrary.lean states them, and proves that each listed call of harden.rs, limit.rs and ready.rs returns the same results under them as under the hypotheses, if the web server's costs are valid (`PwLibrary.first_steps`, `PwLibrary.valid_costs`, `PwLibrary.last_steps`, `OneEntry.guards`, `OneEntry.ready`). A model of `Entry` keeps its contract from call to call if the rate stays the same and no reading of the clock is more than an hour before an earlier one (`PwLibrary.entry_spec`, `PwLibrary.entry_fits`, `OneEntry.keeps`, `PwLibrary.entry_next`). `Local` and `Entry` are trusted to keep the contracts as long as storage, memory and the web server's generator do not fail and steps run in turn. The games of C20 and C21 run porter.rs, which calls the failure count only through these functions, and Argon2id only through them on the sessions that the first steps of harden.rs return. No theorem restates the games for the narrower contracts.
- *Decisions with no theorem behind them.* In hardening, this code handles a record under a key that has left the web server's list as a denial and decides on the import of old password hashes, reset, record swaps and the reserve for renewals. For tokens, it settles the publication of key lists and which challenge and site receive a token on demand; the caller is responsible for the issuer's quota. On loading a secret key or an exported evaluation key it tests the PRF's prime and exponents.

*Evidence.* The tests run against generated mutants and a hand-chosen list of faults (section 6). On Linux they follow the order of writes, syncs, renames and removals without cutting the power. They also run under the address sanitizer and, for code/ct without its assembly, the latch and the coins, under Miri with Tree Borrows; neither covers the browser module. results/coverage.md assigns every function a class, and tools/trusted.sha256 pins the sources of code/{ct,sylvanite,wasm}, including the TypeScript.

### T6, models of leakage

Here we trust lean/Meta/{Instrument,Simulate,Calls}.lean (481 lines, also in T1), Spec/Leak/Prim.lean, tools/public.list, the function lists in TCB/Traces, and the traces attributed to the generator, the stores and Argon2id. Beyond these, T6 assumes the following.

- Aeneas leaves branches, indexing and allocations intact, except for boxes, whose size is fixed by their type, and repetitions: of equal calls, operations or reads on the same arguments it keeps one; tools/merged.list names the merged calls, six of which allocate.
- Comparisons, multiplication, memcpy and memset take data-independent time, overflow checks are switched off, and the compiler inserts no branch on secrets.
- The barriers of code/ct and `if_top_bit64`, its selection by the top bit of a word, lack a derived trace and count as one step of fixed time each. Every full reduction mod q ends with `if_top_bit64` on a secret bit. On wasm32 it is a mask, taken to stay one; on native targets it is `select_unpredictable`, taken to compile to a conditional move or a vector blend, which tools/ct tests.

*Evidence.* Witness/TraceControls.lean proves that generated traces show a branch whose arms return the same value, the arm of a match and an index. Further evidence comes from tools/leak_counts.py, which edits Charon's output and has Aeneas retranslate it, and from tests on native binaries. Neither taint tracking nor the timing test covers the browser module.

- *Taint tracking with memcheck* (tools/ct). As released, Valgrind's memcheck loses a secret in some condition flags. On x86-64 they are those that inc, dec and rotations leave unchanged, and on aarch64 those that depend on the carry into adcs or sbcs or on the choice of ccmp between equal operands. It also joins two jumps to the same place into one, so that a public condition can hide a secret one. The tests use [a build](../../tools/ct/valgrind/README.md) that follows these flags and keeps such jumps apart, and planted leaks of both kinds must be reported. The address of a prefetch, or of an aarch64 load into the zero register, can nonetheless go unnoticed. Because memcheck trusts every declassification, tools/ct also counts them in each case (marks.list), compares the branches taken under other secrets and under almost correct values in comparisons, and rejects any listed call that no case runs. It suppresses the reports in Argon2id and, on aarch64, one report (tools/ct/a64.supp) about a comparison in desk.rs that the compiler merges with the check of an enum's variant.
- *Taint tracking with the shared tools.* [These](bench/ct/README.md) run the same cases by single steps on x86-64, where the AVX-512 code executes, and on aarch64 under a build of memcheck that also reports divisions. They also scan for secrets left in registers, stack and heap after every call of the interface. On aarch64 no test checks that DIT is set at each instruction on secrets.
- *Timing*, run by hand on thirteen processors, reuses the same cases. On every one of them the test detects its planted leaks. On seven it finds small differences as well, in cases where taint tracking finds no branch or address on secrets. Traces do not model these, and [USE.md](writeup/USE.md#timing) gives their sizes. The test's limits of detection, measured by inserted delays, are mostly below 1 cycle for calls under 5,000 cycles, tens of cycles for steps under a million and thousands for longer steps, in which a single branch would go unseen and taint tracking supplies the evidence. Blind, KeyGen and the provers are timed only in steps between public decisions.

### T7, models of cost

Cost is modelled by a pointer machine with unit costs and a driver in Lean (Spec/Cost), in which the adversary's steps are counted as it announces them. In the QROM, T7 also takes as given that the programs operate on lists (as read from their text), and it trusts the gates behind a counted operation.

*Evidence.* Witness/TimedSteps.lean gives lower bounds on the steps charged for code, messages, coins and calls, and the rest is read. tools/reduce-run runs the reductions under a copy of the driver in Rust against toy adversaries, on V192T with 6 bits of grinding; it tests their answers without counting steps.

## 5. Limitations

Here we set out, group by group, what the claims cover and what they omit. The paper discusses the scope of each theorem and lists where its games depart from the published ones; some of those departures make a game easier. The games for clients, tokens and passwords were designed for this work.

### All games

- *Public values.* Because keys, tags and input lengths are public, a key or tag specific to one client identifies that client.
- *Corruption.* The adversary corrupts server keys adaptively, but no client is corrupted adaptively. Masters are not corrupted, and each serves a single suite and takes each label once.
- *Hash calls.* Unlike in RFC 9497, the privacy bounds count hash calls, and only the client can check an answer. Advice does not depend on the oracle. Forgery and POPRF count the answered requests of each key and tag without tying an answer to an input, so beyond that count no bound is given for answers saved for inputs chosen later. Outputs read from the hash are bounded only in these two games.
- *Passwords.* The games involve a single victim. In those of the OPRF (C7, C11) all passwords drawn share one length, the victim's sessions reveal verdicts only, and nothing is claimed once the key of a stolen output is corrupted.
- *Composition.* There is no general composition theorem. C16 is a rule for building client programs on the OPRF's clients, and C22 covers one instance beside protocols that query the oracle on other strings.

### The code

**Correctness** (C1, C2) is about the values returned and, in the games with traces, the traces of calls that return. Among its statements is that the loaders accept precisely the specified encodings of keys. Outside it are exhaustion of memory or stack, erasure on drop and hash output longer than 136 bytes, and, for pw and bridge, ill-formed or oversized arguments, a failing host and the quota table after a refusal. Other claims cover the files holder.rs, sum.rs and porter.rs and the crate code/tokens.

**Constant time** (C3) is claimed for the source and for the calls listed in `secretCalls`, assuming that the caller supplies stores, a generator and a host that run in constant time by the same definition. The claim is silent on addresses, speculation, power, other threads, the browser's engine, drops and boxes. Traces may depend on declassified values, so the claim states what each listed call declassifies.

- For api.rs on keys and states that the code produced or accepted, these are the values handed to the adversary in C13, the verdicts of comparisons, the public key and whatever the verifiers declassify.
- On a damaged key, the loaders declassify verdicts and the public parts of the key that follow from the stored bytes. A server with double decryption whose two copies of the decryption key differ declassifies that verdict but no response.
- Spec/Traced/Says gives the values for the remaining calls in terms of values that the code computes, and whether these may be public is judged by reading.
- In pw, records, caches, tables and failure counts are treated as public, and the decoy secret is hidden in its store up to its length (`Drawer.hides`). What the host declassifies, or makes public of its sessions and keys, is not bounded: the trace of Argon2id is assumed to follow from what it declassifies, and its addresses depend on the output of the OPRF.
- In tokens, only the MAC keys, nonces, authenticators and coins are hidden, and the field in which an origin receives a token is public.

Every declassifying call is named in tools/public.list. Four of them are in code/sylvanite and reveal a job number, a challenge and the header of a token that is being sent. The declassified values are:

- lengths, tags and what is sent; the body or ciphertext of every attempt, and how many attempts there are;
- challenge matrices, the nonces and positions tried, and which words are rejected;
- the verdicts of restarts, fault checks, zero tests, loading, Finalize and comparisons;
- in pw, records, tables and names as well;
- in tokens, additionally the settings, site, challenge, cell and clock, the names of records, every record but the wallet, and of a wallet its length, its version, its count and each token's type, key, extensions, end and match with the cell.

The tokens of a wallet are found by lengths stored in it, so with a wrong length the parser takes these fields from other bytes, nonces and authenticators among them, and declassifies those. The token clients of this repository store each record with a truncated SHA-256 value of its name and contents and do not parse a record that fails it (T5, tested; the verdict is public). This stops damage but not a writer of the store.

### Faults

One flipped bit in a server's key can reveal the key. To counter this, the library's server decrypts every request twice, using two copies of its decryption key, and compares a *checksum* over its loaded key and tables before and after each answer. C4 covers a persistent change of one stored number in these data (a byte of the encoded key, a 32-bit limb, a 64-bit coefficient or half of a 128-bit number) and an error in one of the two computations of the response to an accepted request. In the translated BlindEvaluate, faults are introduced at the two comparisons of the copies and the two computations of the response (`Api.faulty`). The point at which the server halts may depend on the key.

These flips fall outside the claim. Section 4 of USE.md sets out their consequences for a host.

- Flips that persist in the program's code or constants, and flips that predate a load (a load tests only the PRF's prime and exponents), go undetected. They can lead to wrong replies, additional outputs or disclosure of the key (tested on a constant).
- Callers of code/core have no checksum, and for them a single persistent flip can reveal the key (tested). The server of code/core also has a flag for double decryption, which a load sets and only tests clear. The claim applies to servers with the flag set.
- Clients lack a checksum as well. In a client one flip can reveal the input and cause wrong outputs to be accepted (tested).

The claim also omits other state; generation, loading and export; pointers, lengths, scratch memory and comparisons; changes of several numbers that cancel in their sum, even within one machine word; two wrong computations; transient faults in Evaluate, Verify or the verification of the proof; the timing of replies; games in which the adversary guesses a bit; and composition with the games.

The effect on forgery is argued, for the game without traces, in the paper's appendix *Claims on the Code*, under *Faults*. For adversaries that do not observe the faults, every load or replica multiplies the bound on forgery, and with it the bound on recovery of the PRF key or the decryption key, by 2q + 1, with q the number of its calls. In runs in which at most f loads halt, the factor is at most (q' + 1)^f, with q' the number of calls over all loads. The product soon makes the bounds vacuous. With one key, requests only, no hash queries and, in the first two cases, no own work of the adversary, that happens at

- four loads of 2^40 requests each in the ROM; in the QROM three with the terms for A2 and A3 at zero or with trees, and two with scans;
- for a single load that may halt, in the QROM and the weakest suite, about 2^63.2 requests (2^57.4 in the form with all calls), and with scans about 2^51.0, within the lifetime of a key;
- with estimated costs and own work, which the factors multiply as well: beside one load of 2^40 requests, 2^201.4 gates in the ROM, below category 3, or 2^149.7 units in the QROM; beside three loads, 2^118.4 gates in the ROM.

### The OPRF

**Privacy and verifiability** (C8, C9, C12) require a key whose proof the client has validated. A short key may be loaded only under a previously validated reference, and api.rs leaves this condition unchecked. For a validated key, the short and full forms yield the same client key (`LoadsAlike`). This law and the others that C8 and C12 state for every hash function are about the specification and the simulated clients; they reach the code through C2. A revealed output is hidden only among sessions whose responses were accepted, and a server that leaves sessions unanswered shrinks this set without causing a rejected response. The games keep one count of rejected responses for all clients; where each client keeps its own, a client that has stopped is recognisable. The suite P192T has no check slots and does not bind the server's answers.

**The QROM claims** (C10 to C12) are phrased in terms of queries and operations. They leave time, gates, qubits and classical work unbounded and make no use of any bound on depth. They model SHAKE256 as an oracle, because the step to Keccak-f (C14) is proved for classical adversaries only. A quantum step is argued in the paper's section *Refinements* from [a bound for the sponge](../000012-pq-zcash/notes/quantum-proofs/sponge-quantum-indifferentiability.md) that note 000012 proves. It adds a term below 2^-104 at 2^97.9 calls of the permutation and below 2^-49 after 2^74.9 sessions, twice between two real worlds, and each call counts as two superposition queries. It takes Keccak-f as a uniform permutation under superposition queries, which is more than A6, and covers the games of C14 only. The time of its simulator, quadratic in the calls and linear in the longest hashed string, adds to the work of the reductions and is not included in the counts of section 1; the counts for trees carry over only if its tables can be kept as trees too.

**Simulation** (C22) is proved for classical environments without traces, relative to a functionality that we define. Its simulator may refuse any call other than the honest response to an open session, and a refused test reports the output as wrong; C5 bounds the failures of honest runs. Where responses are authenticated, a filter models the channel, and it goes on filtering after a server's key is corrupted. The bound of the verifiable form is vacuous once rejected responses, summed over all clients, reach 2^39.0 in V192 and V192T (2^42 in B192).

The code also realises the functionality of JKX18 (Fig. 3) for one key, tag and input length with one input per request, with one amendment, taken from its Appendix A, that lets the adversary complete the server's side after a compromise. Where the leakage of offline evaluations is shown, the adversary also learns of these evaluations. Each session of the protocol realising this functionality opens with the public key, sent as an unauthenticated message that the client validates, and the server named in a call of Eval is ignored. A term for failures of the honest server is added, so the bound starts near 2^-79.0 in the weakest suite. Nothing is said about several instances, because the session identifier is not hashed. The paper compares the two functionalities.

**The remaining claims** have these exclusions.

- C5 gives no bound on refusals of BlindEvaluate, Finalize, a test of an output or a reload in the server games. Its bound on Blind is valid under every key that loads; a server that searches for a key under which a chosen tag is refused is covered as a consequence.
- C13 has no traces for the derivation, shortening or erasure of keys, for handing out a key on corruption, for the checksum, or for the dispatch of T4. Within a game all parties share one variant of the interface and one hash layer, as clients that differ in these have different traces.
- C14 applies to bounded inputs. Its statement in the paper names the parts of other claims that it leaves out.
- C15 is about programs other than the reductions of C6 and C7, at a larger T and for bounded calls, among them fewer than 2^64 requests over all keys. It does not bound memory, traces or simulators.

### Clients and applications

A client program holds state through which a server can try to fingerprint it. The privacy claims for such programs (C16, C17, C19, C21) compare the program with a simulator given the adversary's input at each step, a listed *leakage* and nothing else; they hide nothing that the inputs and leakages of a run determine together. Exchange is the second notion.

The claims are stated for translated code in a model of its host (A12) without transport, timing, addresses, or fetching and caching of keys. All four omit a corrupted client and records that are rolled back or, apart from the record of an account in C21, lost; all but C16 omit traces and Keccak-f as well. `Client` (OPRF), `TokenClient` and `OnDemand` wrap the translated machines in untranslated code, so no theorem states indistinguishability for these types as built. The claims carry over to the first two only as far as that code is trusted (T5) and the host satisfies A12; section 3 lists where the hosts of this repository do not.

#### Client programs (C16)

The claim gives a rule for other clients and leaves persistent fingerprints unbounded: an instance can be no stronger than its leakage. The machine must be close to its simulator under every fixed hash function, so a client that hides a secret by hashing it is not an instance. The simulator's work is unbounded, so a leakage concedes everything that it determines, even through a function that is hard to invert (`teller_tied`). The leakage is declared for each class of inputs, and an exchange occurs in one class. It passes on the inputs admitted by that class or by a class that neither reads nor changes what it shows, and refuses the others. Hence it covers a server only if these classes admit every input that the server can cause (`teller_unreached`, `holder_reached`).

#### The library's client (C17)

All clients face one server with one suite and one configuration (limit, burst and period), and read one list of references. Sessions run on objects. The simulator sees an object's number but is not told which client the object belongs to, and the number links every session on that object.

The exchange applies to one new object, on one occasion, below a margin of the limit on rejected responses that a server can use up. It covers a run only until either application ends, since the end closes the object at one client and shows which. While a client's count, without what the exchanged object adds, stands at limit − burst − 1, no other object of that client may finalise, even on a correct response. By causing rejected responses up to the limit, a server recognises the client.

Panics of holder.rs are included in the distance from the ideal client (`keeper_answers`). A lemma outside the claim shows that the calls of holder.rs return if the generator does (`Impl.Hold.holder_builds`).

#### Tokens (C18)

Each origin holds the PRF key and is able to forge tokens. Clients requesting tokens on demand obtain only the bounds on forgery and double spending. The claim covers messages but not time, traces or Keccak-f. It is silent on whether an origin keeps accepting tokens and omits tokens for fresh redemption contexts, honest runs of desk.rs and honest runs in the QROM.

- *Fields of a token.* The ideal tokens retain the challenge digest, key id and extensions that the code chose, which leaves C19 the sole bound on fingerprints in these fields.
- *The origin_info of refills* is hidden only among settings that agree in everything else, in its lengths and in which cells share a challenge digest, only if no visit is started, and only from an adversary that sees neither the names of records nor the creation of objects.
- *Lists.* Recent copies of one publisher's list select the same key unless a key starts between the readings, although a client may be left without a key, as can happen for the first key of a type. If the publisher's first version lists the type and clocks and copies stay within stated bounds, a key that one reader selects is selected by all readers from its start for at least the window of the lists, unless it ends within the lag of their clocks (`Keys.Common`).

#### The token client (C19)

Privacy of the token client needs no hardness assumption. The claim also covers the absence of panics in the calls that open, start and resume an operation of desk.rs over the translated scheme `Plain` (`Tok.Desk.Returns`); the library runs them over `Dispatch` (T5).

- *Consistent keys.* All clients must obtain consistent keys from one list or one history of lists (A10, `Tok.Desk.Consistent`). Consistency is proved for one list used for life, and for the versions, with true dates, of a publisher that keeps its state and whose first version lists the type. Lists are unsigned and the files are taken to be genuine. A new history is not covered, since an old key can return and fingerprint the clients that stored it.
- *Builds.* Consistent keys alone do not make two builds look alike. Clients carrying different list files are covered if all files follow the rules for lists (`Feed.Lawful`) and both are in date; a build with an out-of-date file is recognised.
- *Leakage.* Settings, counts of tokens, refusals and the clock's offset, which lasts, belong to the leakage, and exchanged clients must have settings that agree in every field, addresses and the list of origins included. An issuer that serves one client and refuses the others singles that client out, and can do so in every period. Counts and refusals identify the client over repeated visits to a site that links a returning user's visits by other means, such as an account (argued in the paper's appendix *The Token Client*).
- *Rules after any exchange.* Open objects are dropped (an exchange for visits keeps refills). Until the period ends the two clients do not forget tokens, start no visit when clocks can disagree on the period and, after an exchange for visits, make no more visits than the exchange named.
- *Unequal offsets.* After an exchange for refills and later periods between clients with unequal offsets, the game forbids them and their later partners in such exchanges, until it ends, to start a refill at any time when clocks can disagree on whether it may start, or a visit when clocks can disagree on the period. If offsets reach the largest value allowed, a browser page with a small offset and a timer that keeps running starts such a refill in nearly every period and is then no longer covered. If two offsets differ by a minute, the page with the smaller one does so in about one period in 30 or more often, and of visits at uniform times of a day at least one in 144 falls in the forbidden span. With a visit a day at a uniform time, such an exchange thus covers a client for some months on average at best, and a page that stays open can lose the cover within a day.

#### Hardening against stolen records (C20)

The claim is stated for classical adversaries and a single hidden password, and the adversary knows every other password. For many users with independent passwords the bounds on naming and forging add up, and offline each guess counts against every user whose key is exposed and corrupted (argued in the paper). The setting has one suite and one tenant, without traces or Keccak-f, and the bound counts calls by all users. Clocks enter through the quota and the failure counts; running time is not modelled. The stores, the generator and Argon2id can fail at the web server, but biased coins and wrong values of Argon2id are not modelled. Among the rules proved of the web server is that every enrolment and every second step of a change or renewal begins under the current key and costs (`Rules.current`).

- *Exposure.* A key and tag are *exposed* by the theft of a record made with the password, or by a login with the password on a planted record (a copy of a stolen one included), on a record stored with another password or on a record under a retired key; in the last case the key exposed is the current one.
- *Online guesses.* The game counts tries at the web server and requests answered under an exposed key and tag. The service's quota bounds the second kind, for naming the password, when the attacker holds no exposed key. If n calls set the password or try it on a record that the web server never stored with it (a change that does both counts twice), the guesses total at most n times what the quota allows one tag in any period that holds the guesses of the second kind, plus the tries, counted but left unbounded (`Drained`). Among these guesses are requests before the exposure and the calls for another password stored under an exposed tag, but not the enrolment or the logins with the password. The paper argues that the same quota caps the tries that the service answers in that period.
- *The quota.* The model takes it to be a single table in a single process that never forgets, with calls that run in turn. The library runs the calls under one handle in turn (tested), and calls under other handles share with them only the room in table and cache, which the games leave to the adversary. It departs from the model in a reserve for renewals, and it forgives charges when its clock jumps ahead or is set back by more than an hour.
- *Offline guesses.* If an attacker ever comes to hold an exposed key, the online bounds give nothing against it. From the corruption of a key that is exposed before or afterwards, the offline bounds count two guesses for every answer to any user and one for every hash call or, for naming and forging with Argon2id modelled as a random function at the costs in use, one for every call of Argon2id at those costs. For passwords of k bits the offline bound is therefore vacuous after 2^(k-1) logins, of any users. With Argon2id random, the game refuses settings, planted records and calls of Argon2id at other costs, whereas the web server runs a login at whatever permitted costs it finds in a record.
- *Use of a stolen key.* On an authentic channel the offline bounds cover the theft of a key, though not its use to stand in for the service. Once someone holding the key has answered the call that set a stolen record, or a login that exposes the key, nothing is claimed.
- *Data keys.* The bound is for those drawn under a set of names fixed in advance. It lasts until the first forgery, until two drawn keys coincide, or until a tested key comes out under another password or moves to one, as happens at every change away from the hidden password.
- *Open channel* (V192T). Each reply can also be a guess at the check slots, which adds 4 p_max for every login, enrolment or second step of a change or renewal, and twice that for data keys. Honest failure counts cap this term at p_max for every rejected response they allow, for verdicts and for the offline bounds in hash calls, which hold under the online count as well (`KeptOnCode`); no such cap applies to the other bounds. A count is *honest* if its whole limit is available at the start, it does not fail and steps run in turn, whereas the library overlaps steps.
- *Not claimed.* Nothing is claimed once an exposed key is one that the attacker planted, nor about faults at the service, import or the theft of a second step that waits at the web server, which holds a password and a data key. Reset, replaced passwords and naming after a forgery are argued in the paper's appendix *Hardening against Stolen Records*.

#### Hardening against the service (C21)

The service can follow an account in use through its handle, a pseudonym drawn uniformly by the web server (`Probe.Drawn`), and no unlinkability is claimed across changes of password. The part of the claim on the service alone needs honest failure counts, and the data keys that it compares have equal lengths, whereas names and passwords need not. On porter.rs, data keys, binding and denial are not part of the claim, nor is anything that happens after the decoy secret or a record becomes known. The model has no restart, and an account has one second step at a time.

Whether a name has a record is not hidden

- at enrolment or deletion, for imported accounts, or while the record remains under an older key that is still on the web server's list;
- when a read of the store fails or returns an empty record;
- for names that have been tried before, or after a successful login (this claim gives no bound on its probability);
- from a service able to try names, a service that answered under the record's handle, or a reader of the journal in which the service stores its quota;
- while the service's quota holds a charge under the handle.

The call that sets a password is charged to the handle. Behind the quota of an honest service, the claim holds once this charge has refilled (`Refilled`): at the default rates after 144 minutes in V192T and 288 in P192T. Until then the service's refusals show the record to a caller that sees them, after roughly ten tries, or after one while the table is full (`pw_probe_quota`). A refusal presented as a denial is hidden from callers but remains visible to the network, a view that no theorem covers. Time is not modelled, and porter.rs branches on whether a record exists. Once the costs of Argon2id are raised, the duration of a login shows the record, since a login runs at the costs stored in its record or, when there is no record, at the configured ones.

Accounts with equal leakage can be exchanged only before they are enrolled or while a change is pending, and once exchanged they are reached only by an alias. Two new accounts with other names and passwords have equal leakage for the class of inputs that never tries either password in the clear and sets only the account's own (`born_level`). A malicious service defeats exchange at no cost, since an error in place of a reply does not raise the failure count: it answers one account and refuses the others, and then only that account has a change pending or a record. Exchange is not claimed for the host in this repository, which, unlike the game, does not shuffle changes or mask verdicts. A verdict is hidden only if reads of the store are not seen and nothing that the caller or the user does next, such as a retry or a renewal, depends on it.

### Leakage of the privacy claims

The simulator of C8, C9 and C12 receives the key as loaded, the tag, the input lengths and the response (`ClientSim`). With traces (C13) it receives nothing more: it produces the declassified values itself, from attempts with a dummy in every slot, and completes them to traces from public values.

The leakage of C16 is the machine's (`Ind.Abstract.get`). `Ind.core` adds to it keys, references, tags, lengths, verdicts, the server's deviations when outputs are not exact, and the values requested. The declassified values that it shows come from the loading of public keys and from the simulated clients, so they do not depend on the inputs.

In C17 the leakage is made up of the call itself, the faults of the store and of the generator, the list of keys, and the view defined below (the number and key of the object, the input lengths, whether the count is below the limit and whether a new period has begun).

```lean
def Ideal.see (d : Ideal g) (k : Link) : Call → View
  | .Blind c .. => ⟨k.no, k.ref, ((d.inputs c.val).getD []).map List.length, d.count.val < g.limit.val, k.era < d.period⟩
  | .Finalize .. => ⟨k.no, k.ref, [], d.count.val < g.limit.val, k.era < d.period⟩
  | _ => { no := k.no, ref := k.ref }
```

The leakage of C19 is the state of the ideal client, open objects aside: the offset of the clock, the cells tried, whether a key is stored, the tokens per cell for two periods, and the lease, the timed lock of a refill. Each step leaks one bit of this state, or whether another object wrote the record; the offset shows only at starts, near the times of a period at which clocks can disagree on the period or on whether a refill may start. The simulator is also given the settings, the cell, the object and its start.

```lean
structure Mem where
  lead : Fin 3001 := 0
  tried : Fin 16 → Bool := fun _ => false
  kept : Bool := false
  purse : Bool → Fin 16 → Fin 32 := fun _ _ => 0
  lease : Fin 4202 := 0
```

```lean
def bit (m : Mem) (j : Job) (t jitter : ℕ) : Bool :=
  match j.phase with
  | .look => ∃ b, j.on P t b ∧ m.purse b j.cell ≠ 0
  | .take | .clear | .add => j.fresh .wallet
  | .marks => m.tried j.cell
  | .peek => jitter < m.lease
  | .hold => j.fresh .lease
  | .mark => j.fresh .marks
  | .key => m.kept
  | .barred => !j.fresh .bar
  | _ => false
```

The explicit program `Account.actor` is the simulator of C21; it receives the inputs (names, passwords in the clear) and keeps them out of its messages. The leakage comprises, in addition, an account's recent steps, its state stripped of the numbers of older steps, which passwords are short enough, and which of the passwords tried equal one that was offered or is to be set.

```lean
noncomputable def Book.shows (b : Book) (m : Mode) : Shown where
  recent := b.log.takeWhile (m.since ≤ ·.1)
  notes := b.notes.blur m.since
  size r := if r ∈ m.quiet ∪ m.tried ∪ m.set then (b.read r).map (·.length < 2 ^ 20) else none
  same x y := x ∈ m.tried ∧ m.offered (b.log.takeWhile (m.since ≤ ·.1)) b.notes.next y ∧ b.read x = b.read y
```

## 6. Attacks

A theorem gives little assurance if its premises cannot be met, if no adversary could win its game, or if its proof does not depend on the code. The definitions are therefore tested by theorems, the proofs and tools by planted faults, and the running code with its hosts by attacks.

### Instances, attacks and controls in Lean

The main kinds of theorem in Witness/ appear in the table. They are proved from the same three axioms as the claims; the lock of section 7 pins them. Those for the OPRF are described in the paper under *Attacks on Weakened Schemes*, and many of the others next to the theorems that they test.

| Kind | What is proved | Examples in Witness/ |
|---|---|---|
| Premises are met | The objects over which the claims range exist in every suite, among them generated, validated and damaged keys and a loaded server that answers a request (under some hash function, not at SHAKE256). Explicit adversaries keep to the counts in the ROM and the QROM, over a permutation, with traces, in steps, and in the games for simulation, clients, tokens and passwords. Several of those against clients, outside the row on exchanges below, fix their keys before any hash call, so that no key validates; they show the counts only. | Prem*, Answered, Budgets, ClientClaims, Quantum/Premises, TimedLimits, IndFit, PwYardBudget |
| Bounds are small | Bounds are evaluated at large counts. For classes of adversaries that cannot win, the advantages of the reductions are zero, so on these runs the reductions do not decide Module-LWE or the PRF by themselves; among the programs of C15 this is shown for those on forgery in the ROM without direct evaluations or honest sessions. For POPRF and its bound on passwords in the QROM, the classes hold adversaries that send requests but no client that finalises them. In hardening, an adversary that only draws the password and guesses comes within 2^-150 of each bound on naming. | ServerTerms, TimedZero, Quantum/{Zero,PrfAsk}, Uc/Zero, IndShippedDefaults, Tokens/Year, PwHiddenNumbers, PwBlindGuess |
| Exchanges run to the end | In a verifiable suite, in the games for client programs and for the library's client, an adversary makes a key and answers as the honest server of the suite, within the counts at which the bounds are evaluated. In the ROM and the QROM, and in both worlds, its key is accepted, the clients are exchanged and all outputs are shown except with probability 2^-76. | IndServer, IndFit, IndShippedDefaults |
| Weakened forms of Sylvanite lose | With a check removed from the specification, an explicit adversary wins, in the ROM and, for several checks, in the QROM and among other clients. Other changes leave no simulator for our functionality. Some terms of the bounds are shown to be necessary, and an unbounded adversary wins the forgery game on the code. | OmuNoProof, Twins, ClientSuites, ClientModels, Quantum/{Omu,Prf}, Uc/Suites, ServerTermsWon |
| Toy schemes with one flaw lose | Each attack uses one rule of a game. There are attacks for the games with a malicious server, also over a permutation and through a trace, for the functionality of JKX18 as transcribed, and for client programs, tokens and hardening. Some run translated code over a broken OPRF, desk.rs and engine.rs among them. | ClientFlaws, ClientPerm, ClientTraced, Uc/Jkx, IndCore, IndShippedGame, TokDesk/CodeRun, Tokens/HostedToy, PwAccountShows |
| Single clauses | Rules of the games, counts and leakage are evaluated on small inputs, in statements that fail if the clause is changed so that a claim says less. Bounds that a claim collects in a record are stated again one by one, and the means over hash functions and permutations are given their values. | ServerClauses, Records, Means, CodeClauses, Quantum/Clauses, Uc/{Clauses,Calls,JkxProtocol,Frugal}, IndShippedPrivate, Tokens/TokControls, Tokens/TokClauses, PwYardPins |
| The claims on the code have content | Three translated functions, which branch, match and index on an argument, are not constant time when that argument is hidden. A BlindEvaluate that computes once gives the same fault-free replies and releases a wrong one (`once_is_code`, `once_releases`). Each suite has one known answer of Evaluate proved for the translated code. | TraceControls, FaultOnce, FaultControls, RefineKat, RefineKatTagged |
| Lemmas and models | The hypotheses of the lemmas on one attempt and on decryption hold together, and the conclusion of the first fails without the condition k + x ≠ 0. Rows of params/bounds.md, the sizes of proofs and the odds of a nonce are tied to terms of the theorems. The notion of zero knowledge, the range of the PRF's ideal world, the quantum model, the sponge and the definitions of SHAKE256 and SHA-256 are tested. | ViewControls, RowTerms, RowSession, ProofNumbers, ZkControls, PrfRange, Quantum/Sanity*, SpongeBroken, Fips202, Tokens/ShaVectors |

The attacks on weakened forms of Sylvanite are proved for the specification, and those in the QROM make classical queries only. Most attacks on client programs, tokens and passwords run on toy schemes. Taken together, the attacks and clauses test only some of the rules of the games. No attack in Lean matches the squared terms of the QROM bounds, nor does any deal with measured time or untranslated code.

### Planted faults and mutation

We plant faults in tools, code and definitions and count the ones that the checks refuse. A refusal shows that a proof depends on what was changed; it does not show that the theorem became false.

| Mutated | Cases | Refused | Accepted |
|---|---|---|---|
| Tools and sources in a toy repository, against tools/gate.sh | 424 | 424 | 0 |
| The Rust in bridge, core, pw and tokens (not reduce, sylvanite, ct, wasm) | 30,969 | 30,432, of which 187 by the translator | 537, of which 51 have the translation of the original; tools/mutate/equivalent gives the reasons for the others |
| Definitions under the claims or in Witness/ | 1,720 of 1,720 | 1,715 | 5 |
| Of these, changes that make a claim say less, against the controls | 768 | 768 | 0 |

*The Rust.* Every function and constant of these crates has a mutant; the operator `?`, local variables and types are never mutated. A proof that exceeds a limit on time or steps counts as broken. The claims do not fix which error some refusals in bridge, pw and tokens give, nor the texts of errors or late erasures, so only tests refuse mutants of these. Traces are not rederived for these mutants. It follows that the accepted ones include changes that only the proofs on traces could refuse, their count is an upper bound on the mutants that no proof refuses, and the mutants offer no evidence about constant time or traces (C3, C13). For these claims, tools/mutate/traces.py plants leaks in the translated code and faults in the generator of traces, derives traces and simulators anew, and requires a named module to fail (results/mutate/traces.tsv).

*The definitions.* Most changes to a definition make a claim stronger and are refused by a broken proof. A change that makes a claim say less can pass the proofs unchanged, or with a small fix to them. Each mutant marked, by reading, as such a change names a *control*, one of the theorems above (for the model of traces, of Proof/Leak/Witness.lean) whose proof must fail. The last row records a mutant as refused only if its control fails, no matter which other proof breaks. The mutants edit 230 of the 604 modules of Spec/ under the claims; the definitions of note 000014 are mutated in that note.

*The tests alone.* The tests must refuse changes of the code without the proofs' help; every change that passes them is accompanied by a written reason. Most give identical results on every input; the rest differ only in speed, on inputs that no caller can produce, or in what another check observes.

| Mutated | Cases | Refused by tests | Passed |
|---|---|---|---|
| The mutants above that break a proof | 30,245 | 29,666 | 579; reasons in tools/mutate/missed |
| The Rust in reduce, sylvanite, ct and wasm ([mutants.toml](mutants.toml)) | 5,216 | 5,044, of which 79 do not end in time | 172; reasons in mutants-survivors.txt |
| Faults written by hand in the hosts and the token client | 183 | 183 | 0 |

Most refusals in the first row come from the cases of tools/cosim, whose results are compared with stored hashes (vectors/cases.txt). Such a test shows only that behaviour changed; co-simulation ties the same cases to the translation, which the theorems concern. A test that does not terminate is counted as a refusal. The second row leaves out mutants that fail to build or that produce the same program, including those in the code of ct for wasm32, Apple systems and targets that need `--cfg sylvanite_unchecked_target`, which these tests do not compile.

### Attacks on the code and its hosts

Each attack in the table falls outside the models of the claims or uses something the claims concede; for each, a test demonstrates the attack or the behaviour it relies on. Each part lists the strongest first. A test given without a path is in code/sylvanite/tests. The final column gives the section of [USE.md](writeup/USE.md) with the details and the rule for a caller.

| Attack | Test | USE |
|---|---|---|
| **The OPRF** | | |
| A bit flip outside the checksum reveals the key or the input (section 5, *Faults*) | flip_in_constant.rs, unchecked.rs | 4 |
| Headers of a response fingerprint a client in Chrome, and connections link requests | code/wasm/js/test/headers.mjs (run by hand) | 7 |
| Known coins expose guessable inputs and void the check slots; browsers, bare targets and restored snapshots have no guard against coins that repeat | repeated_coins.rs | 4 |
| A reused clock reading lets one object use a second burst; a reading far in the future stops the count from renewing | limits.rs (clock) | 3 |
| Secrets remain on alternate signal stacks | signal_stack.rs | 4 |
| On Zen 5 by the clock, and on Ice Lake without SSBD, a dummy check slot can change the time of Blind by up to about a cycle | bench/ct (run by hand) | 4 |
| **Tokens** | | |
| A listed key cannot be withdrawn, so after its theft clients obtain no tokens; an issuer stops all clients with a directory that the publisher refuses | tokens.rs | 5 |
| A clock that ran ahead makes valid tokens `Spent` | limits.rs (clock) | 5 |
| **Hardening** | | |
| While two keys are live, the service distinguishes real names from made-up ones | limits.rs (rotation) | 6 |
| For hours after a password is set, the quota shows a caller that the name has a record: in the count of tries that are answered, and in one try when the table is full or has one place left | limits.rs (charge, full table) | 6 |
| Every answer, including one to a correct password, uses the quota, so third parties can keep an account locked | limits.rs (right passwords) | 6 |
| Four interrupted steps, or four wrong answers, halt all logins at a web server | limits.rs, passwords.rs | 6 |
| A third party enrols a name before its import | limits.rs (name) | 6 |

Other attacks come with a description but no test. Those that exploit the token client's leakage or an account's handle appear in section 5. Those on cached keys, on lost or rolled-back stores, and on tabs and timers are in USE.md, next to the rules that address them (sections 2, 3, 5 and 7).

## 7. Reading and checking

### Running the checks

`./check.sh LEVEL` follows [the form common to all notes](../../tools/check/README.md) and marks each stage PASS, FAIL or SKIP. In quick, one and full, code runs in a fresh copy of the note's files; the record of a run, under results/, lists these and the shared tools. The Dockerfile sets up a machine, builds the tools from tools/pins.toml and runs level full, which requires x86-64 with AVX-512.

| Level | Coverage | Time | Peak memory |
|---|---|---|---|
| quick | pages, hashes of trusted files, lint, parameters, Rust tests and vectors, stored results of the cases of tools/cosim, self-test of the reference code, generated tables, stored records | 30 min | 10 GB |
| one | C1 from source: translation, Lean, replay, comparison with lean/Challenge/ and with Aeneas's output | 30 min | 19 GB |
| full | quick and everything below | a day and a half | 44 GB |
| mutants | changes of the code and of the definitions (section 6) | days | 15 GB a job |
| timing | the timing test on the processor at hand | hours | 1 GB |

The figures are rough, for around 50 cores, and the memory is that of the largest stage; results/check-one.txt and results/check-full.txt have those of each stage. The stages of full can be spread over machines that share the compiled modules, and `ONLY=records ./check.sh quick` refuses the joined record unless all of them have read the same ones. A checker that has accepted an export can be spared a second run on it, in which case the record says so. The full check comprises:

- the proofs: translation, build from source, the [shared checks](../../tools/lean/README.md) on lean/claims.txt and basis.txt, the note's own checks of names, instances and syntax, Comparator, replay, the additional checkers and their tests, outside references;
- the translation: second translation, co-simulation, probes of the library models and of the translation, `do` blocks;
- the code: constant-time tests, sanitizers, fuzzing, reductions, vectors/ against ref/, the outputs in params/evidence that need neither Sage nor fpylll, known answers on aarch64, tests of the browser module in node, headless Chrome and Firefox;
- tests of the checks: planted faults.

sylvanite.pdf is built by writeup/build.sh.

### The lock on the statements

A change of a definition under a claim could make its proof pass. Against this, lean/claims.lock records, claim by claim, a hash of the claim and of our definitions under it, those of note 000014 among them, and lean/pins.lock one that also covers the definitions of Lean, Mathlib and Aeneas. A definition that lean/Challenge/ and Solution both import has no protection other than the locks. The theorems on library models, those of the coverage lists, those of Witness/ and those the documents cite are also pinned. Retranslation ties the translated bodies to the Rust, and tools/Regen.lean ties traces, simulators and the BlindEvaluate opened to faults to them. Only the level full confirms the locks, the line counts and the lists in results/.

### Reading order

The smallest claim comes first in the order below. *Lines* counts the lines of definitions under one claim of the row, including those of note 000014 and leaving out lean/Meta, generated traces and all but a few lines of TCB/ and Spec/Par*.

| # | Files | Lines | Points to check |
|---|---|---|---|
| 1 | Challenge/Hash, Spec/Code/Hashing, Spec/Hash, Spec/Fips202, FIPS 202 in note 000014 | 249 + 819 in Gen/ | the smallest claim: the standard, and the notion of a hash layer |
| 2 | Challenge/Rom, Spec/Final/{Model,Scheme,Server,Client,Claims}, Spec/Reductions | 5,694 + 20,929 in Gen/ | games, counts, bounds and reductions; the honest parties are tied to the code by C2, the rest is not |
| 3 | Challenge/Code, Spec/Code/{ApiDefs,FaultDefs,SumDefs}, TCB/Lib/{Rust,RustIter} | 8,905 + 25,233 in Gen/ | the return value of each call, the faults that are covered, and the semantics of Rust's library |
| 4 | Challenge/{Qrom,Keccak,Live,Simulation}, Spec/Quantum, Spec/Sponge/Claims, Spec/Uc | 7,745 + 20,929 in Gen/ | the oracle models; the functionality compared with that of Jarecki, Krawczyk and Xu (OPAQUE) |
| 5 | Challenge/{Traces,Time}, Spec/Leak, Spec/Traced/Final, Spec/Cost | 10,349 + 21,054 in Gen/ | the contents of a trace; the definition of a step |
| 6 | Challenge/{Clients,Tokens,Hardening}, code/tokens, code/pw | 9,316 + 24,716 in Gen/ | the assumptions built into the games |

The line counts and modules for each claim are in results/reading.md, and the theorems cited by each proof in results/proofs.md. When a short name exists in more than one open namespace, `#check` shows the full name. Some theorems in results/coverage.md belong to no claim, among them those on stored key references, the publisher's stored state, the tests of TLS, status and site, and the rules of holder.rs.
