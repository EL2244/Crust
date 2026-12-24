# code/reduce

This crate contains the reductions for forgery, POPRF security and password guessing, written as Rust programs so that their running time can be proved; they are the timed reductions of the claim `time`. Like the library, they are translated to Lean, yet they are not part of it. Coins are supplied as slices of uniform words. Each `words*` function works out how many words a call reads. Calls to the hash pass through the core's hash functions and get their answers from a table that simulates the hash function (table.rs).

Each reduction builds a key from its challenge, simulates the server towards a forger with that key, and reports whether the forger won. The three reductions for one-more unforgeability, two against Module-LWE and one against the PRF, are implemented by `omu::step` as one state machine; act.rs defines its actions. The machine makes the calls below phase by phase, run by the driver in lean/Sylvanite/Spec/Cost/Drive.lean.

| Step | Calls |
|---|---|
| Key from the challenge | keys::key_b (column i of B), key_uv (column i of U, V), key_prf (uniform key) |
| Failed KeyGen attempts | up to 256 times: table::mark, then publish::try_key on HW words (the words of a digest), with is_public routing strings to the public table or to table::private; if it succeeds, table::undo and continue; after the 256th failure, output false |
| Public key | publish::publish on five lists of coins (output false on None), table::put for each entry, serve::begin |
| Hash query | table::hash, serve::hashed |
| Blind evaluation | serve::open (refuse on None), the symbol oracle at each point, serve::close |
| Test of an output | serve::probe (false on None), the symbol oracle, serve::judge |
| Forgery | serve::tally; then, for each pair, enter and, while ok, the test of the pair; finally full |
| Symbol oracle | the PRF challenger, or keys::symbol with k0 |
| Call to Keccak-f (permutation model) | sponge::probe; if Loose (a uniform answer), 25 words and record; if Extend (the input extends a path of the sponge), the hash of the message or 17 words, 8 words, and extend |
| Call to its inverse | sponge::back; if None, 25 words and record |

Four layers separate the adversary from `omu::step`: forger (builds, with dummy clients, a forger from any adversary of the server games), victim (the victim of password guessing), guess (reduces many keys to one) and cache (deals with repeated requests). The layers' messages are defined in layer.rs; Spec/Cost/Layer.lean defines their driver. The reductions can be run against toy adversaries with tools/reduce-run.
