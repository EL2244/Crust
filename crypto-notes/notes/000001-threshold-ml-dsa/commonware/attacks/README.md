# chain-attacks

The attacks in this crate target the crates of this workspace and go through the calls of the crates under attack. Where an attack needs them, it uses real ML-DSA-65 and Commonware's unmodified engines. Each attack is played twice: once with all rules in place, and once with either one rule removed or an event outside the model. Further reading: [old keys, committees and clients](../../security/chain-clients.md), [the list of attacks](../../security/attacks.md) and the limits of each specification.

## Adversary model

The honest parties execute the calls of the crates. The adversary controls scheduling on the network and has read access to messages, public values, corrupt parties' secrets and anything a test names explicitly, such as a disk. The header of every file marks which parts are ideal.

Rules are removed by variants: a variant edits a few lines in a copy of the crate. There is no switch in any crate that turns a rule off.

## Running the tests

The first command is issued from the parent folder of this workspace and runs all tests as built. The second is run from `code`. For each variant whose name matches the pattern after `--only` (all variants if the option is left out), it runs the tests both with the change and without it, and diffs the lines they print against `variants/NAME.out`.

    bash code/check.sh -C commonware chain-attacks
    python3 tools/variants.py ../commonware/attacks --only '^votes-'

## Tests

| Tests | Crate | What is played | Variants |
|-|-|-|-|
| votes_faults | scheme | faults in a signer that is asked again: the key shows without the check, the comparison or the memory, and after a restart under a lasting fault in the nonce | `votes-un*` |
| votes_blame | scheme | honest members blocked or named through hedged votes, unchecked lists and stolen link keys | `votes-unremembered-hedged` |
| votes_restores | scheme | old disks, lost journals and second processes: double votes, and forks beside f cheaters | |
| votes_clients | core, scheme | false turns and headers from late, copied and planted keys; services that sign for others | `votes-turn-*`, `votes-few-attestations`, `votes-no-index` |
| epochs/old_keys, turns | epochs | keys read after their term, skipped and rival turns, misled members | `epochs-*` |
| epochs/posts, members | epochs | copied, late, dropped and replayed posts; changes of the committee | `epochs-*` |
| epochs/restores | epochs | stores that are cut, lost or put back | `epochs-no-rule-on-restarts` |
| relay, relay_spare | relay | lists held back by false offers and spare lists, lists drawn by cheaters, false blame | `relay-*` |
| relay_limits, relay_repeats | relay | repeats in a stall, free answers, the queue of a paced holder, a second stop, marks on honest holders | `relay-order`, `relay-repeats` |
| relay_draws | relay | lists drawn at no price in all views, saved credit and saved asks, the longest wait, rounds started by false lists | |
| relay_moving | relay | a validator kept from each list while the chain moves on: false offers ahead of time, slots put off, rising reach, later asks at a holder's places | `relay-turns`, `relay-oldest` |
| relay_chain | relay | a chain beside cheaters: leaders that are not heard, leaders kept out of their views, a notarization that one validator never gets | `relay-shown`, `relay-turns-chain` |
| seeded | seeded | a false side half, places with a blank key, one identity key on two chains | `seeded-blank` |
| prepared_streams | prepared | losses, slow links, marks, and a digest that is used again | |
| prepared_seeds | prepared | seeds taken by height; disks that are read once | |
| side, side_root | side | false cards from old or current keys; thefts and delays at the root | `side-*` |
| handshake_order, links_peers | handshake, links | early signatures, renamed peers and repeated coins | `handshake-order`, `links-*` |
| freshet_chain, freshet_tries, freshet_pull | locked | retired sessions, barred leaders, false cards, journals that are set back, early invitations | `freshet-*` |

## Layout

The tests sit in `tests/`. Each crate under attack, core and scheme aside, has one feature (`terms` for epochs, `links` for handshake and links), and these features are all enabled by default. The call for printing a result and checking it lives in `src/lib.rs`. `build.rs` arranges the file of streams owned by [prepared](../prepared), whose calls are private. `outcomes/` collects the lines the tests print on Freshet, and the lines from the tests `relay`, `relay_chain`, `relay_draws`, `relay_limits`, `relay_moving` and `relay_spare`.

The rules that no crate can drop have Python models in [code/calc/security](../../code/calc/security): `attacks-lists-terms-*` and `attacks-prepared-votes-that-wait`.

## Verification

None of this crate is tied to Lean. For the game on lists, the controls are [theorems](../../lean/Consensus/Witness/Control.lean).

## Limitations

An attack that fails shows only that this attack fails. Most tests are played on the deterministic runtime among 4 to 10 members, and most of the relay tests on a toy engine.
