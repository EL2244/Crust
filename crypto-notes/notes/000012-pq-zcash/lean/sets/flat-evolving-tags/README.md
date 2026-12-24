# Flat evolving tags: the double-spend argument in Lean

[FlatTagsNoDoubleSpend.lean](FlatTagsNoDoubleSpend.lean) proves the core of Theorem 1 of [flat evolving tags](../../../notes/sets/flat-evolving-tags.md) for a validator that prunes, and the arithmetic of catching up and healing.

The model has one chain, with the page's clock, positions and pointers, unit and pair tiles, checkpoints and catch-up chains. Hashes and proofs are ideal: a note is its key, a key belongs to one leaf as in Lemma 5(a), a tile is a set of tags, and each accepted statement has a witness. Tags are an arbitrary function of key and epoch, so they may collide. The rules are a little more permissive than the page's. Either kind of read may stand in a part or in a catch-up proof, in any number, and an anchor may be any earlier height. Reorganizations, Merkle paths, schedule identifiers, signatures, blocking, privacy and probabilities are outside the model.

All names are in the namespace `FlatEvolvingTags`. `lag` is $\Lambda$, and `fin t` is the finalized height $\Phi$ when block $t$ is applied, which may be any height below $t$.

## No double spend

The main theorem is `nds`: if $\Lambda\le E$, then on a ledger that satisfies `Valid`, two spends under one key are the same event. The validator searches a set, and builds a tile from a set or a log, only while it holds it under the rule of section 4. In the table, `spend_facts` also assumes `Valid`, `holds_unit` assumes $\Lambda\le E$, and `reads_clear`, `port_clear`, `walk_clear` and `spent_created` assume that and `Valid`.

| Theorem | What it says |
|-|-|
| `cut_spec`, `spend_facts` | The facts on the clock from Lemma 1 |
| `holds_search`, `holds_unit`, `holds_pair` | What C4 searches and C5 builds from is still held (the first claim of Lemma 6, for blocks that are applied) |
| `reads_clear`, `port_clear`, `walk_clear` | No spend of the note has a position that reads, a catch-up chain or a slot's whole walk have passed (Lemmas 2 and 5) |
| `spent_created` | A spent note was created in an earlier block |
| `unit_reads`, `pair_reads` | The numbers of reads in Theorem 2, for a note whose tags are in no tile below the frontier |

Two chains use the default $E$, $K$ and $\phi$. In `witness`, with $\Lambda=1{,}024$, one note is spent at once. Another gets a checkpoint, and is spent seven epochs after its creation through two pair reads in a catch-up chain and three unit reads. In `lag_bound_needed`, with $\Lambda=4{,}224$, a set is dropped before its tile is built and a note is spent twice.

## Healing

These theorems are the arithmetic of Lemma 7. They compare epochs and heights, and say nothing of what tags reveal.

| Theorem | Part | What it says |
|-|-|-|
| `lookup_not_shown` | (a) | An epoch looked up under W2 is not shown by a version handed out at a tip of at least $v-\delta$ |
| `expired_at_lookup` | (b) | Once W3 allows a lookup at tip $v$, the version is valid only below $v-a-\Lambda$ |
| `share_iff` | (c) | Two versions show a common epoch exactly if their expiries differ by at most one |
| `heal_gap` | (d) | After an anchor of at least $\Lambda$, the next one that W3 allows is $\mathrm{st}(x+1)+\Lambda$, more than $E$ and at most $2E$ blocks later |
| `restore_bound` | (e) | If $\delta\le\Lambda+a$, a version handed out at a tip of at most $v+\delta$ expires by epoch $e(v)+1$ |
