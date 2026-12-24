# Toy models of the last step of the privacy theorems

These programs accompany [The last step of two ledger privacy theorems](../../../notes/zero-knowledge/privacy-theorem-last-step.md). Most of them run two worlds side by side on *scripts*, which are sequences of moves, and look for a *fault*: a move at which the worlds differ before a stop. Stops are made common on purpose, by short digests or by giving the attacker lucky guesses. A *control* run removes one stop or rule, to see whether faults then appear.

`bash run.sh` writes every `.out` file in about ten minutes, and needs only Python.

| Program | What it compares |
| --- | --- |
| `bytes_simulated.py` | Logged design, carriers only: a world that simulates each proof when it is made, against the functionality with a simulator that waits until the proof is told |
| `bytes_unprogrammed.py` | The same carriers with nothing programmed, and with provers that can run out of nonces. With the option `A`, which reads all stops on the real world's own calls, it tests Theorem I(0), and without it the event E of Lemma 8 |
| `flat_inputless.py` | Flat design: the last game against the ideal world, on common tables. Its plans have no inputs, so nothing is spent |
| `flat_spends.py` | The same, with spends |
| `flat_tables.py` | A second model of the flat design, on random scripts |
| `flat_directed.py` | That model on hand-written scripts, each aimed at one stop or rule |
| `anchor_index.py` | The rule on anchors for upgrades that change timing (Section I.7): the epoch index under which a block cites an anchor, against the index in that anchor's header |

The symbolic models of both designs are in [game-model](../../systems/logged-design/game-model) (`bash run.sh privacy` and `bash run.sh flat` there).

Sizes are tiny, hashes are ideal, there are no real proofs, and each program follows only part of the page's model. Two controls on random scripts find no fault at the sizes run: `tiea` in `flat_spends.out` and `early` in `flat_tables.out`.

## Options of the logged toys

With `luck`, the attacker sometimes guesses an object that it was never told. With `short`, links and labels have 8 bits in place of 10. The output counts the stop Collision on links and on labels separately. The other options are controls. Only `bytes_unprogrammed.py` takes `short` and `toldclash`, and only `bytes_simulated.py` takes the other controls.

| Control | What it changes |
| --- | --- |
| `stubs` | A taken bundle maps back to a release by its stubs alone, without its core |
| `nofail` | The simulator does not set the points of failed tries |
| `noamb` | Unequal merge proofs with equal slots do not make a Unite loud |
| `nolink`, `noname` | A collision of links, or of labels, is no stop |
| `nostale` | Stale is no stop |
| `toldclash` | Collisions are tested only among told calls |

## Names in the flat toys

The programs split the stops of Section II.1 more finely than the page does. The controls in `run.sh` remove a test by naming it, and `none` removes nothing.

| In the code | On the page |
| --- | --- |
| `stray`, `name`, `names`, `a`, `cm` | Stray: a version shows a term or its name |
| `dev`, `departs` | Stray: a version departs from its plan |
| `rep`, `repeat` | Stray: something repeats on a chain |
| `tie`, `tiea` | Meet, on terms; `tiea` is the case of two plans with one name |
| `owner` | Meet, on an open owner field |
| `clash` | Collision |
| `blind`, `blindpk`, `unnamed` | Blind; `unnamed` is its second test, when an account is named |
| `early` | New |
| `pk`, `RepNk` | Repeat, on nullifier keys and their hashes |
| `keep` | Not a stop: the rule that a commitment keeps the tuple of its first credit |
