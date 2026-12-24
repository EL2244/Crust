# The tests of helped Gyre's engine

This file lists the tests in the Lean model of helped Gyre's engine. A test's entry names the step in the design that the test models, the gaps it closes, and a control that fails if the test is left out. The design is written down in [the specification][spec]. [The proof file][proof] has the circuit, the game and the theorem. Lean names are relative to `GyreHelped.Engine`. A name `Helped.x` is shorthand for `GyreHelped.x`.

## Which terms does the model use?

- A *process* is a party's state in one batch or key generation. Its *plan* is the list of steps that it runs, its *view* holds all that it has read, in place of the design's digest, and its *tape* holds its points of random sharings.
- An entry in the game's *log* stands for a MAC. A *sealed* list is a list of points sent under MACs.
- *Luck* is the event that a coin of a check is bad, which the theorem bounds.
- A helper *takes* a dealing, and a signer *takes* a label. The *share* of a lock key has degree $`h`$, and a *level* holds the key at κ′ lanes.
- ρ is the seed of the matrix. This file writes $`r`$ for a fold's coin, which the design and the Lean files also call ρ.

## How should a row be read?

A *control* exhibits, in Lean, what passes or what is revealed when the test is taken out. A *twin* either shows that the step refuses the same move while the test is in place, or is the claim that the test supports. Controls are tagged with one of three kinds.

- *Step*: a copy of a move of the game with the test removed. Those on hand-offs and takes run from a state that an honest run of six helpers reaches.
- *Batch*: a copy of a small batch with one product. Those of the check run on zero tapes, where the true lanes are zero.
- *Identity*: an equation or an example on field elements that shows what the adversary computes. It copies no step, and those on locks leave aside the public test before round 3.

A control goes as far as what passes or is revealed. It does not carry on to the signing key. A test with no control in Lean, or a part of a test with none, is marked "None". The reason given after that mark is an argument and has no proof behind it.

## Which gaps do the tests close?

The *Gaps* column points to the list below. Its items are gaps that open if the design is missing a rule, a test or a term. A bracketed number marks a gap that the model answers not with a test but with an ideal part or a premise. Where the cell is empty, the row closes none of the listed gaps.

1. **Lists of the check.** If no rule tests a helper's own point or the count of points in the lists of coins and of the last opening, the coordinator can pick them.
2. **Points of ρ and t.** A helper's own point and $`h`$ corrupt points always fit degree $`h`$. A helper that tests no more can take a false ρ, and its point of $`\mathbf{t}`$ then gives $`\mathbf{s}_1`$.
3. **Replayed batch names.** Unless a helper tests its own nonce and uses it once, a replayed name repeats ξ.
4. **Senders from outside the batch.** With such senders, two labels on one group may share no honest sender.
5. **The sign in a character test.** Unless the root $`\beta_0`$ or its quadratic character is public and checked, a coordinator that names $`\chi(\beta_0)`$ can flip the borrow, which leaks an inequality on $`c\mathbf{s}_2`$.
6. **Fresh keys of key generation.** If they are not authenticated, a swap of the holders' fresh keys gives $`\mathbf{s}_1`$ in setting B, and replaced messages scale the holders' shares by a known factor, so that true replies open every lock.
7. **Erasure.** Key generation needs a stated order and reach of erasures.
8. **No cap** on the relations of a batch, which the bound on the check counts.
9. **Uncounted tries.** Guessed MACs and repeated nonces need a term, and a take that fails on its MACs must strike the nonce.
10. **An unspecified batch.** The dealing, the masks, the folds and the tables of the character tests need stated rules.
11. **The game and the last message.** The game must say which keys count and under which key a message is signed. A holder in setting B accepts on the MACs of all $`M`$ helpers, and not on $`h + 1`$.
12. **ρ, t and the key's name at a holder in setting B** need a test, since a false $`\mathbf{t}`$ opens every lock on a shifted ψ′.
13. **Late dealings.** If keys and blinds can be taken after the coin of the test of form, a corrupt holder can pass two keys.
14. **Split committees.** Parties of one key generation must not run on different committees.
15. **ρ and t fetched again.** A party must keep them with its lasting state.
16. **The committee's numbers.** A step must refuse $`M = 2h`$, and two lists that differ in setting A.
17. **Copied ciphertexts.** The proof's step on links must follow a ciphertext into another pair or run.

## Names and processes

| Test | Lean name, file | Step of the design | Gaps | Control and twin |
|-|-|-|-|-|
| A helper joins a list of nonces only if its own stands at its place. | `answerWith` at `Move.join`, [Game] | [Algorithm 3][batch], step 2 | 3 | *Step.* `Witness.joinLoose_two`: two processes of one helper join one batch, and driven alike they hold the same tapes (`Witness.held_same`). Twin: `Witness.one_process`. |
| A process joins once. | the same | [Algorithm 3][batch], step 2 | 3 | None in Lean. In the design a second join on the same list runs the batch again on the same streams, so ξ repeats and `Witness.Runs.two_runs_show` applies. In the model a second join renames the batch, so the process hands off outputs of unchecked streams and `Helped.engineCorrect'` fails. With three helpers, one of them corrupt, ξ is then not uniform, and round 2 at one challenge gives $`c\mathbf{s}_1`$. |
| Streams, echoes, coins and labels name the batch: its run, task and nonces. | `Rid`, `Slot`, `Said`, `CoinIn`, `Label`, [Game] | [Hashes and streams][hashes] | 3, (9) | *Identity*, for streams. `Witness.held_same`: equal names and equal deliveries give equal tapes. None for echoes, coins and labels. |
| A helper takes one reply to each round, so each cover masks one message. | `stepPlan` at `Move.shown`, `coversUsed`, [Game] | [Algorithm 3][batch], step 3 | 10 | *Identity.* `Witness.Runs.two_runs_show`: after two replies to round 1 of the key's circuit, two messages under one cover differ by the helper's point of the draw behind a trit of the key. Twin: `Hide.hides_holds`. |
| Steps come in the order of the plan. | `Plan.after`, [Shares]; `stepPlan`, [Game] | [Algorithms 3][batch] and [4][d-check] | 10 | The controls of the echoes below show what an early opening gives. |
| A refused list or reply halts the process. | `Proc.halted` in `stepPlan`, [Game] | [A batch][batch], first refusal | 10 | None. A second try tests only public data and points that the helper sends at that step. |
| A party has one process in a run of key generation. | `answerWith` at `Move.keygen`, [Game] | [Algorithm 5][keygen], one process under a task | | *Step.* `Witness.Runs.keygenLoose_two`: two processes start, on the same tapes, and `Witness.Runs.two_runs_show` applies. Twin: `Witness.Runs.keygen_refused`. In the design fresh seeds would also set the two apart. |
| A helper starts a batch under a key that it kept, with $`\mathbf{A}`$ from its own ρ. | `answerWith` at `Move.start`, `helperKey`, [Game] | [The hand-off][handoff], one kid; [Lasting state][state] | 15 | *Identity.* `Witness.Locks.false_matrix_shows`: under another matrix, the values that a pass opens show $`16(\mathbf{A} - \mathbf{A}')c\mathbf{s}_1`$ under a mask of size at most 144. Twin: `Basic.batches`, by `Reached.basic`. |

## Dealing and masks

These rows are rules of the steps and not tests.

| Rule | Lean name, file | Step of the design | Gaps | Control and twin |
|-|-|-|-|-|
| $`M`$ dealings give $`M - h`$ outputs. | `Deal.extract`, [Deal] | [Dealing][dealing] | 10 | *Identity.* `Witness.Runs.extra_output`: with one output more than honest dealers, a combination of outputs reads corrupt dealings alone. Twin: `Deal.moves`. |
| Streams name the take, the dealer, the receiver and the place. | `Slot`, [Game]; `Deal.place`, [Deal] | [Hashes and streams][hashes] | 10 | None. A value read at two places would mask two messages, as in the row on one reply to a round. |
| A show goes out less a cover. | `stepPlan` at `Move.send`, [Game] | [A batch][batch], shows | 10 | *Identity.* `Witness.Runs.uncovered_shows`: the bare squares and one nonzero point fix the whole sharing. Twin: `Hide.hides_holds`. |
| A kept show has a random mask of its own. | `kept`, [Shares]; `Circuit.keepShow`, [Circuit] | [A batch][batch], shows | 10 | None. Without the mask the show is an opened one, and its lanes are public. Twin: `Hide.hidesKept_holds`. |
| The last fold puts a random chunk at node 0 on each side. | `chunk`, `folds`, [Check] | [The check][d-check], the last fold | 10 | *Identity.* `Witness.Folds.no_chunk_shows`: $`f(r)`$ fixes the data of a fold of one chunk. Twins: `Witness.Folds.off_node_masks`, `Hide.checkHalf`. |
| The degree test and the test of form add a mask or blinds. | `combine`, [Check]; `Key.Forms.shareComb`, `Key.Forms.levelComb`, [KeyCircuit] | [Algorithm 4][d-check], step 4; [Algorithm 5][keygen], step 3 | 10 | *Identity.* `Witness.Folds.no_mask_shows`: the bare combination of one value fixes it. Twins: `Hide.checkHalf`, `Key.absorbs`. |
| A sender's message is its point less a stream to each signer. | `Deal.handoffSent`, [Deal] | [Algorithm 6][handoff] | | *Identity.* `Witness.Handoffs.no_signers_shows`: with no stream the point is bare. Twin: `Helped.handoffPrivate'`. |

## The rounds of a batch

| Test | Lean name, file | Step of the design | Gaps | Control and twin |
|-|-|-|-|-|
| A reply holds lanes for each show of the round. | `stepPlan` at `Move.shown`, [Game]; `Plan.after`, [Shares] | [A batch][batch], exact lengths | 10 | *Batch.* `Witness.Folds.short_reply`: an empty reply leaves the show out of the check, which passes on true answers with the result zero, whatever $`xy + l`$ is. The theorem also shows that the plan stops on that reply. |
| Each helper computes roots, signs and weights from opened lanes. | `Circuit.prepareBy`, `Circuit.charStep`, [Circuit] | [The circuit][d-circuit] | 5 | *Step* of the circuit. `Circuit.control_seen`, `Circuit.digit_out_of_range`: with the borrow's sign flipped, the digits leave $`[0, 16)`$. Twin: `Circuit.digit_in_range`. |
| The forms of the character tests are nonzero and exact. | the forms in `Circuit.prepareBy`, `Circuit.wrapForm`, `Circuit.borrowForm`, [Circuit] | [The circuit][d-circuit], the forms | 10 | *Step* of the model of the circuit's openings. `Helped.Witness.ahead_fails_vanishing`: a form that can vanish shows a hidden bit. None for exactness. Twin: `Circuit.tables`. |
| A lane keeps only candidates that pass the range test. | `Circuit.pickFirst` in `Circuit.prepareBy`, [Circuit] | [The circuit's layout][layout] | | *Identity.* `Witness.Runs.range_needed`: from $`q`$ on, the residue is below 8,191 and its high bits are not the candidate's. Twin: `Helped.aheadRange'`. |
| A lane is void on an opened zero. | `Circuit.Out.void` in `Circuit.prepareBy`, [Circuit] | [The circuit's layout][layout] | | *Identity.* `Witness.Runs.zero_draw`, `Witness.Runs.zero_test`, `Witness.Runs.half_no_bit`: a bit or a character test gives $`1/2`$. None for cubes and range products. Twin: `Circuit.prepares`, for lanes that are not void. |
| A lane is void when its spares run out. | the same | [The circuit's layout][layout] | | *Identity.* `Witness.Runs.range_needed`. Such a lane takes another lane's picks or the first candidates, among them some whose failed range test is public, and round 2 would show inequalities on $`c\mathbf{s}_1`$ or $`c\mathbf{s}_2`$ there. |
| A lane is void on a non-square or a non-cube. | the same | [The batch][rounds], void slots | | None. In a batch that passes, each opened square and cube is true but for luck (`Helped.engineCorrect'`). |
| A batch has at most $`2^{24}`$ shows and sharings, and the check at most $`16^8`$ pairs. | `batch`, `check`, [Check] | [A batch][batch]; [the theorem][theorem] | 8 | None. A larger batch only raises the bound `Setup.eps`. The specification stops at $`2^{28}`$ pairs. |

## Lists and echoes

| Test | Lean name, file | Step of the design | Gaps | Control and twin |
|-|-|-|-|-|
| An opening holds the lists of all $`M`$ helpers, so each helper finds its own. | the type of `Move.lists`, `Opens`, [Game] | [Algorithm 4][d-check], steps 2 and 4; [Algorithm 5][keygen], step 3 | 1 | *Batch.* `Witness.Lists.short_count`: with κ corrupt helpers, if helpers that are left out go on, lists of the corrupt and $`h`$ honest helpers pass any lanes on one view. If each helper must find its own list, the count adds nothing on one view at degree $`D_0`$ (`Witness.Lists.own_listed_true`). |
| Each list has the right length. | `Opens`, first clause, [Game] | the same | 1 | None. The model reads a missing value as zero, which is one more false value for the next two tests. |
| A helper's own list stands as it sent it. | `Opens`, second clause, [Game] | the same | 1 | *Batch.* `OwnPoint.no_own_point`, `OwnPoint.false_show_passes`, `OwnPoint.sound_needs_lists`: with no corrupt helper, lists of zeros pass any lanes. Twins: `OwnPoint.with_own_point`, `OwnPoint.lists_true`. |
| Each column fits its degree. | `Opens`, third clause, [Game] | the same | | *Batch.* `Witness.Lists.no_fit`: κ corrupt lists set the lanes, and all honest helpers pass any lanes on one view. Twin: `OwnPoint.lists_true`. |
| An echo passes only on every honest helper's MAC for the same view. | `stepPlan` at `Move.pass`, [Game] | [Algorithm 4][d-check], step 1 | 1, 10 | The controls of the single echoes follow. The view records each echo and take, which stands for the stage that the design's MAC names; without it the first echo replays as the one after the take. Twins: `Luck.echoBound_sign`, `Luck.echoBound_key`. |
| An echo follows the last round and carries the check's dealing. | `check`, first echo, [Check] | [Algorithm 3][batch], step 4 | 10 | None. Nothing opens before the next echo, whose view holds the same rounds. |
| An echo follows the take of the check's dealing. | `check`, second echo, [Check] | [Algorithm 3][batch], step 4 | 10 | *Identity.* `Witness.two_lists`, `Witness.tape_delivered`: a late take lets the coordinator shift a helper's point after others have opened. Each pick among lists costs one call of the hash. Twin: `Luck.echoBound_sign`. |
| An echo follows each fold's kept values. | `fold`, [Check] | [Algorithm 4][d-check], step 3 | 10 | None. The coin hashes these values, and the echo after the last coin holds them. |
| An echo follows the last coin. | `lastOpen`, first echo, [Check] | [Algorithm 4][d-check], step 3 | 1, 10 | *Identity.* `Witness.two_accepted`: two helpers accept two lists for the coin. `Witness.Runs.two_coins_show`: openings at two coins fix the data of a fold of one chunk. Twin: `Hide.checkHalf`. |
| An echo follows the last opening, and a helper passes only then. | `lastOpen`, last echo, [Check] | [Algorithm 4][d-check], step 5 | 1, 10 | *Batch.* `Witness.Lists.last_echo`: with no corrupt helper, each helper accepts a last list of its own and reaches this echo with any lanes. Twins: `Luck.echoBound_sign`, `OwnPoint.with_own_point`. |

## The check

| Test | Lean name, file | Step of the design | Gaps | Control and twin |
|-|-|-|-|-|
| The check follows the rounds, and a hand-off needs a pass. | `batch`, [Check]; `answerWith` at `Move.handoff`, [Game] | [Algorithm 3][batch], step 5 | 10 | *Batch.* `Witness.Folds.unchecked_any`: the rounds alone end with any lanes. No copy of the hand-off drops the pass. Twin: `Helped.engineCorrect'`. |
| The first coin joins the shows with its powers as weights. | `check`, [Check] | [The check][d-check], joining | 10 | *Batch.* `Witness.Folds.equal_weights`: with one weight for all shows, soundness fails on errors $`1`$ and $`-1`$. Twin: `Witness.Paths.batch_sound`. |
| A coin opens after the values that it tests, and it hashes the view. | `coinPlan`, `fold`, `lastOpen`, [Check]; `Input.hashed`, [Shares]; `stepPlan` at `Move.toss`, [Game] | [Algorithm 4][d-check], steps 2 to 4 | 1, 10 | For a coin that is known before the values: *batch* `Witness.Folds.coin_first`, on the unchanged batch, where lanes chosen from a fold's coin pass a false show (twin `Witness.Paths.batch_sound`), and *identity* `Witness.Folds.relation_after_coin`, where 17 errors cancel (twin `Check.combination`). None if only the coin's list opens early while the hash still reads the values, or if the hash reads the list and not the values. Dealt points enter no view, so only the order guards the degree test's coin. |
| The first coin and each fold's coin open from $`\lceil 16/\kappa \rceil`$ sharings. | `coinShares`, [Check] | [Algorithm 4][d-check], step 2 | 10 | None. The count gives the term $`Q/q^{16}`$ for calls at a coin before it opens. Twin: `Luck.Hide.coinHidden`. |
| A fold takes $`H(K)`$ from the claim. | `fold`, [Check] | [The check][d-check], folds | 10 | *Batch.* `Witness.Folds.free_node`: with $`H(K)`$ kept like the other nodes, soundness fails. The copy rewrites the one fold and reads 16 more masks and covers than the check deals. Twin: `Witness.Paths.batch_sound`. |
| A fold's coin is not a node. | `IsNode` in `fold`, [Check] | [Algorithm 4][d-check], step 3 | 10 | *Identity.* `Witness.Folds.node_shows`: at the nodes 1 to $`K`$ of the last fold, $`f(r)`$ is bare data. None for the other nodes. Twin: `Witness.Folds.off_node_masks`. A uniform coin meets a node with chance at most $`33/q^{16}`$. |
| The last opening has $`f(r) g(r) = H(r)`$. | `lastOpen`, [Check] | [Algorithm 4][d-check], step 4 | 10 | *Batch.* `Witness.Folds.no_lane_test`: soundness fails. Twin: `Witness.Paths.batch_sound`. |
| That test holds in each lane apart. | `lastOpen`, `laneExt`, [Check] | [Algorithm 4][d-check], step 4 | 10 | *Batch.* `Witness.Folds.summed_lanes`: on the sum of the lanes, soundness fails on errors $`1`$ and $`-1`$. Twin: `Witness.Paths.batch_sound`. |
| The degree test covers all random sharings of the program. | `combine` in `lastOpen`, [Check] | [Algorithm 4][d-check], step 4 | 10 | *Batch.* `Witness.Folds.no_degree_test`: helpers pass with any points of a sharing that no show reads. Twin: `Witness.Folds.degree_bound`. In the design's programs only the 16 sharings for the coin of the test of form are unread, and they meet a fit test. None for the others, where $`f`$, $`g`$ and $`H`$ must fit too. |

## Key generation

Both batches of key generation run the lists, echoes and check above, on one lane.

| Test | Lean name, file | Step of the design | Gaps | Control and twin |
|-|-|-|-|-|
| Streams between honest parties are hidden, and MACs are true. This is ideal in the model. | `Table`, `Proc.stream`, `State.said`, [Game] | [Key generation][keygen], pair keys and run keys | (6), (9), (17) | *Identity.* `Witness.Locks.replaced_message`, `Witness.Locks.scaled_key_opens`: with three helpers, one corrupt, a coordinator that makes another helper's streams and last message leaves shares of three times the key less a known part, and shares of that form open the locks on false values. |
| A helper takes all keys and blinds before the first batch, and the coin of the test of form opens after that batch's last echo. | `Key.plan`, [KeyCircuit] | [Algorithm 5][keygen], steps 1 and 3 | 13 | *Identity.* `Witness.after_coin`: a dealing made after the coin passes malformed. Twin: `Witness.before_coin`. |
| A draw of zero takes a spare, and a void first batch stops. | `Key.bits`, `Key.trits`, `Key.rest`, [KeyCircuit] | [Algorithm 5][keygen], step 2 | | *Identity*, for the bits of ρ. `Witness.Runs.zero_draw`, on the same formula. None for trits or for the stop. Twin: `Key.generates`. |
| An echo follows the coin of the test of form. | `Key.formPlan`, [KeyCircuit] | [Algorithm 5][keygen], step 3 | | *Identity.* `Witness.Runs.split_coin_shows`: at two coins the blinds cancel, and a combination of a helper's points of the keys shows; for one dealt value it is the point (`Witness.Runs.one_value_shown`). Twin: `Key.absorbs`. |
| The combinations fit degree $`h`$ and, at each level, $`\kappa' + h - 1`$. | the list in `Key.formPlan`, [KeyCircuit]; `Opens`, [Game] | [Algorithm 5][keygen], step 3 | | *Identity.* `Witness.Lists.misfit_passes_lanes`: points that fit no polynomial of degree $`h`$ pass the lane test at a level of one lane. None for other levels. Twin: `Key.formSound`. |
| Each level takes the share's value at its lanes. | `Key.LaneTest`, [KeyCircuit] | [Algorithm 5][keygen], step 3 | | *Identity.* `Witness.lane_clause`: two values fit both degrees. `Witness.Locks.two_keys_show`: a corrupt holder's lock then shows a linear form in $`c\mathbf{s}_1`$. Twin: `Key.formSound`. |
| ρ and then $`\mathbf{t}`$ open only on the MACs of all $`M`$ helpers on their points, and $`\mathbf{t}`$ uses the helper's own ρ. | `stepPlan` at `Move.sealed`, [Game]; `Key.rest`, [KeyCircuit] | [Algorithm 5][keygen], step 4 | 2 | *Identity.* `Witness.sealed_loose`: one helper accepts a list that misses all other honest points. Twins: `Witness.sealed_unique`, `keyOpened`. |
| These MACs cover the view, so those on ρ bind the test of form. | `Said.sealed`, [Game] | [Algorithm 5][keygen], steps 3 and 4 | | None for this test alone. In the model the second batch's first echo holds the same view, and in the design the last echo binds these lists next. *Identity.* `Witness.Lists.form_split` shows that some echo must follow: each helper accepts combinations of its own, whatever was dealt. |
| Each byte of ρ is below 256. | `Key.rest`, [KeyCircuit] | [Algorithm 5][keygen], step 4 | | None. After a true first batch each byte is a sum of eight bits. |
| The second batch keeps all its shows, in one round. | `Key.products`, [KeyCircuit] | [Algorithm 5][keygen], step 5 | | None in Lean. An opened product of a corrupt holder's key would show Σ. Twin: `hidesProducts`, whose premise is `Hide.checkHalf`. |
| A last echo ends key generation, and a helper keeps its key only then. | `Key.rest`, [KeyCircuit]; `helperKey`, [Game] | [Algorithm 5][keygen], step 6 | (7), 15 | None. Under static corruption, in the model the second batch's last echo holds the same view, and in the design the MACs of step 4 and that batch's echoes already bind what the key's name hashes. The design orders its erasures by this echo. |
| A holder in setting B takes ρ, $`\mathbf{t}`$ and its shares only on the MACs of all $`M`$ helpers for one view. | `answerWith` at `Move.receive`, `Said.toHolder`, `holderKey`, [Game] | [Algorithm 5][keygen], step 6 | 11, 12 | *Identity*, for $`\mathbf{t}`$. `Witness.Locks.scaled_opens` with `Witness.Locks.false_t_differs`: each lock opens on values other than $`V(c)`$. Twin: `keyOpened`. None for ρ, for the shares, for the one view, or for $`M`$ MACs against $`h + 1`$, where a hidden stream masks a replaced message. |
| A holder in setting B deals once and stores once, after it has dealt. | `procStep`, `answerWith` at `Move.receive`, [Game] | [Algorithm 5][keygen], steps 1 and 6 | | None. A second dealing differs from the first by values that the adversary knows. |

## Hand-off and take

| Test | Lean name, file | Step of the design | Gaps | Control and twin |
|-|-|-|-|-|
| A signer tests the rules itself. | `Request.Rules` at `Move.accept`, [Game] | [The hand-off][handoff], the rules | | *Step.* `Witness.no_rules_reached`: it takes a label with no sender, and its share is zero (`Witness.Handoffs.no_senders_share`), so round 2 sums to $`8c\mathbf{s}_1`$. Twin: `Basic.takes`, by `Reached.basic`. |
| A sender tests the rules itself. | `Request.Rules` at `Move.handoff`, [Game] | the same | | *Identity.* `Witness.Handoffs.no_signers_shows`: on a request with no signer its point goes out bare. With corrupt signers alone the adversary knows the streams. Twin: `Helped.handoffPrivate'`. |
| The senders are distinct helpers of the batch. | the type of `Request.senders`, [Game] | the same | 4 | *Step.* `Witness.outside_reached`: one corrupt sender from outside, modelled by lower counts, lets two labels be taken on one group. `Witness.Handoffs.outside_rules` gives the case $`M = 11`$, $`h = 2`$. Twins: `Witness.Handoffs.outside_refused`, `oneLabel`. |
| $`2\lvert H' \rvert \gt M + h`$, for the $`M`$ helpers of the batch. | `Request.Rules`, [Game] | the same | | *Step.* `Witness.two_taken_reached`, from `Witness.Senders.two_taken`: two labels are taken on one group. Twins: `Witness.Senders.senders_meet`, `oneLabel`. |
| $`\lvert H' \rvert \gt D_0 + h + \kappa' - 1`$. | `Request.Rules`, [Game] | the same | | *Identity.* `Witness.Handoffs.few_senders_miss`: some product of a level and a sharing is read wrongly at every lane. Twin: `Helped.handoffCorrect'`. |
| A request names $`T`$ signers. | `Request.Rules`, [Game] | the same | | *Identity.* `Witness.Locks.fewer_signers_open`: at $`T = 2`$ with one corrupt holder, one honest signer alone scales the key by $`-1`$ up to a known part, and its lock opens on false values. Twin: `Helped.lockSum'`. |
| The level is one that the helpers hold. | `Request.Rules`, [Game] | the same | | None, since the model deals nothing at another level. A level that no test tied to the share could carry a second key (`Witness.Locks.two_keys_show`). |
| The groups are some groups of the batch, none twice, and the sender is among the senders. | `Request.Rules`, `answerWith` at `Move.handoff`, [Game] | the same | | None. The model names an attempt by its group, so a repeat is the same attempt, and no signer reads the streams of a helper outside $`H'`$. |
| The label names the batch's own run, and both sides read that run's key. | `Label.rid`, `helperKey`, `holderKey`, [Game] | [The hand-off][handoff], one kid | | *Identity.* `Witness.Locks.false_matrix_shows`, as above. |
| A sender hands off each group once. | `State.spent` at `Move.handoff`, [Game] | [Algorithm 6][handoff] | | *Step.* `Witness.unspent_reached`: the same senders hand off twice, and two labels are taken on one group. Twins: `Witness.Handoffs.spent_refused`, `oneLabel`. |
| The label holds the sender's own copy of $`D`$ and the void flags. | `Label.pub`, `pubOf`, [Game] | [The hand-off][handoff], the label | | *Step.* `Witness.any_pub_reached`: if the MACs leave them out, a signer takes any $`D`$ and flags. Its streams still read them in this copy, so the harm needs streams that leave them out too. Twin: `Witness.Handoffs.taken_pub`. |
| A signer tests the MACs of all senders on the label. | `answerWith` at `Move.accept`, [Game] | [The hand-off][handoff], the signer | | *Step.* `Witness.no_mac_reached`: two labels are taken on one group. *Identity.* `Witness.Handoffs.unsent_shows`: an unsent message hides one value for all lanes, so two lanes give an equation on $`\mathbf{s}_1`$ with no noise, if the two labels share one honest sender alone, as at $`M = 8`$ (`Witness.Handoffs.eight_rules`). At the sizes of the cost tables they share at least $`2\kappa - 1`$ (`Witness.shared_at_sizes`), so one of them lacks as many messages as there are lanes, and the identity has no case there. Twin: `oneLabel`. |
| The take strikes the signer's nonce, which must be its own and live. | `State.nonces` at `Move.accept`, [Game] | [The hand-off][handoff], the signer | 9 | *Step.* `Witness.no_strike_reached`, from `Witness.acceptLoose_two`: a signer takes one label twice, which in the design restores an attempt (`Witness.Locks.twice_shows`). Twins: `Witness.accept_struck`, `Witness.accept_strikes`. None for "its own", or for the strike before the MACs, which are ideal. |
| The holder is a signer of the label and holds the key of a run that counts. | `answerWith` at `Move.accept`, [Game] | [The hand-off][handoff]; [the game][d-game] | 11 | None. No sender uses the streams of a holder outside $`S`$, and rounds 2 and 3 need the key. |

## Signing

| Test | Lean name, file | Step of the design | Gaps | Control and twin |
|-|-|-|-|-|
| A signer starts only on a lane that is not void, of a label that it took. | `answerWith` at `Move.round1`, `Name.pub`, `State.took`, [Game] | [The hand-off][handoff], the signer; [Algorithm 7][signing], step 1 | | The controls of void lanes and of the take above. Twin: `Witness.Runs.void_refused`, for void lanes. |
| Pads are keyed on the attempt, the message and the replies so far. | `Oracle.pad1`, `Oracle.pad2`, `Oracle.pad3`, [Game] | [Signing][signing], the chain | | *Identity.* `Witness.Locks.two_messages`, `Witness.Locks.two_messages_differ`: if pads read neither the message nor the replies, two honest signers on two messages, beside one corrupt holder, open both locks at the mixed challenge $`4c_2 - 3c_1`$ up to a known part. None for one key of the pads alone. Twin: `Helped.layerReduces'`. |
| Rounds 2 and 3 sign the message of the signer's own round 1, and round 3 reads the reply of its own round 2. | `State.msg1`, `State.e2` at `Move.round2` and `Move.round3`, [Game] | [Algorithm 7][signing] | | None in Lean. Without it, round 1 on an approved message opens $`E`$, and rounds 2 and 3 then sign another message. |
| Round 1 is answered once. | `State.msg1` at `Move.round1`, [Game] | [Algorithm 7][signing] | | None. A second answer names a message after $`\mathbf{w}_1`$ opens, which the reduction does not cover. |
| Round 2 is answered once. | `State.e2` at `Move.round2`, [Game] | [Algorithm 7][signing] | | *Identity.* `Witness.Locks.twice_shows`: two openings differ by $`8(c - c')\mathbf{s}_1`$. Twin: `Witness.Runs.round2_refused`. |
| Round 3 is answered once. | `State.v3` at `Move.round3`, [Game] | [Algorithm 7][signing] | | None. A second answer is one more guess at a lock. |
| A signer reads ρ and $`\mathbf{t}`$ from the key that it kept. | `holderKey` at `Move.round2` and `Move.round3`, [Game] | [Lasting state][state] | 12, 15 | *Identity*, for $`\mathbf{t}`$. `Witness.Locks.scaled_opens` with `Witness.Locks.false_t_differs`, as above. None for ρ. Twin: `keyOpened`. |
| Round 3 needs Test to pass on the replies. | `Helped.Passes`, [Attempt], at `Move.round3` | [Algorithm 7][signing], step 3 | | None in Lean. Without Test the mask opens on rejected attempts, which show $`\mathbf{z}`$ and the low bits outside their windows. Twin: `Helped.oneLaw'`. |
| Each signer's lock holds its seed behind its key. | `Helped.Layer.lockOf`, [Layer] | [Algorithm 7][signing], step 3 | | *Identity.* `Helped.Witness.opens_without_keys`: with zero keys the mask opens on any replies. Twin: `Helped.Witness.false_reply_hides`. |
| A key counts once an honest point of ρ has left, a message is signed under a run, and runs and attempts are capped. | `State.born`, `State.Signed`, `game`, [Game] | [The game][d-game] | 11 | None. These are rules of the game and not tests of a party. |

## The committee

In the design a party refuses a committee that breaks the bounds of [the parameters][parameters] or names a key twice. At key generation it also refuses a level outside $`\kappa \le \kappa' \le M - 2h - \kappa + 1`$, where the model admits levels up to $`M - 2h`$. The model takes these as the premise `Setup.Ok` of each claim, or as types.

| Bound | Lean name, file | Gaps | Control and twin |
|-|-|-|-|
| $`M \gt 2h`$, which $`\kappa \ge 1`$ and $`M \gt 2D_0`$ give. | `Geometry.Ok`, [Shares] | (16) | *Identity.* `Witness.Lists.small_committee`: at $`M = 2h`$ a sealed list opens at any value, with all honest points true. Twin: `Witness.sealed_unique`. |
| $`M - h \gt D_0`$. | `Setup.Ok.D₀_lt_honest`, from `Geometry.Ok` | (16) | *Identity.* `Witness.Lists.few_honest`: with at most $`D_0`$ honest helpers a list opens at any value at lane 0. Twin: `OwnPoint.lists_true`. |
| $`M \gt 2D_0`$. | `Geometry.Ok`, [Shares] | (16) | *Identity.* `Witness.Handoffs.product_misread`: $`M`$ points read some product wrongly. The count of senders gives the bound at every take (`Witness.Handoffs.level_bound`). |
| In setting A there is one list of parties. | `Setup.Ok`, `keyDealer`, [Game] | (16) | *Identity.* `Witness.Locks.swapped_places_open`: at $`T = 2`$, one swap with a corrupt party scales the key by $`-2`$ up to a known part, and the lock opens on false values. Twin: `Key.offsetA`. |
| In setting A, $`M = N`$ and $`h = T - 1`$, so $`N \ge 2T - 1`$. In setting B the lists share no party. | `Setup.Ok`, `Role`, [Game] | (16) | None in Lean. With $`h \lt T - 1`$, $`T - 1`$ corrupt parties would hold $`h + 1`$ points of $`\mathbf{s}_1`$. |
| $`\kappa \le \kappa'`$ at each level. | `Setup.Ok`, [Game] | | *Identity.* `Witness.Handoffs.level_misses` with `Witness.Locks.two_keys_show`: at a lane that the level does not cover, the tags read a second key. Twin: `Witness.Handoffs.level_covers`. |
| $`\kappa' + 2h \le M`$ at each level. | `Setup.Ok`, [Game] | (16) | None. The count of senders gives it at every level that a take can use (`Witness.Handoffs.level_bound`). |
| $`T \le N`$. | `Setup.Ok`, [Game] | (16) | None in Lean. In setting B all holders could be corrupt, and they would know every mask. |
| $`\kappa \le h + 1`$, and no level twice. | `Geometry.Ok`, [Shares]; `Setup.Ok`, [Game] | | None. |
| $`M, N \le 1024`$. | the same | | None. It keeps all points distinct modulo $`q`$. The design has $`M \le 128`$. |
| At most $`h`$ helpers and $`T - 1`$ holders are corrupt, with one corrupt set in setting A. | `Setup.Ok`, [Game] | | None. These are the game's bounds on corruption. |
| All parties of all runs hold one committee. | the fixed `Setup`, [Game] | (14) | None. The model has no names of runs to split. |

The claims also assume room for $`2^{60}`$ values in a stream, and lock keys of 3,124 values.

## Where does the model differ from the design's steps?

These differences give the adversary more:

- A failed test of echoes leaves the helper waiting, and a move off its step, a join on a wrong list or a refused hand-off changes nothing.
- Lanes and lists may reach a helper before it has sent, and it may send or echo again.
- There is no caller. The adversary names tasks, and a call of round 1 is the approval of its message.
- A helper may run many batches at once, and the adversary names a stream with a corrupt end when it is first read.
- A short delivery is read as zeros, and a take has no test of the form of the public part.
- A committee may have up to 1,024 helpers and several levels.

These differences leave a part of the design out:

- Digests, names and labels are the values that they hash, so there is no key name and no collision. A label holds its signers and senders as sets, where the design hashes them as lists in any order, so one set in two orders has two labels there and one here.
- The batches of key generation have no nonces of their own, and their echoes and coins read the whole view of the run.
- The task of a signing batch is its number of groups, so the batch's name binds that number. In the design the task is 32 bytes and the caller gives the number apart, so honest helpers may run unlike numbers under one name. Their broadcasts then differ in length and the first echo fails: the length of each round is a fixed multiple of the number of groups and enters the digest, so equal digests at the first echo give equal numbers ([the proof](../../../proofs/gyre-helped.md#5-proof), step 2).
- One committee, with one geometry, and one set of corrupt parties serve all runs, so the hand-off's test of the batch's geometry has no model. No party restarts.
- A signer draws the seed of its lock, where the design derives it from a private seed.

The model inserts an extra test after the strike, checking that the run counts and that the holder has its key. The rule that a void lane takes another lane's picks is borrowed from the crate. Design, crate and Lean model agree in striking a nonce between the rules and the MACs. They disagree in one case. A take whose public part breaks the rules strikes the nonce in the model and does not strike it in the crate. The mismatch does no harm, as no MAC is tested on such a take.

## Which gaps does the model leave open?

- Gaps 6 and 17, and gap 9 but for the strike, concern links, which are ideal here. The model has no fresh keys, no guessed MACs and no repeated nonces.
- Gap 7 concerns erasure, and corruption is static here.
- Gaps 14 and 16 are premises here. The model does not show a party refusing a committee.
- The variants of the design, band opening and the reuse of nonces, are not part of this engine.

## Where are the controls and twins?

| Names | Files |
|-|-|
| `OwnPoint.*`; `Circuit.control_seen` and the digits | [OwnPoint](Witness/OwnPoint.lean); [Circuit](Witness/Circuit.lean) |
| `Witness.Lists.*`, `Witness.Folds.*`, `Witness.Paths.*` | [Lists](Witness/Lists.lean), [Folds](Witness/Folds.lean), [Paths](Witness/Paths.lean) |
| `Witness.Senders.*`, `Witness.Handoffs.*`, names that end in `_reached` | [Senders](Witness/Senders.lean), [Handoffs](Witness/Handoffs.lean), [RunSenders](Witness/RunSenders.lean), [RunHandoffs](Witness/RunHandoffs.lean) |
| `Witness.Locks.*`, `Witness.Runs.*` | [Locks](Witness/Locks.lean), [Runs](Witness/Runs.lean) |
| the other names in `Witness` | [Nonces](Witness/Nonces.lean), [TakeEcho](Witness/TakeEcho.lean), [LastEcho](Witness/LastEcho.lean), [Sealed](Witness/Sealed.lean), [Forms](Witness/Forms.lean), [SendersAtSizes](Witness/SendersAtSizes.lean) |
| `Helped.Witness.*`; names that end in a prime | [Opens](../Witness/Opens.lean), [AheadControl](../Witness/AheadControl.lean); [Main](../Main.lean) |
| the other twins | [Proof](Proof), in the folder or file that bears the name's prefix, with `Basic` in [Steps](Proof/Steps.lean), `Reached.basic` in [Basic](Proof/Basic.lean), `Setup.Ok.D₀_lt_honest` in [PlanMap](Proof/PlanMap.lean), `oneLabel` as `Helped.engineOneLabel'` in [Main](../Main.lean), `hidesProducts` in [Products](Proof/Carry/Key/Products.lean) and `keyOpened` as `Helped.engineKeyOpened'` in [Main](../Main.lean) |

[Shares]: Statement/Shares.lean
[Deal]: Statement/Deal.lean
[Check]: Statement/Check.lean
[Circuit]: Statement/Circuit.lean
[KeyCircuit]: Statement/KeyCircuit.lean
[Game]: Statement/Game.lean
[Attempt]: ../Statement/Attempt.lean
[Layer]: ../Statement/Layer.lean
[spec]: ../../../specs/gyre-helped.md
[parameters]: ../../../specs/gyre-helped.md#1-parameters
[hashes]: ../../../specs/gyre-helped.md#3-hashes-and-streams
[dealing]: ../../../specs/gyre-helped.md#4-dealing
[batch]: ../../../specs/gyre-helped.md#5-a-batch
[d-check]: ../../../specs/gyre-helped.md#6-the-batch-check
[layout]: ../../../specs/gyre-helped.md#7-the-circuit
[keygen]: ../../../specs/gyre-helped.md#8-key-generation
[handoff]: ../../../specs/gyre-helped.md#9-the-hand-off
[signing]: ../../../specs/gyre-helped.md#10-signing
[proof]: ../../../proofs/gyre-helped.md
[d-circuit]: ../../../proofs/gyre-helped.md#1-the-circuit
[state]: ../../../proofs/gyre-helped.md#lasting-state
[rounds]: ../../../proofs/gyre-helped.md#the-batch
[d-game]: ../../../proofs/gyre-helped.md#3-the-game
[theorem]: ../../../proofs/gyre-helped.md#4-the-theorem
