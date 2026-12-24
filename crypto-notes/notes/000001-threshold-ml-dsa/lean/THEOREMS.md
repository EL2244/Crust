# Index of theorems

Each folder below has its own index, in which each row is a theorem that `check.sh` checks: a link to the theorem, a link to the definition that its claim names (none if the theorem states the claim in place), one sentence, and the number of lines of definitions that its statement reaches, doc comments included. Those are the lines to read in order to know what the theorem says. [GUIDE.md](GUIDE.md) is the guide to the main ones. The other top folders of Lean files hold definitions and lemmas that these import.

A full name in a sentence is a name in Lean, and its namespace need not be the path of its file. The files TOPS.txt give the module of each listed theorem.

*Parts* counts the files TOPS.txt under a folder, each of which has a table of its own. A large index leads to one for each subfolder.

| Folder | Design or topic | Theorems | Parts |
|-|-|-|-|
| [`Common`](Common/THEOREMS.md) | [The shared library](GUIDE.md#the-shared-library) | 646 | 27 |
| [`Fips204`](Fips204/THEOREMS.md) | [FIPS 204 on bytes](GUIDE.md#fips-204-on-bytes) | 106 | 5 |
| [`Ml87`](Ml87/THEOREMS.md) | [Nilas](GUIDE.md#nilas), [Glaze](GUIDE.md#glaze) and [Pingo](GUIDE.md#pingo) at ML-DSA-87 | 1168 | 26 |
| [`Quantum`](Quantum/THEOREMS.md) | [Quantum adversaries](GUIDE.md#quantum-adversaries) | 89 | 3 |
| [`Cost`](Cost/THEOREMS.md) | [Counted reductions](GUIDE.md#counted-reductions) | 143 | 1 |
| [`LowerBounds`](LowerBounds/THEOREMS.md) | [Lower bounds](GUIDE.md#lower-bounds) | 1568 | 85 |
| [`AllLive`](AllLive/THEOREMS.md) | [The all-live signer](GUIDE.md#the-all-live-signer) | 39 | 2 |
| [`Whiteout`](Whiteout/THEOREMS.md) | [Whiteout](GUIDE.md#whiteout) | 16 | 1 |
| [`MomentMatching`](MomentMatching/THEOREMS.md) | [Moment-matched rejection](GUIDE.md#moment-matched-rejection) | 11 | 1 |
| [`QuorumLock`](QuorumLock/THEOREMS.md) | [The quorum lock](GUIDE.md#the-quorum-lock) | 29 | 1 |
| [`Obstacles`](Obstacles/THEOREMS.md) | [Obstacles](GUIDE.md#obstacles) | 27 | 2 |
| [`Adaptive`](Adaptive/THEOREMS.md) | [Tools for adaptive corruption](GUIDE.md#tools-for-adaptive-corruption) | 58 | 5 |
| [`Reshare`](Reshare/THEOREMS.md) | [Resharing with erasure](GUIDE.md#resharing-with-erasure) | 46 | 1 |
| [`Resets`](Resets/THEOREMS.md) | [Copies and restored state](GUIDE.md#copies-and-restored-state) | 49 | 2 |
| [`Channels`](Channels/THEOREMS.md) | [Peer links](GUIDE.md#peer-links) | 38 | 1 |
| [`Rime`](Rime/THEOREMS.md) | [Rime](GUIDE.md#rime) | 153 | 7 |
| [`RimeWider`](RimeWider/THEOREMS.md) | [Lemmas for further ideas](GUIDE-graupel.md#lemmas-for-further-ideas) | 5 | 1 |
| [`Glaze`](Glaze/THEOREMS.md) | [Glaze](GUIDE.md#glaze) | 1828 | 58 |
| [`Moulin`](Moulin/THEOREMS.md) | [Moulin: the shared circuit](GUIDE-moulin.md#moulin-the-shared-circuit) | 195 | 21 |
| [`MoulinUnaided`](MoulinUnaided/THEOREMS.md) | [Unaided Moulin](GUIDE-moulin.md#unaided-moulin) | 659 | 59 |
| [`MoulinMajority`](MoulinMajority/THEOREMS.md) | [Majority Moulin](GUIDE-moulin.md#majority-moulin) | 1266 | 112 |
| [`MoulinHelped`](MoulinHelped/THEOREMS.md) | [Helped Moulin](GUIDE-moulin.md#helped-moulin) | 770 | 62 |
| [`MoulinTracked`](MoulinTracked/THEOREMS.md) | [Tracked Moulin](GUIDE-moulin.md#tracked-moulin) | 35 | 2 |
| [`Graupel`](Graupel/THEOREMS.md) | [Graupel](GUIDE-graupel.md#graupel) | 1463 | 88 |
| [`Gyre`](Gyre/THEOREMS.md) | [Majority Gyre](GUIDE-moulin.md#majority-gyre), [Gyre on a log](GUIDE-moulin.md#gyre-on-a-log) | 1098 | 45 |
| [`GyreHelped`](GyreHelped/THEOREMS.md) | [Other signers with a wrapped response](GUIDE-moulin.md#other-signers-with-a-wrapped-response) | 349 | 2 |
| [`Nunatak`](Nunatak/THEOREMS.md) | [Other signers with a wrapped response](GUIDE-moulin.md#other-signers-with-a-wrapped-response) | 514 | 15 |
| [`ShortLived`](ShortLived/THEOREMS.md) | [Short-lived keys: the shared core](GUIDE.md#short-lived-keys-the-shared-core) | 45 | 2 |
| [`Nilas`](Nilas/THEOREMS.md) | [Nilas](GUIDE.md#nilas) | 148 | 4 |
| [`NilasRoot`](NilasRoot/THEOREMS.md) | [Nilas under a root key](GUIDE.md#nilas-under-a-root-key) | 77 | 3 |
| [`Flurry`](Flurry/THEOREMS.md) | [Flurry](GUIDE.md#flurry) | 87 | 3 |
| [`RangeKeys`](RangeKeys/THEOREMS.md) | [Range keys](GUIDE.md#range-keys) | 184 | 3 |
| [`Digest`](Digest/THEOREMS.md) | [The extractable digest](GUIDE.md#the-extractable-digest) | 30 | 1 |
| [`Aggregate`](Aggregate/THEOREMS.md) | [Moraine: the aggregates](GUIDE.md#moraine-the-aggregates) | 656 | 9 |
| [`Consensus`](Consensus/THEOREMS.md) | [Lists of votes on a chain](GUIDE.md#lists-of-votes-on-a-chain) | 192 | 7 |
| [`Freshet`](Freshet/THEOREMS.md) | [Freshet](GUIDE.md#freshet) | 134 | 4 |
| [`Seed`](Seed/THEOREMS.md) | [Varve](GUIDE.md#varve) | 266 | 5 |
| [`Block`](Block/THEOREMS.md) | [Lemmas for further ideas](GUIDE-graupel.md#lemmas-for-further-ideas) | 340 | 33 |
| [`CorrelatedParts`](CorrelatedParts/THEOREMS.md) | [Lemmas for further ideas](GUIDE-graupel.md#lemmas-for-further-ideas) | 32 | 1 |
| [`DealtWrap`](DealtWrap/THEOREMS.md) | [Other signers with a wrapped response](GUIDE-moulin.md#other-signers-with-a-wrapped-response) | 73 | 3 |
| [`EarnedProperties`](EarnedProperties/THEOREMS.md) | [Rime with earned responses](GUIDE.md#rime-with-earned-responses) | 35 | 3 |
| [`EarnedNearer`](EarnedNearer/THEOREMS.md) | [Rime with earned responses](GUIDE.md#rime-with-earned-responses) | 12 | 2 |
| [`Enrol`](Enrol/THEOREMS.md) | [Lemmas for further ideas](GUIDE-graupel.md#lemmas-for-further-ideas) | 42 | 1 |
| [`ExactSeeds`](ExactSeeds/THEOREMS.md) | [Yedoma](GUIDE-moulin.md#yedoma) | 1157 | 12 |
| [`HelpedWhiteout`](HelpedWhiteout/THEOREMS.md) | [Helped Whiteout](GUIDE-moulin.md#helped-whiteout) | 33 | 2 |
| [`HelpersCores`](HelpersCores/THEOREMS.md) | [Other signers with a wrapped response](GUIDE-moulin.md#other-signers-with-a-wrapped-response) | 53 | 3 |
| [`JointTest`](JointTest/THEOREMS.md) | [Glaze](GUIDE.md#glaze) | 35 | 3 |
| [`KeyMoves`](KeyMoves/THEOREMS.md) | [Frazil](GUIDE-moulin.md#frazil) | 98 | 4 |
| [`LargeFew`](LargeFew/THEOREMS.md) | [Frazil](GUIDE-moulin.md#frazil) | 64 | 3 |
| [`LargeRobust`](LargeRobust/THEOREMS.md) | [Frazil](GUIDE-moulin.md#frazil) | 56 | 2 |
| [`LargeTables`](LargeTables/THEOREMS.md) | [Frazil](GUIDE-moulin.md#frazil) | 121 | 2 |
| [`LastingTransfers`](LastingTransfers/THEOREMS.md) | [Lemmas for further ideas](GUIDE-graupel.md#lemmas-for-further-ideas) | 44 | 1 |
| [`LateApproval`](LateApproval/THEOREMS.md) | [Frazil after a late approval](GUIDE-moulin.md#frazil-after-a-late-approval) | 98 | 3 |
| [`MirroredPick`](MirroredPick/THEOREMS.md) | [Lemmas for further ideas](GUIDE-graupel.md#lemmas-for-further-ideas) | 46 | 1 |
| [`MoulinCores`](MoulinCores/THEOREMS.md) | [Serac](GUIDE-moulin.md#serac) | 437 | 3 |
| [`MoulinTables`](MoulinTables/THEOREMS.md) | [Frazil](GUIDE-moulin.md#frazil) | 450 | 3 |
| [`NunatakCores`](NunatakCores/THEOREMS.md) | [Other signers with a wrapped response](GUIDE-moulin.md#other-signers-with-a-wrapped-response) | 106 | 4 |
| [`Ogive`](Ogive/THEOREMS.md) | [Ogive](GUIDE.md#ogive) | 102 | 3 |
| [`OutsideTables`](OutsideTables/THEOREMS.md) | [Frazil for outside signers](GUIDE-moulin.md#frazil-for-outside-signers) | 148 | 3 |
| [`Packed`](Packed/THEOREMS.md) | [Lemmas for further ideas](GUIDE-graupel.md#lemmas-for-further-ideas) | 35 | 1 |
| [`PackedAdder`](PackedAdder/THEOREMS.md) | [Lemmas for further ideas](GUIDE-graupel.md#lemmas-for-further-ideas) | 39 | 1 |
| [`PackedResponses`](PackedResponses/THEOREMS.md) | [Lemmas for further ideas](GUIDE-graupel.md#lemmas-for-further-ideas) | 40 | 1 |
| [`Pick`](Pick/THEOREMS.md) | [Glaze](GUIDE.md#glaze) | 10 | 1 |
| [`Pingo`](Pingo/THEOREMS.md) | [Pingo](GUIDE.md#pingo) | 870 | 20 |
| [`RimeCapped`](RimeCapped/THEOREMS.md) | [Rime under two counts](GUIDE.md#rime-under-two-counts) | 178 | 15 |
| [`RimeEarned`](RimeEarned/THEOREMS.md) | [Rime with earned responses](GUIDE.md#rime-with-earned-responses) | 39 | 4 |
| [`RimeForced`](RimeForced/THEOREMS.md) | [Lemmas for further ideas](GUIDE-graupel.md#lemmas-for-further-ideas) | 18 | 1 |
| [`RobustTables`](RobustTables/THEOREMS.md) | [Frazil](GUIDE-moulin.md#frazil) | 433 | 2 |
| [`RobustTools`](RobustTools/THEOREMS.md) | [Lemmas for further ideas](GUIDE-graupel.md#lemmas-for-further-ideas) | 156 | 1 |
| [`RoomLocal`](RoomLocal/THEOREMS.md) | [Lemmas for further ideas](GUIDE-graupel.md#lemmas-for-further-ideas) | 26 | 2 |
| [`SeedEngine`](SeedEngine/THEOREMS.md) | [One engine for shared bits](GUIDE-moulin.md#one-engine-for-shared-bits) | 805 | 3 |
| [`StagedHelpers`](StagedHelpers/THEOREMS.md) | [Other signers with a wrapped response](GUIDE-moulin.md#other-signers-with-a-wrapped-response) | 20 | 1 |
| [`Stateless`](Stateless/THEOREMS.md) | [Other signers with a wrapped response](GUIDE-moulin.md#other-signers-with-a-wrapped-response) | 67 | 5 |
| [`WiderHalves`](WiderHalves/THEOREMS.md) | [Lemmas for further ideas](GUIDE-graupel.md#lemmas-for-further-ideas) | 12 | 1 |
| [`Wrapped`](Wrapped/THEOREMS.md) | [Other signers with a wrapped response](GUIDE-moulin.md#other-signers-with-a-wrapped-response) | 12 | 1 |
| [`ties`](ties/THEOREMS.md) | [Ties from Rust to the models](TIES.md) | 2955 | 167 |
