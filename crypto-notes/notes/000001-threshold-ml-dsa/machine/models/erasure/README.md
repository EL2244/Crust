# Erasure of old shares in majority Moulin

This folder provides a transition system, written in Lean, for rules 2 and 3 of [section 11 of majority Moulin](../../../specs/moulin-majority.md#11-resharing), the rules under which a party erases an old share after a resharing. The adversary decides the order of all steps, among them crashes, cut writes, damage, give-ups and the corruption of single places (a place being one machine in one committee). [The proof file](../../../proofs/moulin-majority-rules.md#3-old-shares-the-model) sets out the premises and claims and lists [how the model differs from the text](../../../proofs/moulin-majority-rules.md#6-how-the-models-differ-from-the-text).

## Definitions

[LcModel](lean/LcModel.lean) defines the setting, the switches that select among readings of the text, and the guard and effect of each step. The theorems fix the reading `Opts.Primary`. The predicates `whole` and `stands` are defined in [LcMain](lean/LcMain.lean#L39).

| In Lean | In the proof file |
|-|-|
| `whole` | the sharing is kept |
| `cap`, `cnt`, `adv` | the place yields, counts, is corrupted |
| `res`, `recd` | remains of a cut write, record |
| `kf` | a valid key file exists |
| `prot` | a key under the premises |
| `npc` | 3 after the write, 4 after the echo, 5 after the mark |

The model allows a cut write to leave remains but no share. Retiring wipes such remains whether or not a share stands (`eraseShare`), and a give-up that finds no share removes them with the keys (`clearRes`). Disks that lose a share call for three more clauses: `gEnd` and `rEnd` on, `recGo` off.

## Theorems

| Lean | Claim |
|-|-|
| [`captured_counted`, `captured_le_f`](lean/LcMain.lean) | Theorem 4: each place that yields a secret counts, so at most $`f`$ places of a fit committee yield |
| [`whole_stands`, `erase_needs_newer`, `whole_has_holders`](lean/LcMain.lean), [`keys_stay`, `highest_file`](lean/Controls.lean) | Theorem 5: erasure waits for a later sharing |
| [`record_test_idle`](lean/Controls.lean) | the test of the record at a write serves only disks that lose a share |

[Handover](lean/Witness/Handover.lean) provides witnesses in the form of full moves at the sizes of majority and of helped Moulin, and [Handover25](lean/Witness/Handover25.lean) adds one at 17 of 25 (`Ex25.full_move`, in a setting shown by `Ex25.wf` to satisfy the premises): the key file exists, the new sharing stands with 17 honest holders, the 17 honest old places have erased and yield nothing to a later read, and eight places in each committee yield. [Controls](lean/Controls.lean) gives nine schedules under which a claim fails as soon as a clause is dropped. The kernel evaluates them all. [Steps](lean/Witness/Steps.lean) states what single steps change and when they can be taken, so that the model cannot lose runs unnoticed.

## Build

Apart from Lean 4.34.1 and its core library, the files have no dependencies. [Check](lean/Check.lean) enumerates the theorems. `./check.sh build WORK models/erasure` in [machine/](../../README.md#checking) builds them.
