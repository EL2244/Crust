# Nunatak on oblivious transfer: the duties of hosts in a deal

When a key is dealt in [Nunatak on oblivious transfer](../ideas/test-opened/nunatak-ot.md), the hosts of the dealer and of the holders are responsible for certain steps, and these are collected below. This page accompanies [the specification](../specs/nunatak-ot.md) and is meant for implementers of hosts that conform to it. Table 1a follows a holder's host from the drawing of its own key to the approval of a release, passing through the taking, reporting, loading and removal of the record of a deal. Table 1b is for the steps of the dealer and of a party that takes the key, and Table 1c for those of both ends when the dealer also deals sessions. A holder's host stores counts of set-ups, batches and attempts under each key and holds each below a fraction $`1/N`$ of its cap, given that the signer keeps no such count. A sketch shows that the premise on deals of section 1 holds for keys issued under these steps, and section 3 plays out what each dropped rule surrenders.

*Words.* The *host* is the machine or program, with its store and all processes on that store, that runs a party.

## 1. Setting

As in the specification, a *link* carries the *parts* from one signer to one other.

The premises below are left to the caller by the specification, and a key that signs on the engine rests on them. The join tests the range of the counts and the place against the share. No step of the signer tests (P1), the freshness of draws, the cap on deals, the single record for a $`\mathit{tr}`$ or the single dealing.

- (P1) *Links.* A part between two honest signers hides everything but its length. **It reaches its receiver unchanged and under its sender's place, only in the set-up or the batch with this number of the session with the sender's name, and only in the round for which it was made, counted once through a batch and both its runs.** In every other case it is missing and is read as empty, and nothing else arrives there. The link at a place ends at the party to whom this deal gave the number that the set names there.
- (P2) *Draws.* The value and the seed of a set-up and the seeds of the dealer are uniform, fresh and independent, and these seeds are secret.
- (P3) *The deal.* The dealer is honest and makes at most $`G`$ deals, dropped ones included. A deal is one split and one dealing of *stored MACs* on all $`N`$ shares: those of [step 7 of a batch](nunatak-ot.md#2-the-engine), on the share and a uniform pad, with uniform keys and a uniform $`\Delta \in \mathbb{F}_{q^9}`$ of its own for each ordered pair. An honest party holds no other record under the $`\mathit{tr}`$ of a deal. It holds share, stored MACs, public key and $`\mathbf{t}_0`$ as dealt, or nothing, and its store is whole. Nothing else of a deal shows. The key serves no dealt session and no other form.
- (P4) *The host* copies no object, gives a set-up the place of its own party, joins a batch only on counts $`N_1, N_2 \ge 1`$ with $`N_1N_2 \le 512`$, and approves messages itself.

## 2. Table of inputs

**Host duties.** None of the signer's calls stores a record, carries a string or a part, or counts reports. Tables 1a to 1c list these steps from sections 3 and 6 of the specification, in [the readings of such tables](../specs/definitions.md#descriptions-inputs-and-parameter-sets). For a dealt key they take the place of the row *outsider* in [Table A of the main proof](nunatak-ot.md#6-tables-of-inputs). The *terms* of a deal consist of the list (the holders' public keys, one for each, in the order of their numbers), $`T`$, $`N`$, the form, the *source* (the engine, or a dealer that deals sessions) and a name for the use of the key. A *string* bundles the terms, the number, the share, the stored MACs, the public key and $`\mathbf{t}_0`$, and a *record* is a string in storage along with its dealer. A deal, named by its $`\mathit{tr}`$, is *open* until its dealer stores a drop or the mark. Strings, parts, reports and refusals travel by [the rule on links of a dealer](../specs/definitions.md#dealt-and-imported-keys), which also fixes handings and the note on a backup; any of them may arrive late or more than once. Erasures follow [the rule on erasure](../specs/definitions.md#erasure). The key of a holder in the list counts as its share. A *link that repeats* is a private, authentic link from a dealer of sessions to a holder that can deliver one message more than once (Table 1c); on it too the dealer sends each part once. A *word*, here, is a command that an operator or an application issues to its own host, not a message on a link. Each write to a deal or a record recomputes its hash, and a deal whose hash fails rests; this supersedes the drop in the definitions. A host's acts do not overlap one another. A message that fails a test is dropped and has no effect, unless the row specifies more. A handing ends with its first string, whose bytes the host erases unless it stores them; an empty string that finds no record does not end it. No step erases a share in response to a message, and there is no judge.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| draw its key | coins | trusted | secret and new; stored before the public key leaves |
| each count | cap | trusted | a setting of its build, for $`T`$, $`N`$ and the form; for attempts within [the cap of the proof](nunatak-ot.md#1-the-signing-layer) |
| expect a deal | key of the dealer, terms | trusted | a word, which serves one string; **one for each dealer and use,** where a new one replaces the old; its own key stands in the list |
| open a handing | key of a dealer | free | fresh bytes in memory, under its own key, within the bounds of the host |
| take a string | dealer | formed | **from the key under which the other end of the link was authenticated** |
| | use | picked | named on the link; a word for this dealer and use, and **with no such word it sends nothing** |
| | $`\mathit{tr}`$ | formed | from the public key in the string; the copy on the link must be equal |
| | terms, number | formed | **from this word, with the place of its own key;** the copies in the string must be equal; **on other terms it sends nothing,** and on equal terms with another number it refuses |
| | share, stored MACs, public key, $`\mathbf{t}_0`$ | trusted from the dealer of (P3), else free | exact length, ranges and no zero $`\Delta`$; **no record stands or has stood under this** $`\mathit{tr}`$ |
| | none | formed | one write: record, counts at zero and a hash over all bytes; the word ends |
| take it again | dealer, $`\mathit{tr}`$; string | picked; free | those of a record, from the link; no word is needed; **the string, which may be empty, is dropped unread, and nothing is replaced;** it reports again; **with no such record an empty string changes nothing: its handing stays open, and it sends nothing** |
| report | none | formed | **after the write, a digest of the whole record as it loads from the store, past each cache and with no key of the store from memory,** under a label of its own, on this link |
| refuse | none | formed | at each other failed test of a string; it names $`\mathit{tr}`$; string and keys of the handing go |
| load | record, counts, removed names | tested | at each read: exact length, no zero $`\Delta`$ and a hash for each; a failure stops the host, which then takes words only, until a word starts it again, which a word does only if the store is also encrypted ([the rule on stores](../specs/definitions.md#stores)); after a failure on the removed names this word gives all of them again |
| start | its key, records, counts, removed names, the stop | trusted | its store, which nothing sets back; no word, handing, waiting value, part, session, signer or approval returns |
| set-up, join | dealer, $`\mathit{tr}`$ | picked | **a record whose source is the engine** |
| | $`T`$, $`N`$, form, place, share, stored MACs, $`\mathbf{t}_0`$, ends of links | formed | from this record; all else as in [the specification](../specs/nunatak-ot.md) |
| | counts of set-ups, batches and attempts | formed | stored; **each stays under a part $`1/N`$ of its cap for the key, and is raised before a message leaves,** by $`N_1N_2`$ for attempts |
| approve | context, message | trusted | a word, for one release |
| | dealer, $`\mathit{tr}`$; batch | picked | the same word; a signer on this record, from a batch or a part; the approval ends at the release, at the next one on its signer, or with its signer, but in a move |
| move an approval | approval; batch | picked | an approval in its memory, which keeps its record, set, context and message; **a signer on the same record and on the same set, in any order; the signer that holds it has sent no release under it, and is dropped first** |
| give out $`\mathbf{t}_0`$ | dealer, $`\mathit{tr}`$ | picked | a record; to anyone |
| remove | dealer, $`\mathit{tr}`$ | picked | a word, given once the operator knows from outside that the deal is dropped, the record false or torn, or the key retired; one act ends the record, its copies, sessions, signers, handings, waiting values, approvals **and the keys of a link that repeats; the name $`\mathit{tr}`$ stays;** its key counts as the share until the deal is dropped, erased or retired at the dealer; **nothing else erases a record, no timeout, restart or message** |

**Table 1a.** A deal, at a holder.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| draw its key | coins | trusted | as at a holder; it signs handings, and the string below under a label of its own |
| start a deal | terms | trusted; tested | a word; it runs apart from all holders; $`N`$ **distinct keys,** none [blank](../specs/definitions.md#blank-keys); $`T`$ and $`N`$ as in the specification, with a parameter set for this form; **the stock form only if it deals sessions** |
| | two seeds | trusted | (P2); for this deal alone |
| | none | formed | the split of the specification and one dealing of stored MACs on all $`N`$ shares, as in (P3); $`\mathit{tr}`$ **names no deal of its record;** **no deal of this use has had the mark;** the stored count of deals for this use lies under $`G`$, a setting of its build; **one write before a string leaves:** terms, strings or their seeds, raised count and a hash over all of the deal |
| read a deal; counts, spent uses, rests | the stored form | tested | **a hash for each, at each read;** at a failure the deal rests; for the others it starts as on a copy |
| send, send again | $`\mathit{tr}`$, number | picked | an open deal; **the other end is authenticated under the key of this number;** the string of this number, **once for each link, marked in a write before it leaves;** only the sealed bytes of an open handing leave again, and a lost report is asked for with an empty string |
| report | $`\mathit{tr}`$; number | picked; formed | an open deal, else it ends nothing; the number of the link |
| | digest | tested | equal to that of the string for this number with its own key, in fixed time; stored with the deal; a difference drops the deal |
| refusal | $`\mathit{tr}`$ | picked | **an open deal;** on a link of its list; it drops the deal |
| give up | $`\mathit{tr}`$ | picked | the same, on a word, for want of a report, for a new holder or for a string on a wrong link |
| drop | none | formed | **one write, in the step that decides it;** final; key, seeds, strings, digests and open handings go |
| mark | none | formed | **one act tests that the deal is open, with $`N`$ reports, and that no deal of this use has had the mark, and stores the signed string on terms and public key, and the use as spent;** on the engine this write erases key, seeds, strings, digests, keys of handings **and all copies,** and a dealer of sessions keeps the deal; the string leaves after it, as often as asked |
| retire | $`\mathit{tr}`$ | picked | a word; a deal with the mark; one write, final; **key, seeds, strings, parts, keys of handings and of links that repeat, and copies go, and no session follows;** the signed string leaves no more, and **a use serves one key, so each later deal takes a new name of use** |
| start | its key, deals, counts, **spent uses, rests and the note** | trusted | its store; no word, handing, session or part goes on; **under the note it starts as on a copy, and makes no mark** |
| start on a copy | none | formed | the note of the rule on links; no older process acts; **each deal rests, but one on the engine with the mark** |
| | counts of deals | trusted | **a word gives all of them again,** with the uses of all keys that had the mark, in the write that ends the note, before the next deal; rests are stored before this write |
| rest | none | formed | stored apart; no string, report, drop, mark or session; **nothing is erased,** but on a word |
| end a rest | $`\mathit{tr}`$ | picked | **a word, which says that the key is not retired** |
| | a copy of the deal | trusted; tested | **from its own store or backups, on this word;** the hash |
| | its signed string | tested | its own signature, on these terms and this public key; the string is the mark, **and on the engine this write erases as *mark* does,** and it stores the use as spent |
| take a key | key of the dealer, terms | trusted | its own record, which also says that the dealer has not been corrupted and the key is not retired |
| | public key, terms | tested | **one string under the signature of the dealer,** with terms equal to its own; $`\mathit{tr}`$ is formed; **this $`\mathit{tr}`$ is none that its record names as retired, and a key that it has taken is replaced only on a word** |
| | $`\mathbf{t}_0`$, at a coordinator | free | from a signer of the set, which can stall the run in any case; its range as in the specification; Verify guards the output |

**Table 1b.** A deal, at the dealer and at a *taker*, which is an outsider, a coordinator, **or the caller of a holder that gives the key out or relies on it.**

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| deal a session | $`\mathit{tr}`$ | picked | a deal with the mark and this source; asked by anyone, as often as the host allows |
| | set | picked | $`T`$ distinct numbers below $`N`$ |
| | counts | tested | $`N_1, N_2 \ge 1`$ with $`N_1N_2 \le 512`$ |
| | $`T`$ fresh values, or none | free | 32 bytes each; the signer tests which form it needs |
| | seed | trusted | (P2); **for this session alone** |
| | shares, $`T`$, form, public key, $`\mathbf{t}_0`$ | formed | **from its own store, and never from a signer; seed and parts live in memory only** |
| send a part | session, place | picked | **the other end is authenticated under the key of the number at this place; once;** the public part goes to anyone |
| signer: form of delivery | first or second | trusted | **a setting of its build,** which no message names; **all holders of a key have the same one,** and a holder takes no word for a deal of sessions otherwise |
| both ends: keys of a link that repeats | coins | trusted | secret and new, **one set for each record,** named under the keys of both ends with a label of its own; stored under the hash of the record or the deal; the dealer's stand in the first write of the deal and the holder's in the write of the record, and each end sends its named public key as often as asked |
| wait for a part | none | formed | first form: the opening of a handing; second form: 32 fresh bytes, the *waiting value;* **both in the memory of the process that will sign,** up to a timeout |
| take a part | $`\mathit{tr}`$ | picked | a record with this source |
| | sender | formed | the dealer of this record |
| | opening, in the first form | picked | open toward this dealer; **it ends at this part** |
| | $`T`$ values, in the first form | tested | **none stand in the part, and its name is that of no signer that it holds** |
| | $`T`$ values, in the second form | tested | they hash to the value of the session, and **a waiting value stands at its own place, which this act forgets** |
| | counts, nonce of each attempt, $`\hat{\mathbf{w}}_1`$ | trusted | **inside the part, never from the public part** |
| | all else | as the base | [section 3 of the specification](../specs/nunatak-ot.md#3-what-the-preprocessing-gives): name, set, place, parameters and the digest of the share, on $`T`$, $`N`$, form and $`\mathbf{t}_0`$ of the record |
| | count of attempts | formed | **as in Table 1a,** raised by the number of attempts in the part before the signer is made |
| | none | formed | one signer, in this act; **the part is never stored or copied** |
| coordinator | public part | free | name, set and shapes as in the specification |

**Table 1c.** Dealt sessions, at the dealer and at a signer. Here a part is what one signer gets of a session, and the public part holds $`\mathbf{g}`$ and $`\hat{\mathbf{w}}_1`$. These sessions stand for the ideal preprocessing of [Theorem 1](nunatak-ot.md#1-the-signing-layer), stock or programmed.<sup>sketch</sup> In the first form of delivery one handing carries one part, and the name is new by the dealer's seed. In the second the part travels on a link that repeats, whose keys count as the share.

*Free fields.* Assume (P2), at most $`T - 1`$ corrupt holders of each deal, and an honest dealer with an unforgeable signature, private and authentic links and stores. A signed string leaves only for a deal that has never been dropped, since a copy counts no report and makes no mark. The honest holders have then each stored the string of their number, and none has ever held any other record under this $`\mathit{tr}`$. A link receives one string of a deal. Accordingly, (P3) holds for each key on the engine that a taker takes, unless a string left outside these steps and no drop was stored before the mark. If the one send on a link carries another string, some holder cannot form its own digest, unless the strings merely trade places among cheaters, from which nothing can be learned. Terms for signature and links do not enter the count. A deal that breaks (P3) by another fault between the dealer's first write and the mark, or by a false record that came first, issues no key. The other deals of the same dealer are covered by first fixing one deal, at a factor $`G`$ in [the bound on forgery](nunatak-ot.md#1-the-signing-layer), and reading all others as deals of other dealers. Strings of other dealers create records under other names or are refused; each verdict on them reads public values. A report, which reads the record, goes only to the dealer that dealt it. Anything that the cheaters send on their links ends a deal, delays it or counts for their own numbers. Each batch has an honest signer, which is how the fractions $`1/N`$ keep the caps. In Table 1c each session has its own seed and each part reaches at most one signer, which matters because a part on a wrong link makes the share known. A session that no honest signer takes tells nothing of the key, so here also the fractions $`1/N`$ keep the cap. Values that are handed to the dealer again can give two sessions a common name, and since the two share no secret, their tags fail.<sup>sketch</sup>

## 3. Rules that must not be dropped

[A toy](../code/calc/variants/transfer_deal_inputs.py) puts the rules of Tables 1a to 1c through the attacks of Tables 2a to 2c. The toy takes the key to be one linear form, revealed or not according to the rank of the view. Batches are ideal but for the test of stored MACs, and the toy produces no ML-DSA signature.

| Rule dropped | What showed or passed |
|-|-|
| the dealer from the link; a word for a string | a false record came first, and the deal was dropped |
| [the dealer from the link, the test of the digest]; length; no zero $`\Delta`$; [the hash, no zero $`\Delta`$]; [the hash at signer and dealer, on $`T`$] | a false release |
| [one record, the dealer in an approval]; the same record at a move | a forgery |
| the same set at a move | a signature by a set that no word named |
| [terms of the word, terms of the taker] | the key |
| nothing is replaced (once the key of the dealer has leaked); store first; report from the store; the whole record; no erasure on a clock; [own number, the test of the digest] | the key was lost |
| silence with no word; silence on other terms; [this, the use in a word]; silence on an empty string; a report at a retry; a handing stays open at an empty string (sent on it after a crash of the dealer) | with nobody corrupt, the cap was used up, four times; the deal did not end, twice |
| the hash; the cap; its part; the count first; [removed names stay, once for each link]; [their hash, once for each link] | the cap was passed |
| the source; [source, form from the record] | the engine signed on a key of dealt sessions; in the stock form |
| the old signer goes; no move after a release | two signatures on one word |
| a removal ends sessions; keys of a link go | the key, from a later read |

**Table 2a.** Rules of Table 1a.

| Rule dropped | What showed or passed |
|-|-|
| [distinct keys, once for each link]; fresh seeds (after the load of a copy from before the deal); [this, a new name]; the hash; the link of the number; once for each link (also after a later leak of a holder's key, which counts as its share); the mark of a link first; only the sealed bytes leave again; the drop at a refusal; the drop stored; [an open deal at the mark, the erasure at a drop]; one act; a copy rests; rests are stored; [both rules under the note]; [the first of them, rests before the note ends]; the signature; terms of the taker; a caller waits | the key |
| seeds go; strings go; copies go; the erasure at the end of a rest; a retired deal ends; a copy with the mark rests; it rests at each start under the note; the word at the end of a rest; the source at the taker | the key, from a later leak or read |
| stock form with sessions only; the test of the digest; no drop after the mark; $`N`$ reports; the mark first; a rest erases nothing; its own backup | the key was lost |
| [the use at the start and at the mark]; at the mark; spent uses again; no retired key; [the use at the mark, a key stays] | a retired key that had shown was taken again |
| a report names its deal | with nobody corrupt, the cap was used up |
| the cap; the count in the first write; the count again; its hash; the use | the cap was passed, four times; the key of another use was taken |

**Table 2b.** Rules of Table 1b.

| Rule dropped | What showed or passed |
|-|-|
| a fresh seed; parts in memory; the link of the place; once; an opening ends; [this, the form of delivery] at a build of the second form; the own value; it is forgotten; [sender, digest of the share]; a part is not stored | the key |
| shares from its own store; the count at a part; the size of a session | a false release; the cap was passed; a few requests used up the counts |
| [no values, a new name] in the first form | two signers under one name |

**Table 2c.** Rules of Table 1c.

Each entry drops one rule, or all bracketed rules together, and its attack works in every play and in none once the rule is applied. *The key* is one that a taker took; it is *lost* if no $`T`$ honest holders sign while the cheaters abstain. Some attacks start from one of these faults at an honest party: a torn store or memory, a crash, an operator's false word, a hole before the dealer's first write, a lost disk with the loading of a copy, including one that outlived an erasure, another string in the one send on a link, or a string that leaves beside the sends. Of the attacks in Table 2b, 14 start from the last kind: the eight from the drop at a refusal to the last in brackets on the note, a caller waits, and the five on a retired key that was taken again. Unless a drop is stored, such a string gives the key under all rules (2 of 2 plays); in the first nine, therefore, the operator gives up the deal or the network carries the refusal.<sup>[measured on a toy](../code/calc/variants/transfer_deal_inputs.out)</sup>

A rule that appears only in brackets is a backup for another. If the form of delivery is dropped, a signer that reads a part in the first form still asks for an opening, and one that had taken such a part on the link that repeats would give the key. The name of a link is the key at its other end; with a mark for each number in its place, a list containing one key twice gives the key. The rows on silence have the operator respond to each drop by starting a new deal. Under the rules a string still spends its link when it finds no word or finds a word on other terms, with the consequence that its deal cannot end until it is given up on a word. With all rules applied, it did not end in 4 of 4 plays.<sup>[measured on a toy](../code/calc/variants/transfer_deal_inputs.py)</sup> If a string is lost along with its handing, its deal also ends, on a word. A network acting unaided can then exhaust the cap on deals under all rules by withholding one string of each deal until its handing has timed out (2 of 2 plays).<sup>[measured on a toy](../code/calc/variants/transfer_deal_inputs.py)</sup> The rows whose parties are all honest show only that the named way is closed.

## 4. Limits

1. For a $`\mathit{tr}`$ a host holds one record. If a host takes a false record first, it [counts as corrupt for this key](../specs/definitions.md#dealt-and-imported-keys) and the deal hands out no key. A cheater can end every deal like this, as it can through silence, and no culprit is named.
2. A holder is not replaced when it loses its record after its report. Nor is a holder replaced when it loses its key in the list, a key that no report covers.
3. If all holders keep to the parts $`1/N`$, no key goes beyond $`1/T`$ of its cap. A coordinator can use up the counts, and the key then stops signing.
4. The sketch does not cover a fault at the dealer before its first write. A copy that outlives the mark keeps the key until a word or the end of its rest erases it, and a dealer of sessions keeps it until retirement.

## Credit

Keys for each ordered pair and tags that show once are those of [BDOZ](../references.md#bdoz). Credit for the other parts is given in [the main proof](nunatak-ot.md), [the engine's file](nunatak-ot-engine.md) and [lasting transfers](lasting-transfers.md).
