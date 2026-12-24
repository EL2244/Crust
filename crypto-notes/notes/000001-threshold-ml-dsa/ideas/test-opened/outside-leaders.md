# Outside helpers that name the signers late

A committee of $`M`$ *outside helpers*, parties that hold no key share, can prepare signing attempts before it is known who will sign, and later assign those attempts to any $`T`$ of $`N`$ signers. This page gives a way to do it. Each *attempt* pairs one nonce with one challenge, and the helpers produce attempts in runs, each run being a *batch*. From [outside helpers on cores](stored-value-cores.md) the design takes its signing layer, but not its batch, which comes from [Nunatak with leaders](nunatak-wider.md#nunatak-with-leaders). A second form, meant for larger committees, runs on the batch of [Nunatak on cores](nunatak-cores.md) and programs the hash.

## Background

The batches of [outside helpers on cores](stored-value-cores.md) draw on preprocessed digit values carried over from earlier batches. These are the cores that give that design its name. Against each such value a batch opens a difference, or, if it fails, the value itself. That obliges each signer to reserve, before such a batch, the values it will rely on and to state as much in a *vouch*, a statement under its MAC. Any batch that carries values over must therefore come after the signers are known.

In that design, the *signing layer* is the part in which signers receive prepared attempts, check them and sign with them. Here that signing layer runs on a different batch, and this one reveals nothing about a carried-over nonce, whether the batch passes or fails. Vouches then become unnecessary, a batch names no signer, and naming any $`T`$ of $`N`$ signers can wait until later.

## Setting

The helpers run batches before they are needed, stockpiling prepared attempts. When a set of signers wants to sign, its members each send a *salt*, a freshly drawn random string. Each helper replies with one message, the *hand-off*, through which it transfers prepared attempts to that set. Apart from batches and hand-offs, the helpers do nothing.

Of the helpers, at most $`h`$ are corrupt, where $`h < M/2`$. Corruption may also reach the coordinator, which relays messages, and as many as $`T - 1`$ signers. All corruption is static. In the examples, $`M = 5`$ and $`h = 2`$.

## The batch with leaders

This is the batch from [Nunatak with leaders](nunatak-wider.md#nunatak-with-leaders). It involves no carried-over digit values, and the commitment of each attempt is rounded from scratch.

The nonce is the sum of pieces indexed by the sets of $`h`$ helpers, and the piece of a set is known to every helper outside it. Hence no $`h`$ helpers jointly know the whole nonce. For $`M = 5`$ and $`h = 2`$, the pieces correspond to the pairs of helpers, and the three helpers not in a pair know its piece.

The *leaders* are a set of $`h`$ helpers. With one exception, each piece is known to at least one leader, and each leader sums pieces it knows into one summand. The exception is the piece indexed by the set of leaders: no leader knows it, and it enters as the last summand. That makes the nonce a sum of $`h + 1`$ numbers. For $`h = 2`$, these are the summands of the two leaders and the piece indexed by their pair.

On every attempt, each leader covers its summand with fresh masks and enters its part of the commitment as separate bits, each hidden under a shared random bit. The commitment is then rounded through a binary addition of the $`h + 1`$ hidden numbers.

## Handing off attempts

Once a nonce is opened under two challenges, the key is no longer secret. Even so, several attempts may share a nonce. A nonce whose response was never opened is reusable under new masks. The consequence is that at most one attempt on any nonce may ever open.

In one signer set, an honest signer upholds this limit with its *records*, which are its memory of the attempts it has opened and the nonces it has spent. Two sets may, however, overlap in no honest member. Sixteen corrupt signers can form the first set with one honest signer and the second with another. Between sets, the helpers are responsible for enforcing the ordering.

In a hand-off, each helper delivers to the coordinator its part of each attempt as a list of vectors. These vectors are the *rows*: points, masks, and tags under the signers' MAC keys, which keep the masks shut unless the values reported to the signers are true.

A hand-off bears a *name*, computed by hashing everything in the request: the signer set, the signers' salts, the attempts, and the name of the hand-off in which each nonce first appeared. A row of points or tags is encrypted under one pseudorandom stream for each signer of the set, generated from this name and from a key that only the helper and that signer share, and masks lie under seeds with one such part for each signer. The upshot is that an honest helper's row stays pseudorandom unless every honest signer in this set accepts this hand-off. A request that comes again gets the same rows, and thanks to the salts no honest signer accepts a name twice. Each helper also checks that the named set has exactly $`T`$ members, pairwise distinct, each holding a share of this key. Failing this check, the set could be made up entirely of corrupt parties. The rows would open in the absence of any honest signer, and the key would follow.

The leaders of a nonce and one further helper send its points and masks. A public rule names these $`h + 1`$ helpers, all distinct, and the nonce keeps them for life: a list that repeats a member gives $`\mathbf{s}_1`$ to $`h`$ corrupt helpers. A second public rule reads the request and names the $`2h + 1`$ distinct helpers that send the tags, and a repeat there shows equations in the key. [The rules of the signing layer](../../proofs/stored-value-cores.md#6-rules-and-what-breaks-without-them) stay in force, apart from vouches and blocks. Three central rules keep the order.

1. A helper hands off a given attempt only once. For each nonce it notes the name and the signer set of its first hand-off, and later attempts on that nonce go only to that same set, on a request that gives the noted name. It makes these notes before it sends a row, serves only nonces that it holds under this key from a batch that it has passed, keeps the note when a later batch reuses the nonce, and never holds a dropped nonce again.
2. A signer accepts a hand-off only if it bears a MAC from every helper and is on a salt that the signer still holds. It keeps salts in memory only and forgets this one in the same step, so a replayed hand-off fails the salt condition. Accepting a hand-off never changes its record of a nonce that it has held. It takes up a nonce only from that nonce's first hand-off, and it closes at once an attempt whose nonce it does not hold unspent under the first hand-off and the set that the request names. Otherwise a signer that has restarted, and so lost its records, would open a spent nonce again, which gives the key. It takes a nonce as new only if the request names this hand-off as the nonce's first, or else a restarted signer would answer on a nonce that it has spent. An attempt is usable only if its nonce is unspent and held with the key, set, helpers and first hand-off that the request gives.
3. The signers' records take over from there: a nonce has at most one open attempt at any moment, and once it is spent no new attempt on it opens. A signer marks the nonce spent before it sends anything that opens the response.

A MAC from each helper is necessary. An example shows what goes wrong otherwise. There are four helpers, one of them corrupt, and signers accept a hand-off with fewer MACs. One honest helper hands off an attempt to a first set, and that set opens it. The remaining two honest helpers hand the same attempt to a second set, where it receives another challenge, and the corrupt helper supplies its part to both sets. From what they receive, the corrupt signers in the second set form equations in the key, and a few attempts later they know the key.

A set may hand back attempts it has not used, in a *return*. The request names the key, each nonce with its first hand-off and each attempt with its hand-off, and signers and helpers test these names against their records and notes. Each signer gives up those nonces for good, which closes all its attempts on them, and only then declares this under a MAC on the request. It does so only for unspent nonces and for attempts that have taken no message. The helpers require the MACs of all members of the set, check that each returned attempt is on a nonce given up in this way, erase all other attempts handed off on these nonces and their notes on them, and may then hand the returned ones off to another set.

## Security

We sketch the argument. It ranks attempts by their *start*, the instant at which the last honest signer accepts the message to be signed with that attempt.

The start of a later attempt on the same nonce means that the earlier attempt never opens its response. This is because a signer accepts a message for an attempt, or returns a nonce, only while the nonce is unspent, and closes its other open attempts on that nonce in that same step. The same goes for the earlier attempt's masks on the leaders' summands: they are never opened. One MLWE sample underlies them, and once the argument trades that sample for a uniform vector, all of the adversary's view of the earlier attempt is uniform.

An attempt enters the bound only if it is assigned a message. As a consequence, a supply that is never used does not count against the bound. Each such attempt accounts for three terms of ML-DSA-65's MLWE problem, so the bound rests on the lattice problems of ML-DSA-65 itself, besides the unforgeability of the standard signer with $`\mathbf{t}`$ public and a [regular matrix](gyre-reduction.md#acceptance-probability-and-oracle-calls). The signature hash $`H`$ is left unprogrammed, and the loss carries a factor equal to the number of key generations. The other hashes are random oracles under classical queries, and strong unforgeability is open.

## A form for larger committees

Leaders grow expensive as $`h`$ increases, for each leader contributes a wide mask and the public test must allow room for all of them.

In larger committees, the signing layer can run on top of [the batch of Nunatak on cores](nunatak-cores.md) instead. An attempt in that batch opens only a coarse difference between $`\mathbf{w}`$ and a preprocessed digit value, and its masks have nine possible values. From that public difference, a signer needs only the four high-order bits of each coefficient, and it checks them against a hash authenticated by the helpers' MACs.

That batch carries values over, so in this form the vouches and the marks on blocks remain, signers are named before the batch, and carried values serve that one set only. A sketch of the argument programs $`H`$, idealises ExpandA as an oracle, and ends at key-only forgery with $`\mathbf{t}`$ public. Each prepared attempt costs three MLWE terms, whether or not it is approved, so an unused supply is not free here.

## Comparison and limitations

The point of the design is that helpers sit idle during signing, never see a message and store no share.

This comes at great cost. Any $`h + 1`$ helpers learn the key from one signature, and a later theft of their seeds, or of the keys that pairs of parties share, also reveals it. During key generation the helpers hold the key, and the dealer of their keys can read it. Servers that simply hold the key cope with the same corruptions, send a similar amount and ask far less of a signer.

Without programming $`H`$, leaders suit committees with few corrupt helpers. Each leader adds a wide mask, so the batch of helpers on cores overtakes them as $`h`$ grows. If $`H`$ is programmed, [Frazil for outside signers](../test-hidden/outside-tables.md) asks less of both signers and helpers in some committees, but its helpers hold the key.

The signers' records and the helpers' notes of hand-offs are one-time state that lives in memory. A restart drops them along with salts, nonces and attempts, and no step rebuilds them, since nonces that outlast a helper's restart give the key. If all the honest helpers are copied, the key is revealed. The same is true of a signer that is copied or repeats its salts when $`T - 1`$ signers are corrupt, and of a copied leader given $`h`$ corrupt helpers. In the presence of $`h`$ corrupt helpers, a value can be opened twice if even one helper is copied within a batch. Every helper must respond in each batch and hand-off, and the protocol does not identify a party that lies, so the supply can be drained by the coordinator or by one helper that restarts. A fresh key might not reach all of its holders, and one helper or the network can leave shares on which no set of $`T`$ signs, so publication should wait until every holder and every helper has reported it over authentic links, [as on cores](stored-value-cores.md#limitations), and trial signatures have passed. A trial signature speaks only for the set that made it. There is no refresh. New MAC keys or a new holder need a new key name and drop all attempts and nonces, since attempts kept across such a change give the key.

A party that serves a second committee needs separate pair keys there. Several signatures can come from one approval by the signers, attempts that are open can finish after it ends unless the signer closes them, and signatures can be distinguished from signatures of unmodified FIPS 204.

## Credits and related pages

The batch is the one from Nunatak with leaders. The signing layer is the one from outside helpers on cores, over [the engine on seeds](../across/seed-engine.md).

Related: [outside helpers on cores](stored-value-cores.md) · [Nunatak with leaders](nunatak-wider.md#nunatak-with-leaders) · [Nunatak on cores](nunatak-cores.md) · [Frazil for outside signers](../test-hidden/outside-tables.md)
