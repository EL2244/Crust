# Channels, network emulation and metering

The MPC protocols assume private, authenticated, ordered channels between every pair of parties. Their sole interface to these channels is the `Link` trait of `tf-net`. Each channel serves one session, and a deployment with its own `Link` must give `Net::new` the list of members that [Session names](#session-names) requires of `context`. The example transport used for the measurements is the crate `tf-tcp`, and the rest of this document specifies it, its network emulation and the meter. It is modelled on the TLS 1.3 mode (RFC 8446) in which a pre-shared key is combined with an ephemeral key exchange, in our case ML-KEM-768. The transport does not implement TLS and comes with no security proof. The proofs in the paper model the channels as ideal.

## Assumptions

* Each pair of parties starts with a uniform 256-bit *channel key* that is unknown to everyone else. Establishing these keys is out of scope, as it is for FROST's key generation. A party refuses to use a key with more than one peer of a session.
* SHAKE256 with a secret prefix is a PRF, and AES-128 is a PRP. While the channel key stays secret, no further assumption is made, and a break of ML-KEM leaves privacy and authenticity intact.
* For forward secrecy, ML-KEM-768 must be secure, and SHAKE256 is modelled as a random oracle. A recorded session then stays unreadable even to an adversary that learns the channel key afterwards.

If an adversary knows a channel key while a handshake is in progress, it can pose as either party or mount a man-in-the-middle attack. Ephemeral secrets are erased after use. Every handshake and message finishes by clearing its stack and registers. A party is protected from a replayed handshake by the freshness of its own randomness, and by nothing else. When a party's random draws repeat, it accepts a recording of its peers and reuses the old traffic secrets, a problem treated under [Snapshots](threshold.md#snapshots).

Availability was not among the design goals. A listener runs 256 or so handshakes concurrently and gives each three seconds to complete. A server already running that many accepts no new connections, so a similar number of idle connections, renewed every three seconds, is enough to bring the example service to a standstill. The other commands make room by closing the oldest connection without a valid hello, or the oldest with one if those are the majority, since a recorded hello can be replayed. A flood of idle connections or of replayed hello messages can make their sessions fail all the same.

## Handshake

The higher-numbered party `i` (the caller) connects to the lower-numbered party `j` (the listener). Let `F(purpose, inputs...)` be the first 32 bytes of SHAKE256 of the fields

    "tf-net channel", key, purpose, context, profile, n || i || j, inputs...

each prefixed by its length, written in 64 bits. The field `context` names the purpose of the session and its parties in order, `profile` is the name of the emulated network, and `n` is the number of parties. All numbers are little-endian, and `n`, `i` and `j` are 32 bits long.

The caller generates a one-time ML-KEM encapsulation key `ek`. The listener draws a 32-byte nonce `N` and encapsulates a secret `K` to `ek` in a ciphertext `c`.

    i -> j   i, ek, F("hello", ek)
    j -> i   N, c, F("answer", ek, N || c)
    i -> j   F("confirm", ek, N || c, K)

The two traffic secrets are `F("from caller", ek, N || c, K)` and `F("to caller", ek, N || c, K)`. Neither side uses `ek` or `c` before it has checked the tag. The listener closes the connection of a caller that fails and continues to listen, while the caller retries until its timeout expires.

FIPS 203 obtains `ρ` and `σ` by hashing one seed, whereas key generation here draws them independently. As a result `ρ`, the last 32 bytes of `ek`, is uniform, and it is used as the caller's nonce.

A server multiplexes many sessions over one port. Each of its callers first sends `tagged_hash("tf-net route", context)`, whose only purpose is to select the session whose keys the handshake then uses. These callers do not retry.

## Session names

A handshake binds its two parties and nobody else. Corrupt parties present in two sessions can forward messages between the two sessions. If the honest parties are numbered differently in the two sessions, the relay joins them in one protocol with each other, and they do not detect it. Pairwise channels cannot stop this. The countermeasure is a session name that every party compares.

The *name* of a session (`Net::bind`) is a hash chain over `context`, over the backend and its settings, and over the name that the threshold layer agrees on, which covers the sharing and the committee. That all parties are in the same run is checked after the handshakes, when `tf-threshold` agrees on the session's name.

The comparison assumes that SHAKE256 with 32 bytes of output is collision resistant. The field `context` must list the members, in order, by identities that a corrupt party cannot claim, in an encoding that no other list shares. If the honest parties of a 3-of-5 key generation held different lists, each naming only two corrupt members, those two could relay between honest parties and read their channels. No two members together have that view, so the proofs of the MPC do not cover it and the key is at risk. `tfaest` binds both its `members` and any guests, and the threshold layer compares the resulting name before any secret is used.

## Frames

A message is sent in frames of 64 KiB (records in TLS terminology), the last of which may be shorter. An empty message is sent as one empty frame. Each frame is encrypted with AES-128-GCM and has the form

    depth (4 bytes), low 32 bits of the message's remaining length, ciphertext, tag (16 bytes)

The key is bytes 0 to 15 of the traffic secret. The nonce is bytes 16 to 27 XORed with the number of earlier frames in that direction. The associated data consists of the depth and the full 64-bit remaining length, which includes the part in the current frame.

Because the receiver always decides the expected length before receiving, a peer cannot use its messages to dictate any allocation. Calls to the example service and the responses to them do include their length, but it may not exceed a fixed limit. The lengths and timing of messages are not concealed.

Any error closes the connection permanently, which leaves a forger one attempt at each end. With AES as a PRF, such an attempt succeeds with probability about 4098 / 2^128, or 2^-116. Replacing the PRP by a PRF over `B` blocks under one key scales the probability of any event by a factor of about `1 + B^2 / 2^129` (Bernstein, "Stronger security bounds for permutations"). Expressed as a distinguishing advantage, this is 2^-69 for 16 GB.

`send` does not wait for the peer before returning. Data beyond what the kernel's buffer can take is put, already encrypted, into a helper thread's queue. When the data queued for one peer passes 256 MiB (a configurable limit), the next `send` blocks until the peer reads. There is no bound on the size of a single message, but once this limit is passed a protocol must not send again until the peer has read. Every wait is bounded: a frame must arrive within two timeouts, and emulation can add one more timeout at most.

## Emulation

| Profile | Rate per party | Round trip |
| --- | --- | --- |
| `loopback` | unlimited | none added |
| `lan` | 10 Gbit/s | 0.2 ms |
| `wan` | 1 Gbit/s | 50 ms |

All outgoing traffic of a party, to every peer, shares one first-in, first-out uplink. The sender stamps each frame with the time at which its last bit would arrive, and the receiver sleeps until that time before decrypting the frame. Sender and receiver must share a clock, which confines the emulation to one machine.

The model takes no account of loss, jitter, packet headers, slow start or TCP windows, and places no limit on a party's downlink. These omissions make it optimistic for a real WAN, above all on a new connection, and for protocols in which many parties send to one. The `wan` profile, to take one case, keeps 6.25 MB in flight, but by default Linux caps the send buffer of a connection at 4 MiB. The model is slightly pessimistic in one respect, since each one-way trip includes the time spent waking the receiver. Emulation adds no delay to connection setup. On a real network every connection costs two and a half round trips with TCP's handshake included, and, except in the servers, a party connects to its peers in sequence.

The command `cargo run --profile measure -p tf-tcp --example calibrate` sends messages around a ring of three parties and compares the time per round with the model. Its output is recorded in [results.md](../results.md#channel-calibration). On the LAN profile, the largest messages (32 MiB) use more CPU time per party than the modelled time, and if each party has one core, such transfers reach the limit of that core earlier than the limit of the link.

## Metering

* Bytes are payloads plus 24 per frame. They do not include TCP/IP headers, emulation stamps (8 per frame) or the handshake (1252 from the caller and 1152 from the listener).
* Rounds are one-way trips along the longest chain of messages in which each was sent after the previous one was received. Peers report depths, and nothing except the meter uses them.
* CPU time is user plus system time of the whole process, including encryption and the kernel's TCP work. A server counts only the thread of the session. A party always sleeps while it waits, and sleep is not counted.

