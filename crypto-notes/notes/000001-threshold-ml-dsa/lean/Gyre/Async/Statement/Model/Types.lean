import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Data.List.GetD
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic
/-! # Committees, sessions, outputs, dealings and what a process holds

This module defines the basic types of the model. They cover committees, kinds of session, session heads and session
ids, outputs and their bodies, shares and their slots, dealt values, and the leaves, shapes and headers of a dealing.

The model takes the hash as ideal. A digest is a structure that holds the hashed fields, so equal digests have equal
fields. An honest step only compares a digest with values that it holds. The claims on secrecy read the closure
`Knows` and not the fields of digests.

The model has one deployment, so it leaves out the deployment name ns (rule R18). Sequencers, tags, lives and messages
to sign are numbers. Positions are numbers from 1 to n. A list with one entry per position holds the entry of position
j at index j − 1.

`P` is the type of parties, and `A` is the ring of values. A value of `A` may be a long vector, since a product of
rings is a ring. -/

namespace Gyre.Async

/-- A committee lists N distinct parties, 3 to 128, by their public keys. It has two counts, f ≥ 1 and the threshold T,
where 2f + 1 ≤ T ≤ N. The structure accepts any list and any counts, and `Ctx.committeeOk` tests the bounds. -/
structure Committee (P : Type) where
  /-- The parties of the committee, by their public keys. The party at position j sits at index j − 1. -/
  ps : List P
  /-- The count f of the committee, with f ≥ 1 and 2f + 1 ≤ T. -/
  f : ℕ
  /-- The threshold T of the committee, with 2f + 1 ≤ T ≤ N. -/
  t : ℕ
  deriving DecidableEq

/-- The kind of a session (rule J2): signing, resharing or key generation. -/
inductive Kind where
  /-- A signing session. Its target committee is empty. -/
  | sign
  /-- A resharing session. -/
  | reshare
  /-- A key generation session. It has no output hash in its session id. -/
  | keygen
  deriving DecidableEq

/-- The fields that a session id hashes (rule J2), except the hash of an older output. These fields are the sequencer of
the log, a kind, a target committee, a tag, a number, and a list with one life or none for each position of the
session's committee. `Sid.src` holds the older output instead of its hash. The target of a signing session is the
empty committee. -/
structure Head (P : Type) where
  /-- The sequencer of the log. -/
  sequencer : ℕ
  kind : Kind
  /-- The target committee. A signing session has no target, and the model gives it the empty committee. -/
  target : Committee P
  tag : ℕ
  num : ℕ
  /-- One life or none for each position of the session's committee. -/
  lives : List (Option ℕ)
  deriving DecidableEq

/-- The share of one position. It holds one pair of a chunk and its opening for each chunk. Each chunk has a commitment
with an opening of its own. -/
abbrev Share (A : Type) := List (A × A)

/-- An encrypted or revealed share in an output. -/
inductive Slot (A : Type) where
  /-- An encrypted share. The number `r` names the fresh bytes of its pad (rule S1). -/
  | encrypted (r : ℕ) (x : Share A)
  /-- A revealed share. -/
  | shown (x : Share A)
  deriving DecidableEq

/-- The fields of an output, except the session id that made it. These fields are its committee, the key (rho, t) or none,
and for each position its commitments and an encrypted or revealed share. An output with no key is a blank output. -/
structure Body (P A : Type) where
  /-- The committee of the output. -/
  committee : Committee P
  /-- The public key (rho, t), or none in a blank output. -/
  key : Option (A × A)
  /-- The commitments, with one entry per position. The entry of a position has one commitment per chunk. -/
  coms : List (List (A × A))
  /-- The encrypted or revealed shares, with one entry per position. -/
  slots : List (Slot A)
  deriving DecidableEq

/-- A session id (rule J2). The hash of an output holds the session id that made it, and that session id holds the hash of
an older output. `src` lists this chain. -/
structure Sid (P A : Type) where
  /-- The fields of the session id other than the hash of an older output. -/
  hd : Head P
  /-- The chain of older outputs that the session id hashes, newest first. It is empty if the session has no output. -/
  src : List (Head P × Body P A)
  deriving DecidableEq

/-- An output. It also stands for its own hash. -/
structure Out (P A : Type) where
  sid : Sid P A
  body : Body P A
  deriving DecidableEq

/-- A value that a dealer deals (rule D1). -/
inductive Val where
  /-- The uniform value of row `r`. -/
  | a (r : ℕ)
  /-- The dealer's share of chunk `c`. -/
  | share (c : ℕ)
  /-- The dealer's opening of chunk `c`. -/
  | opn (c : ℕ)
  /-- A mask of the proof. After the last of these masks, it is the mask χ (`Ctx.chi`). -/
  | mask (k : ℕ)
  deriving DecidableEq

/-- Leaf h of item l (rule D4). It hashes the session id, b, i, l, h, k_l(h) and the hash of the slice of the item at h.
The same fields give two more hashes of box D on the names sid, b, i and l. The key hash has h = 0, with k_l(0) as its
part (`keyLeaf`). The hash of the total of an item has h = n + 1, with the total as its frag (`totLeaf`). -/
structure Leaf (P A : Type) where
  sid : Sid P A
  b : ℕ
  i : ℕ
  l : ℕ
  h : ℕ
  /-- The value k_l(h). -/
  part : A
  /-- The slice of the item at h, or the total of the item when h = n + 1. -/
  frag : List A
  deriving DecidableEq

/-- What the plan and the calls of a proof read of one DEAL (rule R11). -/
structure Shape where
  /-- The yield of the DEAL, m' − f (rule X1). -/
  eta : ℕ
  /-- Whether the DEAL holds statements of at most 3f members (rule K6). -/
  proved : Bool
  tag : ℕ
  deriving DecidableEq

/-- The header of a dealing (rule D6). It holds N, the roots of the members other than the dealer i, the root of the
totals, Σ and, for a dealing with a proof, the masked values and the polynomials of the ends. Its hash also covers
DEAL 1 to b − 1. Since the hash is ideal, the header stands for its own hash. -/
structure Header (P A : Type) where
  /-- This field stands for DEAL 1 to b − 1. Call 0 of rule D5 hashes these DEALs, and they fix the lengths of the dealing
  (rule X3). A tester compares this field with the DEALs that it holds. -/
  prev : List Shape
  /-- This field is the value N that the header holds under rule D6. -/
  N : List ℕ
  /-- This field has one root for each position and then the root of the totals, and each root is given by its leaves. A
  position's root holds the members' leaves in position order and then the key hash. The root of the totals holds one
  hash for each member. A path holds exactly if the hash is the entry at its place. -/
  roots : List (List (Leaf P A))
  /-- This field holds the masked values that a dealing with a proof carries. -/
  masked : List A
  /-- This field lists the three polynomials of the ends and then Σ. It gives each polynomial by its values at 0 to f. A
  dealing with no proof has ends of 0. -/
  shown : List (List A)
  deriving DecidableEq

/-- This structure is what a statement says of one dealer (rule D8): the hash of the dealer's header, and whether the
signer says good and done on it. -/
structure Say (P A : Type) where
  /-- This field is the dealer's header, which stands for its hash. -/
  hd : Header P A
  /-- This field is true when the signer says good on the dealer's header. -/
  good : Bool
  /-- This field is true when the signer says done on the dealer's header. -/
  done : Bool
  deriving DecidableEq

/-- This structure is a statement (rule D8). A member h signs sid, b, its position and life, and a rising count of at most
4n for this b. For each dealer, it also signs the hash of that dealer's header and whether it says good and done on
it. -/
structure Stmt (P A : Type) where
  /-- This field is the session that the statement belongs to. -/
  sid : Sid P A
  /-- This field is the number b of the DEAL that the statement is for. -/
  b : ℕ
  /-- This field is the signer's position in the committee. -/
  position : ℕ
  /-- This field is the signer's life. -/
  life : ℕ
  /-- This field is the signer's rising count for this b, which is at most 4n. -/
  count : ℕ
  /-- This field has one entry for each dealer's position. Each entry holds what the statement says of that dealer, if
  anything. -/
  about : List (Option (Say P A))
  deriving DecidableEq

/-- This type holds the statements of one DEAL, each with its signer's position. The list also stands for the hash of the
DEAL. -/
abbrev Stmts (P A : Type) := List (ℕ × Stmt P A)

/-- This type holds the acknowledgements of a FIX. Each acknowledgement comes with its signer's position in the target
committee, its fresh bytes and its encrypted share. -/
abbrev Acks (A : Type) := List (ℕ × ℕ × Share A)

/-- This type holds what an identity key signs, each kind under its own context (rule R6). Under rule S1, an
acknowledgement holds sid, its position, the fresh bytes and the encrypted share. Under rule S4, an endorsement holds
sid, its position and the hash of the output. The model leaves the position out of these two kinds. So each counts at
any position at which its signer sits, which allows more runs than the specification allows. Notes, answers to pings
and reports of no result have kinds of their own. No rule of the game reads them, so the model leaves them out. -/
inductive Signed (P A : Type) where
  /-- This constructor signs a statement. -/
  | stmt (st : Stmt P A)
  /-- This constructor signs an acknowledgement in session `s`, with fresh bytes `r` and encrypted share `x`. -/
  | ack (s : Sid P A) (r : ℕ) (x : Share A)
  /-- This constructor signs an endorsement of the output `o`. -/
  | out (o : Out P A)
  deriving DecidableEq

/-- This type holds the entries of the log, as listed in the specification. Signatures are given by their signers'
positions. A message stands for itself together with its context. The model leaves SIG out, since SIG closes no
session before SIG 64 and moves no count of a member. Rule L4 lets a MSG follow a SIG, and `cls` renders the close at SIG 64 (rule L1). SIG moves no count
of a member under rule C1. Beside the log's own rules, a process reads SIG only in rules C5, L6 (the report of no result) and W1 (readiness), which serve
progress. -/
inductive Entry (P A : Type) where
  /-- This constructor opens the session `s`. -/
  | opn (s : Sid P A)
  /-- This constructor is the close of the session `s` by its log (rule R16). It renders END, the cuts of rule L2 and the
  closes of boxes B and W. -/
  | cls (s : Sid P A)
  /-- This constructor is DEAL `b` of the session `s`, with its statements `sts`. -/
  | deal (s : Sid P A) (b : ℕ) (sts : Stmts P A)
  /-- This constructor is MSG `j` of the session `s`, with the message `m` to sign. -/
  | msg (s : Sid P A) (j m : ℕ)
  /-- This constructor is the FIX of the session `s`, with its acknowledgements `acks`. -/
  | fix (s : Sid P A) (acks : Acks A)
  /-- This constructor is the certificate entry for the output `o`, with endorsements by the positions `js`. -/
  | cert (o : Out P A) (js : List ℕ)
  deriving DecidableEq

/-- This type holds the decisions of a session (rule R8): each DEAL b, MSG j and FIX, as rule E1 names them. -/
inductive Dec where
  | deal (b : ℕ)
  | msg (j : ℕ)
  | fix
  deriving DecidableEq

/-- This type gives the kind of decision, MSG or FIX, that a step reads beside its DEALs (rule R8). -/
inductive Need where
  | msg
  | fix
  deriving DecidableEq

/-- This type gives the three ways in which a step opens its values in the specification: Open, Show and Multiply. -/
inductive Mode where
  | opn
  | shw
  | mul
  deriving DecidableEq

/-- This type gives a step of the shared arithmetic. -/
inductive Step where
  /-- This constructor, `pre k`, is a step that reads no MSG and no FIX. -/
  | pre (k : ℕ)
  /-- This constructor, `w r`, is step 6 of the attempt with number `r`, counted from 0. -/
  | w (r : ℕ)
  /-- This constructor, `psi r`, is step 7 of the attempt with number `r`, counted from 0. -/
  | psi (r : ℕ)
  /-- This constructor, `lam r`, is step 8 of the attempt with number `r`, counted from 0. -/
  | lam (r : ℕ)
  /-- This constructor is step 2 of a resharing or a key generation. -/
  | give
  /-- This constructor is step 3 of a resharing or a key generation. -/
  | coms
  /-- This constructor opens ω in a resharing from a blank output. -/
  | rho
  /-- This constructor opens t in a resharing from a blank output. -/
  | pub
  deriving DecidableEq

/-- This type gives what a stream reads last: a use, point or part, together with an index (rule D2). Under rule K2, a pad
between two positions of a group is value v of the stream for l of i's dealing 1, with the use part and the step. -/
inductive Use where
  /-- This constructor is the use point. Its index `v` is the dealt value. -/
  | point (v : Val)
  /-- This constructor is the use part for the step `st`, at value `v` of the stream. -/
  | part (st : Step) (v : ℕ)
  deriving DecidableEq

/-- The digest of a call of the hash H under rule K4. H is taken on the session, the hash of DEAL 1, the step and the
kings' sums. The hash is ideal, so the digest holds the hashed fields themselves, and equal digests have equal fields. -/
structure Digest (P A : Type) where
  /-- The session of the call. -/
  sid : Sid P A
  /-- The statements of DEAL 1. They stand for its hash. -/
  deal : Stmts P A
  /-- The step of the call. -/
  st : Step
  /-- The kings' sums, in the order of the step's list. -/
  sums : List A
  deriving DecidableEq

/-- A check of box K or a proof of box M. Under rules K5 and K6, a check holds the digest in `dg` and its point U_j as the
one entry of `ts`. It also holds the masked values of its proof in `masked`, which are empty if the step is not
proved. The `hashes` of a check are empty. Under rule M2, a proof holds the hashes, the points U_0 to U_f in `ts` and
the masked values, and its `dg` is `none`. -/
structure Proof (P A : Type) where
  /-- The digest of a check. It is `none` in a proof of box M. -/
  dg : Option (Digest P A)
  /-- The hashes of a proof of box M. The hash at place k stands for the vector toward position k with its fresh bytes.
  The list is empty in a check. -/
  hashes : List (List A × ℕ)
  /-- The points: the one point U_j of a check, or U_0 to U_f of a proof of box M. -/
  ts : List A
  /-- The masked values of the proof. They are empty in a check if the step is not proved. -/
  masked : List A
  deriving DecidableEq

/-- The content of a frame. A key is given by its values at 0 to f. A run of 1 is a step's first run, by box O or box K. A
run of 2 is the step's run by box M.

No frame has a field for a total with its path. A path shows one total at most, so a tester reads the total from the
header (`Ctx.totalAt`). The specification lets a corrupt sender send a total or path that fails. The model gets the
same effect from one of three other faults:
- a wrong item in a deal frame, whose header still becomes the receiver's own (rule D6);
- a wrong slice in a leaf;
- wrong stubs in a complaint, which still counts (rule D14).

The frame of rule C5 passes on a signature that follows from opened values and moves no count, so the model leaves it
out. -/
inductive Pay (P A : Type) where
  | hello
  /-- The dealing frame of rule D6. It holds a header, a key given by its values at 0 to f, and an item. -/
  | deal (H : Header P A) (key item : List A)
  | stmt (st : Stmt P A)
  /-- The ask of rule D10. It names the header's hash and the members. -/
  | ask (H : Header P A) (hs : List ℕ)
  /-- An answer. It holds signed statements, the positions of their signers, and leaves. -/
  | answer (b : ℕ) (sts : Stmts P A) (lvs : List (Leaf P A))
  /-- A forward of a leaf under a header. `i` is the dealer. -/
  | forward (i : ℕ) (H : Header P A) (lf : Leaf P A)
  /-- A complaint on dealing number `b` of dealer `i`. It holds stubs. -/
  | complaint (i b : ℕ) (lvs : List (Leaf P A))
  /-- A help on dealing number `b` of dealer `i`. It holds k_h(0) and a leaf. -/
  | help (i b : ℕ) (k : A) (lf : Leaf P A)
  /-- A relay on dealing number `b` of dealer `i`. -/
  | relay (i b : ℕ) (xs : List A)
  | echo (e : Entry P A)
  /-- The frame of rule O1 toward the king. -/
  | toKing (st : Step) (xs : List A)
  /-- The frame of rule O1 from the king. In run 2 it holds the values of rule M3. -/
  | fromKing (st : Step) (run : ℕ) (xs : List A)
  /-- The frame of rule O2. -/
  | shown (st : Step) (xs : List A)
  /-- The frame of rule K1. -/
  | part (st : Step) (xs : List A)
  /-- The frame of rule K3. -/
  | sums (st : Step) (xs : List A)
  /-- The frame of rule K4. -/
  | digest (dg : Digest P A)
  /-- The frame of rule K5. It holds a check. -/
  | check (st : Step) (pf : Proof P A)
  /-- The vector of rule M1, with its fresh bytes `salt`. -/
  | mulVec (st : Step) (xs : List A) (salt : ℕ)
  /-- The proof of rule M2. -/
  | proof (st : Step) (pf : Proof P A)
  /-- A frame of rule P4 on the proof of prover `j`. -/
  | proofEcho (st : Step) (run j : ℕ) (pf : Proof P A)
  /-- A frame of rule P4 on the proof of prover `j`. -/
  | ends (st : Step) (run j : ℕ) (xs : List A)
  deriving DecidableEq

/-- A frame of a session. Under rule R4, a frame carries the positions of both sender and receiver, each with its life. -/
structure Frame (P A : Type) where
  sid : Sid P A
  /-- The position of the sender. -/
  src : ℕ
  /-- The life of the sender. -/
  srcLife : ℕ
  /-- The position of the receiver. -/
  dst : ℕ
  /-- The life of the receiver. -/
  dstLife : ℕ
  /-- The content of the frame. -/
  pay : Pay P A
  deriving DecidableEq

/-- A message that travels between parties. By rule R4, `give` messages, acknowledgements and endorsements of rule S4 need
no join, no hello and no life of the target. Endorsements need no lives at all. None of the three counts as a frame of
a member. The model also leaves out the member's life in a `give` and in an acknowledgement. This changes no run that
a claim reads: an honest `give` leaves only from a member under its listed life, and a corrupt sender may name that
life anyway. -/
inductive Msg (P A : Type) where
  /-- A frame of a session. -/
  | frame (fr : Frame P A)
  /-- The target's position `j` together with the sender's points of the target's share and openings. -/
  | give (s : Sid P A) (j : ℕ) (x : Share A)
  /-- An acknowledgement or an endorsement `b`, together with its signer `q`. -/
  | obj (q : P) (b : Signed P A)
  deriving DecidableEq

/-- What the points of a step read in public (rule R8). -/
structure Pub (P A : Type) where
  /-- The held DEALs that the step reads, with DEAL 1 first. In run 1 this is DEAL 1 alone. In run 2 it is DEAL 1, DEAL 2
  and, if rule X3 calls for it, DEAL 3 (box M). -/
  deals : List (Stmts P A)
  /-- For a step of an attempt set that serves MSG j, the held messages of the indices 1 to j. The earlier messages matter
  because they decide which earlier attempt sets gave a signature (rule C1). -/
  msgs : List ℕ
  /-- The acknowledgements of the held FIX. -/
  acks : Option (Acks A)
  /-- The taken values of earlier steps, each listed with its step. -/
  vals : List (Step × List A)
  deriving DecidableEq

/-- An object that a party approves. By rule R15, approval covers a whole object, and there are three kinds. The first is
a message with its context under one key. The second is a committee as a whole list, with its `t` and `f`. The third
is a task with its kind, tag, output and committees. -/
inductive Task (P A : Type) where
  /-- A message `m` to sign under the key `key`. -/
  | msg (key : A × A) (m : ℕ)
  /-- A committee `r`, approved as a whole list together with its `t` and `f`. -/
  | committee (r : Committee P)
  /-- A task with its kind `k`, its tag, its optional output `o` and the two committees `r` and `r'`. The specification
  approves the hash of the output. The model holds the output itself, since it treats hashes as ideal. -/
  | task (k : Kind) (tag : ℕ) (o : Option (Out P A)) (r r' : Committee P)
  deriving DecidableEq

/-- What a process holds in memory. The header `H` in a fact names the number of its dealing. -/
inductive Fact (P A : Type) where
  | ok (x : Task P A)
  | holds (o : Out P A)
  /-- The process joined session `s` at position `j`. The share `x` holds its share, and its openings if the session has
  an output. -/
  | joined (s : Sid P A) (j : ℕ) (x : Share A)
  /-- A frame that waits for the test of rule R4, with the receiver's position `l`. -/
  | made (s : Sid P A) (l : ℕ) (pay : Pay P A)
  | sent (s : Sid P A) (l : ℕ) (pay : Pay P A)
  /-- A frame that the process keeps. -/
  | got (s : Sid P A) (h : ℕ) (pay : Pay P A)
  /-- The keys and header `H` of a dealer. -/
  | dealt (s : Sid P A) (keys : List (List A)) (H : Header P A)
  /-- The own header `H` of dealer `i`, by rule D6. -/
  | first (s : Sid P A) (i : ℕ) (H : Header P A)
  /-- A key and an item of dealer `i` under header `H` that passed the checks. -/
  | good (s : Sid P A) (i : ℕ) (H : Header P A) (key item : List A)
  /-- The value k_l(0) of dealer `i` that a rebuild let the process use, by rule D14. -/
  | keyed (s : Sid P A) (i : ℕ) (H : Header P A) (k : A)
  /-- The points of dealer `i` that are in use, in the order of the plan. -/
  | pts (s : Sid P A) (i : ℕ) (H : Header P A) (xs : List A)
  | said (st : Stmt P A)
  /-- The process convicted dealer `i` in dealing `b`, and `q` is the dealer's party, by rule D14. -/
  | failed (s : Sid P A) (b i : ℕ) (q : P)
  | echoed (e : Entry P A)
  | held (e : Entry P A)
  /-- Records what the points of step `st` read in run `run`. No rule of the specification reads this fact except the test
  that a step runs once in a run. -/
  | used (s : Sid P A) (st : Step) (run : ℕ) (pub : Pub P A)
  /-- The process acted as king of step `st` in run `run`. -/
  | king (s : Sid P A) (st : Step) (run : ℕ)
  /-- The values of step `st` that the process decoded or took, by rules O1, O2, K7 and M4. -/
  | opened (s : Sid P A) (st : Step) (xs : List A)
  /-- A fact about `dg`, the digest of rule K4, for its echo. -/
  | digestEchoed (dg : Digest P A)
  /-- A fact about `dg`, the digest of rule K4, for its hold. -/
  | digestHeld (dg : Digest P A)
  /-- Records the fallback of rule K9 in session `s`. -/
  | fellBack (s : Sid P A)
  /-- The check or proof `pf` that the member at position `j` made for step `st` in run `run`. -/
  | proved (s : Sid P A) (st : Step) (run j : ℕ) (pf : Proof P A)
  /-- A fact about the proof `pf` of prover `j` for step `st` in run `run`, for its echo. -/
  | proofEchoed (s : Sid P A) (st : Step) (run j : ℕ) (pf : Proof P A)
  /-- A fact about the proof `pf` of prover `j` for step `st` in run `run`, for its hold. -/
  | proofHeld (s : Sid P A) (st : Step) (run j : ℕ) (pf : Proof P A)
  /-- Records the proof `pf` under which member `j` showed its ends. -/
  | endsOn (s : Sid P A) (st : Step) (run j : ℕ) (pf : Proof P A)
  /-- The values of F', G' and S' at `j`, as decoded. -/
  | ends (s : Sid P A) (st : Step) (run j : ℕ) (xs : List A)
  /-- Records the digest whose sums the member took. -/
  | tookSums (dg : Digest P A)
  /-- A check `pf` of position `j` that the take of sums read, by rule K7. -/
  | tookCheck (s : Sid P A) (st : Step) (j : ℕ) (pf : Proof P A)
  /-- A vector `xs` of prover `j` that the king at position `k` took. The fact also records the DEALs `D` and the proof
  `pf` that the king's tests read. -/
  | took (s : Sid P A) (st : Step) (j k : ℕ) (D : List (Stmts P A)) (pf : Proof P A) (xs : List A)
  /-- A kept give of share `x` from party `q`. -/
  | given (q : P) (s : Sid P A) (x : Share A)
  | decoded (s : Sid P A) (x : Share A)
  | obj (q : P) (b : Signed P A)
  /-- A signature `x` on MSG `j`. -/
  | result (s : Sid P A) (j : ℕ) (x : A)
  deriving DecidableEq

variable {P A : Type}

namespace Committee

variable (r : Committee P)

/-- The empty committee, with no parties and both counts zero. By rule J2 it is the target of a signing session. -/
def empty : Committee P := ⟨[], 0, 0⟩
/-- The size `n` of the committee, that is the number of positions. -/
def n : ℕ := r.ps.length
/-- The count `a`, the minimum of `f` and `n - t`. -/
def a : ℕ := min r.f (r.n - r.t)
/-- The degree `d = f + a` of shares. -/
def d : ℕ := r.f + r.a
/-- The party at position `j`. Position 0 and positions above `n` have no party. -/
def party (j : ℕ) : Option P := if j = 0 then none else r.ps[j - 1]?

end Committee

/-- By box D, the number `b` of the dealing. It is one more than the count of the DEALs before it. -/
def Header.b (H : Header P A) : ℕ := H.prev.length + 1

/-- The shape of DEAL 1 in a list of the shapes of DEALs. An empty list gives a default shape. -/
def Shape.first (ys : List Shape) : Shape := ys.headD ⟨0, false, 0⟩

/-- The statements of DEAL 1 that a step reads. They are empty if the step reads no DEAL. -/
def Pub.deal (pub : Pub P A) : Stmts P A := pub.deals.headD []

/-- The message of the MSG that a step of an attempt set serves. Messages are numbers. -/
def Pub.msg (pub : Pub P A) : Option ℕ := pub.msgs.getLast?

/-- The number of the attempt that a step belongs to. Only the steps `w`, `psi` and `lam` belong to an attempt. -/
def Step.attemptNo : Step → Option ℕ
  | .w r | .psi r | .lam r => some r
  | _ => none

def Out.chain (o : Out P A) : List (Head P × Body P A) := (o.sid.hd, o.body) :: o.sid.src

/-- The number of chunks of an output. The values of an output with a key are s1, in one chunk. The values of a blank
output are s1, s2 and 12 values ω, in three chunks filled with zeros. Chunk 0 is s1. -/
def Body.chunks (y : Body P A) : ℕ := if y.key.isSome then 1 else 3

namespace Sid

variable (s : Sid P A)

/-- The output of the session, if it has one. -/
def out : Option (Out P A) :=
  match s.src with
  | [] => none
  | x :: rest => some ⟨⟨x.1, rest⟩, x.2⟩

/-- By rule J2, the committee of the session's output. A session without an output, as in key generation, takes its target
instead. -/
def committee : Committee P :=
  match s.src with
  | [] => s.hd.target
  | x :: _ => x.2.committee

/-- The oldest session of the chain, which made the blank output. In key generation it is the session itself. -/
def origin : Sid P A :=
  match s.src.getLast? with
  | none => s
  | some x => ⟨x.1, []⟩

/-- The size `n` of the session's committee. -/
def n : ℕ := s.committee.n
/-- The count `f` of the session's committee. -/
def f : ℕ := s.committee.f
/-- The threshold `t` of the session's committee. -/
def t : ℕ := s.committee.t
/-- The count `a` of the session's committee. -/
def a : ℕ := s.committee.a
/-- The degree `d` of the session's committee. -/
def d : ℕ := s.committee.d
/-- The size `n'` of the target committee. -/
def n' : ℕ := s.hd.target.n
/-- The count `f'` of the target committee. -/
def f' : ℕ := s.hd.target.f
/-- The count `a'` of the target committee. -/
def a' : ℕ := s.hd.target.a
/-- The degree `d'` of the target committee. -/
def d' : ℕ := s.hd.target.d
/-- The positions 1 to `n`. -/
def positions : List ℕ := List.range' 1 s.n
/-- The positions 1 to `n'` of the target committee. -/
def positions' : List ℕ := List.range' 1 s.n'
/-- The party at position `j` of the session's committee. -/
def party (j : ℕ) : Option P := s.committee.party j
/-- The party at position `j` of the target committee. -/
def party' (j : ℕ) : Option P := s.hd.target.party j
/-- The listed life of position `j`, if it has one. Position 0 has none. -/
def life (j : ℕ) : Option ℕ := if j = 0 then none else (s.hd.lives[j - 1]?).join
/-- By rule J2, the members are the positions that have a listed life. -/
def members : List ℕ := s.positions.filter fun j => (s.life j).isSome
/-- By rule J2, `m` counts the members. -/
def m : ℕ := s.members.length
/-- The key of the session's output, if the session has an output with a key. -/
def key : Option (A × A) := s.out.bind (·.body.key)
/-- The number of chunks of the session's output. It is 0 if the session has no output. -/
def chunks : ℕ := (s.out.map (·.body.chunks)).getD 0
/-- The number of chunks of the output that the session makes. A key generation makes a blank output with three chunks. In
a resharing the values of the new output are s1, in one chunk. -/
def chunks' : ℕ := if s.hd.kind = .keygen then 3 else 1
/-- The session is a resharing from a blank output, as in step 4 of the rules on outputs. -/
def fromBlank : Bool := decide (s.hd.kind = .reshare) && s.out.any fun o => o.body.key.isNone

end Sid

/-- The list holds distinct positions from 1 to `n`. -/
def positionSet (n : ℕ) (js : List ℕ) : Bool := decide js.Nodup && js.all fun j => decide (1 ≤ j ∧ j ≤ n)

/-- By rules R3 and R9, the list holds distinct members of the session. -/
def memberSet (s : Sid P A) (js : List ℕ) : Bool := decide js.Nodup && js.all fun j => decide (j ∈ s.members)

/-- The position of party `p` in committee `r`. A party outside the committee has no position. -/
def positionIn [DecidableEq P] (r : Committee P) (p : P) : Option ℕ := if p ∈ r.ps then some (r.ps.idxOf p + 1) else none

/-- The decision that an entry makes, together with its session. Only DEAL, MSG and FIX entries are decisions. -/
def Entry.dec : Entry P A → Option (Sid P A × Dec)
  | .deal s b _ => some (s, .deal b)
  | .msg s j _ => some (s, .msg j)
  | .fix s _ => some (s, .fix)
  | _ => none

/-- By rule R4, the part of a frame's name that its content gives: the type, the dealing or the step with its run, the
index, count or attempt set, and the position that the frame belongs to. The four places hold the type, the step, the
dealing's number or the step's run, and the index, count, dealer or prover. A step of an attempt carries the number of
the attempt. -/
abbrev Name := ℕ × Option Step × ℕ × ℕ

/-- Rule R4: this gives the name of a frame's content. The frame itself holds the sid and both positions with their lives.
The name is a tuple of four parts. The first is a number that fixes the kind of content. The second is an optional
step, which is present only for content tied to a step. The last two are numbers that the content supplies. -/
def Pay.name : Pay P A → Name
  | .hello => (0, none, 0, 0)
  | .deal H .. => (1, none, H.b, 0)
  | .forward i H _ => (3, none, H.b, i)
  | .stmt st => (4, none, st.b, st.count)
  | .complaint i b _ => (5, none, b, i)
  | .help i b .. => (6, none, b, i)
  | .relay i b _ => (23, none, b, i)
  | .echo (.deal _ b _) => (7, none, b, 0)
  | .echo (.msg _ j _) => (8, none, 0, j)
  | .echo _ => (9, none, 0, 0)
  | .toKing st _ => (10, some st, 1, 0)
  | .fromKing st run _ => (11, some st, run, 0)
  | .mulVec st .. => (12, some st, 2, 0)
  | .proof st _ => (13, some st, 2, 0)
  | .proofEcho st run j _ => (14, some st, run, j)
  | .ends st run j _ => (15, some st, run, j)
  | .shown st _ => (16, some st, 1, 0)
  | .ask H _ => (17, none, H.b, 0)
  | .answer b .. => (18, none, b, 0)
  | .part st _ => (19, some st, 1, 0)
  | .sums st _ => (20, some st, 1, 0)
  | .digest dg => (21, some dg.st, 1, 0)
  | .check st _ => (22, some st, 1, 0)

end Gyre.Async
