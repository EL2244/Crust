import MoulinMajority.Sealed.Adaptive.OnBytes.Game
import MoulinMajority.Sealed.Adaptive.Moves.Process
/-! # The sealed game on bytes, with key generation, resharing and falls

The game of `Sealed/OnBytes/Moves/Game` on the types of the game with falls: key generation, resharing, batches and six-round online phases of all committees
under the sealed layer, with the labels, inputs, encodings and samplers of specs/moulin-majority-bytes.md, and a KEM that all can run. These are the bytes of
that file where the indices of a committee are 1 to N. The machines start with the seeds of their KEM keys and their hedges, and the bytes of each committee
list the
public keys of its members. Each point of `Moves/Process` that bytes name is computed from Hash, XOF and PRF. These are random oracles, and outputs of XOF and PRF are cut at 2^25 bytes. Other points lie in spare tables, which the adversary
may read. The adversary is the network and the coordinator. It writes tasks, replies, handed tags, requests and reports as bytes, names approvals and the public
part for a new party as values, picks the period and the seed of each draw, and copies processes. Here all machines start honest, and between two steps the
adversary may let
any machine fall. The paper is proofs/resets-moulin-majority.md.

*Words.* A fall is an adaptive corruption, and a machine stands until it falls. A committee with threshold T bears f = (T - 1)/2 falls, rounded down. A key run is a key generation or a resharing, which moves a key. A bid is an input to a
machine that needs no approval. A session is what one identifier names. The steps of a machine in a session lie on one line if no two of them start from one state of the session, so also if there are none. The description of a committee is
its string of bytes. The hedge is the secret under which a machine derives its values from a supplied draw. Late pads and wide integers are secret masks of key runs. A task is fit if it has at least T parties of one committee, 4 to 32
attempts in fours and the sizes of its packing in a batch, and another committee with members in a resharing.

*What a fall shows.* It shows the seed of the machine's KEM key, its hedge and spare keys, each ciphertext that it made with its secret, each share that it ever stored with the names of its pair keys, its approvals, and the memory of each
of its processes, also of those that have ended. The memory is that of the model: the task, the source of the draw, the hashes, the replies as read, streams and late pads as field elements, dithers, wide integers and shares. Nothing is
erased, so old shares show too, and the recorded key runs of the machine open. Draws, coins, pair keys, run keys, the seeds of dithers and the bytes of streams are not in the state. They follow from it and from the recorded inputs by Decaps
and calls of the oracles. These calls count among those of the adversary, up to about 2^73 at 2^59 steps (by hand), and the reductions program their answers at the fall (`Moves/Statement`). The Rust code also holds bytes that the model
drops, such as refused words and buffers. By hand these too are values of the shown seeds and the recorded inputs, and no claim counts the calls that rebuild them. The key of a tagged store is absent. So are the fresh bytes from which the
specification derives seed and hedge (first bytes in the paper, where a fall shows them). The bounds fit a seed and a hedge that are drawn directly. For the derivation they need the erasure of these bytes or one more hop, and neither has a
term. The adversary speaks for the machine from then on.

*What is refused.* No first fall is refused, also past the bound f. The game answers nothing to a second fall, to a step of a fallen machine, to a second command under one number at a machine, and to a read of the directory in the name of a
standing machine. A machine refuses the following inputs, which change nothing.
- A command to make or to move a key. Bids start key runs.
- A start at a place that holds a process, on bytes that name no task, or on a task that is not fit or does not name the party.
- A start if two members of its committees have one public key, or if the task does not hold the hashes of its committees and, outside key generation, of its key.
- A start of a batch, or of a resharing by an old party, on a sharing that the machine has not stored under the name in the task.
- A start in a wrong role. A bid names a public part exactly if it starts a new party, which lies outside the old set of a resharing.
- A resharing whose two committees have one hash, or whose new committee is not in the set-up. This refusal is all that stands for the approval of a move.
- A copy onto a place that holds a process.
- A request with no approval or with no ready batch, a plain request with four parts, which is the inner form for key files, and a plain request whose message begins with 255. A bid of its own opens the phase that signs a key file, on an
  approval like any other. Its message must be 255 and the hash of a report on the sharing of the batch, with any old name.
- A request that names another identifier, a phase in use, no attempt, more than 32 attempts, attempts that do not rise, or an attempt that is spent.
- In a key run, each input that is no reply, and a reply out of turn. Each input to a process that has ended.

A reply that cannot be read or that fails a test ends a key run, with no word and no complaint. Once the identifier is formed, this is a step of the session. Batches and phases end as in `Sealed/Adaptive/OnBytes/Game`. The specification
refuses more: a key run with no approval, a second share for one description, a move toward a lower order number, and a KEM key of a wrong form. Here a committee makes any number of keys, and a key may move back.

*The budget, the caps and the trust* are read at the end, over all committees and keys. The budget has two parts. At most f members of each committee have fallen, also of a committee whose key has moved on, so Corollary H of the paper is
left out. Each session has an eligible party that never fell and whose steps lie on one line: a signer of a batch, or any party of a key run. The caps count the identifiers of key runs. The trust asks that each new party started on a public
part that a party had stored under the name in the task while it stood. No machine tests this. It stands for the key file and for the comparison of keys by the operators, and it also fixes two numbers of a sharing that no bytes hold
(`Moves/Process`). One failure anywhere voids the claims on all keys for good. Where the budget fails, the paper gives up only the key of that session or the
keys of that committee (rule 10 in the proof of Theorem E). It takes the trust as a premise of its game and the numbers of key runs as counts in its bound. The
adversary can cause a failure at will and with no approval. Each of these suffices:
- one start of a new party on a public part that nobody stored,
- four steps at each member of one committee (a start, a copy or a second start on the same draw, and one reply to both), which are 12 steps at N = 3, or 260 steps and 63 falls at T = N = 128,
- once a key is stored, the same four steps at each of T signers of one batch,
- f + 1 falls in any committee, also one that holds no key (2 at T = 3),
- about 2^24 steps at one machine, which pass the cap of 2^23 key generations.

`Moves/Witness` states the first, the second and the fourth as controls (`Untrusted`, `Spoilt`, `PastBound`), and that a failure lasts and makes both goals false (`Lasts`). The third and the fifth are by reading.

*The goals.* A forgery is a decoded signature on M′ under Verify_internal with at most 55 hints, under a sharing that a party stored while it stood. A message is excused by one signing set with the approval of one request from each of its
members that never fell. The request names the signers and the attempts, of which there may be none, where an approval of the specification names the signers as an option and never the attempts. It names the public key, the committee and
the key generation, and not the sharing, which the specification names. One committee can hold several sharings of one key here, so approvals under different names of these open phases and excuse together. The request may stand for any
stored sharing with the same identifier of key generation, also in another committee or under another public key. The excuse is read at the end and at approval, where the paper reads the start of the phase. So T - f approvals and f falls, also later ones, excuse a
message with no session. A key moves with no approval to any other committee of the set-up, so T and f are those of the weakest committee. If one has T = 3, two approvals and one fall there excuse a message under a key that 128 machines
made, once it has moved there (`NewExcuses` in `Moves/Witness`). The paper counts only the committees toward which a standing old party approved a move. An approval is never spent, so strong and one-more forgeries are outside. An approval
of the message of a key file excuses it, whatever report it hashes. A secret key counts under a stored sharing, and a share counts if its holder never fell. One
ciphertext with two secrets that one machine made for one party counts as a win in each goal, also
outside the budget, the caps and the trust.

*Left out.* All KEM keys come from the honest generation, one for each machine for life, so no key is chosen or copied. The KEM calls none of the oracles. Seeds and hedges are uniform. Spare pair keys and spare tables are artefacts of the
model. The set-up deals a spare key to each pair, which no bytes give. By reading, it serves only tags that are never printed, streams toward machines outside a run, and the pair of a party with itself. No claim says that words and shares
are the same at all spare keys. Each committee has one description, whose sizes and free bytes are fixed before the oracles, and no machine sits in two committees. H is cut at 256 bytes, and the term for SampleInBall (2^-182 at 2^128 calls,
`Model/ShortChallenge`) is not joined. The tie weights have their own oracle. Absent are approvals and certificates of key runs, the output of reports, the reading of key files, order numbers, erasure, expiry, the clock, a fall inside a
step, a read that is no fall, key consistency, identification, liveness, three rounds and helped Moulin. The static forms with a tested start of new parties (`Vetted` and `Filed` in `Sealed/OnBytes/Moves`) have no copy under falls. Neither
has the bound on a store that comes before the steps of all honest parties of its run (`Gate` there). The other limits of `Sealed/OnBytes/Moves/Game` hold, but for static corruption and the two leading bytes of the hash of a task. The cap
of 256 committees in `Sealed/OnBytes/Moves/Statement` is gone. No claim says that a history of the specification with a move is a run of this game. The tie to the Rust code lies apart, in `ties/Refine/MoulinSealedBound/AdaptiveMoves`, with
limits of its own. The claims are upper bounds. `Moves/Witness` says which premises can be met and has a run at chosen tables that makes a key and moves it across falls. One run signs after a move, on 3 + 3 machines and outside the caps of
the premises (`Moves/Witness/SignsStatement`). In these runs the first store of the moved sharing comes after steps 0 to 4 of each member of both committees that has not fallen by then (`Handover`). -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Adaptive.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α : Type}

/-- The 96 free bytes of each committee. -/
structure Site where (context : ℕ → Bytes)
variable (T : Site)
/-- The bytes of committee ρ under the public keys pk. -/
def Site.bytes (pk : Party G → Bytes) (ρ : ℕ) : Bytes :=
  [G.threshold ρ, #(G.members ρ), 97].map (.ofNat 256) ++ ((G.members ρ).sort (· ≤ ·)).flatMap pk ++ T.context ρ
/-- The task with no key that the parts name between the committees ρ and ρ', with the name of its sharing. The hashes are tested apart. -/
def shape : List Bytes → ℕ → ℕ → Option (Task G × Bytes)
  | version :: [kind] :: [K] :: _ :: listed :: name :: more, ρ, ρ' =>
    let S := (G.members ρ).filter fun i => listed.tail.contains (.ofNat 256 (G.point i)); let key : KeyInfo := ⟨0, 0, ρ, 0, 0⟩
    let l := (S.sort (· ≤ ·)).map G.point
    if version = text "moulin-m-1" ∧ listed = (if kind.val = 3 then le 1 l.length ++ l.flatMap (le 2) else counted l) then match kind.val, more with
      | 1, [s] => if K = 0 ∧ name = [] ∧ S = G.members ρ ∧ s = text "sealed" then some (.keygen ρ, []) else none
      | 2, [_, s] => if s = text "sealed" then some (.batch S key ⟨K, 0, 0⟩, name) else none
      | 3, [_, _, s] => if K = 0 ∧ name.length = 64 ∧ s = text "sealed" then some (.reshare S key ρ', name) else none
      | 4, [[slots, w], _, s] => if slots ≠ 0 ∧ s = text "sealed" then some (.batch S key ⟨K, slots, w⟩, name) else none
      | _, _ => none
    else none
  | _, _, _ => none
/-- The formats of OnBytes/Wire, the ciphertexts of the first reply, and the KEM. -/
def gear (K : MoulinMajority.Kem) (G : Setup) : Gear G :=
  { (⟨.ret ((), fun _ => false), fun _ _ => 0, 0, [], fun _ => []⟩ : Setting G Unit).wire with
    shape := shape
    cts := fun t i y => (ownCut (linkAt t 0 i) y).map fun x j => (x.ps.find? (·.1.2 = j)).elim 0 fun z => block 1568 z.2 0
    K := K }

/-- H, ExpandA and the tie weights; Hash, XOF and PRF; and the spare tables. -/
abbrev Octet (G : Setup) := Ora ⊕ Fun ⊕ Spot G ⊕ More G
abbrev Octet.Ans (G : Setup) : Octet G → Type := Two Ora.Ans (Two Fun.Ans (Two Spot.Ans More.Ans))
def Octet.law (G : Setup) : (z : Octet G) → PMF (Octet.Ans G z) := laws Ora.law (laws Fun.law (laws Spot.law More.law))
abbrev Octets (G : Setup) := Prog (Octet G) (Octet.Ans G)
def fn (f : Fun) : Octets G f.Ans := .ask (.inr (.inl f)) .ret
/-- Numbers in two bytes, and parts in one byte or two. -/
def inTwo : Labels G → Option (Bytes × Bytes) | (.inl a, .inl b) => if a < 2 ^ 16 ∧ b < 2 ^ 16 then some (le 2 a, le 2 b) else none | _ => none
def inParts : Labels G → Option (Bytes × Bytes)
  | (.inl a, .inl b) => if a < 256 ∧ b < 256 then some (le 1 a, le 1 b) else
    if 2 ^ 16 ≤ a ∧ a < 2 ^ 17 ∧ 2 ^ 16 ≤ b ∧ b < 2 ^ 17 then some (le 2 (a - 2 ^ 16), le 2 (b - 2 ^ 16)) else none
  | _ => none
/-- The strings are fewer than 2^64 and have less than 2^64 bytes. -/
def Brief (y : List Bytes) : Prop := y.length < 2 ^ 64 ∧ ∀ p ∈ y, p.length < 2 ^ 64
variable (pk : Party G → Bytes)
/-- The input of a point that one call answers. -/
def Site.input : Spot G → Option Fun
  | .hash (.rid parts row) => let y := parts ++ row.map List.ofFn; let ρ := (parts.headD []).length
    if Brief y ∧ parts.getLast? = some (text "sealed") then some (hashIn "rid" y) else
    if parts = [List.replicate ρ 0] ∧ row = [] ∧ (G.members ρ).Nonempty ∧ Brief [T.bytes pk ρ] then some (hashIn "cohort" [T.bytes pk ρ]) else none
  | .hash (.view th common row) => let y := row.flatMap List.ofFn
    if Brief [common, y] then some (hashIn "view" [List.ofFn th, common, y]) else none
  | .hash (.next th common) => let y := common.map (Fin.ofNat 256)
    if Brief [y] ∧ ∀ n ∈ common, n < 256 then some (hashIn "view" [List.ofFn th, y]) else none
  | .hash (.opening th ts msg) => if Brief [msg] ∧ ts.length < 256 ∧ ∀ τ ∈ ts, τ < 256 then some (hashIn "sign" [List.ofFn th, counted ts, msg]) else none
  | .hash (.part y) => if Brief [y] then some (xofIn "private" [y]) else none
  | .keyed k (.run rid n) => (inParts n).map fun p => prfIn k "run" [List.ofFn rid, p.1, p.2]
  | .keyed k (.echo n th (.inl x)) => if Brief [x.1, x.2] then (inParts n).map fun p => prfIn k "echo" [x.1, p.1, p.2, List.ofFn th, x.2] else none
  | .keyed k (.mark l n v) => (inTwo n).map fun p => prfIn k l.tag [p.1, p.2, List.ofFn v]
  | .draw hedge s => if s.1 < 2 ^ 80 then
      some (prfIn hedge "sealed draw" [[.ofNat 256 (s.1 / 2 ^ 64), .ofNat 256 (s.1 / 2 ^ 72)], le 8 (s.1 % 2 ^ 64), List.ofFn s.2]) else none
  | .nonce dr i p => if Brief [pk i] ∧ p < 2 ^ 64 then some (prfIn dr "sealed nonce" [pk i, le 8 p]) else none
  | .secret dr i p => if Brief [pk i] ∧ p < 2 ^ 64 then some (prfIn dr "sealed secret" [pk i, le 8 p]) else none
  | .seeds sv th n => if n < 2 ^ 16 then some (prfIn sv "sealed seed" [List.ofFn th, le 2 n]) else none
  | .bindKey rk rid n => (inTwo n).map fun p => xofIn "key" [List.ofFn rk, List.ofFn rid, p.1, p.2]
  | .bindSeed seed nonce n c => if n < 2 ^ 16 then some (xofIn "seed" [List.ofFn seed, List.ofFn nonce, le 2 n, le 2 c]) else none
  | .markHash v a b y => if a < 2 ^ 16 ∧ b < 2 ^ 16 then some (xofIn "sealed tag hash" [List.ofFn v, le 2 a, le 2 b, List.ofFn y]) else none
  | .cover l sum v n => if n < 2 ^ 16 then some (xofIn l.stream [List.ofFn sum, List.ofFn v, le 2 n]) else none
  | .audit rid word => if Brief [word] then some (xofIn "audit" [List.ofFn rid, word]) else none
  | _ => none
/-- The input of the stream for the use u, modulo q if h is set, of stream j of a dither and of the wide integers, and of a late pad. -/
def streamIn (rk : Dig) (n : Labels G) (u : Use) (h : Bool) : Option Fun := match n with
  | (.inl a, .inl b) => if a ≤ 256 ∧ b ≤ 256 then (StreamId.input (u, h, .ofNat _ a, .ofNat _ b)).map fun y => xofIn y.1 (List.ofFn rk :: y.2) else none
  | _ => none
def ditherIn (seed rid salt : Dig) (n : ℕ) (c : Fin 64) (j : Fin 8) : Fun := xofIn "dither" [List.ofFn seed, List.ofFn rid, List.ofFn salt, le 2 n, le 2 c, le 2 j]
def wideIn (key : Dig) (j : Fin 4) : Fun := xofIn "draw" [List.ofFn key, text "wide", le 2 j]
def padIn (k rid : Dig) (n : Labels G) (h : Bool) : Option Fun := (inParts n).map fun p => prfIn k "pad" [List.ofFn rid, p.1, p.2, le 8 (modulus h)]
/-- A point takes the first bytes of the answer, and seed c is block c of 64 bytes. -/
def cutSpot : (x : Spot G) → (ℕ → Fin 256) → x.Ans
  | .keyed _ (.run ..), u | .hash _, u | .draw .., u | .nonce .., u | .secret .., u | .markHash .., u => fun k => u k
  | .keyed _ (.echo ..), u => fun k => u k
  | .keyed _ (.mark ..), u => fun k => u k
  | .seeds .., u => fun c k => u (64 * c + k)
  | .bindKey .., u | .bindSeed .., u => fun k => u k
  | .cover .., u | .audit .., u => fun k => u k
  | .streams .., _ => 0
  | .dither .., _ => 0
/-- Values in a field from the stream at an input, if there is one. -/
def drawnAt (f : Option Fun) (h : Bool) : Octets G (Option Drawn) := f.elim (pure none) fun f =>
  (fun y => some fun n => Stream.draw (fun k => bytesOf f y k) (modulus h) n) <$> fn f
/-- The value at a point. -/
def Site.value : (x : Spot G) → Octets G x.Ans
  | .streams rk n => .ask (.inr (.inr (.inl (.streams rk n)))) fun w => do
      let v ← uses.mapM fun u => Prod.mk <$> drawnAt (streamIn rk n u false) false <*> drawnAt (streamIn rk n u true) true
      pure fun u k => let y := v.getD (uses.idxOf u) (none, none)
        (y.1.elim (w u k).1 fun d => (d k : Moulin.Fp), y.2.elim (w u k).2 fun d => (d k : Fq))
  | .dither seed rid salt n c => if n < 2 ^ 16 then each 8 fun j => fn (ditherIn seed rid salt n c j) else .ask (.inr (.inr (.inl (.dither seed rid salt n c)))) .ret
  | x => (T.input pk x).elim (.ask (.inr (.inr (.inl x))) .ret) fun f => (fun y => cutSpot x (bytesOf f y)) <$> fn f
variable (cx : ℕ → Bytes)
/-- The parts name the task t and hold the hashes cx of its committees. -/
def Names (t : Task G) (parts : List Bytes) : Prop := Brief parts ∧ Brief [encode parts] ∧ (shape parts t.committee (target t)).map (·.1) = some t ∧
  (G.members t.committee).Nonempty ∧ (G.members (target t)).Nonempty ∧ parts.getD 3 [] = cx t.committee ∧ (t matches .reshare .. → parts.getD 6 [] = cx (target t))
/-- The input of a half of a pair key, of coins, of the key of the wide integers and of the hash of a task. -/
def further : More G → Option Fun
  | .half k y => some (.prf k (label "pair") y)
  | .coins sv d i j => if Names cx d.t d.parts ∧ i ∈ everyone d.t ∧ j ∈ everyone d.t ∧ Brief [pk j] then
      some (prfIn sv "sealed coins" [encode d.parts, le 2 (number d.t.receivers i), le 2 (number d.t.receivers j), pk j]) else none
  | .source seed => some (xofIn "source" [List.ofFn seed, [], le 8 3])
  | .context parts ρ ρ' => if ∃ S key, key.committee = ρ ∧ Names (G := G) cx (.reshare S key ρ') parts then some (hashIn "task" parts) else none
  | _ => none
/-- A further point takes the first bytes of the answer. -/
def cutMore : (x : More G) → (ℕ → Fin 256) → x.Ans
  | .source _, u | .context .., u => fun k => u k | .half .., u => fun k => u k | .coins .., u => fun k => u k | .wide _, _ => 0 | .pad .., _ => 0
def valueMore : (x : More G) → Octets G x.Ans
  | .wide key => each 4 fun j => fn (wideIn key j)
  | .pad k rid n => .ask (.inr (.inr (.inr (.pad k rid n)))) fun w => do
      let u ← drawnAt (padIn k rid n false) false; let v ← drawnAt (padIn k rid n true) true
      pure fun x => (u.elim (w x).1 fun d => (d x : Moulin.Fp), v.elim (w x).2 fun d => (d x : Fq))
  | x => (further pk cx x).elim (.ask (.inr (.inr (.inr x))) .ret) fun f => (fun y => cutMore x (bytesOf f y)) <$> fn f
def Site.oracle : (z : Oracle G) → Octets G (Oracle.Ans G z)
  | .inl (.inl z) => .ask (.inl z) .ret | .inl (.inr x) => T.value pk x | .inr x => valueMore pk cx x
/-- The hashes of the committees. -/
def Site.cohorts : Octets G (ℕ → Bytes) :=
  (fun v ρ => (G.members ρ).min.elim [] fun j => List.ofFn (v j)) <$> each G.n fun j => fn (hashIn "cohort" [T.bytes pk (G.committee j)])
/-- Open process p on the bytes of a task, a period and a seed, as a new party on a public part if one is named; copy a process; feed it; or open phase k on a report and the request for its key file. -/
inductive Bid | «open» (p : ℕ) (task : Bytes) (period : Fin (2 ^ 64)) (seed : Dig) (joins : Option KeyInfo) | copy (p p' : ℕ) | feed (p : ℕ) (y : Feed)
  | file (p k : ℕ) (report request : Bytes)
def keyHash (key : KeyInfo) : Octets G Bytes := do
  let A ← (.ask (.inl (.a key.rho)) .ret : Octets G Mat); let v := ofQ (nth key.t)
  let image ← fn (hashIn "image" [pack [(true, 1536)] (ofQ (nth (A.app fun n => (v n).2)))])
  List.ofFn <$> fn (hashIn "key" [List.ofFn key.rho, pack [(true, 1536)] v, List.ofFn image])
/-- The start of process p of party i between the committees ρ and ρ'. Their members must have different keys, and the task must be short, hold the hash of its key and, in a resharing, two different hashes of committees. A copy of a process
onto itself stands for a refusal. -/
def startOn (i : Party G) (p : ℕ) (parts : List Bytes) (s : Source) (key : Option KeyInfo) (joins : Bool) (ρ ρ' : ℕ) : Octets G (Order G) :=
  if Set.InjOn pk (G.members ρ ∪ G.members ρ' : Finset _) ∧ (joins → parts.getD 1 [] = [3]) ∧ Brief parts ∧ Brief [encode parts] then match shape (G := G) parts ρ ρ', key with
    | some (.keygen ρ, _), _ => pure (.start p (.keygen ρ) s parts)
    | some (.batch S _ K, _), some key => (fun y => if parts.getD (parts.length - 2) [] = y then .start p (.batch S key K) s parts else .copy p p) <$> keyHash key
    | some (.reshare S _ ρ', _), some key => (fun y => if parts.getD 7 [] = y ∧ (joins ↔ i ∉ S) ∧ parts.getD 3 [] ≠ parts.getD 6 [] then .start p (.reshare S key ρ') s parts else .copy p p) <$> keyHash key
    | _, _ => pure (.copy p p)
  else pure (.copy p p)
/-- The order to the process of party i, which holds the sharings l. The purpose of the draw is the kind of the run and the role.
A fed request with four parts has the inner form of a bid for a key file, so it is refused. OnBytes/Process passes over such a request too. -/
def order (i : Party G) (l : List (Bytes × KeyInfo)) : Bid → Octets G (Order G)
  | .copy p p' => pure (.copy p p')
  | .feed p (.sign k y) => pure (if ((decodeParts y).getD []).length = 4 then .copy p p else .feed p (.sign k y))
  | .feed p y => pure (.feed p y)
  | .file p k report y => let parts := (decodeParts y).getD []
    (fun u => if parts.length = 3 ∧ parts.getD 2 [] = 255 :: List.ofFn u then .feed p (.sign k (encode (parts ++ [report]))) else .copy p p) <$> fn (hashIn "holds" [report])
  | .open p task period seed joins => let parts := (decodeParts task).getD []; let kind := ((parts.getD 1 []).headD 0).val
    let key := joins.or (l.lookup (parts.getD 5 [])); let ρ := if kind = 1 then G.committee i else key.elim 0 (·.committee)
    let ρ' := if kind ≠ 3 then ρ else if joins.isSome then G.committee i else ((univ.filter fun j => cx (G.committee j) = parts.getD 6 []).min.elim ρ G.committee)
    startOn pk i p parts (period + 2 ^ 64 * kind + 2 ^ 72 * joins.isSome.toNat, seed) key joins.isSome ρ ρ'
variable (K : MoulinMajority.Kem)
/-- The scheme on bytes. -/
@[reducible] def onBytes (G : Setup) : Scheme (types G Unit) (Octet G) (Octet.Ans G) where
  In := Bid
  Out := Said G
  State := Store G × Desk G
  Shared := Party G → Bytes
  Ask := Party G
  Ans _ := Bytes
  setup := (layered (gear K G)).setup.via (T.oracle (fun _ => []) fun _ => [])
  card _ i := i
  coins := .pure ()
  step i _ x _ s := onOracles do
    let cx ← T.cohorts s.1.2.pk
    let o ← x.elim (pure ∘ .inl) fun b => .inr <$> order s.1.2.pk cx i (s.2.named.map fun y => (y.1, y.2.1)) b
    (fun y => ((y.1, []), y.2)) <$> (running (gear K G) i s o).via (T.oracle s.1.2.pk cx)
  ideal _ _ j z := pure (z j, z)
  verify pub k msg σ := ((layered (gear K G)).verify pub k msg σ).via (T.oracle (fun _ => []) fun _ => [])
variable {T K}
/-- The record of a run as the goals read it. -/
def asRead (g : Config (onBytes T K G)) : Config (layered (gear K G)) :=
  ⟨⟨g.log.pub, g.log.events.map fun | .step i r x y n => .step i r (x.map id fun _ => .copy 0 0) y n | .corrupt i => .corrupt i⟩, g.state, g.shared⟩
variable (T K)
/-- Any machine may fall at any time. -/
def modelOnBytes (G : Setup) : Model (onBytes T K G) := .adaptive fun c => c.T - 1
/-- The chance of reaching a goal, or of one ciphertext with two secrets for one party, where all machines start honest. The goals call H and ExpandA alone. -/
def reach (win : Goal (layered (gear K G)) α) (A : Threshold.Adversary (onBytes T K G) α) : ℝ :=
  (modelOnBytes T K G).adv (.random (Octet.law G)) ∅ (fun a g => (· ∨ Twice (asRead g)) <$> (win a (asRead g)).via (T.oracle (fun _ => []) fun _ => [])) A
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
