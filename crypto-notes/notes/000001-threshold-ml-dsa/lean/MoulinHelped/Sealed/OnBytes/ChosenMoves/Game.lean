import MoulinHelped.Sealed.OnBytes.Statement
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Layer
/-! # The sealed game of helped Moulin on bytes, with key generation and resharing on keys that corrupt members choose

Key generation and resharing with their tag tests, batches, the deposit and online phases of four and of six rounds, for all committees under the sealed layer, with a KEM that all can run. No signing key and no pair key of two
honest parties comes from a set-up: the machines start with the seeds of their KEM keys and their hedges. A point of `ChosenMoves/Process` that bytes name is computed from Hash, XOF and PRF. Other points lie in spare tables, as in
`OnBytes/Game`, whose limits on batches and phases stay but for these: late pads occur, pair keys and names of sharings are made by the runs, and the witnesses
are those of `ChosenMoves/Witness`. The tie in `Refine/MoulinHelpedSealed/ChosenMoves` carries the bounds to the code, and it alone tests the formats of the
later rounds of key runs and the signs of late pads. Labels, inputs, encodings and samplers are those of specs/moulin-majority-bytes.md and, for the parts that
it leaves to the crate, those of the crate, where the indices of a committee are 1 to N. The tie weights come from their own oracle, and XOF at their label is
unread, so
one real call at this label counts as two calls here. The late pads of key runs and the pads of the deposit and of four rounds are one kind of point, and their contexts alone keep them apart. The term for collisions of Hash among the
added terms pays for a context that equals an identifier or a hash of a key run.

The adversary gives the bytes of committees: at each start of a key generation those of the committee, at an old party of a resharing those of the new committee, and at a new party both. A machine keeps the bytes of the committee beside each
share, and batches and old parties read them there. The keys of corrupt members and the 96 bytes of the context, the order number among them, are the adversary's, anew at each start, and two honest parties may get different bytes. A party refuses
equal keys, equal hashes of the two committees of a move, and a partner's key that fails the test of the KEM. A machine keeps the first two bytes of the hashes of committees and tasks beside the names of its keys, and two such values for one name
count as a win. So does one ciphertext to an honest party with two secrets. Corrupt machines still get a seed, which no step reads.

H is cut at 256 bytes, and the term for a SampleInBall that needs more (2^-182 at 2^128 classical calls, by hand) is not joined. No run without the layer
occurs. A forgery is a decoded signature on M′, tested by Verify_internal with at most 55 hints. A message counts at its approval, where the game of
proofs/resets-moulin-majority.md counts it at the start of its phase. It is excused if all honest parties among some T
members of a committee that stored the key approved it, with these signers and one list of attempts, under the same key generation and the same public key. At f = T - 1 one approval can do so, also by a member that stored nothing. An approval names
neither the sharing, the batch nor the kind of phase (the approvals of the specification name no attempts, and by hand the step to them costs at most twice the steps). It is never spent, so strong and one-more forgeries are outside, and it excuses its message also if
no machine acts on it, as for a string under 255 that is the hash of no report of the signers. It also excuses a signature that appears after the approval was
taken back, expired or was lost with no phase begun, and one on which honest signers began on different batches or in different kinds, so that no phase was
begun by all. That game counts both as forgeries. The goals name a sharing by its public part, so no claim says on which description a key was made or moved,
and an approval under one description excuses a message under all.

*Moves.* A move needs no approval, and T old parties suffice, so at f = T - 1 one honest old party hands the key on. It goes to a committee of the set-up alone, on any description, and may go back. No test relates T or f of two committees. Once one honest
new party has stored, approvals of the new committee excuse, and those of the old one still do. So each key is as safe as the least committee of the set-up. The network names the public part on which a new party starts, and a run wins only if an honest party had stored it under the name in
the task. This trust is an added premise. No machine tests it, the game without bytes has none, and no machine reads a key file. `Filed/CallerStatement` derives the refusal of other starts from key files, behind an ideal caller. `Vetted/Statement` makes it an ideal rule of the game, so that a refused start does not end the claims, and `Gate/Statement` shows that a store comes after the steps of all honest parties of its run. It also fixes the numbers of the run, of the key generation and of the committee, which no bytes hold and
the excuse reads. An old party acts on a share that it stored, so an old party on a planted share is outside. From reply 6 on no old party tags, so copies of new parties can store one share under several names, and no claim says that new parties agree on a name.

*More for the adversary.* Many descriptions, key generations and moves may share one set of honest keys, also after a share was stored, which the specification refuses. Of the old description at a new party the keys at corrupt places and the context are the
adversary's, and the trust covers the name and the public part alone. A corrupt place may list the key of an honest machine of another committee, which runs in its own committee. Runs start with no approval.

*Less for the adversary.* The game refuses bytes that do not list one committee of the set-up with its threshold, its size, its bound f and the true key of each honest member at its fixed place. No party can test T, f or the keys of the others, and the code answers a
start on other bytes, so this test stands for the approval of the operators. Corrupt places are fixed ahead, so keys are chosen and membership is not, and places are fixed before keys, so a committee ordered by its keys is outside. All descriptions of a committee share the keys,
hedges and places of its honest members. No machine sits in two committees, a refresh to the same machines is refused, and a retry or a refresh on new honest keys takes one of the 256 committees. A machine never takes a place that copies its key, where the code would answer. The relay reads the keys of honest machines before the first
call. Other uses of honest keys are left out. The good party is a signer in a batch, any member in a key generation, and an old or a new party in a resharing, where an old party steps through round 6 alone. Helpers count for nothing. The budget, the caps and the trust range over all
sessions of all keys, where proofs/resets-moulin-majority.md counts key by key. So one session with no good party, or one untrusted start at one honest machine, voids the
claims for all keys. A copy that only drops on a failed test is a fork of its party once it and another process have taken that step under one identifier, and
so are two starts on one seed and period with one first reply and a second last reply at a restored process.
Once a key is stored, four steps at one honest signer suffice at f = T - 1. `ChosenMoves/Unhit/Statement` takes the budget out of the goal for runs with no copy and no repeated draw. The public key opens to the coordinator in round 26 of key generation, before its test, and a share is stored after reply 31. If one of the replies 26 to 31 is withheld or spoiled, no claim covers that key or those shares. Each such run and each
retry counts toward the cap on identifiers and toward the starts.

*Void settings.* If honest keys fail the test, no key run of the code's form ends. If the indices of a committee are not 1 to N, no run starts there and no move goes to it or from it. The claims then say nothing. A ciphertext of
another length under a listed key is cut or padded, where the code refuses.

*Key files.* A bid of its own opens the phase that signs a key file, on an approval like any other. Its message is 255 and the hash of the report on the sharing of the batch, with any old name. The bid names the attempts and no run, so the network picks the batch.
The phase has four rounds, where the specification also allows six, and helpers refuse it (`Witness/FileStatement`). An approval needs no byte after the last reply and excuses a file on any report, and at f = T - 1 one honest approval gives a file. So no claim says that a valid file shows a whole sharing, or that
enough new parties stored.

*Left out.* The reading of key files, the output of reports, approvals of key runs, order numbers and expiry. The last reply of a key run gets one byte if it passes its tests, and no approval waits for it. A party stores its share and sends the echo on it in one step. No claim
shows that stored shares fit each other, hold the true key or carry true tags, that the key is valid, that one identifier gives one public key, or that the byte means any of this. So no claim says what the tag test protects. The erasure of pair keys and of run keys changes no word, old shares stay, and corruption is static, so KEM keys of
a failed or retired committee that leak later are outside. The limits of `Sealed/Keys/Layer` and `ChosenMoves/RealKem/Layer` hold but for these: corrupt members list keys of their choice, inputs are bytes, draws hold kind and role, labels and tasks hold keys, equal keys are refused, late pads lie under pair keys,
a failed step of a phase erases its batch, the last reply gets a byte, key files are signed, and a run reads the share that its task names. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open Classical Finset Function Common Common.Threshold
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α : Type}

/-- The key that the bytes y of a committee list for j. -/
def keyAt (y : Bytes) (j : Party G) : Bytes := (y.drop (4 + 1568 * (G.point j - 1))).take 1568
/-- The bytes y list committee ρ, with the keys pk at its honest members. -/
def Lists (pk : Party G → Bytes) (y : Bytes) (ρ : ℕ) : Prop := let S := G.members ρ
  S.Nonempty ∧ y.length = 100 + 1568 * #S ∧ y.take 4 = [G.threshold ρ, #S, 72, G.f ρ].map (.ofNat 256) ∧ (∀ j ∈ S, (keyAt y j).length = 1568) ∧ ∀ j ∈ S \ G.corrupt, keyAt y j = pk j
/-- The task with no key that the parts name between the committees ρ and ρ', with the name of its sharing. The hashes are tested apart. -/
def shape : List Bytes → ℕ → ℕ → Option (Task G × Bytes)
  | version :: [kind] :: [K] :: _ :: listed :: name :: more, ρ, ρ' =>
    let S := (G.members ρ).filter fun i => listed.tail.contains (.ofNat 256 (G.point i)); let key : KeyInfo := ⟨0, 0, ρ, 0, 0⟩
    let l := (S.sort (· ≤ ·)).map G.point
    if version = text "moulin-h-1" ∧ listed = (if kind.val = 3 then le 1 l.length ++ l.flatMap (le 2) else counted l) then match kind.val, more with
      | 1, [s] => if K = 0 ∧ name = [] ∧ S = G.members ρ ∧ s = text "sealed" then some (.keygen ρ, []) else none
      | 2, [signers, _, s] => let Z := (signers.tail.map (·.val)).toFinset
        if signers = counted (Z.sort (· ≤ ·)) ∧ s = text "sealed" then some (.batch S key ⟨K, 0, 0, Z⟩, name) else none
      | 3, [_, _, s] => if K = 0 ∧ name.length = 64 ∧ s = text "sealed" then some (.reshare S key ρ', name) else none
      | 4, [signers, [slots, w], _, s] => let Z := (signers.tail.map (·.val)).toFinset
        if signers = counted (Z.sort (· ≤ ·)) ∧ slots ≠ 0 ∧ s = text "sealed" then some (.batch S key ⟨K, slots, w, Z⟩, name) else none
      | _, _ => none
    else none
  | _, _, _ => none
/-- The formats of OnBytes/Wire, the ciphertexts of the first reply, the listed keys, and encapsulation under them. -/
def wire (K : MoulinHelped.Kem) (G : Setup) : Wire G :=
  { (⟨.ret ((), fun _ => false), fun _ _ => 0, 0, [], fun _ => []⟩ : Setting G Unit).wire with
    shape := shape
    cts := fun t i y => (ownCut (linkAt t 0 i) y).map fun x j => (x.ps.find? (·.1.2 = j)).elim 0 fun z => block 1568 z.2 0
    keyIn := keyAt, wrap := RealKem.encaps K }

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
def input : Spot G → Option Fun
  | .hash (.rid parts row) => let y := parts ++ row.map List.ofFn
    if Brief y ∧ parts.getLast? = some (text "sealed") then some (hashIn "rid" y) else none
  | .hash (.view th common row) => let y := row.flatMap List.ofFn
    if Brief [common, y] then some (hashIn "view" [List.ofFn th, common, y]) else none
  | .hash (.next th common) => let y := common.map (Fin.ofNat 256)
    if Brief [y] ∧ ∀ n ∈ common, n < 256 then some (hashIn "view" [List.ofFn th, y]) else none
  | .hash (.opening th fast ts msg) =>
    if Brief [msg] ∧ ts.length < 256 ∧ ∀ τ ∈ ts, τ < 256 then some (hashIn "sign" [List.ofFn th, counted ts, msg, [if fast then 1 else 2]]) else none
  | .hash (.deposit rid y) => if Brief [y] then some (hashIn "mask" [List.ofFn rid, y]) else none
  | .hash (.context v z) => if Brief [z.facts, z.common] ∧ z.live = z.count then some (hashIn "mask" [List.ofFn v, z.facts, z.common]) else none
  | .hash (.part y) => if Brief [y] then some (xofIn "private" [y]) else none
  | .keyed k (.run rid n) => (inParts n).map fun p => prfIn k "run" [List.ofFn rid, p.1, p.2]
  | .keyed k (.echo n th (.inl x)) => if Brief [x.1, x.2] then (inParts n).map fun p => prfIn k "echo" [x.1, p.1, p.2, List.ofFn th, x.2] else none
  | .keyed k (.mark l n v) => (inTwo n).map fun p => prfIn k l.tag [p.1, p.2, List.ofFn v]
  | .draw hedge s => if s.1 < 2 ^ 80 then
      some (prfIn hedge "sealed draw" [[.ofNat 256 (s.1 / 2 ^ 64), .ofNat 256 (s.1 / 2 ^ 72)], le 8 (s.1 % 2 ^ 64), List.ofFn s.2]) else none
  | .nonce dr i p => if i ∉ G.corrupt ∧ Brief [pk i] ∧ p < 2 ^ 64 then some (prfIn dr "sealed nonce" [pk i, le 8 p]) else none
  | .secret dr i p => if i ∉ G.corrupt ∧ Brief [pk i] ∧ p < 2 ^ 64 then some (prfIn dr "sealed secret" [pk i, le 8 p]) else none
  | .seeds sv th n => if n < 2 ^ 16 then some (prfIn sv "sealed seed" [List.ofFn th, le 2 n]) else none
  | .bindKey rk rid n => (inTwo n).map fun p => xofIn "key" [List.ofFn rk, List.ofFn rid, p.1, p.2]
  | .bindSeed seed nonce n c => if n < 2 ^ 16 then some (xofIn "seed" [List.ofFn seed, List.ofFn nonce, le 2 n, le 2 c]) else none
  | .markHash v a b y => if a < 2 ^ 16 ∧ b < 2 ^ 16 then some (xofIn "sealed tag hash" [List.ofFn v, le 2 a, le 2 b, List.ofFn y]) else none
  | .cover l sum v n => if n < 2 ^ 16 then some (xofIn l.stream [List.ofFn sum, List.ofFn v, le 2 n]) else none
  | .audit rid word => if Brief [word] then some (xofIn "audit" [List.ofFn rid, word]) else none
  | _ => none
/-- The input of the stream for the use u, modulo q if h is set, of stream j of a dither and of the wide integers, and of a pad. -/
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
  | .keyed _ (.pad ..), _ => 0
  | .streams .., _ => 0
  | .dither .., _ => 0
/-- Values in a field from the stream at an input, if there is one. -/
def drawnAt (f : Option Fun) (h : Bool) : Octets G (Option Drawn) := f.elim (pure none) fun f =>
  (fun y => some fun n => Stream.draw (fun k => bytesOf f y k) (modulus h) n) <$> fn f
/-- The value at a point. -/
def value : (x : Spot G) → Octets G x.Ans
  | .streams rk n => .ask (.inr (.inr (.inl (.streams rk n)))) fun w => do
      let v ← uses.mapM fun u => Prod.mk <$> drawnAt (streamIn rk n u false) false <*> drawnAt (streamIn rk n u true) true
      pure fun u k => let y := v.getD (uses.idxOf u) (none, none)
        (y.1.elim (w u k).1 fun d => (d k : Moulin.Fp), y.2.elim (w u k).2 fun d => (d k : Fq))
  | .keyed k (.pad rid n) => .ask (.inr (.inr (.inl (.keyed k (.pad rid n))))) fun w => do
      let u ← drawnAt (padIn k rid n false) false; let v ← drawnAt (padIn k rid n true) true
      pure fun x => (u.elim (w x).1 fun d => (d x : Moulin.Fp), v.elim (w x).2 fun d => (d x : Fq))
  | .dither seed rid salt n c => if n < 2 ^ 16 then each 8 fun j => fn (ditherIn seed rid salt n c j) else .ask (.inr (.inr (.inl (.dither seed rid salt n c)))) .ret
  | x => (input pk x).elim (.ask (.inr (.inr (.inl x))) .ret) fun f => (fun y => cutSpot x (bytesOf f y)) <$> fn f
variable (top : Made → Bytes)
/-- The string y is a hash of committee ρ, by its first two bytes, which top gives. -/
def Tells (y : Bytes) (ρ : ℕ) : Prop := y.length = 64 ∧ (G.members ρ).Nonempty ∧ top ⟨y.drop 2, 0, ρ, ρ⟩ = y.take 2
/-- The parts name the task t and hold hashes of its committees. -/
def Names (t : Task G) (parts : List Bytes) : Prop := Brief parts ∧ Brief [encode parts] ∧ (shape parts t.committee (target t)).map (·.1) = some t ∧
  Tells (G := G) top (parts.getD 3 []) t.committee ∧ (t matches .reshare .. → Tells (G := G) top (parts.getD 6 []) (target t) ∧ t.committee ≠ target t)
/-- The input of a half of a pair key, of coins, of the key of the wide integers and of the hash of a task or a committee. top gives the first two bytes of these hashes. -/
def further : More G → Option Fun
  | .half k a b (m, c, c') => let R := G.members m.new; let both := G.members m.old ∪ R
    if m.own = 0 ∧ m.cx.length = 62 ∧ a ∈ both ∧ b ∈ both ∧ (G.members m.old).Nonempty ∧ R.Nonempty ∧ (top m).length = 2 then if m.old = m.new then
        some (.prf (List.ofFn k) (label "pair") (encode [le 1 (G.point a), le 1 (G.point b), top m ++ m.cx, List.ofFn c, List.ofFn c'])) else
      let y := if (a < b ↔ number R a < number R b) then (c, c') else (c', c)
      some (.prf (List.ofFn k) (label "pair") (encode [le 2 (number R a), le 2 (number R b), top m ++ m.cx, List.ofFn y.1, List.ofFn y.2])) else none
  | .coins sv d i j => if Names top d.t d.parts ∧ i ∈ everyone d.t ∧ j ∈ everyone d.t ∧ Brief [d.key] then
      some (prfIn sv "sealed coins" [encode d.parts, le 2 (number d.t.receivers i), le 2 (number d.t.receivers j), d.key]) else none
  | .source seed => some (xofIn "source" [List.ofFn seed, [], le 8 3])
  | .context parts ρ ρ' => if ∃ S key, key.committee = ρ ∧ Names (G := G) top (.reshare S key ρ') parts then some (hashIn "task" parts) else none
  | .cohort y ρ => if Lists pk y ρ then some (hashIn "cohort" [y]) else none
  | _ => none
/-- A further point takes the first bytes of the answer, and the point for the hash of a task or a committee all bytes but the first two. -/
def cutMore : (x : More G) → (ℕ → Fin 256) → x.Ans
  | .half .., u | .source _, u => fun k => u k | .context .., u | .cohort .., u => fun k => u (k + 2) | .coins .., u => fun k => u k | .wide _, _ => 0
def valueMore : (x : More G) → Octets G x.Ans
  | .wide key => each 4 fun j => fn (wideIn key j)
  | x => (further pk top x).elim (.ask (.inr (.inr (.inr x))) .ret) fun f => (fun y => cutMore x (bytesOf f y)) <$> fn f
def oracle : (z : Oracle G) → Octets G (Oracle.Ans G z)
  | .inl (.inl z) => .ask (.inl z) .ret | .inl (.inr x) => value pk x | .inr x => valueMore pk top x
/-- The first bytes of the hashes that a machine has read. -/
abbrev Tops := List (Made × Bytes)
def Tops.read (l : Tops) (m : Made) : Bytes := (l.lookup m).getD []
/-- The hash at y, whose first bytes the machine notes under the committees ρ and ρ'. -/
def noting (y : Bytes) (ρ ρ' : ℕ) (l : Tops) : Octets G (Rear × Tops) :=
  (fun v => (fun k => nth v (k + 2), l ++ [(⟨(List.ofFn v).drop 2, 0, ρ, ρ'⟩, (List.ofFn v).take 2)])) <$> fn (.hash y)
/-- The oracles of a machine. -/
def serve : (z : Oracle G) → Tops → Octets G (Oracle.Ans G z × Tops)
  | .inr (.context parts ρ ρ'), l => if (further (G := G) pk l.read (.context parts ρ ρ')).isSome then noting (encode (label "task" :: parts)) ρ ρ' l
    else (·, l) <$> valueMore pk l.read (.context parts ρ ρ')
  | .inr (.cohort y ρ), l => if Lists pk y ρ then noting (encode [label "cohort", y]) ρ ρ l else (·, l) <$> valueMore pk l.read (.cohort y ρ)
  | z, l => (·, l) <$> oracle pk l.read z
/-- Open process p on the bytes of a task, a period and a seed, as a new party on a public part if one is named, with the bytes of the old and of the new committee where the machine holds none; copy a process;
feed it; or open phase k on a report and the attempts for its key file. -/
inductive Bid | «open» (p : ℕ) (task : Bytes) (period : Fin (2 ^ 64)) (seed : Dig) (joins : Option KeyInfo) (old new : Bytes) | copy (p p' : ℕ) | feed (p : ℕ) (y : Feed)
  | file (p k : ℕ) (report numbers : Bytes)
def keyHash (key : KeyInfo) : Octets G Bytes := do
  let A ← (.ask (.inl (.a key.rho)) .ret : Octets G Mat); let v := ofQ (nth key.t)
  let image ← fn (hashIn "image" [pack [(true, 1536)] (ofQ (nth (A.app fun n => (v n).2)))])
  List.ofFn <$> fn (hashIn "key" [List.ofFn key.rho, pack [(true, 1536)] v, List.ofFn image])
variable (K : MoulinHelped.Kem)
/-- Party i takes the bytes of the committees of the task t. They list the committees, no key stands twice, and the keys of its partners pass the test. -/
def Takes (i : Party G) (t : Task G) (about : Bytes × Bytes) : Prop := Lists pk about.1 t.committee ∧ Lists pk about.2 (target t) ∧
  Set.InjOn (fun j => keyAt (if G.committee j = t.committee then about.1 else about.2) j) (G.members t.committee ∪ G.members (target t) : Finset (Party G)) ∧
  ∀ j ∈ mates i t, K.key (keyAt (listing t about j) j)
/-- The start of process p of party i between the committees ρ and ρ'. The task must be short and hold the hashes of its committees and of its key. A copy of a process onto itself stands for a refusal. -/
def startOn (i : Party G) (p : ℕ) (parts : List Bytes) (s : Source) (key : Option KeyInfo) (joins : Bool) (ρ ρ' : ℕ) (about : Bytes × Bytes) : Octets G (Order G) := do
  let u ← fn (hashIn "cohort" [about.1]); let v ← fn (hashIn "cohort" [about.2])
  let go (t : Task G) (c : Prop) : Order G := if c ∧ Takes pk K i t about then .start p t s parts about else .copy p p
  if parts.getD 3 [] = List.ofFn u ∧ (joins → parts.getD 1 [] = [3]) ∧ Brief parts ∧ Brief [encode parts] then match shape (G := G) parts ρ ρ', key with
    | some (.keygen ρ, _), _ => pure (go (.keygen ρ) True)
    | some (.batch S _ n, _), some key => (fun y => go (.batch S key n) (parts.getD (parts.length - 2) [] = y)) <$> keyHash key
    | some (.reshare S _ ρ', _), some key => (fun y => go (.reshare S key ρ') (parts.getD 7 [] = y ∧ (joins ↔ i ∉ S) ∧ parts.getD 6 [] = List.ofFn v ∧ ρ ≠ ρ' ∧ parts.getD 3 [] ≠ parts.getD 6 [])) <$> keyHash key
    | _, _ => pure (.copy p p)
  else pure (.copy p p)
/-- The stored sharings of a machine by name, with the public part and the bytes of the committee. -/
abbrev Kept := List (Bytes × KeyInfo × Bytes)
def Kept.after (l : Kept) (y : Said G) : Kept := l ++ (y.stored.map (y.name, ·, y.about)).toList
/-- The order to the process of party i, which holds the sharings l. The purpose of the draw is the kind of the run and the role.
A fed request with three parts has the inner form of a bid for a key file, so it is refused. OnBytes/Process passes over such a request too. -/
def order (i : Party G) (l : Kept) : Bid → Octets G (Order G)
  | .copy p p' => pure (.copy p p')
  | .feed p (.sign k y) => pure (if ((decodeParts y).getD []).length = 3 then .copy p p else .feed p (.sign k y))
  | .feed p y => pure (.feed p y)
  | .file p k report numbers => (fun u => .feed p (.sign k (encode [numbers, 255 :: List.ofFn u, report]))) <$> fn (hashIn "holds" [report])
  | .open p task period seed joins old new => let parts := (decodeParts task).getD []; let kind := ((parts.getD 1 []).headD 0).val
    let held := l.lookup (parts.getD 5 []); let key := joins.or (held.map (·.1)); let ρ := if kind = 1 then G.committee i else key.elim 0 (·.committee)
    let y := if kind = 1 ∨ joins.isSome then old else held.elim [] (·.2); let y' := if kind = 3 then new else y
    let ρ' := if kind ≠ 3 then ρ else if joins.isSome then G.committee i else ((univ.filter fun j => Lists pk new (G.committee j)).min.elim ρ G.committee)
    startOn pk K i p parts (period + 2 ^ 64 * kind + 2 ^ 72 * joins.isSome.toNat, seed) key joins.isSome ρ ρ' (y, y')
/-- The scheme on bytes. -/
@[reducible] def onBytes (G : Setup) : Scheme (types G Unit) (Octet G) (Octet.Ans G) where
  In := Bid
  Out := Said G
  State := (RealKem.real K (wire K G)).State × Tops × Kept
  Shared := Party G → Bytes
  Ask := Party G
  Ans _ := Bytes
  setup := (fun y => (y.1, fun i => (y.2.1 i, [], []), y.2.2)) <$> (RealKem.real K (wire K G)).setup.via (oracle (fun _ => []) fun _ => [])
  card _ i := i
  coins := .pure ()
  step i _ x _ s := onOracles do
    let o ← x.elim (pure ∘ .inl) fun b => .inr <$> order s.1.2.pk K i s.2.2 b
    (fun y => ((y.1.1.1, []), ((s.1.1.1, y.1.1.2), y.1.2), y.2, s.2.2.after y.1.1.1)) <$>
      (((s.1.1.2.step i (wire K G) o).via (Wish.real i s.1.1.1.1 s.1.1.1.2)).serve (RealKem.Purse.use K i) s.1.2).serve (serve s.1.2.pk) s.2.1
  ideal _ _ j z := pure (z j, z)
  verify pub k msg σ := ((RealKem.real K (wire K G)).verify pub k msg σ).via (oracle (fun _ => []) fun _ => [])
variable {K}
/-- The record of a run as the goals read it. -/
def asRead (g : Config (onBytes K G)) : Config (RealKem.real K (wire K G)) :=
  ⟨⟨g.log.pub, g.log.events.map fun | .step i r x y n => .step i r (x.map id fun _ => .copy 0 0) y n | .corrupt i => .corrupt i⟩, fun i => (g.state i).1, g.shared⟩
/-- An honest machine has read two values for the first bytes under one name. -/
def Split (g : Config (onBytes K G)) : Prop := ∃ i ∉ G.corrupt, ∃ x ∈ (g.state i).2.1, ∃ y ∈ (g.state i).2.1, x.1 = y.1 ∧ x.2 ≠ y.2
variable (K)
/-- The chance of reaching a goal, of one ciphertext to an honest party with two secrets, or of two values under one name. The goals call H and ExpandA alone. -/
def reach (win : Goal (layered (wire K G)) α) (A : Threshold.Adversary (onBytes K G) α) : ℝ :=
  (Model.static fun c => c.T - 1 : Model (onBytes K G)).adv (.random (Octet.law G)) G.corrupt
    (fun a g => (· ∨ RealKem.Twice K (wire K G) (asRead g) ∨ Split g) <$> (win a (RealKem.plain (asRead g))).via (oracle (fun _ => []) fun _ => [])) A
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
