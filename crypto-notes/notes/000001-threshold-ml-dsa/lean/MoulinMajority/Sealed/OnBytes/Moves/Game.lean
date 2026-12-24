import MoulinMajority.Sealed.OnBytes.Statement
import MoulinMajority.Sealed.OnBytes.Moves.RealKem.Layer
/-! # The sealed game on bytes, with key generation and resharing

Key generation, resharing, batches and online phases of all committees under the sealed layer, with the labels, inputs, encodings and samplers of
specs/moulin-majority-bytes.md, and a KEM that all can run. The
machines start with the seeds of their KEM keys and their hedges, and the bytes of each committee list the public keys of its members. A point of `Moves/Process` that bytes name is computed from Hash, XOF
and PRF. Other points lie in spare tables, as in `OnBytes/Game`, whose limits on batches stay, but for key files. These are the bytes of that specification
where the indices of a committee are 1 to N. At other indices the labels hold other numbers than those of the code. The claims ask for keys of 1,568 bytes and
contexts of 96.
The tie weights come from their own oracle, and XOF at their label is unread. A machine keeps the first two bytes of the hash of a task beside the name of its keys, and two such values for one name count as a win.

H is cut at 256 bytes. A forgery is a decoded signature on M′, tested by Verify_internal with at most 55 hints. A message counts at its approval, where
proofs/resets-moulin-majority.md counts it at the start of its phase. An approval is never spent, so strong and one-more forgeries are outside. It excuses its
message also if no machine acts on it. A bid of its own opens the phase that signs a key file, on an approval like any other. Its message is 255 and the hash of
the report on the sharing of the batch, with any old name. A copy that only drops on a
failed test is a hit once it and another process have taken that step under one identifier.

Left out. All KEM keys come from the honest key generation, those of corrupt machines too. So corrupt members choose no key, where the model without the layer lets them, and the reduction and both solvers read the seeds of corrupt machines. The relay reads all keys before the first call of the adversary. For some KEMs a chosen key makes one ciphertext hold two secrets, so the claims as written need this limit. After one withheld reply the next key run on a new description is not covered, and neither are other uses of the keys of honest machines. Each committee has one description, fixed ahead. Runs start with no approval. The network names the public part on which a new
party starts, and a run wins only if an honest party had stored it under the name in the task. An approval names the identifier of the key generation, the signers and the attempts, and the goals name a sharing by its public part. The output of reports,
the reading of key files, order numbers, erasure and expiry are absent, so old shares stay. No machine sits in two committees, and corruption is static. The last reply of a key run gets one byte if it passes its tests, and
no approval waits for it. One real call at the label of the tie weights counts as two calls here. Spare pair keys answer only where a process has no key for a party. An old party hands its key only to a committee of the set-up, and this refusal stands for the approval of a move. No test relates thresholds, so each key is as safe as the least committee. Each machine has its own hedge, and the test of form on KEM keys is absent. Budget, caps and the trust of new parties range
over all sessions of all keys. This trust stands for the key file and for the comparison of keys by the operators, and it fixes the numbers of a sharing that no bytes hold. Machines here sign key files and do not read them. `Filed/CallerStatement` derives the refusal of other starts from them, behind an ideal caller that still reads keys and identifiers from all stores. No claim says that a history of the specification with a move is a run of this game. By hand, and within the other limits, this needs more steps. Behind that caller the bound on forgery and a collision of the hash of reports (2^-257 at 2^128 classical calls, about 2^-122 at 2^128 calls of each kind) add to each claim. Two identifiers stand in no report, approvals that name attempts cost half of the steps, and refusals and erasure only take steps away. Two bounds of one size add, or three in the measure of this file, so the leading figures move by 1 to 1.6 bits. An approval here excuses a file before that byte and on a foreign report too, so no claim says that a valid file shows a whole sharing. The limits of `Sealed/Keys/Layer` and `RealKem/Layer` hold but for these: inputs are bytes, draws hold kind and role,
labels and tasks hold keys, key files are signed, the last reply gets a byte, equal keys are refused, late pads lie under pair keys, and a run reads the share that its task names. No claim of this folder shows
that honest runs sign at random tables. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Moves.Making
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α : Type}

/-- The 96 free bytes of each committee, and a byte that the proof gives to each. -/
structure Site where (context : ℕ → Bytes) (index : ℕ → Fin 256)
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
/-- The formats of OnBytes/Wire, and the ciphertexts of the first reply. -/
def wire (G : Setup) : Wire G :=
  { (⟨.ret ((), fun _ => false), fun _ _ => 0, 0, [], fun _ => []⟩ : Setting G Unit).wire with
    shape := shape
    cts := fun t i y => (ownCut (linkAt t 0 i) y).map fun x j => (x.ps.find? (·.1.2 = j)).elim 0 fun z => block 1568 z.2 0 }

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
variable (cx : ℕ → Bytes) (top : Made → Bytes)
/-- The parts name the task t and hold the hashes cx of its committees. -/
def Names (t : Task G) (parts : List Bytes) : Prop := Brief parts ∧ Brief [encode parts] ∧ (shape parts t.committee (target t)).map (·.1) = some t ∧
  (G.members t.committee).Nonempty ∧ (G.members (target t)).Nonempty ∧ parts.getD 3 [] = cx t.committee ∧ (t matches .reshare .. → parts.getD 6 [] = cx (target t))
/-- The input of a half of a pair key, of coins, of the key of the wide integers and of the hash of a task. top gives the first two bytes of that hash. -/
def further : More G → Option Fun
  | .half k a b (m, c, c') => let R := G.members m.new; let both := G.members m.old ∪ R
    if m.old = m.new then if m.cx = [] ∧ a ∈ R ∧ b ∈ R ∧ Brief [cx m.old] then
      some (.prf (List.ofFn k) (label "pair") (encode [le 1 (G.point a), le 1 (G.point b), cx m.old, List.ofFn c, List.ofFn c'])) else none
    else if m.cx.length = 62 ∧ a ∈ both ∧ b ∈ both ∧ (G.members m.old).Nonempty ∧ R.Nonempty ∧ (top m).length = 2 then
      let y := if (a < b ↔ number R a < number R b) then (c, c') else (c', c)
      some (.prf (List.ofFn k) (label "pair") (encode [le 2 (number R a), le 2 (number R b), top m ++ m.cx, List.ofFn y.1, List.ofFn y.2])) else none
  | .coins sv d i j => if Names cx d.t d.parts ∧ i ∈ everyone d.t ∧ j ∈ everyone d.t ∧ Brief [pk j] then
      some (prfIn sv "sealed coins" [encode d.parts, le 2 (number d.t.receivers i), le 2 (number d.t.receivers j), pk j]) else none
  | .source seed => some (xofIn "source" [List.ofFn seed, [], le 8 3])
  | .context parts ρ ρ' => if ∃ S key, key.committee = ρ ∧ Names (G := G) cx (.reshare S key ρ') parts then some (hashIn "task" parts) else none
  | _ => none
/-- A further point takes the first bytes of the answer, and the point for the hash of a task all bytes but the first two. -/
def cutMore : (x : More G) → (ℕ → Fin 256) → x.Ans
  | .half .., u | .source _, u => fun k => u k | .context .., u => fun k => u (k + 2) | .coins .., u => fun k => u k | .wide _, _ => 0 | .pad .., _ => 0
def valueMore : (x : More G) → Octets G x.Ans
  | .wide key => each 4 fun j => fn (wideIn key j)
  | .pad k rid n => .ask (.inr (.inr (.inr (.pad k rid n)))) fun w => do
      let u ← drawnAt (padIn k rid n false) false; let v ← drawnAt (padIn k rid n true) true
      pure fun x => (u.elim (w x).1 fun d => (d x : Moulin.Fp), v.elim (w x).2 fun d => (d x : Fq))
  | x => (further pk cx top x).elim (.ask (.inr (.inr (.inr x))) .ret) fun f => (fun y => cutMore x (bytesOf f y)) <$> fn f
def Site.oracle : (z : Oracle G) → Octets G (Oracle.Ans G z)
  | .inl (.inl z) => .ask (.inl z) .ret | .inl (.inr x) => T.value pk x | .inr x => valueMore pk cx top x
/-- The first bytes of the hashes of tasks that a machine has read. -/
abbrev Tops := List (Made × Bytes)
/-- The oracles of a machine, which notes these bytes. -/
def Site.serve : (z : Oracle G) → Tops → Octets G (Oracle.Ans G z × Tops)
  | .inr (.context parts ρ ρ'), l => if (further (G := G) pk cx (fun _ => []) (.context parts ρ ρ')).isSome then
      (fun y => (fun k => nth y (k + 2), l ++ [(⟨(List.ofFn y).drop 2, ρ, ρ'⟩, (List.ofFn y).take 2)])) <$> fn (hashIn "task" parts)
    else (·, l) <$> valueMore pk cx (fun _ => []) (.context parts ρ ρ')
  | z, l => (·, l) <$> T.oracle pk cx (fun m => (l.lookup m).getD []) z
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
  State := (RealKem.real K (wire G)).State × Tops
  Shared := Party G → Bytes
  Ask := Party G
  Ans _ := Bytes
  setup := (fun y => (y.1, fun i => (y.2.1 i, []), y.2.2)) <$> (RealKem.real K (wire G)).setup.via (T.oracle (fun _ => []) (fun _ => []) fun _ => [])
  card _ i := i
  coins := .pure ()
  step i _ x _ s := onOracles do
    let cx ← T.cohorts s.1.2.pk
    let o ← x.elim (pure ∘ .inl) fun b => .inr <$> order s.1.2.pk cx i (s.1.1.2.named.map fun y => (y.1, y.2.1)) b
    (fun y => ((y.1.1.1, []), ((s.1.1.1, y.1.1.2), y.1.2), y.2)) <$>
      (((s.1.1.2.step i (wire G) o).via (Wish.real i s.1.1.1.1 s.1.1.1.2)).serve (RealKem.Purse.use K i) s.1.2).serve (T.serve s.1.2.pk cx) s.2
  ideal _ _ j z := pure (z j, z)
  verify pub k msg σ := ((RealKem.real K (wire G)).verify pub k msg σ).via (T.oracle (fun _ => []) (fun _ => []) fun _ => [])
variable {T K}
/-- The record of a run as the goals read it. -/
def asRead (g : Config (onBytes T K G)) : Config (RealKem.real K (wire G)) :=
  ⟨⟨g.log.pub, g.log.events.map fun | .step i r x y n => .step i r (x.map id fun _ => .copy 0 0) y n | .corrupt i => .corrupt i⟩, fun i => (g.state i).1, g.shared⟩
/-- An honest machine has read two values for the first bytes under one name. -/
def Split (g : Config (onBytes T K G)) : Prop := ∃ i ∉ G.corrupt, ∃ x ∈ (g.state i).2, ∃ y ∈ (g.state i).2, x.1 = y.1 ∧ x.2 ≠ y.2
variable (T K)
/-- The chance of reaching a goal, of one ciphertext with two secrets, or of two values under one name. The goals call H and ExpandA alone. -/
def reach (win : Goal (layered (wire G)) α) (A : Threshold.Adversary (onBytes T K G) α) : ℝ :=
  (Model.static fun c => c.T - 1 : Model (onBytes T K G)).adv (.random (Octet.law G)) G.corrupt
    (fun a g => (· ∨ RealKem.Twice K (wire G) (asRead g) ∨ Split g) <$> (win a (RealKem.plain (asRead g))).via (T.oracle (fun _ => []) (fun _ => []) fun _ => [])) A
end MoulinMajority.Sealed.OnBytes.Moves.Making
