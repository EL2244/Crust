import MoulinHelped.Sealed.OnBytes.Statement
import MoulinHelped.Sealed.OnBytes.Keys.RealKem.Layer
/-! # The sealed game of helped Moulin on bytes, with key generation

Key generation with its tag test, batches, the deposit and online phases of four and of six rounds, for one committee under the sealed layer, with a KEM that all can run. No signing key and no pair key of two members comes from a
set-up: the machines start with the seeds of their KEM keys and their hedges. Spare pair keys answer only where a process has no key for a party, itself included, and no message reads them. Each point of
`OnBytes/Keys/Process` is computed from Hash, XOF and PRF, as in `OnBytes/Game`, whose limits on batches and phases stay but for these: late pads occur, pair keys and names of sharings are made by the run, and the witnesses are those of `Keys/Witness`. The tie in `Refine/MoulinHelpedSealed/Keys` carries the bounds to the code, and it alone tests the formats of the later rounds of key generation and the sign of the late pad. A second spare table serves the further points that no bytes name. Labels, inputs,
encodings and samplers are those of specs/moulin-majority-bytes.md and, for the parts that it leaves to the crate, those of the crate, if KEM keys have 1,568
bytes, the indices are 1 to N and the description has 96
free bytes. The tie weights come from their own oracle, and XOF at their label gives bytes that no party reads. So one real call at this label counts as two calls here. The first message shows as a nonce and a list of
ciphertexts, and a store shows the public part and the name of the share.

The late pad of key generation lies under the pair key on the identifier, with the label and the format of the pads of the deposit and of four rounds. So both are one kind of point, and their contexts alone keep them apart. The
term for collisions of Hash among the added terms pays for a context that equals an identifier or a hash of a key generation: at most 2^-256 at 2^128 classical calls and 2^-119 at 2^128 calls of each kind in 2^32 layers (`Witness/MoreStatement`). It ends the quantum bounds at about 2^168 classical calls. The pad of the direction that no step reads comes from PRF too.

H is cut at 256 bytes, and the term for a SampleInBall that needs more (2^-182 at 2^128 classical calls, by hand) is not joined. No run without the layer
occurs. A forgery is a decoded signature on M′, tested by Verify_internal with at most 55 hints. A message counts at its approval, where the game of
proofs/resets-moulin-majority.md counts it at the start of its phase. It is excused if all honest
parties among some T members approved it, with these signers and one list of attempts, under the same key generation and the same public key. At f = T - 1 one approval can do so, also by a member that stored nothing, and the T members need not be the signers of a batch. An approval is never spent, so strong and one-more forgeries are outside. It excuses its
message also if no machine acts on it, as for a string that starts with 255. It also excuses a signature that appears after the approval was taken back, expired
or was lost with no phase begun, and one on which honest signers began on different batches or in different kinds, so that no phase was begun by all. That game
counts both as forgeries.

*Less for the adversary.* The good party is a signer in a batch and any member in a key generation. Helpers count for nothing, so at f = T - 1 a batch bears no fork. The budget and the caps range over all sessions of all keys,
where proofs/resets-moulin-majority.md counts key by key, and a copy that only drops on a failed test is a hit once it and another process have taken that step under one
identifier. So one session with no good party voids the claims for all keys. Two starts on one seed and period with one first reply are such a hit at that
party, and so is a second last reply at a restored process. Once a key is stored, four steps at one honest signer suffice at f = T - 1. No claim bounds the
chance of such a break with sound seeds and no copies.
The public key opens to the coordinator in round 26, before its test, and a share is stored after reply 31. If one of the replies 26 to 31 is withheld or spoiled, no claim covers that key or those shares. Each such run, and each retry after a failed step on the key (about 4 in 100, on the same task), counts toward the cap on identifiers and toward the starts.

*Left out.* Resharing, since the points of the proof name parties and two committees share numbers. The branches on it in `Keys/Process` are dead. All KEM keys come from the honest key generation, those of corrupt machines too, and
if two members have one key no run starts. So corrupt members choose no key, where the model without the layer lets them, the test of a key's form is unread, and the reduction and both solvers read the
seeds of corrupt machines. The relay reads all keys before the first call of the adversary. For some KEMs a chosen key makes one ciphertext hold two secrets, so the claims as written need this limit. Where the indices
are not 1 to N or keys are short, each start can be refused, as at the indices 1, 5, 6, so that the claims are void, and else labels hold other bytes than the keys. The free bytes are fixed before the oracles and the keys, so all key
generations share one description and one task, where the specification spends a description at one store. So after one withheld reply the next key generation, on a new description, is not covered, and neither are other uses of
the keys of honest machines. Runs start with no approval. An approval names the public key, the identifier of the key generation, the committee, the signers and the attempts, and neither the name of the sharing, the batch nor the kind of phase (the specification's approvals
name no attempts, and by hand the step to them costs at most twice the steps), and the goals name a sharing by its public part. A party stores its share and sends the echo on it in one step. The last reply of a key generation gets no
answer, so the verdict of the last test shows nowhere, and a caller that then reports the key or signs the key file, which the crate asks for next, leaves the claims. Order numbers and expiry are absent, and corruption is static. No claim shows that stored tags are true, that stored shares fit each other, that the key is valid, or that one identifier gives one public key. No claim shows what the
tags on shares protect. The limits of `Keys/Layer` and `RealKem/Layer` hold but for these: inputs are bytes, draws hold the kind of the run, labels and tasks hold keys, equal keys are refused, late pads
lie under pair keys, a failed step of a phase erases its batch, and a batch reads the share that its task names. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Keys.Making
open Classical Finset Function Common Common.Threshold
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α : Type}

/-- The committee, and the 96 free bytes of its description. -/
structure Site where (home : ℕ) (context : Bytes)
variable (T : Site)
/-- The bytes of the committee under the public keys pk. -/
def Site.bytes (pk : Party G → Bytes) : Bytes :=
  [G.threshold T.home, #(G.members T.home), 72, G.f T.home].map (.ofNat 256) ++ ((G.members T.home).sort (· ≤ ·)).flatMap pk ++ T.context
/-- The labels of OnBytes/Game read the committee alone. -/
def Site.setting (pk : Party G → Bytes) : Setting G Unit := ⟨.ret ((), fun _ => false), fun _ _ => 0, T.home, T.bytes pk, fun _ => []⟩
/-- The task that the parts name, with the name of its sharing. The hashes of the committee and of the key are tested apart. -/
def Site.shape : List Bytes → Option (Task G × Bytes)
  | version :: [kind] :: [K] :: _ :: listed :: name :: more =>
    let S := (G.members T.home).filter fun i => listed.tail.contains (.ofNat 256 (G.point i)); let key : KeyInfo := ⟨0, 0, 0, 0, 0⟩
    if version = text "moulin-h-1" ∧ listed = counted ((S.sort (· ≤ ·)).map G.point) then match kind.val, more with
      | 1, [s] => if K = 0 ∧ name = [] ∧ S = G.members T.home ∧ s = text "sealed" then some (.keygen T.home, []) else none
      | 2, [signers, _, s] => let Z := (signers.tail.map (·.val)).toFinset
        if signers = counted (Z.sort (· ≤ ·)) ∧ s = text "sealed" then some (.batch S key ⟨K, 0, 0, Z⟩, name) else none
      | 4, [signers, [slots, w], _, s] => let Z := (signers.tail.map (·.val)).toFinset
        if signers = counted (Z.sort (· ≤ ·)) ∧ slots ≠ 0 ∧ s = text "sealed" then some (.batch S key ⟨K, slots, w, Z⟩, name) else none
      | _, _ => none
    else none
  | _ => none
/-- The formats of OnBytes/Wire, and the ciphertexts of the first reply. -/
def Site.wire : Wire G :=
  { (T.setting (G := G) fun _ => []).wire with
    shape := T.shape
    cts := fun t i y => (ownCut (linkAt t 0 i) y).map fun x j => (x.ps.find? (·.1.2 = j)).elim 0 fun z => block 1568 z.2 0 }

/-- The oracles of OnBytes/Game, and a spare table for the further points. -/
abbrev Octet (G : Setup) := OnBytes.Octet G ⊕ More G
abbrev Octet.Ans (G : Setup) : Octet G → Type := Two (OnBytes.Octet.Ans G) More.Ans
def Octet.law (G : Setup) : (z : Octet G) → PMF (Octet.Ans G z) := laws (OnBytes.Octet.law G) More.law
abbrev Octets (G : Setup) := Prog (Octet G) (Octet.Ans G)
def lifted (p : OnBytes.Octets G α) : Octets G α := p.via fun z => .ask (.inl z) .ret
variable (pk : Party G → Bytes) (cx : Bytes)
/-- The parts of the task of key generation, where cx is the hash of the committee. -/
def Site.making : List Bytes :=
  [text "moulin-h-1", [1], [0], cx, counted (((G.members T.home).sort (· ≤ ·)).map G.point), [], text "sealed"]
/-- The input of a half of a pair key, of coins, and of the key of the wide integers. -/
def Site.input : More G → Option Fun := let N := T.setting pk; fun
  | .half k a b h => if h.1 = .keygen T.home ∧ N.Names [a, b] then
      some (.prf (List.ofFn k) (label "pair") (encode [part a, part b, cx, List.ofFn h.2.1, List.ofFn h.2.2])) else none
  | .coins sv t i j => if t = .keygen T.home ∧ N.Names [i, j] then some (prfIn sv "sealed coins" [encode (T.making (G := G) cx), num i, num j, N.key j]) else none
  | .source seed => some (xofIn "source" [List.ofFn seed, [], le 8 3])
  | _ => none
def wideIn (seed : Dig) (j : Fin 4) : Fun := xofIn "draw" [List.ofFn seed, text "wide", le 2 j]
def _root_.MoulinHelped.Sealed.OnBytes.Keys.More.cut : (x : More G) → (ℕ → Fin 256) → x.Ans | .half .., u => fun k => u k | .coins .., u => fun k => u k | .source _, u => fun k => u k | .wide _, _ => 0
/-- The value at a further point. -/
def Site.value : (x : More G) → Octets G x.Ans
  | .wide seed => lifted (each 4 fun j => fn (wideIn seed j))
  | x => (T.input pk cx x).elim (.ask (.inr x) .ret) fun f => lifted ((fun y => x.cut (bytesOf f y)) <$> fn f)
def Site.oracle : (z : Oracle G) → Octets G (Oracle.Ans G z) | .inl z => lifted ((T.setting pk).oracle z) | .inr x => T.value pk cx x
/-- The hash of the committee. -/
def Site.cohort : OnBytes.Octets G Bytes := List.ofFn <$> fn (hashIn "cohort" [T.bytes pk])
/-- The order to the process of a party that holds the sharings l. The purpose of the draw is the kind of the run, and a copy of a process onto itself stands for a refusal. -/
def Site.order (l : List (Bytes × KeyInfo)) : Bid → OnBytes.Octets G (Order G)
  | .copy p p' => pure (.copy p p')
  | .feed p y => pure (.feed p y)
  | .open p task period seed => match (decodeParts task).bind fun parts => (T.shape (G := G) parts).map (parts, ·) with
    | some (parts, t, name) => if (T.setting pk).Apart ∧ parts.getD 3 [] = cx then match t, l.lookup name with
        | .keygen _, _ => pure (.start p t (period + 2 ^ 64, seed) parts)
        | .batch S _ K, some key => (fun y => if parts.getD (parts.length - 2) [] = y then
            .start p (.batch S key K) (period + 2 ^ 64 * (if t.slots = 0 then 2 else 4), seed) parts else .copy p p) <$> keyHash key
        | _, _ => pure (.copy p p)
      else pure (.copy p p)
    | none => pure (.copy p p)
variable (K : MoulinHelped.Kem)
/-- The scheme on bytes. -/
@[reducible] def onBytes (G : Setup) : Scheme (types G Unit) (Octet G) (Octet.Ans G) where
  In := Bid
  Out := Said G
  State := (RealKem.real K (T.wire (G := G))).State
  Shared := Party G → Bytes
  Ask := Party G
  Ans _ := Bytes
  setup := (RealKem.real K T.wire).setup.via (T.oracle (fun _ => []) [])
  card _ i := i
  coins := .pure ()
  step i _ x _ s := onOracles do
    let cx ← lifted (T.cohort s.2.pk)
    let o ← x.elim (pure ∘ .inl) fun b => .inr <$> lifted (T.order s.2.pk cx (s.1.2.named.map fun y => (y.1, y.2.1)) b)
    (fun y => ((y.1.1, []), (s.1.1, y.1.2), y.2)) <$>
      (((s.1.2.step i T.wire o).via (Wish.real i s.1.1.1 s.1.1.2)).serve (RealKem.Purse.use K i) s.2).via (T.oracle s.2.pk cx)
  ideal _ _ j z := pure (z j, z)
  verify pub k msg σ := ((RealKem.real K T.wire).verify pub k msg σ).via (T.oracle (fun _ => []) [])
variable {T K}
/-- The record of a run as the goals read it. -/
def asRead (g : Config (onBytes T K G)) : Config (RealKem.real K (T.wire (G := G))) :=
  ⟨⟨g.log.pub, g.log.events.map fun | .step i r x y n => .step i r (x.map id fun _ => .copy 0 0) y n | .corrupt i => .corrupt i⟩, g.state, g.shared⟩
variable (T K)
/-- The chance of reaching a goal, or of one ciphertext with two secrets at an honest machine. The goals call H and ExpandA alone. -/
def reach (win : Goal (layered (T.wire (G := G))) α) (A : Threshold.Adversary (onBytes T K G) α) : ℝ :=
  (Model.static fun c => c.T - 1 : Model (onBytes T K G)).adv (.random (Octet.law G)) G.corrupt
    (fun a g => (· ∨ RealKem.Twice K T.wire (asRead g)) <$> (win a (RealKem.plain (asRead g))).via (T.oracle (fun _ => []) [])) A
end MoulinHelped.Sealed.OnBytes.Keys.Making
