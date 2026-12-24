import MoulinMajority.Sealed.OnBytes.Statement
import MoulinMajority.Sealed.OnBytes.Keys.RealKem.Layer
/-! # The sealed game on bytes, with key generation

Key generation, batches and online phases of one committee under the sealed layer, with a KEM that all can run. No signing key and no pair key of two members comes from a set-up: the machines
start with the seeds of their KEM keys and their hedges. Spare pair keys answer only where a process has no key for a party, itself included, and no message reads them. Each point of
`OnBytes/Keys/Process` is computed from Hash, XOF and PRF, as in `OnBytes/Game`, whose limits on batches stay, and a second spare table serves the further points that no bytes name. The late pad of
the direction that no step reads comes from PRF too. Labels, inputs, encodings and samplers are those of specs/moulin-majority-bytes.md, if KEM keys have 1,568
bytes, the indices are 1 to N and the
description has 96 free bytes. The tie weights come from their own oracle, and XOF at their label gives bytes that no party reads. So one real call at this label counts as two calls here.
The first message shows as a nonce and a list of ciphertexts, and a store shows the public part and the name of the share.

H is cut at 256 bytes. A forgery is a decoded signature on M′, tested by Verify_internal with at most 55 hints. A message counts at its approval, where
proofs/resets-moulin-majority.md counts it at the start of its phase. An approval is never spent, so strong and one-more forgeries are outside. It excuses its
message also if no machine acts on it, as for a string that starts with 255.

*Less for the adversary.* The budget and the caps range over all sessions of all keys, where proofs/resets-moulin-majority.md counts key by key (the budget in
section 2, game 7 in section 7), and a cloned process that only drops on a failed test is a hit once it and another process have taken that step under one
identifier. So one
session with no good party voids the claims for all keys.

Left out. Resharing, since the points of the proof name parties and two committees share numbers. All KEM keys come from the honest key generation, those of corrupt machines too, and
if two members have one key no run starts. So corrupt members choose no key, where the model without the layer lets them, the test of a key's form is unread, and the reduction and both solvers read the
seeds of corrupt machines. The relay reads all keys before the first call of the adversary. For some KEMs a chosen key makes one ciphertext hold two secrets, so the claims as written need this limit. Where the indices
are not 1 to N or keys are short, each start can be refused, as at the indices 1, 5, 6, so that the claims are void, and else labels hold other bytes than the keys. The free bytes are fixed before the oracles and the keys, so all key generations share one description and one task, where the specification spends a
description at one store. So after one withheld reply the next key generation, on a new description, is not covered, and neither are other uses of the keys of honest machines. Runs start with no approval. An approval names the identifier of the key generation, the signers and the attempts, and not the name of the sharing (the specification's approvals name no attempts, and by hand the step to them costs at most twice the steps), and the goals name a
sharing by its public part. Reports, key files, order numbers, erasure and expiry are absent, the last reply of a key generation gets no answer, and corruption is static. The limits of
`Keys/Layer` and `RealKem/Layer` hold but for these: inputs are bytes, draws hold the kind of the run, labels and tasks hold keys, equal keys are refused, late pads lie under pair keys, and a batch reads
the share that its task names. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Keys.Making
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α : Type}

/-- The committee, and the 96 free bytes of its description. -/
structure Site where (home : ℕ) (context : Bytes)
variable (T : Site)
/-- The bytes of the committee under the public keys pk. -/
def Site.bytes (pk : Party G → Bytes) : Bytes :=
  [G.threshold T.home, #(G.members T.home), 97].map (.ofNat 256) ++ ((G.members T.home).sort (· ≤ ·)).flatMap pk ++ T.context
/-- The labels of OnBytes/Game read the committee alone. -/
def Site.setting (pk : Party G → Bytes) : Setting G Unit := ⟨.ret ((), fun _ => false), fun _ _ => 0, T.home, T.bytes pk, fun _ => []⟩
/-- The task that the parts name, with the name of its sharing. The hashes of the committee and of the key are tested apart. -/
def Site.shape : List Bytes → Option (Task G × Bytes)
  | version :: [kind] :: [K] :: _ :: listed :: name :: more =>
    let S := (G.members T.home).filter fun i => listed.tail.contains (.ofNat 256 (G.point i)); let key : KeyInfo := ⟨0, 0, 0, 0, 0⟩
    if version = text "moulin-m-1" ∧ listed = counted ((S.sort (· ≤ ·)).map G.point) then match kind.val, more with
      | 1, [s] => if K = 0 ∧ name = [] ∧ S = G.members T.home ∧ s = text "sealed" then some (.keygen T.home, []) else none
      | 2, [_, s] => if s = text "sealed" then some (.batch S key ⟨K, 0, 0⟩, name) else none
      | 4, [[slots, w], _, s] => if slots ≠ 0 ∧ s = text "sealed" then some (.batch S key ⟨K, slots, w⟩, name) else none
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
  [text "moulin-m-1", [1], [0], cx, counted (((G.members T.home).sort (· ≤ ·)).map G.point), [], text "sealed"]
/-- The input of a half of a pair key, of coins, and of the key of the wide integers. -/
def Site.input : More G → Option Fun := let N := T.setting pk; fun
  | .half k a b h => if h.1 = .keygen T.home ∧ N.Names [a, b] then
      some (.prf (List.ofFn k) (label "pair") (encode [part a, part b, cx, List.ofFn h.2.1, List.ofFn h.2.2])) else none
  | .coins sv t i j => if t = .keygen T.home ∧ N.Names [i, j] then some (prfIn sv "sealed coins" [encode (T.making (G := G) cx), num i, num j, N.key j]) else none
  | .source seed => some (xofIn "source" [List.ofFn seed, [], le 8 3])
  | _ => none
def wideIn (seed : Dig) (j : Fin 4) : Fun := xofIn "draw" [List.ofFn seed, text "wide", le 2 j]
def padIn (k rid : Dig) (a b : Party G) (h : Bool) : Fun := prfIn k "pad" [List.ofFn rid, part a, part b, le 8 (modulus h)]
def _root_.MoulinMajority.Sealed.OnBytes.Keys.More.cut : (x : More G) → (ℕ → Fin 256) → x.Ans | .half .., u => fun k => u k | .coins .., u => fun k => u k | .source _, u => fun k => u k | .wide _, _ => 0 | .pad .., _ => 0
/-- The value at a further point. -/
def Site.value : (x : More G) → Octets G x.Ans
  | .wide seed => lifted (each 4 fun j => fn (wideIn seed j))
  | .pad k rid a b => if (T.setting pk).Names [a, b] then lifted do
      let u ← fn (padIn k rid a b false); let v ← fn (padIn k rid a b true)
      pure fun n => ((Stream.draw u (modulus false) n : Moulin.Fp), (Stream.draw v (modulus true) n : Fq))
    else .ask (.inr (.pad k rid a b)) .ret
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
variable (K : MoulinMajority.Kem)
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
end MoulinMajority.Sealed.OnBytes.Keys.Making
