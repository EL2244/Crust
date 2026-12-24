import MoulinMajority.Sealed.OnBytes.Statement
import MoulinMajority.Sealed.OnBytes.Chosen.RealKem.Layer
/-! # The sealed game on bytes, with key generation on keys that corrupt members choose

The game of `OnBytes/Keys/Game`, whose first three paragraphs on points, oracles, forgeries, approvals, budget and caps hold here. The adversary gives the bytes of the committee at each start of a key generation, after it has
seen the keys of honest machines and called the oracles. The keys of corrupt members and the 96 free bytes are the adversary's, anew at each start, and two honest members may get different bytes. A party refuses
equal keys and a partner's key that fails the test of the KEM. A batch tests the hash of the committee that its share was made in. A store shows this hash too, but the goals name a sharing by its public part, so no
claim says on which description a key was made. Corrupt machines still get a seed, which no step reads. The labels of nonces and secrets hold the key of the honest party.

*More for the adversary.* Many descriptions and key generations may share one set of honest keys, also after a share was stored, which the specification refuses. They count against the cap on identifiers.

*Less for the adversary.* Key generation starts only on bytes with the fixed threshold and size that list each honest key at its place. This is a test of the game, which stands for the approval of the operators. No party
can make it, and the code answers a start on other bytes. Batches start with no approval. All descriptions share the keys, hedges and places of the honest members, so the new honest keys of a retry or of a second signing
key lie in another instance of the game, and no claim joins instances. Places are fixed before keys, so a committee ordered by its keys is outside. No copy of a live honest key is in play: inside the committee it is
refused, and a machine outside never runs. Other uses of honest keys are left out.

*Void settings.* If honest keys fail the test, repeat or have another length than 1,568 bytes, or if the indices are not 1 to N, no key generation of the code's form ends and the claims say nothing. A ciphertext
of another length under a listed key is cut or padded, where the code refuses.

*Left out.* Resharing, reports, key files, order numbers, erasure and expiry. The last reply of a key generation gets no answer, and corruption is static. The relay reads the honest keys before the first call of the
adversary. One ciphertext to an honest member with two secrets counts as a win. An approval names the identifier of the key generation, the signers and the attempts, and not the name of the sharing (the
specification's approvals name no attempts, and by hand the step to them costs at most twice the steps). The limits of `Sealed/Keys/Layer` and `Chosen/RealKem/Layer` hold but for these: the KEM is not ideal, corrupt members list keys of their choice, inputs are bytes, draws
hold the kind of the run, labels and tasks hold keys, equal keys are refused, late pads lie under pair keys, and a batch reads the share that its task names. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen.Making
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup plain Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {α : Type}

/-- The committee. -/
structure Site where (home : ℕ)
variable (T : Site)
def Site.header (G : Setup) : Bytes := [G.threshold T.home, #(G.members T.home), 97].map (.ofNat 256)
/-- The labels of OnBytes/Game under the keys q. -/
def Site.under (q : Party G → Bytes) : Setting G Unit :=
  ⟨.ret ((), fun _ => false), fun _ _ => 0, T.home, T.header G ++ ((G.members T.home).sort (· ≤ ·)).flatMap q, fun _ => []⟩
/-- The keys q differ, and are those of pk at honest members. -/
def Site.Labels (pk q : Party G → Bytes) : Prop := (T.under q).Apart ∧ ∀ j ∈ G.members T.home \ G.corrupt, (T.under q).key j = pk j
/-- The key of an honest machine. For a corrupt machine, whose nonces no machine reads, the first string of its index and a counter that is the key of no honest member. -/
@[irreducible] def Site.strings (pk : Party G → Bytes) (j : Party G) : Bytes := let s (k : ℕ) := le 784 (G.point j) ++ le 784 k
  if j ∈ G.corrupt then s (((List.range 129).find? fun k => ∀ i ∈ G.members T.home \ G.corrupt, pk i ≠ s k).getD 0) else pk j
def Site.setting (pk : Party G → Bytes) : Setting G Unit := T.under (T.strings pk)
abbrev Site.Labelled (pk : Party G → Bytes) : Prop := T.Labels pk (T.strings pk)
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
/-- The key that the bytes y of a committee list for j. -/
def keyAt (y : Bytes) (j : Party G) : Bytes := (y.drop (3 + 1568 * (G.point j - 1))).take 1568
/-- The formats of OnBytes/Wire, the ciphertexts of the first reply, the listed keys, and encapsulation under them. -/
def Site.wire (K : MoulinMajority.Kem) : Wire G :=
  { (T.under (G := G) fun _ => []).wire with
    shape := T.shape
    cts := fun t i y => (ownCut (linkAt t 0 i) y).map fun x j => (x.ps.find? (·.1.2 = j)).elim 0 fun z => block 1568 z.2 0
    keyIn := keyAt, wrap := RealKem.encaps K }

/-- The oracles of OnBytes/Game, and a spare table for the further points. -/
abbrev Octet (G : Setup) := OnBytes.Octet G ⊕ More G
abbrev Octet.Ans (G : Setup) : Octet G → Type := Two (OnBytes.Octet.Ans G) More.Ans
def Octet.law (G : Setup) : (z : Octet G) → PMF (Octet.Ans G z) := laws (OnBytes.Octet.law G) More.law
abbrev Octets (G : Setup) := Prog (Octet G) (Octet.Ans G)
def lifted (p : OnBytes.Octets G α) : Octets G α := p.via fun z => .ask (.inl z) .ret
variable (pk : Party G → Bytes)
/-- The input of a half of a pair key, of coins, of the key of the wide integers and of the hash of a committee. -/
def Site.input : More G → Option Fun := let N := T.setting pk; fun
  | .half k a b h => if h.1.2 = 0 ∧ N.Names [a, b] [h.1.1] then
      some (.prf (List.ofFn k) (label "pair") (encode [part a, part b, h.1.1, List.ofFn h.2.1, List.ofFn h.2.2])) else none
  | .coins sv d i j => if d.t = .keygen T.home ∧ N.Names [i, j] (encode d.parts :: d.key :: d.parts) then
      some (prfIn sv "sealed coins" [encode d.parts, num i, num j, d.key]) else none
  | .source seed => some (xofIn "source" [List.ofFn seed, [], le 8 3])
  | .cohort y => if N.Names [] [y] then some (hashIn "cohort" [y]) else none
  | _ => none
def wideIn (seed : Dig) (j : Fin 4) : Fun := xofIn "draw" [List.ofFn seed, text "wide", le 2 j]
def padIn (k rid : Dig) (a b : Party G) (h : Bool) : Fun := prfIn k "pad" [List.ofFn rid, part a, part b, le 8 (modulus h)]
def _root_.MoulinMajority.Sealed.OnBytes.Chosen.More.cut : (x : More G) → (ℕ → Fin 256) → x.Ans | .half .., u => fun k => u k | .coins .., u => fun k => u k | .source _, u | .cohort _, u => fun k => u k | .wide _, _ => 0 | .pad .., _ => 0
/-- The value at a further point. -/
def Site.value : (x : More G) → Octets G x.Ans
  | .wide seed => lifted (each 4 fun j => fn (wideIn seed j))
  | .pad k rid a b => if (T.setting pk).Names [a, b] then lifted do
      let u ← fn (padIn k rid a b false); let v ← fn (padIn k rid a b true)
      pure fun n => ((Stream.draw u (modulus false) n : Moulin.Fp), (Stream.draw v (modulus true) n : Fq))
    else .ask (.inr (.pad k rid a b)) .ret
  | x => (T.input pk x).elim (.ask (.inr x) .ret) fun f => lifted ((fun y => x.cut (bytesOf f y)) <$> fn f)
def Site.oracle : (z : Oracle G) → Octets G (Oracle.Ans G z) | .inl z => lifted ((T.setting pk).oracle z) | .inr x => T.value pk x
variable (K : MoulinMajority.Kem)
/-- Party i takes the bytes y of a committee. -/
def Site.Takes (i : Party G) (y : Bytes) : Prop := let S := G.members T.home
  y.length = 99 + 1568 * #S ∧ y.take 3 = T.header G ∧ (∀ j ∈ S, (keyAt y j).length = 1568) ∧ Set.InjOn (keyAt (G := G) y) S ∧ (∀ j ∈ S \ G.corrupt, keyAt y j = pk j) ∧ ∀ j ∈ S.erase i, K.key (keyAt y j)
/-- Open process p on the bytes of a task, a period, a seed and, for key generation, the bytes of the committee; copy a process; or feed it. -/
inductive Bid | «open» (p : ℕ) (task : Bytes) (period : Fin (2 ^ 64)) (seed : Dig) (about : Bytes) | copy (p p' : ℕ) | feed (p : ℕ) (y : Feed)
/-- The stored sharings of a machine by name, with the public part and the hash of the committee. -/
abbrev Kept := List (Bytes × KeyInfo × Bytes)
def Kept.after (l : Kept) (y : Said G) : Kept := l ++ (y.stored.map (y.name, ·, y.cohort)).toList
/-- The order to the process of party i. The purpose of the draw is the kind of the run, and a copy of a process onto itself stands for a refusal. -/
def Site.order (i : Party G) (l : Kept) : Bid → OnBytes.Octets G (Order G)
  | .copy p p' => pure (.copy p p')
  | .feed p y => pure (.feed p y)
  | .open p task period seed about => match (decodeParts task).bind fun parts => (T.shape (G := G) parts).map (parts, ·) with
    | some (parts, t, name) => if T.Labelled pk then match t, l.lookup name with
        | .keygen _, _ => pure (if T.Takes pk K i about ∧ (parts.getD 3 []).length = 64 then .start p t (period + 2 ^ 64, seed) parts about else .copy p p)
        | .batch S _ n, some (key, cx) => (fun y => if parts.getD 3 [] = cx ∧ parts.getD (parts.length - 2) [] = y then
            .start p (.batch S key n) (period + 2 ^ 64 * (if t.slots = 0 then 2 else 4), seed) parts [] else .copy p p) <$> keyHash key
        | _, _ => pure (.copy p p)
      else pure (.copy p p)
    | none => pure (.copy p p)
/-- The scheme on bytes. -/
@[reducible] def onBytes (G : Setup) : Scheme (types G Unit) (Octet G) (Octet.Ans G) where
  In := Bid
  Out := Said G
  State := (RealKem.real K (T.wire (G := G) K)).State × Kept
  Shared := Party G → Bytes
  Ask := Party G
  Ans _ := Bytes
  setup := (fun y => (y.1, fun i => (y.2.1 i, []), y.2.2)) <$> (RealKem.real K (T.wire K)).setup.via (T.oracle fun _ => [])
  card _ i := i
  coins := .pure ()
  step i _ x _ s := onOracles do
    let o ← x.elim (pure ∘ .inl) fun b => .inr <$> lifted (T.order s.1.2.pk K i s.2 b)
    (fun y => ((y.1.1, []), ((s.1.1.1, y.1.2), y.2), s.2.after y.1.1)) <$>
      (((s.1.1.2.step i (T.wire K) o).via (Wish.real i s.1.1.1.1 s.1.1.1.2)).serve (RealKem.Purse.use K i) s.1.2).via (T.oracle s.1.2.pk)
  ideal _ _ j z := pure (z j, z)
  verify pub k msg σ := ((RealKem.real K (T.wire K)).verify pub k msg σ).via (T.oracle fun _ => [])
variable {T K}
/-- The record of a run as the goals read it. -/
def asRead (g : Config (onBytes T K G)) : Config (RealKem.real K (T.wire (G := G) K)) :=
  ⟨⟨g.log.pub, g.log.events.map fun | .step i r x y n => .step i r (x.map id fun _ => .copy 0 0) y n | .corrupt i => .corrupt i⟩, fun i => (g.state i).1, g.shared⟩
variable (T K)
/-- The chance of reaching a goal, or of one ciphertext with two secrets from an honest machine to an honest member. The goals call H and ExpandA alone. -/
def reach (win : Goal (layered (T.wire (G := G) K)) α) (A : Threshold.Adversary (onBytes T K G) α) : ℝ :=
  (Model.static fun c => c.T - 1 : Model (onBytes T K G)).adv (.random (Octet.law G)) G.corrupt
    (fun a g => (· ∨ RealKem.Twice K (T.wire K) (asRead g)) <$> (win a (RealKem.plain (asRead g))).via (T.oracle fun _ => [])) A
end MoulinMajority.Sealed.OnBytes.Chosen.Making
