import MoulinMajority.Sealed.Adaptive.Moves.Witness
import MoulinMajority.Witness.OnBytes.Kit
/-! # A KEM that shows its secrets, and tags on bytes

*KemShown* is a control. It shows on one path how shown secrets of the KEM give the key, and that the term for the KEM is needed follows by reading. It plays the key generation of `Moves/Witness` under a KEM whose Decaps ignores its key, such as the stand-in `plainKem`. The network lets no machine fall.
It reads the secrets of all pairs from the ciphertexts of round 1, and then runs the code of all members itself, from the seed 0, the hedge 0 and the spare keys 0. The limits are those of the chosen tables.
They fix the streams under the true keys alone, so the network needs these keys. But they give the identifier 0 for all nonces and the wide integers 0 for all hedges, so it needs neither the spoken nonces nor the later words. The key is fixed
before the table, where a constant guess wins too, so the claim is on what this network computes. It names one path for each table and bounds no chance. It has no resharing, and no claim here shows what a failed ciphertext does.

*TagsOnBytes* is a property of the formats of the two key runs, for all committees with 3 ≤ T ≤ N ≤ 128. That each entry of an honest run meets its premise is read off the formats and is not part of the claim. Batches and online phases are left out. -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Adaptive.Sessions hiding Given
open Shared.Games Moulin.Proof
variable {G : Setup} (T : Site) (K : MoulinMajority.Kem)

/-- Decaps ignores its key, so a ciphertext shows its secret. -/
def Shows (K : MoulinMajority.Kem) : Prop := ∀ a b c, K.dec a c = K.dec b c
/-- The network answers its own moves, with the directory pk and the states e, and calls the oracles alone. -/
def dry (pk : Party G → Bytes) : (z : Threshold.Move (onBytes T K G)) → (Party G → Machine G) → Octets G (z.Reply × (Party G → Machine G))
  | .oracle z, e => .ask z fun y => .ret (y, e)
  | .step i _ x, e => (fun y => (some (y.1, []), update e i y.2)) <$> machine T K i (e i) x
  | .ideal _ j, e => pure (some (pk j), e)
  | .corrupt _, e => pure (none, e)
/-- The turns 1 to n of the key generation on the parts y, after the start x. -/
def later (y : List Bytes) (x : Round G) : ℕ → Net T K G (Round G)
  | 0 => pure x
  | n + 1 => do turn T K 0 (born G) y (n + 1) (← later y x n)
/-- A made-up member starts from zeros. Then the ciphertexts in the words w, with the secrets that they show, take the place of its own. -/
def mimic (pk : Party G → Bytes) (y : List Bytes) (w : Words G) (i : Party G) : Octets G (Said G × Machine G) :=
  let s : Machine G := (((0, 0), { seed := 0, pk := pk }), {}); let l := (placed (born G) (mates i (born G))).zip (w i).cts
  if i ∈ G.members 0 then (fun z => ({ z.1 with cts := (w i).cts }, (z.2.1.1, { z.2.1.2 with made := l.map fun c => (c, decaps (gear K G) 0 c.2) }),
    { z.2.2 with procs := fun p => (z.2.2.procs p).map fun a => { a with sent := fun j => (l.lookup j).getD 0 } })) <$> machine T K i s (.inr (.open 0 (encode y) 0 0 none))
  else pure ({}, s)
/-- The network makes the key with the members. Then it makes it again with made-up members, and interpolates their shares at 0. -/
def spying : Net T K G (Guess G) := do
  let pk ← each G.n fun j => (.ask (.ideal none j) fun y => .ret (y.getD []) : Net T K G Bytes)
  let y := bornParts G (← cohortOf T K 0); let x ← turn T K 0 (born G) y 0 (0, fun _ => {}); let _ ← later T K y x 28
  let m ← look T K (each G.n (mimic T K pk y x.2))
  let e ← look T K (Prod.snd <$> (later T K y (0, fun i => (m i).1) 27).serve (dry T K pk) fun i => (m i).2)
  pure (.key (((List.finRange G.n).findSome? fun i => (e i).2.records.head?.map (·.1)).getD ⟨0, 0, 0, 0, 0⟩)
    (both fun k => (MoulinMajority.through G.point (G.members 0) (fun i => (e i).2.records.head?.elim 0 (·.2.1)) 0 k).1.valMinAbs))
/-- The stand-in shows its secrets. Under each KEM that does, at the chosen tables, the network names the key with no fall, within the budget, the caps and the trust. -/
def KemShown : Prop := Shows MoulinMajority.ByteMove.Wit.plainKem ∧ ∀ G, Ready G → ∀ g s B, InRange s → bits (G.params 0).row s = (true, true) → ∃ (A : Table G) (key : KeyInfo),
  Shifted B A ∧ ∀ (T : Site) (K : MoulinMajority.Kem), T.Even K → Shows K → ∀ (o : Tables G) S h x, Chosen T K o h x g A → Apart T K o x → Unfailing K (born G) o h x (bornParts G (hashAt T K o x 0)) →
    ∃ z, (.key key s, z) ∈ outcomes o (spying T K) (opening T K S h x) ∧ fallen z = ∅ ∧ ¬ Twice (asRead z) ∧ fixed o (judge T K exposed (.key key s) z) = .pure True

/-- The name and the form of the entry of j, for a field with tags. -/
def tagForm (t : Task G) (j : Party G) : Field G → Option (String × MoulinMajority.Form)
  | x@(.echo name ..) => some (name, x.entry t j)
  | x@(.batched name _) => some (name, (x.piece t).1)
  | _ => none
/-- In each round of the two key runs, a tag on an entry that its bytes give back covers the name of the field and these bytes. They are short, so between parties with numbers on the wire the tag is a value of PRF and not of the spare table. -/
def TagsOnBytes : Prop := ∀ G, Ready G → ∀ (K : MoulinMajority.Kem) (f : Face G), (f.task = born G ∨ ∃ key : KeyInfo, key.committee = 0 ∧ f.task = handed G key) → (∀ r ∈ f.past, r.request.1 = []) →
  ∀ x ∈ fieldsAt f.task f.past.length, ∀ j ∈ x.senders f.task, ∀ y ∈ tagForm f.task j x, ∀ e, unpack y.2 (pack y.2 e) = e →
    (gear K G).said f j e = .inl (text y.1, pack y.2 e) ∧ ∀ (T : Site) pk k (n : Labels G) v, (inParts n).isSome → (T.input pk (.keyed k (.echo n v (.inl (text y.1, pack y.2 e))))).isSome
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
