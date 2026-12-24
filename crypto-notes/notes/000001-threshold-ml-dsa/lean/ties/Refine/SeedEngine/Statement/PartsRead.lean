import Refine.SeedEngine.Statement.PartsTaken
import Refine.SeedEngine.Statement.UnseenRelay
/-! # A target reads a reply with parts

All places of a round, by section 1 of specs/moulin-on-coverings.md, and the bytes that enter the chain. -/
noncomputable section
namespace Refine.SeedEngine.Batch.OnSlots
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)

variable (x : Party)
/-- What the target has read of a reply: a refusal or not, the memory, the bytes for the chain and those of each part. -/
structure Read where
  ok : Except Abort Unit
  mem : Mem
  chain : Bytes
  parts : ℕ → Bytes
/-- Place number i of the next round. After a refusal nothing more is read. -/
def readAt (reply : Bytes) (a : Read) (i : ℕ) : Read :=
  let L := places x.plan (x.done + 1)
  let s := step x.plan L[i]!
  let rest := reply.drop ((L.take i).map fun p => seenBytes (step x.plan p) x.me).sum
  let own := x.lists.drop ((L.take i).map fun p => ownBytes (step x.plan p) x.me).sum
  if a.ok ≠ .ok () then a
  else if s.unseen.val ≠ 0 then match partTaken x.plan s x.me (rest.take (seenBytes s x.me)) a.mem with
    | (.ok b, m) => { a with mem := m, parts := update a.parts s.part.val (a.parts s.part.val ++ b) }
    | (.error e, m) => { a with ok := .error e, mem := m }
  else match Party.opened s x.me (if IsLoose s then rest.take (replied s x.me) else rebuild (portions s x.me) rest own) with
    | some e => { a with mem := Party.shows x.plan L[i]! e a.mem, chain := a.chain ++ rebuild (portions s x.me) rest own }
    | none => { a with ok := .error .Malformed }
def readAll (reply : Bytes) : Read :=
  (List.range (places x.plan (x.done + 1)).length).foldl (readAt x reply) ⟨.ok (), x.mem, [], fun _ => []⟩
/-- The bytes for the chain: the replies outside parts, and then one hash for each part. -/
def chainBytes (reply : Bytes) : Bytes :=
  let r := x.done + 1
  (readAll x reply).chain ++ closing (unseenSets x.plan r) x.me r x.g (readAll x reply).parts
    (reply.drop ((places x.plan r).map fun p => seenBytes (step x.plan p) x.me).sum)

/-- **take_places** returns on all replies that are long enough. It starts the sponges of the parts on the round and the last digest, and
only the store changes. -/
def TakesPlaces : Prop := Words64 → ∀ (r : run.Run) (x : Party) (reply : Slice U8) c, let P := x.plan
  Regular P → PartsOk P → (∀ p < P.steps.val.length, (step P p).unseen.val < 2 ^ P.terms.n.val) →
  r.plan = P → r.me.val = x.me → x.me ∈ allTargets P → IsSmall r.small (deg P) → bytes r.g.val = x.g → r.done.val = x.done →
  bytes r.lists.val = x.lists → Stands P r.store x.mem → x.done < rounds P →
  x.lists.length = ((places P (x.done + 1)).map fun p => ownBytes (step P p) x.me).sum → seenBy P (x.done + 1) x.me ≤ reply.val.length →
  Chains c (x.done + 1) x.g [] →
  run.Run.take_places r reply c ⦃ o r' c' => r' = { r with store := r'.store } ∧ Stands P r'.store (readAll x (bytes reply.val)).mem ∧
    match (readAll x (bytes reply.val)).ok with
    | .ok _ => o = .Ok () ∧ Chains c' (x.done + 1) x.g (chainBytes x (bytes reply.val))
    | .error e => o = .Err e ⦄

/-- **One chain, with parts.** Let the coordinator answer a round, and let a target take its reply with no refusal. It then feeds the chain
the bytes that entered it at the coordinator, if it lies in at most one set of the round, no mask serves twice, and it holds its points of
the masks in the parts that it sees. -/
def ChainsParts : Prop := ∀ (x : Party) m v, let P := x.plan; let r := x.done + 1; let l := answers P r m
  Regular P → PartsOk P → r ≤ rounds P → Passes P r m → v ∈ ranks P → x.me = holder P v → x.lists = ownLists P r x.me m[v]! →
  (unseenSets P r).countP (·.testBit x.me) ≤ 1 → (P.steps.val.flatMap fun s => s.mask.toList ++ s.also.val.map (·.1)).Nodup →
  (∀ p ∈ places P r, (step P p).unseen.val ≠ 0 → ¬ (step P p).unseen.val.testBit x.me → ∀ a ∈ (step P p).mask, (x.mem.points a.val).There) →
  (readAll x (seenTo P l v ++ hashesTo P r x.g l v)).ok = .ok () →
  chainBytes x (seenTo P l v ++ hashesTo P r x.g l v) = chainedApart l ++ (partHashes P r x.g l).flatten

/-- The rules on plans in these claims can be met with a place in a part, on a plan changed by hand. -/
def PartsPlanned : Prop := ∃ P, Regular P ∧ PartsOk P ∧ (∀ p < P.steps.val.length, (step P p).unseen.val < 2 ^ P.terms.n.val) ∧
  (P.steps.val.flatMap fun s => s.mask.toList ++ s.also.val.map (·.1)).Nodup ∧ 1 ≤ rounds P ∧ unseenSets P 1 = [1]

def ReadsParts : Prop := TakesPlaces ∧ ChainsParts ∧ PartsPlanned

end Refine.SeedEngine.Batch.OnSlots
