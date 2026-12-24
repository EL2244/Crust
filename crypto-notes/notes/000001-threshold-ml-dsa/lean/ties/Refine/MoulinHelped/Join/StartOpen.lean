import Refine.MoulinHelped.Join.Base
open MoulinMajority MoulinHelped
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped
open Moulin.Engine (nth)
variable {G : Setup}

def openWith (s : Wires G) (j : Party G) (data : Bytes) (rest : List Bytes → MoulinHelped.Task G → (Party G → ℕ) → W G Bytes) : W G Bytes := do
  let some parts@(ver :: [kd] :: [kb] :: ros :: sts :: nm :: more) := decodeParts data | failure
  let home (y : Bytes) := (s.committees.find? (·.2.2 = y)).map (·.1)
  let some ρ := home ros | failure
  let S := (G.members ρ).filter fun i => sts.tail.contains (.ofNat 256 (G.point i)); let numbers := (S.sort (· ≤ ·)).map G.point
  let points (y : Bytes) := (y.tail.map (·.val)).toFinset
  let held := s.stored.find? fun y => y.2.1 = nm ∧ y.2.2.1.committee = ρ ∧ (j ∈ S → y.1 = j)
  let (t, keys) : MoulinHelped.Task G × (Party G → ℕ) ← match kd.val, more, held with
    | 1, [], _ => do need' (kb = 0 ∧ nm = [] ∧ S = G.members ρ ∧ sts = counted numbers); pure (.keygen ρ, 0)
    | 2, [T, y], some x => do
      need' (sts = counted numbers ∧ T = counted ((points T).sort (· ≤ ·)) ∧ y = (← keyHash x.2.2.1))
      pure (.batch S x.2.2.1 ⟨kb, 0, 0, points T⟩, x.2.2.2)
    | 4, [T, [slots, w], y], some x => do
      need' (slots ≠ 0 ∧ sts = counted numbers ∧ T = counted ((points T).sort (· ≤ ·)) ∧ y = (← keyHash x.2.2.1))
      pure (.batch S x.2.2.1 ⟨kb, slots, w, points T⟩, x.2.2.2)
    | 3, [new, y], some x => do
      let some ρ' := home new | failure
      need' (kb = 0 ∧ sts = le 1 #S ++ numbers.flatMap (le 2) ∧ y = (← keyHash x.2.2.1))
      pure (.reshare S x.2.2.1 ρ', if j ∈ S then x.2.2.2 else 0)
    | _, _, _ => failure
  need' (ver = text "moulin-h-1")
  rest parts t keys

def committeeKey (w : Wires G) (i : Party G) : Bytes :=
  ((w.committees.lookup (G.committee i)).elim [] (·.1) |>.drop (4 + 1568 * (G.point i - 1))).take 1568

def openRest (k : Kit G) (s : Wires G) (j : Party G) (parts : List Bytes) (t : MoulinHelped.Task G) (keys : Party G → ℕ) : W G Bytes := do
  let c ← MoulinHelped.down .count
  let .sent b ← MoulinHelped.down (.start j t) | failure
  let l : Link G := { party := j, task := t, parts := parts, runBelow := .inl c, first := c, keys := keys }
  MoulinHelped.down (.sec .source)
  let sent ← ((l.fields.filter (j ∈ ·.senders t)).flatMap (·.targets t j)).mapM fun i => do
    let key := ((s.committees.lookup (G.committee i)).elim [] (·.1) |>.drop (4 + 1568 * (G.point i - 1))).take 1568
    need' (k.K.key key)
    let some y ← MoulinHelped.down (.sec (.enc (if i ∈ G.corrupt then .inr key else .inl (k.host i)))) | failure
    pure (i, y)
  if t.attempts = 0 then MoulinHelped.down (.sec .source)
  let nonce ← MoulinHelped.down (.sec .nonce)
  let seeds ← (List.range (if j ∈ t.rounders then t.candidates else 0)).mapM fun _ => MoulinHelped.down (.sec .seed)
  let l := { l with nonce := nonce, seeds := seeds, sent := fun i => (sent.lookup i).getD ([], 0) }
  modify fun s => { s with links := s.links ++ [l] }
  l.put s.links.length (.sent b)

theorem opening_eq (k : Kit G) (j : Party G) (data : Bytes) :
    MoulinHelped.startRun k j data = (do let s ← get; openWith s j data (openRest k s j)) := rfl

def startKeyHash (X : Tables) (key : KeyInfo) : Bytes := let T := ofQ (nth key.t)
  List.ofFn (X.hashOf "key" [List.ofFn key.rho, MoulinHelped.pack [(true, 1536)] T,
    List.ofFn (X.hashOf "image" [MoulinHelped.pack [(true, 1536)] (ofQ (nth ((X.ora (.a key.rho)).app fun n => (T n).2)))])])

def testsOf (X : Tables) (s : Wires G) (j : Party G) (data : Bytes) : Option (List Bytes × MoulinHelped.Task G × (Party G → ℕ)) := do
  let some parts@(ver :: [kd] :: [kb] :: ros :: sts :: nm :: more) := decodeParts data | none
  let home (y : Bytes) := (s.committees.find? (·.2.2 = y)).map (·.1)
  let some ρ := home ros | none
  let S := (G.members ρ).filter fun i => sts.tail.contains (.ofNat 256 (G.point i)); let numbers := (S.sort (· ≤ ·)).map G.point
  let points (y : Bytes) := (y.tail.map (·.val)).toFinset
  let held := s.stored.find? fun y => y.2.1 = nm ∧ y.2.2.1.committee = ρ ∧ (j ∈ S → y.1 = j)
  let (t, keys) : MoulinHelped.Task G × (Party G → ℕ) ← match kd.val, more, held with
    | 1, [], _ => if kb = 0 ∧ nm = [] ∧ S = G.members ρ ∧ sts = counted numbers then some (.keygen ρ, 0) else none
    | 2, [T, y], some x => if sts = counted numbers ∧ T = counted ((points T).sort (· ≤ ·)) ∧ y = startKeyHash X x.2.2.1 then
        some (.batch S x.2.2.1 ⟨kb, 0, 0, points T⟩, x.2.2.2) else none
    | 4, [T, [slots, w], y], some x => if slots ≠ 0 ∧ sts = counted numbers ∧ T = counted ((points T).sort (· ≤ ·)) ∧ y = startKeyHash X x.2.2.1 then
        some (.batch S x.2.2.1 ⟨kb, slots, w, points T⟩, x.2.2.2) else none
    | 3, [new, y], some x => do
      let some ρ' := home new | none
      if kb = 0 ∧ sts = le 1 #S ++ numbers.flatMap (le 2) ∧ y = startKeyHash X x.2.2.1 then
        some (.reshare S x.2.2.1 ρ', if j ∈ S then x.2.2.2 else 0) else none
    | _, _, _ => none
  if ver = text "moulin-h-1" then some (parts, t, keys) else none

def openTargets (t : MoulinHelped.Task G) (j : Party G) : List (Party G) :=
  let l : Link G := { party := j, task := t, parts := [], runBelow := .inl 0, first := 0, keys := 0 }
  (l.fields.filter (j ∈ ·.senders t)).flatMap (·.targets t j)
structure OpensAt (k : Kit G) (s : OnState G) (j : Party G) (t : MoulinHelped.Task G) (keys : Party G → ℕ) (d : Duty G) : Prop where
  (core : t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ s.1.2.2.1.runs.length < G.maxRuns ∧ (s.1.2.2.2.share t j).isSome ∧
    (t.IsLeader j → s.1.2.2.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2))
  (hostKey : ∀ i ∈ openTargets t j, d.hostKey i = committeeKey s.1.1 i)
  (honest : ∀ i ∈ openTargets t j, i ∉ G.corrupt → committeeKey s.1.1 i = s.2.1.pk (k.host i) ∧ k.host (k.host i) = k.host i)
  (room : openTargets t j = [] ∨ s.2.2.2.length + ((openTargets t j).filter (· ∉ G.corrupt)).length ≤ k.m)
  (pos : 32 * (openTargets t j).length + 64 * (1 + t.candidates) ≤ 2 ^ 25)
  (keys : ∀ i ∈ t.partyList ++ t.receiverList, i ≠ j → j ∈ t.parties → i ∈ t.parties → (∀ ρ, t ≠ .keygen ρ) →
    s.2.1.pairs.getD (keys i) [] = d.keys i ∧ keys i < s.2.1.pairs.length)

end Refine.Helped
