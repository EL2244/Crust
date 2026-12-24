import Consensus.Receipts.Statement
/-! # Runs in which the premises are met, and controls

With four members, 0, 1 and 2 are honest, member 3 cheats, and a deadline comes after two heights. -/
namespace Consensus.Receipts.Witness
open Finset

instance {N : ℕ} (honest : Finset (Fin N)) (b : Board N) (e : Entry N) : Decidable (Fair honest b e) := by
  cases e <;> unfold Fair <;> infer_instance

instance {N : ℕ} (r : ℕ) (s : Stage) (j : Fin N) (e : Entry N) : Decidable (Due r s j e) := by
  cases e <;> unfold Due <;> infer_instance

instance {N : ℕ} (D : Data N) (honest : Finset (Fin N)) (b : Board N) (e : Entry N) :
    Decidable (Honest D honest b e) := by
  cases e <;> unfold Honest <;> infer_instance

set_option synthInstance.maxSize 1024 in
instance {N : ℕ} (q w : ℕ) (B : Blocks N) (E : ℕ) (honest : Finset (Fin N)) (live : ℕ → Bool) :
    Decidable (Timely q w B E honest live) := by
  unfold Timely; infer_instance

instance {N : ℕ} (q w : ℕ) (B : Blocks N) (E : ℕ) (honest : Finset (Fin N)) (D : Data N) :
    Decidable (Truthful q w B E honest D) := by
  unfold Truthful; infer_instance

set_option synthInstance.maxSize 1024 in
instance {N : ℕ} (R : Round N) (honest : Finset (Fin N)) (D : Data N) (s : Fin N) :
    Decidable (Stands R honest D s) := by
  unfold Stands; infer_instance

def honest : Finset (Fin 4) := {0, 1, 2}
def always (_ : ℕ) : Bool := true

/-- A bound round. The cheater gives its head to members 0 and 1 and its part to member 0 alone, claims to lack all
parts, and sends no receipt for bundles. -/
def bound : Blocks 4 where
  entries
    | 1 => [.post 1 0 ⟨10, .bound⟩, .post 1 1 ⟨11, .bound⟩, .post 1 3 ⟨13, .bound⟩]
    | 2 => [.post 1 2 ⟨12, .bound⟩]
    | 3 => [.heads 1 3 {0, 1, 2, 3} ∅]
    | 4 => [.heads 1 0 {0, 1, 2, 3} {0, 1, 2, 3}, .heads 1 1 {0, 1, 2, 3} {0, 1, 2}, .heads 1 2 {0, 1, 2} {0, 1, 2}]
    | 6 => [.shows 1 0 20, .shows 1 1 21, .shows 1 2 22]
    | 8 => [.bundles 1 0 {0, 1, 2}, .bundles 1 1 {0, 1, 2}, .bundles 1 2 {0, 1, 2}]
    | _ => []

def boundData : Data 4 where
  head j n := n != 13 || j != 2
  part j n i := if n = 13 then j == 0 && i == 0 else i == j || i == 3

/-- All premises hold in a run in which a bound round takes its four windows, the honest posts count after their
shows, and the cheater, who owes more than f parts, is dropped. -/
theorem met : #honestᶜ ≤ faults 4 ∧ Timely (quorum 4) 2 bound 8 honest always ∧
    Truthful (quorum 4) 2 bound 8 honest boundData ∧
    ((run (quorum 4) 2 bound 8).closed.map fun c => (c.height, c.data.counted (quorum 4))) = [(8, {0, 1, 2})] := by
  decide +kernel

/-- The same run without the show of member 2. -/
def late : Blocks 4 where
  entries h := (bound.entries h).erase (.shows 1 2 22) |>.map fun
    | .bundles r j S => .bundles r j (S.erase 2)
    | e => e

/-- Control: if an honest show misses its stage, the premise fails and an honest post does not count. -/
theorem missed : ¬Timely (quorum 4) 2 late 8 honest always ∧
    ((run (quorum 4) 2 late 8).closed.map fun c => c.data.counted (quorum 4)) = [{0, 1}] := by
  decide +kernel

/-- The cheater gives its head to member 0 alone. -/
def scarce : Blocks 4 where
  entries
    | 1 => [.post 1 0 ⟨10, .plain⟩, .post 1 1 ⟨11, .plain⟩, .post 1 2 ⟨12, .plain⟩, .post 1 3 ⟨13, .plain⟩]
    | 2 => [.heads 1 0 {0, 1, 2, 3} ∅, .heads 1 1 {0, 1, 2} ∅, .heads 1 2 {0, 1, 2} ∅, .heads 1 3 {0, 1, 2, 3} ∅]
    | _ => []

def scarceData : Data 4 where
  head j n := n != 13 || j == 0
  part _ _ _ := false

/-- With receipts of a quorum and true honest receipts, the post whose head one honest member holds does not count. -/
theorem dropped : Truthful (quorum 4) 2 scarce 2 honest scarceData ∧
    ((run (quorum 4) 2 scarce 2).closed.map fun c => c.data.counted (quorum 4)) = [{0, 1, 2}] := by
  decide +kernel

/-- Control: with one receipt less, that post counts, and only f honest members hold its head. -/
theorem oneLess : Truthful (quorum 4 - 1) 2 scarce 2 honest scarceData ∧
    ∃ c ∈ (run (quorum 4 - 1) 2 scarce 2).closed, 3 ∈ c.data.counted (quorum 4 - 1) ∧
      ¬Stands c.data honest scarceData 3 := by
  decide +kernel

/-- A bound round in which the cheater owes member 2 its part, and gives its bundle to members 0 and 1. -/
def owes : Blocks 4 where
  entries
    | 1 => [.post 1 0 ⟨10, .bound⟩, .post 1 1 ⟨11, .bound⟩, .post 1 2 ⟨12, .bound⟩, .post 1 3 ⟨13, .bound⟩]
    | 2 => [.heads 1 0 univ univ, .heads 1 1 univ univ, .heads 1 2 univ {0, 1, 2}, .heads 1 3 univ univ]
    | 3 => [.shows 1 3 23]
    | 4 => [.bundles 1 0 {3}, .bundles 1 1 {3}, .bundles 1 3 {3}]
    | _ => []

def owesData : Data 4 where
  head _ _ := true
  part j n i := if n = 13 ∧ i = 2 then j != 2 else i == j

/-- All premises hold in a run in which a cheater's post counts, and the part that one honest member lacks lies with
the two others. -/
theorem shownPart : Truthful (quorum 4) 2 owes 4 honest owesData ∧ Timely (quorum 4) 2 owes 4 honest always ∧
    ((run (quorum 4) 2 owes 4).closed.map fun c => (c.data.counted (quorum 4), c.data.owed 3)) = [(univ, {2})] ∧
    owesData.part 2 13 2 = false := by
  decide +kernel

/-- Control: if nobody holds that part, the receipts for the bundle are not true. -/
theorem emptyBundle : ¬Truthful (quorum 4) 2 owes 4 honest ⟨fun _ _ => true, fun j n i => i == j && (n, i) != (13, 2)⟩ := by
  decide +kernel

/-- The receipt of member 2 is left out, and the cheater gave it neither head nor part. -/
def censored : Blocks 4 where
  entries
    | 1 => [.post 1 0 ⟨10, .bound⟩, .post 1 1 ⟨11, .bound⟩, .post 1 2 ⟨12, .bound⟩, .post 1 3 ⟨13, .bound⟩]
    | 2 => [.heads 1 0 univ univ, .heads 1 1 univ univ, .heads 1 3 univ univ]
    | _ => []

/-- Control: if an honest receipt misses its stage, a cheater's post counts, while nobody holds or owes that member's
part. -/
theorem leftOut : Truthful (quorum 4) 2 censored 3 honest ⟨fun j _ => j != 2, fun j _ i => i == j && j != 2⟩ ∧
    ¬Timely (quorum 4) 2 censored 3 honest always ∧
    ((run (quorum 4) 2 censored 3).closed.map fun c => (c.data.counted (quorum 4), c.data.owed 3)) = [(univ, ∅)] := by
  decide +kernel

def posts (r : ℕ) (k : Kind) : List (Entry 4) :=
  [.post r 0 ⟨0, k⟩, .post r 1 ⟨1, k⟩, .post r 2 ⟨2, k⟩, .post r 3 ⟨3, k⟩]
def heads (r : ℕ) : List (Entry 4) := [.heads r 0 univ ∅, .heads r 1 univ ∅, .heads r 2 univ ∅, .heads r 3 univ ∅]

/-- Round 1 closes at height 2, and members wait in round 2 for the root, which comes at height 6. Then nine rounds
run, of which rounds 4 and 6 are bound, with each entry at the last height of its stage. -/
def batch : Blocks 4 where
  roots h := if h = 6 then 1 else 0
  entries h :=
    let four (r x : ℕ) : List (Entry 4) :=
      if x = 2 then posts r .bound
      else if x = 4 then [.heads r 0 univ univ, .heads r 1 univ univ, .heads r 2 univ univ, .heads r 3 univ ∅]
      else if x = 6 then [.shows r 0 20, .shows r 1 21, .shows r 2 22]
      else if x = 8 then [.bundles r 0 honest, .bundles r 1 honest, .bundles r 2 honest] else []
    let two (r x : ℕ) : List (Entry 4) := if x = 2 then posts r .plain else if x = 4 then heads r else []
    if h = 1 then posts 1 .plain else if h = 2 then heads 1
    else if h ≤ 6 then [] else if h ≤ 10 then two 3 (h - 6) else if h ≤ 18 then four 4 (h - 10)
    else if h ≤ 22 then two 5 (h - 18) else if h ≤ 30 then four 6 (h - 22)
    else if h ≤ 50 then two (7 + (h - 31) / 4) ((h - 31) % 4 + 1) else []

set_option maxRecDepth 100000 in
/-- The premises on windows hold for a batch after a root, also past its end, and the bound of 22 windows is met with
equality: the ninth round closes at height 6 + 22 · 2. -/
theorem afterRoot : Timely (quorum 4) 2 batch 56 honest (fun r => r != 2 && r < 12) ∧
    (run (quorum 4) 2 batch 6).round = 3 ∧ (∀ h < 56, 6 ≤ h → batch.roots (h + 1) = 0) ∧
    (run (quorum 4) 2 batch 56).boundIn 3 9 = 2 ∧
    (run (quorum 4) 2 batch 49).round = 11 ∧ (run (quorum 4) 2 batch 50).round = 12 := by
  decide +kernel

def good : Finset (Fin 25) := univ.filter fun j => j.val < 17
def goodList : List (Fin 25) := (List.finRange 25).filter fun j => j.val < 17

/-- 25 members, of which 8 are silent, and a window of 40 heights. Round 1 waits for its deadline, and round 2 is
bound. -/
def large : Blocks 25 where
  entries
    | 40 => goodList.map fun j => .post 1 j ⟨j.val, .plain⟩
    | 41 => goodList.map fun j => .heads 1 j good ∅
    | 42 => goodList.map fun j => .post 2 j ⟨j.val, .bound⟩
    | 43 => goodList.map fun j => .heads 2 j good good
    | _ => []

set_option maxRecDepth 100000 in
/-- The premises on time hold with 25 members. -/
theorem metLarge : #goodᶜ ≤ faults 25 ∧ Timely (quorum 25) 40 large 43 good always ∧
    (run (quorum 25) 40 large 43).closed.length = 2 ∧ (run (quorum 25) 40 large 43).boundIn 1 2 = 1 := by
  decide +kernel

end Consensus.Receipts.Witness
