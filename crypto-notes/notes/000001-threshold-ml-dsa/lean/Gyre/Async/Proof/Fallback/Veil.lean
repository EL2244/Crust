import Gyre.Async.Proof.Fallback.Twin
import Gyre.Async.Statement.Game.Fallback
open Gyre.Async.Both.Move Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Both Classical
variable {L : Type} [Field L] [Algebra Fq L] {p : Setup L} {μ : Move₂ Fq (V L) ℕ}

def Setup.Names (p : Setup L) (μ : Move₂ Fq (V L) ℕ) : Prop := ∀ s j, μ.hon s j = decide (p.pair s j j)

theorem pair_both (s : Sid ℕ (V L)) (j k : ℕ) : p.pair s j k ↔ p.pair s j j ∧ p.pair s k k := by
  simp [Setup.pair]
theorem both_iff (h : p.Names μ) (s : Sid ℕ (V L)) (j k : ℕ) : (μ.hon s j && μ.hon s k) = true ↔ p.pair s j k := by
  rw [h, h, pair_both s j k]; simp
theorem entry_apart (h : p.Names μ) {s st j k} (hn : ¬ p.pair s j k) (y : List (V L) × ℕ) : μ.entry s st j k y = y := by
  have : (μ.hon s j && μ.hon s k) = false := by simpa using mt (both_iff h s j k).1 hn
  simp [Move₂.entry, Move₂.vec, this]
theorem entry_empty (s st j k) : μ.entry s st j k ([], 0) = ([], 0) := by
  simp [Move₂.entry, Move₂.vec]
theorem vec_zeros (s st j k) (xs : List (V L)) : ((μ.vec s st j k xs).map fun _ => (0 : V L)) = xs.map fun _ => 0 := by
  unfold Move₂.vec; split_ifs
  · exact List.ext_getElem (by simp) fun _ _ _ => by simp
  · rfl

theorem veiled_hashes (h : p.Names μ) (s st j hs) : p.veiled s j (μ.hashes s st j hs) = p.veiled s j hs := by
  refine List.ext_getElem (by simp [Setup.veiled, Move₂.hashes]) fun k _ _ => ?_
  simp only [Setup.veiled, Move₂.hashes, List.getElem_mapIdx]
  split_ifs with hk
  · rfl
  · exact entry_apart h hk _
theorem hashes_veiled (h : p.Names μ) (s st j hs) : μ.hashes s st j (p.veiled s j hs) = p.veiled s j hs := by
  refine List.ext_getElem (by simp [Setup.veiled, Move₂.hashes]) fun k _ _ => ?_
  simp only [Setup.veiled, Move₂.hashes, List.getElem_mapIdx]
  split_ifs with hk
  · exact entry_empty ..
  · exact entry_apart h hk _
theorem veil_proof (h : p.Names μ) (s st j pf) : p.veil s j (μ.proof s st j pf) = p.veil s j pf := by
  simp only [Setup.veil, Move₂.proof, veiled_hashes h]
theorem proof_veil (h : p.Names μ) (s st j pf) : μ.proof s st j (p.veil s j pf) = p.veil s j pf := by
  simp only [Setup.veil, Move₂.proof, hashes_veiled h]
theorem veilPay_pay (h : p.Names μ) {s j k} {hide : Prop} (hh : p.pair s j k → hide) (y : Pay ℕ (V L)) :
    p.veilPay s j hide (μ.pay s j k y) = p.veilPay s j hide y := by
  cases y <;> simp only [Move₂.pay, Setup.veilPay, veil_proof h]
  split_ifs with h1
  · simp only [Move₂.entry, vec_zeros]
  · rw [entry_apart h (mt hh h1)]

theorem joinedAt_position (x : Proc ℕ (V L)) (s) : ((μ.proc x).joinedAt s).map (·.1) = (x.joinedAt s).map (·.1) := by
  simp only [Proc.joinedAt, Move₂.proc, List.findSome?_map]
  induction x.mem with
  | nil => rfl
  | cons y l ih =>
    cases y <;> simp only [List.findSome?_cons, Function.comp, Move₂.fact] <;> first | exact ih | (split_ifs <;> first | rfl | exact ih)
theorem positionOf_proc (x : Proc ℕ (V L)) : positionOf (μ.proc x) = positionOf x := by
  funext s; simp only [positionOf, joinedAt_position]

def bare : Fact ℕ (V L) → Fact ℕ (V L) | .joined s j _ => .joined s j [] | .pts s i H _ => .pts s i H [] | y => y
theorem seen_fact (h : p.Names μ) (x : Proc ℕ (V L)) (y : Fact ℕ (V L)) :
    bare (p.veilFact (μ.proc x) (μ.fact (position x) y)) = bare (p.veilFact x y) := by
  have e : position x = positionOf x := rfl
  cases y <;> simp only [Move₂.fact, Setup.veilFact, bare, positionOf_proc, e, veil_proof h]
  · rw [veilPay_pay h fun hp => ((pair_both ..).1 hp).2]
  · rw [veilPay_pay h fun hp => ((pair_both ..).1 hp).2]
  · rw [veilPay_pay h fun hp => ((pair_both ..).1 hp).1]
  · rename_i s st j k ds pf xs
    split_ifs with h1
    · rw [vec_zeros]
    · exact congrArg (fun z : List (V L) × ℕ => Fact.took s st j k ds (p.veil s j pf) z.1)
        (entry_apart (st := st) (k := k) h (fun hp => h1 ((pair_both ..).1 hp).1) (xs, 0))
def Addressed (σ : State ℕ (V L)) : Prop := ∀ y ∈ σ.net, ∀ fr, y.x.2 = .frame fr → fr.sid.party fr.dst = some y.x.1

theorem unveil_state (h : p.Names μ) (σ : State ℕ (V L)) (s st run j pf) :
    p.unveil (μ.state σ) s st run j pf = μ.proof s st j (p.unveil σ s st run j pf) := by
  unfold Setup.unveil
  rw [← Option.getD_map (μ.proof s st j), proof_veil h]
  congr 1
  simp only [Move₂.state, List.findSome?_map, List.map_findSome?]
  refine congrArg (List.findSome? · σ.procs) (funext fun x => ?_)
  simp only [Function.comp, Move₂.proc, List.findSome?_map, List.map_findSome?]
  refine congrArg (List.findSome? · x.mem) (funext fun y => ?_)
  cases y <;> simp only [Function.comp, Move₂.fact, Option.map_none]
  rename_i s' st' run' j' pf'
  by_cases e : (s', st', run', j') = (s, st, run, j)
  · cases e; simp only [veil_proof h, true_and]; split_ifs <;> rfl
  · simp [e]
theorem named_proc (h : p.Names μ) (x : Proc ℕ (V L)) (pid : ℕ) (s l) (y : Pay ℕ (V L)) :
    ((μ.proc x).mem.findSome? fun
      | .made s' l' y' => if s' = s ∧ l' = l ∧ p.veilPay s (positionOf (μ.proc x) s) (p.pair s l l) y' = y then
          some (Act.loc pid (.send s l y')) else none
      | _ => none) = (x.mem.findSome? fun
      | .made s' l' y' => if s' = s ∧ l' = l ∧ p.veilPay s (positionOf x s) (p.pair s l l) y' = y then some y' else none
      | _ => none).map fun y' => Act.loc pid (μ.act x (.send s l y')) := by
  simp only [Move₂.proc, List.findSome?_map, List.map_findSome?]
  refine congrArg (List.findSome? · x.mem) (funext fun z => ?_)
  cases z <;> simp only [Function.comp, Move₂.fact, Option.map_none]
  rename_i s' l' y'
  have e : positionOf ({ x with mem := x.mem.map (μ.fact (position x)) } : Proc ℕ (V L)) = positionOf x := positionOf_proc x
  by_cases h1 : s' = s ∧ l' = l
  · obtain ⟨rfl, rfl⟩ := h1
    have e2 : position x = positionOf x := rfl
    simp only [e, true_and]
    rw [e2, veilPay_pay h fun hp => ((pair_both ..).1 hp).2]
    split_ifs <;> rfl
  · have h3 : ¬ (s' = s ∧ l' = l ∧ p.veilPay s (positionOf x s) (p.pair s l l) y' = y) := fun z => h1 ⟨z.1, z.2.1⟩
    rw [if_neg h3]
    exact if_neg fun z => h1 ⟨z.1, z.2.1⟩
end Gyre.Async.Base
