import Sponge.Stmt
import Sponge.FiveDef
/-! Indifferentiability from five random oracles, and what it gives for games. -/
namespace Threshold.Sponge.Five
open Skel Classical
open E2E (Y unifT)

/-- As wins, with the functions O π as oracles. -/
noncomputable def winsBy {C R W F : Type} (O : (St → St) → XQ → Y) (T : List (St × St)) (step : (St → St) → W → C → Orc (R × W)) (w : W)
    (won : F → W → Orc Bool) (A : Prog (C ⊕ PQ) (R ⊕ St) F) : Rat :=
  (perms T).E fun π => (((A.via (fun w => fun
      | .inl c => (step π w c).map fun r => (.inl r.1, r.2)
      | .inr p => .ret (.inr (answer π p), w)) w).bind fun r => won r.1 r.2).run
    (fun (_ : Unit) q => .pure (O π q, ())) ()).Pr (·.1)
def calls : XQ → Nat := fun (d, M, j) => (padded d M).length / rate d M + (64 * j + 63) / rate d M
/-- The chunk fits, and takes L calls at most. -/
def Upto (L : Nat) (p : XQ) : Prop := Fit p ∧ calls p ≤ L
def Covered (l : List XQ) (n : Nat) : Prop :=
  ∃ C : List XQ, (∀ p ∈ l, ∃ j, p.2.2 ≤ j ∧ (p.1, p.2.1, j) ∈ C) ∧ (C.map calls).sum ≤ n

variable (next : Rule) (fit : XQ → Prop) (term : Nat → Nat → Rat)
/-- The simulator for any rule. -/
noncomputable def _root_.Threshold.Sponge.Sim.step5 (s : Sim) : PQ → Orc (St × Sim)
  | (true, x) => match s.pairs.find? (·.1 = x) with
    | some e => .ret (e.2, s)
    | none => .coin (unifT St) fun u => match next s x with
      | none => .ret (u, { s with pairs := (x, u) :: s.pairs })
      | some p => ((parse p).elim (.ret []) block).map fun b => (over b u, ⟨(x, over b u) :: s.pairs, (over b u, p) :: s.nodes⟩)
  | (false, y) => match s.pairs.find? (·.2 = y) with
    | some e => .ret (e.1, s)
    | none => .coin (unifT St) fun u => .ret (u, { s with pairs := (u, y) :: s.pairs })
noncomputable def joinedBy {C R F : Type} (xof : XQ → C) (get : R → Option Y) (T : List (St × St)) (A : Prog (C ⊕ PQ) (R ⊕ St) F) : Prog C R F :=
  (A.via (fun s => fun
    | .inl c => .ask c fun a => .ret (.inl a, s)
    | .inr p => (lift xof get (s.step5 next p)).map fun r => (.inr r.1, r.2)) (Sim.start T)).map (·.1)
noncomputable def world (π : St → St) : XQ ⊕ PQ → Y ⊕ St := Sum.map (sponge π) (answer π)
/-- Under π, on every path: the queries to the functions fit, and n calls serve for the calls of D and for its chunks and those of l. -/
def Paid (π : St → St) : Dis → List XQ → Nat → Prop
  | .ret _, l, n => Covered l n
  | .ask (.inl p) k, l, n => fit p ∧ Paid π (k (world π (.inl p))) (p :: l) n
  | .ask (.inr p) k, l, n => 1 ≤ n ∧ Paid π (k (world π (.inr p))) l (n - 1)
  | .coin d k, l, n => ∀ b, d.Supp b → Paid π (k b) l n
/-- The chance that D says true: against the sponge and the permutation, and against the oracles and the simulator. -/
noncomputable def real (T : List (St × St)) (D : Dis) : Rat :=
  (perms T).E fun π => (D.run (fun (_ : Unit) q => .pure (world π q, ())) ()).Pr (·.1)
noncomputable def both (s : Sim) : XQ ⊕ PQ → Orc ((Y ⊕ St) × Sim)
  | .inl p => .ask p fun y => .ret (.inl y, s)
  | .inr p => (s.step5 next p).map fun r => (.inr r.1, r.2)
noncomputable def ideal (T : List (St × St)) (D : Dis) : Rat :=
  ((D.via (both next) (Sim.start T)).run (lazy (MM.univ Y)) []).Pr (·.1.1)
/-- term t N: for t fixed pairs and N calls. The simulator asks at most four chunks for each call. -/
def Indifferentiable : Prop :=
  (∀ T D N, Start T → (∀ π, (perms T).Supp π → Paid fit π D [] N) → real T D ≤ ideal next T D + term T.length N) ∧
    ∀ (s : Sim) p, (s.step5 next p).Budget (fun _ => 1) 4

/-- Under O, on every path: the queries fit, n calls give all chunks and those of l, and the result has the property P. -/
def Spends {α : Type} (O : XQ → Y) (P : α → Prop) : Orc α → List XQ → Nat → Prop
  | .ret a, l, n => Covered l n ∧ P a
  | .ask p k, l, n => fit p ∧ Spends O P (k (O p)) (p :: l) n
  | .coin d k, l, n => ∀ b, d.Supp b → Spends O P (k b) l n
def TransfersBy : Prop :=
  ∀ {C R W F : Type} (T : List (St × St)) (step : W → C → Orc (R × W)) (w : W) (won : F → W → Orc Bool) (xof : XQ → C)
    (ans : Y → R) (get : R → Option Y) (I : (St → St) → W → Prop) (κ off : C → Nat) (ok : F → Prop) (m : Nat), Start T →
    (∀ w p, step w (xof p) = .ask p fun y => .ret (ans y, w)) → (∀ y, get (ans y) = some y) → (∀ π, I π w) →
    (∀ π w c, I π w → off c = 0 → Spends fit (sponge π) (fun r => I π r.2) (step w c) [] (κ c)) →
    (∀ π w f, I π w → ok f → Spends fit (sponge π) (fun _ => True) (won f w) [] m) →
    ∀ (A : Prog (C ⊕ PQ) (R ⊕ St) F) (q n : Nat), A.Budget isPerm q → A.Budget (onCmd κ) n → A.Budget (onCmd off) 0 → Ends ok A →
      winsBy sponge T (fun _ => step) w won A ≤ Processor.wins step w won (joinedBy next xof get T A) + term T.length (q + n + m) ∧
      ∀ (c : C → Nat) (k b : Nat), (∀ p, c (xof p) ≤ b) → A.Budget (onCmd c) k → (joinedBy next xof get T A).Budget c (k + 4 * b * q)
/-- As Sponge.Transfers, for the five functions and chunks that take L calls at most. -/
def Transfers (L : Nat) : Prop :=
  ∀ {C R W F : Type} (T : List (St × St)) (step : W → C → Orc (R × W)) (w : W) (won : F → W → Orc Bool) (xof : XQ → C)
    (ans : Y → R) (get : R → Option Y) (I : (St → St) → W → Prop) (κ off : C → Nat) (ok : F → Prop) (m : Nat), Start T →
    (∀ w p, step w (xof p) = .ask p fun y => .ret (ans y, w)) → (∀ y, get (ans y) = some y) → (∀ π, I π w) →
    (∀ π w c, I π w → off c = 0 → Spends (Upto L) (sponge π) (fun r => I π r.2) (step w c) [] (κ c)) →
    (∀ π w f, I π w → ok f → Spends (Upto L) (sponge π) (fun _ => True) (won f w) [] m) →
    ∀ (A : Prog (C ⊕ PQ) (R ⊕ St) F) (q n : Nat), A.Budget isPerm q → A.Budget (onCmd κ) n → A.Budget (onCmd off) 0 → Ends ok A →
      winsBy sponge T (fun _ => step) w won A ≤ Processor.wins step w won (joined L xof get T A) + Sponge.term (q + n + m) ∧
      ∀ (c : C → Nat) (k b : Nat), (∀ p, c (xof p) ≤ b) → A.Budget (onCmd c) k → (joined L xof get T A).Budget c (k + 4 * b * q)
/-- A call adds nodes of L blocks at most, and the simulator asks only for strings of fewer than 168 (L + 1) bytes and chunks below 3 L + 4:
it adds nothing to a cost c that is 0 on these. -/
def Brief (L : Nat) : Prop := (∀ s p, Ends (fun r => ∀ n ∈ r.2.nodes, n ∈ s.nodes ∨ n.2.length ≤ L) (step L s p)) ∧
  ∀ {C R F : Type} (xof : XQ → C) (get : R → Option Y) T (A : Prog (C ⊕ PQ) (R ⊕ St) F) (c : C → Nat) q k,
    (∀ x : XQ, x.2.1.length < 168 * (L + 1) ∧ x.2.2 < 3 * L + 4 → c (xof x) = 0) → A.Budget isPerm q → A.Budget (onCmd c) k →
    (joined L xof get T A).Budget c k
end Threshold.Sponge.Five
