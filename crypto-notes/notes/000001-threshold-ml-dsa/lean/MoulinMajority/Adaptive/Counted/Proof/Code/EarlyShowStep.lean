-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.EarlyShowStep`.
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyParts
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyShowLay
import MoulinMajority.Adaptive.Counted.Proof.Code.ProgDeep
import MoulinMajority.Adaptive.Static.Proof.FlowStShows
open Cost Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Early
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s N : ℕ}

structure Stage (G : Setup) where
  (p : Program Affine (Outputs Affine)) (cur : Bool → ℕ) (seen : List OpenedRelation) (n : ℕ) (b : PartyState G → Message G)
abbrev Ended := Outputs Affine × List OpenedRelation × ℕ
def Stage.flow (x : Ctx G) (s : Stage G) : PreCommit G Ended := x.t.plan.openings x.t x.i s.p s.cur s.seen s.n s.b
def claimsOf (l : List (Relation Affine)) (p : Bool → ℕ) := List.zipWith (fun c r => (c.pairs, c.v - r)) l (assign l p).1
def Stage.message (x : Ctx G) (s : Stage G) (l : List (Relation Affine)) (o : PartyState G) : Message G :=
  let f := fun j => (claimsOf l s.cur)[j]?.elim 0 (onPoints (x.t.plan.eval x.t x.i o))
  { s.b o with sum := o.padded x.t x.i s.n (claimsOf l s.cur).length f }
def Stage.round (x : Ctx G) (s : Stage G) : PreCommit G (Ended ⊕ Stage G) := match s.p with
  | .done y => .done (.inl (y, s.seen, s.n))
  | .fail => .fail
  | .step l k => .send { body := s.message x l } fun r _ =>
    let y := (List.range (claimsOf l s.cur).length).map fun j => (r.sum j).1
    .done (.inr ⟨k (results l s.cur y), (assign l s.cur).2, s.seen ++ (claimsOf l s.cur).zip y, s.n + 1, fun _ => {}⟩)
theorem flow_round (x : Ctx G) (s : Stage G) : s.flow x = (s.round x).bind (Sum.elim .done (Stage.flow x)) := by
  obtain ⟨_ | _ | _, _, _, _, _⟩ := s <;> rfl
abbrev shownAs : _root_.Cost.Rep ((List (Fp × Fp) × Fp) × Fp) := _root_.Cost.both (_root_.Cost.both (many (_root_.Cost.both fp fp) 127) fp) fp
structure Stands (x : Ctx G) (Q : Program Fp (Outputs Fp)) (d : ℕ) (s : Stage G) (R : ℕ → ℕ → Fp × Fp) (j : ℕ) : Prop where
  n : s.n = j + 4
  few : 0 < d ∧ j + d ≤ 14
  maps : s.p.Maps x.at (fun o o' => Outputs.map x.at o = o') (reach R j 0 Q)
  deep : Deep (d - 1) s.p
  within : ∃ top last sl cl pr, (∀ b, top b ≤ 2 ^ 22) ∧ s.p.Within top last s.cur sl cl pr ∧ s.seen.length + cl ≤ 2 ^ 22 ∧
    products s.seen + pr ≤ x.t.plan.products
abbrev seven (a b c d e f g : Val) : Val := pair (pair (pair (pair (pair (pair a b) c) d) e) f) g
def stage (x : Ctx G) (Q : Program Fp (Outputs Fp)) (wa : Val) (d : ℕ) : _root_.Cost.Rep (Stage G) := fun s w =>
  ∃ wx R wR j wc ws wb, w = seven wx wa wR (num j) wc ws wb ∧ ctx x wx ∧ replies R wR ∧
    _root_.Cost.both (upto (2 ^ 22)) (upto (2 ^ 22)) (s.cur false, s.cur true) wc ∧ many shownAs (2 ^ 22) (s.seen.map (evalShown x.at)) ws ∧
    body (s.b x.o) wb ∧ Stands x Q d s R j

variable {x : Ctx G} {l : List (Relation Affine)} {p : Bool → ℕ}
theorem claimsOf_length : (claimsOf l p).length = l.length := by simp [claimsOf, st_assign_length]
theorem laidOf_length {f} : (laidOf f l p).length = l.length := by simp [laidOf, st_assign_length]
theorem laid_shown (i : ℕ) : ((laidOf x.at l p).map fun y => (y.2.1.map fun e => e.1 * e.2).sum + y.2.2).getD i 0 =
    (claimsOf l p)[i]?.elim 0 (onPoints x.at) := by
  simp only [laidOf, claimsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipWith]
  cases l[i]? <;> cases (assign l p).1[i]? <;> simp [onPoints, Function.comp_def]
theorem laid_seen (y : List Fp) : ((laidOf x.at l p).zip y).map (fun z => (z.1.2, z.2)) = ((claimsOf l p).zip y).map (evalShown x.at) := by
  refine List.ext_getElem? fun i => ?_
  simp only [laidOf, claimsOf, List.zip, List.getElem?_map, List.getElem?_zipWith]
  cases l[i]? <;> cases (assign l p).1[i]? <;> cases y[i]? <;> simp [evalShown]
theorem laid_results (y : List Fp) : ((laidOf x.at l p).zip y).map (fun z => (z.2, z.1.1 + z.2)) =
    (results l p y).map fun z => (z.1, x.at z.2) := by
  refine List.ext_getElem? fun i => ?_
  have : l[i]? = none ↔ (assign l p).1[i]? = none := by simp [st_assign_length]
  simp only [laidOf, results, List.zip, List.getElem?_map, List.getElem?_zipWith]
  revert this
  cases l[i]? <;> cases (assign l p).1[i]? <;> cases y[i]? <;> simp [Ctx.at, Plan.eval]
  exact (mul_one _).symm
theorem products_zip (y : List Fp) (e : y.length = l.length) : products ((claimsOf l p).zip y) = (l.map (·.pairs.length)).sum := by
  unfold products; congr 1
  refine List.ext_getElem (by simp [claimsOf_length, e]) fun i h h' => by simp [claimsOf]
theorem Stands.next {Q d s R j k} {y : List Fp} (h : Stands x Q (d + 1) s R j) (e : s.p = .step l k) (e' : y.length = l.length) :
    Stands x Q d ⟨k (results l s.cur y), (assign l s.cur).2, s.seen ++ (claimsOf l s.cur).zip y, s.n + 1, fun _ => {}⟩
      (Function.update R j fun i => ((results l s.cur y).map fun z => (z.1, x.at z.2)).getD i 0) (j + 1) := by
  obtain ⟨h1, h2, h3, h4, top, last, sl, cl, pr, h5, h6, h7, h8⟩ := h
  rw [e] at h3 h4 h6
  obtain _ | d := d
  · exact h4.elim
  refine ⟨by simp [h1], by omega, ?_, h4 _, top, last, _, _, _, h5, h6.2.2.2.2.2.2 y e', ?_, ?_⟩
  · rw [reach_succ, reach_congr (R' := R) j 0 Q fun i _ g => Function.update_of_ne (by omega) ..]
    generalize reach R j 0 Q = q at h3
    obtain _ | _ | ⟨l', k'⟩ := q
    · exact h3.elim
    · exact h3.elim
    have := h3.2 (results l s.cur y)
    rw [reach, reach_zero, Nat.zero_add, Function.update_self]
    convert this using 2
    have hl : ((results l s.cur y).map fun z => (z.1, x.at z.2)).length = l'.length := by
      simp [results, st_assign_length, e', h3.1]
    refine List.ext_getElem (by simp [hl]) fun i g g' => ?_
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ g']
  · have := h6.2.1; simp [claimsOf_length, e']; omega
  · have := h6.2.2.2.1
    have h9 : products (s.seen ++ (claimsOf l s.cur).zip y) = products s.seen + (l.map (·.pairs.length)).sum := by
      rw [← products_zip (p := s.cur) y e']; simp [products]
    show products (s.seen ++ _) + _ ≤ _; omega
end MoulinMajority.Adaptive.Code.Early
