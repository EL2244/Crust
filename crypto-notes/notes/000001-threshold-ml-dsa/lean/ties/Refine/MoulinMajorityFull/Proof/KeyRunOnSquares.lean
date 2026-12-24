import Refine.MoulinMajorityFull.Proof.KeyRunOnBase
import Refine.MoulinMajorityFull.Proof.WireRounds
open Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Classical Finset
variable {G : Setup}

def sent3 (t : MoulinMajority.Task G) (i : Party G) : Outgoing G (PartyState G) :=
  { echo := t.parties
    body := fun o => { sum := o.padded t i 3 t.plan.signs (fun n => t.plan.eval t i o (cell false n) ^ 2)
                       toCoordinator := t.plan.roundingMessage t i o } }

def rest3 (t : MoulinMajority.Task G) (i : Party G) (r : Broadcast G) : PreCommit G (Outputs Affine × List OpenedRelation × ℕ × Broadcast G) := do
  let P := t.plan
  require ((∀ n < P.signs, (r.sum n).1 ≠ 0 ∧ IsSquare (r.sum n).1) ∧ #r.audited = t.attempts ∧ r.audited ⊆ range (2 * t.attempts))
  let (out, seen, n) ← P.openings t i (P.program (fun n => (sqrtLow (r.sum n).1)⁻¹ • cell false n) (candidateOf t r))
    (if · then P.firstKeptMask else P.signs) ((List.range P.signs).map fun n => (([(cell false n, cell false n)], 0), (r.sum n).1)) 4
    fun o => if t.attempts = 0 then {} else P.audit t i o r
  pure (out, seen, n, r)

theorem makeShows_send (t : MoulinMajority.Task G) (i : Party G) : makeShows t i = .send (sent3 t i) fun r _ => rest3 t i r := rfl

def plainTw (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) : Tw :=
  ⟨tab' (t.plan.count t false).1 fun j => (t.plan.points t i o false j).1, tab' (t.plan.count t false).2 fun j => (t.plan.points t i o false j).2⟩
def keptTw (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) : Tw :=
  ⟨tab' (t.plan.count t true).1 fun j => (t.plan.points t i o true j).1, tab' (t.plan.count t true).2 fun j => (t.plan.points t i o true j).2⟩
def ptsG (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) (b : Bool) (n : ℕ) : Fp := rd' (if b then (keptTw t i o).p else (plainTw t i o).p) n
theorem ptsG_plain (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) : ptsG t i o false = rd' (plainTw t i o).p := rfl
theorem ptsG_kept (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) : ptsG t i o true = rd' (keptTw t i o).p := rfl
def squaresSeen (t : MoulinMajority.Task G) (r : Broadcast G) : List OpenedRelation :=
  (List.range t.plan.signs).map fun n => (([(cell false n, cell false n)], 0), (r.sum n).1)
def eshows (t : MoulinMajority.Task G) (i : Party G) (r : Broadcast G) : PreCommit G (Outputs Affine × List OpenedRelation × ℕ) :=
  t.plan.openings t i (t.plan.program (fun n => (sqrtLow (r.sum n).1)⁻¹ • cell false n) (candidateOf t r)) (if · then t.plan.firstKeptMask else t.plan.signs)
    (squaresSeen t r) 4 fun o => if t.attempts = 0 then {} else t.plan.audit t i o r
def q0 (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) (r : Broadcast G) : Program Fp (Outputs Fp) :=
  programF t (rd' (keptTw t i o).p) (fun n => (sqrtLow (r.sum n).1)⁻¹ * rd' (plainTw t i o).p n) (candidateOf t r)

def startModel (pts0 : dealt.Points) (pt : Bool → ℕ → Fp) : Prog :=
  if (pts0.plain : alloc.vec.Vec field.Fp).val = [] then Prog.start true pt 30984 (sizesDealt dealt.Sizes.KEY)
  else Prog.start false (Prog.ptsOf ((pts0.plain : alloc.vec.Vec field.Fp).val.take (sizesDealt dealt.Sizes.KEY false) ++
    (pts0.kept : alloc.vec.Vec field.Fp).val.take 10147) (sizesDealt dealt.Sizes.KEY)) 30984 (sizesDealt dealt.Sizes.KEY)
def threeModel (pts0 : dealt.Points) (pt : Bool → ℕ → Fp) (r : Broadcast G) : Prog :=
  (((startModel pts0 pt).take true 33).2.land (landedSums 30984 r)).testSquares

theorem key_signs : dealt.Sizes.KEY.signs.val = 30984 := by simp [dealt.Sizes.KEY]
theorem key_kept : dealt.Sizes.KEY.kept.val = 10147 := by simp [dealt.Sizes.KEY]
theorem key_dealt (b : Bool) : sizesDealt dealt.Sizes.KEY b = if b then 10147 else 37135 := by
  cases b <;> simp [sizesDealt, dealt.Sizes.KEY]

theorem start_is {pts0 pts : dealt.Points} {c : program.Program} (hc : SizesMade dealt.Sizes.KEY pts0 c pts)
    (pt : Bool → ℕ → Fp) : Prog.Is c (startModel pts0 pt) := by
  unfold startModel
  split
  · next e => rw [← key_signs]; exact (hc.1 e).1 pt
  · next e => rw [← key_signs, ← key_kept]; exact (hc.2 e).1
theorem startModel_taken (pts0 : dealt.Points) (pt : Bool → ℕ → Fp) (b : Bool) : (startModel pts0 pt).taken b =
    if b then 0 else 30984 := by
  unfold startModel; split <;> cases b <;> simp [Prog.start]
theorem startModel_dealt (pts0 : dealt.Points) (pt : Bool → ℕ → Fp) : (startModel pts0 pt).dealt = sizesDealt dealt.Sizes.KEY := by
  unfold startModel; split <;> simp [Prog.start]

theorem padded_congr (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) (f n : ℕ) {x y : ℕ → Fp} (h : ∀ j < n, x j = y j) :
    o.padded t i f n x = o.padded t i f n y := by
  funext j
  by_cases hj : j < n
  · simp [PartyState.padded, cut, hj, h j hj, ofP]
  · simp [PartyState.padded, cut, hj]

theorem rd_tab {α : Type} [Zero α] (n : ℕ) (g : ℕ → α) (j : ℕ) : rd' (tab' n g) j = if j < n then g j else 0 := by
  simp [rd', tab', Array.getD_eq_getD_getElem?]
  split_ifs <;> simp_all

theorem take_boarding (pts0 : dealt.Points) (pt : Bool → ℕ → Fp) (ys : Ys) :
    ((startModel pts0 pt).take true 33).2.boarding ys =
      (List.range 30984).map fun k => (startModel pts0 pt).val ys k * (startModel pts0 pt).val ys k := by
  unfold startModel; split <;> simp [Prog.take, Prog.boarding, Prog.start, Prog.added]

theorem take_waiting (pts0 : dealt.Points) (pt : Bool → ℕ → Fp) : ((startModel pts0 pt).take true 33).2.waiting = 30984 := by
  unfold startModel; split <;> simp [Prog.take, Prog.waiting, Prog.start, Prog.count]

theorem start_val {ρ : ℕ} {t : MoulinMajority.Task G} (htask : t = .keygen ρ) {i : Party G} {o : PartyState G} {pts0 : dealt.Points}
    (hpts : DealtAt t i o pts0) (ys : Ys) {j : ℕ} (hj : j < 37135) :
    (startModel pts0 (ptsG t i o)).val ys j = (t.plan.points t i o false j).1 := by
  subst htask
  have hcount : 37135 ≤ ((Task.keygen (G := G) ρ).plan.count (Task.keygen (G := G) ρ) false).1 := by
    simp [Plan.count, Task.plan]; omega
  unfold startModel
  split
  · simp [Prog.start, Prog.dealtVal, key_dealt, hj, ptsG, plainTw, rd_tab, show j < _ from lt_of_lt_of_le hj hcount]
  · next e =>
    obtain ⟨-, -, hp⟩ := hpts
    split_ifs at hp with hd
    · obtain ⟨⟨hl, hv⟩, -⟩ := hp
      simp only [Task.plan] at hv
      have hjl : j < (pts0.plain : alloc.vec.Vec field.Fp).val.length := by rw [hl]; exact lt_of_lt_of_le hj hcount
      simp only [Prog.start, Prog.dealtVal, key_dealt, Bool.false_eq_true, ↓reduceIte, hj, Prog.ptsOf, Nat.zero_add]
      rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take]
      exact (hv j hjl).2
    · exact absurd hp e

end Refine.MoulinMajorityFull.Key
