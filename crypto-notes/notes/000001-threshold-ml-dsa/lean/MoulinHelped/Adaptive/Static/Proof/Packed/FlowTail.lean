-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.FlowTail`.
import MoulinHelped.Adaptive.Static.Proof.FlowStBasic
import MoulinHelped.Adaptive.Static.Proof.Packed.SizeForms
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Frame
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
variable {G : Setup} (t : Task G) (i : Party G)

def locking (κ : PrepResult G) : PreCommit G (PrepResult G) :=
  .send { echo := echo t i, step := .commit } fun _ _ => require (i ∈ t.holders) >>= fun _ => .done κ
variable (K : PreCommit G (PrepResult G)) (y : Course)
def from17 : PreCommit G (PrepResult G) := .send (listSent i t.parties (echo t i) (gate t y i)) fun _ l =>
  (fit G.point t.parties (deg t) fun j => cut (24, 0) (l j)).elim .fail fun p =>
    (fit G.point t.holders t.f fun j => skip (24, 0) (l j)).elim .fail fun w =>
      require (∑ s ∈ range t.slots, y.σ ^ (s + 1) * (quad (curve (deg t) p (slotAt s)) 0 * quad (curve (deg t) p (slotAt s)) 8) +
        quad (w 0) 0 * quad (w 0) 8 = quad (w 0) 16) >>= fun _ => K
def from16 : PreCommit G (PrepResult G) := .send (listSent i t.dealers.toFinset ∅ fun o => narrow (ch t (vals t i o) true 24, 0)) fun _ l =>
  (fit G.point t.dealers.toFinset t.f l).elim .fail fun c =>
    require (∀ e ∈ Icc 1 (plan t).k2, (wide (c 0)).1 ≠ (e : Check.Kp)) >>= fun _ => from17 t i K { y with r₂ := (wide (c 0)).1 }
def from15 : PreCommit G (PrepResult G) := .send (sumSent t i 15 (16 * (plan t).fourth.len - 16) fun o => field4 t y (vals t i o) i) fun r _ =>
  from16 t i K { y with τ₄ := fun e => quad r.sum (8 * e) }
def from14 : PreCommit G (PrepResult G) := .send (listSent i t.dealers.toFinset ∅ fun o => narrow (ch t (vals t i o) true 16, 0)) fun _ l =>
  (fit G.point t.dealers.toFinset t.f l).elim .fail fun c => from15 t i K { y with r₁ := (wide (c 0)).1 }
def from13 : PreCommit G (PrepResult G) := .send (sumSent t i 13 (16 * (plan t).second.len - 16) fun o => field2 t y (vals t i o) i) fun r _ =>
  from14 t i K { y with τ₂ := fun e => quad r.sum (8 * e) }
def from12 : PreCommit G (PrepResult G) := .send (listSent i t.dealers.toFinset ∅ fun o => cat (8, 0) (narrow (ch t (vals t i o) true 0, 0))
    (narrow (ch t (vals t i o) true 8, (wide (skip (0, 2816 * t.candidates + t.macCount.2 + 16) (points t i o true))).2))) fun _ l =>
  (fit G.point t.dealers.toFinset t.f l).elim .fail fun c =>
    require (quad (c 0) 8 ≠ 0) >>= fun _ => from13 t i K { y with r₀ := wide (c 0), σ := quad (c 0) 8 }
theorem fly_bind {α β : Type} {s : Outgoing G (PartyState G)} {k : Broadcast G → (Party G → Vals) → PreCommit G α} (f : α → PreCommit G β) :
    (PartySteps.send s k >>= f) = .send s fun r l => k r l >>= f := rfl
theorem elim_bind {α β δ : Type} (x : Option δ) (g : δ → PreCommit G α) (f : α → PreCommit G β) :
    (x.elim .fail g >>= f) = x.elim .fail fun a => g a >>= f := by cases x <;> rfl
theorem ite_bind {α β : Type} (c : Prop) [Decidable c] (p : PreCommit G α) (f : α → PreCommit G β) :
    ((if c then p else .fail) >>= f) = if c then p >>= f else .fail := by split <;> rfl
theorem check_eq : (check t i y.l y.l' >>= fun _ => K) = from12 t i K y := by
  simp only [check, openCoin, listing, foldRound, PartySteps.st_map_eq, PartySteps.st_bind_assoc, st_flight_bind, st_pure_bind, st_fitted_bind,
    fly_bind, elim_bind]
  rfl

def keptOf (r : Broadcast G) (ends : ℕ → Option Coins) (u : Vals) : PrepResult G :=
  let coin (τ : ℕ) := if τ < t.attempts then (ends (τ % t.slots)).bind (· (τ / t.slots)) else none
  ⟨fun τ => (coin τ).map fun _ => 0, fun i o x n => match x with
    | .keyMask => (eval t i o (below 2816 (keptValue t) n), 0)
    | .nonce τ => if (coin τ).isSome ∧ n < 2816 then (eval t i o (nonceCoeffs t r τ n), (points t i o true (2816 * candidateOf t r τ + n)).2) else 0
    | .cross τ => if (coin τ).isSome ∧ n < 256 then (eval t i o (keptValue t (2816 + 256 * τ + n)) + (u (256 * τ + n)).1, 0) else 0
    | .noise τ => (eval t i o ((coin τ).getD 0 n), 0)
    | .macKeys => cut t.macCount (skip ((count t true).1 - 8 - t.macCount.1, 2816 * t.candidates) (points t i o true)) n | _ => 0⟩
def closing (r : Broadcast G) (x : (ℕ → Option Coins) × List SlotRelation × Vals) : PreCommit G (PrepResult G) :=
  check t i x.2.1 ((crossRelations t r).zipIdx.map fun y => (y.1, (x.2.2 y.2).1)) >>= fun _ => locking t i (keptOf t r x.1 x.2.2)
def from3 : PreCommit G (PrepResult G) := .send
  { echo := echo t i, body := fun o => { covered := covered t i {} 3 (showsAt t {} 3) o, toCoordinator := t.plan.roundingMessage t i o } } fun r _ =>
  require (#r.audited = t.audits ∧ r.audited ⊆ range t.candidates) >>= fun _ =>
    openings t i r (program t) 4 (checkedAt t (fun _ => r) 3) 0 >>= closing t i r
theorem engine_eq : engine t i =
    .send { body := fun o => { deal := fun b => entry t i o b, toCoordinator := toldCovers t i o } } fun _ _ => from3 t i := rfl
variable (γ : ℕ → Broadcast G)
theorem keptOf_eq : keptOf t (γ 3) (ends t γ) (γ 7).sum = ended t γ := by
  have zero (j : Party G) (o : PartyState G) : eval t j o 0 = 0 := rfl
  simp only [keptOf, ended, outs]
  congr 1
  funext j o x n
  cases x with
  | nonce τ =>
    show (if (coinOf t γ τ).isSome ∧ n < 2816 then _ else _) = _
    by_cases h : (coinOf t γ τ).isSome <;> by_cases h' : n < 2816 <;> simp only [h, h', and_self, and_false, false_and, if_true, if_false,
      Bool.false_eq_true, zero, nonceCoeffs, below] <;> rfl
  | cross τ =>
    show (if (coinOf t γ τ).isSome ∧ n < 256 then _ else _) = _
    dsimp only
    split
    · exact Prod.ext (congrArg (_ + ·) (mul_one _).symm) rfl
    · rfl
  | macKeys =>
    refine Prod.ext ?_ rfl
    show (if n < t.macCount.1 then _ else _) = eval t j o (if n < t.macCount.1 then _ else _)
    split <;> rfl
  | _ => rfl

def tail (m : ℕ) : PreCommit G (PrepResult G) := let K := locking t i (ended t γ); let y := course t γ
  if m = 0 then .send {} fun _ _ => engine t i else if m = 1 then engine t i else if m = 2 then from3 t i
  else if m < 11 then openings t i (γ 3) (prog t (m - 3)) (m + 1) ((List.range' 3 (m - 2)).flatMap (checkedAt t γ))
    (if 7 ≤ m then (γ 7).sum else 0) >>= closing t i (γ 3)
  else if m = 11 then from12 t i K y else if m = 12 then from13 t i K y else if m = 13 then from14 t i K y
  else if m = 14 then from15 t i K y else if m = 15 then from16 t i K y else if m = 16 then from17 t i K y
  else if m = 17 then K else if i ∈ t.holders then .done (ended t γ) else .fail
theorem tail_show {m : ℕ} (h : 3 ≤ m) (h' : m < 11) : tail t i γ m = (openings t i (γ 3) (prog t (m - 3)) (m + 1)
    ((List.range' 3 (m - 2)).flatMap (checkedAt t γ)) (if 7 ≤ m then (γ 7).sum else 0) >>= closing t i (γ 3)) :=
  (if_neg (by omega)).trans <| (if_neg (by omega)).trans <| (if_neg (by omega)).trans (if_pos h')
theorem tail_high {m : ℕ} (h : 18 ≤ m) : tail t i γ m = if i ∈ t.holders then .done (ended t γ) else .fail := by
  unfold tail
  iterate 11 refine (if_neg (by omega)).trans ?_
  rfl
def Steps (m : ℕ) : Prop := ∃ k, tail t i γ m = .send (sentAt t γ i (m + 1)) k ∧
  k (γ (m + 1)) (γ (m + 1)).list = if Test t γ (m + 1) then tail t i γ (m + 1) else .fail
end MoulinHelped.Adaptive.Packed.Frame
