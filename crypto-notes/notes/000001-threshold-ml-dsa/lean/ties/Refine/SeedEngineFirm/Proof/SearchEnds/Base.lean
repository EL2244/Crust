import Refine.SeedEngineFirm.Proof.SearchEnds.Curves
/-! # The setting, the invariant and the moves -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute.Ends
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {v : View R} {len A n : ℕ} {log : ℕ → ℕ → Bytes} {W : Walk R}

/-- The premises of the claim. -/
structure Setting (C : Dead R T) (I : field.Whole T) (v : View R) (len : ℕ) (log : ℕ → ℕ → Bytes) (A : ℕ) : Prop where
  words : Words64
  laws : Laws C v.P I
  rules : Rules v.toSeen len
  facts : Facts v.toSeen len
  tested : Tested C v
  test : TestFacts C v len
  ordered : Ordered v.P
  reads : ReadsEnd v.toSeen
  logged : Logged v.P log
  replied : Replied v.P v.x log
  among : A &&& preparers v.P = A ∧ v.P.terms.f.val < (members A).card
namespace Setting
variable (h : Setting C I v len log A)
include h
theorem firm : FirmOk v.P := h.rules.plan.1
theorem framed : Framed v.P := h.firm.toFramed
theorem valid : Valid v.P.terms := h.framed.terms
theorem alg : Algebra C v.P := h.laws.toAlgebra
theorem staffed : Staffed v.P.terms (preparers v.P) := h.facts.plan.2.2.1
theorem batch : BatchOk v.P := SeedEngineFirm.Proof.Safe.batch_of h.firm h.rules.plan.2.1
theorem ht : Slots.TestOk C.toField v.P v.t := h.test.test.2.1
theorem tame : Nonempty (Tame C v.P) := tame_of h.valid h.laws.known h.alg
theorem ring {r : Ring} (hr : FirmRing (firmBits v.P) r) (c : classOf r = C.cls) : r = C.whole ∨ C.narrow r :=
  (Classical.em (IsWhole r)).imp (h.alg.classes r hr c).1 (h.alg.classes r hr c).2
theorem all_lt : preparers v.P < 2 ^ v.P.terms.n.val := h.staffed.2.2.2.1
theorem all_ne : preparers v.P ≠ 0 := fun e => by simpa [e, SeedEngine.members] using h.staffed.2.2.2.2
end Setting

/-! ## The invariant -/
/-- The most questions that a descent from a lane takes. -/
def cost (P : Plan) : At → ℕ
  | .carried _ => 0
  | .lane w _ => if (shownOf P w).isSome ∨ Basic P w then 0 else if (node P w).op = .Given ∧ w < P.own_wires.val then 6
      else if (node P w).ring = .Bit then 15 else 23
/-- A term names a lane, claims that fit on this lane fit under the factor, and the descent takes at most c questions. -/
def Leaf (C : Dead R T) (v : View R) (c : ℕ) (t : At × R) : Prop := Named C v.toSeen t.1 ∧
  (∀ y, ByRank v.P y → FitsAt C v t.1 y → Fits C v (y.map (t.2 * ·))) ∧ cost v.P t.1 ≤ c
/-- The factors are the weights. -/
def Fresh (C : Dead R T) (v : View R) (W : Walk R) : Prop :=
  W.factors = (listed (preparers v.P)).map fun h => (List.range v.P.terms.slots.val).map (C.weight v.P.terms (preparers v.P) h)
/-- Slot s has no blind of the rows. -/
def Idle (v : View R) (s : ℕ) : Prop := v.t.rows.val.getD s none = none
/-- The factors read the values of curves in all slots, times one value β. With no level, the curves of idle slots are zero. -/
def Weighs (C : Dead R T) (v : View R) (W : Walk R) : Prop :=
  (∀ j ∈ members (preparers v.P), (W.factors.getD (rank v.P j) []).length = v.P.terms.slots.val) ∧ ∃ β, ∀ d (g : ℕ → ℕ → R) (γ : ℕ → R),
    d + (if v.t.levels.val = [] then v.P.terms.f.val else 0) < (members (preparers v.P)).card →
    (∀ s < v.P.terms.slots.val, On C v.P s d (g s) (γ s) ∧ (v.t.levels.val = [] → Idle v s → γ s = 0)) →
    ∑ j ∈ members (preparers v.P), ∑ s ∈ range v.P.terms.slots.val, cell W.factors (rank v.P j) s * g s j = β * ∑ s ∈ range v.P.terms.slots.val, γ s
/-- The claims y by slot fit, and their values cancel. -/
def Cancels (C : Dead R T) (v : View R) (y : List (List R)) : Prop := ∃ γ : ℕ → R,
  (∀ s < v.P.terms.slots.val, On C v.P s v.P.terms.f.val (fn v.P (y.getD s [])) (γ s)) ∧ ∑ s ∈ range v.P.terms.slots.val, γ s = 0
/-- Times the shift of the ring, the values y lie on a curve of degree 2f with the number x in slot s. -/
def Under (C : Dead R T) (v : View R) (ring : Ring) (s : ℕ) (y : ℕ → R) (x : ℕ) : Prop := ∃ g γ, On C v.P s (2 * v.P.terms.f.val) g γ ∧
  C.shift ring * γ = C.shift ring * x ∧ ∀ j ∈ members (preparers v.P), C.shift ring * y j = C.shift ring * g j
/-- The terms t at lane i of place p do not give the reply. -/
def Off (C : Dead R T) (v : View R) (p i : ℕ) (t : ℕ → R) : Prop := let s := step v.P p; let e := C.shift s.ring
  (¬ IsWhole s.ring → ∀ j ∈ members s.senders.val, Small C (t j)) ∧ match s.packed with
  | none => e * ∑ j ∈ members s.senders.val, t j ≠ e * C.lane s.ring (Check.shownAt v.P v.x p) i
  | some u => ∃ x, Under C v s.ring u.val t x ∧ e * x ≠ e * C.lane s.ring (Check.shownAt v.P v.x p) i
/-- After n questions, what waits does not cancel, does not fit or differs. -/
def Inv (C : Dead R T) (v : View R) (n : ℕ) (W : Walk R) : Prop := let a (i : ℕ) := W.ask.n[i]!; let all := W.asked = preparers v.P
  match W.wait with
  | .start => n = 1 ∧ all ∧ Fresh C v W
  | .levels left sums => n = 2 ∧ all ∧ Fresh C v W ∧ v.t.levels.val ≠ [] ∧ (∀ k < v.t.lasts.val.length, ByRank v.P (left.getD k [])) ∧
      (∀ s < v.P.terms.slots.val, Idle v s → ∀ j, fn v.P (sums.getD s []) j = 0) ∧ ¬ (Cancels C v sums ∧ ∀ b ∈ v.t.lasts.val.zipIdx,
        On C v.P b.1.slot.val v.P.terms.f.val (fn v.P (left.getD b.2 [])) (Slots.opened C.toField v.P v.x b.1))
  | .sum y => if W.ask.kind = 3 then all ∧ Weighs C v W ∧ ByRank v.P y ∧ y.sum ≠ 0 ∧ a 0 < a 1 ∧ a 1 ≤ (rows v).length ∧
        ∃ k, a 1 - a 0 ≤ 81 ^ (k + 1) ∧ n + k ≤ 8
      else if W.ask.kind = 7 then C.whole = .F ∧ W.asked = a 0 ∧ (members (a 0)).card = 2 ∧ y.getD 0 0 ≠ y.getD 1 0 ∧ a 1 < a 2 ∧
        a 2 ≤ (shared v.P (a 0)).length ∧ ∃ k, a 2 - a 1 ≤ 81 ^ (k + 1) ∧ n + k ≤ 8
      else all ∧ ByRank v.P y ∧ ¬ Fits C v y ∧ a 3 < a 4 ∧ ∃ S ∈ sumOf C v (a 0) (a 1) (a 2), a 4 ≤ S.terms.length ∧
        ∃ k c, a 4 - a 3 ≤ 81 ^ (k + 1) ∧ n + k + c ≤ 32 ∧ ∀ t ∈ S.terms, Leaf C v c t
  | .term y => n ≤ 9 ∧ all ∧ Weighs C v W ∧ ByRank v.P y ∧ y.sum ≠ 0 ∧ a 2 < (Slots.order v.t).length ∧ a 0 = (Slots.order v.t)[a 2]! ∧
      a 1 < (line v.P (a 0)).count.val
  | .part y => let L := line v.P (a 0)
      n ≤ 11 ∧ all ∧ a 0 < v.P.lines.val.length ∧ a 1 < L.count.val ∧ C.narrow L.ring ∧ (∃ p ∈ placeOf v.P (a 0), (step v.P p).packed.isSome) ∧
      (∀ j ∈ members (preparers v.P), Small C (fn v.P y j)) ∧ ¬ ∃ x, Under C v L.ring (L.slot.elim 0 (·.val)) (fn v.P y) x
  | .pads t => n ≤ 10 ∧ W.asked = (step v.P (a 0)).senders.val ∧ Padded v.P (a 0) (a 1) ∧ classOf (step v.P (a 0)).ring = C.cls ∧
      Off C v (a 0) (a 1) (fn v.P t)
  | .ties gap => n = 2 ∧ all ∧ v.t.gap.val ≠ [] ∧ gap.length = v.P.terms.slots.val ∧ ¬ Cancels C v gap
  | .claim _ x y => x ≠ y
  | _ => False
/-- A step after n questions goes on, and keeps the invariant. -/
def Good (C : Dead R T) (v : View R) (n : ℕ) (z : Out R) : Prop := z.1.Goes C v ∧ match z.1 with
  | .ask V _ => V = z.2.asked ∧ V < 2 ^ v.P.terms.n.val ∧ n + 1 ≤ 32 ∧ Inv C v (n + 1) z.2
  | .key _ => ∃ q a b, z.2.wait = .key q a b ∧ a.values ≠ b.values
  | _ => True

/-! ## Moves -/
theorem inv_rows {y} (e : W.wait = .sum y) (k : W.ask.kind = 3) (h : W.asked = preparers v.P ∧ Weighs C v W ∧ ByRank v.P y ∧ y.sum ≠ 0 ∧
    W.ask.n[0]! < W.ask.n[1]! ∧ W.ask.n[1]! ≤ (rows v).length ∧ ∃ k, W.ask.n[1]! - W.ask.n[0]! ≤ 81 ^ (k + 1) ∧ n + k ≤ 8) : Inv C v n W := by
  simp only [Inv, e, if_pos k]; exact h
theorem inv_pair {y} (e : W.wait = .sum y) (k : W.ask.kind = 7) (h : C.whole = .F ∧ W.asked = W.ask.n[0]! ∧ (members W.ask.n[0]!).card = 2 ∧
    y.getD 0 0 ≠ y.getD 1 0 ∧ W.ask.n[1]! < W.ask.n[2]! ∧ W.ask.n[2]! ≤ (shared v.P W.ask.n[0]!).length ∧
    ∃ k, W.ask.n[2]! - W.ask.n[1]! ≤ 81 ^ (k + 1) ∧ n + k ≤ 8) : Inv C v n W := by
  simp only [Inv, e, k]; exact h
theorem good_put {U kind l w} (h0 : U ≠ 0) (hU : U < 2 ^ v.P.terms.n.val) (hn : n + 1 ≤ 32) (h : Inv C v (n + 1) (put W U kind l w).2) :
    Good C v n (put W U kind l w) := ⟨h0, rfl, hU, hn, h⟩
theorem good_all (h : Setting C I v len log A) {kind l w} (hn : n + 1 ≤ 32) (k : Inv C v (n + 1) (put W (preparers v.P) kind l w).2) :
    Good C v n (put W (preparers v.P) kind l w) := good_put h.all_ne h.all_lt hn k
theorem good_named {U} (h : U ≠ 0) : Good C v n (stop W (.named U)) := ⟨h, trivial⟩
theorem good_accounts {row ring y} (h : (Next.accounts row ring y).Goes C v) : Good C v n (stop W (.accounts row ring y)) := ⟨h, trivial⟩
theorem good_naming {U k} (h : U = 0 → Good C v n k) : Good C v n (naming W U k) := by
  unfold naming; split; exacts [h ‹_›, good_named ‹_›]
/-- Either somebody is named, or no rank is bad. -/
theorem good_names {U bad k} (h : (∀ j < (members U).card, ¬ bad j) → Good C v n k) : Good C v n (naming W (names U bad) k) :=
  good_naming fun e => h fun _ => names_zero e
/-- Either somebody is named, or all answers read as claims. -/
theorem good_reading {y : List Bytes} {forms k} (hy : y.length = (members W.asked).card)
    (hk : ∀ c : List (List R), c.length = y.length → (∀ j < y.length, C.takeAll forms y[j]! = some (c.getD j [])) → Good C v n (k c)) :
    Good C v n (reading C W y forms k) := good_names fun b => hk _ (List.length_map _) fun j hj => by
  obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 (b j (hy ▸ hj))
  rw [getElem!_pos y j hj] at e ⊢
  simp [List.getD_eq_getElem?_getD, hj, e]
theorem takeAll_facts : ∀ {forms : List Prop} {x c}, C.takeAll forms x = some c → c.length = forms.length ∧
    ∀ k (h : k < forms.length), ¬ forms[k] → Small C (c.getD k 0)
  | [], x, c, e => by
    rw [Dead.takeAll] at e
    split at e <;> cases e
    simp
  | w :: l, x, c, e => by
    obtain ⟨y, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨u, e2, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨a, b⟩ := takeAll_facts e2
    refine ⟨by simp [a], fun k h c => ?_⟩
    cases k with
    | succ k => exact b k (by simpa using h) c
    | zero =>
      simp only [Dead.take, if_neg (show ¬ w from c)] at e1
      split at e1 <;> cases e1
      exact ⟨_, by simp, ‹_ ∧ _›.2, rfl⟩
theorem takeAll_at {w : Prop} : ∀ {m x c}, C.takeAll (.replicate m w) x = some c → ∀ k < m,
    C.take w ((x.drop (k * C.size w)).take (C.size w)) = some (c.getD k 0)
  | m + 1, x, c, e, k, h => by
    obtain ⟨y, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨u, e2, rfl⟩ := Option.map_eq_some_iff.1 e
    cases k with
    | zero => simpa using e1
    | succ k => simpa [List.drop_drop, add_mul, add_comm] using takeAll_at e2 k (by omega)
/-- The claims of the premise are those that the step reads. -/
theorem claimAt_eq {w : Prop} {m} {y : List Bytes} {c : List (List R)} (hy : ByRank v.P y)
    (h : ∀ j < y.length, C.takeAll (.replicate m w) y[j]! = some (c.getD j [])) {k j} (hk : k < m) (hj : j ∈ members (preparers v.P)) :
    claimAt C v (y.map some) w k j = fn v.P (column c k) j := by
  have lt : rank v.P j < y.length := hy ▸ rank_lt hj
  have := takeAll_at (h _ lt) k hk
  rw [getElem!_pos y _ lt] at this
  rw [claimAt, fn_column, getElem!_pos (y.map some) (rank v.P j) (by simpa using lt), List.getElem_map, Option.getD_some, this]
  rfl
theorem fresh_cell (h : Fresh C v W) {j s} (hj : j ∈ members (preparers v.P)) (hs : s < v.P.terms.slots.val) :
    (W.factors.getD (rank v.P j) []).length = v.P.terms.slots.val ∧ cell W.factors (rank v.P j) s = C.weight v.P.terms (preparers v.P) j s := by
  obtain ⟨k, e⟩ := rank_facts hj
  rw [cell, h]
  simp [List.getD_eq_getElem?_getD, k, e, hs]
theorem good_rows (h : Setting C I v len log A) {a b k y} (w : Weighs C v W) (hy : ByRank v.P y) (ne : y.sum ≠ 0) (hb : a < b)
    (hl : b ≤ (rows v).length) (hk : b - a ≤ 81 ^ k) (hn : n + k ≤ 8) : Good C v n (onRows v W a b y) := by
  unfold onRows
  rw [if_neg ne]
  split
  · obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by rcases k with _ | k <;> simp at hk ⊢; omega⟩
    exact good_all h (by omega) (inv_rows rfl rfl ⟨rfl, w, hy, ne, hb, hl, k, hk, by omega⟩)
  · obtain ⟨m1, m2⟩ := rows_mem (v := v) (k := a) (by omega)
    exact good_all h (by omega) ⟨by omega, rfl, w, hy, ne, m1, rfl, m2⟩
theorem good_pads (h : Setting C I v len log A) {p i t} (hn : n + 1 ≤ 10) (hp : Padded v.P p i) (c : classOf (step v.P p).ring = C.cls)
    (o : Off C v p i (fn v.P t)) : Good C v n (toPads v W p i t) :=
  good_put (fun e => by simpa [e, SeedEngine.members] using Honest.Round.card_pos' h.framed hp.1) (Honest.Round.senders_lt h.framed hp.1) (by omega)
    ⟨hn, rfl, hp, c, o⟩
theorem good_key {p i B two : ℕ} {a b c} (hp : Padded v.P p i) (hc : carrier v.P p = some c)
    (hB : ¬ c.load.Packed → (members B).card = 2 ∧ B &&& c.load.senders = B) (h0 : two ≠ 0) (hU : two < 2 ^ v.P.terms.n.val) (hn : n + 1 ≤ 32)
    (ne : a ≠ b) : Good C v n (toKey v W p i B two a b) := by
  have : quarrel v.P v.rid v.views [B] p i B = some (siteOf v.P v.rid v.views p c i B) := by
    rw [quarrel, if_pos hp, hc, Option.bind_some, if_pos (by split; exacts [.head _, hB ‹_›])]
  rw [toKey, this]
  exact good_put h0 hU hn ne

end Refine.SeedEngineFirm.Dispute.Ends
