import RobustTables.Witness.Run.Turns
import RobustTables.Witness.Run.Blank

/-! # The run for `u`: a script from the first state up to the start of a run

The script makes the key and all items of one batch, names zeros for all points, and has each preparer outside `C` lock and become ready. -/
noncomputable section
namespace RobustTables.Witness.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Course
open RobustTools (Wording Tallying Committing holding)
open MoulinTables.Witness (made)
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {α β : Type}

/-- A call of the book. -/
def calling (x : Call p) : Y.Player C (x.Reply × Option (Message X.R × Tags)) := mv (.late (.call x fun _ => {}))
/-- The call that makes an item, with zeros for the known pieces. -/
def making : Item → Call p | .attempt a => .nonce a 0 | .kit κ => .kit κ 0 | .coin n => .coin n
/-- Makes and names the listed items. -/
def stock : List Item → Y.Player C Unit
  | [] => pure ()
  | y :: l => do let _ ← calling (making y); mv (.name (some y) {} 0); stock l
/-- Streams of zeros. -/
def zeroWords {H : Type} [Fintype H] {f : ℕ} (G : Wording H f) : G.Table := 0
variable (Y) in
/-- Zeros for all points on the key and for all known streams. -/
def blankKnown : Y.Known := ⟨0, 0, zeroWords _, 0⟩
variable (Y) in
/-- Zeros for all points on `r` and on masks, and for the known pieces of blinds. -/
def blankOffer : Y.Offer := ⟨0, 0, 0⟩
/-- All steps up to the start of the run on the batch `b`. -/
def prepare (b : Name) : Y.Player C Unit := do
  let _ ← calling .key; mv (.name none {} 0); stock (X.items b)
  let _ ← gather (fun j => do let _ ← mv (.lock j b); mv (.ready j b)) (X.crew b \ C).toList fun _ => ()
  turn (.fix (blankKnown Y)); turn (.offer b (blankOffer Y))

/-- The state after the items in `D` were made and named. -/
structure Stocked (key : Key) (D : Set Item) (s : X.State) : Prop where
  keyed : s.2.1.desk.book.key = some key.pub
  made : s.2.1.desk.book.made = D
  names : s.1.names none ≠ none ∧ ∀ y, s.1.names (some y) ≠ none ↔ y ∈ D
  zero : ∀ a, (s.1.at' (some (.attempt a))).x₁ = 0 ∧ (s.1.at' (some (.attempt a))).x₂ = 0
  calm : s.1.spoiled = ∅ ∧ s.1.chosen = fun _ => none
  true : ∀ a, .attempt a ∈ D → (s.2.2.nonces a).reply = trueReply (trueUnder key s.2.2) a
/-- The state in which the run on `b` may start, with the hidden masks `μ`. -/
structure Prepared (key : Key) (b : Name) (μ : Y.Masks) (w : World Y C) : Prop where
  ready : ∀ j ∈ X.crew b \ C, w.1.1.1.stage j b = .ready
  track : w.1.2.1 = { known := some (blankKnown Y), offers := update (fun _ => none) b (some (blankOffer Y, μ)) }
  chosen : w.1.1.1.chosen = fun _ => none
  whole : ¬ w.1.2.2
  tallies : w.2 = .start _
  zero : ∀ a, (w.1.1.1.at' (some (.attempt a))).x₁ = 0 ∧ (w.1.1.1.at' (some (.attempt a))).x₂ = 0
  true : ∀ a ∈ X.attempts b, (w.1.1.2.2.nonces a).reply = trueReply (trueUnder key w.1.1.2.2) a
theorem Prepared.stands {key b μ} {w : World Y C} (h : Prepared key b μ w) {j} (hj : j ∈ X.crew b \ C) :
    Stands w.1.1 w.1.2.1 j b (blankKnown Y) (blankOffer Y, μ) := ⟨by rw [h.track], by simp [h.track], h.ready j hj⟩
theorem Prepared.blank {key b μ} {w : World Y C} (h : Prepared key b μ w) : BlankGround (groundOf key w.1.1 (blankKnown Y) (blankOffer Y, μ)) :=
  ⟨rfl, rfl, rfl, h.zero⟩

variable {r : Rules} {U : Sets p.Party p.f} {N : ℕ} {key : Key} {E : Fixed Y C} {τ : (Y.tallying C).commits.State} {T : Y.Track} {br : Prop}
  {F : X.Front} {W : X.Held} {V : Vault p} {D : Set Item} {j : p.Party} {b : Name}
theorem move_eq (x : X.Move) (s : X.State) : Firm.move C U.1 N key x s = Controls.runBy {} C U.1 N key (Controls.act x) s := by
  rw [Controls.run_act, Controls.moveBy_all]
theorem on_key {P} (hk : KeyTest key.2) (nx : ∀ a, P a ((({}, { desk := { book := { key := some key.pub, keyed := True } } }, V), T, br), τ)) :
    Ends r U N key E P (calling .key) ((({}, {}, V), T, br), τ) := ends_mv (x := .late (.call .key fun _ => {})) fun y hy => by
  simp only [moved, move_eq] at hy
  rw [(Controls.key_ends hk).1 hy]; exact nx _
/-- The making of a new item. -/
theorem on_make {y : Item} {P} (h : W.desk.book.key = some key.pub ∧ y ∉ W.desk.book.made) (nx : ∀ a V', (∀ a, y ≠ .attempt a → V'.nonces a = V.nonces a) →
      (∀ a, y = .attempt a → (V'.nonces a).reply = trueReply (trueUnder key V') a) →
      P a (((F, { W with desk := { W.desk with book := made y W.desk.book } }, V'), T, br), τ)) :
    Ends r U N key E P (calling (making y)) (((F, W, V), T, br), τ) := ends_mv (x := .late (.call (making y) fun _ => {})) fun z hz => by
  cases y with
  | attempt a =>
    simp only [making, moved, fixed_map, move_eq] at hz
    obtain ⟨_, h₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
    obtain ⟨_, h₂, rfl⟩ := (Controls.nonce_ends (r := {}) (C := C) (C' := U.1) (Q := N) (G := E.G) (F := F) (V := V) (known := 0) h).1 h₁
    simp only [Vault.answer, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff] at h₂
    obtain ⟨x, -, u, -, μ, -, rfl⟩ := h₂
    refine nx _ _ (fun a' e => update_of_ne (fun c => e (congrArg _ c.symm)) _ _) fun a' e => ?_
    cases e; simp [trueReply, trueUnder]
  | kit κ =>
    simp only [making, moved, move_eq] at hz
    obtain ⟨_, h₂, rfl⟩ := (Controls.kit_ends (r := {}) (C := C) (C' := U.1) (Q := N) (G := E.G) (F := F) (V := V) (known := 0) h).1 hz
    simp only [Vault.answer, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff] at h₂
    obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := h₂
    exact nx _ _ (fun _ _ => rfl) nofun
  | coin n =>
    simp only [making, moved, move_eq] at hz
    obtain ⟨_, h₁, rfl⟩ := (Controls.mem_quiet (r := {}) (C := C) (C' := U.1) (Q := N) (G := E.G) (F := F) (W := W) (V := V) (x := .coin n) trivial trivial).1 hz
    simp only [Controls.step_act h.1, Book.act, if_neg h.2] at h₁
    obtain ⟨_, h₂, rfl⟩ := mem_lawWith_map.1 h₁
    simp only [MoulinTables.Wire.Witness.Controls.early_stays (.coin n) rfl, Vault.answer, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff] at h₂
    obtain ⟨_, -, rfl⟩ := h₂
    exact nx _ _ (fun _ _ => rfl) nofun
theorem on_name {y : Option Item} {P} (h : F.names y = none ∧ ∀ z ∈ y, z ∈ W.desk.book.made) (nx : ∀ m n, m.x₁ = 0 ∧ m.x₂ = 0 →
      P () ((({ F with names := update F.names y (some m), points := n }, W, V), T, br), τ)) :
    Ends r U N key E P (mv (.name y {} 0)) (((F, W, V), T, br), τ) := ends_mv fun z hz => by
  rcases y with _ | _ | _ | _ <;>
  · simp only [moved, Firm.move, Front.note, if_pos h, fixed_pure, PMF.mem_support_pure_iff] at hz
    rw [hz]; exact nx _ _ ⟨rfl, rfl⟩
theorem on_lock {P} (h : F.MayLock C j b) (nx : ∀ t m, P t ((({ F.move j b .locked with formed := m }, W, V), T, br), τ)) :
    Ends r U N key E P (mv (.lock j b)) (((F, W, V), T, br), τ) := ends_mv fun z hz => by
  simp only [moved, Firm.move, if_pos h, fixed_bind, PMF.mem_support_bind_iff, fixed_pure, PMF.mem_support_pure_iff] at hz
  obtain ⟨_, -, _, -, rfl⟩ := hz
  exact nx _ _
theorem on_ready {P} (h : F.stage j b = .locked ∧ b ∉ F.spoiled) (nx : P () ((({ F.move j b .ready with live := insert b F.live }, W, V), T, br), τ)) :
    Ends r U N key E P (mv (.ready j b)) (((F, W, V), T, br), τ) := ends_mv fun z hz => by
  simp only [moved, Firm.move, Front.note, if_pos h, fixed_pure, PMF.mem_support_pure_iff] at hz
  rw [hz]; exact nx

theorem stock_ends {l : List Item} (nd : l.Nodup) (new : ∀ y ∈ l, y ∉ D) (h : Stocked key D (F, W, V)) :
    Ends r U N key E (fun _ w => Stocked key (D ∪ {y | y ∈ l}) w.1.1 ∧ w.1.1.1.stage = F.stage ∧ w.1.2 = (T, br) ∧ w.2 = τ) (stock l) (((F, W, V), T, br), τ) := by
  induction l generalizing D F W V with
  | nil => exact ends_pure ⟨by simpa using h, rfl, rfl, rfl⟩
  | cons y l ih =>
    obtain ⟨hy, nd⟩ := List.nodup_cons.1 nd
    have fresh := new y List.mem_cons_self
    refine ends_seq (on_make ⟨h.keyed, h.made ▸ fresh⟩ fun _ V' same now => ends_seq (on_name ⟨by_contra fun c => fresh ((h.names.2 y).1 c), by simp [made]⟩ fun m n z => ?_))
    have e : D ∪ {x | x ∈ y :: l} = insert y D ∪ {x | x ∈ l} := by ext; simp [or_assoc, or_left_comm]
    refine e ▸ ih nd (fun x hx c => c.elim (fun e => hy (e ▸ hx)) (new x (List.mem_cons_of_mem _ hx)))
      ⟨h.keyed, congrArg (insert y) h.made, ⟨by simpa using h.names.1, fun x => ?_⟩, fun a => ?_, h.calm, fun a ha => ?_⟩
    · by_cases c : x = y
      · simp [c]
      · simpa [c] using h.names.2 x
    · by_cases c : .attempt a = y
      · subst c; simpa [Front.at'] using z
      · simpa [Front.at', c] using h.zero a
    · by_cases c : y = .attempt a
      · exact now a c
      · simpa [trueReply, trueUnder, same a c] using h.true a (ha.resolve_left (Ne.symm c))

/-- **The script reaches the start of the run,** under a key that passes its test. -/
theorem prepare_ends {ε : ℝ} (ok : X.Ok ε) (hk : KeyTest key.2) (b : Name) :
    Ends r U N key E (fun _ w => ∃ μ, Prepared key b μ w) (prepare b) (World.first Y C) := by
  refine ends_seq (on_key hk fun _ => ends_seq (on_name (by simp) fun m n _ => ?_))
  refine ends_then (stock_ends (D := ∅) (ok.items b).1 (by simp) ⟨rfl, rfl, by simp, by simp [Front.at'], ⟨rfl, rfl⟩, by simp⟩) ?_
  rintro _ ⟨⟨s, _⟩, _⟩ ⟨h, stage, rfl, rfl⟩
  let Inv (S : Finset p.Party) (_ : p.Party → Unit) (w : World Y C) : Prop := Stocked key (∅ ∪ {y | y ∈ X.items b}) w.1.1 ∧
    (∀ j, w.1.1.1.stage j b = if j ∈ S then .ready else .fresh) ∧ w.1.2 = ({}, False) ∧ w.2 = .start _
  refine ends_then (ends_all (Inv := Inv) ?_ ⟨h, fun j => by simp [show s.1.stage = _ from stage], rfl, rfl⟩) ?_
  · rintro S _ ⟨⟨⟨F, W, V⟩, _⟩, _⟩ j hj new ⟨h, stage, rfl, rfl⟩
    refine ends_seq (on_lock ⟨hj, by simpa [new] using stage j, h.names.1, fun y hy => (h.names.2 y).2 (.inr hy)⟩ fun _ _ =>
      on_ready ⟨by simp [Front.move], by simp [Front.move, show F.spoiled = ∅ from h.calm.1]⟩ ⟨⟨h.keyed, h.made, h.names, h.zero, h.calm, h.true⟩, fun l => ?_, rfl, rfl⟩)
    by_cases c : l = j
    · simp [Front.move, c]
    · simpa [Front.move, c] using stage l
  · rintro _ ⟨⟨s, _⟩, _⟩ ⟨h, stage, rfl, rfl⟩
    have mem {a} (ha : a ∈ X.attempts b) : Item.attempt a ∈ (∅ ∪ {y | y ∈ X.items b} : Set Item) := by
      obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 ha
      cases y <;> simp_all
    refine ends_seq (on_fix (on_offer ⟨by simp, rfl, fun a ha => (h.names.2 _).2 (mem ha)⟩ fun μ =>
      ⟨μ, fun j hj => by simpa [hj] using stage j, rfl, h.calm.2, id, rfl, h.zero, fun a ha => h.true a (mem ha)⟩))

end RobustTables.Witness.Run
