import RobustTables.Witness.Controls.LabelMoves
import RobustTables.Witness.Controls.Stock

/-! # Controls: several parties prepare one batch -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinTables.Witness (made fresh)
variable {p : Profile} {X : Firm p} {β : Type}

def joining : List p.Party → X.Player Unit | [] => pure () | j :: js => do passing j 0 ∅; holding j 0; joining js
/-- The key and batch 0, which the parties `js` pass with an empty set `K`, hold and commit. -/
def prepare (js : List p.Party) : X.Player Unit := do
  let _ ← plain .key; act (.name none {} 0)
  let _ ← plain (.kit 0 0); let _ ← plain (.coin 0); let _ ← plain (.nonce 0 0)
  naming 0; joining js
/-- The items of batch 0 are made and named, and no list was sent. -/
structure Laid (Q : ℕ) (key : Key) (F : X.Front) (W : X.Held) : Prop where
  keyed : W.desk.book.key = some key.pub
  made : ∀ y, number y = 0 → y ∈ W.desk.book.made ∧ F.names (some y) ≠ none
  names : F.names none ≠ none
  zero : Blank F.names ∧ Blank W.desk.named
  spoiled : F.spoiled = ∅
  chosen : ∀ K ∈ F.chosen 0, K = ∅
  room : 0 ∈ W.desk.book.committed ∨ W.desk.book.tries < Q
  took : W.desk.book.took = 0
  quiet : W.answered = (fun _ _ => none) ∧ W.signed = ∅ ∧ W.opened = ∅
def Unjoined (F : X.Front) (W : X.Held) (j : p.Party) : Prop := F.stage j 0 = .fresh ∧ (∀ y, W.desk.book.mark j y = none) ∧ (j, 0) ∉ W.desk.committed
def Joined (W : X.Held) (j : p.Party) : Prop := ∀ y, number y = 0 → W.desk.book.mark j y = some .free

variable {r : Rules X} {C C' : Finset p.Party} {Q : ℕ} {G : Fix X} {key : Key} {P : β → X.State → Prop} {F : X.Front} {W : X.Held} {V : Vault p} {j : p.Party}
  {ε : ℝ}
theorem join_ends (ok : X.Fine C C' ε) (three : Threes X) (hj : j ∉ C) (h : Laid Q key F W) (new : Unjoined F W j) {f : Unit → X.Player β}
    (nx : ∀ F' W', Laid Q key F' W' → Joined W' j → (∀ i, i ≠ j → (Unjoined F W i → Unjoined F' W' i) ∧ (Joined W i → Joined W' i)) →
      Ends r C C' Q G key P (f ()) (F', W', V)) : Ends r C C' Q G key P (do passing j 0 ∅; holding j 0; f ()) (F, W, V) := by
  obtain ⟨keyed, md, names, zero, spoiled, chosen, room, took, quiet⟩ := h
  obtain ⟨stage, marks, first⟩ := new
  have pre : j ∈ p.preparers := by simp [ok.ok.holders.2.2]
  have m₁ := md (.coin 0) rfl; have m₂ := md (.attempt 0) rfl; have m₃ := md (.kit 0) rfl
  simp only [passing, holding, bind_assoc, pure_bind]
  refine on_lock (by simp [Front.MayLock, three.crew, three.items, hj, stage, names, m₁, m₂, m₃]) fun _ _ => ?_
  refine on_ready (by simp [Front.move, spoiled]) (on_pass ⟨by simp [Front.move], by simp, fun _ => chosen⟩ ?_)
  simp only [Front.move, update_idem, update_self]
  generalize e : Front.mk _ _ _ _ _ _ _ _ _ = F'
  have may (y) (hy : number y = 0) : MayHoldBy r F' j y := by
    subst e; cases y <;> cases hy <;> simp [MayHoldBy, Front.Audits, three.batch, number]
    rw [three.batch]; simp [number]
  have z : Blank F'.names := e ▸ zero.1
  refine on_hold ⟨may _ rfl, by simp [keyed, pre, hj, marks, m₁]⟩ ⟨z, zero.2⟩ fun _ z₁ => ?_
  refine on_hold ⟨may _ rfl, by simp [keyed, pre, hj, marks, Book.setMarks, m₃]⟩ ⟨z, z₁⟩ fun _ z₂ => ?_
  refine on_hold ⟨may _ rfl, by simp [keyed, pre, hj, marks, Book.setMarks, m₂]⟩ ⟨z, z₂⟩ fun _ z₃ => ?_
  have front : (∀ y, number y = 0 → F'.names (some y) ≠ none) ∧ F'.names none ≠ none ∧ F'.spoiled = ∅ ∧ (∀ K ∈ F'.chosen 0, K = ∅) ∧
      ∀ i, i ≠ j → F'.stage i = F.stage i := by
    subst e; exact ⟨fun y hy => (md y hy).2, names, spoiled, by simp [eq_comm], fun i hi => update_of_ne hi ..⟩
  by_cases c : 0 ∈ W.desk.book.committed
  · refine on_commit' ⟨may _ rfl, by simp [Desk.Waits, Book.setMarks, fresh, first]⟩ keyed c ?_
    refine on_take ⟨keyed, by simp [Book.setMarks, fresh, c]⟩ fun _ => nx _ _ ⟨keyed, fun y hy => ⟨(md y hy).1, front.1 y hy⟩, front.2.1, ⟨z, z₃⟩, front.2.2.1,
      front.2.2.2.1, .inl c, by simp [Book.setMarks, took], quiet⟩ (fun y hy => ?_) fun i hi => ?_
    · cases y <;> cases hy <;> simp [Book.setMarks, fresh]
    · simp +contextual [Unjoined, Joined, Book.setMarks, hi, front.2.2.2.2]
  · refine on_commit ⟨may _ rfl, by simp [Desk.Waits, Book.setMarks, fresh, first]⟩ keyed ⟨m₂.1, c, room.resolve_left c, split_sums ok _ _⟩ ?_
    refine on_take ⟨keyed, by simp [Book.setMarks, fresh]⟩ fun _ => nx _ _ ⟨keyed, fun y hy => ⟨(md y hy).1, front.1 y hy⟩, front.2.1, ⟨z, z₃⟩, front.2.2.1,
      front.2.2.2.1, .inl (Set.mem_insert ..), by simp [Book.setMarks, took], quiet⟩ (fun y hy => ?_) fun i hi => ?_
    · cases y <;> cases hy <;> simp [Book.setMarks, fresh]
    · simp +contextual [Unjoined, Joined, Book.setMarks, hi, front.2.2.2.2]
theorem joining_ends (ok : X.Fine C C' ε) (three : Threes X) {js : List p.Party} (nd : js.Nodup) (hC : ∀ j ∈ js, j ∉ C) (h : Laid Q key F W)
    (new : ∀ j ∈ js, Unjoined F W j) : Ends r C C' Q G key (fun _ s => Laid Q key s.1 s.2.1 ∧ ∀ j, (j ∈ js ∨ Joined W j) → Joined s.2.1 j)
      (joining js) (F, W, V) := by
  induction js generalizing F W with
  | nil => exact ends_pure ⟨h, by simp⟩
  | cons j js ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.1 nd
    refine join_ends (f := fun _ => joining js) ok three (hC j (by simp)) h (new j (by simp)) fun F' W' h' did keep => ?_
    refine (ih nd (fun i hi => hC i (by simp [hi])) h' fun i hi => (keep i fun e => out (e ▸ hi)).1 (new i (by simp [hi]))).mono fun _ s t => ⟨t.1, fun i hi => t.2 i ?_⟩
    by_cases e : i = j
    · exact .inr (e ▸ did)
    · exact hi.imp (by simp [e]) (keep i e).2
theorem prepare_ends (ok : X.Fine C C' ε) (three : Threes X) (hk : KeyTest key.2) (hQ : 0 < Q) {js : List p.Party} (nd : js.Nodup) (hC : ∀ j ∈ js, j ∉ C) :
    Ends r C C' Q G key (fun _ s => Laid Q key s.1 s.2.1 ∧ ∀ j ∈ js, Joined s.2.1 j) (prepare js) ({}, {}, {}) := by
  refine ends_seq fun y hy => ?_
  rw [(key_ends hk).1 hy]
  refine on_name (by simp) fun _ => ends_seq fun y hy => ?_
  obtain ⟨_, -, rfl⟩ := (kit_ends (by simp)).1 hy
  refine on_coin (by simp [made]) fun _ _ _ _ => ends_seq fun y hy => ?_
  obtain ⟨_, -, rfl⟩ := (nonce_ends (by simp [made])).1 hy
  simp only [naming, bind_assoc]
  iterate 3 refine on_name (by simp [made]) fun _ => ?_
  have z : Blank (X := X) fun _ => none := fun _ => rfl
  refine (joining_ends ok three nd hC ⟨rfl, fun y hy => ?_, by simp, ⟨(((z.update _).update _).update _).update _, z⟩, rfl, by simp, .inr hQ, rfl, rfl, rfl, rfl⟩
    fun j _ => ⟨rfl, fun _ => rfl, id⟩).mono fun _ s t => ⟨t.1, fun j hj => t.2 j (.inl hj)⟩
  cases y <;> cases hy <;> simp [made]

/-- The list of the signers `S` on the items of batch 0. -/
def oneList (S : Finset p.Party) (msg : Bytes) : Listing p := ⟨S, msg, 0, [⟨0, 0, 0⟩]⟩
theorem may_list (ok : X.Fine C C' ε) (three : Threes X) {S : Finset p.Party} (hS : #S = p.T) (hj : j ∈ S) (msg : Bytes) (took : W.desk.book.took = 0)
    (h : Joined W j) : let l := oneList S msg
    X.Allows (.list j l) ∧ l.signers ⊆ p.preparers ∧ #l.signers = p.T ∧ j ∈ l.signers ∧ l.positions ≠ [] ∧ l.positions.length ≤ 16 ∧ l.items.Nodup ∧
      W.desk.book.mark j (.coin l.coin) = some .free ∧ (∀ y ∈ l.items, W.desk.book.mark j y = some .free) ∧
      ∀ x ∈ l.positions, W.desk.book.took j x.attempt = x.commit := by
  simp [oneList, Allows, makers, three.crew, ok.ok.holders.2.2, hS, hj, Listing.items, h (.coin 0) rfl, h (.attempt 0) rfl, h (.kit 0) rfl, took]
theorem Mailed.joined {W' : X.Held} {i n o} (h : Mailed W W' j n o) (ne : i ≠ j) (hi : Joined W i) : Joined W' i := fun y hy => h.marks i ne ▸ hi y hy

end RobustTables.Witness.Controls
