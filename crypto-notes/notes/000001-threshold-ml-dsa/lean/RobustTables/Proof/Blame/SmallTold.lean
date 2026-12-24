import RobustTables.Proof.Blame.Tools
import RobustTables.Proof.Sworn.Follows
import RobustTables.Proof.Sworn.Truth

/-! # Statements on sent values stay, and so do the statements of named claims -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Small
open Following
variable {C' : Finset p.Party} {Q : ℕ} {key : Key}

theorem sub_insert {β : Type} (T : p.Party → Set β) (j : p.Party) (c : β) (l : p.Party) : T l ⊆ update T j (insert c (T j)) l := by
  by_cases e : l = j
  · subst e; rw [update_self]; exact Set.subset_insert _ _
  · rw [update_of_ne e]
theorem showing_told {β : Type} (j n i k) (W : X.Held) (V) {f : Open p → X.Held → X.Rear (β × X.Held)}
    (hf : ∀ o U, Leaves (fun r => ∀ l, U.told l ⊆ r.2.told l) (f o U)) :
    Leaves (fun r => ∀ l, W.told l ⊆ r.2.1.told l) (onShowing C C' Q key j n i k W V f) :=
  elim (fun _ => subset_rfl) fun _ => cond (fun _ => any _ fun _ => cond (fun _ => any _ fun _ => map (hf _ _) fun _ e => e) fun _ _ => subset_rfl)
    fun _ _ => subset_rfl
theorem step_told (x : X.Step) (W : X.Held) (V) : Leaves (fun r => ∀ l, W.told l ⊆ r.2.1.told l) (step C C' Q key x (W, V)) := by
  have same : ∀ l, W.told l ⊆ W.told l := fun _ => subset_rfl
  cases x with
  | hash | ask | masks | judge | «show» => rw [step]; exact maps _ fun _ => same
  | probe v => rw [step]; generalize secrets (X := X) v = c; exact maps c fun _ => same
  | pads | pair => rw [step]; exact cond (fun _ => maps _ fun _ => same) fun _ => same
  | dismiss => exact same
  | call x named =>
    rw [step]
    refine cond (fun _ => any _ fun u => ?_) fun _ => same
    dsimp only
    split
    exacts [any _ fun _ => same, same]
  | dispute =>
    rw [step]
    refine elim same fun o => cond (fun _ => ?_) fun _ => same
    generalize secrets (X := X) o.view = c
    exact any c fun _ => cond (fun _ => any _ fun _ => any _ fun _ => any _ fun _ => sub_insert _ _ _) fun _ => same
  | sign j n l =>
    simp only [step, pure, Leaves]
    cases W.answered j n with
    | none => exact same
    | some a => simp only [Option.elim]; split_ifs <;> exact same
  | lanes => rw [step]; exact showing_told _ _ _ _ _ _ fun _ _ => any _ fun _ => sub_insert _ _ _
  | places => rw [step]; exact showing_told _ _ _ _ _ _ fun _ _ _ => subset_rfl
theorem note_told (G : X.Front) (made) (x : X.Move) : (G.note made x).told = G.told := by
  cases x with
  | name | spoil | ready | pass => simp only [Front.note]; split_ifs <;> rfl
  | late x =>
    cases x with
    | call x named => cases x <;> rfl
    | _ => rfl
  | _ => rfl
theorem move_told (x : X.Move) (G : X.Front) (W : X.Held) (V) :
    Leaves (fun r => (∀ l, G.told l ⊆ r.2.1.told l) ∧ ∀ l, W.told l ⊆ r.2.2.1.told l) (Firm.move C C' Q key x (G, W, V)) := by
  have same : (∀ l, G.told l ⊆ G.told l) ∧ ∀ l, W.told l ⊆ W.told l := ⟨fun _ => subset_rfl, fun _ => subset_rfl⟩
  have note (made y) (l) : G.told l ⊆ (G.note made y).told l := by rw [note_told]
  cases x with
  | ask | keys | judge => rw [Firm.move]; exact maps _ fun _ => same
  | shown => exact same
  | name y m n => exact ⟨note _ (.name y m n), same.2⟩
  | spoil b => exact ⟨note ∅ (.spoil b), same.2⟩
  | ready j b => exact ⟨note ∅ (.ready j b), same.2⟩
  | pass j b K => exact ⟨note ∅ (.pass j b K), same.2⟩
  | dismiss j b => exact ⟨note ∅ (.dismiss j b), same.2⟩
  | lock => rw [Firm.move]; exact cond (fun _ => any _ fun _ => any _ fun _ => same) fun _ => same
  | audit => rw [Firm.move]; exact cond (fun _ => maps _ fun _ => same) fun _ => same
  | sums | single => rw [Firm.move]; exact cond (fun _ => maps _ fun _ => ⟨sub_insert _ _ _, same.2⟩) fun _ => same
  | hold j y => rw [Firm.move]; exact cond (fun _ => map (lifts (step_told (.call (.hold j y) G.at') W V)) fun _ e => ⟨same.1, e⟩) fun _ => same
  | commit j a =>
    rw [Firm.move]
    refine cond (fun _ => any _ fun u => ?_) fun _ => same
    simp only [pure, Leaves]
    split_ifs <;> exact same
  | late y =>
    by_cases c : ∃ j z named, y = .call (.hold j z) named
    · obtain ⟨j, z, named, rfl⟩ := c
      exact same
    · rw [Firm.move]
      exacts [map (lifts (step_told y W V)) fun _ e => ⟨note _ _, e⟩, fun j z named e => c ⟨j, z, named, e⟩]
/-- A move keeps the statements on values that were sent. -/
theorem told_stays {a : All X} {x : X.Move} {s : X.State} {r} (h : r ∈ (fixed a (Firm.move C C' Q key x s)).support) (j c) (t : Sworn.Told s j c) :
    Sworn.Told r.2 j c := by
  obtain ⟨G, W, V⟩ := s
  have := mem_fixed a (move_told x G W V) r h
  cases c with
  | inl c => exact this.1 j t
  | inr c => exact this.2 j t
/-- A claim on sent values is on a view within its list. -/
theorem proper_of_told {a : All X} {s : X.State} (k : Kept C C' key a s) {j c} (t : Sworn.Told s j c) : Proper' c := by
  rcases c with _ | _ | ⟨d, mine, ψ⟩
  exacts [trivial, trivial, let b := (k.whole.1.told j _ t).1; ⟨b.total, b.short⟩]
/-- The statement for a named claim stays while names stay. -/
theorem statement_stays (a : All X) {F F' : X.Front} (h : ∀ y m, F.names y = some m → F'.names y = some m) (j : p.Party) {c : X.Fore ⊕ X.Aft}
    (n : Sworn.Named F (sourcesOf c)) (k : Proper' c) : statementOf Y a F' j c = statementOf Y a F j c := by
  rcases c with (_ | _) | _ | ⟨d, mine, ψ⟩
  on_goal 4 => simp only [statementOf]
  iterate 3 simp only [statementOf]
  refine Bridge.onRow_slot (fun i hi => ?_) _ _ _
  have m := n.2 _ (Bridge.mem_sources.2 (Ends.Real.names_at (v := d.view) (hi.trans_le ((Ends.done_le _).trans k.1))).2)
  obtain ⟨z, e⟩ := Option.ne_none_iff_exists'.1 m
  simp only [Front.at', e, h _ _ e]
/-- The named part of a world stays while names and points stay. -/
theorem named_stays {s t : X.State} (h : Later s t) {src : X.Sources} (n : Sworn.Named s.1 src) (side) : Ledger.named t.1 src side = Ledger.named s.1 src side := by
  simp only [Ledger.named]
  congr 1
  · funext y
    refine if_ctx_congr Iff.rfl (fun u => ?_) fun _ => rfl
    have : s.1.names y ≠ none := by
      cases y with
      | none => exact n.1
      | some y => exact n.2 y (u y rfl)
    obtain ⟨z, e⟩ := Option.ne_none_iff_exists'.1 this
    simp only [Front.at', e, h.names _ _ e]
  · exact funext fun y => if_ctx_congr Iff.rfl (fun u => h.points y (n.2 _ u)) fun _ => rfl
end Small

end RobustTables.Blame
