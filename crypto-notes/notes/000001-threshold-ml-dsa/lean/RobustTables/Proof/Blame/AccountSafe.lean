import RobustTables.Proof.Blame.Tools

/-! # The calls of the network in an account fit -/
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
namespace Accounts
variable {Z : Y.Cheats C} {s : X.State} {told : p.Party → Prop} {M : Set Item} {F : X.Front}

/-- The record keeps the named points and the fixed items. -/
def Same (M : Set Item) (F : X.Front) {σ : Type} (N : Y.Net σ) : Prop := N.fixed = M ∧ N.front = F
theorem safe_tell (tells : Tells) (w) {N : Y.Net Z.σ} (h : Same M F N) : Safely (Fitting M s F told) (fun r => Same M F r.2) (Ledger.tell Z w N) := by
  obtain ⟨rfl, rfl⟩ := h
  exact (tells p X Y C Z w N s told).mono (fun _ => id) fun r ⟨o, T, e⟩ => by rw [e]; exact ⟨rfl, rfl⟩
theorem seq {Z α β : Type} {V : Z → Type} {ok : Z → Prop} {P : β → Prop} {c : Prog Z V α} {f : α → Prog Z V β} (h : Safely ok (fun _ => True) c)
    (k : ∀ a, Safely ok P (f a)) : Safely ok P (c >>= f) := h.bind fun a _ => k a
theorem safe_does {x : Y.Deed C} (h : Fitting M s F told (.inr x)) : Safely (Fitting M s F told) (fun _ => True) (Ledger.does x) := Safely.call h
theorem safe_gather {β : Type} {S : Finset p.Party} {h : p.Party → Y.Player C (Option β)} {w : (p.Party → Option β) → Y.Player C ((p.Party → Option β) × Y.Net Z.σ)}
    (hh : ∀ j ∈ S \ C, Safely (Fitting M s F told) (fun _ => True) (h j)) (hw : ∀ a, Safely (Fitting M s F told) (fun r => Same M F r.2) (w a)) :
    Safely (Fitting M s F told) (fun r => Same M F r.2) (gather Z S h w) :=
  seq (Safely.each fun j => .ite (hh j) fun _ => trivial) fun a => (hw a).bind fun _ e => e
theorem safe_talk (S : Y.Statement) (m : List (Y.accounting C).Part) (n d t) : Safely (Fitting M s F told) (fun _ => True)
    (Checks.talk (G := (Y.accounting C).toChecks) S (fun r g e => Ledger.does (.ask (.step r g e))) (fun t => pure (m.getD t.length 0)) n d t) := by
  induction n generalizing d t with
  | zero => trivial
  | succ n ih => exact seq trivial fun e => seq (safe_does trivial) fun a => .ite (fun _ => trivial) fun _ => ih _ _
theorem safe_statement (named : ∀ y, F.names (some y) ≠ none → y ∈ M) {j c} (h : Y.Stands F (sourcesOf c)) : Safely (Fitting M s F told) (fun _ => True)
    (passed (Y := Y) (C := C) (statement (Y := Y) (fun z => Firm.play (.ask z)) (fun z => Firm.play (.late (.ask z))) F j c)) := by
  rcases c with (_ | _) | _ | ⟨d, _, _⟩
  · exact ⟨trivial, fun r => by cases r <;> trivial⟩
  · trivial
  · exact ⟨trivial, fun r => by cases r <;> trivial⟩
  · exact ⟨fun y hy => named y (h.2.1 y hy), fun r => by cases r <;> trivial⟩
theorem safe_verdict (tells : Tells) (named : ∀ y, F.names (some y) ≠ none → y ∈ M) (j c m) {N : Y.Net Z.σ} (h : Same M F N) :
    Safely (Fitting M s F told) (fun r => Same M F r.2) (verdict Z j c m N) := by
  refine .ite (fun _ => h) fun st => ?_
  have st : Y.Stands F (sourcesOf c) := h.2 ▸ not_not.1 st
  have sf := safe_statement (C := C) (s := s) (told := told) (j := j) named st
  rw [h.2]
  refine seq (Safely.map sf fun _ _ => trivial) fun S => seq (safe_does st) fun d => seq (safe_talk S m.1 _ d []) fun t => ?_
  cases t with
  | none => exact h
  | some t =>
    refine seq (safe_does trivial) fun _ => seq (safe_does trivial) fun _ => .ite (fun _ => ?_) fun _ => h
    refine Safely.bind (P := fun r => Same M F r.2) (safe_gather (fun _ _ => ?_) fun a => ?_) fun r e => ?_
    exacts [safe_does trivial, safe_tell tells (.answer _ m.2 a) h, ⟨e.1, e.2⟩]
/-- The order for accounts. -/
theorem safe_account (tells : Tells) (named : ∀ y, F.names (some y) ≠ none → y ∈ M) {S c} (ht : ∀ j ∈ S \ C, told j ↔ Sworn.Told s j (c j)) {N : Y.Net Z.σ}
    (h : Same M F N) : Safely (Fitting M s F told) (fun r => Same M F r.2) (Ledger.network Z (.inr (.account S c)) N) := by
  refine Safely.bind (P := fun r => Same M F r.2) (safe_gather (fun j hj => Safely.map (P := fun _ => True) (safe_does ?_) fun _ _ => trivial) fun a => ?_) fun r e => ?_
  · exact fun _ => ht j hj
  · exact safe_tell tells (.prove S c a) h
  refine Safely.foldlM (P := fun r : (p.Party → Option Prop) × Y.Net Z.σ => Same M F r.2) (fun a i j _ => ?_) e
  cases r.1 j with
  | none => exact i
  | some m => exact (safe_verdict tells named j (c j) m i).map fun _ e => e
end Accounts

end RobustTables.Blame
