import RobustTables.Proof.PassesJoined.Orders
import RobustTables.Proof.Blame.AccountSafe

/-! # The calls of the network in accounts fit -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
set_option linter.unusedSectionVars false
open RobustTables.Blame.Accounts (seq)
namespace Fitted
variable {Z : J.Cheats C} {s : X.State} {told : p.Party → Prop} {N₀ N : J.Net Z.σ}

theorem parts (h : Noted N₀ N) : N.fixed = N₀.fixed ∧ N.begun = N₀.begun ∧ N.front = N₀.front := by obtain ⟨_, _, _, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩
/-- The calls fit the first record. -/
abbrev Fits' (N₀ : J.Net Z.σ) (s : X.State) (told : p.Party → Prop) := Fitting (J := J) (C := C) N₀.fixed N₀.begun s N₀.front told
theorem safe_tell (tells : Tells) (x) (h : Noted N₀ N) : Safely (Fits' N₀ s told) (fun r => Noted N₀ r.2) (Knit.tell Z x N) := by
  obtain ⟨_, _, S, rfl⟩ := h
  exact (tells p X J C Z x _ s told).mono (fun _ e => e.1) fun r ⟨o, T, e⟩ => ⟨o, T, S, e⟩
theorem safe_does {x : J.Deed C} (h : Fits' N₀ s told (.inr x)) : Safely (Fits' N₀ s told) (fun _ => True) (Knit.does x) := Safely.call h
theorem safe_gather {β : Type} {S : Finset p.Party} {h : p.Party → J.Player C (Option β)} {x : (p.Party → Option β) → J.Player C ((p.Party → Option β) × J.Net Z.σ)}
    (hh : ∀ j ∈ S \ C, Safely (Fits' N₀ s told) (fun _ => True) (h j)) (hw : ∀ a, Safely (Fits' N₀ s told) (fun r => Noted N₀ r.2) (x a)) :
    Safely (Fits' N₀ s told) (fun r => Noted N₀ r.2) (gather Z S h x) :=
  seq (Safely.each fun j => .ite (hh j) fun _ => trivial) fun a => (hw a).bind fun _ e => e
theorem safe_talk (S : J.toJoint.Statement) (m : List (J.accounting C).Part) (n d t) : Safely (Fits' N₀ s told) (fun _ => True)
    (Checks.talk (G := (J.accounting C).toChecks) S (fun r g e => Knit.does (.ask (.step r g e))) (fun t => pure (m.getD t.length 0)) n d t) := by
  induction n generalizing d t with
  | zero => trivial
  | succ n ih => exact seq trivial fun e => seq (safe_does trivial) fun a => .ite (fun _ => trivial) fun _ => ih _ _
theorem safe_claimed (named : ∀ y, N₀.front.names (some y) ≠ none → y ∈ N₀.fixed) {j} {c : J.Matter} (h : J.Y.Stands N₀.front (sourcesOf c).1) :
    Safely (Fits' N₀ s told) (fun _ => True) (claimed N₀.front j c) := by
  rcases c with ((_ | _) | _ | ⟨d, _, _⟩) | _
  · exact ⟨trivial, fun r => by cases r <;> trivial⟩
  · trivial
  · exact ⟨trivial, fun r => by cases r <;> trivial⟩
  · exact ⟨fun y hy => named y (h.2.1 y hy), fun r => by cases r <;> trivial⟩
  · trivial
theorem safe_verdict (tells : Tells) (named : ∀ y, N₀.front.names (some y) ≠ none → y ∈ N₀.fixed) (j c m) (h : Noted N₀ N) :
    Safely (Fits' N₀ s told) (fun r => Noted N₀ r.2) (verdict Z j c m N) := by
  refine .ite (fun _ => h) fun st => ?_
  have st : N₀.Stands c := by
    have := not_not.1 st
    rwa [Net.Stands, (parts h).2.1, (parts h).2.2] at this
  have sf := safe_claimed (C := C) (s := s) (told := told) (j := j) named st.1
  rw [(parts h).2.2]
  refine seq sf fun S => seq (safe_does st) fun d => seq (safe_talk (flat C S) m.1 _ d []) fun t => ?_
  cases t with
  | none => exact h
  | some t =>
    refine seq (safe_does trivial) fun _ => seq (safe_does trivial) fun _ => .ite (fun _ => ?_) fun _ => h
    refine Safely.bind (P := fun r => Noted N₀ r.2) (safe_gather (fun _ _ => ?_) fun a => ?_) fun r e => ?_
    · exact safe_does trivial
    · exact safe_tell tells (.answer _ m.2 a) h
    · obtain ⟨o, T, S, e⟩ := e
      exact ⟨o, T, _, by rw [e]⟩
end Fitted
open Fitted

theorem accountsFit (tells : Tells) : AccountsFit := by
  intro p X J _ _ _ C Z S c N s told ht named
  have h : Noted N N := ⟨N.own, N.asked, N.off, rfl⟩
  refine Safely.bind (P := fun r => Noted N r.2) (safe_gather (fun j hj => Safely.map (P := fun _ => True) (safe_does ?_) fun _ _ => trivial) fun a => ?_) fun r e => ?_
  · cases e : c j with
    | inl y => exact fun _ => ht j hj y e
    | inr y => trivial
  · exact safe_tell tells (.prove S c a) h
  refine Safely.foldlM (P := fun r : (p.Party → Option Prop) × J.Net Z.σ => Noted N r.2) (fun a i j _ => ?_) e
  cases r.1 j with
  | none => exact i
  | some m => exact (safe_verdict tells named j (c j) m i).map fun _ e => e

end RobustTables.Passes.Onward
