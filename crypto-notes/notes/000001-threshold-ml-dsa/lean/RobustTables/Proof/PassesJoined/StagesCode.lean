import RobustTables.Proof.PassesJoined.Orders

/-! # The calls that code of the network makes -/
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
namespace Staging
variable {Z : J.Cheats C} {ok : Bytes ⊕ J.Deed C → Prop} {α β γ : Type}
abbrev Only (ok : Bytes ⊕ J.Deed C → Prop) (c : J.Player C α) : Prop := Safely ok (fun _ => True) c
theorem only_does {x : J.Deed C} (h : ok (.inr x)) : Only ok (Knit.does x) := ⟨h, fun _ => trivial⟩
theorem only_map {c : J.Player C α} {f : α → β} (h : Only ok c) : Only ok (f <$> c) := h.map fun _ _ => trivial
theorem only_turn {x : J.R.Turn C} (h : ok (.inr (.move (.inr x)))) : Only ok (turn x) := only_does h
theorem only_chain {z : J.R.Extra C} (h : ok (.inr (.move (.inr (.ask z))))) : Only ok (chain z) := only_map (only_turn h)
/-- Moves that are passed on. -/
theorem only_passed {c : X.Player α} (h : Safely (fun | .inl z => ok (.inl z) | .inr x => ok (.inr (.move (.inl x)))) (fun _ => True) c) :
    Only ok (passed (J := J) (C := C) c) := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    cases x with
    | inl z => exact ⟨h.1, fun r => ih r (h.2 r)⟩
    | inr x => exact ⟨h.1, fun r => by cases r; exacts [trivial, ih _ (h.2 _)]⟩
theorem safe_gather {S : Finset p.Party} {h : p.Party → J.Player C (Option β)} {t : (p.Party → Option β) → J.Player C ((p.Party → Option β) × J.Net Z.σ)} {P : J.Net Z.σ → Prop}
    (hh : ∀ j ∈ S \ C, Only ok (h j)) (ht : ∀ a, Safely ok (fun r => P r.2) (t a)) : Safely ok (fun r => P r.2) (gather Z S h t) :=
  Safely.bind (P := fun _ => True) (Safely.each fun j => Safely.ite (hh j) fun _ => trivial) fun a _ => (ht a).bind fun _ e => e

/-! ## The calls up to the reveal -/
section Fits
variable (tells : Tells) {n : Name} {K : Finset Name} {N : J.Net Z.σ} {s : X.State} {told : p.Party → Prop}
/-- The record differs in the memory of the cheaters and the record of their calls alone. -/
def Kin (N M : J.Net Z.σ) : Prop := ∃ o T, M = { N with own := o, asked := T }
include tells in
theorem fit_tell {M : J.Net Z.σ} (k : Kin N M) (x) : Safely (Fitting N.fixed N.begun s N.front told) (fun r => Kin N r.2) (Knit.tell Z x M) := by
  obtain ⟨o, T, rfl⟩ := k
  exact (tells p X J C Z x _ s told).mono (fun _ h => h.1) fun _ ⟨o', T', e⟩ => ⟨o', T', e⟩
theorem fit_onward [Inhabited β] {h t} {f : (p.Party → β) → J.Net Z.σ → J.Player C ((Event p ⊕ γ) × J.Net Z.σ)} (hh : ∀ j ∈ X.crew n \ C, Only ok (h j))
    (ht : ∀ a, Safely ok (fun r => Kin N r.2) (t a)) (hf : ∀ a M, Kin N M → Safely ok (fun r => Kin N r.2) (f a M)) : Safely ok (fun r => Kin N r.2) (onward Z n h t f) :=
  (safe_gather (P := Kin N) hh ht).bind fun _ e => Safely.ite (fun _ => e) fun _ => hf _ _ e
variable (ready : Staged (C := C) n .ready s)
include tells ready
theorem fit_reveals (u said h) {M : J.Net Z.σ} (k : Kin N M) : Safely (Fitting N.fixed N.begun s N.front told) (fun r => Kin N r.2) (reveals Z n u said h M) :=
  (only_chain (by trivial)).bind fun _ _ => fit_onward (fun j hj => only_map (only_turn (ready j hj))) (fun a => fit_tell tells k (.reveal n _ a)) fun _ _ k' =>
    Safely.bind (P := fun _ => True) (Safely.each fun _ => only_chain (by trivial)) fun _ _ => k'
theorem fit_talks (i u said m) {M : J.Net Z.σ} (k : Kin N M) : Safely (Fitting N.fixed N.begun s N.front told) (fun r => Kin N r.2) (talks Z n K i u said m M) := by
  induction i generalizing u said m M with
  | zero =>
    rw [talks]
    exact (only_chain (by trivial)).bind fun _ _ => fit_onward (fun j hj => only_map (only_turn (ready j hj))) (fun a => fit_tell tells k (.commit n _ a)) fun _ _ k' =>
      fit_reveals tells ready _ _ _ k'
  | succ i ih =>
    rw [talks]
    exact (only_chain (by trivial)).bind fun _ _ => fit_onward (fun j hj => only_map (only_turn (ready j hj))) (fun a => fit_tell tells k (.say n _ a)) fun _ _ k' => ih _ _ _ k'
end Fits

/-! ## Orders that leave batches and runs as they are -/
theorem quiet_of_peeping {x : Bytes ⊕ J.Deed C} (h : Peeping x) : Quiet x := by
  rcases x with z | x
  · trivial
  cases x with
  | move x =>
    rcases x with x | x
    · cases x <;> first | trivial | exact h.elim
    · cases x <;> first | exact .inl ⟨_, rfl⟩ | exact h.elim
  | _ => trivial
section Quiet
variable (tells : Tells)
include tells
theorem peeping_tell (x) (N : J.Net Z.σ) : Only Peeping (Knit.tell Z x N) :=
  (tells p X J C Z x N ({}, {}, {}) fun _ => True).mono (fun _ h => h.2) fun _ _ => trivial
theorem quiet_tell (x) (N : J.Net Z.σ) : Only Quiet (Knit.tell Z x N) := (peeping_tell tells x N).mono (fun _ => quiet_of_peeping) fun _ => id
omit tells in
theorem quiet_signers (x : Call p) : Only Quiet (Knit.signers (J := J) (C := C) x) := only_map (only_passed ⟨trivial, fun _ => trivial⟩)
theorem quiet_aloud (x : Call p) (N : J.Net Z.σ) : Only Quiet (Knit.aloud Z x N) := (quiet_signers x).bind fun _ _ => (quiet_tell tells _ N).bind fun _ _ => trivial
theorem quiet_naming (y) (N : J.Net Z.σ) : Only Quiet (Knit.naming Z y N) := (quiet_tell tells _ N).bind fun _ _ => (only_does (by trivial)).bind fun _ _ => trivial
theorem quiet_making (y) (N : J.Net Z.σ) : Only Quiet (Knit.making Z y N) := by
  cases y with
  | coin n => exact only_map (quiet_aloud tells _ _)
  | _ => exact (quiet_tell tells _ N).bind fun _ _ => only_map (quiet_aloud tells _ _)
theorem quiet_gather {S : Finset p.Party} {h : p.Party → J.Player C (Option β)} {N : J.Net Z.σ} {t : (p.Party → Option β) → J.Player C ((p.Party → Option β) × J.Net Z.σ)}
    (hh : ∀ j, Only Quiet (h j)) (ht : ∀ a, Only Quiet (t a)) : Only Quiet (gather Z S h t) := safe_gather (P := fun _ => True) (fun j _ => hh j) ht
theorem quiet_verdict (j c m) (N : J.Net Z.σ) : Only Quiet (Knit.verdict Z j c m N) := by
  refine Safely.ite (fun _ => trivial) fun _ => Safely.bind (P := fun _ => True) ?_ fun S _ => (only_does (by trivial)).bind fun st _ => Safely.bind (P := fun _ => True) ?_ fun t _ => ?_
  · rcases c with c | c
    · refine only_map (only_passed ?_)
      rcases c with (_ | _) | _ | _ <;> first | trivial | exact ⟨trivial, fun _ => trivial⟩
    · trivial
  · generalize Checks.depth (G := (J.accounting C).toChecks) (flat C S) + 2 = i, ([] : (J.accounting C).Talk) = t
    induction i generalizing st t with
    | zero => trivial
    | succ i ih => exact ⟨trivial, fun _ => Safely.ite (fun _ => trivial) fun _ => ih _ _⟩
  · cases t with
    | none => trivial
    | some t =>
      exact (only_does (by trivial)).bind fun _ _ => (only_does (by trivial)).bind fun _ _ => Safely.ite
        (fun _ => (quiet_gather tells (N := N) (fun _ => only_does (by trivial)) fun _ => quiet_tell tells _ _).bind fun _ _ => trivial) fun _ => trivial
theorem quiet_accounts (S c) (N : J.Net Z.σ) : Only Quiet (accounts Z S c N) :=
  (quiet_gather tells (N := N) (fun _ => only_map (only_does (by trivial))) fun _ => quiet_tell tells _ _).bind fun r _ =>
    Safely.foldlM (P := fun _ => True) (fun s _ j _ => by
      cases r.1 j with
      | none => trivial
      | some m => exact only_map (quiet_verdict tells _ _ _ _)) trivial
omit tells in
theorem quiet_round (j : p.Party) (r : X.Round) : Only Quiet (passed (J := J) (C := C) (r.honest j)) := by
  refine only_passed ?_
  cases r with
  | opens b K =>
    refine Safely.bind (P := fun _ => True) ⟨trivial, fun _ => trivial⟩ fun _ _ => Safely.bind (P := fun _ => True) (Safely.mapM fun _ _ => ?_) fun _ _ =>
      Safely.bind (P := fun _ => True) (Safely.mapM fun _ _ => ?_) fun _ _ => trivial
    exacts [⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩, ⟨trivial, fun _ => trivial⟩]
  | sums K s => refine Safely.map (P := fun _ => True) (Safely.mapM fun _ _ => ?_) fun _ _ => trivial; exact ⟨trivial, fun _ => trivial⟩
  | sign d ψ other => exact ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩
  | _ => exact ⟨trivial, fun _ => trivial⟩
omit tells in
theorem quiet_notice (j : p.Party) (x : X.Notice) : Only Quiet (passed (J := J) (C := C) (x.honest j)) := by
  refine only_passed ?_
  cases x with
  | ready b => exact ⟨trivial, fun _ => Safely.forM fun y _ => by cases y <;> first | trivial | exact ⟨trivial, fun _ => trivial⟩⟩
  | _ => exact ⟨trivial, fun _ => trivial⟩
theorem quiet_order {x : Bytes ⊕ X.Order} (hx : ∀ n K, x ≠ .inr (.settle n K)) (N : J.Net Z.σ) : Only Quiet (Knit.network Z x N) := by
  rcases x with z | x
  · exact ⟨trivial, fun _ => trivial⟩
  cases x with
  | key =>
    refine (quiet_aloud tells .key N).bind fun r _ => Safely.bind (P := fun _ => True) (Safely.forM fun _ _ => only_map (only_does (by trivial))) fun _ _ =>
      (quiet_tell tells .fix r.2).bind fun s _ => ?_
    exact ⟨trivial, fun _ => ⟨.inr ⟨_, rfl⟩, fun _ => (quiet_naming tells none s.2).bind fun _ _ => trivial⟩⟩
  | plus => exact only_map (quiet_signers _)
  | early | late | hash | pads => exact only_map (only_does (by trivial))
  | make b =>
    exact Safely.foldlM (P := fun _ => True) (fun s _ y _ => (quiet_making tells y s.2).bind fun M _ => Safely.bind (quiet_naming tells (some y) M) fun _ _ => by trivial) trivial
  | settle n K => exact (hx n K rfl).elim
  | round S r =>
    have plain : Only Quiet (do
        let (a, N) ← gather Z S (fun j => Option.join <$> passed (r.honest j)) fun a => Knit.tell Z (.word (.round S r a)) N
        pure (a, Joint.noted r a N) : J.Player C ((p.Party → Option r.Answer) × J.Net Z.σ)) :=
      (quiet_gather tells (N := N) (fun _ => only_map (quiet_round _ _)) fun _ => quiet_tell tells _ _).bind fun _ _ => trivial
    cases r with
    | sign d ψ other =>
      exact (quiet_gather tells (N := N) (fun _ => only_does (by trivial)) fun _ => quiet_tell tells _ _).bind fun _ _ => (only_does (by trivial)).bind fun _ _ =>
        Safely.bind (P := fun _ => True) (Safely.each fun _ => only_does (by trivial)) fun _ _ => trivial
    | _ => exact plain
  | notice S y => exact Safely.bind (P := fun _ => True) (Safely.forM fun _ _ => only_map (quiet_notice _ _)) fun _ _ => quiet_tell tells (.word (.notice S y)) N
  | account S c => exact quiet_accounts tells _ _ _
  | pair j l d ψ ψ' => exact (quiet_gather tells (N := N) (fun _ => only_does (by trivial)) fun _ => quiet_tell tells _ _).bind fun _ _ => trivial
end Quiet
end Staging
open Staging

theorem openingFits (tells : Tells) : OpeningFits := fun _ _ _ _ _ _ _ _ n _ _ N _ _ ready =>
  fit_onward (fun j hj => only_map (only_turn (ready j hj))) (fun a => fit_tell tells (N := N) ⟨N.own, N.asked, rfl⟩ (.say n none a)) fun _ _ k =>
    (only_chain (by trivial)).bind fun _ _ => fit_talks tells ready _ _ _ _ k

end RobustTables.Passes.Onward
