import RobustTables.Proof.PassesJoined.OwnsCode
import RobustTables.Proof.Passes.Foul.SwornBack

/-! # The host of the cheaters of the ideal run notes their calls -/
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
namespace Owned
open Blame.Owning (upon Keeping path_safe peep_still Sub.refl)
open Backing (Back.refl either mapped safely_talk Shy shy_peer shy_peeping)
open Blame.Watching (safely_via)
set_option linter.unusedSectionVars false
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {g : Fns J C}
variable (U Q key g) in
/-- A move in the ideal run. -/
abbrev moving (x : Bytes ⊕ X.Move) (v : Ideal X) (r : Two (fun _ => Out) Firm.Move.Reply x) (v' : Ideal X) : Prop := (r, v') ∈ (onMove U Q key g x v).support
theorem moving_ask {z : X.Early} {v r v'} (h : moving U Q key g (.inr (.ask z)) v r v') : r = Fixed.early (low g) z := by
  obtain ⟨y, hy, e⟩ := (PMF.mem_support_map_iff ..).1 h
  obtain ⟨w, hw, rfl⟩ := mem_fixed_map.1 (show y ∈ (fixed (low g) ((·, v.2) <$> early z)).support from hy)
  exact (Prod.mk.inj e).1.symm.trans (mem_early.1 hw)
theorem peep_early {M z} {t t' : X.Asked × Ideal X} {r} (h : upon (moving U Q key g) (Firm.peep M) (.inr (.early z)) t r t') :
    r = Fixed.early (low g) z ∧ t'.1 = update t.1 z (some r) := by
  obtain ⟨y, t, k, e, -⟩ := h
  obtain ⟨rfl, e⟩ := Prod.mk.inj e
  exact ⟨moving_ask k, e⟩
theorem keeping_peep (M : Set Item) : Keeping (low g) Prod.fst (upon (moving U Q key g) (Firm.peep M)) := fun x t r t' h i => by
  have still (e : t'.1 = t.1) : Fixed.Holds (low g) t'.1 ∧ Sub t.1 t'.1 := by rw [e]; exact ⟨i, Sub.refl _⟩
  rcases x with z | x
  · obtain ⟨_, -, e⟩ := path_map.1 h; exact still (Prod.mk.inj e).2
  by_cases e : ∃ z, x = .early z
  · obtain ⟨z, rfl⟩ := e
    obtain ⟨rfl, e⟩ := peep_early h
    rw [e]
    refine ⟨fun y b k => ?_, fun y b k => ?_⟩ <;> by_cases c : y = z
    · subst c; rw [update_self] at k; exact (Option.some.inj k).symm
    · rw [update_of_ne c] at k; exact i y b k
    · subst c; rw [update_self, i y b k]
    · rw [update_of_ne c, k]
  · exact still (path_safe (peep_still M (fun z c => e ⟨z, c⟩) t.1) h)
theorem still_peep (M : Set Item) : Backing.Still Shy Prod.fst (upon (moving U Q key g) (Firm.peep M)) := fun x t r t' q h => by
  have still (e : t'.1 = t.1) : Back t'.1 t.1 := e ▸ Back.refl _
  rcases x with z | x
  · obtain ⟨_, -, e⟩ := path_map.1 h; exact still (Prod.mk.inj e).2
  by_cases e : ∃ z, x = .early z
  · obtain ⟨z, rfl⟩ := e
    obtain ⟨-, e⟩ := peep_early h
    intro y b l k
    rwa [e, update_of_ne fun c => q y l (by rw [c])] at k
  · exact still (path_safe (peep_still M (fun z c => e ⟨z, c⟩) t.1) h)

/-! ## The code that the cheaters run calls no leaf and no root of its own -/
def shyAsk : Asks J C → Prop | .inl z => Shy z | .inr _ => True
def shyOver : (Asks J C ⊕ J.Y.Γ.Call p.N) ⊕ Groups.Act (J.accounting C) → Prop | .inl (.inl z) => shyAsk z | _ => True
section Code
variable {α : Type} (e : Extras J C) (F : X.Front) (v : Name → Fin 256 → Short) (told : p.Party → Prop) (B : J.Board)
abbrev Mild (c : Prog (Asks J C) Asks.Val α) : Prop := Safely shyAsk (fun _ => True) c
abbrev Shyly (c : J.Over C (Asks J C) Asks.Val α) : Prop := Safely shyOver (fun _ => True) c
theorem mild_lift {c : Peeps X α} (h : Safely Shy (fun _ => True) c) : Mild (J := J) (C := C) (lift c) :=
  safely_via (k := fun z => call (R := Asks.Val) (.inl z)) (fun _ e => And.intro e fun _ => trivial) h
theorem mild_own (x : J.R.Turn C) : Mild (own (V := Course.Turn.Reply) x) := ⟨trivial, fun _ => trivial⟩
theorem shy_port {c : Prog (Asks J C) Asks.Val α} (h : Mild c) : Shyly (port c) :=
  safely_via (ok := fun | .inl z => shyAsk z | .inr _ => True) (by rintro (z | z) e <;> exact ⟨e, fun _ => trivial⟩)
    (safely_via (P := fun _ => True) (k := fun z => call (R := Two Asks.Val (Scheme.Call.Reply J.Y.Γ p.N)) (.inl z)) (fun _ e => And.intro e fun _ => trivial) h)
theorem shy_service (x : J.Y.Γ.Call p.N) : Shyly (service (C := C) x) := ⟨trivial, fun _ => trivial⟩
theorem mild_extra (z : J.Extra C) : Mild ((ports e told B).extra z) := by
  rcases z with z | z
  · cases z with
    | pad l x k => exact either (mapped (mild_lift shy_peer))
    | _ => trivial
  · trivial
theorem mild_world (src runs side) : Mild ((ports e told B).world src runs side) :=
  mapped (Safely.foldlM (P := fun _ => True) (fun _ _ _ _ => mapped (mild_lift shy_peer)) trivial)
theorem mild_stated (j c) : Mild (stated (ports e told B) B j c) := by
  rcases c with c | c
  · refine (Safely.pure (P := fun _ => True) trivial).bind fun _ _ => either (mapped ?_)
    rcases c with (_ | _) | _ | _
    · exact mapped (mild_lift (shy_peer fun z l e => by cases e; exact l))
    · trivial
    all_goals exact mapped (mild_lift shy_peer)
  · trivial
theorem mild_recorded (x : J.R.Turn C) (r) : Mild (Knit.recorded (ports e told B) B x r) := by
  cases x with
  | start j n y => cases r; exacts [trivial, mapped (mild_own _)]
  | reply j n y =>
    cases r with
    | none => trivial
    | some m =>
      simp only [Knit.recorded]
      cases B.records j n
      exacts [trivial, mapped (mild_own _)]
  | root j n y => cases r <;> trivial
  | _ => trivial
theorem shy_deed (O : J.Oath C) (x : J.Deed C) : Shyly (deed U (ports e told B) B O True x) := by
  cases x with
  | move | fix => trivial
  | ask z => exact mapped (shy_port (mild_extra e told B (.inl z)))
  | pairs => exact mapped (shy_port (mild_extra e told B (.inr ())))
  | keys => exact mapped (shy_service _)
  | secret j => exact either (mapped (shy_service _))
  | prove j c =>
    obtain ⟨fix, done⟩ := O
    simp only [deed, proving]
    cases fix with
    | none => trivial
    | some k =>
    cases done j c with
    | some r => trivial
    | none =>
    refine Safely.ite (fun _ => trivial) fun _ => (shy_port (mild_stated e told B j c)).bind fun S _ => ?_
    cases S.filter fun S => decide (Allowed C S) with
    | none => trivial
    | some S =>
    refine (shy_port (mild_world ..)).bind fun _ _ => (shy_port (mild_extra e told B (.inl (.name j c)))).bind fun _ _ =>
      (Safely.call (x := Sum.inr _) trivial).bind fun t _ => Safely.bind (P := fun _ => True) ?_ fun _ _ => trivial
    cases t with
    | none => trivial
    | some t => exact (shy_port (mild_extra e told B (.inl (.summary _)))).bind fun _ _ => mapped (shy_service _)
  | answer l z σ =>
    refine mapped ?_
    unfold answering
    cases O.fixed with
    | none => trivial
    | some k =>
      exact either ((shy_port (mild_extra e told B (.inl (.summary z)))).bind fun _ _ => (shy_service _).bind fun _ _ =>
        either ((shy_port (mild_world ..)).bind fun _ _ => ⟨trivial, fun _ => trivial⟩))
  | sign j l d mine ψ =>
    exact mapped (Safely.ite (fun _ => trivial) fun _ => (shy_port (Safely.pure trivial)).bind fun _ _ => (shy_port (Safely.pure trivial)).bind fun _ _ =>
      either ((shy_port (mild_extra e told B (.inl (.sketch s(j, l) d)))).bind fun _ _ => shy_service _))
  | point i j l d ψ ψ' σ σ' =>
    refine mapped ?_
    unfold pointing
    cases O.fixed with
    | none => trivial
    | some k =>
      exact either ((shy_port (mild_extra e told B (.inl (.sketch s(j, l) d)))).bind fun _ _ => (shy_service _).bind fun _ _ => (shy_service _).bind fun _ _ =>
        either (mapped (shy_port (mild_world ..))))
theorem shy_inside {x : Bytes ⊕ J.Deed C} (h : Hushed x) (s) : Shyly (inside U e told x s) := by
  rcases x with z | x
  · exact mapped (shy_port (mild_lift (Safely.call nofun)))
  cases x with
  | move x =>
    rcases x with x | x
    · exact mapped (shy_port (mild_lift (shy_peeping fun z l c => h z l (by rw [c]))))
    · exact shy_port ((mild_own x).bind fun r _ => (mild_recorded e told s.2 x r).bind fun _ _ => trivial)
  | _ => exact mapped (shy_deed e told s.2 s.1 _)
variable (U w Q key g) in
/-- A call of the network, answered by the cheaters of the ideal run. -/
abbrev acting (M : Set Item) :=
  upon (upon (upon (upon (upon (moving U Q key g) (Firm.peep M)) (turning U w e F v)) (logged (Y := J.Y))) (feignedActs fun z => pure (e.2 z))) (inside U e told)
theorem notes (M : Set Item) : Notes (low g) (fun t => t.2.2.2.2.1) (acting U w Q key g e F v told M) where
  grow := ((((keeping_peep M).upon _).upon _).upon _).upon _
  still := by
    refine ((((still_peep M).upon (ok' := shyAsk) ?_).upon (ok' := fun | .inl z => shyAsk z | .inr _ => True) ?_).upon (ok' := shyOver) ?_).upon
      fun x s h => shy_inside e told h s
    · rintro (z | z) s q
      · exact ⟨q, fun _ => trivial⟩
      · exact fun _ => trivial
    · rintro (z | z) s q
      · exact ⟨q, fun _ => trivial⟩
      · cases z <;> first | trivial | exact fun _ => trivial
    · rintro ((z | z) | z) s q
      · exact ⟨q, fun _ => trivial⟩
      · exact ⟨trivial, fun _ => trivial⟩
      · cases z with
        | prove => exact (safely_talk (fun _ _ _ => Safely.pure trivial) (fun _ => .sample _) ..).bind fun _ _ => trivial
        | answer => exact fun _ => trivial
  early z s r s' h := by
    obtain ⟨r₁, s₁, ⟨r₂, s₂, ⟨r₃, s₃, ⟨r₄, s₄, h₄, e₄, e₄'⟩, e₃, e₃'⟩, e₂, e₂'⟩, e₁, e₁'⟩ := h
    obtain ⟨-, k⟩ := peep_early h₄
    obtain ⟨rfl, -⟩ := Prod.mk.inj e₁
    obtain ⟨rfl, -⟩ := Prod.mk.inj e₂
    obtain ⟨rfl, -⟩ := Prod.mk.inj e₃
    obtain ⟨rfl, -⟩ := Prod.mk.inj e₄
    exact ⟨_, rfl, by rw [e₁', e₂', e₃', e₄', k]⟩
end Code

end Owned

end RobustTables.Passes.Onward
