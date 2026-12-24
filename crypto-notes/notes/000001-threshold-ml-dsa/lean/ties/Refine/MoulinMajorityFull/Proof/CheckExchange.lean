import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.LocalCode
import Refine.MoulinMajorityFull.Proof.LocalRulesMeets
open MoulinMajority
open moulin_majority_full.link.received
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full moulin_majority_full.engine Moulin.Proof Finset
open MoulinMajority.Check (weightAt)
variable {G : Setup} {S L T β : Type} {X : Tables} (p : Role G S) (line : L → Line)

def stepP (s : Outgoing G (PartyState G)) : StateT S Prg (Last (Broadcast G × (Party G → Vals))) := do
  let o := p.own (← get)
  match ← p.oneRound (s.body o) s.echo s.lists s.spread s.step with
  | .last m => pure (.last m)
  | .done x => do p.after s.echo s.lists s.spread; pure (.done x)
theorem earlyP_send (s : Outgoing G (PartyState G)) (k : Broadcast G → (Party G → Vals) → PreCommit G β) : earlyP p (.send s k) =
    stepP p s >>= fun | .last m => pure (.last m) | .done x => earlyP p (k x.1 x.2) := by
  simp only [earlyP, stepP, LawfulMonad.bind_assoc]
  refine bind_congr fun _ => bind_congr fun y => ?_
  rcases y with ⟨r, l⟩ | m <;> simp only [LawfulMonad.bind_assoc, pure_bind]
def Lands (X : Tables) (c : Result (core.result.Result Received End × L)) (s : Outgoing G (PartyState G)) (σ : S) (l : Line)
    (Q : Received → L → Broadcast G → (Party G → Vals) → S → Prop) : Prop :=
  Meets X line endKind c ((stepP p s).run σ) l fun r L' v => ∃ d x, r = .Ok d ∧ v.1 = .done x ∧ Q d L' x.1 x.2 v.2
variable {p line} {R : core.result.Result T End → L → Last β × S → Prop}
theorem meets_round {c s σ l Q} (h : Lands p line X c s σ l Q) {k : Broadcast G → (Party G → Vals) → PreCommit G β}
    {K : core.result.Result Received End → L → Result (core.result.Result T End × L)}
    (hok : ∀ d L' r l σ', Q d L' r l σ' → Meets X line endKind (K (.Ok d) L') ((earlyP p (k r l)).run σ') (line L') R)
    (herr : ∀ e L', K (.Err e) L' = ok (.Err e, L')) :
    Meets X line endKind (c >>= uncurry K) ((earlyP p (.send s k)).run σ) l R := by
  rw [earlyP_send, StateT.run_bind]
  refine meets_bind (k := K) h ?_ ?_
  · rintro _ L' ⟨_, σ'⟩ ⟨d, x, rfl, rfl, hQ⟩
    exact hok d L' _ _ σ' hQ
  · intro r L' h he
    obtain ⟨e, rfl⟩ := endKind_err he
    refine ⟨_, herr e L', ?_⟩
    cases e with
    | Failed x => cases x <;> exact he
    | _ => exact he
theorem lands_of_head {c s σ l Q} {Q' : Received → L → Landing G → S → Prop}
    (h : Meets X line endKind c ((p.head (s.body (p.own σ)) s.echo s.lists s.spread s.step).run σ) l
      fun r L' v => ∃ d y, r = .Ok d ∧ v.1 = .done y ∧ Q' d L' y v.2)
    (ht : ∀ d L' y σ', Q' d L' y σ' → ∃ σ₁ σ₂, (p.tail y).run σ' = pure ((y.r, y.lst), σ₁) ∧
      (p.after s.echo s.lists s.spread).run σ₁ = pure ((), σ₂) ∧ Q d L' y.r y.lst σ₂) : Lands p line X c s σ l Q := by
  have e : c = c >>= fun x => ok (x.1, x.2) := (bind_pure c).symm
  unfold Lands stepP Role.oneRound
  simp only [StateT.run_bind, StateT.run_get, pure_bind, LawfulMonad.bind_assoc]
  rw [e]
  refine meets_bind (k := fun r L' => ok (r, L')) h ?_ fun r L' h he => ⟨r, rfl, he⟩
  rintro _ L' ⟨_, σ'⟩ ⟨d, y, rfl, rfl, hQ⟩
  obtain ⟨σ₁, σ₂, e1, e2, hQ⟩ := ht d L' y σ' hQ
  simp only [StateT.run_map, e1, map_pure, pure_bind, StateT.run_bind, e2, StateT.run_pure]
  exact meets_pure rfl rfl ⟨d, _, rfl, rfl, hQ⟩
theorem meets_step {α : Type} {m : Result α} {Q : α → Prop} (h : m ⦃ Q ⦄) {f : α → Result (core.result.Result T End × L)}
    {q : Prg (Last β × S)} {l : Line} (hk : ∀ x, Q x → Meets X line endKind (f x) q l R) :
    Meets X line endKind (m >>= f) q l R := by
  obtain ⟨x, e, hx⟩ := spec_imp_exists h
  rw [e, bind_tc_ok]; exact hk x hx
theorem meets_fail {x : Test} (hx : x ≠ .FreeName) (L' : L) (σ : S) :
    Meets X line endKind (ok (.Err (.Failed x), L')) ((earlyP p (.fail : PreCommit G β)).run σ) (line L') R :=
  fun _ => ⟨_, L', rfl, rfl, by cases x <;> first | exact absurd rfl hx | exact .inr rfl | rfl⟩
theorem meets_done {t : T} {b : β} {L' : L} {σ : S} (h : R (.Ok t) L' (.done b, σ)) :
    Meets X line endKind (ok (.Ok t, L')) ((earlyP p (.done b)).run σ) (line L') R := fun _ => ⟨_, L', rfl, rfl, h⟩

variable (t : MoulinMajority.Task G) (d : Received) (l : Party G → Vals)
def Listed1 : Prop := (∀ j ∈ t.dealers, l j = cut (8, 16) (l j)) ∧ OpensP d t l .Dealers t.dealers 0#usize 0 8 ∧
  OpensQ d t l .Dealers t.dealers 1#usize 16
def Listed : Prop := (∀ j ∈ t.dealers, l j = cut (8, 0) (l j)) ∧ OpensP d t l .Dealers t.dealers 0#usize 0 8
def Gated : Prop := (∀ j ∈ t.dealers, l j = cut (40, 16) (l j)) ∧ OpensP d t l .Dealers t.dealers 2#usize 8 24 ∧
  OpensP d t l .Dealers t.dealers 3#usize 32 8 ∧ OpensP d t l .Old t.partyList 0#usize 0 8 ∧ OpensQ d t l .Old t.partyList 1#usize 16
def Summed (count : ℕ) (r : Broadcast G) : Prop :=
  Received.values field.Fp.Insts.Moulin_majority_fullFieldScalar d 0#usize ⦃ v => Tab IsP v.val count fun k => (r.sum k).1 ⦄
end Refine.MoulinMajorityFull.Check
