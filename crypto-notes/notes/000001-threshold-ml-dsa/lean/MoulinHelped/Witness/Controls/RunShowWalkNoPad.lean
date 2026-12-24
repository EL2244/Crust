import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Proof.PostPlan
import MoulinHelped.Witness.Runs.KeyAlgDone
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

def FlightsAll {S β : Type} (P : β → Prop) : Program S β → Prop
  | .done b => P b
  | .fail => True
  | .step _ k => ∀ r, FlightsAll P (k r)

theorem FlightsAll.bind {S α β : Type} {P : β → Prop} (m : Program S α) {f : α → Program S β}
    (hf : ∀ a, FlightsAll P (f a)) : FlightsAll P (m.bind f) := by
  induction m with
  | done a => exact hf a
  | fail => trivial
  | step c k ih => exact fun r => ih r

theorem batching_noPad {S : Type} [AddCommGroup S] [Module Moulin.Fp S] [One S] (r : Row) (kept e : ℕ → S) (K : ℕ)
    (live : ℕ → ℕ) : FlightsAll (fun out : Outputs S => ∀ k, out.shared .pad k = 0) (batchProgram r kept e K live) := by
  unfold batchProgram
  refine FlightsAll.bind _ fun a => ?_
  intro k; rfl

theorem allDone_fly {G : Setup} {O Q : Type} {R : Q → Type} {β : Type} {P : β → Prop} {m : Outgoing G O}
    {k : Broadcast G → (Party G → MoulinMajority.Vals) → PartySteps G O Q R β} (hk : ∀ r l, AllDone P (k r l)) :
    AllDone P (PartySteps.send m k) := by
  intro γ b h
  cases γ with
  | nil => simp [PartySteps.after_nil] at h
  | cons x γ => exact hk x.1 x.2 γ b (by simpa [PartySteps.after] using h)

theorem allDone_bind_dep {G : Setup} {O Q : Type} {R : Q → Type} {α β : Type} {P₁ : α → Prop} {P : β → Prop}
    (p : PartySteps G O Q R α) {f : α → PartySteps G O Q R β} (hp : AllDone P₁ p) (hf : ∀ a, P₁ a → AllDone P (f a)) :
    AllDone P (p.bind f) := by
  intro γ b h
  induction γ generalizing p with
  | nil =>
    cases p with
    | done a => exact hf a (hp [] a rfl) [] b h
    | fail => simp [PartySteps.bind, PartySteps.after_nil] at h
    | send m k => simp [PartySteps.bind, PartySteps.after_nil] at h
    | ask x k => simp [PartySteps.bind, PartySteps.after_nil] at h
  | cons x γ ih =>
    cases p with
    | done a => exact hf a (hp [] a rfl) _ b h
    | fail => simp [PartySteps.bind] at h
    | send m k =>
      exact ih (k x.1 x.2) (fun γ' b' h' => hp (x :: γ') b' (by simpa [PartySteps.after] using h')) (by simpa [PartySteps.bind] using h)
    | ask y k => simp [PartySteps.bind] at h

theorem shows_allDone {G : Setup} (P : Plan) (t : Task G) (i : Party G) {β : Type} (Q : β → Prop) :
    ∀ (prog : Program Affine β) (at' : Bool → ℕ) (seen : List OpenedRelation) (n : ℕ) (x : PartyState G → Message G), FlightsAll Q prog →
      AllDone (fun y => Q y.1) (P.openings t i prog at' seen n x) := by
  intro prog
  induction prog with
  | done b => intro at' seen n x h; exact AllDone.pure' h
  | fail => intro at' seen n x _; exact AllDone.fail'
  | step c k ih => intro at' seen n x h; exact allDone_fly fun r _ => ih _ _ _ _ _ (h _)

theorem member_noPad {G : Setup} (S : Finset (Party G)) (key : KeyInfo) (K : ℕ) (j : Party G) :
    AllDone (fun κ : PrepResult G => ∀ i o k, (κ.out i o .pad k).1 = 0)
      ((Task.batch S key K).plan.party (Task.batch S key K) j) := by
  unfold Plan.party
  refine AllDone.bind' _ fun _ => AllDone.bind' _ fun _ => ?_
  rw [if_pos (show (Task.batch S key K).receivers = ∅ from rfl)]
  unfold Plan.engine
  refine AllDone.bind' _ fun x => ?_
  obtain ⟨r, _⟩ := x
  refine AllDone.bind' _ fun _ => ?_
  have hb : ∀ e live, FlightsAll (fun out : Outputs Affine => ∀ k, out.shared .pad k = 0)
      ((Task.batch S key K).plan.program e live) := fun e live => by
    exact @batching_noPad _ _ _ _ _ _ _ _ _
  refine allDone_bind_dep _ (shows_allDone _ _ _ (fun out : Outputs Affine => ∀ k, out.shared .pad k = 0) _ _ _ _ _
    (hb _ _)) fun y hy => ?_
  obtain ⟨out, seen, n⟩ := y
  refine AllDone.bind' _ fun _ => AllDone.bind' _ fun _ => AllDone.pure' ?_
  intro i o k
  show (Plan.eval _ _ _ _ (out.shared .pad k)) = 0
  rw [hy k]
  rfl

theorem kept_pad_zero {G : Setup} (S : Finset (Party G)) (key : KeyInfo) (K : ℕ) (j : Party G) (l : List (Broadcast G))
    {κ : PrepResult G} (h : Witness.after (Task.batch S key K) j l = .done κ) (i : Party G) (o : PartyState G) (k : ℕ) :
    (κ.out i o .pad k).1 = 0 :=
  member_noPad S key K j _ κ h i o k
end MoulinHelped.Ablation.Game
