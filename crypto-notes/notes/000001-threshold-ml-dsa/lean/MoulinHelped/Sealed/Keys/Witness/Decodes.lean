import MoulinHelped.Sealed.Keys.Witness
import MoulinHelped.Sealed.Witness.Decodes
/-! # A code that decodes the messages of sealed rounds of key runs -/
noncomputable section
namespace MoulinHelped.Sealed.Keys
open Classical Finset Function Common Shared.Games Moulin.Proof MoulinMajority.Check
open MoulinMajority
open MoulinHelped.Sessions (Mac)
open Moulin.Engine (nth)
open Moulin (Fp)
variable {G : Setup} {α β O Q : Type} {R : Q → Type}

/-! ## The messages are narrow -/
variable {B : O → Prop} {P P' : Message G → Prop}
theorem EachOn.each {p : PartySteps G O Q R α} (h : EachOn (fun _ => True) P p) : Each P p := by
  induction p with
  | send m k ih => exact ⟨fun o => h.1 o trivial, fun r x => ih r x (h.2 r x)⟩
  | ask x k ih => exact fun y => ih y (h y)
  | _ => trivial
theorem EachOn.bind {p : PartySteps G O Q R α} {f : α → PartySteps G O Q R β} (h : EachOn B P p) (h' : ∀ a, EachOn B P (f a)) : EachOn B P (p >>= f) := by
  show EachOn B P (p.bind f)
  induction p with
  | done a => exact h' a
  | fail => trivial
  | send m k ih => exact ⟨h.1, fun r l => ih r l (h.2 r l)⟩
  | ask x k ih => exact fun y => ih y (h y)
theorem on_exchange {m : Outgoing G O} (h : ∀ o, B o → P (m.body o)) : EachOn B P (exchange m : PartySteps G O Q R _) := ⟨h, fun _ _ => trivial⟩
theorem on_require (p : Prop) : EachOn B P (require p : PartySteps G O Q R Unit) := by unfold require; split <;> trivial
theorem on_fitted (s : Finset (Party G)) (f : ℕ) (l : Party G → Vals) : EachOn B P (fitted s f l : PartySteps G O Q R _) := by
  unfold fitted; cases fit G.point s f l <;> trivial
variable (t : Task G) (i : Party G)
theorem on_listing (s e : Finset (Party G)) {x : O → Vals} (st : MoulinHelped.Step) (h : ∀ o, B o → Closes (2 ^ 12, 2 ^ 12) (x o)) :
    EachOn B Narrow (listing i s e x st : PartySteps G O Q R _) :=
  EachOn.bind (p := exchange _) (on_exchange fun o u => narrow_of (ends_zero _) (ends_zero _) fun _ => .ite _ (h o u) (ends_zero _)) fun _ => trivial
theorem on_storing {B : OutputShares → Prop} (s key share) : EachOn B Narrow (MoulinHelped.storing (G := G) s key share) := fun _ =>
  ⟨fun _ _ => narrow_of (ends_zero _) (ends_zero _) fun _ => ends_zero _, fun _ _ _ => trivial⟩
theorem on_tagTest {B : OutputShares → Prop} (of n x s more) (h : ∀ r o, Closes (8, 16) (more r o)) : EachOn B Narrow (tagTest t i of n x s more) := by
  have lst (k) {y : OutputShares → Vals} (h : ∀ o, Closes (2 ^ 12, 2 ^ 12) (y o)) : EachOn B Narrow (do
      pure ((← fitted t.testers (t.degree true) (← listing i t.testers t.testers y (.tag k of x s))) 0) : PostCommit G Vals) :=
    (on_listing i _ _ _ fun o _ => h o).bind fun _ => (on_fitted ..).bind fun _ => trivial
  have one (x : Kp × Kq) : Closes (2 ^ 12, 2 ^ 12) (narrow x) := (ends_narrow x).mono (by norm_num) (by norm_num)
  unfold tagTest
  exact (lst 2 fun _ => one _).bind fun _ => (lst 3 fun o => (ends_cat _ _ (ends_cat _ _ (h _ o))).mono (by norm_num) (by norm_num)).bind fun _ =>
    (lst 4 fun _ => one _).bind fun _ => (lst 5 fun _ => one _).bind fun _ => on_require _
theorem on_finish (sid no of) : EachOn Brief Narrow (keygenFinish t i sid no of) := by
  unfold keygenFinish openChecked openBatched
  refine (on_exchange fun o _ => narrow_of ((ends_cut _ _).mono (by norm_num) (by norm_num)) (ends_zero _) fun _ => ends_zero _).bind fun ⟨r, _⟩ => ?_
  refine EachOn.bind ((on_listing i _ _ _ fun o u => (cut_iff.1 u).mono (by norm_num) (by norm_num)).bind fun _ => (on_fitted ..).bind fun _ => trivial) fun ω => ?_
  refine EachOn.bind (fun _ => trivial) fun A => EachOn.bind (fun _ => trivial) fun g => EachOn.bind (EachOn.bind (on_exchange fun o _ => narrow_of (ends_zero _) ((ends_cut _ _).mono (by norm_num) (by norm_num)) fun j =>
    .ite _ (ends_codeword ((ends_cut _ _).mono (by norm_num) (by norm_num)) _ _) (ends_zero _)) fun ⟨_, l⟩ => ?_) fun ⟨_, _⟩ =>
      (on_require _).bind fun _ => (on_require _).bind fun _ => (on_tagTest t i _ _ _ _ _ fun _ _ => ends_zero _).bind fun _ => on_storing _ _ _
  refine (on_fitted ..).bind fun own => (on_listing i _ _ _ fun o _ => (ends_cat _ _ (ends_cat (2, 0) _ (ends_cut (21, 21) _))).mono ?_ ?_).bind fun _ =>
    (on_fitted ..).bind fun _ => trivial
  · have := ceil_le 1536 t.f; dsimp only; omega
  · have := ceil_le 0 t.f; dsimp only; omega
theorem on_resharing {B : OutputShares → Prop} (key ρ no) : EachOn B Narrow (resharing t i key ρ no) := by
  unfold resharing
  refine (on_exchange fun o _ => narrow_of (.ite _ ((ends_cut _ _).mono (by norm_num) (by norm_num))
    ((ends_cat _ _ (ends_cut _ _)).mono (by norm_num) (by norm_num))) (ends_zero _) fun _ => ends_zero _).bind fun ⟨d, _⟩ => ?_
  exact (on_require _).bind fun _ => (on_tagTest t i _ _ _ _ _ fun _ _ => ends_narrow _).bind fun _ => on_storing _ _ _

/-! ## The coins are short -/
variable {S : α → Prop} {S' : β → Prop}
theorem Yields.bind {p : PartySteps G O Q R α} {f : α → PartySteps G O Q R β} (h : Yields S p) (h' : ∀ a, S a → Yields S' (f a)) : Yields S' (p >>= f) := by
  show Yields S' (p.bind f)
  induction p with
  | done a => exact h' a h
  | fail => trivial
  | send m k ih => exact fun r l => ih r l (h r l)
  | ask x k ih => exact fun y => ih y (h y)
theorem yields_any (p : PartySteps G O Q R α) : Yields (fun _ => True) p := by
  induction p with
  | send m k ih => exact ih
  | ask x k ih => exact ih
  | _ => trivial
/-- Each result of the program meets S. -/
def Gives (S : α → Prop) : Program Affine α → Prop
  | .done b => S b
  | .fail => True
  | .step _ k => ∀ r, Gives S (k r)
theorem gives_bind (p : Program Affine α) {f : α → Program Affine β} (h : ∀ a, Gives S' (f a)) : Gives S' (p >>= f) := by
  show Gives S' (p.bind f)
  induction p with
  | done a => exact h a
  | fail => trivial
  | step c k ih => exact ih
theorem yields_openings (L : Plan) : ∀ (F : Program Affine α) n seen m x, Gives S F → Yields (fun y => S y.1) (L.openings t i F n seen m x) := by
  intro F
  induction F with
  | done b => intro _ _ _ _ h; exact h
  | fail => intro _ _ _ _ _; trivial
  | step c k ih => intro n seen m x h; simp only [Plan.openings]; exact fun r _ => ih _ _ _ _ _ (h _)
theorem gives_pure {a : α} (h : S a) : Gives S (pure a) := h
attribute [local irreducible] Gives
theorem gives_keygen (r kept e) : Gives (fun out : Outputs Affine => ∀ k, 16 ≤ k → out.shared .seedCoin k = 0)
    (keygenProgram r kept e) := by
  unfold keygenProgram
  dsimp only
  refine gives_bind _ fun ⟨⟨_, _, _⟩, _⟩ => ?_
  refine gives_bind _ fun _ => ?_
  refine gives_bind _ fun _ => ?_
  exact gives_pure fun k h => if_neg (by omega)
theorem yields_plan (L : Plan) (h : ∀ e live, Gives (fun out : Outputs Affine => ∀ k, 16 ≤ k → out.shared .seedCoin k = 0)
    (L.program e live)) : Yields (fun κ => ∀ j o, Brief (κ.out j o)) (L.engine t i) := by
  unfold Plan.engine
  refine (yields_any _).bind fun ⟨r, _⟩ _ => ?_
  refine (yields_any _).bind fun _ _ => ?_
  refine (yields_openings t i L _ _ _ _ _ (h _ _)).bind fun ⟨out, seen, n⟩ u => ?_
  refine (yields_any _).bind fun _ _ => ?_
  refine (yields_any _).bind fun _ _ j o => cut_iff.2 fun k => ⟨fun v => ?_, fun _ => rfl⟩
  show L.eval t j o (out.shared .seedCoin k) = 0
  rw [u k v]; rfl
theorem yields_engine (ρ : ℕ) : let t : Task G := .keygen ρ; Yields (fun κ => ∀ j o, Brief (κ.out j o)) (t.plan.engine t i) :=
  yields_plan _ i _ fun e _ => gives_keygen (Task.keygen ρ : Task G).row (MoulinHelped.cell true) e

theorem decodes : Decodes := fun G hG hn => ⟨undoes hn, fun ρ i ok =>
  ⟨each_engine _ i _ (planned G hG _ ok rfl) (Nat.zero_le 64), yields_engine i ρ, on_finish _ i⟩, fun _ key ρ i no => (on_resharing _ i key ρ no).each⟩
end MoulinHelped.Sealed.Keys
