-- Counterpart under static corruption: `MoulinMajority.Proof.TopCallsState`.
import Common.Hops.Proof.PassOwn
import Moulin.Proof.Chain.TopBuilt
import MoulinMajority.Adaptive.Static.Proof.TopCallsFlow
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Common.Hop (calls_one calls_add calls_each calls_pure calls_sample leaves_map leaves_bind leaves_true)
open Common.Hop.Pass (spends_up)
variable {G : Setup} {Q : Type} {R : Q → Type} {α β : Type}

def State.Tame (s : State G) : Prop := ∀ a ∈ s.runs, ∀ k ∈ a.wait, ∀ r l, MoulinMajority.Adaptive.Tame (k r l)
def Step.costly : Step → Bool | .w .. => true | .testValue _ => true | .accept _ => true | _ => false
structure Hooks.Counts (η : Hooks G (Prog Q R)) (c : Q → Bool) (a b : ℕ) : Prop where
  lift : ∀ {β : Type} (p : X β) n, Law.Calls (fun _ => true) p n → Law.Calls c (η.lift p) (a * n)
  leaves : ∀ {β : Type} (p : X β) (P : β → Prop), Leaves P p → Leaves P (η.lift p)
  wide : ∀ h, Law.Calls c (η.wideMask h) 0
  before : ∀ r x s, s.Tame → Law.Spends c (η.before r x s) (if x.costly then b else 0) fun s' _ => s'.Tame

theorem spends_of_both {p : Prog Q R α} {c : Q → Bool} {k n : ℕ} {P' : α → Prop} {P : α → ℕ → Prop}
    (h : Law.Calls c p k) (l : Leaves P' p) (hk : k ≤ n) (i : ∀ x m, P' x → n - k ≤ m → P x m) : Law.Spends c p n P := by
  induction p generalizing k n with
  | ret x => exact i x n l (Nat.sub_le ..)
  | draw p f ih => exact fun b hb => ih b (h b hb) (l b) hk i
  | ask x f ih => exact ⟨h.1.trans hk, fun r => ih r (h.2 r) (l r) (Nat.sub_le_sub_right hk _) fun y m hy hm =>
      i y m hy (by have := h.1; omega)⟩
theorem calls_serve (s : State G) (a : OnlineRun G) (x : Ask) : Law.Calls (fun _ => true) (s.serve a x) x.cost := by
  cases x with
  | matrix rho => exact Law.calls_map.2 (calls_one _)
  | weights rid ω => exact Law.calls_map.2 (calls_one _)
  | spend key A msg => exact Law.calls_map.2 (Chain.calls_digest (fun _ => calls_one _) ..)
  | offsets r A mu wt =>
    refine Law.calls_map.2 (Law.calls_mono (calls_each (n := 32) fun τ => ?_) (by simp [Ask.cost]))
    cases wt τ with
    | none => trivial
    | some w => exact Chain.calls_steer (fun _ => calls_one _) ..
  | store key share => trivial
  | report key => trivial
theorem leaves_serve (s : State G) (a : OnlineRun G) (x : Ask) :
    Leaves (fun y : x.Ans × State G => y.2.runs = s.runs) (s.serve a x) := by
  cases x <;> first | exact leaves_map _ fun _ => rfl | exact rfl
theorem calm_set {s : State G} (h : s.Tame) (i : ℕ) (y : OnlineRun G) (hy : ∀ k ∈ y.wait, ∀ r l, Tame (k r l)) :
    ∀ a ∈ s.runs.set i y, ∀ k ∈ a.wait, ∀ r l, Tame (k r l) := fun a ha =>
  (List.mem_or_eq_of_mem_set ha).elim (h a) fun e => e ▸ hy
theorem calm_modify {s : State G} (h : s.Tame) (i : ℕ) (x : Option ReadyBatch) :
    State.Tame { s with runs := s.runs.modify i ({ · with result := x }) } := by
  intro a ha
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ha
  rw [List.getElem?_modify] at hj
  cases e : s.runs[j]? with
  | none => simp [e] at hj
  | some y =>
    simp only [e] at hj
    have hy := h y (List.mem_iff_getElem?.2 ⟨j, e⟩)
    split_ifs at hj <;> (cases hj; exact hy)
def PartySteps.Plain {O Q' : Type} {R' : Q' → Type} : PartySteps G O Q' R' β → Prop
  | .send m _ => m.step.costly = false
  | _ => False
theorem PartySteps.Plain.map {O Q' : Type} {R' : Q' → Type} {p : PartySteps G O Q' R' α} (h : p.Plain) (f : α → β) : (f <$> p).Plain := by
  cases p <;> exact h
theorem plain_keying (t : Task G) (i : Party G) (rid : Dig) (no of : ℕ) : (keygenFinish t i rid no of).Plain := rfl
theorem plain_loading (t : Task G) (i : Party G) (key : KeyInfo) (word : Vals) (told : ℕ → Option (ℕ → Moulin.Fp)) :
    (openMaskedKey t i key word told).Plain := rfl
theorem plain_handing (t : Task G) (i : Party G) (key : KeyInfo) (ρ no : ℕ) : (resharing t i key ρ no).Plain := rfl

section
variable {η : Hooks G (Prog Q R)} {c : Q → Bool} {a b : ℕ} (hη : η.Counts c a b)
include hη
theorem spends_settle (i : ℕ) (p : PostCommit G (Option ReadyBatch)) : ∀ (s : State G) (n : ℕ), s.Tame → Fine p n (fun _ _ => True) →
    Law.Spends c (State.settle η i p s) (a * n + b) fun y _ => y.2.Tame := by
  induction p with
  | done x => intro s n hs _; exact calm_modify hs i x
  | fail => intro s n hs _; exact hs
  | send f k ih =>
    intro s n hs hp
    simp only [State.settle]
    cases hr : s.runs[i]? with
    | none => exact hs
    | some r =>
      refine Law.spends_bind.2 (spends_up (hη.before r f.step s hs) ?_ fun s' m m' h' _ => ?_)
      · split <;> omega
      · exact calm_set h' i _ fun k' hk' r l => by cases hk'; exact hp r l
  | ask x k ih =>
    intro s n hs hp
    simp only [State.settle]
    cases hr : s.runs[i]? with
    | none => exact hs
    | some r =>
      have e : a * (n - x.cost) + a * x.cost = a * n := by rw [← Nat.mul_add, Nat.sub_add_cancel hp.1]
      refine Law.spends_bind.2 (spends_of_both (hη.lift _ _ (calls_serve s r x)) (hη.leaves _ _ (leaves_serve s r x))
        (by have := Nat.mul_le_mul_left a hp.1; omega) fun y m hy hm => ?_)
      obtain ⟨y, s'⟩ := y
      have hs' : s'.Tame := by unfold State.Tame; rw [show s'.runs = s.runs from hy]; exact hs
      exact spends_up (ih y s' (n - x.cost) hs' (hp.2 y)) (by omega) fun _ _ _ h _ => h
theorem spends_settle_plain (i : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) (hs : s.Tame) (hp : p.Plain)
    (hc : Tame p) : Law.Spends c (State.settle η i p s) 0 fun y _ => y.2.Tame := by
  cases p with
  | send f k =>
    simp only [State.settle]
    cases hr : s.runs[i]? with
    | none => exact hs
    | some r =>
      have := hη.before r f.step s hs
      rw [show f.step.costly = false from hp] at this
      exact Law.spends_bind.2 (this.imp fun s' m h' => calm_set h' i _ fun k' hk' r l => by cases hk'; exact hc r l)
  | _ => exact hp.elim
end
end MoulinMajority.Adaptive
