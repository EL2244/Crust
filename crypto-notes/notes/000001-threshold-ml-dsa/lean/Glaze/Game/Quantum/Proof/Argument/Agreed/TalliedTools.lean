import Glaze.Game.Quantum.Proof.Argument.Agreed.Answers
import Glaze.Game.Proof.Argument.Counted
import Glaze.Game.Proof.Argument.Places
import Common.Hops.Proof.Basic
/-! # The board rarely differs: counts of routines -/
noncomputable section
namespace Glaze.Game.Quantum.Argument.Agree
open Common hiding Vec
open Common.Threshold Polynomial Function Classical _root_.Quantum
open _root_.Quantum.Extract (Call DB first Slot beside lift)
open Finset hiding image
open Game.Argument (Able binds upTo Takes notes IsChallenge tested HidesRow gaps agreeing colsOf Leads Single Runs)
open scoped ENNReal
open Common.Hop (calls_add calls_le calls_call calls_ite calls_via)
open Game.Argument (Costs Few)
variable {Γ : Setting} {Q α β δ : Type} {R : Q → Type}

/-- What a call weighs under the mark `c`: a query, an extraction, a challenge, the two labels and a note. -/
structure Weighs (c : Ask Γ → Bool) (a e k s d o : ℕ) : Prop where
  hash : ∀ x, (c (.hash x)).toNat ≤ a
  extract : ∀ x, (c (.extract x)).toNat ≤ e
  chal : ∀ z, (c (.other (.apart (.inl z)))).toNat ≤ k
  plain : ∀ z, ¬ IsChallenge z → c (.other (.apart (.inl z))) = false
  tries : ∀ y, c (.other (.apart (.inr y))) = false
  seed : (c (.other .seed)).toNat ≤ s
  node : (c (.other .node)).toNat ≤ d
  note : ∀ r, (c (.other (.note r))).toNat ≤ o
theorem up_bind (p : Deep Γ α) (f : α → Deep Γ β) : up (p >>= f) = up p >>= fun x => up (f x) := via_bind ..
theorem up_map (f : α → β) (p : Deep Γ α) : up (f <$> p) = f <$> up p := via_map ..
theorem up_each {n : ℕ} (f : Fin n → Deep Γ α) : up (each n f) = each n fun i => up (f i) := via_each ..
/-- Each result of lifted code is a result on lawful answers. -/
theorem walks_up {p : Deep Γ α} {x : α} (h : Walks (fun _ _ => True) (up p) x) : Walks (Trail.deep fun _ _ => True) p x := by
  refine ((walks_via ..).1 h).mono fun
    | .hash _, _, _ | .extract _, _, _ => trivial
    | .other z, w, k => ?_
  obtain ⟨u, -, rfl⟩ := (walks_map ..).1 k
  exact ⟨u.2, trivial⟩
theorem few_says {V : Trail Γ} {g : Bench Γ} {z v} (h : Says V g z v) : Few z v := by
  cases z with
  | finish t q u n =>
    simp only [Says, Bench.read] at h
    generalize Option.filter _ (g.toil t.1) = o at h
    cases o <;> exact (Game.Argument.finish_card (Trail.told_law ((walks_apart ..).1 h))).le
  | _ => trivial
section Free
variable {c : Q → Bool} {node : δ → δ → Prog Q R δ} (hn : ∀ l r, Law.Calls c (node l r) 0)
include hn
theorem free_grow (d x) : Law.Calls c (HashTree.grow node d x) 0 := by
  induction d generalizing x with
  | zero => trivial
  | succ d ih => exact calls_add (m := 0) (ih _) fun _ => calls_add (m := 0) (ih _) fun _ => calls_add (m := 0) (hn _ _) fun _ => trivial
theorem free_climb (d p x s) : Law.Calls c (HashTree.climb node d p x s) 0 := by
  induction d generalizing p s with
  | zero => trivial
  | succ d ih =>
    obtain _ | ⟨y, s⟩ := s
    · trivial
    · refine calls_add (m := 0) (ih _ _) fun | none => trivial | some _ => Law.calls_map.2 ?_
      split <;> exact hn _ _
end Free
/-- The mark of challenges among the oracles of the argument. -/
def isChal (z : Ora₃ Γ) : Bool := decide (IsChallenge z)
theorem chal_free {z : Ora₃ Γ} (h : ¬ IsChallenge z) : Law.Calls isChal (ora₃ z) 0 := calls_call _ (by simp [isChal, h])
theorem chal_one (z : Ora₃ Γ) : Law.Calls isChal (ora₃ z) 1 := Hop.calls_one _
theorem chal_node (l r) : Law.Calls isChal (ora₃ (Γ := Γ) (.node l r)) 0 := chal_free id
theorem chal_tree (l r) : Law.Calls isChal (ora₃ (Γ := Γ) (.tree l r)) 0 := chal_free id
attribute [local irreducible] HashTree.grow HashTree.climb each
theorem chal_front (b : Name Γ) (x t) : Law.Calls isChal (front b x t) 1 :=
  calls_le (free_grow chal_node ..) (fun _ => calls_add (chal_one _) fun _ => calls_add (m := 0) (chal_free id) fun _ => trivial) le_rfl
theorem chal_proof (π : Proof) (b : Name Γ) (s d x) : Law.Calls isChal (π.check b s d x) 4 := by
  refine calls_le (m := 4) (chal_free id) (fun _ => calls_add (m := 3) (chal_one _) fun _ => calls_add (m := 2) (chal_one _) fun _ =>
    calls_add (m := 1) (chal_one _) fun _ => calls_add (m := 0) (chal_one _) fun w => ?_) le_rfl
  refine calls_le (m := 0) (Hop.calls_each (n := 0) fun p => ?_) (fun _ => trivial) le_rfl
  cases (if p ∈ w.2 then π.shown p else none) with
  | none => trivial
  | some y => exact calls_add (m := 0) (chal_free id) fun _ => free_climb chal_node ..
theorem chal_check (o : Opening) (r : Root Γ) (B s) : Law.Calls isChal (o.check r B s) 4 :=
  calls_le (m := 4) (chal_free id) (fun _ => calls_le (m := 4) (free_climb chal_tree ..) (fun _ =>
    calls_le (m := 4) (free_climb chal_tree ..) (fun _ => calls_add (m := 0) (chal_proof ..) fun _ => trivial) le_rfl) le_rfl) le_rfl

/-! ## Extraction -/
theorem calls_descend (d p x) : Law.Calls (fun _ => true) (descend (Γ := Γ) d p x) d := by
  induction d generalizing p x with
  | zero => trivial
  | succ d ih =>
    refine ⟨Nat.le_add_left .., fun r => ?_⟩
    show Law.Calls _ (match r with | some (.inr (.inr (.inr (.inr y)))) => _ | _ => _) d
    split
    · exact calls_ite (ih ..) (ih ..)
    · trivial
theorem calls_unfold (tag : δ → Tag Γ) (kids d x) : Law.Calls (fun _ => true) (unfold tag kids d x) (2 ^ d - 1) := by
  induction d generalizing x with
  | zero => trivial
  | succ d ih =>
    have := Nat.two_pow_pos d
    rw [unfold]
    refine calls_le (m := 2 ^ d - 1 + (2 ^ d - 1 + 0)) (Hop.calls_one _) (fun r => ?_) (by omega)
    split
    · exact calls_add (ih _) fun _ => calls_add (ih _) fun _ => trivial
    · trivial
attribute [local irreducible] descend unfold
theorem calls_measure (r : Root Γ) (B b) : Law.Calls (fun _ => true) (measure r B b)
    (depth Γ B + (1 + (8191 + 8192)) + (Γ.ρ.K * (depth Γ B + 1) + 0)) := by
  unfold measure
  refine calls_add (calls_add (calls_descend ..) fun x => ?_) fun _ => calls_add (Hop.calls_each fun k => calls_add (calls_descend ..) fun x => ?_) fun _ => trivial
  · split
    · refine calls_add (Hop.calls_one _) fun y => ?_
      split
      · refine calls_add (calls_unfold _ _ 13 _) fun ds => calls_le (m := 0) (Hop.calls_each (n := 1) fun p => ?_) (fun _ => trivial) le_rfl
        cases ds p
        · trivial
        · exact Law.calls_map.2 (Hop.calls_one _)
      · trivial
    · trivial
  · split
    · exact calls_ite (Law.calls_map.2 (Hop.calls_one _)) trivial
    · trivial

/-! ## Under a mark -/
variable {c : Ask Γ → Bool} {a e k s d o : ℕ} (h : Weighs c a e k s d o)
include h
theorem Weighs.apart (z : Ora₃ Γ) : Law.Calls c (up (apart (.inl z))) k := ⟨h.chal z, fun _ => trivial⟩
theorem Weighs.read (g : Bench Γ) (z : Ora₃ Γ) : Law.Calls c (up (g.read z)) (a + k * (isChal z).toNat) := by
  have := oneRead_read g z
  generalize g.read z = p at this
  cases this with
  | stored x f => exact ⟨(h.hash x).trans (Nat.le_add_right ..), fun _ => trivial⟩
  | known _ => trivial
  | apart y f ch =>
    refine ⟨?_, fun _ => trivial⟩
    rcases y with y | y
    · by_cases l : IsChallenge y
      · have := h.chal y; simp only [isChal, ch y rfl l, decide_true, Bool.toNat_true]; omega
      · simp [h.plain y l]
    · simp [h.tries y]
theorem Weighs.reads (g : Bench Γ) {p : Code₃ Γ α} {n n' : ℕ} (h₁ : Costs Few p n) (h₂ : Law.Calls isChal p n') :
    Law.Calls c (up (g.reads p)) (a * n + k * n') := by
  induction p generalizing n n' with
  | ret => trivial
  | draw p f ih => exact fun x hx => ih x (h₁ x hx) (h₂ x hx)
  | ask z f ih =>
    show Law.Calls c (up (g.read z >>= fun v => g.reads (f v))) _
    rw [up_bind]
    refine Law.calls_mono (calls_walks (h.read g z) fun v w => ih v (h₁.2 v (few_says (walks_up w))) (h₂.2 v)) (le_of_eq ?_)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h₁.1
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le h₂.1
    simp only [Nat.add_sub_cancel_left]; ring
theorem Weighs.plan {p : Extract.Plan (Cell Γ) (Tag Γ) α} {n : ℕ} (l : Law.Calls (fun _ => true) p n) : Law.Calls c (up p.code) (e * n) := by
  rw [up, Extract.Plan.code, via_via]
  exact calls_via l fun τ => ⟨by simpa using h.extract τ, fun _ => trivial⟩
theorem Weighs.labels (n : ℕ) : Law.Calls c (labels n) (n * s) := Hop.calls_each fun _ => Law.calls_map.2 (calls_call _ h.seed)
theorem Weighs.grow (g : Bench Γ) (j x) : Law.Calls c (up (g.reads (HashTree.grow (fun l r => ora₃ (.tree l r)) j x))) (a * (2 ^ j - 1)) :=
  h.reads g (n' := 0) (.grow Game.Argument.costs_tree ..) (free_grow chal_tree ..)
theorem Weighs.plants (g : Bench Γ) (j x p top) : Law.Calls c (plants g j x p top) (j * d + a * (2 ^ j - 1)) := by
  induction j generalizing x p top with
  | zero => trivial
  | succ j ih =>
    rw [Agree.plants]
    refine calls_le (m := j * d + a * (2 ^ j - 1) + (a * (2 ^ j - 1) + 0)) (calls_call _ h.node) (fun u => ?_) ?_
    · split
      all_goals exact calls_add (ih ..) fun _ => calls_add (h.grow ..) fun _ => trivial
    · have := Nat.mul_le_mul_left a (show 2 ^ j - 1 + (2 ^ j - 1) ≤ 2 ^ (j + 1) - 1 by omega)
      rw [Nat.mul_add] at this; rw [Nat.succ_mul]; omega

end Glaze.Game.Quantum.Argument.Agree
